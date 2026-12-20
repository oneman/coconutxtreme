/*
 * BADABOOM · RTX test build: badaboom.c with the RAYTRACE renderer's tracing moved onto an NVIDIA RTX GPU
 * (written for an RTX 2080; any Vulkan 1.2 GPU with VK_KHR_ray_query works).
 *
 * This file does not copy the game. It includes badaboom.c unchanged and takes over one function,
 * rtResolve(), the per-frame entry of mode 5 (RAYTRACE). Everything else (game, rasterizer, LUSH G-buffer,
 * sound, X11) is badaboom.c's own code, so every change to badaboom.c shows up here on the next build.
 *
 * What runs where, per RAYTRACE frame:
 *   CPU  the rasterizer draws the LUSH G-buffer (flat colour, normal, depth, flags, water layer), as before.
 *   GPU  the trace pass (badaboom.c's rtTracePixel + rtWaterPixel, in badaboom_rtx.comp) with hardware ray
 *        queries against acceleration structures built from the same BVH triangle lists the CPU tracer uses
 *        (terrain + trenches, statics, and Chambord / Tallwood). Because the RT cores make rays cheap:
 *          - every pixel is traced every frame (the CPU re-traces a pixel with history every 4th frame),
 *          - BB_RTX_SPP sun + bounce samples per pixel per frame (default 4, the CPU takes 1),
 *          - bounce and reflection hits trace their own sun shadow ray from the hit point, where the CPU
 *            caches one per triangle at its centre (BB_RTX_SUNCACHE=1 turns that off).
 *   CPU  Chambord's relief detail (rtDetailPixel) and the edge-aware denoise, tone map, fog and water
 *        composite (rtShadePixel), unchanged.
 * Data crosses the bus as Q32.32 in badaboom.c's own array layouts; the host side still does no float maths
 * (the GPU converts). If anything about Vulkan fails, the game prints why and uses the CPU tracer.
 *
 * Build (needs badaboom.c and badaboom_rtx_spv.h beside it):
 *   make badaboom_rtx
 *   cc -O2 -o badaboom_rtx badaboom_rtx.c $(pkg-config --cflags --libs xcb xcb-shm libpipewire-0.3 vulkan) -lgmp -lpthread
 * Packages: Debian/Ubuntu  libvulkan-dev (+ the NVIDIA driver, 470 or newer)   Fedora vulkan-loader-devel   Arch vulkan-icd-loader
 * Shaders: badaboom_rtx_spv.h is generated from badaboom_rtx.comp by `make badaboom_rtx_spv` (glslang-tools).
 * Run:
 *   ./badaboom_rtx --renderer 5 --res 800       (same options and keys as badaboom; 5 = RAYTRACE)
 * Environment:
 *   BB_RTX=0            use the CPU tracer (to compare)
 *   BB_RTX_SPP=n        samples per pixel per frame, 1..64 (default 4)
 *   BB_RTX_SUNCACHE=1   no shadow rays at bounce hits (closer to the CPU look, faster)
 *   BB_RTX_DEVICE=n     pick the n-th Vulkan GPU (default: the first discrete one with ray queries)
 *   BB_RTX_STATS=1      print GPU time per frame, once a second
 */
#define _GNU_SOURCE
#include <vulkan/vulkan.h>
/* rtResolve(void) is defined in badaboom.c and called as rtResolve() from three renderers. This macro renames
 * the definition to rtResolve_void (the CPU path, kept as the fallback) and every call to rtResolve_ (below). */
static void rtResolve_(void);
#define rtResolve(...) rtResolve_##__VA_ARGS__(__VA_ARGS__)
#include "badaboom.c"
#undef rtResolve
#include "badaboom_rtx_spv.h"   /* RTX_TRACE_SPV[], RTX_UNPACK_SPV[] */

/* the frame block the shader reads (binding 0): every field is 64-bit, Q32.32 unless it is a count */
typedef struct{q32 cx,cy,cz,m00,m02,m10,m11,m12,m20,m21,m22,hw,hh,foc,pcx,pcy,pcz,pm[9],phw,phh,pfoc,
  lx,ly,lz,fr,fg,fb,fog0,fogk,amb[3],mux0,mux1,muz0,muz1,muyt;int64_t w,h,frame,inCh,mu,histOK,nOcc,spp,sunExact;q32 occ[RT_MAXOCC][4];}RtxP;
_Static_assert(sizeof(RTri)==17*8,"RTri must stay 17 x q32 for the shader");

typedef struct{VkBuffer b;VkDeviceMemory m;VkDeviceSize sz;void*p;VkDeviceAddress a;}GBuf;
enum{IO_FLG,IO_ZB,IO_NRM,IO_MAT,IO_WZ,IO_WN,IO_WC,IO_WA,IO_L,IO_Z,IO_SV,IO_CNT,IO_W,IO_N};
enum{HI_L,HI_Z,HI_SV,HI_CNT,HI_F,HI_N,HI_NN};
typedef struct{GBuf tri,vtx,as,scr;VkAccelerationStructureKHR h;int nt;const void*kt,*kn;uint64_t sum;}Blas;
static struct{
  int state;   /* 0 not tried yet, 1 running on the GPU, -1 off (CPU tracer) */
  VkInstance inst;VkPhysicalDevice pd;VkDevice dev;VkQueue q;uint32_t qf;VkPhysicalDeviceMemoryProperties mp;VkDeviceSize scrAlign;
  VkCommandPool pool;VkCommandBuffer cb;VkFence fence;
  VkDescriptorSetLayout dsl,udsl;VkPipelineLayout pl,upl;VkPipeline pipe,upipe;VkDescriptorPool dp;VkDescriptorSet ds,uds;
  PFN_vkGetAccelerationStructureBuildSizesKHR getSizes;PFN_vkCreateAccelerationStructureKHR createAS;PFN_vkDestroyAccelerationStructureKHR destroyAS;
  PFN_vkCmdBuildAccelerationStructuresKHR cmdBuild;PFN_vkGetAccelerationStructureDeviceAddressKHR asAddr;
  GBuf par,sky,dummy,io[IO_N],hi[HI_NN],ins,tas,tscr;VkAccelerationStructureKHR tlas;Blas bl[3];
  int W,H,skyOK,histOK,wasCh,spp,sunExact,stats,statsN;q32 pc[3],pm[9],phw,phh,pfoc;int64_t statsNs;uint32_t frame;
  q32 tHgt[NV*NV],tFloor[N*N],tTint[N*N],tLnz[N*N];uint8_t tType[N*N];int tKey;
  char name[VK_MAX_PHYSICAL_DEVICE_NAME_SIZE];
}G;

static int rtxFail(const char*what,VkResult r){
  fprintf(stderr,"badaboom_rtx: %s failed (VkResult %d), using the CPU tracer\n",what,(int)r);
  if(G.state>=0)toast("RTX OFF: CPU RAYTRACE",0xffff9f80,QI(3));
  G.state=-1;return 0;
}
#define VKC(call,what) do{VkResult r_=(call);if(r_!=VK_SUCCESS)return rtxFail(what,r_);}while(0)

static int memType(uint32_t bits,VkMemoryPropertyFlags want,VkMemoryPropertyFlags alt){
  for(uint32_t i=0;i<G.mp.memoryTypeCount;i++)if((bits>>i&1)&&(G.mp.memoryTypes[i].propertyFlags&want)==want)return (int)i;
  for(uint32_t i=0;i<G.mp.memoryTypeCount;i++)if((bits>>i&1)&&(G.mp.memoryTypes[i].propertyFlags&alt)==alt)return (int)i;
  return -1;
}
static void gFree(GBuf*g){
  if(!g->b)return;
  if(g->p)vkUnmapMemory(G.dev,g->m);
  vkDestroyBuffer(G.dev,g->b,NULL);vkFreeMemory(G.dev,g->m,NULL);memset(g,0,sizeof *g);
}
/* host 0: device-local, 1: host-visible (written by the CPU), 2: host-visible, cached if possible (read back) */
static int gMake(GBuf*g,VkDeviceSize sz,VkBufferUsageFlags use,int host){
  gFree(g);if(sz<256)sz=256;sz=(sz+255)&~(VkDeviceSize)255;
  const int addr=(use&(VK_BUFFER_USAGE_SHADER_DEVICE_ADDRESS_BIT|VK_BUFFER_USAGE_ACCELERATION_STRUCTURE_BUILD_INPUT_READ_ONLY_BIT_KHR|VK_BUFFER_USAGE_ACCELERATION_STRUCTURE_STORAGE_BIT_KHR))!=0;
  if(addr)use|=VK_BUFFER_USAGE_SHADER_DEVICE_ADDRESS_BIT;
  VkBufferCreateInfo bi={.sType=VK_STRUCTURE_TYPE_BUFFER_CREATE_INFO,.size=sz,.usage=use,.sharingMode=VK_SHARING_MODE_EXCLUSIVE};
  VKC(vkCreateBuffer(G.dev,&bi,NULL,&g->b),"vkCreateBuffer");
  VkMemoryRequirements mr;vkGetBufferMemoryRequirements(G.dev,g->b,&mr);
  const VkMemoryPropertyFlags HV=VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT|VK_MEMORY_PROPERTY_HOST_COHERENT_BIT;
  const int t=host==0?memType(mr.memoryTypeBits,VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT,0):
              host==1?memType(mr.memoryTypeBits,HV|VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT,HV):
                      memType(mr.memoryTypeBits,HV|VK_MEMORY_PROPERTY_HOST_CACHED_BIT,HV);
  if(t<0)return rtxFail("finding a memory type",VK_ERROR_OUT_OF_DEVICE_MEMORY);
  VkMemoryAllocateFlagsInfo fi={.sType=VK_STRUCTURE_TYPE_MEMORY_ALLOCATE_FLAGS_INFO,.flags=VK_MEMORY_ALLOCATE_DEVICE_ADDRESS_BIT};
  VkMemoryAllocateInfo ai={.sType=VK_STRUCTURE_TYPE_MEMORY_ALLOCATE_INFO,.pNext=addr?&fi:NULL,.allocationSize=mr.size,.memoryTypeIndex=(uint32_t)t};
  VKC(vkAllocateMemory(G.dev,&ai,NULL,&g->m),"vkAllocateMemory");
  VKC(vkBindBufferMemory(G.dev,g->b,g->m,0),"vkBindBufferMemory");
  g->sz=sz;
  if(host)VKC(vkMapMemory(G.dev,g->m,0,VK_WHOLE_SIZE,0,&g->p),"vkMapMemory");
  if(addr){VkBufferDeviceAddressInfo da={.sType=VK_STRUCTURE_TYPE_BUFFER_DEVICE_ADDRESS_INFO,.buffer=g->b};g->a=vkGetBufferDeviceAddress(G.dev,&da);}
  return 1;
}
static int gNeed(GBuf*g,VkDeviceSize sz,VkBufferUsageFlags use,int host){return g->b&&g->sz>=sz?1:gMake(g,sz,use,host);}

static void barrier(VkCommandBuffer cb){
  VkMemoryBarrier mb={.sType=VK_STRUCTURE_TYPE_MEMORY_BARRIER,.srcAccessMask=VK_ACCESS_MEMORY_WRITE_BIT,.dstAccessMask=VK_ACCESS_MEMORY_READ_BIT|VK_ACCESS_MEMORY_WRITE_BIT};
  vkCmdPipelineBarrier(cb,VK_PIPELINE_STAGE_ALL_COMMANDS_BIT,VK_PIPELINE_STAGE_ALL_COMMANDS_BIT,0,1,&mb,0,NULL,0,NULL);
}
static int cbBegin(void){
  VKC(vkResetCommandBuffer(G.cb,0),"vkResetCommandBuffer");
  VkCommandBufferBeginInfo bi={.sType=VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO,.flags=VK_COMMAND_BUFFER_USAGE_ONE_TIME_SUBMIT_BIT};
  VKC(vkBeginCommandBuffer(G.cb,&bi),"vkBeginCommandBuffer");return 1;
}
static int cbRun(void){
  VKC(vkEndCommandBuffer(G.cb),"vkEndCommandBuffer");
  VkSubmitInfo si={.sType=VK_STRUCTURE_TYPE_SUBMIT_INFO,.commandBufferCount=1,.pCommandBuffers=&G.cb};
  VKC(vkResetFences(G.dev,1,&G.fence),"vkResetFences");
  VKC(vkQueueSubmit(G.q,1,&si,G.fence),"vkQueueSubmit");
  VKC(vkWaitForFences(G.dev,1,&G.fence,VK_TRUE,UINT64_MAX),"vkWaitForFences");return 1;
}
static int mkPipe(const uint32_t*code,size_t bytes,VkDescriptorSetLayout dsl,uint32_t push,VkPipelineLayout*pl,VkPipeline*pp){
  VkShaderModuleCreateInfo si={.sType=VK_STRUCTURE_TYPE_SHADER_MODULE_CREATE_INFO,.codeSize=bytes,.pCode=code};VkShaderModule sm;
  VKC(vkCreateShaderModule(G.dev,&si,NULL,&sm),"vkCreateShaderModule");
  VkPushConstantRange pr={VK_SHADER_STAGE_COMPUTE_BIT,0,push};
  VkPipelineLayoutCreateInfo li={.sType=VK_STRUCTURE_TYPE_PIPELINE_LAYOUT_CREATE_INFO,.setLayoutCount=1,.pSetLayouts=&dsl,.pushConstantRangeCount=push?1:0,.pPushConstantRanges=&pr};
  VKC(vkCreatePipelineLayout(G.dev,&li,NULL,pl),"vkCreatePipelineLayout");
  VkComputePipelineCreateInfo ci={.sType=VK_STRUCTURE_TYPE_COMPUTE_PIPELINE_CREATE_INFO,.layout=*pl,
    .stage={.sType=VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_CREATE_INFO,.stage=VK_SHADER_STAGE_COMPUTE_BIT,.module=sm,.pName="main"}};
  VKC(vkCreateComputePipelines(G.dev,VK_NULL_HANDLE,1,&ci,NULL,pp),"vkCreateComputePipelines");
  vkDestroyShaderModule(G.dev,sm,NULL);return 1;
}
static int envInt(const char*k,int def,int lo,int hi){const char*v=getenv(k);return v&&*v?clampi(atoi(v),lo,hi):def;}

static int gpuInit(void){
  G.state=1;
  if(!envInt("BB_RTX",1,0,1)){G.state=-1;fprintf(stderr,"badaboom_rtx: BB_RTX=0, using the CPU tracer\n");return 0;}
  G.spp=envInt("BB_RTX_SPP",4,1,64);G.sunExact=!envInt("BB_RTX_SUNCACHE",0,0,1);G.stats=envInt("BB_RTX_STATS",0,0,1);
  VkApplicationInfo app={.sType=VK_STRUCTURE_TYPE_APPLICATION_INFO,.pApplicationName="badaboom_rtx",.apiVersion=VK_API_VERSION_1_2};
  VkInstanceCreateInfo ii={.sType=VK_STRUCTURE_TYPE_INSTANCE_CREATE_INFO,.pApplicationInfo=&app};
  VKC(vkCreateInstance(&ii,NULL,&G.inst),"vkCreateInstance (is a Vulkan driver installed?)");
  uint32_t n=0;vkEnumeratePhysicalDevices(G.inst,&n,NULL);if(!n)return rtxFail("finding a Vulkan GPU",VK_ERROR_INITIALIZATION_FAILED);
  VkPhysicalDevice pds[16];if(n>16)n=16;vkEnumeratePhysicalDevices(G.inst,&n,pds);
  const char*want[]={VK_KHR_ACCELERATION_STRUCTURE_EXTENSION_NAME,VK_KHR_RAY_QUERY_EXTENSION_NAME,VK_KHR_DEFERRED_HOST_OPERATIONS_EXTENSION_NAME};
  int best=-1,bestScore=-1;const int pick=envInt("BB_RTX_DEVICE",-1,-1,15);
  for(uint32_t i=0;i<n;i++){
    VkPhysicalDeviceProperties pr;vkGetPhysicalDeviceProperties(pds[i],&pr);
    uint32_t ne=0;vkEnumerateDeviceExtensionProperties(pds[i],NULL,&ne,NULL);VkExtensionProperties*ex=malloc(sizeof *ex*(ne?ne:1));vkEnumerateDeviceExtensionProperties(pds[i],NULL,&ne,ex);
    int has=0;for(int w=0;w<3;w++)for(uint32_t e=0;e<ne;e++)if(!strcmp(ex[e].extensionName,want[w])){has++;break;}free(ex);
    fprintf(stderr,"badaboom_rtx: GPU %u: %s%s\n",i,pr.deviceName,has==3?"":" (no ray queries)");
    if(has<3||pr.apiVersion<VK_API_VERSION_1_2)continue;
    const int s=pick==(int)i?100:pr.deviceType==VK_PHYSICAL_DEVICE_TYPE_DISCRETE_GPU?3:pr.deviceType==VK_PHYSICAL_DEVICE_TYPE_INTEGRATED_GPU?2:1;
    if(s>bestScore){bestScore=s;best=(int)i;}
  }
  if(best<0)return rtxFail("finding a GPU with VK_KHR_ray_query",VK_ERROR_FEATURE_NOT_PRESENT);
  G.pd=pds[best];
  {VkPhysicalDeviceProperties pr;vkGetPhysicalDeviceProperties(G.pd,&pr);snprintf(G.name,sizeof G.name,"%s",pr.deviceName);}
  vkGetPhysicalDeviceMemoryProperties(G.pd,&G.mp);
  {VkPhysicalDeviceAccelerationStructurePropertiesKHR ap={.sType=VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_ACCELERATION_STRUCTURE_PROPERTIES_KHR};
   VkPhysicalDeviceProperties2 p2={.sType=VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_PROPERTIES_2,.pNext=&ap};vkGetPhysicalDeviceProperties2(G.pd,&p2);
   G.scrAlign=ap.minAccelerationStructureScratchOffsetAlignment?ap.minAccelerationStructureScratchOffsetAlignment:256;}
  {uint32_t nq=0;vkGetPhysicalDeviceQueueFamilyProperties(G.pd,&nq,NULL);VkQueueFamilyProperties qp[32];if(nq>32)nq=32;vkGetPhysicalDeviceQueueFamilyProperties(G.pd,&nq,qp);
   G.qf=UINT32_MAX;for(uint32_t i=0;i<nq;i++)if(qp[i].queueFlags&VK_QUEUE_COMPUTE_BIT){G.qf=i;break;}
   if(G.qf==UINT32_MAX)return rtxFail("finding a compute queue",VK_ERROR_FEATURE_NOT_PRESENT);}
  VkPhysicalDeviceRayQueryFeaturesKHR rq={.sType=VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_RAY_QUERY_FEATURES_KHR,.rayQuery=VK_TRUE};
  VkPhysicalDeviceAccelerationStructureFeaturesKHR as={.sType=VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_ACCELERATION_STRUCTURE_FEATURES_KHR,.pNext=&rq,.accelerationStructure=VK_TRUE};
  VkPhysicalDeviceVulkan12Features v12={.sType=VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_VULKAN_1_2_FEATURES,.pNext=&as,.bufferDeviceAddress=VK_TRUE};
  VkPhysicalDeviceFeatures2 f2={.sType=VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_FEATURES_2,.pNext=&v12,.features={.shaderInt64=VK_TRUE}};
  /* the queue priority is the one float Vulkan insists on: 1.0f, written as its IEEE bits */
  static const uint32_t ONE_F32=0x3f800000u;
  VkDeviceQueueCreateInfo qi={.sType=VK_STRUCTURE_TYPE_DEVICE_QUEUE_CREATE_INFO,.queueFamilyIndex=G.qf,.queueCount=1,.pQueuePriorities=(const void*)&ONE_F32};
  VkDeviceCreateInfo di={.sType=VK_STRUCTURE_TYPE_DEVICE_CREATE_INFO,.pNext=&f2,.queueCreateInfoCount=1,.pQueueCreateInfos=&qi,.enabledExtensionCount=3,.ppEnabledExtensionNames=want};
  VKC(vkCreateDevice(G.pd,&di,NULL,&G.dev),"vkCreateDevice");
  vkGetDeviceQueue(G.dev,G.qf,0,&G.q);
  G.getSizes=(PFN_vkGetAccelerationStructureBuildSizesKHR)vkGetDeviceProcAddr(G.dev,"vkGetAccelerationStructureBuildSizesKHR");
  G.createAS=(PFN_vkCreateAccelerationStructureKHR)vkGetDeviceProcAddr(G.dev,"vkCreateAccelerationStructureKHR");
  G.destroyAS=(PFN_vkDestroyAccelerationStructureKHR)vkGetDeviceProcAddr(G.dev,"vkDestroyAccelerationStructureKHR");
  G.cmdBuild=(PFN_vkCmdBuildAccelerationStructuresKHR)vkGetDeviceProcAddr(G.dev,"vkCmdBuildAccelerationStructuresKHR");
  G.asAddr=(PFN_vkGetAccelerationStructureDeviceAddressKHR)vkGetDeviceProcAddr(G.dev,"vkGetAccelerationStructureDeviceAddressKHR");
  if(!G.getSizes||!G.createAS||!G.destroyAS||!G.cmdBuild||!G.asAddr)return rtxFail("loading the ray tracing entry points",VK_ERROR_EXTENSION_NOT_PRESENT);
  VkCommandPoolCreateInfo pi={.sType=VK_STRUCTURE_TYPE_COMMAND_POOL_CREATE_INFO,.flags=VK_COMMAND_POOL_CREATE_RESET_COMMAND_BUFFER_BIT,.queueFamilyIndex=G.qf};
  VKC(vkCreateCommandPool(G.dev,&pi,NULL,&G.pool),"vkCreateCommandPool");
  VkCommandBufferAllocateInfo ca={.sType=VK_STRUCTURE_TYPE_COMMAND_BUFFER_ALLOCATE_INFO,.commandPool=G.pool,.level=VK_COMMAND_BUFFER_LEVEL_PRIMARY,.commandBufferCount=1};
  VKC(vkAllocateCommandBuffers(G.dev,&ca,&G.cb),"vkAllocateCommandBuffers");
  VkFenceCreateInfo fc={.sType=VK_STRUCTURE_TYPE_FENCE_CREATE_INFO};VKC(vkCreateFence(G.dev,&fc,NULL,&G.fence),"vkCreateFence");
  /* descriptor layouts: the trace pass (binding 1 = the TLAS, the rest storage buffers), and the unpack kernel */
  VkDescriptorSetLayoutBinding b[25];
  for(int i=0;i<25;i++)b[i]=(VkDescriptorSetLayoutBinding){(uint32_t)i,i==1?VK_DESCRIPTOR_TYPE_ACCELERATION_STRUCTURE_KHR:VK_DESCRIPTOR_TYPE_STORAGE_BUFFER,1,VK_SHADER_STAGE_COMPUTE_BIT,NULL};
  VkDescriptorSetLayoutCreateInfo dl={.sType=VK_STRUCTURE_TYPE_DESCRIPTOR_SET_LAYOUT_CREATE_INFO,.bindingCount=25,.pBindings=b};
  VKC(vkCreateDescriptorSetLayout(G.dev,&dl,NULL,&G.dsl),"vkCreateDescriptorSetLayout");
  for(int i=0;i<2;i++)b[i]=(VkDescriptorSetLayoutBinding){(uint32_t)i,VK_DESCRIPTOR_TYPE_STORAGE_BUFFER,1,VK_SHADER_STAGE_COMPUTE_BIT,NULL};
  dl.bindingCount=2;VKC(vkCreateDescriptorSetLayout(G.dev,&dl,NULL,&G.udsl),"vkCreateDescriptorSetLayout");
  VkDescriptorPoolSize ps[2]={{VK_DESCRIPTOR_TYPE_STORAGE_BUFFER,32},{VK_DESCRIPTOR_TYPE_ACCELERATION_STRUCTURE_KHR,2}};
  VkDescriptorPoolCreateInfo dpi={.sType=VK_STRUCTURE_TYPE_DESCRIPTOR_POOL_CREATE_INFO,.maxSets=2,.poolSizeCount=2,.pPoolSizes=ps};
  VKC(vkCreateDescriptorPool(G.dev,&dpi,NULL,&G.dp),"vkCreateDescriptorPool");
  VkDescriptorSetAllocateInfo da={.sType=VK_STRUCTURE_TYPE_DESCRIPTOR_SET_ALLOCATE_INFO,.descriptorPool=G.dp,.descriptorSetCount=1,.pSetLayouts=&G.dsl};
  VKC(vkAllocateDescriptorSets(G.dev,&da,&G.ds),"vkAllocateDescriptorSets");
  da.pSetLayouts=&G.udsl;VKC(vkAllocateDescriptorSets(G.dev,&da,&G.uds),"vkAllocateDescriptorSets");
  if(!mkPipe(RTX_TRACE_SPV,sizeof RTX_TRACE_SPV,G.dsl,0,&G.pl,&G.pipe))return 0;
  if(!mkPipe(RTX_UNPACK_SPV,sizeof RTX_UNPACK_SPV,G.udsl,4,&G.upl,&G.upipe))return 0;
  if(!gMake(&G.par,sizeof(RtxP),VK_BUFFER_USAGE_STORAGE_BUFFER_BIT,1))return 0;
  if(!gMake(&G.dummy,256,VK_BUFFER_USAGE_STORAGE_BUFFER_BIT,0))return 0;
  if(!gMake(&G.sky,(VkDeviceSize)LSKW*LSKH*4,VK_BUFFER_USAGE_STORAGE_BUFFER_BIT,1))return 0;
  G.tKey=-1;G.wasCh=-1;
  fprintf(stderr,"badaboom_rtx: tracing on %s, %d sample%s per pixel per frame%s\n",G.name,G.spp,G.spp>1?"s":"",G.sunExact?"":", cached bounce sun");
  char t[300];snprintf(t,sizeof t,"RTX ON: %s",G.name);for(char*c=t;*c;c++)if(*c>='a'&&*c<='z')*c-=32;toast(t,0xff8fff9f,QI(3));
  return 1;
}

/* one BVH (terrain, statics or Chambord) -> GPU triangles + a bottom-level acceleration structure */
static int blasBuild(Blas*B,const BVH*bv){
  B->nt=bv->nt;B->kt=bv->t;B->kn=bv->nd;
  if(B->h){G.destroyAS(G.dev,B->h,NULL);B->h=VK_NULL_HANDLE;}
  if(bv->nt<=0)return 1;
  const uint32_t n=(uint32_t)bv->nt;const VkDeviceSize tb=sizeof(RTri)*(VkDeviceSize)n,vb=36*(VkDeviceSize)n;
  GBuf st={0};
  if(!gMake(&st,tb,VK_BUFFER_USAGE_TRANSFER_SRC_BIT,1))return 0;
  memcpy(st.p,bv->t,(size_t)tb);
  if(!gNeed(&B->tri,tb,VK_BUFFER_USAGE_STORAGE_BUFFER_BIT|VK_BUFFER_USAGE_TRANSFER_DST_BIT,0))return 0;
  if(!gNeed(&B->vtx,vb,VK_BUFFER_USAGE_STORAGE_BUFFER_BIT|VK_BUFFER_USAGE_ACCELERATION_STRUCTURE_BUILD_INPUT_READ_ONLY_BIT_KHR,0))return 0;
  VkAccelerationStructureGeometryKHR geo={.sType=VK_STRUCTURE_TYPE_ACCELERATION_STRUCTURE_GEOMETRY_KHR,.geometryType=VK_GEOMETRY_TYPE_TRIANGLES_KHR,.flags=VK_GEOMETRY_OPAQUE_BIT_KHR,
    .geometry.triangles={.sType=VK_STRUCTURE_TYPE_ACCELERATION_STRUCTURE_GEOMETRY_TRIANGLES_DATA_KHR,.vertexFormat=VK_FORMAT_R32G32B32_SFLOAT,
      .vertexData.deviceAddress=B->vtx.a,.vertexStride=12,.maxVertex=n*3-1,.indexType=VK_INDEX_TYPE_NONE_KHR}};
  VkAccelerationStructureBuildGeometryInfoKHR bi={.sType=VK_STRUCTURE_TYPE_ACCELERATION_STRUCTURE_BUILD_GEOMETRY_INFO_KHR,.type=VK_ACCELERATION_STRUCTURE_TYPE_BOTTOM_LEVEL_KHR,
    .flags=VK_BUILD_ACCELERATION_STRUCTURE_PREFER_FAST_TRACE_BIT_KHR,.mode=VK_BUILD_ACCELERATION_STRUCTURE_MODE_BUILD_KHR,.geometryCount=1,.pGeometries=&geo};
  VkAccelerationStructureBuildSizesInfoKHR sz={.sType=VK_STRUCTURE_TYPE_ACCELERATION_STRUCTURE_BUILD_SIZES_INFO_KHR};
  G.getSizes(G.dev,VK_ACCELERATION_STRUCTURE_BUILD_TYPE_DEVICE_KHR,&bi,&n,&sz);
  if(!gNeed(&B->as,sz.accelerationStructureSize,VK_BUFFER_USAGE_ACCELERATION_STRUCTURE_STORAGE_BIT_KHR,0))return 0;
  if(!gNeed(&B->scr,sz.buildScratchSize+G.scrAlign,VK_BUFFER_USAGE_STORAGE_BUFFER_BIT|VK_BUFFER_USAGE_SHADER_DEVICE_ADDRESS_BIT,0))return 0;
  VkAccelerationStructureCreateInfoKHR ci={.sType=VK_STRUCTURE_TYPE_ACCELERATION_STRUCTURE_CREATE_INFO_KHR,.buffer=B->as.b,.size=sz.accelerationStructureSize,.type=VK_ACCELERATION_STRUCTURE_TYPE_BOTTOM_LEVEL_KHR};
  VKC(G.createAS(G.dev,&ci,NULL,&B->h),"vkCreateAccelerationStructureKHR");
  bi.dstAccelerationStructure=B->h;bi.scratchData.deviceAddress=(B->scr.a+G.scrAlign-1)&~(G.scrAlign-1);
  VkDescriptorBufferInfo db[2]={{B->tri.b,0,VK_WHOLE_SIZE},{B->vtx.b,0,VK_WHOLE_SIZE}};
  VkWriteDescriptorSet wr[2];for(int i=0;i<2;i++)wr[i]=(VkWriteDescriptorSet){.sType=VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET,.dstSet=G.uds,.dstBinding=(uint32_t)i,.descriptorCount=1,.descriptorType=VK_DESCRIPTOR_TYPE_STORAGE_BUFFER,.pBufferInfo=&db[i]};
  vkUpdateDescriptorSets(G.dev,2,wr,0,NULL);
  if(!cbBegin())return 0;
  VkBufferCopy cp={0,0,tb};vkCmdCopyBuffer(G.cb,st.b,B->tri.b,1,&cp);barrier(G.cb);
  vkCmdBindPipeline(G.cb,VK_PIPELINE_BIND_POINT_COMPUTE,G.upipe);
  vkCmdBindDescriptorSets(G.cb,VK_PIPELINE_BIND_POINT_COMPUTE,G.upl,0,1,&G.uds,0,NULL);
  vkCmdPushConstants(G.cb,G.upl,VK_SHADER_STAGE_COMPUTE_BIT,0,4,&n);
  const uint32_t groups=(n+63)/64;vkCmdDispatch(G.cb,groups<65535?groups:65535,(groups+65534)/65535,1);barrier(G.cb);
  const VkAccelerationStructureBuildRangeInfoKHR range={n,0,0,0},*rp=&range;
  G.cmdBuild(G.cb,1,&bi,&rp);barrier(G.cb);
  const int ok=cbRun();gFree(&st);return ok;
}
/* the top level: one instance per non-empty BLAS, instance mask 1 << k picks it in the shader */
static int tlasBuild(void){
  if(G.tlas){G.destroyAS(G.dev,G.tlas,NULL);G.tlas=VK_NULL_HANDLE;}
  if(!gNeed(&G.ins,sizeof(VkAccelerationStructureInstanceKHR)*3,VK_BUFFER_USAGE_ACCELERATION_STRUCTURE_BUILD_INPUT_READ_ONLY_BIT_KHR,1))return 0;
  VkAccelerationStructureInstanceKHR*in=G.ins.p;uint32_t ni=0;
  static const uint32_t ONE_F32=0x3f800000u;   /* identity transform, as IEEE bits */
  for(int k=0;k<3;k++){if(!G.bl[k].h)continue;
    VkAccelerationStructureInstanceKHR x;memset(&x,0,sizeof x);
    for(int r=0;r<3;r++)memcpy(&x.transform.matrix[r][r],&ONE_F32,4);
    x.instanceCustomIndex=(uint32_t)k;x.mask=1u<<k;x.flags=VK_GEOMETRY_INSTANCE_TRIANGLE_FACING_CULL_DISABLE_BIT_KHR;
    VkAccelerationStructureDeviceAddressInfoKHR ai={.sType=VK_STRUCTURE_TYPE_ACCELERATION_STRUCTURE_DEVICE_ADDRESS_INFO_KHR,.accelerationStructure=G.bl[k].h};
    x.accelerationStructureReference=G.asAddr(G.dev,&ai);in[ni++]=x;}
  VkAccelerationStructureGeometryKHR geo={.sType=VK_STRUCTURE_TYPE_ACCELERATION_STRUCTURE_GEOMETRY_KHR,.geometryType=VK_GEOMETRY_TYPE_INSTANCES_KHR,
    .geometry.instances={.sType=VK_STRUCTURE_TYPE_ACCELERATION_STRUCTURE_GEOMETRY_INSTANCES_DATA_KHR,.data.deviceAddress=G.ins.a}};
  VkAccelerationStructureBuildGeometryInfoKHR bi={.sType=VK_STRUCTURE_TYPE_ACCELERATION_STRUCTURE_BUILD_GEOMETRY_INFO_KHR,.type=VK_ACCELERATION_STRUCTURE_TYPE_TOP_LEVEL_KHR,
    .flags=VK_BUILD_ACCELERATION_STRUCTURE_PREFER_FAST_TRACE_BIT_KHR,.mode=VK_BUILD_ACCELERATION_STRUCTURE_MODE_BUILD_KHR,.geometryCount=1,.pGeometries=&geo};
  VkAccelerationStructureBuildSizesInfoKHR sz={.sType=VK_STRUCTURE_TYPE_ACCELERATION_STRUCTURE_BUILD_SIZES_INFO_KHR};
  const uint32_t three=3;G.getSizes(G.dev,VK_ACCELERATION_STRUCTURE_BUILD_TYPE_DEVICE_KHR,&bi,&three,&sz);
  if(!gNeed(&G.tas,sz.accelerationStructureSize,VK_BUFFER_USAGE_ACCELERATION_STRUCTURE_STORAGE_BIT_KHR,0))return 0;
  if(!gNeed(&G.tscr,sz.buildScratchSize+G.scrAlign,VK_BUFFER_USAGE_STORAGE_BUFFER_BIT|VK_BUFFER_USAGE_SHADER_DEVICE_ADDRESS_BIT,0))return 0;
  VkAccelerationStructureCreateInfoKHR ci={.sType=VK_STRUCTURE_TYPE_ACCELERATION_STRUCTURE_CREATE_INFO_KHR,.buffer=G.tas.b,.size=sz.accelerationStructureSize,.type=VK_ACCELERATION_STRUCTURE_TYPE_TOP_LEVEL_KHR};
  VKC(G.createAS(G.dev,&ci,NULL,&G.tlas),"vkCreateAccelerationStructureKHR (top level)");
  bi.dstAccelerationStructure=G.tlas;bi.scratchData.deviceAddress=(G.tscr.a+G.scrAlign-1)&~(G.scrAlign-1);
  if(!cbBegin())return 0;
  const VkAccelerationStructureBuildRangeInfoKHR range={ni,0,0,0},*rp=&range;
  G.cmdBuild(G.cb,1,&bi,&rp);barrier(G.cb);
  return cbRun();
}
/* cheap change detector for a triangle list: its pointers, its count and a sample of its contents */
static uint64_t triSum(const BVH*b){
  uint64_t h=1469598103934665603ull;if(!b->t||b->nt<=0)return h;
  const int step=b->nt>256?b->nt/256:1;
  for(int i=0;i<b->nt;i+=step){const uint64_t*w=(const uint64_t*)&b->t[i];for(int k=0;k<15;k++)h=(h^w[k])*1099511628211ull;}
  return h;
}
static int blasSync(int k,const BVH*bv,int force){
  Blas*B=&G.bl[k];
  if(!bv->nd&&bv->nt>0)return 0;   /* not built yet */
  const uint64_t s=triSum(bv);
  if(!force&&B->kt==bv->t&&B->kn==bv->nd&&B->nt==bv->nt&&B->sum==s)return 0;
  B->sum=s;return blasBuild(B,bv)?1:-1;
}
static int terrainChanged(void){
  int c=G.tKey!=1||memcmp(G.tHgt,hgt,sizeof hgt)||memcmp(G.tFloor,floorH,sizeof floorH)||memcmp(G.tType,ctype,sizeof ctype)||memcmp(G.tTint,ctint,sizeof ctint)||memcmp(G.tLnz,lnz,sizeof lnz);
  if(c){memcpy(G.tHgt,hgt,sizeof hgt);memcpy(G.tFloor,floorH,sizeof floorH);memcpy(G.tType,ctype,sizeof ctype);memcpy(G.tTint,ctint,sizeof ctint);memcpy(G.tLnz,lnz,sizeof lnz);G.tKey=1;}
  return c;
}
static int ioResize(void){
  const VkDeviceSize n=(VkDeviceSize)W*H,b4=(n+3)&~(VkDeviceSize)3;
  const VkBufferUsageFlags S=VK_BUFFER_USAGE_STORAGE_BUFFER_BIT,ST=S|VK_BUFFER_USAGE_TRANSFER_SRC_BIT,DT=S|VK_BUFFER_USAGE_TRANSFER_DST_BIT;
  const VkDeviceSize isz[IO_N]={b4,8*n,24*n,b4,8*n,24*n,4*n,b4, 24*n,8*n,8*n,4*n,32*n};
  for(int i=0;i<IO_N;i++)if(!gMake(&G.io[i],isz[i],(i==IO_FLG||i==IO_NRM||i>=IO_L)?ST:S,i>=IO_L?2:1))return 0;
  const VkDeviceSize hsz[HI_NN]={24*n,8*n,8*n,4*n,b4,24*n};
  for(int i=0;i<HI_NN;i++)if(!gMake(&G.hi[i],hsz[i],DT,0))return 0;
  G.W=W;G.H=H;G.histOK=0;return 1;
}
/* Chambord relief: CPU, all cores, after the GPU has written rtSv and rtZ (it reads both) */
static void*rtxDetailWorker(void*p){const int k=(int)(intptr_t)p;for(int y=k;y<H;y+=rtNT)for(int x=0;x<W;x++)rtDetailPixel(x,y);return NULL;}
static void rtxDetail(void){
  pthread_t th[32];int ok[32]={0};
  for(int k=1;k<rtNT;k++)ok[k]=!pthread_create(&th[k],NULL,rtxDetailWorker,(void*)(intptr_t)k);
  rtxDetailWorker((void*)(intptr_t)0);
  for(int k=1;k<rtNT;k++){if(ok[k])pthread_join(th[k],NULL);else rtxDetailWorker((void*)(intptr_t)k);}
}
static int64_t nsNow(void){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return (int64_t)t.tv_sec*1000000000+t.tv_nsec;}

static int rtxFrame(void){
  /* the CPU path's prologue: sky average, thread count, occluders (badaboom.c rtResolve) */
  if(!rtSkyAmbOK&&LSKY)rtSkyAverage();
  if(rtNT<=1){const long c=sysconf(_SC_NPROCESSORS_ONLN);rtNT=QT(clampd(c>0?QI(c):QI(1),QI(1),QI(32)));}
  if(inCh!=G.wasCh){G.histOK=0;G.wasCh=inCh;}
  rtHistOK=0;rtWasCh=inCh;   /* the CPU history is not kept: if the GPU stops, the CPU tracer starts fresh */
  nOcc=0;int rebuilt=0,r;
  if(inCh){if(!bvK.nd)chBuildBVH();
    const q32 bh[3]={QL(45,100),QL(95,100),QL(138,100)},br[3]={QL(2,10),QL(24,100),QL(17,100)},k=QI(1)-QM(PL.ch,QL(35,100));
    for(int s=0;s<3;s++){occ[nOcc][0]=PL.x;occ[nOcc][1]=(PL.y+QM(bh[s],k));occ[nOcc][2]=PL.z;occ[nOcc][3]=br[s];nOcc++;}
    if((r=blasSync(2,&bvK,0))<0)return 0;
    rebuilt|=r;}
  else{
    const int tc=terrainChanged();
    rtPrepareScene();
    if((r=blasSync(0,&bvT,tc))<0)return 0;
    rebuilt|=r;
    if((r=blasSync(1,&bvS,0))<0)return 0;
    rebuilt|=r;
    for(int i=0;i<nDrones&&nOcc<RT_MAXOCC;i++){const Drone*d=&drones[i];occ[nOcc][0]=d->x;occ[nOcc][1]=d->y;occ[nOcc][2]=d->z;occ[nOcc][3]=(QM(QM(d->cfg->rad,d->cfg->scale),QL(55,100)));nOcc++;}
    if(gstate!=GS_MENU){const q32 bh[3]={QL(45,100),QL(95,100),QL(138,100)},br[3]={QL(2,10),QL(24,100),QL(17,100)},k=PL.alive?QI(1)-QM(PL.ch,QL(35,100)):QL(3,10);
      for(int s=0;s<3&&nOcc<RT_MAXOCC;s++){occ[nOcc][0]=PL.x;occ[nOcc][1]=(PL.y+QM(bh[s],k));occ[nOcc][2]=PL.z;occ[nOcc][3]=br[s];nOcc++;}}
  }
  if((rebuilt||!G.tlas)&&!tlasBuild())return 0;
  if((W!=G.W||H!=G.H)&&!ioResize())return 0;
  if(!G.skyOK&&LSKY){memcpy(G.sky.p,LSKY,(size_t)LSKW*LSKH*4);G.skyOK=1;}
  rtFrame++;G.frame++;
  RtxP*P=G.par.p;memset(P,0,sizeof *P);
  P->cx=CX;P->cy=CY;P->cz=CZ;P->m00=M00;P->m02=M02;P->m10=M10;P->m11=M11;P->m12=M12;P->m20=M20;P->m21=M21;P->m22=M22;P->hw=HW;P->hh=HH;P->foc=FOC;
  P->pcx=G.pc[0];P->pcy=G.pc[1];P->pcz=G.pc[2];memcpy(P->pm,G.pm,sizeof G.pm);P->phw=G.phw;P->phh=G.phh;P->pfoc=G.pfoc;
  P->lx=LX;P->ly=LY;P->lz=LZ;P->fr=FR;P->fg=FG;P->fb=FB;P->fog0=FOG0;P->fogk=FOGK;memcpy(P->amb,rtSkyAmb,sizeof P->amb);
  P->mux0=MUX0;P->mux1=MUX1;P->muz0=MUZ0;P->muz1=MUZ1;P->muyt=MUYT;
  P->w=W;P->h=H;P->frame=rtFrame;P->inCh=inCh;P->mu=peace&&muOn;P->histOK=G.histOK;P->nOcc=nOcc;P->spp=G.spp;P->sunExact=G.sunExact;memcpy(P->occ,occ,sizeof(q32)*4*(size_t)nOcc);
  const size_t n=(size_t)W*H;
  memcpy(G.io[IO_FLG].p,gFlg,n);memcpy(G.io[IO_ZB].p,zb,8*n);memcpy(G.io[IO_NRM].p,gNrm,24*n);memcpy(G.io[IO_MAT].p,gMat,n);
  memcpy(G.io[IO_WZ].p,gWz,8*n);memcpy(G.io[IO_WN].p,gWn,24*n);memcpy(G.io[IO_WC].p,gWc,4*n);memcpy(G.io[IO_WA].p,gWa,n);
  /* bindings, in badaboom_rtx.comp's order */
  VkDescriptorBufferInfo db[25];VkWriteDescriptorSet wr[25];
  const GBuf*bufs[25]={&G.par,NULL,G.bl[0].h?&G.bl[0].tri:&G.dummy,G.bl[1].h?&G.bl[1].tri:&G.dummy,G.bl[2].h?&G.bl[2].tri:&G.dummy,&G.sky,
    &G.io[IO_FLG],&G.io[IO_ZB],&G.io[IO_NRM],&G.io[IO_MAT],&G.io[IO_WZ],&G.io[IO_WN],&G.io[IO_WC],&G.io[IO_WA],
    &G.io[IO_L],&G.io[IO_Z],&G.io[IO_SV],&G.io[IO_CNT],&G.io[IO_W],&G.hi[HI_L],&G.hi[HI_Z],&G.hi[HI_SV],&G.hi[HI_CNT],&G.hi[HI_F],&G.hi[HI_N]};
  VkWriteDescriptorSetAccelerationStructureKHR wa={.sType=VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET_ACCELERATION_STRUCTURE_KHR,.accelerationStructureCount=1,.pAccelerationStructures=&G.tlas};
  for(int i=0;i<25;i++){
    wr[i]=(VkWriteDescriptorSet){.sType=VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET,.dstSet=G.ds,.dstBinding=(uint32_t)i,.descriptorCount=1};
    if(i==1){wr[i].descriptorType=VK_DESCRIPTOR_TYPE_ACCELERATION_STRUCTURE_KHR;wr[i].pNext=&wa;}
    else{db[i]=(VkDescriptorBufferInfo){bufs[i]->b,0,VK_WHOLE_SIZE};wr[i].descriptorType=VK_DESCRIPTOR_TYPE_STORAGE_BUFFER;wr[i].pBufferInfo=&db[i];}
  }
  vkUpdateDescriptorSets(G.dev,25,wr,0,NULL);
  const int64_t t0=nsNow();
  if(!cbBegin())return 0;
  vkCmdBindPipeline(G.cb,VK_PIPELINE_BIND_POINT_COMPUTE,G.pipe);
  vkCmdBindDescriptorSets(G.cb,VK_PIPELINE_BIND_POINT_COMPUTE,G.pl,0,1,&G.ds,0,NULL);
  vkCmdDispatch(G.cb,(uint32_t)(W+7)/8,(uint32_t)(H+7)/8,1);
  barrier(G.cb);
  /* this frame becomes the history, on the GPU */
  {const VkBufferCopy c24={0,0,24*n},c8={0,0,8*n},c4={0,0,4*n},c1={0,0,(n+3)&~(size_t)3};
   vkCmdCopyBuffer(G.cb,G.io[IO_L].b,G.hi[HI_L].b,1,&c24);vkCmdCopyBuffer(G.cb,G.io[IO_Z].b,G.hi[HI_Z].b,1,&c8);vkCmdCopyBuffer(G.cb,G.io[IO_SV].b,G.hi[HI_SV].b,1,&c8);
   vkCmdCopyBuffer(G.cb,G.io[IO_CNT].b,G.hi[HI_CNT].b,1,&c4);vkCmdCopyBuffer(G.cb,G.io[IO_FLG].b,G.hi[HI_F].b,1,&c1);vkCmdCopyBuffer(G.cb,G.io[IO_NRM].b,G.hi[HI_N].b,1,&c24);}
  {VkMemoryBarrier mb={.sType=VK_STRUCTURE_TYPE_MEMORY_BARRIER,.srcAccessMask=VK_ACCESS_MEMORY_WRITE_BIT,.dstAccessMask=VK_ACCESS_HOST_READ_BIT};
   vkCmdPipelineBarrier(G.cb,VK_PIPELINE_STAGE_ALL_COMMANDS_BIT,VK_PIPELINE_STAGE_HOST_BIT,0,1,&mb,0,NULL,0,NULL);}
  if(!cbRun())return 0;
  if(G.stats){G.statsNs+=nsNow()-t0;if(++G.statsN>=30){const int64_t us=G.statsNs/G.statsN/1000;
    fprintf(stderr,"badaboom_rtx: %dx%d, %d spp: GPU trace %d.%02d ms/frame\n",W,H,G.spp,(int)(us/1000),(int)(us%1000/10));G.statsN=0;G.statsNs=0;}}
  memcpy(rtL,G.io[IO_L].p,24*n);memcpy(rtZ,G.io[IO_Z].p,8*n);memcpy(rtSv,G.io[IO_SV].p,8*n);memcpy(rtW,G.io[IO_W].p,32*n);
  {const uint32_t*c=G.io[IO_CNT].p;for(size_t i=0;i<n;i++)rtCnt[i]=(uint8_t)c[i];}
  G.pc[0]=CX;G.pc[1]=CY;G.pc[2]=CZ;G.pm[0]=M00;G.pm[1]=0;G.pm[2]=M02;G.pm[3]=M10;G.pm[4]=M11;G.pm[5]=M12;G.pm[6]=M20;G.pm[7]=M21;G.pm[8]=M22;G.phw=HW;G.phh=HH;G.pfoc=FOC;G.histOK=1;
  if(inCh)rtxDetail();
  rtRun(1);
  return 1;
}
static void rtResolve_(void){
  if(G.state==0)gpuInit();
  if(G.state>0&&rtxFrame())return;
  rtResolve_void();
}
