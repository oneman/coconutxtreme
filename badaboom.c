/*
 * BADABOOM · Steppe Run — native Linux port of badaboom.html
 *
 * A pure software 3D renderer (scanline rasterizer, z-buffer, near clipping,
 * 6 render styles, one of them a path tracer) blitted to an X11 window with libxcb (MIT-SHM when the
 * server has it, plain PutImage otherwise), with all sound synthesized and
 * played through PipeWire. One file, no other assets.
 *
 * Build:
 *   cc -O2 -o badaboom badaboom.c $(pkg-config --cflags --libs xcb xcb-shm libpipewire-0.3) -lm -lpthread
 * Packages: Debian/Ubuntu  libxcb1-dev libxcb-shm0-dev libpipewire-0.3-dev
 *           Fedora         libxcb-devel pipewire-devel
 *           Arch           libxcb pipewire
 * Run:
 *   ./badaboom [--fullscreen] [--size WxH] [--res 160..800] [--renderer 1-6] [--fps N, 0 = uncapped]
 *
 * Controls are the browser version's: WASD move, mouse look, Shift sprint,
 * Space jump / climb out, C crouch, click or F shotgun, R reload, V 1st/3rd
 * person, 1-6 renderer (5 = LUSH, 6 = RAYTRACE), [ ] resolution, M mute, Esc pause. Native extras:
 * F11 fullscreen, Ctrl+Q quit. Without a PipeWire daemon the game runs silent.
 *
 * P switches to PEACE: the drones fly home and overgrown dachas appear across the
 * steppe, with fruit trees, berry bushes, vegetable beds, bees, hens, a cat, wells
 * and samovars, and off-duty soldiers gardening. F or click picks, waters, talks,
 * sits; R eats from your basket; gardeners trade honey for what they ask for.
 * Herds roam the fields: mammoths (ride one), cows (milk), sheep (shear), llamas,
 * emus (they follow you for sunflower seeds), dogs, cats and flocks of songbirds.
 * North of the fields there is a beach now, with surf rolling in, coconut palms,
 * a beach party (DJ Kokos, a lit dance floor, a bonfire, a drum and bass soundtrack),
 * the Coconut Funworld fort with its tiki bar and dancers, and a drum and bass race.
 *
 * Getting droned is not the end: your signal wakes up in a hover racer on Volcano
 * Island, which is erupting. You have 120 seconds to pick up six stranded survivors
 * and reach the rescue boat while the lava rivers widen and bombs fall (A/D or arrows
 * steer, W/S throttle, Shift/Space/click boost, Esc skips). Works in all 6 renderers;
 * in RAYTRACE the lava glows and lights the island.
 *
 * The world, textures, sky, drones and rules follow badaboom.html line for
 * line: the same seeded RNG (mulberry32) and hash noise generate the same
 * steppe, trenches, trees and points of interest as the browser version.
 * Best score is kept in $XDG_DATA_HOME/badaboom_best (or ~/.badaboom_best).
 */
#define _GNU_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <stdarg.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include <errno.h>
#include <unistd.h>
#include <pthread.h>
#include <sys/ipc.h>
#include <sys/shm.h>
#include <xcb/xcb.h>
#include <xcb/shm.h>
#include <pipewire/pipewire.h>
#include <spa/param/audio/format-utils.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif
#define TAU (M_PI*2)

static inline double clampd(double v,double a,double b){return v<a?a:v>b?b:v;}
static inline int clampi(int v,int a,int b){return v<a?a:v>b?b:v;}
static inline double lerp(double a,double b,double t){return a+(b-a)*t;}
static inline double maxd(double a,double b){return a>b?a:b;}
static inline double mind(double a,double b){return a<b?a:b;}
static inline double hyp2(double a,double b){return sqrt(a*a+b*b);}
static inline double hyp3(double a,double b,double c){return sqrt(a*a+b*b+c*c);}
static inline double jsround(double x){return floor(x+0.5);}
static double wrapA(double a){a=fmod(a+M_PI,TAU);if(a<0)a+=TAU;return a-M_PI;}

/* seeded world RNG: mulberry32, bit-identical to the JS one */
static uint32_t rngState=1;
static void rngSeed(uint32_t a){rngState=a;}
static double RNG(void){
  rngState+=0x6D2B79F5u;uint32_t a=rngState;
  uint32_t t=(a^(a>>15))*(1u|a);
  t=(t+((t^(t>>7))*(61u|t)))^t;
  return (double)(t^(t>>14))/4294967296.0;
}
static double rr(double a,double b){return a+(b-a)*RNG();}
/* gameplay randomness (Math.random) */
static uint64_t rndState=0x9E3779B97F4A7C15ull;
static double frand(void){rndState^=rndState<<13;rndState^=rndState>>7;rndState^=rndState<<17;return (double)(rndState>>11)*(1.0/9007199254740992.0);}
static double rnd(double a,double b){return a+(b-a)*frand();}

static double hash2(int x,int y,int s){
  uint32_t h=(uint32_t)x*374761393u+(uint32_t)y*668265263u+(uint32_t)s*1442695041u;
  h=(h^(h>>13))*1274126177u;h^=h>>16;
  return (double)h/4294967296.0;
}
static double vnoise(double x,double y,int s,int P){
  int xi=(int)floor(x),yi=(int)floor(y);
  double fx=x-floor(x),fy=y-floor(y),u=fx*fx*(3-2*fx),v=fy*fy*(3-2*fy);
  int x1=xi+1,y1=yi+1;
  if(P){xi=((xi%P)+P)%P;yi=((yi%P)+P)%P;x1=((x1%P)+P)%P;y1=((y1%P)+P)%P;}
  double a=hash2(xi,yi,s),b=hash2(x1,yi,s),c=hash2(xi,y1,s),d=hash2(x1,y1,s);
  return a+(b-a)*u+(c-a)*v+(a-b-c+d)*u*v;
}

/* ---------------- 3x4 affine matrices ---------------- */
typedef struct{double m[12];}M34;
static const M34 I3={{1,0,0,0,0,1,0,0,0,0,1,0}};
static M34 mMul(M34 a,M34 b){const double*A=a.m,*B=b.m;M34 r;double*R=r.m;
  R[0]=A[0]*B[0]+A[1]*B[4]+A[2]*B[8];R[1]=A[0]*B[1]+A[1]*B[5]+A[2]*B[9];R[2]=A[0]*B[2]+A[1]*B[6]+A[2]*B[10];R[3]=A[0]*B[3]+A[1]*B[7]+A[2]*B[11]+A[3];
  R[4]=A[4]*B[0]+A[5]*B[4]+A[6]*B[8];R[5]=A[4]*B[1]+A[5]*B[5]+A[6]*B[9];R[6]=A[4]*B[2]+A[5]*B[6]+A[6]*B[10];R[7]=A[4]*B[3]+A[5]*B[7]+A[6]*B[11]+A[7];
  R[8]=A[8]*B[0]+A[9]*B[4]+A[10]*B[8];R[9]=A[8]*B[1]+A[9]*B[5]+A[10]*B[9];R[10]=A[8]*B[2]+A[9]*B[6]+A[10]*B[10];R[11]=A[8]*B[3]+A[9]*B[7]+A[10]*B[11]+A[11];
  return r;}
static M34 mT(double x,double y,double z){M34 r={{1,0,0,x,0,1,0,y,0,0,1,z}};return r;}
static M34 mS(double x,double y,double z){M34 r={{x,0,0,0,0,y,0,0,0,0,z,0}};return r;}
static M34 mRX(double a){double c=cos(a),s=sin(a);M34 r={{1,0,0,0,0,c,-s,0,0,s,c,0}};return r;}
static M34 mRY(double a){double c=cos(a),s=sin(a);M34 r={{c,0,s,0,0,1,0,0,-s,0,c,0}};return r;}
static M34 mRZ(double a){double c=cos(a),s=sin(a);M34 r={{c,-s,0,0,s,c,0,0,0,0,1,0}};return r;}
static M34 mRaw(double a,double b,double c,double d,double e,double f,double g,double h,double i,double j,double k,double l){M34 r={{a,b,c,d,e,f,g,h,i,j,k,l}};return r;}
static M34 mC(int n,...){va_list ap;va_start(ap,n);M34 r=va_arg(ap,M34);for(int i=1;i<n;i++)r=mMul(r,va_arg(ap,M34));va_end(ap);return r;}

/* ---------------- pixels: 0x00RRGGBB ---------------- */
#define PACK(r,g,b) ((uint32_t)(((int)(r))<<16|((int)(g))<<8|((int)(b))))

/* ---------------- procedural 32x32 textures ---------------- */
#define TS 32
enum{TX_GRASS,TX_WHEAT,TX_SUN,TX_PLOW,TX_ROAD,TX_SCORCH,TX_DUCK,TX_PLANK,TX_SAND,TX_BARK,TX_LEAF,TX_OLIVE,TX_BURNT,TX_PLASTER,TX_ROOF,TX_CONC,TX_DRONE,TX_CRATE,TX_DIRT,TX_HAY,TX_FLAT,TX_FOREST,TX_CAMO,TX_SKIN,TX_BRICK,TX_COUNT};
static uint32_t TEXD[TX_COUNT][TS*TS];
static double TEXA[TX_COUNT][3];
static double nz(int x,int y,int sc,int s){return vnoise((double)x/sc,(double)y/sc,s,TS/sc);}
#define hh hash2
#define RET(a,b,c) do{o[0]=(a);o[1]=(b);o[2]=(c);return;}while(0)
static int imin3(int a,int b,int c){int m=a<b?a:b;return m<c?m:c;}
static void texel(int id,int x,int y,double*o){
  double k,r,g,b,q,n;
  switch(id){
  case TX_GRASS:
    n=nz(x,y,8,1)*.6+nz(x,y,4,2)*.4;k=.72+.55*n;r=80*k;g=116*k;b=46*k;q=hh(x,y,3);
    if(q>.9){r+=26;g+=32;b+=12;}else if(q<.08){r-=16;g-=20;b-=8;}
    if(nz(x,y,16,4)>.7){r+=34;g+=16;b+=4;}RET(r,g,b);
  case TX_WHEAT:
    k=.86+.28*nz(x,y,8,5);r=214*k;g=176*k;b=86*k;if((x&3)==0){r*=.76;g*=.72;b*=.66;}
    q=hh(x,y,6);if(q>.86){r+=24;g+=22;b+=10;}else if(q<.05){r*=.8;g*=.78;}RET(r,g,b);
  case TX_SUN:{
    k=.8+.4*nz(x,y,4,7);r=60*k;g=94*k;b=34*k;int cx=x>>3,cy=y>>3;double jx=hh(cx,cy,8)*2.4-1.2,jy=hh(cx,cy,9)*2.4-1.2,dx=x-(cx*8+3.5+jx),dy=y-(cy*8+3.5+jy),d=sqrt(dx*dx+dy*dy);
    if(d<1.1){r=96;g=58;b=22;}else if(d<2.6){q=.9+.2*hh(x,y,10);r=238*q;g=192*q;b=36*q;}RET(r,g,b);}
  case TX_PLOW:{k=.8+.35*nz(x,y,8,11);double f=(y&3)<2?1:.7;RET(112*k*f,84*k*f,60*k*f);}
  case TX_ROAD:
    k=.84+.3*nz(x,y,8,12);if(abs(x-8)<2||abs(x-24)<2)k*=.78;if(hh(x,y,13)>.94)k*=1.25;RET(134*k,118*k,94*k);
  case TX_SCORCH:
    k=.65+.55*nz(x,y,8,14);q=hh(x,y,15);if(q<.16)RET(28,24,22);if(q>.96)RET(124,118,108);RET(64*k,56*k,48*k);
  case TX_DUCK:
    if(y%6==5)RET(54,42,30);
    k=.82+.25*nz(x,y,8,16)+.12*hh(0,y/6,17);RET(126*k,96*k,62*k);
  case TX_PLANK:{int ly=y&7;if(ly==0)RET(50,38,26);if((x&15)==3&&ly==4)RET(70,70,72);k=.8+.18*hh(0,y>>3,18)+.14*nz(x,y,4,19);RET(128*k,96*k,62*k);}
  case TX_SAND:{int row=y>>3,lx=(x+((row&1)?8:0))&15,ly=y&7,e=imin3(lx,15-lx,ly);if(7-ly<e)e=7-ly;if(e==0)RET(104,90,62);
    k=(.84+.04*(e<3?e:3))*(.92+.16*nz(x,y,4,20));RET(178*k,158*k,110*k);}
  case TX_BARK:k=.68+.42*hh(x,0,21)+.16*nz(x,y,8,22);RET(86*k,66*k,48*k);
  case TX_LEAF:{int bx=x>>1,by=y>>1;q=hh(bx,by,23);if(hh(bx,by,24)<.12)RET(26,42,20);if(q>.93)RET(92,132,56);k=.7+.5*q;RET(52*k,88*k,36*k);}
  case TX_OLIVE:k=.9+.14*nz(x,y,8,25);if((x&15)==0||(y&15)==0)k*=.72;if((x&15)==3&&(y&15)==3)k*=.6;RET(92*k,100*k,62*k);
  case TX_BURNT:q=hh(x,y,26);if(q<.1)RET(28,24,22);if(nz(x,y,8,27)>.6){k=.8+.3*q;RET(148*k,78*k,40*k);}k=.7+.5*nz(x,y,4,28);RET(68*k,48*k,38*k);
  case TX_PLASTER:
    if(nz(x,y,16,29)>.66){int row=y>>2,lx=(x+((row&1)?4:0))&7;if((y&3)==0||lx==0)RET(150,140,128);k=.85+.25*hh(x>>3,row,30);RET(172*k,88*k,64*k);}
    if(fabs(nz(x,y,4,31)-.5)<.03)RET(118,112,104);
    k=.92+.1*nz(x,y,8,32);RET(216*k,210*k,194*k);
  case TX_ROOF:k=((x&3)<2?1.06:.82)*(.9+.15*nz(x,y,8,33));if(nz(x,y,16,34)>.72)RET(96*k,112*k,80*k);RET(128*k,132*k,136*k);
  case TX_CONC:k=.85+.22*nz(x,y,8,35)+.08*hh(x,y,36);RET(154*k,150*k,142*k);
  case TX_DRONE:k=.9+.1*hh(x,y,37);if((x&15)==0)k*=.75;RET(60*k,62*k,66*k);
  case TX_CRATE:
    if(x<2||x>29||y<2||y>29)RET(66,78,44);
    if((x&7)==0)RET(56,66,38);
    if(y>12&&y<19&&x>6&&x<25&&x%3!=0&&y%3!=2)RET(196,192,160);
    k=.88+.18*nz(x,y,4,38);RET(86*k,100*k,60*k);
  case TX_DIRT:if(hh(x,y,41)>.95)RET(140,128,110);k=.74+.46*nz(x,y,8,39)+.1*nz(x,y,4,40);RET(110*k,88*k,64*k);
  case TX_HAY:k=.82+.3*nz(x,y,4,42);if(hh(x,y,43)>.8)RET(226,198,120);RET(198*k,168*k,94*k);
  case TX_FLAT:RET(255,255,255);
  case TX_FOREST:if(hh(x,y,45)>.85)RET(112,86,46);k=.76+.45*nz(x,y,8,44);RET(60*k,78*k,40*k);
  case TX_CAMO:if(hh(x>>1,y>>1,46)>.93)RET(58,56,42);if(nz(x,y,8,47)>.6)RET(76,86,52);if(nz(x,y,4,48)>.66)RET(142,128,96);RET(110,112,78);
  case TX_SKIN:k=.95+.08*hh(x,y,49);RET(208*k,166*k,134*k);
  case TX_BRICK:{int row=y>>2,ox=(row&1)?4:0,lx=(x+ox)&7;if((y&3)==0||lx==0)RET(146,138,126);k=.82+.3*hh((x+ox)>>3,row,50);RET(168*k,86*k,62*k);}
  }
  RET(255,0,255);
}
static void genTextures(void){
  for(int id=0;id<TX_COUNT;id++){double sr=0,sg=0,sb=0;
    for(int y=0;y<TS;y++)for(int x=0;x<TS;x++){double c[3];texel(id,x,y,c);
      int r=clampi((int)c[0],0,255),g=clampi((int)c[1],0,255),b=clampi((int)c[2],0,255);
      TEXD[id][y*TS+x]=PACK(r,g,b);sr+=r;sg+=g;sb+=b;}
    TEXA[id][0]=sr/1024;TEXA[id][1]=sg/1024;TEXA[id][2]=sb/1024;}
}

/* ---------------- light & sky panorama ---------------- */
static double LX=-0.42,LY=0.78,LZ=-0.46;
#define AMB 0.44
#define DIF 0.6
static const double FOGC[3]={196,204,207};
#define SKW 512
#define SKH 160
#define SKE0 (-0.12)
#define SKE1 1.55
static uint32_t SKY[SKW*SKH];
#define LSKW 2048
#define LSKH 384
static uint32_t*LSKY=NULL;   /* LUSH sky panorama, made on first use */
static void genSky(void){
  double l=hyp3(LX,LY,LZ);LX/=l;LY/=l;LZ/=l;
  double sa=atan2(LX,LZ),se=asin(LY),sx=sin(sa)*cos(se),sz=cos(sa)*cos(se),sy=sin(se);
  static const double plumes[5][2]={{0.6,.03},{1.9,.045},{3.5,.028},{4.7,.055},{5.6,.026}};
  for(int r=0;r<SKH;r++){
    double e=SKE1-(r+0.5)/SKH*(SKE1-SKE0);
    for(int u=0;u<SKW;u++){
      double a=(double)u/SKW*TAU,cr=FOGC[0],cg=FOGC[1],cb=FOGC[2];
      if(e>0){
        double t=pow(clampd(e/1.2,0,1),0.55);cr=lerp(FOGC[0],70,t);cg=lerp(FOGC[1],118,t);cb=lerp(FOGC[2],188,t);
        if(e>0.03){double d=1/tan(e),px=floor(sin(a)*d*0.9*6)/6,pz=floor(cos(a)*d*0.9*6)/6;
          double n=vnoise(px*1.3,pz*1.3,61,0)*.65+vnoise(px*3.1,pz*3.1,62,0)*.35;
          if(n>.56){double k=clampd((n-.56)/.2,0,1),fade=clampd((e-.03)/.14,0,1)*(.6+.4*k),sh=.84+.16*k;cr=lerp(cr,236*sh,fade);cg=lerp(cg,238*sh,fade);cb=lerp(cb,236*sh,fade);}}
        for(int i=0;i<5;i++){double da=fabs(wrapA(a-plumes[i][0])),w=plumes[i][1]*(1+e*9);
          if(e<0.34&&da<w){double k=(1-da/w)*clampd(1-e/0.34,0,1)*.9;cr=lerp(cr,92,k);cg=lerp(cg,88,k);cb=lerp(cb,86,k);
            if(e<0.012){cr=lerp(cr,235,.6);cg=lerp(cg,120,.6);cb=lerp(cb,50,.6);}}}
        double sil=0.006+0.014*vnoise(a*18,0.5,64,0)+0.006*vnoise(a*60,0.5,65,0);
        if(e<sil){cr=lerp(cr,128,.55);cg=lerp(cg,140,.55);cb=lerp(cb,140,.55);}
        double dot=sin(a)*cos(e)*sx+cos(a)*cos(e)*sz+sin(e)*sy,sd=acos(clampd(dot,-1,1));
        if(sd<0.04){cr=255;cg=250;cb=228;}else if(sd<0.26){double k=(1-sd/0.26)*(1-sd/0.26)*.5;cr=lerp(cr,255,k);cg=lerp(cg,244,k);cb=lerp(cb,210,k);}
      }
      SKY[r*SKW+u]=PACK((int)cr,(int)cg,(int)cb);
    }
  }
}

/* ---------------- framebuffer & resolution ---------------- */
static int CW=1280,CH=720;          /* window size in pixels */
static double UI=1;                 /* HUD scale */
static int W=320,H=180;             /* internal render resolution */
static double HW=160,HH=90,FOC=120,KX=1,KY=1,KXN=1,KYN=1;
static uint32_t*pix=NULL;static float*zb=NULL;static int*skyCol=NULL,*skyColL=NULL;
static const int RES[]={160,240,320,400,480,640,800};static int resIdx=2;
static int MODE=0;static const char*MODES[]={"VIRTUA","QUAKE","PSX","VECTOR","LUSH","RAYTRACE"};
#define NMODES 6
#define RTM 5  /* hybrid path tracer: raster G-buffer + BVH-traced sun shadows and bounce light */
/* RAYTRACE G-buffer: albedo, world normal, flags (1 lit, 2 self-lit, |4 viewmodel), additive emission */
static uint32_t*gAlb=NULL,*gEmi=NULL;static float*gNrm=NULL;static uint8_t*gFlg=NULL;
static uint8_t*gMat=NULL;static int RT_MID=0;   /* Chambord surface material per pixel (see kDetail) */
/* RAYTRACE water layer: nearest water surface per pixel (1/z, colour, opacity, normal), traced for reflections */
static float*gWz=NULL,*gWn=NULL;static uint32_t*gWc=NULL;static uint8_t*gWa=NULL;
#define LUSHY (MODE==4||MODE==RTM)  /* the LUSH world (flat colours, scenery, water) is also what the path tracer lights */
static void rtResize(void);
static void setRes(void){
  int L=RES[resIdx];double k=(double)L/(CW>CH?CW:CH);
  W=(int)jsround(CW*k);if(W<80)W=80;H=(int)jsround(CH*k);if(H<60)H=60;
  free(pix);free(zb);free(skyCol);free(skyColL);
  pix=calloc((size_t)W*H,4);zb=calloc((size_t)W*H,sizeof(float));skyCol=calloc(W,sizeof(int));skyColL=calloc(W,sizeof(int));
  HW=W/2.0;HH=H/2.0;FOC=mind(HH/tan(34*M_PI/180),HW/tan(31*M_PI/180));
  KX=HW/FOC*1.03;KY=HH/FOC*1.03;KXN=sqrt(1+KX*KX);KYN=sqrt(1+KY*KY);
  for(int x=0;x<W;x++)skyCol[x]=(int)jsround(atan((x+0.5-HW)/FOC)/TAU*SKW);
  for(int x=0;x<W;x++)skyColL[x]=(int)jsround(atan((x+0.5-HW)/FOC)/TAU*LSKW);
  rtResize();
}

/* =====================================================================
 *  RASTERIZER
 * ===================================================================== */
static double CX=0,CY=0,CZ=0,CYAW=0,CPIT=0,M00=1,M02=0,M10=0,M11=1,M12=0,M20=0,M21=0,M22=1;
static M34 CMAT={{1,0,0,0,0,1,0,0,0,0,1,0}};
#define NEAR 0.06
static double FAR=82.0,FOG0=26.0,FOGK=1.0/(82-26);
static void setCamera(double x,double y,double z,double yaw,double pit){
  CX=x;CY=y;CZ=z;CYAW=yaw;CPIT=pit;
  double cr=cos(yaw),sr=sin(yaw),cp=cos(pit),sp=sin(pit);
  M00=cr;M02=-sr;M10=-sr*sp;M11=cp;M12=-cr*sp;M20=sr*cp;M21=sp;M22=cr*cp;
  CMAT=mRaw(M00,0,M02,-(M00*x+M02*z),M10,M11,M12,-(M10*x+M11*y+M12*z),M20,M21,M22,-(M20*x+M21*y+M22*z));
}
static double PV[24],CVv[15];
#define CV CVv
static const uint32_t*MT=TEXD[0];
static double MLR=1,MLG=1,MLB=1,MCR=0,MCG=0,MCB=0,MA=1,ZS=1;
static int MBL=0,MTWO=0,NOFOG=0,SNAP=0,AFF=0;
static double MTR=1,MTG=1,MTB=1,RNX=0,RNY=1,RNZ=0,MLK=1;static int RT_SELF=0,rtAllSelf=0; /* RAYTRACE: unlit tint, world normal, self-lit */
static double WR=60,WG=240,WB=90,FR=196,FG=204,FB=207;static int triCount=0;
/* LUSH base colour per texture id (TX order) */
static const double LUSHC[TX_COUNT][3]={{92,172,60},{232,192,84},{104,152,50},{140,96,60},{198,172,126},{78,66,58},{156,114,70},{166,122,76},{216,192,134},{124,86,58},
  {64,152,62},{104,124,66},{128,84,60},{240,232,214},{204,92,62},{196,192,182},{76,80,90},{104,128,66},{146,108,72},{236,204,112},
  {255,255,255},{66,126,50},{108,126,74},{232,184,150},{204,100,72}};
/* lush shading: sunlit faces warm, shadowed faces cool */
static void setLush(double r,double g,double b,double L){
  if(MODE==RTM){MCR=r>255?255:r;MCG=g>255?255:g;MCB=b>255?255:b;MLK=L;MBL=0;MTWO=0;return;} /* the tracer does the lighting */
  const double k=L<AMB?0:L>AMB+DIF?1:(L-AMB)/DIF;
  MCR=r*L*(0.88+0.18*k);MCG=g*L*(0.95+0.07*k);MCB=b*L*(1.12-0.2*k);
  if(MCR>255)MCR=255;
  if(MCG>255)MCG=255;
  if(MCB>255)MCB=255;
  MBL=0;MTWO=0;
}
/* blend: 0 opaque, 1 darken (shadows/rotor blur), 2 additive (glow), 3 alpha MA (lush water); j = per-face shade (lush only) */
static void setMatJ(int tex,double tr,double tg,double tb,double L,int blend,int two,double j){
  if(MODE==1)L=jsround(L*10)/10;
  MTR=tr;MTG=tg;MTB=tb;
  MT=TEXD[tex];MLR=tr*L;MLG=tg*L;MLB=tb*L;
  if(LUSHY){const double*A=LUSHC[tex];setLush(A[0]*tr*j,A[1]*tg*j,A[2]*tb*j,L);}
  else{const double*A=TEXA[tex];MCR=mind(255,A[0]*MLR);MCG=mind(255,A[1]*MLG);MCB=mind(255,A[2]*MLB);}
  MBL=blend;MTWO=two;
}
static void setMat(int tex,double tr,double tg,double tb,double L,int blend,int two){setMatJ(tex,tr,tg,tb,L,blend,two,1);}
static void setWire(double r,double g,double b){WR=r;WG=g;WB=b;}
static const int8_t DITH[16]={0,4,1,5,6,2,7,3,1,5,0,4,7,3,6,2};
static inline int tex5(double v){return (int)(int64_t)v&31;}

static void rasterTri(int a,int b,int c,int mask){
  const double x0=PV[a],y0=PV[a+1],x1=PV[b],y1=PV[b+1],x2=PV[c],y2=PV[c+1];
  const double e1x=x1-x0,e1y=y1-y0,e2x=x2-x0,e2y=y2-y0,area=e1x*e2y-e2x*e1y;
  if(!(area>1e-5)){if(!MTWO||!(area<-1e-5))return;}
  triCount++;
  const double ia=1/area,z0=PV[a+2],zd1=PV[b+2]-z0,zd2=PV[c+2]-z0,dzx=(zd1*e2y-zd2*e1y)*ia,dzy=(zd2*e1x-zd1*e2x)*ia;
  const double f0=PV[a+5],fd1=PV[b+5]-f0,fd2=PV[c+5]-f0,dfx=(fd1*e2y-fd2*e1y)*ia,dfy=(fd2*e1x-fd1*e2x)*ia;
  const int mode=MODE,blend=MBL;
  double u0=0,dux=0,duy=0,v0=0,dvx=0,dvy=0;
  if((mode==1||mode==2)&&blend==0){u0=PV[a+3];double ud1=PV[b+3]-u0,ud2=PV[c+3]-u0;dux=(ud1*e2y-ud2*e1y)*ia;duy=(ud2*e1x-ud1*e2x)*ia;
    v0=PV[a+4];double vd1=PV[b+4]-v0,vd2=PV[c+4]-v0;dvx=(vd1*e2y-vd2*e1y)*ia;dvy=(vd2*e1x-vd1*e2x)*ia;}
  double tx=x0,ty=y0,mx=x1,my=y1,bx=x2,by=y2,t;
  if(my<ty){t=mx;mx=tx;tx=t;t=my;my=ty;ty=t;}
  if(by<ty){t=bx;bx=tx;tx=t;t=by;by=ty;ty=t;}
  if(by<my){t=bx;bx=mx;mx=t;t=by;by=my;my=t;}
  int ys=(int)ceil(ty-0.5);if(ys<0)ys=0;
  int ye=(int)ceil(by-0.5);if(ye>H)ye=H;
  if(ys>=ye)return;
  const double sL=(bx-tx)/(by-ty),sA=my>ty?(mx-tx)/(my-ty):0,sB=by>my?(bx-mx)/(by-my):0;
  float*const zbuf=zb;uint32_t*const px=pix;const int Wd=W;const double fr=FR,fg=FG,fb=FB;
  double b1x=0,b1y=0,b2x=0,b2y=0,t0=-1,t1=-1,t2=-1;
  if(mode==3&&blend==0){b1x=e2y*ia;b1y=-e2x*ia;b2x=-e1y*ia;b2y=e1x*ia;double aa=0.75/fabs(area);
    if(mask&2)t0=hyp2(x2-x1,y2-y1)*aa;
    if(mask&4)t1=hyp2(e2x,e2y)*aa;
    if(mask&1)t2=hyp2(e1x,e1y)*aa;}
  const double cr=MCR,cg=MCG,cb=MCB,lr=MLR,lg=MLG,lb=MLB,wr=WR,wg=WG,wb=WB;const uint32_t*tex=MT;
  for(int y=ys;y<ye;y++){
    const double yc=y+0.5,xl=tx+(yc-ty)*sL,xm=yc<my?tx+(yc-ty)*sA:mx+(yc-my)*sB;
    double xa,xb;if(xl<xm){xa=xl;xb=xm;}else{xa=xm;xb=xl;}
    int xs=(int)ceil(xa-0.5);if(xs<0)xs=0;
    int xe=(int)ceil(xb-0.5);if(xe>Wd)xe=Wd;
    if(xs>=xe)continue;
    const double ddx=xs+0.5-x0,ddy=yc-y0;
    double iz=z0+ddx*dzx+ddy*dzy;int i=y*Wd+xs;const int end=y*Wd+xe;
    if(mode==RTM&&(blend==1||blend==2)){for(;i<end;i++){if(iz>zbuf[i]){
        if(blend==1){if(gFlg[i])gAlb[i]=(gAlb[i]>>1)&0x7f7f7f;else px[i]=(px[i]>>1)&0x7f7f7f;}
        else{const uint32_t q=gEmi[i];int r=(int)((q>>16)&255)+(int)cr,g=(int)((q>>8)&255)+(int)cg,bb=(int)(q&255)+(int)cb;
          if(r>255)r=255;
          if(g>255)g=255;
          if(bb>255)bb=255;
          gEmi[i]=PACK(r,g,bb);}}iz+=dzx;}continue;}
    if(blend==1){for(;i<end;i++){if(iz>zbuf[i])px[i]=(px[i]>>1)&0x7f7f7f;iz+=dzx;}continue;}
    if(blend==2){for(;i<end;i++){if(iz>zbuf[i]){const uint32_t p=px[i];int r=(int)((p>>16)&255)+(int)cr,g=(int)((p>>8)&255)+(int)cg,bb=(int)(p&255)+(int)cb;
      if(r>255)r=255;
      if(g>255)g=255;
      if(bb>255)bb=255;
      px[i]=PACK(r,g,bb);}iz+=dzx;}continue;}
    if(mode==RTM&&blend==3){const uint32_t wc=PACK(cr,cg,cb);const uint8_t wa=(uint8_t)(MA*255);const float nx=(float)RNX,ny=(float)RNY,nz=(float)RNZ;
      for(;i<end;i++){if(iz>zbuf[i]&&iz>gWz[i]){gWz[i]=(float)iz;gWc[i]=wc;gWa[i]=wa;gWn[i*3]=nx;gWn[i*3+1]=ny;gWn[i*3+2]=nz;}iz+=dzx;}continue;}
    double ff=f0+ddx*dfx+ddy*dfy;
    if(blend==3){const double ma=MA,mb=1-MA;for(;i<end;i++){if(iz>zbuf[i]){const double f=ff<0?0:ff>1?1:ff;const uint32_t p=px[i];
      px[i]=PACK((cr+(fr-cr)*f)*ma+((p>>16)&255)*mb,(cg+(fg-cg)*f)*ma+((p>>8)&255)*mb,(cb+(fb-cb)*f)*ma+(p&255)*mb);}iz+=dzx;ff+=dfx;}continue;}
    if(mode==0||mode==4){
      for(;i<end;i++){if(iz>zbuf[i]){zbuf[i]=(float)iz;const double f=ff<0?0:ff>1?1:ff;px[i]=PACK(cr+(fr-cr)*f,cg+(fg-cg)*f,cb+(fb-cb)*f);}iz+=dzx;ff+=dfx;}
    }else if(mode==3){
      double q1=ddx*b1x+ddy*b1y,q2=ddx*b2x+ddy*b2y;
      for(;i<end;i++){if(iz>zbuf[i]){zbuf[i]=(float)iz;if((1-q1-q2)<t0||q1<t1||q2<t2){const double f=1-(ff<0?0:ff>1?1:ff);px[i]=PACK(wr*f,wg*f,wb*f);}else px[i]=0x070a07;}iz+=dzx;ff+=dfx;q1+=b1x;q2+=b2x;}
    }else if(mode==RTM){ /* flat LUSH albedo, unlit (self-lit things keep their light) */
      const int self=RT_SELF|rtAllSelf;const double k=self?MLK:1;double r=cr*k,g=cg*k,bb=cb*k;if(r>255)r=255;if(g>255)g=255;if(bb>255)bb=255;
      const uint32_t al=PACK(r,g,bb);const uint8_t fl=(uint8_t)((self?2:1)|(NOFOG?4:0)),mid=(uint8_t)(self?0:RT_MID);const float nx=(float)RNX,ny=(float)RNY,nz=(float)RNZ;
      for(;i<end;i++){if(iz>zbuf[i]){zbuf[i]=(float)iz;gAlb[i]=al;gFlg[i]=fl;gMat[i]=mid;gNrm[i*3]=nx;gNrm[i*3+1]=ny;gNrm[i*3+2]=nz;}iz+=dzx;}
    }else if(mode==1){
      double uu=u0+ddx*dux+ddy*duy,vv=v0+ddx*dvx+ddy*dvy;
      for(;i<end;i++){if(iz>zbuf[i]){zbuf[i]=(float)iz;const double w=1/iz;const uint32_t p=tex[(tex5(vv*w)<<5)|tex5(uu*w)];
        double r=((p>>16)&255)*lr,g=((p>>8)&255)*lg,bb=(p&255)*lb;if(r>255)r=255;if(g>255)g=255;if(bb>255)bb=255;
        const double f=ff<0?0:ff>1?1:ff;px[i]=PACK(r+(fr-r)*f,g+(fg-g)*f,bb+(fb-bb)*f);}iz+=dzx;uu+=dux;vv+=dvx;ff+=dfx;}
    }else{
      double uu=u0+ddx*dux+ddy*duy,vv=v0+ddx*dvx+ddy*dvy;int xq=xs;const int dr=(y&3)<<2;
      for(;i<end;i++,xq++){if(iz>zbuf[i]){zbuf[i]=(float)iz;const uint32_t p=tex[(tex5(vv)<<5)|tex5(uu)];
        double r=((p>>16)&255)*lr,g=((p>>8)&255)*lg,bb=(p&255)*lb;const double f=ff<0?0:ff>1?1:ff;r+=(fr-r)*f;g+=(fg-g)*f;bb+=(fb-bb)*f;
        const int d=DITH[dr|(xq&3)];int ri=(int)(r+d),gi=(int)(g+d),bi=(int)(bb+d);if(ri>255)ri=255;if(gi>255)gi=255;if(bi>255)bi=255;
        px[i]=PACK(ri&0xf8,gi&0xf8,bi&0xf8);}iz+=dzx;uu+=dux;vv+=dvx;ff+=dfx;}
    }
  }
}
static void projRaw(int s,double x,double y,double z,double u,double v){
  const double q=1/z;double sx=HW+x*FOC*q,sy=HH-y*FOC*q;
  if(SNAP){sx=jsround(sx);sy=jsround(sy);}
  const double iz=q*ZS;PV[s]=sx;PV[s+1]=sy;PV[s+2]=iz;
  if(AFF){PV[s+3]=u+8192;PV[s+4]=v+8192;}else{PV[s+3]=(u+8192)*iz;PV[s+4]=(v+8192)*iz;}
  const double f=NOFOG?0:(z-FOG0)*FOGK;PV[s+5]=f<0?0:f>1?1:f;
}
static void proj(int s,int o){projRaw(s,CV[o],CV[o+1],CV[o+2],CV[o+3],CV[o+4]);}
static void projI(int s,int a,int b){const double za=CV[a+2],t=(NEAR-za)/(CV[b+2]-za);
  projRaw(s,CV[a]+(CV[b]-CV[a])*t,CV[a+1]+(CV[b+1]-CV[a+1])*t,NEAR,CV[a+3]+(CV[b+3]-CV[a+3])*t,CV[a+4]+(CV[b+4]-CV[a+4])*t);}
/* triangle in camera space (CV), frustum reject, near-plane clip, rasterize */
static void tri3(int mask){
  const double z0=CV[2],z1=CV[7],z2=CV[12];
  if(z0<NEAR&&z1<NEAR&&z2<NEAR)return;
  if(z0>FAR&&z1>FAR&&z2>FAR)return;
  const double x0=CV[0],x1=CV[5],x2=CV[10];
  if(x0>z0*KX&&x1>z1*KX&&x2>z2*KX)return;
  if(-x0>z0*KX&&-x1>z1*KX&&-x2>z2*KX)return;
  const double y0=CV[1],y1=CV[6],y2=CV[11];
  if(y0>z0*KY&&y1>z1*KY&&y2>z2*KY)return;
  if(-y0>z0*KY&&-y1>z1*KY&&-y2>z2*KY)return;
  if(MODE==RTM){ /* face normal in camera space, facing the eye, rotated back to world */
    const double ux=x1-x0,uy=y1-y0,uz=z1-z0,vx=x2-x0,vy=y2-y0,vz=z2-z0;double nx=uy*vz-uz*vy,ny=uz*vx-ux*vz,nzz=ux*vy-uy*vx;
    if(nx*x0+ny*y0+nzz*z0>0){nx=-nx;ny=-ny;nzz=-nzz;}double l=hyp3(nx,ny,nzz);if(l==0)l=1;nx/=l;ny/=l;nzz/=l;
    RNX=M00*nx+M10*ny+M20*nzz;RNY=M11*ny+M21*nzz;RNZ=M02*nx+M12*ny+M22*nzz;
    if(MTWO&&MBL==0&&LUSHY){RNY=fabs(RNY)+1.3;l=hyp3(RNX,RNY,RNZ);RNX/=l;RNY/=l;RNZ/=l;}} /* thin leaves and blades: light them like the ground they grow from */
  const int i0=z0>=NEAR,i1=z1>=NEAR,i2=z2>=NEAR;
  if(i0&&i1&&i2){proj(0,0);proj(6,5);proj(12,10);rasterTri(0,6,12,mask);return;}
  const int n=i0+i1+i2;
  const int k=n==1?(i0?0:i1?1:2):(!i0?1:!i1?2:0),k1=(k+1)%3,k2=(k+2)%3,A=k*5,B=k1*5,C=k2*5;
  const int mab=(mask>>k)&1,mbc=(mask>>k1)&1,mca=(mask>>k2)&1;
  if(n==1){proj(0,A);projI(6,A,B);projI(12,C,A);rasterTri(0,6,12,mab|(mca<<2));}
  else{proj(0,A);proj(6,B);projI(12,B,C);projI(18,C,A);rasterTri(0,6,12,mab|(mbc<<1));rasterTri(0,12,18,mca<<2);}
}
static void camXf(double x,double y,double z,int o){const double dx=x-CX,dy=y-CY,dz=z-CZ;CV[o]=dx*M00+dz*M02;CV[o+1]=dx*M10+dy*M11+dz*M12;CV[o+2]=dx*M20+dy*M21+dz*M22;}
static void cvSet(int o,double x,double y,double z,double u,double v){CV[o]=x;CV[o+1]=y;CV[o+2]=z;CV[o+3]=u;CV[o+4]=v;}
static void wtri(double ax,double ay,double az,double bx,double by,double bz,double cx,double cy,double cz,double ua,double va,double ub,double vb,double uc,double vc,int mask){
  camXf(ax,ay,az,0);camXf(bx,by,bz,5);camXf(cx,cy,cz,10);CV[3]=ua;CV[4]=va;CV[8]=ub;CV[9]=vb;CV[13]=uc;CV[14]=vc;tri3(mask);}
static double triLight(double ax,double ay,double az,double bx,double by,double bz,double cx,double cy,double cz){
  const double ux=bx-ax,uy=by-ay,uz=bz-az,vx=cx-ax,vy=cy-ay,vz=cz-az,nx=uy*vz-uz*vy,ny=uz*vx-ux*vz,nzz=ux*vy-uy*vx;
  double l=hyp3(nx,ny,nzz);if(l==0)l=1;const double d=(nx*LX+ny*LY+nzz*LZ)/l;return AMB+DIF*(d>0?d:0);}

static void drawSky(void){
  if(MODE==RTM){memset(gFlg,0,(size_t)W*H);memset(gEmi,0,sizeof(uint32_t)*(size_t)W*H);memset(gWz,0,sizeof(float)*(size_t)W*H);}
  if(LUSHY){
    const int base=(int)jsround(CYAW/TAU*LSKW);
    for(int y=0;y<H;y++){
      const double e=CPIT+atan((HH-(y+0.5))/FOC);
      int r=(int)floor((SKE1-e)/(SKE1-SKE0)*LSKH);if(r<0)r=0;else if(r>=LSKH)r=LSKH-1;
      const int ro=r*LSKW,io=y*W;
      for(int x=0;x<W;x++)pix[io+x]=LSKY[ro+((base+skyColL[x])&(LSKW-1))];
    }
    return;
  }
  if(MODE==3){for(int i=0;i<W*H;i++)pix[i]=0x050705;int hy=(int)jsround(HH+tan(CPIT)*FOC);if(hy>=0&&hy<H){for(int x=0;x<W;x++)pix[hy*W+x]=0x326a2a;}return;}
  const int base=(int)jsround(CYAW/TAU*SKW);
  for(int y=0;y<H;y++){
    const double e=CPIT+atan((HH-(y+0.5))/FOC);
    int r=(int)floor((SKE1-e)/(SKE1-SKE0)*SKH);if(r<0)r=0;else if(r>=SKH)r=SKH-1;
    const int ro=r*SKW,io=y*W;
    for(int x=0;x<W;x++)pix[io+x]=SKY[ro+((base+skyCol[x])&(SKW-1))];
  }
}

/* ---------------- mesh builder ---------------- */
typedef struct{double v[3];}V3;
#define V(a,b,c) ((V3){{(a),(b),(c)}})
static V3 v3sub(V3 a,V3 b){return V(a.v[0]-b.v[0],a.v[1]-b.v[1],a.v[2]-b.v[2]);}
static V3 v3cross(V3 a,V3 b){return V(a.v[1]*b.v[2]-a.v[2]*b.v[1],a.v[2]*b.v[0]-a.v[0]*b.v[2],a.v[0]*b.v[1]-a.v[1]*b.v[0]);}
static double v3dot(V3 a,V3 b){return a.v[0]*b.v[0]+a.v[1]*b.v[1]+a.v[2]*b.v[2];}
typedef struct{double r,g,b;}Col3;
#define CL(a,b,c) ((Col3){(a),(b),(c)})
static const Col3 W1={1,1,1};
typedef struct{double*p,*uv,*c;uint8_t*t,*e,*d,*m;int n,cap;double S;}MB;
static int mbMat=0;   /* material id stamped on new triangles (Chambord) */
static void mbInit(MB*b,double S){memset(b,0,sizeof*b);b->S=S;}
static void mbFree(MB*b){free(b->p);free(b->uv);free(b->c);free(b->t);free(b->e);free(b->d);free(b->m);memset(b,0,sizeof*b);}
static void mbGrow(MB*b){if(b->n<b->cap)return;int nc=b->cap?b->cap*2:64;
  b->p=realloc(b->p,sizeof(double)*9*nc);b->uv=realloc(b->uv,sizeof(double)*6*nc);b->c=realloc(b->c,sizeof(double)*3*nc);
  b->t=realloc(b->t,nc);b->e=realloc(b->e,nc);b->d=realloc(b->d,nc);b->m=realloc(b->m,nc);b->cap=nc;}
static void uvOf(const MB*b,V3 p,V3 n,double*u,double*v){const double S=b->S,ax=fabs(n.v[0]),ay=fabs(n.v[1]),az=fabs(n.v[2]);
  if(ay>=ax&&ay>=az){*u=p.v[0]*S;*v=p.v[2]*S;return;}if(ax>=az){*u=p.v[2]*S;*v=-p.v[1]*S;return;}*u=p.v[0]*S;*v=-p.v[1]*S;}
static void mbTri(MB*b,V3 a,V3 bb,V3 c,int tex,Col3 col,int mask,int two,const V3*nrm,const V3*uvN){
  V3 n=v3cross(v3sub(bb,a),v3sub(c,a));
  if(nrm&&v3dot(n,*nrm)<0){V3 t=bb;bb=c;c=t;n=V(-n.v[0],-n.v[1],-n.v[2]);mask=((mask>>2)&1)|(mask&2)|((mask&1)<<2);}
  V3 un=uvN?*uvN:n;mbGrow(b);int i=b->n;
  double*P=b->p+i*9;for(int k=0;k<3;k++){P[k]=a.v[k];P[3+k]=bb.v[k];P[6+k]=c.v[k];}
  double*U=b->uv+i*6;uvOf(b,a,un,U,U+1);uvOf(b,bb,un,U+2,U+3);uvOf(b,c,un,U+4,U+5);
  b->t[i]=(uint8_t)tex;b->c[i*3]=col.r;b->c[i*3+1]=col.g;b->c[i*3+2]=col.b;b->e[i]=(uint8_t)mask;b->d[i]=two?1:0;b->m[i]=(uint8_t)mbMat;b->n++;
}
static void mbQuad(MB*b,V3 a,V3 bb,V3 c,V3 d,int tex,Col3 col,const V3*nrm,int two){
  if(nrm&&v3dot(v3cross(v3sub(bb,a),v3sub(c,a)),*nrm)<0){V3 t=bb;bb=d;d=t;}
  V3 un=nrm?*nrm:v3cross(v3sub(bb,a),v3sub(c,a));
  mbTri(b,a,bb,c,tex,col,3,two,NULL,&un);mbTri(b,a,c,d,tex,col,6,two,NULL,&un);
}
static void mbQuadN(MB*b,V3 a,V3 bb,V3 c,V3 d,int tex,Col3 col,V3 nrm,int two){mbQuad(b,a,bb,c,d,tex,col,&nrm,two);}
static void mbBox(MB*b,double x0,double y0,double z0,double x1,double y1,double z1,int tex,Col3 col,const char*skip){
  V3 P[8]={V(x0,y0,z0),V(x1,y0,z0),V(x1,y1,z0),V(x0,y1,z0),V(x0,y0,z1),V(x1,y0,z1),V(x1,y1,z1),V(x0,y1,z1)};
  mbQuadN(b,P[0],P[1],P[2],P[3],tex,col,V(0,0,-1),0);mbQuadN(b,P[4],P[5],P[6],P[7],tex,col,V(0,0,1),0);
  mbQuadN(b,P[0],P[3],P[7],P[4],tex,col,V(-1,0,0),0);mbQuadN(b,P[1],P[2],P[6],P[5],tex,col,V(1,0,0),0);
  if(!skip||!strchr(skip,'b'))mbQuadN(b,P[0],P[1],P[5],P[4],tex,col,V(0,-1,0),0);
  if(!skip||!strchr(skip,'t'))mbQuadN(b,P[3],P[2],P[6],P[7],tex,col,V(0,1,0),0);
}
static void mbCyl(MB*b,double cx,double cz,double y0,double y1,double r0,double r1,int seg,int tex,Col3 col,int caps){
  double hgtd=y1-y0;if(hgtd==0)hgtd=1;const double sl=(r0-r1)/hgtd;
  for(int i=0;i<seg;i++){
    const double a0=(double)i/seg*TAU,a1=(double)(i+1)/seg*TAU,am=(a0+a1)/2;
    V3 p0=V(cx+sin(a0)*r0,y0,cz+cos(a0)*r0),p1=V(cx+sin(a1)*r0,y0,cz+cos(a1)*r0),p2=V(cx+sin(a1)*r1,y1,cz+cos(a1)*r1),p3=V(cx+sin(a0)*r1,y1,cz+cos(a0)*r1);
    mbQuadN(b,p0,p1,p2,p3,tex,col,V(sin(am),sl,cos(am)),0);
    if(caps){V3 up=V(0,1,0),dn=V(0,-1,0);if(r1>0.001)mbTri(b,V(cx,y1,cz),p3,p2,tex,col,2,0,&up,NULL);if(r0>0.001)mbTri(b,V(cx,y0,cz),p0,p1,tex,col,2,0,&dn,NULL);}
  }
}
static void mbPoly(MB*b,const V3*Vs,const int(*F)[3],int nf,int tex,Col3 col){
  for(int i=0;i<nf;i++){V3 a=Vs[F[i][0]],bb=Vs[F[i][1]],c=Vs[F[i][2]];V3 n=V(a.v[0]+bb.v[0]+c.v[0],a.v[1]+bb.v[1]+c.v[1],a.v[2]+bb.v[2]+c.v[2]);mbTri(b,a,bb,c,tex,col,7,0,&n,NULL);}}
static void mbIco(MB*b,double r,int tex,Col3 col){const double t=(1+sqrt(5))/2;
  double raw[12][3]={{-1,t,0},{1,t,0},{-1,-t,0},{1,-t,0},{0,-1,t},{0,1,t},{0,-1,-t},{0,1,-t},{t,0,-1},{t,0,1},{-t,0,-1},{-t,0,1}};V3 Vs[12];
  for(int i=0;i<12;i++){double l=hyp3(raw[i][0],raw[i][1],raw[i][2]);Vs[i]=V(raw[i][0]/l*r,raw[i][1]/l*r,raw[i][2]/l*r);}
  static const int F[20][3]={{0,11,5},{0,5,1},{0,1,7},{0,7,10},{0,10,11},{1,5,9},{5,11,4},{11,10,2},{10,7,6},{7,1,8},{3,9,4},{3,4,2},{3,2,6},{3,6,8},{3,8,9},{4,9,5},{2,4,11},{6,2,10},{8,6,7},{9,8,1}};
  mbPoly(b,Vs,F,20,tex,col);}
static void mbOcta(MB*b,double r,int tex,Col3 col){V3 Vs[6]={V(r,0,0),V(-r,0,0),V(0,r,0),V(0,-r,0),V(0,0,r),V(0,0,-r)};
  static const int F[8][3]={{0,2,4},{4,2,1},{1,2,5},{5,2,0},{0,4,3},{4,1,3},{1,5,3},{5,0,3}};mbPoly(b,Vs,F,8,tex,col);}
static void mbXf(MB*b,int start,M34 Mm){const double*M=Mm.m;for(int i=start*9;i<b->n*9;i+=3){const double x=b->p[i],y=b->p[i+1],z=b->p[i+2];
  b->p[i]=M[0]*x+M[1]*y+M[2]*z+M[3];b->p[i+1]=M[4]*x+M[5]*y+M[6]*z+M[7];b->p[i+2]=M[8]*x+M[9]*y+M[10]*z+M[11];}}

typedef struct{float*P,*UV,*Nr,*C;uint8_t*T,*E,*D;int n;double r;}Mesh;
static Mesh mbMesh(MB*b){Mesh m;const int n=b->n;m.n=n;
  m.P=malloc(sizeof(float)*9*n);m.UV=malloc(sizeof(float)*6*n);m.Nr=malloc(sizeof(float)*3*n);m.C=malloc(sizeof(float)*3*n);
  m.T=malloc(n);m.E=malloc(n);m.D=malloc(n);
  for(int i=0;i<9*n;i++)m.P[i]=(float)b->p[i];
  for(int i=0;i<6*n;i++)m.UV[i]=(float)b->uv[i];
  for(int i=0;i<3*n;i++)m.C[i]=(float)b->c[i];
  memcpy(m.T,b->t,n);memcpy(m.E,b->e,n);memcpy(m.D,b->d,n);
  for(int t=0;t<n;t++){const float*P=m.P+t*9;double ux=P[3]-P[0],uy=P[4]-P[1],uz=P[5]-P[2],vx=P[6]-P[0],vy=P[7]-P[1],vz=P[8]-P[2];
    double nx=uy*vz-uz*vy,ny=uz*vx-ux*vz,nzz=ux*vy-uy*vx,l=hyp3(nx,ny,nzz);if(l==0)l=1;m.Nr[t*3]=(float)(nx/l);m.Nr[t*3+1]=(float)(ny/l);m.Nr[t*3+2]=(float)(nzz/l);}
  double r=0;for(int i=0;i<9*n;i+=3)r=maxd(r,hyp3(m.P[i],m.P[i+1],m.P[i+2]));m.r=r;
  mbFree(b);return m;}

/* draw a dynamic mesh with model matrix Mw (world space; or camera space if cam) */
typedef struct{int _pad,cam,texp1,lit,blend,two;const double*tint;}DOpt; /* texp1: texture override + 1, 0 = mesh textures */
#define DO(...) ((DOpt){0,__VA_ARGS__})
static void drawMeshO(const Mesh*m,M34 Mwm,DOpt o){
  const int cam=o.cam;const M34 Cm=cam?Mwm:mMul(CMAT,Mwm);const double*C=Cm.m,*Mw=Mwm.m;
  const double sc=maxd(maxd(hyp3(Mw[0],Mw[4],Mw[8]),hyp3(Mw[1],Mw[5],Mw[9])),hyp3(Mw[2],Mw[6],Mw[10]));
  const double r=m->r*sc,ox=C[3],oy=C[7],oz=C[11];
  if(oz<-r||oz-r>FAR)return;
  if(ox-oz*KX>r*KXN||-ox-oz*KX>r*KXN||oy-oz*KY>r*KYN||-oy-oz*KY>r*KYN)return;
  const float*P=m->P,*UV=m->UV,*Nn=m->Nr;const int n=m->n;
  const int tex=o.texp1-1,lit=o.lit,blend=o.blend,two=o.two;
  double lx=LX,ly=LY,lz=LZ;if(cam){lx=M00*LX+M02*LZ;ly=M10*LX+M11*LY+M12*LZ;lz=M20*LX+M21*LY+M22*LZ;}
  const double tr=o.tint?o.tint[0]:1,tg=o.tint?o.tint[1]:1,tb=o.tint?o.tint[2]:1;
  for(int t=0;t<n;t++){
    const int p=t*9,u=t*6;
    for(int k=0;k<3;k++){const int q=p+k*3,c=k*5;const double x=P[q],y=P[q+1],z=P[q+2];
      CV[c]=C[0]*x+C[1]*y+C[2]*z+C[3];CV[c+1]=C[4]*x+C[5]*y+C[6]*z+C[7];CV[c+2]=C[8]*x+C[9]*y+C[10]*z+C[11];CV[c+3]=UV[u+k*2];CV[c+4]=UV[u+k*2+1];}
    double L=1;
    if(!lit){const double nx=Nn[t*3],ny=Nn[t*3+1],nzz=Nn[t*3+2],wx=Mw[0]*nx+Mw[1]*ny+Mw[2]*nzz,wy=Mw[4]*nx+Mw[5]*ny+Mw[6]*nzz,wz=Mw[8]*nx+Mw[9]*ny+Mw[10]*nzz;
      double l=hyp3(wx,wy,wz);if(l==0)l=1;const double d=(wx*lx+wy*ly+wz*lz)/l;L=AMB+DIF*(d>0?d:0);}
    RT_SELF=lit;
    setMatJ(tex>=0?tex:m->T[t],tr*m->C[t*3],tg*m->C[t*3+1],tb*m->C[t*3+2],L,blend,two||m->D[t],0.95+0.1*hash2(t,m->n,78));
    tri3(m->E[t]);
  }
  RT_SELF=0;
}
static void drawMesh(const Mesh*m,M34 Mw){drawMeshO(m,Mw,DO());}

/* =====================================================================
 *  WORLD
 * ===================================================================== */
#define N 96
#define CELL 2
#define NV (N+1)
#define WORLD (N*CELL)
enum{T_GRASS,T_WHEAT,T_SUN,T_PLOW,T_ROAD,T_SCORCH,T_FOREST,T_TRENCH,T_MUD};
static const int CTEX[9]={TX_GRASS,TX_WHEAT,TX_SUN,TX_PLOW,TX_ROAD,TX_SCORCH,TX_FOREST,TX_DUCK,TX_DIRT};
static float hgt[NV*NV],hgt0[NV*NV],ctint[N*N],floorH[N*N],roofH[N*N];
static uint8_t ctype[N*N],ctype0[N*N],covered[N*N];
typedef struct{float*P,*UV,*C,*Lt,*J;uint8_t*T,*E,*D,*M;int n,tree;double cx,cy,cz,r;}Static;
static Static*statics=NULL;static int nStatics=0,capStatics=0;
static Static*PSTv=NULL;static int nPST=0,capPST=0;   /* PEACE mode: dachas and gardens */
static int peace=0,pSit=0,pRide=-1;   /* pRide: the mammoth you're on */
static int inCh=0;   /* in the Chambord world (through the slipgate, PEACE only) */
static int chWorld=0; /* which slipgate world inCh means: 0 Chambord, 1 the Tallwood */
static double trTerr(double x,double z);static void trUpdate(double dt);static void trRender(void);static void trHUD(double c0,double y0,double cw,double span);static void trUse(void);static int trHold(void);
static double chGround(double x,double z,double feet);static double chPush(double x,double z,double feet,double*ox,double*oz);
static int bBuild=0;static double beachH(double x,double z);   /* the beach south of the map (PEACE) */
typedef struct{double x,z,r,y0,y1;}Canopy;
static Canopy canopies[1024];static int nCanopies=0;
typedef struct{char n[40];double x,z;}Poi;
static Poi POIS[24];static int nPois=0;
static int trenchCells[N*N];static int nTrenchCells=0;
/* remembered for the LUSH renderer: canopy shapes and the craters made with the world */
typedef struct{double x,z,g,h,tw,w,ch,y0,ox,oz,yaw;}LTree;
static LTree lushTrees[1024];static int nLushTrees=0;
typedef struct{double x,z,r,d;}PreCrater;
static PreCrater preCraters[64];static int nPreCraters=0;
static double lushT=0;
typedef struct{int x,z;}IP;
static IP trenchMain[400],trenchSouth[400];static int nTrenchMain=0,nTrenchSouth=0;
static int roadX=0,roadZ=0;static double spawnX=96,spawnZ=20;
static int cellAt(double x,double z){const int cx=(int)floor(x/CELL),cz=(int)floor(z/CELL);if(cx<0||cz<0||cx>=N||cz>=N)return -1;return cz*N+cx;}
static double terrainH(double x,double z){
  if(z>=WORLD&&(peace||bBuild))return beachH(x,z);
  x=clampd(x,0,WORLD-0.001);z=clampd(z,0,WORLD-0.001);
  const double gx=x/CELL,gz=z/CELL;const int ix=(int)floor(gx),iz=(int)floor(gz);const double fx=gx-ix,fz=gz-iz;const int i=iz*NV+ix;
  const double h00=hgt[i],h10=hgt[i+1],h01=hgt[i+NV],h11=hgt[i+NV+1];
  if(((ix+iz)&1)==0){if(fx>=fz)return h00+(h10-h00)*fx+(h11-h10)*fz;return h00+(h11-h01)*fx+(h01-h00)*fz;}
  if(fx+fz<=1)return h00+(h10-h00)*fx+(h01-h00)*fz;
  return h11+(h01-h11)*(1-fx)+(h10-h11)*(1-fz);
}
static double surfaceH(double x,double z){const int c=cellAt(x,z);if(c>=0&&ctype[c]==T_TRENCH)return covered[c]?roofH[c]:floorH[c];return terrainH(x,z);}

/* ---- colliders (circles + oriented boxes, extruded from ground to 'top') ---- */
#define CG 8
#define CGN ((WORLD+48)/CG+1)   /* the rows past the south edge hold the beach (PEACE) */
typedef struct{int k,pc;double x,z,hx,hz,c,s,r,top;}Coll;   /* pc: only solid in PEACE mode */
static Coll*cols=NULL;static int nCols=0,capCols=0;
typedef struct{int*v;int n,cap;}IList;
static IList cgrid[CGN*CGN];
static void addCol(Coll k){
  if(nCols==capCols){capCols=capCols?capCols*2:256;cols=realloc(cols,sizeof(Coll)*capCols);}
  const int id=nCols;cols[nCols++]=k;
  const double rad=(k.k?hyp2(k.hx,k.hz):k.r)+1.2;
  const int x0=clampi((int)floor((k.x-rad)/CG),0,CGN-1),x1=clampi((int)floor((k.x+rad)/CG),0,CGN-1),z0=clampi((int)floor((k.z-rad)/CG),0,CGN-1),z1=clampi((int)floor((k.z+rad)/CG),0,CGN-1);
  for(int z=z0;z<=z1;z++)for(int x=x0;x<=x1;x++){IList*l=&cgrid[z*CGN+x];if(l->n==l->cap){l->cap=l->cap?l->cap*2:8;l->v=realloc(l->v,sizeof(int)*l->cap);}l->v[l->n++]=id;}
}
static const IList EMPTYL={0};
static const IList*colsNear(double x,double z){const int gx=(int)floor(x/CG),gz=(int)floor(z/CG);if(gx<0||gz<0||gx>=CGN||gz>=CGN)return &EMPTYL;return &cgrid[gz*CGN+gx];}
static void addBoxCol(double x,double z,double hx,double hz,double yaw,double top){addCol((Coll){.k=1,.x=x,.z=z,.hx=hx,.hz=hz,.c=cos(yaw),.s=sin(yaw),.top=top});}
static void addCircCol(double x,double z,double r,double top){addCol((Coll){.k=0,.x=x,.z=z,.r=r,.top=top});}
static int insideCol(const Coll*k,double x,double z,double pad){if(k->pc&&!peace)return 0;const double dx=x-k->x,dz=z-k->z;if(k->k==0)return dx*dx+dz*dz<(k->r+pad)*(k->r+pad);
  const double lx=k->c*dx-k->s*dz,lz=k->s*dx+k->c*dz;return fabs(lx)<k->hx+pad&&fabs(lz)<k->hz+pad;}
static int solidAt(double x,double y,double z){
  const int c=cellAt(x,z);
  if(c>=0&&ctype[c]==T_TRENCH){if(y<floorH[c])return 1;if(covered[c]&&y<roofH[c]&&y>roofH[c]-0.35)return 1;}
  else if(y<terrainH(x,z))return 1;
  const IList*l=colsNear(x,z);for(int i=0;i<l->n;i++){const Coll*k=&cols[l->v[i]];if(y<k->top&&insideCol(k,x,z,0))return 1;}
  return 0;
}
static int inCanopy(double x,double y,double z){for(int i=0;i<nCanopies;i++){const Canopy*p=&canopies[i];const double dx=x-p->x,dz=z-p->z;if(dx*dx+dz*dz<p->r*p->r*0.7&&y>p->y0+0.8&&y<p->y1-0.8)return 1;}return 0;}

static void addStaticTo(MB*mb,M34 Mm,Static**list,int*nList,int*capList){
  const int n=mb->n;if(n<=0){mbFree(mb);return;}
  const double*M=Mm.m;float*P=malloc(sizeof(float)*n*9);const double*src=mb->p;double x0=1e9,y0=1e9,z0=1e9,x1=-1e9,y1=-1e9,z1=-1e9;
  for(int i=0;i<n*9;i+=3){const double x=src[i],y=src[i+1],z=src[i+2];const double wx=M[0]*x+M[1]*y+M[2]*z+M[3],wy=M[4]*x+M[5]*y+M[6]*z+M[7],wz=M[8]*x+M[9]*y+M[10]*z+M[11];
    P[i]=(float)wx;P[i+1]=(float)wy;P[i+2]=(float)wz;if(wx<x0)x0=wx;if(wx>x1)x1=wx;if(wy<y0)y0=wy;if(wy>y1)y1=wy;if(wz<z0)z0=wz;if(wz>z1)z1=wz;}
  const double cx=(x0+x1)/2,cy=(y0+y1)/2,cz=(z0+z1)/2;double r=0;for(int i=0;i<n*9;i+=3)r=maxd(r,hyp3(P[i]-cx,P[i+1]-cy,P[i+2]-cz));
  Static s;s.n=n;s.P=P;s.cx=cx;s.cy=cy;s.cz=cz;s.r=r;
  s.Lt=malloc(sizeof(float)*(size_t)n);s.J=malloc(sizeof(float)*(size_t)n);s.tree=0;
  for(int t=0;t<n;t++){const float*q=P+t*9;s.Lt[t]=(float)triLight(q[0],q[1],q[2],q[3],q[4],q[5],q[6],q[7],q[8]);s.J[t]=(float)(0.94+0.12*hash2(*nList,t,77));}
  s.UV=malloc(sizeof(float)*6*(size_t)n);for(int i=0;i<6*n;i++)s.UV[i]=(float)mb->uv[i];
  s.C=malloc(sizeof(float)*3*(size_t)n);for(int i=0;i<3*n;i++)s.C[i]=(float)mb->c[i];
  s.T=malloc(n);memcpy(s.T,mb->t,n);s.E=malloc(n);memcpy(s.E,mb->e,n);s.D=malloc(n);memcpy(s.D,mb->d,n);
  s.M=NULL;for(int t=0;t<n;t++)if(mb->m[t]){s.M=malloc(n);memcpy(s.M,mb->m,n);break;}
  if(*nList==*capList){*capList=*capList?*capList*2:256;*list=realloc(*list,sizeof(Static)*(*capList));}
  (*list)[(*nList)++]=s;mbFree(mb);
}
static void addStatic(MB*mb,M34 Mm){addStaticTo(mb,Mm,&statics,&nStatics,&capStatics);}

static int rtTerrainDirty=1;
static void craterAt(double x,double z,double r,double depth,int pre){
  if(pre&&nPreCraters<64)preCraters[nPreCraters++]=(PreCrater){x,z,r,depth};
  const int vx0=(int)maxd(0,floor((x-r)/CELL)),vx1=(int)mind(N,ceil((x+r)/CELL)),vz0=(int)maxd(0,floor((z-r)/CELL)),vz1=(int)mind(N,ceil((z+r)/CELL));
  for(int vz=vz0;vz<=vz1;vz++)for(int vx=vx0;vx<=vx1;vx++){const double dx=vx*CELL-x,dz=vz*CELL-z,d2=(dx*dx+dz*dz)/(r*r);
    if(d2<1){const int i=vz*NV+vx;const double k=1-d2;double nh=hgt[i]-depth*k*k;if(!pre&&nh<hgt0[i]-2.2)nh=hgt0[i]-2.2;hgt[i]=(float)nh;}}
  rtTerrainDirty=1;
  const double cr=r*0.9;const int cx0=(int)maxd(0,floor((x-cr)/CELL)),cx1=(int)mind(N-1,floor((x+cr)/CELL)),cz0=(int)maxd(0,floor((z-cr)/CELL)),cz1=(int)mind(N-1,floor((z+cr)/CELL));
  for(int cz=cz0;cz<=cz1;cz++)for(int cx=cx0;cx<=cx1;cx++){const double dx=(cx+.5)*CELL-x,dz=(cz+.5)*CELL-z;
    if(dx*dx+dz*dz<cr*cr){const int c=cz*N+cx,t=ctype[c];if(t==T_TRENCH)continue;if(pre){if(t!=T_ROAD)ctype[c]=T_MUD;}else ctype[c]=T_SCORCH;}}
}

/* ---- static object builders (RNG call order matches the JS exactly) ---- */
static void tree(double x,double z,int burnt){
  const double g=terrainH(x,z);MB mb;mbInit(&mb,32);
  const double h=burnt?rr(2.4,4.6):rr(3.8,6.4);const double tw=rr(0.26,0.4);
  mbBox(&mb,-tw/2,-0.8,-tw/2,tw/2,h,tw/2,TX_BARK,burnt?CL(0.42,0.38,0.36):W1,"b");
  if(!burnt){
    const double w=rr(2.3,3.4);const double ch=rr(1.7,2.5);const double y0=h-ch*0.5;const double ox=rr(-0.3,0.3);const double oz=rr(-0.3,0.3);
    mbBox(&mb,ox-w/2,y0,oz-w/2,ox+w/2,y0+ch,oz+w/2,TX_LEAF,W1,NULL);
    if(RNG()<0.75){const double w2=w*rr(0.5,0.72);const double px=rr(-0.4,0.4);const double pz=rr(-0.4,0.4);const double yb=y0+ch*0.85;const double top=yb+rr(0.9,1.5);
      mbBox(&mb,px-w2/2,yb,pz-w2/2,px+w2/2,top,pz+w2/2,TX_LEAF,CL(0.9,1,0.9),NULL);}
    if(RNG()<0.5){const double w3=w*rr(0.45,0.6);const double sx=rr(-1,1)*w*0.45;const double sz=rr(-1,1)*w*0.45;const double yb=y0-rr(0.5,0.9);const double top=yb+rr(0.9,1.3);
      mbBox(&mb,sx-w3/2,yb,sz-w3/2,sx+w3/2,top,sz+w3/2,TX_LEAF,CL(1.05,1.05,0.95),NULL);}
    canopies[nCanopies++]=(Canopy){x,z,w*0.5+0.35,g+y0-1,g+y0+ch+1.6};
    lushTrees[nLushTrees++]=(LTree){x,z,g,h,tw,w,ch,y0,ox,oz,0};
  }else{
    for(int k=0;k<2;k++){const int st=mb.n;const double bl=rr(0.7,1.4);mbBox(&mb,-0.06,0,-0.06,0.06,bl,0.06,TX_BARK,CL(0.38,0.35,0.33),"b");
      const double a1=h*rr(0.55,0.9);const double a2=rr(0,TAU);const double a3=rr(0.6,1.1);mbXf(&mb,st,mC(3,mT(0,a1,0),mRY(a2),mRZ(a3)));}
  }
  const double yaw=rr(0,TAU);addStatic(&mb,mC(2,mT(x,g,z),mRY(yaw)));addCircCol(x,z,tw*0.5+0.12,g+h);
  if(!burnt){statics[nStatics-1].tree=1;lushTrees[nLushTrees-1].yaw=yaw;}
}
static void turretInto(MB*mb,double ox,double oy,double oz,double ty){
  const int st=mb->n;
  mbBox(mb,-1.15,0,-1.3,1.15,0.72,1.2,TX_BURNT,CL(0.95,0.95,0.95),NULL);
  mbBox(mb,-0.8,0.72,-0.9,0.8,0.9,0.6,TX_BURNT,CL(0.85,0.85,0.85),"b");
  const int b=mb->n;mbCyl(mb,0,0,0,4.2,0.09,0.08,6,TX_DRONE,CL(0.5,0.48,0.45),1);mbXf(mb,b,mC(2,mT(0,0.4,1.1),mRX(M_PI/2-0.06)));
  const double zs[2]={-0.8,0.25};for(int i=0;i<2;i++)mbBox(mb,-1.3,1.25,zs[i],1.3,1.31,zs[i]+0.06,TX_DRONE,CL(0.4,0.4,0.4),NULL);
  mbBox(mb,-1.3,0.7,-0.8,-1.24,1.31,-0.74,TX_DRONE,CL(0.4,0.4,0.4),NULL);mbBox(mb,1.24,0.7,0.25,1.3,1.31,0.31,TX_DRONE,CL(0.4,0.4,0.4),NULL);
  mbXf(mb,st,mC(2,mT(ox,oy,oz),mRY(ty)));
}
static void tank(double x,double z,double yaw,int turretOff){
  const double g=terrainH(x,z);MB mb;mbInit(&mb,32);
  mbBox(&mb,-1.6,-0.5,-3.1,1.6,1.25,3.1,TX_BURNT,W1,"b");
  mbBox(&mb,-1.78,-0.5,-3.35,-1.18,0.8,3.35,TX_DRONE,CL(0.55,0.5,0.46),"b");
  mbBox(&mb,1.18,-0.5,-3.35,1.78,0.8,3.35,TX_DRONE,CL(0.55,0.5,0.46),"b");
  mbQuadN(&mb,V(-1.6,1.25,3.1),V(1.6,1.25,3.1),V(1.6,0.5,3.6),V(-1.6,0.5,3.6),TX_BURNT,CL(0.9,0.9,0.9),V(0,0.6,0.8),0);
  mbQuadN(&mb,V(-1.6,0.5,3.6),V(1.6,0.5,3.6),V(1.6,-0.3,3.15),V(-1.6,-0.3,3.15),TX_BURNT,CL(0.8,0.8,0.8),V(0,-0.3,1),0);
  {V3 n=V(-1,0,0);mbTri(&mb,V(-1.6,1.25,3.1),V(-1.6,0.5,3.6),V(-1.6,-0.3,3.1),TX_BURNT,CL(0.8,0.8,0.8),7,0,&n,NULL);}
  {V3 n=V(1,0,0);mbTri(&mb,V(1.6,1.25,3.1),V(1.6,0.5,3.6),V(1.6,-0.3,3.1),TX_BURNT,CL(0.8,0.8,0.8),7,0,&n,NULL);}
  if(!turretOff)turretInto(&mb,0,1.25,-0.3,rr(-0.7,0.7));
  addStatic(&mb,mC(2,mT(x,g,z),mRY(yaw)));addBoxCol(x,z,1.78,3.45,yaw,g+1.25);
  if(!turretOff)addCircCol(x-sin(yaw)*0.3,z-cos(yaw)*0.3,1.15,g+1.95);
  else{const double a=yaw+rr(1.2,2);const double d=rr(4.6,6);const double tx=x+sin(a)*d,tz=z+cos(a)*d;MB m2;mbInit(&m2,32);turretInto(&m2,0,0,0,0);
    const double tg=terrainH(tx,tz);const double ry=rr(0,TAU);const double rz=rr(2.6,2.9);addStatic(&m2,mC(3,mT(tx,tg+0.95,tz),mRY(ry),mRZ(rz)));addCircCol(tx,tz,1.3,tg+1.1);}
}
static double hs_x,hs_z,hs_g,hs_c,hs_s,hs_yaw;static MB*hs_mb;
static void hwall(double x0,double z0,double x1,double z1,double y0,double y1){
  mbBox(hs_mb,x0,y0,z0,x1,y1,z1,TX_PLASTER,W1,NULL);
  if(y0<0.5&&y1>0.5){const double lx=(x0+x1)/2,lz=(z0+z1)/2;addBoxCol(hs_x+hs_c*lx+hs_s*lz,hs_z-hs_s*lx+hs_c*lz,(x1-x0)/2,(z1-z0)/2,hs_yaw,hs_g+y1);}
}
static void house(double x,double z,double yaw){
  const double g=terrainH(x,z)-0.05,T=0.35,hl=4,hw=3;MB mb;mbInit(&mb,32);
  hs_x=x;hs_z=z;hs_g=g;hs_c=cos(yaw);hs_s=sin(yaw);hs_yaw=yaw;hs_mb=&mb;
  mbBox(&mb,-hl,-0.7,-hw,hl,0.15,hw,TX_CONC,CL(0.85,0.85,0.82),"b");
  const double f0=-hw,f1=-hw+T,b0=hw-T,b1=hw;
  hwall(-hl,f0,-2.6,f1,0.15,2.7);hwall(-2.6,f0,-1.4,f1,0.15,1.0);hwall(-2.6,f0,-1.4,f1,2.0,2.7);hwall(-1.4,f0,-0.2,f1,0.15,2.7);
  hwall(-0.2,f0,0.8,f1,2.15,2.7);hwall(0.8,f0,2.0,f1,0.15,1.8);hwall(2.0,f0,hl,f1,0.15,0.75);
  hwall(-hl,b0,-1.2,b1,0.15,2.7);hwall(-1.2,b0,0,b1,0.15,1.0);hwall(-1.2,b0,0,b1,2.0,2.7);hwall(0,b0,2.0,b1,0.15,2.2);hwall(2.0,b0,hl,b1,0.15,1.1);
  hwall(-hl,-hw+T,-hl+T,-0.6,0.15,2.7);hwall(-hl,-0.6,-hl+T,0.6,0.15,1.0);hwall(-hl,-0.6,-hl+T,0.6,2.0,2.7);hwall(-hl,0.6,-hl+T,hw-T,0.15,2.7);
  hwall(hl-T,-hw+T,hl,-1.0,0.15,2.1);hwall(hl-T,-1.0,hl,hw-T,0.15,0.6);
  const double rx0=-hl-0.3,rx1=0.6;
  mbQuadN(&mb,V(rx0,2.65,-hw-0.3),V(rx1,2.65,-hw-0.3),V(rx1,4.0,0),V(rx0,4.0,0),TX_ROOF,W1,V(0,0.9,-0.6),1);
  mbQuadN(&mb,V(rx0,2.65,hw+0.3),V(rx1,2.65,hw+0.3),V(rx1,4.0,0),V(rx0,4.0,0),TX_ROOF,W1,V(0,0.9,0.6),1);
  {V3 n=V(-1,0,0);mbTri(&mb,V(-hl,2.7,-hw),V(-hl,2.7,hw),V(-hl,4.0,0),TX_PLASTER,W1,7,1,&n,NULL);}
  mbQuadN(&mb,V(1.0,0.3,-2.4),V(3.6,0.3,-2.4),V(3.6,1.7,1.6),V(1.0,1.7,1.6),TX_ROOF,CL(0.85,0.85,0.85),V(0,1,-0.8),1);
  for(int i=0;i<10;i++){const double rx=rr(1.5,5.6);const double rz=rr(-3.8,3.8);const double sz=rr(0.25,0.6);const int st=mb.n;
    const int tx=RNG()<0.5?TX_BRICK:TX_PLASTER;mbBox(&mb,-sz,-0.2,-sz*0.8,sz,sz*0.7,sz*0.8,tx,CL(0.9,0.88,0.85),"b");
    const double a=rr(0,TAU);const double b=rr(-0.3,0.3);mbXf(&mb,st,mC(3,mT(rx,0.1,rz),mRY(a),mRZ(b)));}
  addStatic(&mb,mC(2,mT(x,g,z),mRY(yaw)));
}
static void truck(double x,double z,double yaw){
  const double g=terrainH(x,z);MB mb;mbInit(&mb,32);
  mbBox(&mb,-1.0,0.25,-3.0,1.0,0.75,3.0,TX_BURNT,CL(0.9,0.9,0.9),NULL);mbBox(&mb,-1.1,0.75,1.5,1.1,2.3,2.9,TX_BURNT,W1,NULL);
  mbBox(&mb,-1.15,0.75,-2.9,-1.0,1.5,1.3,TX_BURNT,CL(0.8,0.8,0.8),NULL);mbBox(&mb,1.0,0.75,-2.9,1.15,1.5,1.3,TX_BURNT,CL(0.8,0.8,0.8),NULL);mbBox(&mb,-1.15,0.75,-3.0,1.15,1.5,-2.85,TX_BURNT,CL(0.8,0.8,0.8),NULL);
  const double wzs[3]={-2.2,-1.0,2.1};
  for(int i=0;i<3;i++)for(int sx=-1;sx<=1;sx+=2){const int st=mb.n;mbCyl(&mb,0,0,-0.18,0.18,0.5,0.5,8,TX_DRONE,CL(0.35,0.33,0.3),1);mbXf(&mb,st,mC(2,mT(sx*1.0,0.5,wzs[i]),mRZ(M_PI/2)));}
  addStatic(&mb,mC(3,mT(x,g-0.2,z),mRY(yaw),mRZ(rr(-0.06,0.06))));addBoxCol(x,z,1.2,3.05,yaw,g+1.5);
}
static void tower(double x,double z){const double g=terrainH(x,z);MB mb;mbInit(&mb,32);
  mbCyl(&mb,0,0,-0.6,11,1.35,1.15,10,TX_BRICK,W1,0);mbCyl(&mb,0,0,11,11.35,1.7,1.7,10,TX_CONC,CL(0.8,0.8,0.8),1);mbCyl(&mb,0,0,11.35,14.3,2.5,2.5,12,TX_BURNT,W1,1);
  mbCyl(&mb,0,0,14.3,15.2,2.5,0.25,12,TX_ROOF,CL(0.75,0.75,0.75),0);mbBox(&mb,-0.6,12.2,2.35,0.4,13.1,2.6,TX_SCORCH,CL(0.3,0.3,0.3),NULL);
  addStatic(&mb,mC(2,mT(x,g,z),mRY(rr(0,TAU))));addCircCol(x,z,1.45,g+11);}
static void hay(double x,double z,double yaw){const double g=terrainH(x,z);MB mb;mbInit(&mb,32);mbCyl(&mb,0,0,-0.65,0.65,0.75,0.75,10,TX_HAY,W1,1);
  addStatic(&mb,mC(3,mT(x,g+0.7,z),mRY(yaw),mRX(M_PI/2)));addCircCol(x,z,0.85,g+1.45);}
static void hedgehog(double x,double z){const double g=terrainH(x,z);MB mb;mbInit(&mb,32);const Col3 t=CL(0.5,0.47,0.44);
  mbBox(&mb,-0.85,-0.07,-0.07,0.85,0.07,0.07,TX_BURNT,t,NULL);mbBox(&mb,-0.07,-0.85,-0.07,0.07,0.85,0.07,TX_BURNT,t,NULL);mbBox(&mb,-0.07,-0.07,-0.85,0.07,0.07,0.85,TX_BURNT,t,NULL);
  mbXf(&mb,0,mC(2,mRX(0.62),mRZ(0.79)));addStatic(&mb,mC(2,mT(x,g+0.55,z),mRY(rr(0,TAU))));addCircCol(x,z,0.62,g+1.15);}
static void tooth(double x,double z){const double g=terrainH(x,z);MB mb;mbInit(&mb,32);const double s=0.48;V3 A=V(0,0.95,0),b[4]={V(-s,-0.3,-s),V(s,-0.3,-s),V(s,-0.3,s),V(-s,-0.3,s)};
  for(int i=0;i<4;i++){V3 p=b[i],q=b[(i+1)%4];V3 n=V((p.v[0]+q.v[0])/2,0.5,(p.v[2]+q.v[2])/2);mbTri(&mb,A,p,q,TX_CONC,CL(0.95,0.95,0.95),7,0,&n,NULL);}
  addStatic(&mb,mC(2,mT(x,g,z),mRY(rr(-0.3,0.3))));addCircCol(x,z,0.5,g+0.95);}
static void sandbags(double x,double z,double yaw,double len,double h){const double g=terrainH(x,z);MB mb;mbInit(&mb,32);mbBox(&mb,-len/2,-0.3,-0.32,len/2,h,0.32,TX_SAND,W1,"b");
  addStatic(&mb,mC(2,mT(x,g,z),mRY(yaw)));addBoxCol(x,z,len/2,0.32,yaw,g+h);}
static void crate(double x,double z,double yaw){const double g=terrainH(x,z);MB mb;mbInit(&mb,32);mbBox(&mb,-0.45,-0.2,-0.3,0.45,0.5,0.3,TX_CRATE,W1,"b");
  addStatic(&mb,mC(2,mT(x,g,z),mRY(yaw)));addBoxCol(x,z,0.45,0.3,yaw,g+0.5);}
static void pole(double x,double z,double lean){const double g=terrainH(x,z);MB mb;mbInit(&mb,32);mbCyl(&mb,0,0,-0.5,7.5,0.13,0.11,6,TX_BARK,CL(0.7,0.65,0.6),1);
  mbBox(&mb,-1.1,6.8,-0.06,1.1,6.95,0.06,TX_BARK,CL(0.6,0.55,0.5),NULL);addStatic(&mb,mC(3,mT(x,g,z),mRY(rr(-0.2,0.2)),mRX(lean)));addCircCol(x,z,0.22,g+7);}
static int spotOK(double x,double z,double r){for(double dz=-r;dz<=r;dz+=1)for(double dx=-r;dx<=r;dx+=1){const int c=cellAt(x+dx,z+dz);if(c<0||ctype[c]==T_TRENCH)return 0;}return 1;}
static void freeSpot(double x,double z,double*ox,double*oz){
  for(double r=0;r<10;r+=0.75){for(double a=0;a<TAU;a+=0.5){const double px=x+sin(a)*r,pz=z+cos(a)*r;int ok=1;const IList*l=colsNear(px,pz);
    for(int i=0;i<l->n;i++)if(insideCol(&cols[l->v[i]],px,pz,0.9)){ok=0;break;}
    if(ok){*ox=px;*oz=pz;return;}if(r==0)break;}}
  *ox=x;*oz=z;}

typedef struct{int a,b;}Gap;
typedef struct{Gap g[4];int n;}Gaps;
static Gaps mkGaps(void){Gaps G;G.n=0;const int k=2+(int)floor(RNG()*2);for(int i=0;i<k;i++){const int s=(int)floor(rr(4,N-10));G.g[G.n].a=s;G.g[G.n].b=s+3+(int)floor(RNG()*4);G.n++;}return G;}
static int inGap(const Gaps*G,int i){for(int k=0;k<G->n;k++)if(i>=G->g[k].a&&i<G->g[k].b)return 1;return 0;}
static void markT(int cx,int cz){if(cx<1||cz<1||cx>=N-1||cz>=N-1)return;const int c=cz*N+cx;if(ctype[c]==T_ROAD)return;if(ctype[c]!=T_TRENCH){ctype[c]=T_TRENCH;trenchCells[nTrenchCells++]=c;}}
static int carve(int cx,int cz,int dx,int dz,int len,IP*path){
  int x=cx,z=cz,off=0,side=1,i=0,np=0;
  while(i<len){
    const int seg=3+(int)floor(RNG()*3);for(int s=0;s<seg&&i<len;s++,i++){markT(x,z);if(path)path[np]=(IP){x,z};np++;x+=dx;z+=dz;}
    const int jog=1+(int)floor(RNG()*2);if(abs(off+side*jog)>2)side=-side;
    for(int j=0;j<jog;j++){markT(x,z);if(path)path[np]=(IP){x,z};np++;x+=side*dz;z+=side*dx;off+=side;}
    side=-side;
  }
  return np;
}
static void coverPath(const IP*path,int np,int i0,int step){
  for(int i=i0;i<np-2;i+=step)for(int j=0;j<2;j++){const IP p=path[i+j];const int c=p.z*N+p.x;if(ctype[c]!=T_TRENCH)continue;covered[c]=1;const int iv=p.z*NV+p.x;
    roofH[c]=(float)(maxd(maxd(hgt[iv],hgt[iv+1]),maxd(hgt[iv+NV],hgt[iv+NV+1]))+0.3);}
}
static void addPoi(const char*n,double x,double z){double px,pz;freeSpot(x,z,&px,&pz);snprintf(POIS[nPois].n,sizeof POIS[0].n,"%s",n);POIS[nPois].x=px;POIS[nPois].z=pz;nPois++;}

/* wildflowers: poppies, cornflowers, chamomile, thistles, mullein, wild roses and feather grass in
 * clumps across the steppe. Their own seed (and the RNG put back after), the same in badaboom.html. */
/* a stem is one thin two-sided triangle, a flower head two crossed diamonds: five triangles a flower */
static void wfStem(MB*mb,double x,double y,double z,double h,double lean,double ly,Col3 c){
  const int st=mb->n;mbTri(mb,V(-0.025,0,0),V(0.025,0,0),V(0,h,0),TX_FLAT,c,0,1,NULL,NULL);mbXf(mb,st,mC(3,mT(x,y,z),mRY(ly),mRZ(lean)));}
static void wfHead(MB*mb,double x,double y,double z,double r,double sy,Col3 c){
  mbTri(mb,V(x-r,y,z),V(x,y+r*sy,z),V(x+r,y,z),TX_FLAT,c,0,1,NULL,NULL);mbTri(mb,V(x-r,y,z),V(x+r,y,z),V(x,y-r*sy,z),TX_FLAT,c,0,1,NULL,NULL);
  mbTri(mb,V(x,y,z-r),V(x-r*0.7,y+r*0.3*sy,z),V(x,y,z+r),TX_FLAT,c,0,1,NULL,NULL);mbTri(mb,V(x,y,z-r),V(x,y,z+r),V(x+r*0.7,y+r*0.3*sy,z),TX_FLAT,c,0,1,NULL,NULL);}
static void wildPlant(MB*mb,int sp,double x,double y,double z){
  const Col3 G=CL(0.32,0.5,0.22);
  switch(sp){
    case 0:case 1:case 2:{ /* poppy, cornflower, chamomile */
      static const double HH[3][2]={{0.35,0.6},{0.4,0.7},{0.25,0.45}},HR[3]={0.1,0.08,0.075},HC[3][3]={{0.92,0.12,0.08},{0.25,0.42,0.96},{0.97,0.97,0.92}};
      const double h=rr(HH[sp][0],HH[sp][1]),ln=rr(-0.15,0.15),ly=rr(0,TAU);wfStem(mb,x,y,z,h,ln,ly,G);
      const double tx=x-sin(ln)*h*cos(ly),tz=z+sin(ln)*h*sin(ly);
      wfHead(mb,tx,y+h*cos(ln),tz,HR[sp],sp==1?1:0.7,CL(HC[sp][0],HC[sp][1],HC[sp][2]));
      if(sp==2)wfHead(mb,tx,y+h*cos(ln)+0.03,tz,0.03,1,CL(1,0.85,0.2));break;}
    case 3:{ /* thistle */
      const double h=rr(0.7,1.1),ly=rr(0,TAU);wfStem(mb,x,y,z,h,0,ly,G);wfHead(mb,x,y+h,z,0.11,1.1,CL(0.64,0.26,0.72));
      for(int k=0;k<3;k++){const double a=ly+k*TAU/3,ca=sin(a),cz=cos(a),yy=y+h*rr(0.25,0.6);
        mbTri(mb,V(x,yy,z),V(x+ca*0.28,yy+0.12,z+cz*0.28),V(x+cz*0.06,yy+0.02,z-ca*0.06),TX_FLAT,CL(0.28,0.42,0.22),0,1,NULL,NULL);}break;}
    case 4:{ /* mullein: a tall yellow spike over a grey-green rosette */
      const double h=rr(1.0,1.6);mbBox(mb,x-0.025,y,z-0.025,x+0.025,y+h*0.6,z+0.025,TX_FLAT,CL(0.5,0.58,0.4),"b");
      mbBox(mb,x-0.05,y+h*0.6,z-0.05,x+0.05,y+h,z+0.05,TX_FLAT,CL(0.98,0.84,0.22),"b");
      for(int k=0;k<4;k++){const double a=k*TAU/4+rr(-0.3,0.3),ca=sin(a),cz=cos(a);
        mbTri(mb,V(x+cz*0.08,y+0.03,z-ca*0.08),V(x+ca*0.35,y+0.08,z+cz*0.35),V(x-cz*0.08,y+0.03,z+ca*0.08),TX_FLAT,CL(0.55,0.62,0.48),0,1,NULL,NULL);}break;}
    case 5:{ /* wild rose bush */
      const double r=rr(0.45,0.7);{const int st=mb->n;mbIco(mb,r,TX_FLAT,CL(0.3,0.48,0.22));mbXf(mb,st,mC(2,mT(x,y+r*0.55,z),mS(1,0.75,1)));}
      for(int k=0;k<7;k++){const double a=RNG()*TAU,e=rr(0.1,1.1);wfHead(mb,x+cos(a)*cos(e)*r,y+r*0.55+sin(e)*r*0.75,z+sin(a)*cos(e)*r,0.08,0.8,CL(1,0.56,0.7));}break;}
    default:{ /* feather grass */
      for(int k=0;k<6;k++){const double a=RNG()*TAU,h=rr(0.6,0.9),l=rr(0.15,0.4),ca=sin(a),cz=cos(a);
        mbTri(mb,V(x-cz*0.02,y,z+ca*0.02),V(x+cz*0.02,y,z-ca*0.02),V(x+ca*l,y+h,z+cz*l),TX_FLAT,CL(0.86,0.86,0.72),0,1,NULL,NULL);}break;}
  }
}
static void wildFlowers(void){
  const uint32_t saved=rngState;rngSeed(777123);
  MB ch[144];for(int i=0;i<144;i++)mbInit(&ch[i],32);
  for(int k=0;k<520;k++){
    const double cx=rr(4,WORLD-4),cz=rr(4,WORLD-4);const int sp=(int)floor(RNG()*7);
    const int n=sp==5?1:sp==4?2+(int)floor(RNG()*3):5+(int)floor(RNG()*8);
    const int c=cellAt(cx,cz);if(c<0||ctype[c]==T_TRENCH||ctype[c]==T_ROAD||!spotOK(cx,cz,1))continue;
    for(int i=0;i<n;i++){const double x=cx+rr(-1.4,1.4),z=cz+rr(-1.4,1.4);const int c2=cellAt(x,z);if(c2<0||ctype[c2]==T_TRENCH||ctype[c2]==T_ROAD)continue;
      const int q=clampi((int)floor(z/16),0,11)*12+clampi((int)floor(x/16),0,11);wildPlant(&ch[q],sp,x,terrainH(x,z)-0.02,z);}
  }
  for(int i=0;i<144;i++)addStatic(&ch[i],I3);
  rngState=saved;
}
static void genWorld(void){
  rngSeed(4242);nPreCraters=0;
  for(int vz=0;vz<NV;vz++)for(int vx=0;vx<NV;vx++){const double x=vx*CELL,z=vz*CELL;
    double h=3.4*vnoise(x/48,z/48,1,0)+1.4*vnoise(x/17,z/17,2,0)+0.35*vnoise(x/6,z/6,3,0);
    const double dz=z-(176+6*sin(x/19)+3*sin(x/7.3));h-=3.2*exp(-dz*dz/50);hgt[vz*NV+vx]=(float)h;}
  int XL[4],ZL[4];const double xv[4]={34,76,120,160},zv[4]={38,84,128,164};
  for(int i=0;i<4;i++)XL[i]=(int)floor((xv[i]+rr(-3,3))/CELL);
  for(int i=0;i<4;i++)ZL[i]=(int)floor((zv[i]+rr(-3,3))/CELL);
  const int bxs[6]={0,XL[0],XL[1],XL[2],XL[3],N},bzs[6]={0,ZL[0],ZL[1],ZL[2],ZL[3],N};const int crops[7]={T_WHEAT,T_SUN,T_PLOW,T_GRASS,T_WHEAT,T_SUN,T_GRASS};
  for(int i=0;i<5;i++)for(int j=0;j<5;j++){const int ty=crops[(int)floor(RNG()*7)];for(int cz=bzs[j];cz<bzs[j+1];cz++)for(int cx=bxs[i];cx<bxs[i+1];cx++)ctype[cz*N+cx]=(uint8_t)ty;}
  for(int c=0;c<N*N;c++)ctint[c]=(float)(0.93+0.14*RNG());
  roadZ=ZL[1]-1;roadX=XL[2]+1;
  for(int cx=0;cx<N;cx++)ctype[roadZ*N+cx]=T_ROAD;
  for(int cz=0;cz<N;cz++)ctype[cz*N+roadX]=T_ROAD;
  Gaps gX[4],gZ[4];for(int i=0;i<4;i++)gX[i]=mkGaps();for(int i=0;i<4;i++)gZ[i]=mkGaps();
  for(int li=0;li<4;li++)for(int cz=0;cz<N;cz++){const int c=cz*N+XL[li];if(ctype[c]!=T_ROAD&&!inGap(&gX[li],cz))ctype[c]=T_FOREST;}
  for(int li=0;li<4;li++)for(int cx=0;cx<N;cx++){const int c=ZL[li]*N+cx;if(ctype[c]!=T_ROAD&&!inGap(&gZ[li],cx))ctype[c]=T_FOREST;}
  for(int k=0;k<60;k++){const int big=k<6;const double x=rr(6,WORLD-6);const double z=rr(6,WORLD-6);const double r=big?rr(3.6,4.6):rr(1.5,2.7);const double d=big?rr(1.1,1.5):rr(0.35,0.75);craterAt(x,z,r,d,1);}
  /* trenches: zigzag paths of grid cells */
  nTrenchCells=0;
  nTrenchMain=carve(XL[1]+2,3,0,1,N-8,trenchMain);
  nTrenchSouth=carve(5,ZL[2]-2,1,0,XL[2]-8,trenchSouth);
  carve(roadX+3,roadZ-4,1,0,9,NULL);
  carve(XL[3]-3,ZL[2]+3,0,1,7,NULL);
  for(int t=0;t<nTrenchCells;t++){const int c=trenchCells[t],cx=c%N,cz=c/N,i=cz*NV+cx;floorH[c]=(float)(mind(mind(hgt[i],hgt[i+1]),mind(hgt[i+NV],hgt[i+NV+1]))-1.75);}
  for(int it=0;it<10;it++)for(int t=0;t<nTrenchCells;t++){const int c=trenchCells[t],cx=c%N,cz=c/N;static const int O[4][2]={{1,0},{-1,0},{0,1},{0,-1}};
    for(int o=0;o<4;o++){const int n=(cz+O[o][1])*N+cx+O[o][0];if(ctype[n]==T_TRENCH&&floorH[c]>floorH[n]+0.35)floorH[c]=(float)(floorH[n]+0.35);}}
  memset(covered,0,sizeof covered);
  coverPath(trenchMain,nTrenchMain,9,14);coverPath(trenchSouth,nTrenchSouth,12,20);
  /* ---- statics ---- */
  nStatics=0;nCols=0;for(int i=0;i<CGN*CGN;i++)cgrid[i].n=0;nCanopies=0;nLushTrees=0;
  for(int li=0;li<4;li++){const int lx=XL[li];for(double z=rr(0.5,2.5);z<WORLD-0.5;z+=rr(2.5,3.6)){if(inGap(&gX[li],(int)floor(z/CELL)))continue;
    const double x=(lx+0.5)*CELL+rr(-0.55,0.55);const int c=cellAt(x,z);if(c<0||ctype[c]==T_TRENCH||ctype[c]==T_ROAD)continue;tree(x,z,RNG()<0.3);}}
  for(int li=0;li<4;li++){const int lz=ZL[li];for(double x=rr(0.5,2.5);x<WORLD-0.5;x+=rr(2.5,3.6)){if(inGap(&gZ[li],(int)floor(x/CELL)))continue;
    const double z=(lz+0.5)*CELL+rr(-0.55,0.55);const int c=cellAt(x,z);if(c<0||ctype[c]==T_TRENCH||ctype[c]==T_ROAD)continue;tree(x,z,RNG()<0.3);}}
  for(int c=0;c<N*N;c++)if(covered[c]){const double X0=(c%N)*CELL,Z0=(c/N)*CELL,rh=roofH[c];MB mb;mbInit(&mb,32);
    mbBox(&mb,X0-0.25,rh-0.32,Z0-0.25,X0+CELL+0.25,rh,Z0+CELL+0.25,TX_BARK,CL(0.75,0.7,0.62),NULL);mbBox(&mb,X0-0.1,rh,Z0+0.15,X0+CELL+0.1,rh+0.26,Z0+0.75,TX_SAND,W1,"b");addStatic(&mb,I3);}
  for(int i=4;i<nTrenchMain;i+=7){const IP p=trenchMain[i];const double x=(p.x+1)*CELL+0.5,z=(p.z+0.5)*CELL;if(spotOK(x,z,0.6))sandbags(x,z,M_PI/2,2.2,0.78);}
  house(150,104,0.1);house(46,58,-0.3);
  {const double sb[3][3]={{143,99,0.2},{155,111,1.5},{52,52,0.5}};for(int i=0;i<3;i++)if(spotOK(sb[i][0],sb[i][1],1.5))sandbags(sb[i][0],sb[i][1],sb[i][2],2.4,0.78);}
  tank(136,140,0.6,0);tank(143,151,2.2,1);tank(129,153,-0.9,0);tank(57,108,1.3,1);
  truck(64,(roadZ+0.5)*CELL+2.4,M_PI/2+0.25);truck(172,(roadZ+0.5)*CELL-2.6,M_PI/2-0.4);
  tower(100,150);
  for(int k=0;k<10;k++){const double x=rr(158,176);const double z=rr(36,54);if(spotOK(x,z,1))hay(x,z,rr(0,TAU));}
  for(int k=0;k<9;k++){const double x=roadX*CELL-4-k*2.7,z=(roadZ+0.5)*CELL+3+rr(-0.5,0.5);if(spotOK(x,z,1))hedgehog(x,z);}
  for(int i=0;i<11;i++){tooth(94+i*2.2,62);tooth(95.1+i*2.2,63.7);}
  for(int x=10;x<WORLD;x+=22){const double z=roadZ*CELL-1.2;if(spotOK(x,z,0.5)){const double lean=RNG()<0.3?rr(-0.25,0.25):0;pole(x,z,lean);}}
  for(int k=0;k<14;k++){const IP p=trenchMain[(int)floor(RNG()*nTrenchMain)];const double x=(p.x+rr(1.6,2.6))*CELL;const double z=(p.z+rr(0,1))*CELL;if(spotOK(x,z,1))crate(x,z,rr(0,TAU));}
  wildFlowers();
  /* ---- points of interest ---- */
  nPois=0;
  {const IP tm=trenchMain[(int)floor(nTrenchMain*0.5)];addPoi("TRENCH LINE \"BEREZA\"",(tm.x+.5)*CELL,(tm.z+.5)*CELL);}
  for(int c=N*60;c<N*N;c++)if(covered[c]){addPoi("DUGOUT \"VOVK\"",(c%N+.5)*CELL,(c/N+.5)*CELL);break;}
  addPoi("KHUTIR FARM RUINS",150,95);addPoi("OLD FARMSTEAD",46,49);addPoi("CROSSROADS",(roadX+.5)*CELL+4,(roadZ+.5)*CELL+4);
  addPoi("WATER TOWER",104.5,146);addPoi("TANK GRAVEYARD",134,146);addPoi("HAY FIELD",166,60);
  addPoi("BALKA RAVINE",60,176+6*sin(60.0/19)+3*sin(60/7.3));
  {const IP ts=trenchSouth[(int)floor(nTrenchSouth*0.3)];addPoi("SOUTH TRENCH",(ts.x+.5)*CELL,(ts.z+.5)*CELL);}
  addPoi("DRAGON'S TEETH",105,58);
  {int have=0;double bx=0,bz=0,bd=1e9;for(int c=0;c<N*N;c++)if(ctype[c]==T_SUN){const double x=(c%N+.5)*CELL,z=(c/N+.5)*CELL,d=hyp2(x-140,z-30);if(d<bd){bd=d;bx=x;bz=z;have=1;}}
   if(have)addPoi("SUNFLOWER FIELD",bx,bz);}
  /* spawn at the start of a straight north-running trench segment, facing along it */
  int si=4;for(int i=2;i<nTrenchMain-4;i++){const IP a=trenchMain[i];int ok=1;for(int j=1;j<=3;j++){const IP b=trenchMain[i+j];if(b.x!=a.x||b.z!=a.z+j){ok=0;break;}}if(ok){si=i;break;}}
  const IP sp=trenchMain[si];spawnX=(sp.x+.5)*CELL;spawnZ=(sp.z+.5)*CELL;
}

/* ---------------- world drawing ---------------- */
static double TVX[NV*NV],TVY[NV*NV],TVZ[NV*NV];
static void trWall(int nx,int nzc,double ax,double az,double bx,double bz,double ta,double tb,double f,int ix,int iz){
  if(nx>=0&&nzc>=0&&nx<N&&nzc<N){const int n=nzc*N+nx;if(ctype[n]==T_TRENCH){ta=tb=floorH[n];}}
  if(ta<f)ta=f;
  if(tb<f)tb=f;
  if(ta<=f+0.02&&tb<=f+0.02)return;
  if((bz-az)*ix-(bx-ax)*iz<0){double t=ax;ax=bx;bx=t;t=az;az=bz;bz=t;t=ta;ta=tb;tb=t;}
  const double L=(AMB+DIF*maxd(0,ix*LX+iz*LZ))*0.86;
  if(LUSHY){for(int k=0;k<4;k++){const double a0=f+(ta-f)*k/4,a1=f+(ta-f)*(k+1)/4,b0=f+(tb-f)*k/4,b1=f+(tb-f)*(k+1)/4;setMatJ(TX_PLANK,1,1,1,L,0,0,(k&1)?0.86:1.04);
    wtri(ax,a0,az,ax,a1,az,bx,b0,bz,0,0,0,0,0,0,0);wtri(ax,a1,az,bx,b1,bz,bx,b0,bz,0,0,0,0,0,0,0);}return;}
  setMat(TX_PLANK,1,1,1,L,0,0);
  wtri(ax,f,az,ax,ta,az,bx,f,bz,0,-f*32,0,-ta*32,64,-f*32,5);
  wtri(ax,ta,az,bx,tb,bz,bx,f,bz,0,-ta*32,64,-tb*32,64,-f*32,3);
}
static void drawTrenchCell(int cx,int cz){
  const int c=cz*N+cx,i=cz*NV+cx;const double f=floorH[c],X0=cx*CELL,X1=X0+CELL,Z0=cz*CELL,Z1=Z0+CELL;
  if(LUSHY){for(int k=0;k<4;k++){const double xa=X0+k*0.5,xb=xa+0.5;setMatJ(TX_DUCK,1,1,1,(AMB+DIF*LY)*0.78,0,0,(k&1)?0.84:1.04);wtri(xa,f,Z0,xa,f,Z1,xb,f,Z1,0,0,0,0,0,0,0);wtri(xa,f,Z0,xb,f,Z1,xb,f,Z0,0,0,0,0,0,0,0);}}
  else{setMat(TX_DUCK,1,1,1,(AMB+DIF*LY)*0.78,0,0);
  wtri(X0,f,Z0,X0,f,Z1,X1,f,Z1,0,0,0,64,64,64,3);wtri(X0,f,Z0,X1,f,Z1,X1,f,Z0,0,0,64,64,64,0,6);}
  trWall(cx-1,cz,X0,Z0,X0,Z1,hgt[i],hgt[i+NV],f,1,0);
  trWall(cx+1,cz,X1,Z0,X1,Z1,hgt[i+1],hgt[i+NV+1],f,-1,0);
  trWall(cx,cz-1,X0,Z0,X1,Z0,hgt[i],hgt[i+1],f,0,1);
  trWall(cx,cz+1,X0,Z1,X1,Z1,hgt[i+NV],hgt[i+NV+1],f,0,-1);
}
static void drawTerrain(void){
  const int RC=(int)ceil(FAR/CELL)+1,pcx=(int)floor(CX/CELL),pcz=(int)floor(CZ/CELL);
  const int cx0=pcx-RC<0?0:pcx-RC,cx1=pcx+RC>N-1?N-1:pcx+RC,cz0=pcz-RC<0?0:pcz-RC,cz1=pcz+RC>N-1?N-1:pcz+RC;
  if(cx0>cx1||cz0>cz1)return;
  for(int vz=cz0;vz<=cz1+1;vz++)for(int vx=cx0;vx<=cx1+1;vx++){const int i=vz*NV+vx;const double dx=vx*CELL-CX,dy=hgt[i]-CY,dz=vz*CELL-CZ;TVX[i]=dx*M00+dz*M02;TVY[i]=dx*M10+dy*M11+dz*M12;TVZ[i]=dx*M20+dy*M21+dz*M22;}
  const double far2=(FAR+CELL*1.5)*(FAR+CELL*1.5);
  for(int cz=cz0;cz<=cz1;cz++){
    const double ddz=(cz+0.5)*CELL-CZ;
    for(int cx=cx0;cx<=cx1;cx++){
      const double ddx=(cx+0.5)*CELL-CX;if(ddx*ddx+ddz*ddz>far2)continue;
      const int i00=cz*NV+cx,i10=i00+1,i01=i00+NV,i11=i01+1;
      const double x00=TVX[i00],x10=TVX[i10],x01=TVX[i01],x11=TVX[i11],z00=TVZ[i00],z10=TVZ[i10],z01=TVZ[i01],z11=TVZ[i11];
      if(x00>z00*KX&&x10>z10*KX&&x01>z01*KX&&x11>z11*KX)continue;
      if(-x00>z00*KX&&-x10>z10*KX&&-x01>z01*KX&&-x11>z11*KX)continue;
      const int c=cz*N+cx,ty=ctype[c];
      if(ty==T_TRENCH){drawTrenchCell(cx,cz);continue;}
      if(z00<NEAR&&z10<NEAR&&z01<NEAR&&z11<NEAR)continue;
      const double h00=hgt[i00],h10=hgt[i10],h01=hgt[i01],h11=hgt[i11],X0=cx*CELL,X1=X0+CELL,Z0=cz*CELL,Z1=Z0+CELL;
      const int tex=CTEX[ty];const double tn=ctint[c],y00=TVY[i00],y10=TVY[i10],y01=TVY[i01],y11=TVY[i11];
      if(((cx+cz)&1)==0){
        setMat(tex,tn,tn,tn,triLight(X0,h00,Z0,X1,h11,Z1,X1,h10,Z0),0,0);cvSet(0,x00,y00,z00,0,0);cvSet(5,x11,y11,z11,32,32);cvSet(10,x10,y10,z10,32,0);tri3(6);
        setMat(tex,tn,tn,tn,triLight(X0,h00,Z0,X0,h01,Z1,X1,h11,Z1),0,0);cvSet(0,x00,y00,z00,0,0);cvSet(5,x01,y01,z01,0,32);cvSet(10,x11,y11,z11,32,32);tri3(3);
      }else{
        setMat(tex,tn,tn,tn,triLight(X0,h00,Z0,X0,h01,Z1,X1,h10,Z0),0,0);cvSet(0,x00,y00,z00,0,0);cvSet(5,x01,y01,z01,0,32);cvSet(10,x10,y10,z10,32,0);tri3(5);
        setMat(tex,tn,tn,tn,triLight(X1,h10,Z0,X0,h01,Z1,X1,h11,Z1),0,0);cvSet(0,x10,y10,z10,32,0);cvSet(5,x01,y01,z01,0,32);cvSet(10,x11,y11,z11,32,32);tri3(6);
      }
    }
  }
}
static void drawStatics(const Static*list,int nList){
  const int lush=LUSHY;
  for(int s=0;s<nList;s++){
    const Static*o=&list[s];if(lush&&o->tree)continue;
    const double dx=o->cx-CX,dy=o->cy-CY,dz=o->cz-CZ,x=dx*M00+dz*M02,y=dx*M10+dy*M11+dz*M12,z=dx*M20+dy*M21+dz*M22,r=o->r;
    if(z<-r||z-r>FAR)continue;
    if(x-z*KX>r*KXN||-x-z*KX>r*KXN||y-z*KY>r*KYN||-y-z*KY>r*KYN)continue;
    const float*P=o->P,*UV=o->UV,*C=o->C,*Lt=o->Lt,*J=o->J;const uint8_t*T=o->T,*E=o->E,*D=o->D;const int n=o->n;
    for(int t=0;t<n;t++){
      const int p=t*9,u=t*6;
      for(int k=0;k<3;k++){const int q=p+k*3,c=k*5;const double ex=P[q]-CX,ey=P[q+1]-CY,ez=P[q+2]-CZ;CV[c]=ex*M00+ez*M02;CV[c+1]=ex*M10+ey*M11+ez*M12;CV[c+2]=ex*M20+ey*M21+ez*M22;CV[c+3]=UV[u+k*2];CV[c+4]=UV[u+k*2+1];}
      if(o->M)RT_MID=o->M[t];
      setMatJ(T[t],C[t*3],C[t*3+1],C[t*3+2],Lt[t],0,D[t],J[t]);tri3(E[t]);
    }
    RT_MID=0;
  }
}
static void gtri(double ax,double ay,double az,double bx,double by,double bz,double cx,double cy,double cz){camXf(ax,ay,az,0);camXf(bx,by,bz,5);camXf(cx,cy,cz,10);CV[3]=CV[4]=CV[8]=CV[9]=CV[13]=CV[14]=0;tri3(0);}
static void groundDisc(double x,double z,double r,int seg,double lift){const double y0=surfaceH(x,z)+lift;double px=x+r,pz=z,py=surfaceH(px,pz)+lift;
  for(int i=1;i<=seg;i++){const double a=(double)i/seg*TAU,nx=x+cos(a)*r,nzz=z+sin(a)*r,ny=surfaceH(nx,nzz)+lift;gtri(x,y0,z,px,py,pz,nx,ny,nzz);px=nx;py=ny;pz=nzz;}}
static void groundRing(double x,double z,double r0,double r1,int seg,double lift){
  for(int i=0;i<seg;i++){const double a0=(double)i/seg*TAU,a1=(double)(i+1)/seg*TAU,c0=cos(a0),s0=sin(a0),c1=cos(a1),s1=sin(a1);
    const double ax=x+c0*r0,az=z+s0*r0,bx=x+c0*r1,bz=z+s0*r1,cx=x+c1*r1,cz=z+s1*r1,dx=x+c1*r0,dz=z+s1*r0;
    const double ay=surfaceH(ax,az)+lift,by=surfaceH(bx,bz)+lift,cy=surfaceH(cx,cz)+lift,dy=surfaceH(dx,dz)+lift;
    gtri(ax,ay,az,bx,by,bz,cx,cy,cz);gtri(ax,ay,az,cx,cy,cz,dx,dy,dz);}}

/* ---------------- dynamic meshes ---------------- */
static void peaceMeshes(void);
static Mesh M_UNIT,M_ICO,M_OCTA,M_DISC,M_DROP,M_HEAVY,M_FPV,M_VOG,M_BOMB,M_GUN,M_PUMP,M_FLASH,M_GUN3,M_CRATE;
static double ROT[3][6][4];static int nROT[3];
static void buildMeshes(void){
  MB b;
  mbInit(&b,32);mbBox(&b,-.5,-.5,-.5,.5,.5,.5,TX_FLAT,W1,NULL);M_UNIT=mbMesh(&b);
  mbInit(&b,32);mbIco(&b,1,TX_FLAT,W1);M_ICO=mbMesh(&b);
  mbInit(&b,32);mbOcta(&b,1,TX_FLAT,W1);M_OCTA=mbMesh(&b);
  mbInit(&b,32);for(int i=0;i<6;i++){const double a0=i/6.0*TAU,a1=(i+1)/6.0*TAU;mbTri(&b,V(0,0,0),V(sin(a0),0,cos(a0)),V(sin(a1),0,cos(a1)),TX_FLAT,W1,2,1,NULL,NULL);}M_DISC=mbMesh(&b);
  static const int SQ[4][2]={{1,1},{1,-1},{-1,1},{-1,-1}};
  /* dropper (Mavic-style quad) */
  mbInit(&b,64);
  mbBox(&b,-.08,-.045,-.13,.08,.05,.13,TX_DRONE,W1,NULL);mbBox(&b,-.045,-.07,.1,.045,-.02,.16,TX_DRONE,CL(.55,.55,.6),NULL);mbBox(&b,-.05,.05,-.08,.05,.075,.06,TX_DRONE,CL(.8,.8,.85),NULL);
  for(int q=0;q<4;q++){const int sx=SQ[q][0],sz=SQ[q][1];int s=b.n;mbBox(&b,-.012,-.012,0,.012,.012,.2,TX_DRONE,CL(.85,.85,.85),NULL);mbXf(&b,s,mC(2,mT(0,.02,0),mRY(atan2(sx,sz))));
    s=b.n;mbCyl(&b,0,0,0,.04,.024,.02,6,TX_DRONE,CL(.45,.45,.45),1);mbXf(&b,s,mT(sx*.1414,.02,sz*.1414));
    double*r=ROT[0][nROT[0]++];r[0]=sx*.1414;r[1]=.065;r[2]=sz*.1414;r[3]=.12;}
  mbBox(&b,.07,-.02,.12,.085,0,.135,TX_FLAT,CL(1,.15,.1),NULL);mbBox(&b,-.085,-.02,.12,-.07,0,.135,TX_FLAT,CL(.15,1,.2),NULL);
  M_DROP=mbMesh(&b);
  /* heavy hexacopter */
  mbInit(&b,48);
  mbBox(&b,-.16,-.07,-.16,.16,.07,.16,TX_DRONE,CL(.9,.9,.95),NULL);mbBox(&b,-.1,.07,-.12,.1,.13,.12,TX_OLIVE,CL(.7,.7,.6),NULL);
  for(int i=0;i<6;i++){const double a=i/6.0*TAU+M_PI/6;int s=b.n;mbBox(&b,-.02,-.02,0,.02,.02,.58,TX_DRONE,CL(.8,.8,.8),NULL);mbXf(&b,s,mC(2,mT(0,.02,0),mRY(a)));
    const double px=sin(a)*.58,pz=cos(a)*.58;s=b.n;mbCyl(&b,0,0,0,.07,.05,.04,6,TX_DRONE,CL(.4,.4,.4),1);mbXf(&b,s,mT(px,.02,pz));
    double*r=ROT[1][nROT[1]++];r[0]=px;r[1]=.1;r[2]=pz;r[3]=.26;}
  for(int sx=-1;sx<=1;sx+=2){mbBox(&b,sx*.14-.012,-.4,-.15,sx*.14+.012,-.07,-.13,TX_DRONE,CL(.5,.5,.5),NULL);mbBox(&b,sx*.14-.012,-.4,.13,sx*.14+.012,-.07,.15,TX_DRONE,CL(.5,.5,.5),NULL);
    mbBox(&b,sx*.14-.015,-.42,-.25,sx*.14+.015,-.39,.25,TX_DRONE,CL(.5,.5,.5),NULL);}
  M_HEAVY=mbMesh(&b);
  /* FPV with RPG warhead */
  mbInit(&b,64);
  mbBox(&b,-.05,-.01,-.08,.05,.012,.08,TX_DRONE,CL(.7,.7,.7),NULL);mbBox(&b,-.035,.012,-.06,.035,.05,.03,TX_FLAT,CL(.85,.2,.15),NULL);mbBox(&b,-.02,-.005,.06,.02,.03,.09,TX_DRONE,CL(.4,.4,.4),NULL);
  for(int q=0;q<4;q++){const int sx=SQ[q][0],sz=SQ[q][1];const int s=b.n;mbBox(&b,-.01,-.008,0,.01,.006,.13,TX_DRONE,CL(.8,.8,.8),NULL);mbXf(&b,s,mRY(atan2(sx,sz)));
    double*r=ROT[2][nROT[2]++];r[0]=sx*.092;r[1]=.02;r[2]=sz*.092;r[3]=.075;}
  {int s=b.n;mbCyl(&b,0,0,0,.2,.034,.034,6,TX_OLIVE,W1,1);mbXf(&b,s,mC(2,mT(0,-.04,-.02),mRX(M_PI/2)));
   s=b.n;mbCyl(&b,0,0,0,.09,.034,.008,6,TX_OLIVE,CL(.8,.8,.8),0);mbXf(&b,s,mC(2,mT(0,-.04,.18),mRX(M_PI/2)));}
  mbBox(&b,-.004,.012,-.09,.004,.09,-.082,TX_DRONE,CL(.3,.3,.3),NULL);
  M_FPV=mbMesh(&b);
  /* munitions */
  mbInit(&b,64);mbCyl(&b,0,0,-.06,.05,.024,.024,6,TX_OLIVE,W1,1);mbCyl(&b,0,0,-.1,-.06,.006,.024,6,TX_OLIVE,CL(.85,.85,.85),0);
  for(int i=0;i<3;i++){const int st=b.n;mbBox(&b,-.002,.04,0,.002,.1,.03,TX_FLAT,CL(.9,.9,.85),NULL);mbXf(&b,st,mRY(i/3.0*TAU));}M_VOG=mbMesh(&b);
  mbInit(&b,48);mbCyl(&b,0,0,-.2,.25,.07,.07,8,TX_OLIVE,CL(.9,.9,.9),1);mbCyl(&b,0,0,-.34,-.2,.01,.07,8,TX_OLIVE,CL(.8,.8,.8),0);
  for(int i=0;i<4;i++){const int st=b.n;mbBox(&b,-.004,.18,0,.004,.36,.09,TX_FLAT,CL(.85,.85,.8),NULL);mbXf(&b,st,mRY(i/4.0*TAU));}M_BOMB=mbMesh(&b);
  /* objective ammo crate */
  mbInit(&b,32);mbBox(&b,-.45,0,-.3,.45,.5,.3,TX_CRATE,W1,"b");mbBox(&b,-.48,.5,-.33,.48,.58,.33,TX_CRATE,CL(.85,.9,.8),"b");mbBox(&b,-.04,.5,-.34,.04,.72,-.3,TX_FLAT,CL(1,.82,.1),NULL);M_CRATE=mbMesh(&b);
  /* first-person shotgun (camera space, +Z forward) */
  mbInit(&b,64);
  mbBox(&b,-.024,-.04,-.14,.024,.022,.09,TX_DRONE,CL(.75,.75,.78),NULL);mbBox(&b,-.013,0,.09,.013,.024,.56,TX_DRONE,CL(.55,.55,.6),NULL);mbBox(&b,-.012,-.024,.09,.012,-.002,.47,TX_DRONE,CL(.45,.45,.5),NULL);
  mbBox(&b,-.004,.022,.53,.004,.034,.55,TX_FLAT,CL(.9,.9,.9),NULL);mbBox(&b,-.022,-.11,-.12,.022,-.035,-.06,TX_OLIVE,CL(.6,.62,.5),NULL);mbBox(&b,-.024,-.05,-.42,.024,.02,-.12,TX_OLIVE,CL(.6,.62,.5),NULL);
  mbBox(&b,-.006,-.06,-.05,.006,-.04,.02,TX_DRONE,CL(.4,.4,.4),NULL);mbBox(&b,-.035,-.12,-.14,.04,-.05,-.04,TX_DRONE,CL(.35,.38,.3),NULL);
  mbBox(&b,-.05,-.17,-.5,.06,-.07,-.13,TX_CAMO,W1,NULL);mbBox(&b,-.052,-.172,-.36,.062,-.068,-.33,TX_FLAT,CL(1,.82,.1),NULL);
  M_GUN=mbMesh(&b);
  mbInit(&b,64);mbBox(&b,-.03,-.04,.17,.03,.004,.33,TX_OLIVE,CL(.55,.56,.45),NULL);mbBox(&b,-.045,-.09,.2,.045,-.02,.3,TX_DRONE,CL(.35,.38,.3),NULL);
  {const int s=b.n;mbBox(&b,-.045,-.045,-.34,.045,.045,0,TX_CAMO,W1,NULL);mbXf(&b,s,mC(3,mT(-.01,-.07,.24),mRY(.55),mRX(-.35)));}M_PUMP=mbMesh(&b);
  mbInit(&b,32);mbQuad(&b,V(-.07,-.07,0),V(.07,-.07,0),V(.07,.07,0),V(-.07,.07,0),TX_FLAT,W1,NULL,1);mbQuad(&b,V(0,-.06,-.02),V(0,-.06,.16),V(0,.06,.16),V(0,.06,-.02),TX_FLAT,W1,NULL,1);
  mbQuad(&b,V(-.06,0,-.02),V(.06,0,-.02),V(.06,0,.16),V(-.06,0,.16),TX_FLAT,W1,NULL,1);M_FLASH=mbMesh(&b);
  mbInit(&b,64);mbBox(&b,-.024,-.04,-.14,.024,.022,.09,TX_DRONE,CL(.75,.75,.78),NULL);mbBox(&b,-.013,0,.09,.013,.024,.56,TX_DRONE,CL(.55,.55,.6),NULL);
  mbBox(&b,-.03,-.04,.17,.03,.004,.33,TX_OLIVE,CL(.55,.56,.45),NULL);mbBox(&b,-.024,-.05,-.42,.024,.02,-.12,TX_OLIVE,CL(.6,.62,.5),NULL);M_GUN3=mbMesh(&b);peaceMeshes();
}

/* =====================================================================
 *  GAME STATE
 * ===================================================================== */
#undef hh
enum{FT_LP,FT_BP,FT_HP};
enum{OSC_SINE,OSC_SQUARE,OSC_SAW};
static void sndNoise(double delay,double dur,int type,double freq,double q,double gain,double pan,double f2);
static void sndTone(double delay,double dur,int wave,double f0,double f1,double gain,double pan,int slowAttack);
static int64_t sndAt=-1;
static int ruleWeapon(void);   /* the steel rule in hand takes the trigger and F */   /* when set, delays count from this sample instead of now (the beach sequencer) */
static void sndExplosion(double dist,double pan,double s);
static void sndShot(void);
static void sndStep(void);
static void sndWhistle(double dur,double pan,double hd);
static void sndTinnitus(double a);
static void sndCheckpoint(void);
static void stopVoice(int v);
static void saveBest(void);
static void releaseMouse(void);
static void peaceUse(void);
static int peaceCanRepeat(void);
static void peaceEat(void);
static void togglePeace(void);
static void updatePeace(double dt);
static void drawPeace(void);
static void peaceReset(void);
static void sgDraw(void);static void chUse(void);static void tgDraw(void);
static void rideUpdate(double dt);
static int bRace,nSki; /* jet ski race state (beach section) */
static int pTgtB=-1;static int beachTarget(double best);static void beachUse(int k);static void beachUpdate(double dt);static void drawBeach(void);
static void beachBuild(void);static void beachOff(void);static void beachReset(void);

enum{KC_W,KC_A,KC_S,KC_D,KC_Q,KC_E,KC_F,KC_UP,KC_DOWN,KC_LEFT,KC_RIGHT,KC_LSHIFT,KC_RSHIFT,KC_SPACE,KC_COUNT};
static int K[KC_COUNT];
enum{GS_MENU,GS_PLAY,GS_PAUSE,GS_DEAD};
static int gstate=GS_MENU;

static struct{
  double x,y,z,vx,vz,vy,yaw,pitch,hp,stam,stamCD;int exhausted,crouch;double ch;int grounded,alive;
  int ammo,reserve;double reload,fireCD,kick,flash,shotT,hurt,hitT,bob,bobAmt,ecam,landDip;
  int mantleOn;double mTop,mDx,mDz;double ledgeTop,ledgeT,ledgeDir[2];
  int inTrench,underRoof,hidden;double detect;int surface;double deathT,jumpBuf,ccT;
}PL;
#define STEP 0.55
#define PR 0.3
#define GRAV 18.0

enum{DT_DROP,DT_HEAVY,DT_FPV};
enum{DS_HUNT,DS_APPROACH,DS_ATTACK,DS_LEAVE,DS_FALL};
typedef struct{double spd,acc,alt0,alt1;int ammo;double rad;int hp;double scale;}DCfg;
static const DCfg DTC[3]={{11,9,18,24,2,0.42,1,1.5},{7,5,26,32,2,0.9,3,1},{24,30,9,13,0,0.35,1,1.5}};
typedef struct{int id,type;const DCfg*cfg;double x,y,z,vx,vy,vz,alt;int ammo,hp,state;double aimT,cool;int track;double lastSeen,lx,lz,lvx,lvz,yaw,tilt,roll,searchA;
  int voice,dead;double life,battery,errX,errZ;M34 M;}Drone;
#define MAXD 48
static Drone drones[MAXD];static int nDrones=0;
enum{EK_VOG,EK_BOMB,EK_FPV,EK_DRONE,EK_DEMO};
typedef struct{double x,y,z,vx,vy,vz;int kind;double spin,pred[4];int hasPred,dead;}Muni;
#define MAXM 64
static Muni munis[MAXM];static int nMunis=0;
typedef struct{int k;double x,y,z,vx,vy,vz,life,max,size,rot,rv,grow;double col[3];int hasCol;}Part;
#define MAXP 420
static Part parts[MAXP];static int nParts=0;
typedef struct{char s[96];uint32_t c;double t,max;}Toast;
static Toast toasts[5];static int nToasts=0;

static double gameT=0,score=0,shake=0,flashT=0,menuT=0,demoT=2,spawnT=5,fpvT=16,hbT=0,ambT=4,lastDt=0.016;
static int wave=1,kills=0,cps=0,fps=60,thirdPerson=0,muted=0,deadShown=0,droneId=0;
static struct{int on;double x,z,emit;char n[40];}OBJ;
static int lastPoi=-1,best=0,fireReq=0,mouseHeld=0;

static void fmtTime(char*o,size_t n,double t){const int m=(int)floor(t/60),s=(int)floor(fmod(t,60));snprintf(o,n,"%d:%s%d",m,s<10?"0":"",s);}
static void toast(const char*s,uint32_t c,double t){
  if(nToasts==5){memmove(toasts,toasts+1,sizeof(Toast)*4);nToasts=4;}
  Toast*o=&toasts[nToasts++];snprintf(o->s,sizeof o->s,"%s",s);o->c=c;o->t=t;o->max=t;
}

static double groundAt(double x,double z,double feet){
  if(inCh)return chGround(x,z,feet);
  const int c=cellAt(x,z);double g;
  if(c>=0&&ctype[c]==T_TRENCH){g=floorH[c];if(covered[c]&&feet>=roofH[c]-STEP)g=roofH[c];}
  else g=terrainH(x,z);
  const IList*l=colsNear(x,z);for(int i=0;i<l->n;i++){const Coll*k=&cols[l->v[i]];if(k->top<=g||feet<k->top-STEP)continue;if(insideCol(k,x,z,0))g=k->top;}
  return g;
}
static double footTop(double x,double z){const double f=PL.y;double m=groundAt(x,z,f);
  m=maxd(m,groundAt(x+PR,z,f));m=maxd(m,groundAt(x-PR,z,f));m=maxd(m,groundAt(x,z+PR,f));m=maxd(m,groundAt(x,z-PR,f));return m;}
static double pushOut(double x,double z,double feet,double*ox,double*oz){
  if(inCh)return chPush(x,z,feet,ox,oz);
  double bx=x,bz=z,top=-1e9;const IList*l=colsNear(x,z);
  for(int i=0;i<l->n;i++){const Coll*k=&cols[l->v[i]];if(k->top<=feet+STEP)continue;
    if(k->k==0){const double dx=bx-k->x,dz=bz-k->z,R2=k->r+PR,d2=dx*dx+dz*dz;if(d2<R2*R2){double d=sqrt(d2);if(d==0)d=1e-4;bx=k->x+dx/d*R2;bz=k->z+dz/d*R2;if(k->top>top)top=k->top;}}
    else{const double dx=bx-k->x,dz=bz-k->z,lx=k->c*dx-k->s*dz,lz=k->s*dx+k->c*dz,ex=k->hx+PR,ez=k->hz+PR;
      if(fabs(lx)<ex&&fabs(lz)<ez){double nlx=lx,nlz=lz;if(ex-fabs(lx)<ez-fabs(lz))nlx=(lx<0?-1:1)*ex;else nlz=(lz<0?-1:1)*ez;
        bx=k->x+k->c*nlx+k->s*nlz;bz=k->z-k->s*nlx+k->c*nlz;if(k->top>top)top=k->top;}}
  }
  *ox=bx;*oz=bz;return top;
}
static void moveH(double dx,double dz){
  double nx=clampd(PL.x+dx,1,WORLD-1),nzz=clampd(PL.z+dz,1,peace?WORLD+36:WORLD-1);
  if(inCh){nx=PL.x+dx;nzz=PL.z+dz;const double r=hyp2(nx,nzz);if(r>300){nx*=300/r;nzz*=300/r;}}
  double l=hyp2(dx,dz);if(l==0)l=1;
  const double top=pushOut(nx,nzz,PL.y,&nx,&nzz);
  if(top>-1e8){PL.ledgeTop=top;PL.ledgeT=gameT;PL.ledgeDir[0]=dx/l;PL.ledgeDir[1]=dz/l;}
  const double lim=PL.y+STEP,bt=footTop(nx,nzz);
  if(bt<=lim){PL.x=nx;PL.z=nzz;return;}
  PL.ledgeTop=bt;PL.ledgeT=gameT;PL.ledgeDir[0]=dx/l;PL.ledgeDir[1]=dz/l;
  if(footTop(nx,PL.z)<=lim)PL.x=nx;else if(footTop(PL.x,nzz)<=lim)PL.z=nzz;
}
static void updateConceal(void){
  const int c=cellAt(PL.x,PL.z),t=c>=0?ctype[c]:0;
  PL.inTrench=t==T_TRENCH&&PL.y<floorH[c]+0.9;PL.underRoof=PL.inTrench&&covered[c]==1;
  int can=0;const double hy=PL.y+1.5;
  for(int i=0;i<nCanopies;i++){const Canopy*p=&canopies[i];const double dx=p->x-PL.x,dz=p->z-PL.z;if(dx*dx+dz*dz<p->r*p->r&&hy<p->y1){can=1;break;}}
  PL.hidden=can||PL.underRoof;
  double r=64;if(PL.crouch)r*=0.62;if(PL.crouch&&(t==T_WHEAT||t==T_SUN))r*=0.5;if(PL.inTrench)r*=0.7;if(PL.hidden)r=0;
  PL.detect=r;PL.surface=t;
}
static void updatePlayer(double dt){
  if(!PL.alive)return;
  if(pRide>=0){rideUpdate(dt);return;}
  if(trHold())return;   /* on a vine, a zip line or the slide, or at a synth rack */
  if(peace&&bRace&&nSki){PL.vx=PL.vz=PL.vy=0;PL.jumpBuf=0;return;} /* on a jet ski: raceUpdate drives you */
  if(pSit){if(K[KC_W]||K[KC_A]||K[KC_S]||K[KC_D]||K[KC_UP]||K[KC_DOWN]||PL.jumpBuf>0){pSit=0;PL.crouch=0;PL.jumpBuf=0;}
    else{PL.vx=PL.vz=0;PL.ch+=(1-PL.ch)*mind(1,dt*10);PL.bobAmt=0;return;}}
  PL.yaw+=(((K[KC_RIGHT]||K[KC_E])?1:0)-((K[KC_LEFT]||K[KC_Q])?1:0))*2.2*dt;
  double fw=((K[KC_W]||K[KC_UP])?1:0)-((K[KC_S]||K[KC_DOWN])?1:0),st=(K[KC_D]?1:0)-(K[KC_A]?1:0);
  double il=hyp2(fw,st);if(il>1){fw/=il;st/=il;il=1;}
  const double sy=sin(PL.yaw),cy=cos(PL.yaw),wx=sy*fw+cy*st,wz=cy*fw-sy*st;
  const int wantSprint=(K[KC_LSHIFT]||K[KC_RSHIFT])&&fw>0.3;
  if(PL.crouch&&wantSprint)PL.crouch=0;
  const int sprint=wantSprint&&PL.stam>1&&!PL.exhausted;
  double spd=PL.crouch?2.3:sprint?7.3:4.5;
  const int t=PL.surface;if(t==T_WHEAT||t==T_SUN)spd*=0.88;else if(t==T_PLOW||t==T_MUD||t==T_SCORCH)spd*=0.85;else if(t==T_ROAD)spd*=1.06;
  if(inCh){if(PL.y<-0.6)spd*=0.6;} /* wading in the moat */
  else if(peace&&PL.z>WORLD){const double dp=-beachH(PL.x,PL.z);if(dp>0.12)spd*=dp>0.6?0.55:0.72;} /* wading */
  if(sprint&&il>0.1){PL.stam-=24*dt;PL.stamCD=0.9;if(PL.stam<=0){PL.stam=0;PL.exhausted=1;}}
  else{PL.stamCD-=dt;if(PL.stamCD<=0)PL.stam=mind(100,PL.stam+16*dt);if(PL.stam>30)PL.exhausted=0;}
  const double acc=(PL.grounded?32:7)*dt;double ddx=wx*spd-PL.vx,ddz=wz*spd-PL.vz;const double dl=hyp2(ddx,ddz);if(dl>acc){ddx*=acc/dl;ddz*=acc/dl;}PL.vx+=ddx;PL.vz+=ddz;
  PL.ch+=((PL.crouch?1:0)-PL.ch)*mind(1,dt*10);
  PL.jumpBuf-=dt;
  if(!PL.mantleOn&&PL.jumpBuf>0){
    const double up=PL.ledgeTop-PL.y;
    if(gameT-PL.ledgeT<0.25&&up>STEP&&up<2.25){PL.mantleOn=1;PL.mTop=PL.ledgeTop;PL.mDx=PL.ledgeDir[0];PL.mDz=PL.ledgeDir[1];PL.jumpBuf=0;PL.vy=0;sndNoise(0,0.12,FT_BP,900,1,0.08,0,0);}
    else if(PL.grounded){PL.vy=6.3;PL.grounded=0;PL.jumpBuf=0;PL.crouch=0;}
  }
  if(PL.mantleOn){
    PL.y=mind(PL.mTop+0.02,PL.y+5.5*dt);PL.vy=0;
    if(PL.y>=PL.mTop+0.01){for(int k=0;k<6;k++)moveH(PL.mDx*0.1,PL.mDz*0.1);PL.mantleOn=0;PL.grounded=0;PL.vx=PL.mDx*3;PL.vz=PL.mDz*3;}
  }else{
    const double hs=hyp2(PL.vx,PL.vz);int steps=(int)ceil(hs*dt/0.25);if(steps<1)steps=1;
    for(int i=0;i<steps;i++)moveH(PL.vx*dt/steps,PL.vz*dt/steps);
    const double g=groundAt(PL.x,PL.z,PL.y);
    if(PL.grounded){if(PL.y-g>0.6||PL.vy>0)PL.grounded=0;else{PL.y=g;PL.vy=0;}}
    if(!PL.grounded){PL.vy-=GRAV*dt;PL.y+=PL.vy*dt;const double g2=groundAt(PL.x,PL.z,PL.y);
      if(PL.y<=g2){if(PL.vy<-8.5){PL.landDip=0.22;sndNoise(0,0.16,FT_LP,500,0.7,0.14,0,0);}PL.y=g2;PL.vy=0;PL.grounded=1;}}
    const int c=inCh?-1:cellAt(PL.x,PL.z);if(c>=0&&covered[c]&&ctype[c]==T_TRENCH&&PL.y<roofH[c]-1&&PL.y>roofH[c]-2.0){PL.y=roofH[c]-2.0;if(PL.vy>0)PL.vy=0;}
  }
  const double hs=hyp2(PL.vx,PL.vz);PL.bobAmt=lerp(PL.bobAmt,PL.grounded?mind(1,hs/7):0,mind(1,dt*8));
  if(PL.grounded){const double pv=floor(PL.bob/M_PI);PL.bob+=hs*dt*1.9;if(floor(PL.bob/M_PI)!=pv&&hs>1)sndStep();}
}
static void addPart(Part p){if(nParts<MAXP)parts[nParts++]=p;}
static void startReload(void){if(PL.ammo<6&&PL.reserve>0&&PL.reload<=0)PL.reload=0.5;}
static void tryFire(void){
  if(PL.reload>0){if(PL.ammo>0)PL.reload=0;else return;}
  if(PL.fireCD>0)return;
  if(PL.ammo<=0){PL.fireCD=0.3;sndNoise(0,0.04,FT_BP,3000,5,0.1,0,0);startReload();return;}
  PL.ammo--;PL.fireCD=0.78;PL.kick=1;PL.flash=0.06;PL.shotT=0;sndShot();
  const double dx=sin(CYAW)*cos(CPIT),dy=sin(CPIT),dz=cos(CYAW)*cos(CPIT);
  Drone*hit=NULL;double bt=1e9;
  for(int i=0;i<nDrones;i++){Drone*d=&drones[i];if(d->dead||d->state==DS_FALL)continue;const double vx=d->x-CX,vy=d->y-CY,vz=d->z-CZ,t=vx*dx+vy*dy+vz*dz;if(t<1||t>50)continue;
    const double perp=hyp3(vx-dx*t,vy-dy*t,vz-dz*t),eff=d->cfg->rad*d->cfg->scale*0.9+0.03*t+0.15;if(perp<eff&&t<bt){bt=t;hit=d;}}
  double ht=50;for(double t=1;t<50;t+=0.5){const double x=CX+dx*t,y=CY+dy*t,z=CZ+dz*t;if(solidAt(x,y,z)){ht=t;
    if(!hit||bt>t)for(int i=0;i<3;i++)addPart((Part){.k=6,.x=x,.y=y+0.1,.z=z,.vx=rnd(-.5,.5),.vy=rnd(.6,1.4),.vz=rnd(-.5,.5),.life=0.8,.max=0.8,.size=rnd(.12,.22),.rot=rnd(0,TAU),.rv=1,.grow=1});
    break;}}
  if(hit&&bt<ht){
    if(frand()<clampd(1.35-bt/38,0.35,1)){
      hit->hp--;PL.hitT=0.3;for(int i=0;i<6;i++)addPart((Part){.k=3,.x=hit->x,.y=hit->y,.z=hit->z,.vx=rnd(-4,4),.vy=rnd(0,4),.vz=rnd(-4,4),.life=0.5,.max=0.5,.size=0.06});
      if(hit->hp<=0){hit->state=DS_FALL;kills++;const int pts=hit->type==DT_FPV?150:hit->type==DT_HEAVY?300:100;score+=pts;char b[64];
        snprintf(b,sizeof b,"%s +%d",hit->type==DT_FPV?"FPV DOWN":hit->type==DT_HEAVY?"HEXACOPTER DOWN":"DRONE DOWN",pts);toast(b,0xff7dff8a,2.2);}
      else toast("HIT",0xffff9a1f,0.8);
    }
  }
  const double sy=sin(CYAW),cy=cos(CYAW);
  addPart((Part){.k=7,.x=CX+cy*0.25+sy*0.3,.y=CY-0.2,.z=CZ-sy*0.25+cy*0.3,.vx=cy*2.5+rnd(-.4,.4),.vy=rnd(2,3),.vz=-sy*2.5+rnd(-.4,.4),.life=1.6,.max=1.6,.size=0.07,.rv=12});
}
static void weapon(double dt){
  PL.fireCD=maxd(0,PL.fireCD-dt);PL.kick=maxd(0,PL.kick-dt*5);PL.flash=maxd(0,PL.flash-dt);PL.shotT+=dt;
  if(PL.reload>0){PL.reload-=dt;if(PL.reload<=0){if(PL.reserve>0&&PL.ammo<6){PL.ammo++;PL.reserve--;sndNoise(0,0.05,FT_BP,2300,4,0.12,0.2,0);}PL.reload=(PL.ammo<6&&PL.reserve>0)?0.5:0;}}
  if(ruleWeapon())return;
  const int want=fireReq||mouseHeld||K[KC_F];fireReq=0;
  if(peace){static int held=0;static double again=0;again-=dt;  /* holding F keeps picking */
    if(want&&PL.alive&&(!held||(again<=0&&!inCh&&peaceCanRepeat()))){if(inCh)chUse();else peaceUse();again=0.28;}held=want;return;}
  if(want&&PL.alive)tryFire();
  if(PL.ammo==0&&PL.reserve>0&&PL.reload<=0&&PL.fireCD<=0)startReload();
}
static void die(void){
  PL.alive=0;gstate=GS_DEAD;PL.deathT=0;deadShown=0;if((int)floor(score)>best)best=(int)floor(score);
  saveBest();
}
static void hurt(double dmg){
  PL.hp-=dmg;PL.hurt=mind(1,PL.hurt+dmg/40);shake+=dmg/60;
  if(dmg>18)sndTinnitus(mind(1,dmg/70));
  if(PL.hp<=0){PL.hp=0;die();}
}
static void closeCall(void){if(gameT-PL.ccT<1.5)return;PL.ccT=gameT;score+=25;toast("CLOSE CALL +25",0xffff9a1f,1.6);}

/* ---------------- drones ---------------- */
static void newErr(Drone*d){const double m=maxd(0.3,1.5-0.13*wave),a=frand()*TAU,r=frand()*m;d->errX=sin(a)*r;d->errZ=cos(a)*r;}
static Drone*spawnDrone(int type,int given,double x,double z){
  if(nDrones>=MAXD)return NULL;
  const DCfg*cfg=&DTC[type];
  if(!given){const double a=rnd(0,TAU),d=rnd(85,105);x=PL.x+sin(a)*d;z=PL.z+cos(a)*d;}
  const double alt=rnd(cfg->alt0,cfg->alt1);
  Drone*d=&drones[nDrones++];memset(d,0,sizeof*d);
  d->id=droneId++;d->type=type;d->cfg=cfg;d->x=x;d->y=terrainH(x,z)+alt;d->z=z;d->alt=alt;d->ammo=cfg->ammo;d->hp=cfg->hp;
  d->state=type==DT_FPV?DS_APPROACH:DS_HUNT;d->cool=2;d->lastSeen=-99;d->lx=given?x:PL.x;d->lz=given?z:PL.z;
  d->yaw=rnd(0,TAU);d->searchA=rnd(0,TAU);d->voice=-1;d->battery=28;d->M=I3;
  newErr(d);return d;
}
static int canSee(const Drone*d){if(peace||gstate!=GS_PLAY||!PL.alive||PL.hidden)return 0;const double dx=d->x-PL.x,dz=d->z-PL.z;return dx*dx+dz*dz<PL.detect*PL.detect;}
static void steer(Drone*d,double tx,double ty,double tz,double max,double acc,double dt){
  const double dx=tx-d->x,dy=ty-d->y,dz=tz-d->z,dist=hyp3(dx,dy,dz);double vx=0,vy=0,vz=0;
  if(dist>0.01){const double s=mind(max,dist*1.2)/dist;vx=dx*s;vy=dy*s;vz=dz*s;}
  double ex=vx-d->vx,ey=vy-d->vy,ez=vz-d->vz;const double el=hyp3(ex,ey,ez),a=acc*dt;if(el>a){ex*=a/el;ey*=a/el;ez*=a/el;}
  d->vx+=ex;d->vy+=ey;d->vz+=ez;
}
static void predictImpact(const Muni*m,double*o){double t=0,gy=surfaceH(m->x,m->z);
  for(int k=0;k<3;k++){const double disc=m->vy*m->vy+19.6*(m->y-gy);t=disc>0?(m->vy+sqrt(disc))/9.8:0;gy=surfaceH(m->x+m->vx*t,m->z+m->vz*t);}
  o[0]=m->x+m->vx*t;o[1]=gy;o[2]=m->z+m->vz*t;o[3]=t;}
static double panOf(double x,double z){return clampd(sin(atan2(x-CX,z-CZ)-CYAW),-1,1)*0.85;}
static void dropMuni(Drone*d){
  if(nMunis>=MAXM)return;
  Muni*m=&munis[nMunis++];memset(m,0,sizeof*m);
  m->kind=d->type==DT_HEAVY?EK_BOMB:EK_VOG;m->x=d->x;m->y=d->y-0.3;m->z=d->z;m->vx=d->vx*0.3;m->vy=mind(0,d->vy);m->vz=d->vz*0.3;
  predictImpact(m,m->pred);m->hasPred=1;d->ammo--;d->aimT=0;d->cool=2.6;newErr(d);if(d->ammo<=0)d->state=DS_LEAVE;
  const double hd=hyp2(m->pred[0]-PL.x,m->pred[2]-PL.z);if(hd<35)sndWhistle(m->pred[3],panOf(m->x,m->z),hd);
}
static void updDropper(Drone*d,double dt){
  const DCfg*c=d->cfg;d->cool-=dt;d->life+=dt;
  const int sees=canSee(d);
  if(sees){d->track=1;d->lastSeen=gameT;d->lx=PL.x;d->lz=PL.z;d->lvx=PL.vx;d->lvz=PL.vz;}else if(gameT-d->lastSeen>3.5)d->track=0;
  double tx,ty,tz;
  if(d->state==DS_LEAVE){const double ax=d->x-PL.x,az=d->z-PL.z;double l=hyp2(ax,az);if(l==0)l=1;tx=d->x+ax/l*40;tz=d->z+az/l*40;ty=terrainH(d->x,d->z)+d->alt+10;if(l>130)d->dead=1;}
  else if(d->track){
    const double tf=sqrt(2*maxd(4,d->y-PL.y)/9.8),acc=mind(1,0.55+0.09*wave);
    tx=d->lx+d->lvx*tf*acc+d->errX;tz=d->lz+d->lvz*tf*acc+d->errZ;ty=terrainH(tx,tz)+d->alt;
    const double err=hyp2(tx-d->x,tz-d->z),hs=hyp2(d->vx,d->vz);
    if(d->ammo>0&&d->cool<=0&&err<1.6&&hs<4&&sees){d->aimT+=dt;if(d->aimT>maxd(0.35,1.0-wave*0.08))dropMuni(d);}
    else d->aimT=maxd(0,d->aimT-dt*2);
  }else{d->searchA+=dt*0.35;tx=d->lx+sin(d->searchA)*14;tz=d->lz+cos(d->searchA)*14;ty=terrainH(tx,tz)+d->alt;d->aimT=0;}
  steer(d,tx,ty,tz,c->spd,c->acc,dt);
  if(d->life>150&&d->state!=DS_LEAVE)d->state=DS_LEAVE;
}
static void explodeAt(double x,double y,double z,int kind);
static void updFPV(Drone*d,double dt){
  d->battery-=dt;if(d->battery<=0){d->state=DS_FALL;return;}
  if(solidAt(d->x,d->y,d->z)||inCanopy(d->x,d->y,d->z)){d->dead=1;explodeAt(d->x,maxd(d->y,surfaceH(d->x,d->z)),d->z,EK_FPV);return;}
  if(gstate==GS_PLAY&&PL.alive&&hyp3(PL.x-d->x,PL.y+1-d->y,PL.z-d->z)<1.5){d->dead=1;explodeAt(d->x,d->y,d->z,EK_FPV);return;}
  const int sees=canSee(d);if(sees){d->track=1;d->lastSeen=gameT;d->lx=PL.x;d->lz=PL.z;}
  if(d->state==DS_APPROACH){
    steer(d,d->lx,terrainH(d->x,d->z)+d->alt,d->lz,21,16,dt);
    if(sees&&hyp2(PL.x-d->x,PL.z-d->z)<55)d->state=DS_ATTACK;
    if(!sees&&hyp2(d->lx-d->x,d->lz-d->z)<8){d->lx+=rnd(-20,20);d->lz+=rnd(-20,20);}
  }else{
    if(!sees&&gameT-d->lastSeen>1.2){d->state=DS_APPROACH;return;}
    double spd=hyp3(d->vx,d->vy,d->vz);const double py=PL.y+1,dist=hyp3(PL.x-d->x,py-d->y,PL.z-d->z),tt=dist/maxd(spd,10);
    double wx=PL.x+PL.vx*tt*0.85-d->x,wy=py-d->y,wz=PL.z+PL.vz*tt*0.85-d->z;double wl=hyp3(wx,wy,wz);if(wl==0)wl=1;wx/=wl;wy/=wl;wz/=wl;
    if(spd<1){d->vx=wx*12;d->vy=wy*12;d->vz=wz*12;spd=12;}
    const double cx=d->vx/spd,cy=d->vy/spd,cz=d->vz/spd,ang=acos(clampd(cx*wx+cy*wy+cz*wz,-1,1)),maxA=1.9*dt;
    double nx=wx,ny=wy,nzz=wz;if(ang>maxA){const double k=maxA/ang;nx=cx+(wx-cx)*k;ny=cy+(wy-cy)*k;nzz=cz+(wz-cz)*k;double l=hyp3(nx,ny,nzz);if(l==0)l=1;nx/=l;ny/=l;nzz/=l;}
    spd=mind(27,spd+10*dt);d->vx=nx*spd;d->vy=ny*spd;d->vz=nzz*spd;
  }
}
static void fallUpdate(Drone*d,double dt){
  d->vy-=9.8*dt;d->vx*=1-0.5*dt;d->vz*=1-0.5*dt;
  if(solidAt(d->x,d->y,d->z)||d->y<-20){const int kind=d->type==DT_FPV?EK_FPV:(d->ammo>0?(d->type==DT_HEAVY?EK_BOMB:EK_VOG):EK_DRONE);d->dead=1;explodeAt(d->x,maxd(d->y,surfaceH(d->x,d->z)),d->z,kind);}
}
static void updateDrones(double dt){
  for(int i=0;i<nDrones;i++){
    Drone*d=&drones[i];if(d->dead)continue;
    if(d->state==DS_FALL)fallUpdate(d,dt);
    else if(peace){const double ax=d->x-PL.x,az=d->z-PL.z;double l=hyp2(ax,az);if(l<0.01)l=1;d->state=d->type==DT_FPV?DS_APPROACH:DS_LEAVE;d->aimT=0;
      steer(d,d->x+ax/l*40,terrainH(d->x,d->z)+d->alt+18,d->z+az/l*40,d->type==DT_FPV?20:14,12,dt);if(l>140)d->dead=1;}
    else if(d->type==DT_FPV)updFPV(d,dt);else updDropper(d,dt);
    if(d->dead)continue;
    d->x+=d->vx*dt;d->y+=d->vy*dt;d->z+=d->vz*dt;
    const double hs=hyp2(d->vx,d->vz);
    if(d->state==DS_FALL){d->yaw+=dt*9;d->tilt+=dt*2;}
    else if(d->type==DT_FPV){d->yaw=atan2(d->vx,d->vz);d->tilt=atan2(-d->vy,maxd(hs,0.1))*0.9+0.35;d->roll=0;}
    else{if(hs>0.4)d->yaw+=wrapA(atan2(d->vx,d->vz)-d->yaw)*mind(1,dt*2.5);d->tilt=clampd(hs*0.03,0,0.4)+sin(gameT*2.3+d->id)*0.03;d->roll=sin(gameT*1.7+d->id*2)*0.04;
      const double g=terrainH(d->x,d->z)+5;if(d->y<g){d->y=g;if(d->vy<0)d->vy=0;}}
  }
  int j=0;for(int i=0;i<nDrones;i++){if(drones[i].dead){if(drones[i].voice>=0)stopVoice(drones[i].voice);continue;}if(j!=i)drones[j]=drones[i];j++;}nDrones=j;
}
static void updateMunis(double dt){
  for(int i=0;i<nMunis;i++){Muni*m=&munis[i];if(m->dead)continue;m->vy-=9.8*dt;m->x+=m->vx*dt;m->y+=m->vy*dt;m->z+=m->vz*dt;m->spin+=dt*4;
    if(solidAt(m->x,m->y,m->z)||inCanopy(m->x,m->y,m->z)||m->y<-30){m->dead=1;explodeAt(m->x,maxd(m->y,surfaceH(m->x,m->z)),m->z,m->kind);continue;}
    predictImpact(m,m->pred);}
  int j=0;for(int i=0;i<nMunis;i++){if(munis[i].dead)continue;if(j!=i)munis[j]=munis[i];j++;}nMunis=j;
}
static void director(double dt){
  int nD=0,nH=0,nF=0;for(int i=0;i<nDrones;i++){const Drone*d=&drones[i];if(d->dead)continue;if(d->type==DT_FPV)nF++;else{nD++;if(d->type==DT_HEAVY)nH++;}}
  const int maxD=(int)mind(5,1+floor((wave-1)*0.8)+(gameT>60?1:0));
  spawnT-=dt;if(spawnT<=0){if(nD<maxD)spawnDrone(wave>=4&&nH==0&&frand()<0.35?DT_HEAVY:DT_DROP,0,0,0);spawnT=maxd(3.5,rnd(7,11)-wave*0.6);}
  if(wave>=2){fpvT-=dt;if(fpvT<=0){if(nF<mind(3,floor(wave/2.0)))spawnDrone(DT_FPV,0,0,0);fpvT=maxd(6,rnd(14,22)-wave*1.5);}}
}

/* ---------------- explosions & particles ---------------- */
static const struct{double r,d,fx;}EXP[5]={{5.5,110,1},{9,170,1.8},{4.8,130,1.1},{3,45,0.6},{4,0,1}};
static int losBlocked(double x0,double y0,double z0,double x1,double y1,double z1){const double d=hyp3(x1-x0,y1-y0,z1-z0);const int n=(int)ceil(d/0.45);
  for(int i=1;i<n;i++){const double t=(double)i/n;if(d*(1-t)<0.5)break;if(solidAt(x0+(x1-x0)*t,y0+(y1-y0)*t,z0+(z1-z0)*t))return 1;}return 0;}
static void explodeAt(double x,double y,double z,int kind){
  const double s=EXP[kind].fx;const int c=cellAt(x,z),ct=c>=0?ctype[c]:0;
  double dc[3]={1,1,1};if(ct==T_WHEAT){dc[0]=1.5;dc[1]=1.25;dc[2]=0.8;}else if(ct==T_SUN){dc[0]=0.8;dc[1]=1;dc[2]=0.5;}
  addPart((Part){.k=2,.x=x,.y=y+0.3,.z=z,.vy=0.6,.life=0.55*s+0.2,.max=0.55*s+0.2,.size=1.8*s,.rot=rnd(0,TAU),.rv=rnd(-1,1)});
  for(int i=0;i<(int)jsround(14*s);i++){const double a=rnd(0,TAU),sp=rnd(2,7)*s;Part p={.k=0,.x=x,.y=y+0.2,.z=z,.vx=sin(a)*sp,.vy=rnd(5,12)*sqrt(s),.vz=cos(a)*sp,.life=rnd(1.2,2.4),.max=2.4,.size=rnd(0.12,0.3)*s,.rot=rnd(0,TAU),.rv=rnd(-8,8),.hasCol=1};
    memcpy(p.col,dc,sizeof dc);addPart(p);}
  for(int i=0;i<(int)jsround(6*s);i++)addPart((Part){.k=1,.x=x+rnd(-1,1)*s,.y=y+rnd(0.3,1.5)*s,.z=z+rnd(-1,1)*s,.vx=rnd(-0.4,0.4),.vy=rnd(0.8,1.8),.vz=rnd(-0.4,0.4),.life=rnd(3,5.5),.max=5.5,.size=rnd(0.9,1.6)*s,.rot=rnd(0,TAU),.rv=rnd(-0.3,0.3),.grow=rnd(0.5,0.9)});
  for(int i=0;i<(int)jsround(8*s);i++)addPart((Part){.k=3,.x=x,.y=y+0.4,.z=z,.vx=rnd(-9,9),.vy=rnd(2,10),.vz=rnd(-9,9),.life=rnd(0.3,0.7),.max=0.7,.size=0.07});
  addPart((Part){.k=5,.x=x,.y=y,.z=z,.life=0.35,.max=0.35,.size=maxd(2.5,EXP[kind].r*0.9)});
  const double g=surfaceH(x,z);
  if(y-g<1.2&&c>=0){if(ct!=T_TRENCH)craterAt(x,z,1.3+EXP[kind].r*0.22,0.3+0.12*s*s,0);}
  if(gstate==GS_PLAY&&PL.alive&&EXP[kind].d>0){
    const double px=PL.x,py=PL.y+(PL.crouch?0.6:0.95),pz=PL.z,d=hyp3(px-x,(py-y)*0.85,pz-z),er=EXP[kind].r;
    if(d<er){double f=pow(1-d/er,1.6);if(losBlocked(x,y+0.4,z,px,py+0.3,pz))f*=0.3;if(PL.crouch)f*=0.85;const double dmg=EXP[kind].d*f;if(dmg>1)hurt(dmg);if(PL.alive&&d>er*0.45&&dmg<35)closeCall();}
    else if(d<er*1.6)closeCall();
  }
  for(int i=0;i<nDrones;i++){Drone*d=&drones[i];if(!d->dead&&d->state!=DS_FALL&&hyp3(d->x-x,d->y-y,d->z-z)<maxd(2,EXP[kind].r*0.6))d->state=DS_FALL;}
  const double cd=hyp3(CX-x,CY-y,CZ-z);
  shake=maxd(shake,clampd(1.6*s/(1+cd*0.12),0,1.5));
  if(cd<25)flashT=maxd(flashT,clampd(0.5*s/(1+cd*0.3),0,0.6));
  sndExplosion(cd,panOf(x,z),s);
}
static void updateParts(double dt){
  for(int i=nParts-1;i>=0;i--){
    Part*p=&parts[i];p->life-=dt;if(p->life<=0){parts[i]=parts[nParts-1];nParts--;continue;}
    p->rot+=p->rv*dt;
    if(p->k==0||p->k==3||p->k==7){p->vy-=(p->k==3?14:18)*dt;p->x+=p->vx*dt;p->y+=p->vy*dt;p->z+=p->vz*dt;const double g=surfaceH(p->x,p->z);
      if(p->y<g+p->size*0.5){p->y=g+p->size*0.5;p->vy*=-0.3;p->vx*=0.6;p->vz*=0.6;p->rv*=0.6;if(p->k==3)p->life=0;}}
    else if(p->k==1||p->k==4||p->k==6){p->vx+=0.25*dt;p->x+=p->vx*dt;p->y+=p->vy*dt;p->z+=p->vz*dt;p->vy*=1-0.25*dt;}
    else if(p->k==2)p->y+=p->vy*dt;
  }
}
/* ---------------- objective ---------------- */
static void nextObjective(void){
  int cand[24],nc=0;
  for(int i=0;i<nPois;i++){const double d=hyp2(POIS[i].x-PL.x,POIS[i].z-PL.z);if(i!=lastPoi&&d>45&&d<120)cand[nc++]=i;}
  if(!nc)for(int i=0;i<nPois;i++)if(i!=lastPoi)cand[nc++]=i;
  const int o=cand[(int)floor(frand()*nc)];lastPoi=o;OBJ.on=1;OBJ.x=POIS[o].x;OBJ.z=POIS[o].z;OBJ.emit=0;snprintf(OBJ.n,sizeof OBJ.n,"%s",POIS[o].n);
}
static void updateObjective(double dt){
  if(!OBJ.on)return;
  OBJ.emit-=dt;if(OBJ.emit<=0){OBJ.emit=0.22;addPart((Part){.k=4,.x=OBJ.x+rnd(-.3,.3),.y=surfaceH(OBJ.x,OBJ.z)+0.7,.z=OBJ.z+rnd(-.3,.3),.vx=rnd(-.2,.2)+0.2,.vy=rnd(1.6,2.2),.vz=rnd(-.2,.2),.life=6,.max=6,.size=rnd(.5,.8),.rot=rnd(0,TAU),.rv=rnd(-.5,.5),.grow=0.5});}
  if(gstate==GS_PLAY&&PL.alive&&hyp2(PL.x-OBJ.x,PL.z-OBJ.z)<3.2&&fabs(PL.y-surfaceH(OBJ.x,OBJ.z))<2.4){
    cps++;wave++;score+=250;PL.hp=mind(100,PL.hp+30);PL.reserve=PL.reserve+12>36?36:PL.reserve+12;PL.stam=100;
    toast("CHECKPOINT +250 \xc2\xb7 RESUPPLIED",0xff7dff8a,2.8);
    char b[64];snprintf(b,sizeof b,"WAVE %d%s",wave,wave==2?" \xc2\xb7 FPV DRONES INBOUND":"");toast(b,0xffffd400,2.8);sndCheckpoint();nextObjective();
  }
}
static void menuDemo(double dt){
  demoT-=dt;
  if(demoT<=0){demoT=rnd(2.2,4.5);const double a=menuT*0.045+M_PI+rnd(-0.6,0.6),cx=96+sin(menuT*0.045)*46,cz=96+cos(menuT*0.045)*46,d=rnd(22,48);
    const double x=clampd(cx+sin(a)*d,4,WORLD-4),z=clampd(cz+cos(a)*d,4,WORLD-4);explodeAt(x,surfaceH(x,z),z,EK_DEMO);}
  if(nDrones<3)spawnDrone(DT_DROP,1,rnd(50,140),rnd(50,140));
}
static void resetGame(void){
  memcpy(hgt,hgt0,sizeof hgt);memcpy(ctype,ctype0,sizeof ctype);rtTerrainDirty=1;
  for(int i=0;i<nDrones;i++)if(drones[i].voice>=0)stopVoice(drones[i].voice);
  nDrones=0;nMunis=0;nParts=0;nToasts=0;
  memset(&PL,0,sizeof PL);
  PL.x=spawnX;PL.z=spawnZ;PL.hp=100;PL.stam=100;PL.grounded=1;PL.alive=1;PL.ammo=6;PL.reserve=24;PL.shotT=9;PL.ledgeTop=-1e9;PL.ledgeT=-9;PL.ledgeDir[1]=1;PL.ccT=-9;PL.detect=64;
  PL.y=groundAt(PL.x,PL.z,-1e9);PL.ecam=PL.y+1.62;
  gameT=0;score=0;wave=1;kills=0;cps=0;spawnT=5;fpvT=16;lastPoi=-1;shake=0;flashT=0;
  peaceReset();
  nextObjective();
}

/* =====================================================================
 *  AUDIO — a tiny synth that mirrors the WebAudio graph of the HTML
 *  version (noise/oscillator voices through biquads, equal-power panning,
 *  master gain -> master lowpass -> compressor), played via PipeWire.
 * ===================================================================== */
#define SR 48000
#define CTRL 32 /* control-rate block: filter coefficients are refreshed every CTRL samples */
typedef struct{double b0,b1,b2,a1,a2,z1,z2;}Biquad;
static void bqSet(Biquad*q,int type,double f,double Q){
  if(f<1)f=1;
  if(f>SR*0.499)f=SR*0.499;
  const double w=2*M_PI*f/SR,cw=cos(w),sw=sin(w);double alpha,b0,b1,b2;
  if(type==FT_BP){alpha=sw/(2*(Q>1e-4?Q:1e-4));b0=alpha;b1=0;b2=-alpha;}
  else{alpha=sw/(2*pow(10,Q/20)); /* WebAudio: lowpass/highpass Q is in dB */
    if(type==FT_LP){b0=(1-cw)/2;b1=1-cw;b2=(1-cw)/2;}else{b0=(1+cw)/2;b1=-(1+cw);b2=(1+cw)/2;}}
  const double a0=1+alpha;q->b0=b0/a0;q->b1=b1/a0;q->b2=b2/a0;q->a1=-2*cw/a0;q->a2=(1-alpha)/a0;
}
static inline double bqRun(Biquad*q,double x){const double y=q->b0*x+q->z1;q->z1=q->b1*x-q->a1*y+q->z2;q->z2=q->b2*x-q->a2*y;return y;}
static inline double polyblep(double t,double dt){if(t<dt){t/=dt;return t+t-t*t-1;}if(t>1-dt){t=(t-1)/dt;return t*t+t+t+1;}return 0;}
static inline double oscRun(int wave,double ph,double dt){
  if(wave==OSC_SINE)return sin(2*M_PI*ph);
  if(wave==OSC_SAW)return 2*ph-1-polyblep(ph,dt);
  double v=ph<0.5?1:-1;v+=polyblep(ph,dt);double p2=ph+0.5;if(p2>=1)p2-=1;v-=polyblep(p2,dt);return v;
}
typedef struct{uint32_t s;}NRng;
static inline double nrand(NRng*r){r->s^=r->s<<13;r->s^=r->s>>17;r->s^=r->s<<5;return (double)r->s/2147483648.0-1.0;}

typedef struct{
  int on,noise,wave,ftype;
  int64_t start,attEnd,decEnd,stop;  /* sample clock */
  double peak,g,gmul,f,fmul;int64_t fEnd;
  double q,pl,pr,ph;Biquad bq;NRng rng;
  int filt;double fc,fcmul,fq;int64_t fcEnd;   /* filt: oscillator through a resonant lowpass whose cutoff falls (sndAcid) */
}OneShot;
#define MAXV 96
typedef struct{int on,stopping;uint32_t gen;int64_t stopAt;double base,ph1,ph2,g,gt,f,ft,lf,lft,pan,pant,pl,pr;Biquad bq;}DVoice;
#define MAXDV 24
static struct{
  pthread_mutex_t mu;int ready,running,suspended;int64_t t;
  OneShot v[MAXV];DVoice dv[MAXDV];
  double outGain;
  Biquad lp,lpR;double lpF,lpMul;int64_t lpEnd;
  Biquad wind;NRng wrng;
  double env,makeup;
}AU;
static struct pw_thread_loop*pwLoop=NULL;static struct pw_stream*pwStream=NULL;

/* ---- modular synth racks (the Tallwood): every area of that world has its own patch making its sound,
 *  and the player can turn its knobs. A patch: a 16-step sequencer -> two oscillators -> a state-variable
 *  filter swept by an envelope -> a VCA -> a ping-pong echo, plus a drone, a wood-knock percussion voice and
 *  an LFO the player can patch to the filter, the pitch, the pan, the volume or the echo time. The game
 *  thread writes the knobs (p[]) and the area gain (gainT) under AU.mu; the audio thread does the rest. ---- */
enum{MP_VOL,MP_TEMPO,MP_ROOT,MP_SCALE,MP_WAVE,MP_OCT,MP_DENS,MP_CUT,MP_RES,MP_DEC,MP_LRATE,MP_LDEPTH,MP_LDEST,MP_ECHO,MP_FB,MP_DRONE,MP_KNOCK,MP_N};
enum{MW_SINE,MW_TRI,MW_SAW,MW_SQR,MW_BELL,MW_N};
enum{ML_CUT,ML_PITCH,ML_PAN,ML_AMP,ML_ECHO,ML_N};
#define MS_MAX 10
#define MS_DL 48000   /* up to a second of echo */
#define MS_NSC 7
static const int8_t MSC[MS_NSC][8]={{0,2,4,7,9},{0,3,5,7,10},{0,2,3,5,7,9,10},{0,2,4,6,7,9,11},{0,2,4,6,8,10},{0,1,5,7,10},{0,2,3,7,8}};
static const int MSCN[MS_NSC]={5,5,7,7,6,5,5};
static const char*const MSCNAME[MS_NSC]={"MAJOR PENTATONIC","MINOR PENTATONIC","DORIAN","LYDIAN","WHOLE TONE","IN SEN","HIRAJOSHI"};
static const char*const MWNAME[MW_N]={"SINE","TRIANGLE","SAW","SQUARE","FM BELL"};
static const char*const MLNAME[ML_N]={"FILTER","PITCH","PAN","VOLUME","ECHO TIME"};
typedef struct{
  float p[MP_N];                      /* the knobs, 0..1 */
  double gain,gainT;                  /* how much of this area you hear: the game sets gainT, the audio glides to it */
  double stepPh,o1,o2,od,ol,env,kenv,kph,kf,lp,bp,klp,kbp,freq,dt,fcut,dly;
  int step;int8_t deg[16];float prob[16],kprob[16];
  int dw;NRng nr;
  float scope[256];int sw,sdec;       /* the last few milliseconds, for the rack's screen */
  volatile int shown;                 /* the step the LEDs show */
}MSyn;
static MSyn MS[MS_MAX];static int nMS=0;
static float msDL[MS_MAX][2][MS_DL];
static int msNote(const MSyn*m,int deg){const int sc=clampi((int)(m->p[MP_SCALE]*MS_NSC),0,MS_NSC-1),n=MSCN[sc];const int o=deg/n;
  return 45+(int)(m->p[MP_ROOT]*11.99)+12*((int)(m->p[MP_OCT]*3.99)-1)+MSC[sc][deg%n]+12*o;}
/* a new melody: a random walk over the scale, with the chance each step plays and each knock lands */
static void msMutate(MSyn*m,uint32_t seed){
  uint32_t s=seed*2654435761u+12345u;
  #define MR() (s^=s<<13,s^=s>>17,s^=s<<5,(double)s/4294967296.0)
  int d=4+(int)(MR()*4);
  for(int i=0;i<16;i++){d+=(int)(MR()*5)-2;if(MR()<0.15)d+=MR()<0.5?4:-4;d=clampi(d,0,13);m->deg[i]=(int8_t)d;
    m->prob[i]=(float)(i%4==0?MR()*0.45:MR());m->kprob[i]=(float)(i%4==0?MR()*0.2:i%2==0?0.25+MR()*0.5:0.5+MR()*0.5);}
  #undef MR
}
static void msInit(MSyn*m,const float*preset,uint32_t seed){
  memset(m,0,sizeof*m);memcpy(m->p,preset,sizeof m->p);m->nr.s=seed*747796405u+1u;m->freq=220;m->fcut=800;
  msMutate(m,seed);
}
static double msOsc(int w,double ph,double dt,double env){
  switch(w){
  case MW_SINE:return sin(TAU*ph);
  case MW_TRI:return 1-4*fabs(ph-0.5);
  case MW_SAW:return 2*ph-1-polyblep(ph,dt);
  case MW_SQR:{double v=ph<0.5?1:-1;v+=polyblep(ph,dt);double p2=ph+0.5;if(p2>=1)p2-=1;return v-polyblep(p2,dt);}
  default:return sin(TAU*ph+2.4*env*sin(TAU*ph*3.5));   /* FM bell: the brightness falls with the envelope */
  }
}
static void msRun1(MSyn*m,double*L,double*R){
  m->gain+=(m->gainT-m->gain)*0.00004;
  if(m->gain<1e-5&&m->gainT<1e-5){m->gain=0;return;}
  const float*p=m->p;const double bpm=50+130*p[MP_TEMPO],spb=SR*60.0/(bpm*4);
  m->stepPh+=1.0/spb;
  if(m->stepPh>=1){m->stepPh-=1;m->step=(m->step+1)&15;const int s=m->step;m->shown=s;
    if(m->prob[s]<p[MP_DENS]){m->freq=440*pow(2,(msNote(m,m->deg[s])-69)/12.0);m->env=1;}
    if(m->kprob[s]<p[MP_KNOCK]*0.9){m->kenv=1;m->kph=0;m->kf=s%4==0?140:s%2==0?420+60*(s&4):900+90*(s&6);}}
  const double lfo=sin(TAU*m->ol)*p[MP_LDEPTH];m->ol+=(0.04+8*p[MP_LRATE]*p[MP_LRATE])/SR;if(m->ol>=1)m->ol-=1;
  const int dst=clampi((int)(p[MP_LDEST]*ML_N),0,ML_N-1),w=clampi((int)(p[MP_WAVE]*MW_N),0,MW_N-1);
  /* oscillators: the second a hair sharp, an octave up for the bell */
  const double f=m->freq*(dst==ML_PITCH?pow(2,lfo*0.25):1),d1=f/SR,d2=f*(w==MW_BELL?2.0:1.006)/SR;
  double s=msOsc(w,m->o1,d1,m->env)+0.55*msOsc(w,m->o2,d2,m->env);m->o1+=d1;if(m->o1>=1)m->o1-=1;m->o2+=d2;if(m->o2>=1)m->o2-=1;
  /* filter: cutoff from the knob, opened by the envelope, swept by the LFO when patched there */
  double fc=60*pow(120,p[MP_CUT])*(1+3*m->env*m->env);if(dst==ML_CUT)fc*=pow(4,lfo);fc=clampd(fc,30,7000);
  m->fcut+=(fc-m->fcut)*0.01;const double F=2*sin(M_PI*m->fcut/SR),Q=2.0-1.9*p[MP_RES];
  m->lp+=F*m->bp;const double hp=s-m->lp-Q*m->bp;m->bp+=F*hp;s=m->lp;
  m->env*=1-1.0/(SR*(0.03+2.2*p[MP_DEC]*p[MP_DEC]));
  double v=s*m->env*0.22;if(dst==ML_AMP)v*=1-0.5*(lfo+fabs(p[MP_LDEPTH]));
  /* knock: a resonant noise tick and a falling sine, like a mallet on a hollow branch */
  if(m->kenv>1e-4){const double kd=m->kf/SR;m->kph+=kd*(0.6+m->kenv);if(m->kph>=1)m->kph-=1;
    const double KF=2*sin(M_PI*clampd(m->kf*2.2,40,6000)/SR);m->klp+=KF*m->kbp;const double kh=nrand(&m->nr)*0.6-m->klp-0.12*m->kbp;m->kbp+=KF*kh;
    v+=(sin(TAU*m->kph)*0.5+m->kbp*0.35)*m->kenv*0.3;m->kenv*=1-1.0/(SR*(m->kf<200?0.12:0.05));}
  /* drone: root and fifth an octave down, breathing slowly */
  if(p[MP_DRONE]>0.01){const double rf=440*pow(2,(msNote(m,0)-12-69)/12.0);m->od+=rf/SR;if(m->od>=1)m->od-=1;
    v+=(sin(TAU*m->od)+0.5*sin(TAU*m->od*1.5)+0.25*sin(TAU*m->od*2))*p[MP_DRONE]*0.05*(0.75+0.25*sin(TAU*m->ol*0.5+1));}
  /* pan, then a ping-pong echo three steps long */
  const double pan=dst==ML_PAN?clampd(lfo,-1,1)*0.8:0,pl=cos((pan+1)*0.25*M_PI),pr=sin((pan+1)*0.25*M_PI);
  double dlt=3*spb;if(dst==ML_ECHO)dlt*=1+0.25*lfo;dlt=clampd(dlt,200,MS_DL-2);m->dly+=(dlt-m->dly)*0.0002;if(m->dly<100)m->dly=dlt;
  float*b0=msDL[m-MS][0],*b1=msDL[m-MS][1];double rp=m->dw-m->dly;if(rp<0)rp+=MS_DL;const int i0=(int)rp,i1=(i0+1)%MS_DL;const double fr=rp-i0;
  const double eL=b0[i0]+(b0[i1]-b0[i0])*fr,eR=b1[i0]+(b1[i1]-b1[i0])*fr,fb=p[MP_FB]*0.85;
  b0[m->dw]=(float)(v+eR*fb);b1[m->dw]=(float)(eL*fb);m->dw=(m->dw+1)%MS_DL;
  const double mx=p[MP_ECHO],g=m->gain*p[MP_VOL]*1.15,oL=(v*pl+eL*mx)*g,oR=(v*pr+eR*mx)*g;
  *L+=oL;*R+=oR;
  if(++m->sdec>=4){m->sdec=0;m->scope[m->sw]=(float)((oL+oR)*2.5);m->sw=(m->sw+1)&255;}
}
static void msRunAll(double*L,double*R){for(int i=0;i<nMS;i++)msRun1(&MS[i],L,R);}
static double compCurve(double x){const double T=-24,Kn=30,R=12;const double d=x-T;
  if(2*d<-Kn)return x;
  if(2*fabs(d)<=Kn){const double e=d+Kn/2;return x+(1/R-1)*e*e/(2*Kn);}return T+d/R;}
static void synthRender(float*out,int n){
  pthread_mutex_lock(&AU.mu);
  if(AU.suspended||!AU.running){memset(out,0,sizeof(float)*2*n);pthread_mutex_unlock(&AU.mu);return;}
  const double atk=1-exp(-1.0/(SR*0.003)),rel=1-exp(-1.0/(SR*0.25));
  const double ksm=1-exp(-1.0/(SR*0.06)),kfl=1-exp(-1.0/(SR*0.1)),kst=1-exp(-1.0/(SR*0.05));
  for(int i=0;i<n;i++){
    const int64_t t=AU.t;double L=0,R=0;
    const int ctrl=(t%CTRL)==0;
    for(int k=0;k<MAXV;k++){OneShot*v=&AU.v[k];if(!v->on||t<v->start)continue;
      if(t>=v->stop){v->on=0;continue;}
      if(t==v->start||ctrl){bqSet(&v->bq,v->ftype,v->filt?v->fc:v->f,v->filt?v->fq:v->q);}
      double s;
      if(v->noise){s=bqRun(&v->bq,nrand(&v->rng));}
      else{const double dt=v->f/SR;s=oscRun(v->wave,v->ph,dt);v->ph+=dt;if(v->ph>=1)v->ph-=floor(v->ph);if(v->filt)s=tanh(bqRun(&v->bq,s)*1.8)*0.6;}
      s*=v->g;L+=s*v->pl;R+=s*v->pr;
      /* envelopes: exponential ramps, like AudioParam.exponentialRampToValueAtTime */
      if(t<v->attEnd){v->g*=v->gmul;if(t+1==v->attEnd){v->g=v->peak;const double len=(double)(v->decEnd-v->attEnd);v->gmul=len>0?pow(0.0001/v->peak,1.0/len):1;}}
      else if(t<v->decEnd){v->g*=v->gmul;if(t+1==v->decEnd)v->g=0.0001;}
      if(t<v->fEnd)v->f*=v->fmul;
      if(v->filt&&t<v->fcEnd)v->fc*=v->fcmul;
    }
    for(int k=0;k<MAXDV;k++){DVoice*v=&AU.dv[k];if(!v->on)continue;
      if(v->stopping&&t>=v->stopAt){v->on=0;continue;}
      v->g+=(v->gt-v->g)*(v->stopping?kst:ksm);v->f+=(v->ft-v->f)*ksm;v->lf+=(v->lft-v->lf)*kfl;v->pan+=(v->pant-v->pan)*ksm;
      if(ctrl||v->pl==0){bqSet(&v->bq,FT_LP,v->lf,1);const double x=(clampd(v->pan,-1,1)+1)*0.25*M_PI;v->pl=cos(x);v->pr=sin(x);}
      const double d1=v->f/SR,d2=v->f*1.013/SR;
      double s=oscRun(OSC_SAW,v->ph1,d1)+oscRun(OSC_SAW,v->ph2,d2);v->ph1+=d1;if(v->ph1>=1)v->ph1-=1;v->ph2+=d2;if(v->ph2>=1)v->ph2-=1;
      s=bqRun(&v->bq,s)*v->g;L+=s*v->pl;R+=s*v->pr;
    }
    msRunAll(&L,&R);   /* the Tallwood's synth racks */
    { /* ambient wind: looped noise -> bandpass 380 Hz -> gain 0.045 */
      const double w=bqRun(&AU.wind,nrand(&AU.wrng))*0.045;L+=w;R+=w;}
    L*=AU.outGain;R*=AU.outGain;
    if(ctrl){bqSet(&AU.lp,FT_LP,AU.lpF,1);AU.lpR.b0=AU.lp.b0;AU.lpR.b1=AU.lp.b1;AU.lpR.b2=AU.lp.b2;AU.lpR.a1=AU.lp.a1;AU.lpR.a2=AU.lp.a2;}
    if(t<AU.lpEnd)AU.lpF*=AU.lpMul;
    L=bqRun(&AU.lp,L);R=bqRun(&AU.lpR,R);
    /* DynamicsCompressor defaults: threshold -24 dB, knee 30, ratio 12, attack 3 ms, release 250 ms, auto makeup */
    const double pk=fmax(fabs(L),fabs(R));const double lv=pk>1e-6?20*log10(pk):-120;const double red=compCurve(lv)-lv;
    AU.env+=(red-AU.env)*(red<AU.env?atk:rel);
    const double gain=pow(10,AU.env/20)*AU.makeup;
    L*=gain;R*=gain;
    if(L>1)L=1;else if(L<-1)L=-1;if(R>1)R=1;else if(R<-1)R=-1;
    out[i*2]=(float)L;out[i*2+1]=(float)R;
    AU.t++;
  }
  pthread_mutex_unlock(&AU.mu);
}
static void onProcess(void*ud){
  (void)ud;struct pw_buffer*b=pw_stream_dequeue_buffer(pwStream);if(!b)return;
  struct spa_buffer*buf=b->buffer;float*dst=buf->datas[0].data;if(!dst){pw_stream_queue_buffer(pwStream,b);return;}
  const uint32_t stride=sizeof(float)*2;uint32_t n=buf->datas[0].maxsize/stride;
#if PW_CHECK_VERSION(0,3,49)
  if(b->requested&&b->requested<n)n=(uint32_t)b->requested;
#endif
  synthRender(dst,(int)n);
  buf->datas[0].chunk->offset=0;buf->datas[0].chunk->stride=stride;buf->datas[0].chunk->size=n*stride;
  pw_stream_queue_buffer(pwStream,b);
}
static void onState(void*ud,enum pw_stream_state old,enum pw_stream_state st,const char*err){
  (void)ud;(void)old;if(st==PW_STREAM_STATE_ERROR){fprintf(stderr,"badaboom: PipeWire stream error: %s (continuing without sound)\n",err?err:"?");pthread_mutex_lock(&AU.mu);AU.running=0;pthread_mutex_unlock(&AU.mu);}
}
static const struct pw_stream_events streamEvents={PW_VERSION_STREAM_EVENTS,.state_changed=onState,.process=onProcess};

static void audioInit(void){
  if(AU.ready){pthread_mutex_lock(&AU.mu);AU.suspended=0;pthread_mutex_unlock(&AU.mu);return;}
  AU.ready=1;
  pthread_mutex_init(&AU.mu,NULL);
  AU.outGain=muted?0:0.7;AU.lpF=18000;AU.lpEnd=0;bqSet(&AU.lp,FT_LP,18000,1);bqSet(&AU.wind,FT_BP,380,0.6);AU.wrng.s=0x1234567u;
  AU.makeup=pow(1/pow(10,compCurve(0)/20),0.6);
  pw_init(NULL,NULL);
  pwLoop=pw_thread_loop_new("badaboom-audio",NULL);
  if(!pwLoop){fprintf(stderr,"badaboom: no PipeWire loop, sound off\n");return;}
  struct pw_properties*props=pw_properties_new(PW_KEY_MEDIA_TYPE,"Audio",PW_KEY_MEDIA_CATEGORY,"Playback",PW_KEY_MEDIA_ROLE,"Game",
    PW_KEY_APP_NAME,"Badaboom",PW_KEY_NODE_NAME,"badaboom",PW_KEY_NODE_LATENCY,"512/48000",NULL);
  pwStream=pw_stream_new_simple(pw_thread_loop_get_loop(pwLoop),"Badaboom",props,&streamEvents,NULL);
  if(!pwStream){fprintf(stderr,"badaboom: cannot reach PipeWire (%s), sound off\n",strerror(errno));pw_thread_loop_destroy(pwLoop);pwLoop=NULL;return;}
  uint8_t pod[1024];struct spa_pod_builder bld=SPA_POD_BUILDER_INIT(pod,sizeof pod);const struct spa_pod*params[1];
  struct spa_audio_info_raw info=SPA_AUDIO_INFO_RAW_INIT(.format=SPA_AUDIO_FORMAT_F32,.channels=2,.rate=SR);
  info.position[0]=SPA_AUDIO_CHANNEL_FL;info.position[1]=SPA_AUDIO_CHANNEL_FR;
  params[0]=spa_format_audio_raw_build(&bld,SPA_PARAM_EnumFormat,&info);
  AU.running=1;
  if(pw_stream_connect(pwStream,PW_DIRECTION_OUTPUT,PW_ID_ANY,PW_STREAM_FLAG_AUTOCONNECT|PW_STREAM_FLAG_MAP_BUFFERS|PW_STREAM_FLAG_RT_PROCESS,params,1)<0){
    fprintf(stderr,"badaboom: PipeWire connect failed, sound off\n");AU.running=0;pw_stream_destroy(pwStream);pwStream=NULL;pw_thread_loop_destroy(pwLoop);pwLoop=NULL;return;}
  pw_thread_loop_start(pwLoop);
}
static void audioShutdown(void){
  if(!pwLoop)return;
  pw_thread_loop_stop(pwLoop);
  if(pwStream)pw_stream_destroy(pwStream);
  pw_thread_loop_destroy(pwLoop);pwLoop=NULL;pwStream=NULL;pw_deinit();
}
static void audioSuspend(int s){if(!AU.ready)return;pthread_mutex_lock(&AU.mu);AU.suspended=s;pthread_mutex_unlock(&AU.mu);}
static int auLive(void){return AU.ready&&AU.running;}
static void panGains(double p,double*l,double*r){const double x=(clampd(p,-1,1)+1)*0.25*M_PI;*l=cos(x);*r=sin(x);}
static OneShot*voiceSlot(void){for(int k=0;k<MAXV;k++)if(!AU.v[k].on)return &AU.v[k];return NULL;}
static void sndNoise(double delay,double dur,int type,double freq,double q,double gain,double pan,double f2){
  if(!auLive()||muted)return;
  pthread_mutex_lock(&AU.mu);OneShot*v=voiceSlot();
  if(v){memset(v,0,sizeof*v);v->on=1;v->noise=1;v->ftype=type;v->start=(sndAt>=0?sndAt:AU.t)+(int64_t)(delay*SR);
    const int64_t att=(int64_t)(0.005*SR),len=(int64_t)(dur*SR);
    v->attEnd=v->start+att;v->decEnd=v->start+(len>att?len:att+1);v->stop=v->start+len+(int64_t)(0.05*SR);
    v->peak=maxd(0.0002,gain);v->g=0.0001;v->gmul=pow(v->peak/0.0001,1.0/(double)att);
    v->f=freq;v->fmul=1;v->fEnd=0;if(f2>0){v->fmul=pow(f2/freq,1.0/(double)len);v->fEnd=v->start+len;}
    v->q=q;panGains(pan,&v->pl,&v->pr);v->rng.s=(uint32_t)(frand()*4294967295.0)|1u;}
  pthread_mutex_unlock(&AU.mu);
}
static void sndTone(double delay,double dur,int wave,double f0,double f1,double gain,double pan,int slowAttack){
  if(!auLive()||muted)return;
  pthread_mutex_lock(&AU.mu);OneShot*v=voiceSlot();
  if(v){memset(v,0,sizeof*v);v->on=1;v->noise=0;v->wave=wave;v->ftype=FT_LP;v->start=(sndAt>=0?sndAt:AU.t)+(int64_t)(delay*SR);
    int64_t att=(int64_t)((slowAttack?dur*0.9:0.01)*SR);if(att<1)att=1;const int64_t len=(int64_t)(dur*SR);
    v->attEnd=v->start+att;v->decEnd=v->start+(len>att?len:att+1);v->stop=v->start+len+(int64_t)(0.05*SR);
    v->peak=maxd(0.0002,gain);v->g=0.0001;v->gmul=pow(v->peak/0.0001,1.0/(double)att);
    v->f=f0;v->fmul=1;v->fEnd=0;if(f1!=f0){v->fmul=pow(f1/f0,1.0/(double)len);v->fEnd=v->start+len;}
    v->q=1;panGains(pan,&v->pl,&v->pr);}
  pthread_mutex_unlock(&AU.mu);
}
/* a resonant, overdriven lowpass voice: the acid line. f0 glides to f1 (a slide), the cutoff falls from fc0 to fc1 */
static void sndAcid(double delay,double dur,int wave,double f0,double f1,double fc0,double fc1,double q,double gain,double pan){
  if(!auLive()||muted)return;
  pthread_mutex_lock(&AU.mu);OneShot*v=voiceSlot();
  if(v){memset(v,0,sizeof*v);v->on=1;v->noise=0;v->wave=wave;v->ftype=FT_LP;v->filt=1;v->start=(sndAt>=0?sndAt:AU.t)+(int64_t)(delay*SR);
    const int64_t att=(int64_t)(0.003*SR),len=(int64_t)(dur*SR);
    v->attEnd=v->start+att;v->decEnd=v->start+(len>att?len:att+1);v->stop=v->start+len+(int64_t)(0.03*SR);
    v->peak=maxd(0.0002,gain);v->g=0.0001;v->gmul=pow(v->peak/0.0001,1.0/(double)att);
    v->f=f0;v->fmul=1;v->fEnd=0;if(f1!=f0){const int64_t gl=(int64_t)(mind(dur,0.06)*SR)+1;v->fmul=pow(f1/f0,1.0/(double)gl);v->fEnd=v->start+gl;}
    v->fc=fc0;v->fq=q;v->fcmul=pow(fc1/fc0,1.0/(double)(len>0?len:1));v->fcEnd=v->start+len;
    v->q=1;panGains(pan,&v->pl,&v->pr);}
  pthread_mutex_unlock(&AU.mu);
}
static void sndExplosion(double dist,double pan,double s){const double delay=dist/340,v=mind(1.3,14/(dist+6))*(0.8+0.3*s);
  sndNoise(delay,1.6+0.4*s,FT_LP,dist<30?2600:800,0.7,v,pan,90);sndTone(delay,0.7,OSC_SINE,85,28,v*0.9,pan,0);if(dist<30)sndNoise(delay,0.15,FT_HP,1400,0.5,v*0.5,pan,0);}
static void sndShot(void){sndNoise(0,0.32,FT_LP,3600,0.6,0.55,0,300);sndTone(0,0.16,OSC_SINE,150,50,0.45,0,0);sndNoise(0.24,0.05,FT_BP,1800,4,0.16,0.15,0);sndNoise(0.42,0.05,FT_BP,1400,4,0.18,0.15,0);}
static void sndStep(void){const int t=PL.surface,crop=t==T_WHEAT||t==T_SUN;sndNoise(0,crop?0.14:0.08,FT_BP,crop?2800:t==T_TRENCH?500:750,1.2,crop?0.06:0.07,0,0);}
static void sndWhistle(double dur,double pan,double hd){sndTone(0,maxd(0.4,dur),OSC_SINE,1500,720,0.09*clampd(1-hd/35,0.2,1),pan,1);}
static void sndTinnitus(double a){if(!auLive()||muted)return;sndTone(0,2.6,OSC_SINE,3900,3850,0.05*a,0,0);
  pthread_mutex_lock(&AU.mu);AU.lpF=450;const int64_t len=(int64_t)((2.2+a)*SR);AU.lpMul=pow(18000.0/450,1.0/(double)len);AU.lpEnd=AU.t+len;pthread_mutex_unlock(&AU.mu);}
static void sndCheckpoint(void){sndTone(0,0.09,OSC_SQUARE,880,880,0.06,0,0);sndTone(0.11,0.16,OSC_SQUARE,1320,1320,0.06,0,0);}
static int makeVoice(int type){
  int id=-1;pthread_mutex_lock(&AU.mu);
  for(int k=0;k<MAXDV;k++)if(!AU.dv[k].on){DVoice*v=&AU.dv[k];uint32_t gen=v->gen+1;memset(v,0,sizeof*v);v->gen=gen;v->on=1;
    v->base=type==DT_FPV?310:type==DT_HEAVY?95:170;v->f=v->ft=v->base;v->lf=v->lft=1200;v->ph2=0.37;id=k|(int)((gen&0xffff)<<8);break;}
  pthread_mutex_unlock(&AU.mu);return id;
}
static DVoice*dvOf(int id){if(id<0)return NULL;DVoice*v=&AU.dv[id&0xff];if(!v->on||(v->gen&0xffff)!=(uint32_t)((id>>8)&0xffff))return NULL;return v;}
static void stopVoice(int id){if(!auLive())return;pthread_mutex_lock(&AU.mu);DVoice*v=dvOf(id);if(v&&!v->stopping){v->stopping=1;v->gt=0;v->stopAt=AU.t+(int64_t)(0.3*SR);}pthread_mutex_unlock(&AU.mu);}
static void updateVoices(void){
  if(!auLive())return;
  for(int i=0;i<nDrones;i++){
    Drone*d=&drones[i];if(d->dead)continue;const double dx=d->x-CX,dy=d->y-CY,dz=d->z-CZ,dist=hyp3(dx,dy,dz);
    if(dist<140&&!muted){
      if(d->voice<0)d->voice=makeVoice(d->type);
      pthread_mutex_lock(&AU.mu);DVoice*v=dvOf(d->voice);
      if(v){const double rel=-(d->vx*dx+d->vy*dy+d->vz*dz)/(dist>0?dist:1),fq=v->base*(1+rel/340)*(1+0.025*sin(gameT*7+d->id))*(d->state==DS_FALL?0.7:1);
        v->gt=(d->type==DT_FPV?0.32:0.25)/(1+dist/8);v->ft=fq;v->lft=300+4200/(1+dist*0.08);v->pant=panOf(d->x,d->z);}
      pthread_mutex_unlock(&AU.mu);
    }else if(d->voice>=0){stopVoice(d->voice);d->voice=-1;}
  }
}
static void toggleMute(void){
  muted=!muted;if(AU.ready){pthread_mutex_lock(&AU.mu);AU.outGain=muted?0:0.7;pthread_mutex_unlock(&AU.mu);}
  if(muted)for(int i=0;i<nDrones;i++)if(drones[i].voice>=0){stopVoice(drones[i].voice);drones[i].voice=-1;}
  toast(muted?"SOUND OFF":"SOUND ON",0xff9fd8ff,1.2);
}

/* =====================================================================
 *  RENDER
 * ===================================================================== */
static void part3(M34 M,double ox,double oy,double oz,double sx,double sy,double sz,int tex,const double*tint){
  drawMeshO(&M_UNIT,mMul(M,mRaw(sx,0,0,ox,0,sy,0,oy,0,0,sz,oz)),DO(.texp1=tex+1,.tint=tint));}
static void drawSoldier(void){
  const double sp=hyp2(PL.vx,PL.vz),ph=PL.bob,amp=mind(1,sp/6),cr=PL.ch;static const double Wt[3]={1,1,1};
  const double fallA=PL.alive?0:mind(1,PL.deathT*2.2)*1.45;
  const M34 root=mC(3,mT(PL.x,PL.y,PL.z),mRY(PL.yaw),mRX(-fallA));
  const M34 hips=mMul(root,mT(0,0.95-cr*0.38+fabs(sin(ph))*0.04*amp,0));
  const M34 torso=mMul(hips,mRX((sp>6?0.25:0.08)*amp+cr*0.3));
  setWire(80,220,255);
  static const double T1[3]={0.75,0.8,0.7},T2[3]={0.85,0.85,0.8},T3[3]={0.8,0.85,0.7},T4[3]={0.7,0.65,0.6},T5[3]={1,0.82,0.1};
  part3(torso,0,0.3,0,0.42,0.6,0.24,TX_CAMO,Wt);part3(torso,0,0.34,0,0.46,0.42,0.3,TX_OLIVE,T1);part3(torso,0,0.36,-0.22,0.36,0.46,0.16,TX_OLIVE,T2);
  const M34 head=mMul(torso,mC(2,mT(0,0.72,0.02),mRX(-PL.pitch*0.4)));
  part3(head,0,0,0,0.2,0.22,0.22,TX_SKIN,Wt);part3(head,0,0.1,0,0.27,0.13,0.29,TX_OLIVE,T3);
  for(int side=-1;side<=1;side+=2){
    const double q=ph+(side>0?0:M_PI),a=sin(q)*0.75*amp;
    const M34 hip=mMul(hips,mC(2,mT(side*0.12,0,0),mRX(-a-cr*1.25)));part3(hip,0,-0.22,0,0.17,0.46,0.18,TX_CAMO,Wt);
    const M34 knee=mMul(hip,mC(2,mT(0,-0.45,0),mRX(maxd(0,sin(q-1.3))*1.1*amp+cr*2.1)));part3(knee,0,-0.21,0,0.15,0.44,0.16,TX_CAMO,Wt);part3(knee,0,-0.45,0.05,0.16,0.1,0.28,TX_DRONE,T4);
    const M34 sh=mMul(torso,mC(3,mT(side*0.27,0.55,0),mRX(-1.15-PL.pitch*0.5),mRZ(side*-0.25)));part3(sh,0,-0.15,0,0.12,0.3,0.12,TX_CAMO,Wt);
    if(side<0)part3(sh,0,-0.08,0,0.13,0.06,0.13,TX_FLAT,T5);
    const M34 el=mMul(sh,mC(2,mT(0,-0.3,0),mRX(-0.5)));part3(el,0,-0.13,0,0.1,0.27,0.1,TX_CAMO,Wt);
  }
  if(!peace)drawMesh(&M_GUN3,mMul(torso,mC(2,mT(0.08,0.42,0.32),mRX(-PL.pitch*0.7))));
}
static void drawViewModel(void){
  const double bx=sin(PL.bob)*0.012*PL.bobAmt,by=-fabs(cos(PL.bob))*0.012*PL.bobAmt,rl=PL.reload>0?1:0;
  const double pump=PL.shotT>0.18&&PL.shotT<0.55?sin((PL.shotT-0.18)/0.37*M_PI)*0.09:0;
  const M34 M=mC(4,mT(0.17+bx,-0.17+by-rl*0.05-PL.landDip*0.2,0.24-PL.kick*0.07),mRY(-0.04),mRX(-PL.kick*0.25-rl*0.25),mRZ(rl*0.35));
  ZS=60;NOFOG=1;setWire(255,220,80);
  drawMeshO(&M_GUN,M,DO(.cam=1));drawMeshO(&M_PUMP,mMul(M,mT(0,0,-pump)),DO(.cam=1));
  static const double FT[3]={1,0.75,0.3};
  if(PL.flash>0)drawMeshO(&M_FLASH,mMul(M,mT(0,0.013,0.58)),DO(.cam=1,.lit=1,.blend=2,.two=1,.tint=FT));
  ZS=1;NOFOG=0;
}
static const Mesh*droneMesh(int t){return t==DT_FPV?&M_FPV:t==DT_HEAVY?&M_HEAVY:&M_DROP;}
static void drawDynamic(void){
  for(int i=0;i<nDrones;i++){
    Drone*d=&drones[i];const double s=d->cfg->scale;d->M=mC(5,mT(d->x,d->y,d->z),mRY(d->yaw),mRX(d->tilt),mRZ(d->roll),mS(s,s,s));
    setWire(255,70,60);drawMesh(droneMesh(d->type),d->M);
    if(d->ammo>0&&d->type!=DT_FPV)drawMesh(d->type==DT_HEAVY?&M_BOMB:&M_VOG,mMul(d->M,mT(0,d->type==DT_HEAVY?-0.15:-0.07,0)));
  }
  setWire(255,120,60);
  for(int i=0;i<nMunis;i++){const Muni*m=&munis[i];const double s=m->kind==EK_BOMB?1.4:2.2;drawMesh(m->kind==EK_BOMB?&M_BOMB:&M_VOG,mC(3,mT(m->x,m->y,m->z),mRY(m->spin),mS(s,s,s)));}
  if(OBJ.on&&gstate!=GS_MENU){setWire(255,230,80);drawMesh(&M_CRATE,mC(2,mT(OBJ.x,surfaceH(OBJ.x,OBJ.z),OBJ.z),mRY(gameT*0.5)));}
  setWire(200,200,200);
  for(int i=0;i<nParts;i++){
    const Part*p=&parts[i];const double age=1-p->life/p->max;
    if(p->k==1||p->k==4||p->k==6){const double sz=p->size*(1+age*(p->grow?p->grow:1)*2.5);if(hyp3(p->x-CX,p->y-CY,p->z-CZ)<sz*1.25+0.8)continue;}
    switch(p->k){
      case 0:drawMeshO(&M_UNIT,mC(4,mT(p->x,p->y,p->z),mRY(p->rot),mRX(p->rot*0.7),mS(p->size,p->size,p->size)),DO(.texp1=TX_DIRT+1,.tint=p->hasCol?p->col:NULL));break;
      case 1:{const double sz=p->size*(1+age*p->grow*2),g=0.62-0.25*age;const double t[3]={g,g*0.97,g*0.94};drawMeshO(&M_OCTA,mC(3,mT(p->x,p->y,p->z),mRY(p->rot),mS(sz,sz*0.8,sz)),DO(.tint=t));break;}
      case 2:{const double sz=p->size*(0.4+age*1.3);static const double c1[3]={1,0.95,0.7},c2[3]={1,0.6,0.2},c3[3]={0.36,0.3,0.27};
        drawMeshO(&M_ICO,mC(3,mT(p->x,p->y,p->z),mRY(p->rot),mS(sz,sz*0.85,sz)),DO(.lit=1,.tint=age<0.3?c1:age<0.6?c2:c3));break;}
      case 3:{static const double t[3]={1,0.85,0.3};drawMeshO(&M_UNIT,mC(2,mT(p->x,p->y,p->z),mS(p->size,p->size,p->size)),DO(.lit=1,.tint=t));break;}
      case 4:{const double sz=p->size*(1+age*p->grow*2.5);static const double t[3]={0.38,0.9,0.42};drawMeshO(&M_OCTA,mC(3,mT(p->x,p->y,p->z),mRY(p->rot),mS(sz,sz*0.8,sz)),DO(.tint=t));break;}
      case 6:{const double sz=p->size*(1+age*2);static const double t[3]={0.62,0.52,0.4};drawMeshO(&M_OCTA,mC(2,mT(p->x,p->y,p->z),mS(sz,sz,sz)),DO(.tint=t));break;}
      case 7:{static const double t[3]={0.85,0.12,0.08};drawMeshO(&M_UNIT,mC(4,mT(p->x,p->y,p->z),mRY(p->rot),mRX(p->rot*0.6),mS(0.035,0.035,0.07)),DO(.tint=t));break;}
    }
  }
  if(peace)drawPeace();
  if(thirdPerson&&gstate!=GS_MENU)drawSoldier();
}
static void drawBlended(void){
  /* rotor blur discs + ground shadows (darken), impact rings (additive) */
  for(int i=0;i<nDrones;i++){
    const Drone*d=&drones[i];
    for(int k=0;k<nROT[d->type];k++){const double*r=ROT[d->type][k];drawMeshO(&M_DISC,mMul(d->M,mRaw(r[3],0,0,r[0],0,1,0,r[1],0,0,r[3],r[2])),DO(.blend=1,.two=1,.lit=1));}
    if(MODE!=RTM){setMat(TX_FLAT,1,1,1,1,1,1);groundDisc(d->x,d->z,0.35*d->cfg->scale+(d->type==DT_HEAVY?0.5:0.2),8,0.08);}
  }
  for(int i=0;i<nMunis;i++){const Muni*m=&munis[i];if(!m->hasPred)continue;const double*p=m->pred;setMat(TX_FLAT,1,1,1,1,1,1);groundDisc(p[0],p[2],0.45+0.6*(1-clampd(p[3]/2.5,0,1)),8,0.1);
    const double er=EXP[m->kind].r,pulse=0.55+0.45*sin(gameT*18);setMat(TX_FLAT,0.9*pulse,0.1*pulse,0.06,1,2,1);groundRing(p[0],p[2],er-0.22,er,24,0.12);}
  for(int i=0;i<nParts;i++){const Part*p=&parts[i];if(p->k==5){const double age=1-p->life/p->max;setMat(TX_FLAT,1,1,1,1,1,1);const double r=p->size*(0.3+age*0.9);groundRing(p->x,p->z,r*0.7,r,16,0.1);}}
  if(thirdPerson&&gstate!=GS_MENU&&MODE!=RTM){setMat(TX_FLAT,1,1,1,1,1,1);groundDisc(PL.x,PL.z,0.45,8,0.06);}
}
/* =====================================================================
 *  LUSH renderer: untextured flat-shaded polygons at full frame rate,
 *  4x terrain detail near the camera, living water in the balka and the
 *  old craters, grass / wheat / sunflowers / ferns / reeds, round trees,
 *  a big cumulus sky and a lens flare. Same world, same rules.
 * ===================================================================== */
/* ground colour per cell type: two shades, mixed by a slow noise field */
static const double LTER[9][6]={{84,160,56,124,180,64},{224,180,76,240,208,108},{92,146,48,122,164,56},{124,84,54,152,106,66},{192,166,122,206,180,136},
  {70,62,56,88,76,64},{58,116,46,80,134,54},{156,114,70,156,114,70},{116,90,64,134,102,70}};
static const double LFOG[3]={198,224,232},LZEN[3]={40,108,204};
#define RDET 34.0
#define RWAT 34.0
#define RSC 24.0
static int lushReady=0;
static Static*LSTv=NULL;static int nLST=0,capLST=0;   /* lush trees, built on first use */
typedef struct{double x,z,r,lev;}Pond;
static Pond ponds[64];static int nPonds=0;
static int wcells[N*N];static int nWcells=0;
static float wv[NV*NV],wcl[N*N],lnz[N*N];
static double LW[27],LC[27];
static double ravineZ(double x){return 176+6*sin(x/19)+3*sin(x/7.3);}

/* water: a creek along the balka (dry where the trench crosses it) and ponds in the old craters */
static void genLushWater(void){
  nPonds=0;for(int i=0;i<NV*NV;i++)wv[i]=-1e9f;
  double bot[NV],td[NV];for(int i=0;i<NV;i++)td[i]=1e9;
  for(int vx=0;vx<NV;vx++){const double z0=ravineZ(vx*CELL);double mn=1e9;const int a=(int)maxd(0,floor((z0-10)/CELL)),b=(int)mind(N,ceil((z0+10)/CELL));
    for(int vz=a;vz<=b;vz++)mn=mind(mn,hgt[vz*NV+vx]);
    bot[vx]=mn;}
  for(int t=0;t<nTrenchCells;t++){const int c=trenchCells[t];const double x=(c%N+.5)*CELL,z=(c/N+.5)*CELL;if(fabs(z-ravineZ(x))<14)for(int vx=0;vx<NV;vx++)td[vx]=mind(td[vx],fabs(vx*CELL-x));}
  for(int vx=0;vx<NV;vx++){
    double s=0;int k=0;for(int j=-3;j<=3;j++){const int q=vx+j;if(q>=0&&q<NV){s+=bot[q];k++;}}
    const double lev=s/k+0.8-1.6*clampd(1-(td[vx]-4)/10,0,1),z0=ravineZ(vx*CELL);
    for(int vz=0;vz<NV;vz++)if(fabs(vz*CELL-z0)<12)wv[vz*NV+vx]=(float)lev;
  }
  for(int i=0;i<nPreCraters;i++){
    const PreCrater*k=&preCraters[i];
    if(k->r<2.2||fabs(k->z-ravineZ(k->x))<18)continue;
    int near=0;for(int t=0;t<nTrenchCells;t++){const int c=trenchCells[t];const double x=(c%N+.5)*CELL,z=(c/N+.5)*CELL;if(hyp2(x-k->x,z-k->z)<k->r+4){near=1;break;}}
    if(near)continue;
    const double rp=k->r*0.92;double rim=1e9,low=1e9;
    for(int q=0;q<24;q++){const double a=(double)q/24*TAU;rim=mind(rim,terrainH(k->x+cos(a)*rp,k->z+sin(a)*rp));}
    for(int a=0;a<5;a++)for(int b=0;b<5;b++)low=mind(low,terrainH(k->x+(a-2)*rp*0.3,k->z+(b-2)*rp*0.3));
    const double lev=rim-0.03;if(lev-low<0.12)continue;
    if(nPonds<64)ponds[nPonds++]=(Pond){k->x,k->z,rp,lev};
  }
  for(int c=0;c<N*N;c++){
    const int cx=c%N,cz=c/N,i=cz*NV+cx;lnz[c]=(float)vnoise(cx/6.0,cz/6.0,93,0);wcl[c]=-1e9f;
    if(wv[i]>-1e8&&wv[i+1]>-1e8&&wv[i+NV]>-1e8&&wv[i+NV+1]>-1e8)wcl[c]=(float)(((double)wv[i]+wv[i+1]+wv[i+NV]+wv[i+NV+1])/4);
    for(int p=0;p<nPonds;p++)if(hyp2((cx+.5)*CELL-ponds[p].x,(cz+.5)*CELL-ponds[p].z)<ponds[p].r+1.5)wcl[c]=(float)ponds[p].lev;
  }
}
/* a lumpy icosahedron: one canopy puff */
static const int ICOF[20][3]={{0,11,5},{0,5,1},{0,1,7},{0,7,10},{0,10,11},{1,5,9},{5,11,4},{11,10,2},{10,7,6},{7,1,8},{3,9,4},{3,4,2},{3,2,6},{3,6,8},{3,8,9},{4,9,5},{2,4,11},{6,2,10},{8,6,7},{9,8,1}};
static void lushBlob(MB*mb,double cx,double cy,double cz,double rx,double ry,double rz,Col3 col,int seed){
  const double t=(1+sqrt(5))/2;const double raw[12][3]={{-1,t,0},{1,t,0},{-1,-t,0},{1,-t,0},{0,-1,t},{0,1,t},{0,-1,-t},{0,1,-t},{t,0,-1},{t,0,1},{-t,0,-1},{-t,0,1}};V3 Vs[12];
  for(int i=0;i<12;i++){const double l=hyp3(raw[i][0],raw[i][1],raw[i][2]),k=0.86+0.28*hash2(seed,i,97);Vs[i]=V(cx+raw[i][0]/l*rx*k,cy+raw[i][1]/l*ry*k,cz+raw[i][2]/l*rz*k);}
  for(int f=0;f<20;f++){const V3 a=Vs[ICOF[f][0]],b=Vs[ICOF[f][1]],c=Vs[ICOF[f][2]];const V3 n=V(a.v[0]+b.v[0]+c.v[0]-3*cx,a.v[1]+b.v[1]+c.v[1]-3*cy,a.v[2]+b.v[2]+c.v[2]-3*cz);mbTri(mb,a,b,c,TX_FLAT,col,7,0,&n,NULL);}
}
static double cloudN(double x,double z){return vnoise(x*0.9,z*0.9,71,0)*0.6+vnoise(x*2.1,z*2.1,72,0)*0.28+vnoise(x*5,z*5,73,0)*0.12;}
static void genSkyLush(void){
  if(!LSKY)LSKY=malloc(sizeof(uint32_t)*LSKW*LSKH);
  const double sa=atan2(LX,LZ),se=asin(LY),sx=sin(sa)*cos(se),sz=cos(sa)*cos(se),sy=sin(se),ox=sin(sa)*0.35,oz=cos(sa)*0.35;
  static double R1[LSKW],R2[LSKW];
  for(int u=0;u<LSKW;u++){const double q=(double)u/LSKW;R1[u]=0.008+0.085*pow(clampd((vnoise(q*13,0.5,74,13)-0.25)*2,0,1),1.5)+0.015*vnoise(q*47,0.5,75,47);R2[u]=0.003+0.04*clampd((vnoise(q*29,2.5,76,29)-0.25)*2,0,1)+0.007*vnoise(q*89,2.5,77,89);}
  for(int r=0;r<LSKH;r++){
    const double e=SKE1-(r+0.5)/LSKH*(SKE1-SKE0),t=e>0?sqrt(mind(1,e/1.25)):0;
    const double br=lerp(LFOG[0],LZEN[0],t),bg=lerp(LFOG[1],LZEN[1],t),bb=lerp(LFOG[2],LZEN[2],t),d=e>0.02?1/tan(e):0,fd=clampd((e-0.02)/0.2,0,1);
    for(int u=0;u<LSKW;u++){
      const double a=(double)u/LSKW*TAU,sn=sin(a),cs=cos(a);double cr=br,cg=bg,cb=bb;
      if(e>0.02){
        const double px=sn*d,pz=cs*d,n=cloudN(px,pz);
        if(n>0.5){
          const double sh=clampd(0.6+(n-cloudN(px+ox,pz+oz))*5,0.3,1),k=clampd((n-0.5)/0.045,0,1)*fd;
          cr=lerp(cr,lerp(172,255,sh),k);cg=lerp(cg,lerp(188,255,sh),k);cb=lerp(cb,lerp(214,252,sh),k);
        }
      }
      if(e<R1[u]&&e>-0.01){const double k=0.5+0.2*clampd((R1[u]-e)/0.06,0,1);cr=lerp(LFOG[0],124,k);cg=lerp(LFOG[1],150,k);cb=lerp(LFOG[2],190,k);}
      if(e<R2[u]&&e>-0.01){cr=lerp(LFOG[0],92,0.6);cg=lerp(LFOG[1],148,0.6);cb=lerp(LFOG[2],128,0.6);}
      if(e>0){const double dot=sn*cos(e)*sx+cs*cos(e)*sz+sin(e)*sy,sd=acos(clampd(dot,-1,1));
        if(sd<0.035){cr=255;cg=252;cb=236;}else if(sd<0.4){const double k=(1-sd/0.4)*(1-sd/0.4)*0.6;cr=lerp(cr,255,k);cg=lerp(cg,246,k);cb=lerp(cb,214,k);}}
      LSKY[r*LSKW+u]=PACK((int)cr,(int)cg,(int)cb);
    }
  }
}
static void lushInit(void){
  if(lushReady)return;
  lushReady=1;
  genSkyLush();
  nLST=0;
  for(int i=0;i<nLushTrees;i++){
    const LTree*t=&lushTrees[i];MB mb;mbInit(&mb,32);
#define S_(k) hash2(i,(k),98)
    mbCyl(&mb,0,0,-0.6,t->y0+t->ch*0.4,t->tw*0.62,t->tw*0.38,6,TX_BARK,W1,0);
    const Col3 base=CL(0.19+0.1*S_(0),0.5+0.14*S_(1),0.18+0.06*S_(2));
    lushBlob(&mb,t->ox,t->y0+t->ch*0.55,t->oz,t->w*0.62,t->ch*0.66,t->w*0.62,base,i*8);
    const int nb=2+(S_(3)<0.6?1:0);
    for(int k=0;k<nb;k++){
      const double a=S_(4+k)*TAU,dd=t->w*(0.28+0.12*S_(8+k)),sc=0.48+0.2*S_(12+k),yy=t->y0+t->ch*(0.25+0.65*S_(16+k));
      lushBlob(&mb,t->ox+sin(a)*dd,yy,t->oz+cos(a)*dd,t->w*0.68*sc,t->ch*0.66*sc,t->w*0.68*sc,CL(base.r*(0.9+0.25*S_(20+k)),base.g*(0.92+0.2*S_(24+k)),base.b),i*8+1+k);
    }
#undef S_
    addStaticTo(&mb,mC(2,mT(t->x,t->g,t->z),mRY(t->yaw)),&LSTv,&nLST,&capLST);
  }
}
/* small bumps that only exist inside cells, faded out before the coarse ring */
static double lushBump(double x,double z){return (vnoise(x*0.83,z*0.83,94,0)-0.5)*0.26+(hash2((int)jsround(x*2),(int)jsround(z*2),95)-0.5)*0.08;}
/* ground face colour: riverbed under water, darker wet band at the waterline */
static double WL=-1e9;
static void groundCol(double r,double g,double b,double k,double y,double L){
  if(WL>-1e8){const double dy=WL-y;if(dy>0.02){const double m=clampd(dy/0.3,0,1),dk=1-0.3*clampd(dy/1.2,0,1);r=lerp(r,128,m)*dk;g=lerp(g,112,m)*dk;b=lerp(b,78,m)*dk;}else if(dy>-0.25){r*=0.84;g*=0.86;b*=0.84;}}
  setLush(r*k,g*k,b*k,L);
}
static void lushTri(int a,int b,int c,double r,double g,double bl,double k){
  groundCol(r,g,bl,k,(LW[a+1]+LW[b+1]+LW[c+1])/3,triLight(LW[a],LW[a+1],LW[a+2],LW[b],LW[b+1],LW[b+2],LW[c],LW[c+1],LW[c+2]));
  cvSet(0,LC[a],LC[a+1],LC[a+2],0,0);cvSet(5,LC[b],LC[b+1],LC[b+2],0,0);cvSet(10,LC[c],LC[c+1],LC[c+2],0,0);tri3(0);
}
/* one ground cell as 2x2 sub-quads (8 faces instead of 2) */
static void terrCellDet(int cx,int cz,int ty,double r,double g,double b){
  const double X0=cx*CELL,Z0=cz*CELL;
  for(int j=0;j<3;j++)for(int i=0;i<3;i++){
    const double x=X0+i,z=Z0+j;const int o=(j*3+i)*3;double y;
    if(!(i&1)&&!(j&1))y=hgt[(cz+(j>>1))*NV+cx+(i>>1)];
    else{
      double f=0;
      const int nx=i==1?cx:i==0?cx-1:cx+1,nzc=j==1?cz:j==0?cz-1:cz+1;
      if(!(i==1&&j==1)&&nx>=0&&nzc>=0&&nx<N&&nzc<N&&ctype[nzc*N+nx]==T_TRENCH)f=0;
      else{const double dx=x-CX,dz=z-CZ;f=clampd((RDET-3-sqrt(dx*dx+dz*dz))/5,0,1);}
      y=terrainH(x,z)+(f>0?lushBump(x,z)*f:0);
    }
    LW[o]=x;LW[o+1]=y;LW[o+2]=z;
    const double dx=x-CX,dy=y-CY,dz=z-CZ;LC[o]=dx*M00+dz*M02;LC[o+1]=dx*M10+dy*M11+dz*M12;LC[o+2]=dx*M20+dy*M21+dz*M22;
  }
  for(int j=0;j<2;j++)for(int i=0;i<2;i++){
    const int a=(j*3+i)*3,bq=a+3,c=a+9,d=a+12,sx=cx*2+i,sz=cz*2+j;
    double k=1;if(ty==T_PLOW&&(sz&1))k=0.86;else if(ty==T_WHEAT&&(sx&1))k=0.93;
    if(((sx+sz)&1)==0){lushTri(a,d,bq,r,g,b,k*(0.95+0.1*hash2(sx,sz,97)));lushTri(a,c,d,r,g,b,k*(0.95+0.1*hash2(sx,sz,98)));}
    else{lushTri(a,c,bq,r,g,b,k*(0.95+0.1*hash2(sx,sz,97)));lushTri(bq,c,d,r,g,b,k*(0.95+0.1*hash2(sx,sz,98)));}
  }
}
static void drawTerrainLush(void){
  nWcells=0;
  const int RC=(int)ceil(FAR/CELL)+1,pcx=(int)floor(CX/CELL),pcz=(int)floor(CZ/CELL);
  const int cx0=pcx-RC<0?0:pcx-RC,cx1=pcx+RC>N-1?N-1:pcx+RC,cz0=pcz-RC<0?0:pcz-RC,cz1=pcz+RC>N-1?N-1:pcz+RC;
  if(cx0>cx1||cz0>cz1)return;
  for(int vz=cz0;vz<=cz1+1;vz++)for(int vx=cx0;vx<=cx1+1;vx++){const int i=vz*NV+vx;const double dx=vx*CELL-CX,dy=hgt[i]-CY,dz=vz*CELL-CZ;TVX[i]=dx*M00+dz*M02;TVY[i]=dx*M10+dy*M11+dz*M12;TVZ[i]=dx*M20+dy*M21+dz*M22;}
  const double far2=(FAR+CELL*1.5)*(FAR+CELL*1.5),det2=RDET*RDET;
  for(int cz=cz0;cz<=cz1;cz++){
    const double ddz=(cz+0.5)*CELL-CZ;
    for(int cx=cx0;cx<=cx1;cx++){
      const double ddx=(cx+0.5)*CELL-CX,d2=ddx*ddx+ddz*ddz;if(d2>far2)continue;
      const int i00=cz*NV+cx,i10=i00+1,i01=i00+NV,i11=i01+1;
      const double x00=TVX[i00],x10=TVX[i10],x01=TVX[i01],x11=TVX[i11],z00=TVZ[i00],z10=TVZ[i10],z01=TVZ[i01],z11=TVZ[i11];
      if(x00>z00*KX&&x10>z10*KX&&x01>z01*KX&&x11>z11*KX)continue;
      if(-x00>z00*KX&&-x10>z10*KX&&-x01>z01*KX&&-x11>z11*KX)continue;
      const int c=cz*N+cx,ty=ctype[c];
      if(ty==T_TRENCH){drawTrenchCell(cx,cz);continue;}
      if(wv[i00]>-1e8&&wv[i10]>-1e8&&wv[i01]>-1e8&&wv[i11]>-1e8&&mind(mind(hgt[i00],hgt[i10]),mind(hgt[i01],hgt[i11]))<maxd(maxd(wv[i00],wv[i10]),maxd(wv[i01],wv[i11])))wcells[nWcells++]=c;
      if(z00<NEAR&&z10<NEAR&&z01<NEAR&&z11<NEAR)continue;
      const double*L=LTER[ty],q=lnz[c],tn=ctint[c];double r=(L[0]+(L[3]-L[0])*q)*tn,g=(L[1]+(L[4]-L[1])*q)*tn,b=(L[2]+(L[5]-L[2])*q)*tn;
      if(ty==T_SUN){const double k=0.6*clampd((sqrt(d2)-RSC+4)/12,0,1);r=lerp(r,214,k);g=lerp(g,182,k);b=lerp(b,52,k);}
      WL=wcl[c];
      if(d2<det2){terrCellDet(cx,cz,ty,r,g,b);continue;}
      const double h00=hgt[i00],h10=hgt[i10],h01=hgt[i01],h11=hgt[i11],X0=cx*CELL,X1=X0+CELL,Z0=cz*CELL,Z1=Z0+CELL;
      const double y00=TVY[i00],y10=TVY[i10],y01=TVY[i01],y11=TVY[i11],j=0.96+0.08*hash2(cx,cz,96);
      if(((cx+cz)&1)==0){
        groundCol(r,g,b,j,(h00+h11+h10)/3,triLight(X0,h00,Z0,X1,h11,Z1,X1,h10,Z0));cvSet(0,x00,y00,z00,0,0);cvSet(5,x11,y11,z11,0,0);cvSet(10,x10,y10,z10,0,0);tri3(0);
        groundCol(r,g,b,j,(h00+h01+h11)/3,triLight(X0,h00,Z0,X0,h01,Z1,X1,h11,Z1));cvSet(0,x00,y00,z00,0,0);cvSet(5,x01,y01,z01,0,0);cvSet(10,x11,y11,z11,0,0);tri3(0);
      }else{
        groundCol(r,g,b,j,(h00+h01+h10)/3,triLight(X0,h00,Z0,X0,h01,Z1,X1,h10,Z0));cvSet(0,x00,y00,z00,0,0);cvSet(5,x01,y01,z01,0,0);cvSet(10,x10,y10,z10,0,0);tri3(0);
        groundCol(r,g,b,j,(h10+h01+h11)/3,triLight(X1,h10,Z0,X0,h01,Z1,X1,h11,Z1));cvSet(0,x10,y10,z10,0,0);cvSet(5,x01,y01,z01,0,0);cvSet(10,x11,y11,z11,0,0);tri3(0);
      }
    }
  }
}
/* ---- scenery ---- */
static void vtri(double ax,double ay,double az,double bx,double by,double bz,double cx,double cy,double cz){MTWO=1;gtri(ax,ay,az,bx,by,bz,cx,cy,cz);}
static void hexFan(double x,double y,double z,double ux,double uy,double uz,double vx,double vy,double vz,double R){
  double px=x+ux*R,py=y+uy*R,pz=z+uz*R;
  for(int k=1;k<=6;k++){const double a=k*TAU/6,c=cos(a)*R,s=sin(a)*R,nx=x+ux*c+vx*s,ny=y+uy*c+vy*s,nzz=z+uz*c+vz*s;vtri(x,y,z,px,py,pz,nx,ny,nzz);px=nx;py=ny;pz=nzz;}
}
static const double FLOWERS[5][3]={{236,62,52},{246,244,232},{96,124,236},{250,212,62},{176,96,206}};
static void reed(double x,double y,double z,double h,double q,double rx,double rz){
  const double a=q*TAU,sa=sin(a)*0.05,ca=cos(a)*0.05,lx=sin(a*3)*0.12,lz=cos(a*3)*0.12;
  setLush(92,144,58,0.95);vtri(x-ca,y-0.1,z+sa,x+ca,y-0.1,z-sa,x+lx,y+h,z+lz);vtri(x-sa,y-0.1,z-ca,x+sa,y-0.1,z+ca,x-lx*0.6,y+h*0.8,z-lz*0.6);
  if(q<0.6){const double tx=x+lx*0.8,tz=z+lz*0.8,ty=y+h*0.8;setLush(112,72,42,0.95);
    vtri(tx-rx*0.04,ty,tz-rz*0.04,tx+rx*0.04,ty,tz+rz*0.04,tx+rx*0.04,ty+0.2,tz+rz*0.04);vtri(tx-rx*0.04,ty,tz-rz*0.04,tx+rx*0.04,ty+0.2,tz+rz*0.04,tx-rx*0.04,ty+0.2,tz-rz*0.04);}
}
static void drawScenery(void){
  const int R=(int)ceil(RSC/CELL),pcx=(int)floor(CX/CELL),pcz=(int)floor(CZ/CELL);const double rx=M00,rz=M02;
  const double sfl=hyp2(LX,LZ),sfx=LX/sfl,sfz=LZ/sfl;
  for(int cz=pcz-R<0?0:pcz-R;cz<=(pcz+R>N-1?N-1:pcz+R);cz++)for(int cx=pcx-R<0?0:pcx-R;cx<=(pcx+R>N-1?N-1:pcx+R);cx++){
    const double X0=cx*CELL,Z0=cz*CELL,ddx=X0+1-CX,ddz=Z0+1-CZ,d=sqrt(ddx*ddx+ddz*ddz);if(d>RSC)continue;
    const int c=cz*N+cx,ty=ctype[c],i00=cz*NV+cx;const double wl=wcl[c],dry=wl+0.2;
    if(wl<-1e8&&ty!=T_GRASS&&ty!=T_WHEAT&&ty!=T_SUN&&ty!=T_FOREST)continue;
    if(ty==T_TRENCH)continue;
    /* cull against the view frustum */
    const double cyy=hgt[i00]+0.8-CY,vx=ddx*M00+ddz*M02,vy=ddx*M10+cyy*M11+ddz*M12,vz=ddx*M20+cyy*M21+ddz*M22,rad=2.6;
    if(vz<-rad||vx-vz*KX>rad*KXN||-vx-vz*KX>rad*KXN||vy-vz*KY>rad*KYN||-vy-vz*KY>rad*KYN)continue;
    const double fade=clampd((RSC-d)/5,0,1);
#define HS(k) hash2(cx,cz,200+(k))
    if(wl>-1e8)for(int k=0;k<6;k++){const double x=X0+0.2+1.6*HS(k+60),z=Z0+0.2+1.6*HS(k+70),y=terrainH(x,z);if(y<wl-0.12||y>wl+0.3)continue;reed(x,y,z,(1.0+0.5*HS(k+80))*fade,HS(k+90),rx,rz);}
    if(ty==T_GRASS){
      for(int k=0;k<4;k++){
        const double x=X0+0.2+1.6*HS(k),z=Z0+0.2+1.6*HS(k+10),y=terrainH(x,z)-0.04;if(y<dry)continue;const double h=(0.26+0.24*HS(k+20))*fade,a0=HS(k+30)*TAU,j=0.88+0.24*HS(k+40);
        setLush(104*j,184*j,62*j,0.98);
        for(int b=0;b<3;b++){const double a=a0+b*2.09,sa=sin(a),ca=cos(a);vtri(x-ca*0.07,y,z+sa*0.07,x+ca*0.07,y,z-sa*0.07,x+sa*0.2,y+h,z+ca*0.2);}
      }
      for(int k=0;k<2;k++){
        if(HS(k+50)>0.42)continue;
        const double x=X0+0.2+1.6*HS(k+52),z=Z0+0.2+1.6*HS(k+54),y=terrainH(x,z)-0.03;if(y<dry)continue;const double h=(0.3+0.12*HS(k+56))*fade,s=0.075*fade;const double*F=FLOWERS[(int)floor(HS(k+58)*5)];
        setLush(70,140,50,0.95);vtri(x-rx*0.015,y,z-rz*0.015,x+rx*0.015,y,z+rz*0.015,x,y+h,z);
        setLush(F[0],F[1],F[2],1);vtri(x-rx*s,y+h,z-rz*s,x,y+h-s,z,x+rx*s,y+h,z+rz*s);vtri(x-rx*s,y+h,z-rz*s,x+rx*s,y+h,z+rz*s,x,y+h+s,z);
      }
    }else if(ty==T_WHEAT){
      for(int k=0;k<8;k++){
        const double x=X0+0.15+1.7*HS(k),z=Z0+0.15+1.7*HS(k+10),y=terrainH(x,z)-0.05;if(y<dry)continue;const double h=(0.68+0.3*HS(k+20))*fade,a0=HS(k+30)*TAU,j=0.88+0.22*HS(k+40);
        setLush(238*j,194*j,84*j,1);
        for(int b=0;b<3;b++){const double a=a0+b*2.09,sa=sin(a),ca=cos(a);vtri(x-ca*0.05,y,z+sa*0.05,x+ca*0.05,y,z-sa*0.05,x+sa*0.13,y+h,z+ca*0.13);}
      }
    }else if(ty==T_SUN){
      for(int k=0;k<2;k++){
        const double x=X0+0.4+1.2*HS(k),z=Z0+0.4+1.2*HS(k+10),y=terrainH(x,z)-0.05;if(y<dry)continue;const double h=(1.45+0.35*HS(k+20))*fade,R0=(0.14+0.05*HS(k+30))*fade;
        setLush(70,132,44,0.95);vtri(x-rx*0.035,y,z-rz*0.035,x+rx*0.035,y,z+rz*0.035,x,y+h,z);
        const double lh=y+h*0.45;vtri(x,lh,z,x+rz*0.28,lh+0.12,z-rx*0.28,x+rx*0.1,lh+0.18,z+rz*0.1);vtri(x,lh+0.2,z,x-rz*0.26,lh+0.34,z+rx*0.26,x-rx*0.1,lh+0.36,z-rz*0.1);
        const double hx=x+sfx*0.06,hy=y+h,hz=z+sfz*0.06;const int front=(hx-CX)*sfx+(hz-CZ)*sfz<0;
        /* head faces the sun, tipped down a little */
        const double ux=-sfz,uz=sfx,vx2=-sfx*0.25,vy2=0.97,vz2=-sfz*0.25;
        if(front){setLush(250,198,40,1.02);hexFan(hx,hy,hz,ux,0,uz,vx2,vy2,vz2,R0);setLush(108,64,30,0.95);hexFan(hx+sfx*0.03,hy+0.008,hz+sfz*0.03,ux,0,uz,vx2,vy2,vz2,R0*0.48);}
        else{setLush(84,128,46,0.85);hexFan(hx,hy,hz,ux,0,uz,vx2,vy2,vz2,R0*0.85);}
      }
    }else if(ty==T_FOREST){
      for(int k=0;k<2;k++){
        const double x=X0+0.3+1.4*HS(k),z=Z0+0.3+1.4*HS(k+10),y=terrainH(x,z)-0.02;if(y<dry)continue;const double s=(0.55+0.3*HS(k+20))*fade,a0=HS(k+30)*TAU,j=0.85+0.3*HS(k+40);
        setLush(56*j,134*j,50*j,0.9);
        for(int f=0;f<5;f++){const double a=a0+f*1.2566,sa=sin(a),ca=cos(a);vtri(x,y+0.04,z,x+sa*s+ca*0.14*s,y+0.36*s,z+ca*s-sa*0.14*s,x+sa*s*1.15,y+0.12*s,z+ca*s*1.15);}
      }
    }
#undef HS
  }
}
/* ---- water ---- */
static double waveY(double x,double z){return sin(x*1.7+lushT*1.9)*0.5+sin(z*2.3-lushT*1.5+x*0.6)*0.35+sin((x-z)*3.1+lushT*2.7)*0.15;}
static double waveAmp(double x,double z){const double dx=x-CX,dz=z-CZ;return 0.1*clampd((RWAT-3-sqrt(dx*dx+dz*dz))/5,0,1);}
static void waterTri(double ax,double ay,double az,double bx,double by,double bz,double cx,double cy,double cz,double lev){
  const double ux=bx-ax,uy=by-ay,uz=bz-az,vx=cx-ax,vy=cy-ay,vz=cz-az;
  double nx=uy*vz-uz*vy,ny=uz*vx-ux*vz,nzz=ux*vy-uy*vx;double nl=hyp3(nx,ny,nzz);if(nl==0)nl=1;nx/=nl;ny/=nl;nzz/=nl;
  const double mx=(ax+bx+cx)/3,my=(ay+by+cy)/3,mz=(az+bz+cz)/3;
  double ex=mx-CX,ey=my-CY,ez=mz-CZ;double el=hyp3(ex,ey,ez);if(el==0)el=1;ex/=el;ey/=el;ez/=el;
  const double dn=ex*nx+ey*ny+ez*nzz;if(dn>=0)return;
  if(MODE==RTM){const double mx2=(ax+bx+cx)/3,mz2=(az+bz+cz)/3,dep=lev-terrainH(mx2,mz2),dk=clampd(dep/1.1,0,1);
    double r=lerp(44,16,dk),g=lerp(150,80,dk),b=lerp(156,120,dk),a=clampd(0.5+dep*0.4,0.5,0.86);
    if(dep<0.12){const double k=(1-maxd(0,dep)/0.12)*(0.65+0.35*sin(lushT*3+mx2*2.3+mz2*1.7));r=lerp(r,240,k*0.8);g=lerp(g,250,k*0.8);b=lerp(b,250,k*0.8);a=maxd(a,0.85*k);}
    MCR=r;MCG=g;MCB=b;MA=a;MBL=3;MTWO=0;camXf(ax,ay,az,0);camXf(bx,by,bz,5);camXf(cx,cy,cz,10);CV[3]=CV[4]=CV[8]=CV[9]=CV[13]=CV[14]=0;tri3(0);return;}
  const double ry=ey-2*dn*ny,sp=(ex-2*dn*nx)*LX+ry*LY+(ez-2*dn*nzz)*LZ,fr=0.1+0.9*pow(1+dn,4);
  const double t=ry>0?sqrt(mind(1,asin(mind(1,ry))/1.25)):0;
  const double sr=lerp(LFOG[0],LZEN[0],t),sg=lerp(LFOG[1],LZEN[1],t),sb=lerp(LFOG[2],LZEN[2],t);
  const double dep=lev-terrainH(mx,mz),dk=clampd(dep/1.1,0,1);
  double r=lerp(44,16,dk),g=lerp(162,86,dk),b=lerp(164,126,dk);
  r=lerp(r,sr,fr);g=lerp(g,sg,fr);b=lerp(b,sb,fr);
  const double dif=0.84+0.3*maxd(0,nx*LX+ny*LY+nzz*LZ);r*=dif;g*=dif;b*=dif;
  double a=clampd(0.48+dep*0.45,0.48,0.88);
  const double spec=sp>0?pow(sp,10)*0.5+pow(sp,60)*1.4:0;
  if(spec>0.01){r+=spec*255;g+=spec*250;b+=spec*230;a=maxd(a,mind(1,spec));}
  if(dep<0.12){const double k=(1-maxd(0,dep)/0.12)*(0.65+0.35*sin(lushT*3+mx*2.3+mz*1.7));r=lerp(r,240,k*0.8);g=lerp(g,250,k*0.8);b=lerp(b,250,k*0.8);a=maxd(a,0.85*k);}
  MCR=r>255?255:r;MCG=g>255?255:g;MCB=b>255?255:b;MA=a;MBL=3;MTWO=0;
  camXf(ax,ay,az,0);camXf(bx,by,bz,5);camXf(cx,cy,cz,10);CV[3]=CV[4]=CV[8]=CV[9]=CV[13]=CV[14]=0;tri3(0);
}
static void lilyPad(double x,double lev,double z,double R,double q){
  const double am=waveAmp(x,z),y=lev+(am>0?waveY(x,z)*am:0)+0.02,a0=q*TAU;
  setLush(66,150,58,1.02);MTWO=1;
  double px=x+cos(a0+0.5)*R,pz=z+sin(a0+0.5)*R;
  for(int k=1;k<=6;k++){const double a=a0+0.5+k*(TAU-0.5)/6,nx=x+cos(a)*R,nzz=z+sin(a)*R;gtri(x,y,z,px,y,pz,nx,y,nzz);px=nx;pz=nzz;}
  if(q<0.35){setLush(250,190,214,1.05);const double s=0.07,ty=y+0.07;vtri(x-M00*s,y,z-M02*s,x+M00*s,y,z+M02*s,x,ty,z);}
}
static void pondPt(const Pond*p,double r,double a,double*o){const double x=p->x+cos(a)*r,z=p->z+sin(a)*r,am=waveAmp(x,z);o[0]=x;o[1]=p->lev+(am>0?waveY(x,z)*am:0);o[2]=z;}
static void drawWater(void){
  double WX[9],WY[9],WZ[9];
  for(int w=0;w<nWcells;w++){
    const int c=wcells[w],cx=c%N,cz=c/N,i00=cz*NV+cx;const double X0=cx*CELL,Z0=cz*CELL,l00=wv[i00],l10=wv[i00+1],l01=wv[i00+NV],l11=wv[i00+NV+1],lev=(l00+l10+l01+l11)/4;
    const double dx=X0+1-CX,dz=Z0+1-CZ;
    if(dx*dx+dz*dz<RWAT*RWAT){
      for(int j=0;j<3;j++)for(int i=0;i<3;i++){const int o=j*3+i;const double x=X0+i,z=Z0+j,fx=i/2.0,fz=j/2.0,l=lerp(lerp(l00,l10,fx),lerp(l01,l11,fx),fz),am=waveAmp(x,z);WX[o]=x;WZ[o]=z;WY[o]=l+(am>0?waveY(x,z)*am:0);}
      for(int j=0;j<2;j++)for(int i=0;i<2;i++){const int a=j*3+i,b=a+1,cc=a+3,d=a+4;
        if(((cx*2+i+cz*2+j)&1)==0){waterTri(WX[a],WY[a],WZ[a],WX[d],WY[d],WZ[d],WX[b],WY[b],WZ[b],lev);waterTri(WX[a],WY[a],WZ[a],WX[cc],WY[cc],WZ[cc],WX[d],WY[d],WZ[d],lev);}
        else{waterTri(WX[a],WY[a],WZ[a],WX[cc],WY[cc],WZ[cc],WX[b],WY[b],WZ[b],lev);waterTri(WX[b],WY[b],WZ[b],WX[cc],WY[cc],WZ[cc],WX[d],WY[d],WZ[d],lev);}}
    }else{
      const double X1=X0+CELL,Z1=Z0+CELL;
      waterTri(X0,l00,Z0,X1,l11,Z1,X1,l10,Z0,lev);waterTri(X0,l00,Z0,X0,l01,Z1,X1,l11,Z1,lev);
    }
    if(dx*dx+dz*dz<RSC*RSC&&hash2(cx,cz,220)<0.3){const double x=X0+0.4+1.2*hash2(cx,cz,221),z=Z0+0.4+1.2*hash2(cx,cz,222);if(lev-terrainH(x,z)>0.25)lilyPad(x,lev,z,0.2+0.12*hash2(cx,cz,223),hash2(cx,cz,224));}
  }
  for(int pi=0;pi<nPonds;pi++){
    const Pond*p=&ponds[pi];const double dx=p->x-CX,dz=p->z-CZ,d=sqrt(dx*dx+dz*dz);if(d>FAR+p->r)continue;
    const double vx=dx*M00+dz*M02,vy=dx*M10+(p->lev-CY)*M11+dz*M12,vz=dx*M20+(p->lev-CY)*M21+dz*M22,rad=p->r+0.5;
    if(vz<-rad||vx-vz*KX>rad*KXN||-vx-vz*KX>rad*KXN||vy-vz*KY>rad*KYN||-vy-vz*KY>rad*KYN)continue;
    const int S=d<RWAT?14:8,ring=d<RWAT?3:1;
    for(int q=0;q<ring;q++){
      const double r0=p->r*q/ring,r1=p->r*(q+1)/ring;
      for(int s=0;s<S;s++){
        const double a0=(double)s/S*TAU,a1=(double)(s+1)/S*TAU;double A[3],B[3],C[3],D[3];
        pondPt(p,r0,a0,A);pondPt(p,r1,a0,B);pondPt(p,r1,a1,C);pondPt(p,r0,a1,D);
        if(q==0)waterTri(A[0],A[1],A[2],C[0],C[1],C[2],B[0],B[1],B[2],p->lev);
        else{waterTri(A[0],A[1],A[2],C[0],C[1],C[2],B[0],B[1],B[2],p->lev);waterTri(A[0],A[1],A[2],D[0],D[1],D[2],C[0],C[1],C[2],p->lev);}
      }
    }
    if(d<RSC+p->r)for(int k=0;k<5;k++){const double a=hash2((int)(p->x*8),k,230)*TAU,rr2=p->r*0.6*hash2((int)(p->z*8),k,231),x=p->x+cos(a)*rr2,z=p->z+sin(a)*rr2;
      if(p->lev-terrainH(x,z)>0.25)lilyPad(x,p->lev,z,0.2+0.12*hash2(k,(int)(p->x*8),232),hash2(k,(int)(p->z*8),233));}
  }
}
static double waterLevelAt(double x,double z){
  for(int i=0;i<nPonds;i++)if(hyp2(x-ponds[i].x,z-ponds[i].z)<ponds[i].r)return ponds[i].lev;
  const int cx=(int)floor(x/CELL),cz=(int)floor(z/CELL);if(cx<0||cz<0||cx>=N||cz>=N)return -1e9;
  const int i=cz*NV+cx;if(wv[i]<-1e8||wv[i+1]<-1e8||wv[i+NV]<-1e8||wv[i+NV+1]<-1e8||ctype[cz*N+cx]==T_TRENCH)return -1e9;
  const double fx=x/CELL-cx,fz=z/CELL-cz;return lerp(lerp(wv[i],wv[i+1],fx),lerp(wv[i+NV],wv[i+NV+1],fx),fz);
}
static void lushUnderwater(void){
  if(CY>=waterLevelAt(CX,CZ)+0.06)return;
  for(int i=0;i<W*H;i++){const uint32_t p=pix[i];pix[i]=PACK(((p>>16)&255)*0.35+10,((p>>8)&255)*0.45+58,(p&255)*0.5+70);}
}
/* polygon lens flare when the sun is on screen and not blocked */
static const double FLARE[5][5]={{0.32,0.05,58,48,26},{0.62,0.09,22,36,48},{1.0,0.035,48,30,56},{1.38,0.13,16,32,22},{1.8,0.06,40,40,20}};
static void drawFlare(void){
  const double sx=LX*M00+LZ*M02,sy=LX*M10+LY*M11+LZ*M12,sz=LX*M20+LY*M21+LZ*M22;if(sz<0.2)return;
  const double px=HW+sx/sz*FOC,py=HH-sy/sz*FOC;const int ix=(int)floor(px),iy=(int)floor(py);
  if(ix<0||iy<0||ix>=W||iy>=H||zb[iy*W+ix]!=0)return;
  const double vx=HW-px,vy=HH-py,k=0.6*clampd(1.3-hyp2(vx,vy)/hyp2(HW,HH),0,1);
  for(int fi=0;fi<5;fi++){
    const double*f=FLARE[fi];const double cx=px+vx*f[0],cy=py+vy*f[0],R=f[1]*H,ar=f[2]*k,ag=f[3]*k,ab=f[4]*k;
    const int y0=(int)maxd(0,floor(cy-R)),y1=(int)mind(H-1,ceil(cy+R)),x0=(int)maxd(0,floor(cx-R)),x1=(int)mind(W-1,ceil(cx+R));
    for(int y=y0;y<=y1;y++){const double dy=fabs(y+0.5-cy);for(int x=x0;x<=x1;x++){const double dx=fabs(x+0.5-cx);if(maxd(dx*0.866+dy*0.5,dy)>R)continue;
      const int i=y*W+x;const uint32_t p=pix[i];int r=(int)(((p>>16)&255)+ar),g=(int)(((p>>8)&255)+ag),b=(int)((p&255)+ab);if(r>255)r=255;if(g>255)g=255;if(b>255)b=255;pix[i]=PACK(r,g,b);}}
  }
}

/* =====================================================================
 *  RAYTRACE renderer (mode 6): hybrid path tracer over the LUSH world.
 *  Primary visibility comes from the rasterizer, which in this mode draws the
 *  LUSH scene (detailed ground, grass, flowers, wheat, reeds, round trees,
 *  water) into a G-buffer (flat colour, world normal, depth, flags) instead
 *  of shaded pixels; water goes into its own layer. Every lit pixel then
 *  traces, against SAH-built BVHs of the static world (terrain, trenches,
 *  every static object, the round trees) plus spheres for drones and the
 *  player: one soft sun shadow ray and one cosine-weighted bounce ray, whose
 *  hit uses a per-triangle cached sun term (the open sky's average on a miss).
 *  A pixel with good reprojected history is only re-traced every 4th frame.
 *  Water traces a mirror ray and a sun glint every frame. The light is
 *  accumulated over frames with reprojection, smoothed by an edge-aware
 *  5x5 / 3x3 filter, multiplied back onto the LUSH colours, tone mapped,
 *  fogged and composited under the water. Work is spread over all CPU cores.
 * ===================================================================== */
typedef struct{float a[3],e1[3],e2[3],n[3],c[3],sv,em;}RTri;   /* vertex a, edges, unit normal, albedo 0..1, cached sun light (-1 = not yet) */
typedef struct{float lo[3],hi[3];int l,cnt;}BNode;      /* cnt>0: leaf of tris l..l+cnt-1; else children l,l+1 */
typedef struct{RTri*t;int nt,cap;BNode*nd;int nn;int*idx;float*cen;}BVH;
static BVH bvS,bvT,bvK;   /* bvK: Chambord, built once */
static int rtWasCh=0;                                      /* statics, terrain (refitted when craters dig) */
static int rtStaticsBuilt=-1;
/* ---- CHAMBORD surface detail (RAYTRACE only, and only in Chambord) --------------------------------------
 *  Every static triangle of the chateau carries a material, and the tracer rebuilds its fine relief per pixel:
 *  ashlar joints, slate courses, the slate inlays of the chimneys, parquet, hexagonal floor tiles, the coffers of
 *  the vaults, carved lozenges, cobbles, gravel, lawn. Each material is a height field over the surface. Its slope
 *  bends the normal the sun sees, a short march through it toward the sun casts the relief's own shadows, its
 *  hollows get an occlusion term, and the polished ones (parquet, marble, gilt, wet stone) get a mirror ray traced
 *  through the scene off the bumped normal. Sun visibility is traced and accumulated per pixel on its own, so the
 *  denoiser never smears the relief. */
enum{KM_NONE,KM_TUF,KM_SLATE,KM_INLAY,KM_PARQ,KM_TILE,KM_COFFER,KM_CARVE,KM_GILT,KM_COBBLE,KM_MARBLE,KM_GRAVEL,KM_LAWN,KM_WSTONE,KM_WEAVE,KM_BARK,KM_STEEL,KM_IRON,KM_GRANITE,KM_PAINT,KM_PANEL,KM_COUNT};
/* per material: gloss, metal, relief march step (m), occlusion per metre of hollow */
static const float KMG[KM_COUNT]={0,0,0.10f,0.03f,0.30f,0.12f,0,0,0.9f,0,0.55f,0,0,0.16f,0,0,0.55f,0.3f,0.5f,0.2f,0.22f};
static const float KMM[KM_COUNT]={0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,1,0,0,0};
static const float KMS[KM_COUNT]={0,0.012f,0.008f,0.008f,0.003f,0.005f,0.06f,0.014f,0.002f,0.014f,0.002f,0.004f,0.012f,0.012f,0.002f,0.02f,0.001f,0.002f,0.001f,0.003f,0.001f};
static const float KMF[KM_COUNT]={0,0.08f,0.05f,0.12f,0.03f,0.04f,0.15f,0.06f,0.03f,0.1f,0.04f,0.03f,0.05f,0.08f,0.02f,0.16f,0.004f,0.014f,0.004f,0.03f,0.005f};
static const float KMA[KM_COUNT]={0,11,26,16,40,30,2.4f,8,0,8,30,40,9,11,60,5,5,200,0,40,10};
static float*rtDn=NULL,*rtDa=NULL,*rtDc=NULL,*rtDm=NULL,*rtSv=NULL,*rtSvp=NULL,*rtSpec=NULL,*rtRf=NULL;  /* rtSpec: sun glint, rtRf: traced mirror (-1: take the neighbours') */
static inline double kss(double a,double b,double x){double t=(x-a)/(b-a);t=t<0?0:t>1?1:t;return t*t*(3-2*t);}
/* features smaller than about two pixels fade out instead of shimmering */
static inline double kfade(double size,double fp){return clampd(1.6-fp*2.2/size,0,1);}
typedef struct{double h,a[3];}KS;  /* height along the normal (m, the top face is ~0) and albedo multiplier */
static void kTint(KS*s,double k,double w){s->a[0]=k*(1+w);s->a[1]=k*(1+w*0.2);s->a[2]=k*(1-w*1.4);}
static void kMix(KS*s,double r,double g,double b,double t){s->a[0]+=(r-s->a[0])*t;s->a[1]+=(g-s->a[1])*t;s->a[2]+=(b-s->a[2])*t;}
/* tuffeau ashlar: staggered courses, sunk mortar joints, a little cushion and pitting on every block */
static void kAshlar(KS*s,double u,double v,double fp,double ch,double bl,double dep,int ho){
  const double rw=floor(v/ch);const int row=(int)rw;const double uu=u+hash2(row,7,901)*bl,cf=floor(uu/bl);const int col=(int)cf;
  const double fu=uu/bl-cf,fv=v/ch-rw,e=fmin(fmin(fu,1-fu)*bl,fmin(fv,1-fv)*ch),f=kfade(0.04,fp),g=kss(0.004,0.024,e);
  const double t=hash2(col,row,902),t2=hash2(col,row,903);
  s->h=-dep*(1-g)*f+0.004*(sin(fu*M_PI)*sin(fv*M_PI)-1)*f+0.003*(vnoise(u*13,v*13,904,0)-0.5)*kfade(0.08,fp);
  if(ho)return;
  kTint(s,1+(0.16*(t-0.5)+0.08*(vnoise(u*2.7,v*2.7,905,0)-0.5))*kfade(0.4,fp),(t2-0.5)*0.07*kfade(0.4,fp));
  kMix(s,1.05,1.03,0.97,(1-g)*f*0.8);
}
static KS kSample(int m,double u,double v,double fp,int ho){ /* ho: height only, skip the albedo */
  KS s={0,{1,1,1}};
  switch(m){
  case KM_TUF:kAshlar(&s,u,v,fp,0.52,1.06,0.018,ho);break;
  case KM_WSTONE:kAshlar(&s,u,v,fp,0.46,0.9,0.02,ho);{const double wet=kss(0.6,-0.9,v);if(!ho)kMix(&s,0.62,0.7,0.6,wet*0.8);}break;
  case KM_INLAY:{ /* chimney and lantern faces: smooth stone with lozenges and roundels of slate let into it */
    kAshlar(&s,u,v,fp,0.7,1.4,0.01,ho);
    const double cs=0.9,fu=u/cs,fv=v/cs;const int cu=(int)floor(fu),cv=(int)floor(fv);const double du=(fu-cu-0.5)*cs,dv=(fv-cv-0.5)*cs;
    const double d=((cu+cv)&1)?fabs(du)+fabs(dv)-0.27:hyp2(du,dv)-0.16,in=kss(0.009,-0.009,d)*kfade(0.12,fp);
    s.h-=0.008*in;if(!ho)kMix(&s,0.3,0.34,0.44,in);}break;
  case KM_SLATE:{ /* overlapping courses: each slate stands proud at its lower edge, with gaps between neighbours */
    const double rh=0.17,tw=0.25,rw=floor(v/rh);const int row=(int)rw;const double uu=u+((row&1)?tw*0.5:0)+hash2(row,3,911)*0.05,cf=floor(uu/tw);const int col=(int)cf;
    const double fu=uu/tw-cf,fv=v/rh-rw,f=kfade(0.05,fp),gap=kss(0.0,0.06,fmin(fu,1-fu));
    s.h=(0.01*(1-fv)-0.01-0.004*(1-gap))*f;
    const double t=hash2(col,row,912),t2=hash2(col,row,913),k=kfade(0.25,fp);if(!ho)kTint(&s,1+0.36*(t-0.5)*k,(t2-0.5)*0.16*k);}break;
  case KM_PARQ:{ /* oak boards, staggered, with grain and growth rings */
    const double pw=0.13,pl=1.2,rw=floor(v/pw);const int row=(int)rw;const double uu=u+hash2(row,1,921)*pl,cf=floor(uu/pl);const int col=(int)cf;
    const double fu=uu/pl-cf,fv=v/pw-rw,f=kfade(0.03,fp),e=fmin(fmin(fu,1-fu)*pl,fmin(fv,1-fv)*pw),g=kss(0.0,0.006,e);
    const double t=hash2(col,row,922),gr=vnoise(uu*2.2+t*9,v*60,923,0),ring=0.5+0.5*sin((uu*2.6+gr*3+t*20)*3.2);
    s.h=(-0.003*(1-g)+0.0008*(gr-0.5))*f;
    if(!ho)kTint(&s,(0.8+0.4*t)*(0.9+0.16*ring*kfade(0.02,fp)),0.03);if(!ho)kMix(&s,0.5,0.42,0.36,(1-g)*f);}break;
  case KM_TILE:{ /* hexagonal terracotta tomettes */
    const double R=0.12,w=1.7320508*R,hh=3*R;
    const double ia=floor(u/w+0.5),ja=floor(v/hh+0.5),ib=floor((u-w/2)/w+0.5),jb=floor((v-1.5*R)/hh+0.5);
    const double ax=u-ia*w,ay=v-ja*hh,bx=u-w/2-ib*w,by=v-1.5*R-jb*hh;double x,y;int id;
    if(ax*ax+ay*ay<bx*bx+by*by){x=ax;y=ay;id=(int)ia*7919+(int)ja;}else{x=bx;y=by;id=(int)ib*7919+(int)jb+104729;}
    const double e=R*0.866-fmax(fabs(x),0.5*fabs(x)+0.866*fabs(y)),f=kfade(0.04,fp),g=kss(0.0,0.01,e);
    const double t=hash2(id,1,931),t2=hash2(id,2,931);
    s.h=(-0.005*(1-g)+0.002*(vnoise(u*9,v*9,932,0)-0.5)-0.002*kss(0.03,0,e))*f;
    if(!ho)kTint(&s,1+0.3*(t-0.5)*kfade(0.2,fp),(t2-0.5)*0.12);if(!ho)kMix(&s,0.92,0.88,0.8,(1-g)*f);}break;
  case KM_COFFER:{ /* coffered vault: stepped mouldings down into each coffer, a gilt F, salamander or rosette in it */
    const double cs=1.45,fu=u/cs,fv=v/cs;const int cu=(int)floor(fu),cv=(int)floor(fv);const double du=(fu-cu-0.5)*cs,dv=(fv-cv-0.5)*cs;
    const double e=cs*0.5-fmax(fabs(du),fabs(dv)),f=kfade(0.15,fp);
    double h=-0.06*kss(0.07,0.10,e)-0.06*kss(0.16,0.19,e)-0.07*kss(0.25,0.28,e);
    const double rr=hyp2(du,dv);double mo=0;const int k=((cu*3+cv)%3+3)%3;
    if(k==0)mo=kss(0.27,0.23,rr)*(0.6+0.4*cos(atan2(dv,du)*8))*kss(0.0,0.05,rr);             /* rosette */
    else if(k==1)mo=kss(0.05,0.025,fabs(dv-0.1*sin(du*11)))*kss(0.33,0.28,fabs(du));       /* the salamander */
    else{const double b1=fmax(fabs(du+0.08)-0.035,fabs(dv)-0.2),b2=fmax(fabs(du-0.02)-0.1,fabs(dv-0.17)-0.035),b3=fmax(fabs(du-0.0)-0.08,fabs(dv-0.02)-0.03);
      mo=kss(0.012,-0.006,fmin(b1,fmin(b2,b3)));}                                          /* the king's F */
    h+=0.07*mo;s.h=h*f;
    const double rib=kss(0.05,0.02,e)*f;if(!ho)kTint(&s,1+0.06*(vnoise(u*3,v*3,941,0)-0.5),0);if(!ho)kMix(&s,1.35,1.08,0.5,mo*f*0.9);if(!ho)kMix(&s,1.12,1.06,0.9,rib*0.5);}break;
  case KM_CARVE:{ /* carved pilasters and bands: lozenge frames with studs */
    const double cs=0.5,fu=u/cs,fv=v/cs;const int cu=(int)floor(fu),cv=(int)floor(fv);const double du=(fu-cu-0.5)*cs,dv=(fv-cv-0.5)*cs,d=fabs(du)+fabs(dv);
    const double f=kfade(0.06,fp),ring=kss(0.22,0.195,d)*kss(0.13,0.155,d),stud=kss(0.07,0.045,hyp2(du,dv));
    s.h=(0.02*ring+0.025*stud-0.02)*f+0.002*(vnoise(u*15,v*15,951,0)-0.5)*kfade(0.06,fp);if(!ho)kTint(&s,1+0.05*(hash2(cu,cv,952)-0.5),0.02);}break;
  case KM_GILT:s.h=0.0018*(vnoise(u*38,v*38,961,0)-0.5)*kfade(0.03,fp);break;
  case KM_COBBLE:{ /* rounded setts: nearest of a jittered grid, sand in the gaps */
    const double cs=0.26;const int ix=(int)floor(u/cs),iy=(int)floor(v/cs);double f1=9,f2=9;int id=0;
    for(int dy=-1;dy<=1;dy++)for(int dx=-1;dx<=1;dx++){const int gx=ix+dx,gy=iy+dy;const double cx=(gx+0.2+0.6*hash2(gx,gy,971))*cs,cy=(gy+0.2+0.6*hash2(gx,gy,972))*cs,d=hyp2(u-cx,v-cy);
      if(d<f1){f2=f1;f1=d;id=gx*7919+gy;}else if(d<f2)f2=d;}
    const double f=kfade(0.1,fp),g=kss(0.0,0.04,f2-f1);
    s.h=(0.03*sqrt(fmax(0,1-(f1/(cs*0.8))*(f1/(cs*0.8))))*g-0.03)*f;
    const double t=hash2(id,5,973),t2=hash2(id,6,973);if(!ho)kTint(&s,1+0.36*(t-0.5)*kfade(0.25,fp),(t2-0.5)*0.12);if(!ho)kMix(&s,0.86,0.8,0.66,(1-g)*f);}break;
  case KM_MARBLE:{
    const double n=vnoise(u*0.8,v*0.8,981,0)*3.2+u*0.6+v*0.35,vein=pow(1-fabs(sin(n*3.1)),12),f=kfade(0.04,fp);
    const double e=fmin(fabs(u/1.5-floor(u/1.5+0.5)),fabs(v/1.5-floor(v/1.5+0.5)))*1.5;
    s.h=-0.003*kss(0.006,0.0,e)*f;if(!ho)kTint(&s,1-0.3*vein*f+0.05*(vnoise(u*2,v*2,982,0)-0.5),0.02);}break;
  case KM_GRAVEL:{const double f=kfade(0.03,fp);s.h=(0.005*(vnoise(u*28,v*28,991,0)-1)+0.003*(hash2((int)floor(u/0.03),(int)floor(v/0.03),992)-1))*f;
    if(!ho)kTint(&s,1+0.32*(hash2((int)floor(u/0.035),(int)floor(v/0.035),993)-0.5)*f,0.04*(vnoise(u*3,v*3,994,0)-0.5));}break;
  case KM_LAWN:{const double f=kfade(0.05,fp);s.h=(0.02*(vnoise(u*9,v*9,1001,0)-1)+0.012*(vnoise(u*31,v*27,1002,0)-0.5))*f;
    if(!ho)kTint(&s,1+0.3*(vnoise(u*1.7,v*1.7,1003,0)-0.5)+0.22*(vnoise(u*24,v*24,1004,0)-0.5)*f,0.1*(vnoise(u*0.6,v*0.6,1005,0)-0.5));}break;
  case KM_BARK:{ /* giant-tree bark (the Tallwood): deep wandering furrows between corky plates */
    const double f=kfade(0.08,fp),w=u*1.7+1.3*(vnoise(u*0.6,v*0.12,1021,0)-0.5),ridge=fabs(sin(w*M_PI)),pl=vnoise(u*2.5,v*0.7,1022,0);
    s.h=(-0.07*(1-pow(ridge,0.5))+0.018*(pl-0.5)+0.006*(vnoise(u*9,v*4,1023,0)-0.5))*f;
    if(!ho){kTint(&s,0.92+0.22*(pl-0.5)+0.1*ridge*f,0.04);kMix(&s,0.5,0.4,0.34,(1-ridge)*(1-ridge)*f*0.8);}}break;
  case KM_WEAVE:{ /* tapestry: millefleur ground of tiny flowers, wool weave */
    const double f=kfade(0.02,fp),cs=0.22,fu=u/cs,fv=v/cs;const int cu=(int)floor(fu),cv=(int)floor(fv);
    const double du=(fu-cu-0.5-0.3*(hash2(cu,cv,1011)-0.5))*cs,dv=(fv-cv-0.5-0.3*(hash2(cu,cv,1012)-0.5))*cs,fl=kss(0.045,0.03,hyp2(du,dv))*kfade(0.08,fp);
    s.h=0.0015*(sin(u*180)*sin(v*180)-1)*f-0.003;if(!ho)kTint(&s,1+0.18*(vnoise(u*4,v*4,1013,0)-0.5),0.05);
    const int c=(int)(hash2(cu,cv,1014)*4);static const double FC[4][3]={{1.9,1.5,0.7},{1.8,0.8,0.7},{1.6,1.6,1.7},{0.9,1.2,1.9}};if(!ho)kMix(&s,FC[c][0],FC[c][1],FC[c][2],fl);}break;
  case KM_STEEL:{const double f=kfade(0.003,fp);s.h=0.00003*(vnoise(u*600,v*40,1021,0)-0.5)*f;if(!ho)kTint(&s,1+0.06*(vnoise(u*400,v*30,1022,0)-0.5)*f,0);}break;
  case KM_IRON:{ /* hand-scraped cast iron: flakes in a basket weave, the bearing spots between them stand proud */
    const double cs=0.014,fu=u/cs,fv=v/cs;const int cu=(int)floor(fu),cv=(int)floor(fv);const double du=fu-cu-0.5,dv=fv-cv-0.5,f=kfade(0.012,fp);
    const double a=((cu+cv)&1)?du:dv,b2=((cu+cv)&1)?dv:du,fl=kss(0.45,0.25,fabs(a))*kss(0.5,0.1,fabs(b2)+0.15*sin(a*9));
    s.h=-0.00004*fl*f+0.00002*(vnoise(u*90,v*90,1031,0)-0.5)*kfade(0.02,fp);
    if(!ho)kTint(&s,1+(0.2*fl-0.06)*f+0.06*(vnoise(u*6,v*6,1032,0)-0.5),-0.03);}break;
  case KM_GRANITE:{ /* black granite, lapped flat: grains of feldspar and mica in a dark ground */
    const double f=kfade(0.004,fp),g=vnoise(u*260,v*260,1041,0),g2=vnoise(u*70,v*70,1042,0);
    if(!ho)kTint(&s,1+(kss(0.62,0.75,g)*1.6-kss(0.4,0.2,g2)*0.3)*f+0.08*(vnoise(u*3,v*3,1043,0)-0.5),0.02);}break;
  case KM_PAINT:{ /* hammertone machine paint */
    const double cs=0.03;const int ix=(int)floor(u/cs),iy=(int)floor(v/cs);double f1=9;
    for(int dy=-1;dy<=1;dy++)for(int dx=-1;dx<=1;dx++){const int gx=ix+dx,gy=iy+dy;const double cx=(gx+hash2(gx,gy,1051))*cs,cy=(gy+hash2(gx,gy,1052))*cs,d=hyp2(u-cx,v-cy);if(d<f1)f1=d;}
    const double f=kfade(0.02,fp);s.h=-0.0006*kss(cs*0.75,0,f1)*f;if(!ho)kTint(&s,1+0.12*(kss(0,cs*0.6,f1)-0.5)*f,0);}break;
  case KM_PANEL:{ /* brushed aluminium front panels, a joint every 8 HP */
    const double f=kfade(0.003,fp),e=fabs(u/0.04064-floor(u/0.04064+0.5))*0.04064;
    s.h=0.00002*(vnoise(u*30,v*900,1061,0)-0.5)*f-0.0004*kss(0.0006,0,e)*kfade(0.004,fp);if(!ho)kTint(&s,1+0.07*(vnoise(u*20,v*700,1062,0)-0.5)*f,0);}break;
  }
  return s;
}
/* the tangent frame on a face (u along it, v up it), detail normal, albedo, hollow occlusion and relief shadow toward the sun */
static void kDetail(int m,const double*p,const float*n,double fp,float*dn,float*da,float*cav,float*ms){
  double t[3],b[3];
  if(fabsf(n[1])>0.95f){t[0]=1;t[1]=0;t[2]=0;b[0]=0;b[1]=0;b[2]=1;}
  else{const double l=hyp2(n[0],n[2]);t[0]=n[2]/l;t[1]=0;t[2]=-n[0]/l;b[0]=n[1]*t[2]-n[2]*t[1];b[1]=n[2]*t[0]-n[0]*t[2];b[2]=n[0]*t[1]-n[1]*t[0];if(b[1]<0){b[0]=-b[0];b[1]=-b[1];b[2]=-b[2];}}
  double u=p[0]*t[0]+p[2]*t[2],v=p[0]*b[0]+p[1]*b[1]+p[2]*b[2];
  if(m==KM_COFFER&&fabsf(n[1])<0.95f){const int az=fabs(t[2])>fabs(t[0]);u=az?p[2]:p[0];v=atan2(az?p[0]:p[2],p[1]-15.5)*4.6;} /* barrel vaults: unroll the arc */
  const KS c=kSample(m,u,v,fp,0);
  da[0]=(float)c.a[0];da[1]=(float)c.a[1];da[2]=(float)c.a[2];
  *cav=(float)clampd(1+c.h*KMA[m],0.3,1);
  *ms=1;
  if(fp*2.2>=1.6*KMF[m]){dn[0]=n[0];dn[1]=n[1];dn[2]=n[2];return;} /* far away every relief has faded: flat */
  const double e=fmax(0.003,fp*0.6);
  const KS su=kSample(m,u+e,v,fp,1),sv=kSample(m,u,v+e,fp,1);
  const double gu=(su.h-c.h)/e,gv=(sv.h-c.h)/e;
  double q[3]={n[0]-gu*t[0]-gv*b[0],n[1]-gu*t[1]-gv*b[1],n[2]-gu*t[2]-gv*b[2]};const double ql=1/hyp3(q[0],q[1],q[2]);
  dn[0]=(float)(q[0]*ql);dn[1]=(float)(q[1]*ql);dn[2]=(float)(q[2]*ql);
  const double ln=LX*n[0]+LY*n[1]+LZ*n[2];if(ln<=0.03||KMA[m]==0)return;
  const double lu=LX*t[0]+LZ*t[2],lv=LX*b[0]+LY*b[1]+LZ*b[2],hs=fmax(0.2,hyp2(lu,lv)),st=KMS[m]/hs;double occ=0;
  for(int k=1;k<=5;k++){const double s=st*k;const KS o=kSample(m,u+lu*s,v+lv*s,fp,1);occ=fmax(occ,o.h-(c.h+ln*s));}
  *ms=(float)(1-kss(0,0.002+KMS[m]*0.15,occ));
}
static void bvClear(BVH*b){b->nt=0;}
static RTri*bvAdd(BVH*b){if(b->nt==b->cap){b->cap=b->cap?b->cap*2:4096;b->t=realloc(b->t,sizeof(RTri)*b->cap);}return &b->t[b->nt++];}
static void rtTriSet(RTri*r,double ax,double ay,double az,double bx,double by,double bz,double cx,double cy,double cz,double cr,double cg,double cb){
  r->a[0]=(float)ax;r->a[1]=(float)ay;r->a[2]=(float)az;r->e1[0]=(float)(bx-ax);r->e1[1]=(float)(by-ay);r->e1[2]=(float)(bz-az);r->e2[0]=(float)(cx-ax);r->e2[1]=(float)(cy-ay);r->e2[2]=(float)(cz-az);
  const double nx=(double)r->e1[1]*r->e2[2]-(double)r->e1[2]*r->e2[1],ny=(double)r->e1[2]*r->e2[0]-(double)r->e1[0]*r->e2[2],nz=(double)r->e1[0]*r->e2[1]-(double)r->e1[1]*r->e2[0];
  double l=hyp3(nx,ny,nz);if(l==0)l=1;r->n[0]=(float)(nx/l);r->n[1]=(float)(ny/l);r->n[2]=(float)(nz/l);r->c[0]=(float)cr;r->c[1]=(float)cg;r->c[2]=(float)cb;r->sv=-1;r->em=0;}
static void triBox(const RTri*t,float*lo,float*hi){for(int k=0;k<3;k++){const float a=t->a[k],b=a+t->e1[k],c=a+t->e2[k];lo[k]=fminf(a,fminf(b,c));hi[k]=fmaxf(a,fmaxf(b,c));}}
static void nodeBounds(BVH*b,BNode*n,int s,int e){for(int k=0;k<3;k++){n->lo[k]=1e30f;n->hi[k]=-1e30f;}
  for(int i=s;i<e;i++){float lo[3],hi[3];triBox(&b->t[b->idx[i]],lo,hi);for(int k=0;k<3;k++){if(lo[k]<n->lo[k])n->lo[k]=lo[k];if(hi[k]>n->hi[k])n->hi[k]=hi[k];}}}
static const float*sortCen;static int sortAx;
static int cenCmp(const void*A,const void*B){const float a=sortCen[*(const int*)A*3+sortAx],b=sortCen[*(const int*)B*3+sortAx];return a<b?-1:a>b;}
static float boxArea(const float*lo,const float*hi){const float x=hi[0]-lo[0],y=hi[1]-lo[1],z=hi[2]-lo[2];return x*y+y*z+z*x;}
/* binned surface-area-heuristic split: far fewer box and triangle tests per ray than a median split */
#define BV_BINS 16
static void bvSplit(BVH*b,int ni,int s,int e){
  BNode*n=&b->nd[ni];nodeBounds(b,n,s,e);
  const int cnt=e-s;if(cnt<=2){n->l=s;n->cnt=cnt;return;}
  float clo[3]={1e30f,1e30f,1e30f},chi[3]={-1e30f,-1e30f,-1e30f};
  for(int i=s;i<e;i++)for(int k=0;k<3;k++){const float c=b->cen[b->idx[i]*3+k];if(c<clo[k])clo[k]=c;if(c>chi[k])chi[k]=c;}
  float best=1e30f;int bax=-1,bk=0;
  for(int ax=0;ax<3;ax++){
    const float ext=chi[ax]-clo[ax];if(ext<1e-6f)continue;
    int bc[BV_BINS]={0};float blo[BV_BINS][3],bhi[BV_BINS][3];
    for(int q=0;q<BV_BINS;q++)for(int k=0;k<3;k++){blo[q][k]=1e30f;bhi[q][k]=-1e30f;}
    const float sc=BV_BINS/ext*0.9999f;
    for(int i=s;i<e;i++){const int t=b->idx[i];int q=(int)((b->cen[t*3+ax]-clo[ax])*sc);if(q<0)q=0;if(q>=BV_BINS)q=BV_BINS-1;bc[q]++;
      float lo[3],hi[3];triBox(&b->t[t],lo,hi);for(int k=0;k<3;k++){if(lo[k]<blo[q][k])blo[q][k]=lo[k];if(hi[k]>bhi[q][k])bhi[q][k]=hi[k];}}
    float ra[BV_BINS];int rn[BV_BINS];float lo[3]={1e30f,1e30f,1e30f},hi[3]={-1e30f,-1e30f,-1e30f};int m=0;
    for(int q=BV_BINS-1;q>0;q--){m+=bc[q];for(int k=0;k<3;k++){if(blo[q][k]<lo[k])lo[k]=blo[q][k];if(bhi[q][k]>hi[k])hi[k]=bhi[q][k];}rn[q]=m;ra[q]=m?boxArea(lo,hi):0;}
    for(int k=0;k<3;k++){lo[k]=1e30f;hi[k]=-1e30f;}m=0;
    for(int q=0;q<BV_BINS-1;q++){m+=bc[q];for(int k=0;k<3;k++){if(blo[q][k]<lo[k])lo[k]=blo[q][k];if(bhi[q][k]>hi[k])hi[k]=bhi[q][k];}
      if(m&&rn[q+1]){const float c=boxArea(lo,hi)*m+ra[q+1]*rn[q+1];if(c<best){best=c;bax=ax;bk=q+1;}}}
  }
  if(bax<0||(cnt<=6&&best>=boxArea(n->lo,n->hi)*cnt)){
    if(cnt<=6){n->l=s;n->cnt=cnt;return;}
    bax=0;for(int k=1;k<3;k++)if(chi[k]-clo[k]>chi[bax]-clo[bax])bax=k;
    sortCen=b->cen;sortAx=bax;qsort(b->idx+s,(size_t)cnt,sizeof(int),cenCmp);bk=-1;
  }
  int m=(s+e)/2;
  if(bk>=0){const float sc=BV_BINS/(chi[bax]-clo[bax])*0.9999f;int i=s,j=e-1;
    while(i<=j){const int t=b->idx[i];int q=(int)((b->cen[t*3+bax]-clo[bax])*sc);if(q>=BV_BINS)q=BV_BINS-1;if(q<bk)i++;else{b->idx[i]=b->idx[j];b->idx[j]=t;j--;}}
    m=i;if(m<=s||m>=e)m=(s+e)/2;}
  const int c=b->nn;b->nn+=2;n->l=c;n->cnt=0;
  bvSplit(b,c,s,m);bvSplit(b,c+1,m,e);
}
static void bvBuild(BVH*b){
  const int n=b->nt;free(b->nd);free(b->idx);free(b->cen);
  b->nd=malloc(sizeof(BNode)*(size_t)(2*n+2));b->idx=malloc(sizeof(int)*(size_t)(n+1));b->cen=malloc(sizeof(float)*3*(size_t)(n+1));
  for(int i=0;i<n;i++){const RTri*t=&b->t[i];b->idx[i]=i;for(int k=0;k<3;k++)b->cen[i*3+k]=t->a[k]+(t->e1[k]+t->e2[k])/3;}
  b->nn=1;if(n<=0){b->nd[0]=(BNode){{0,0,0},{0,0,0},0,0};return;}
  bvSplit(b,0,0,n);
  RTri*o=malloc(sizeof(RTri)*(size_t)n);for(int i=0;i<n;i++)o[i]=b->t[b->idx[i]];free(b->t);b->t=o;b->cap=n; /* leaves now index tris directly */
}
static void bvRefit(BVH*b){ /* children always sit after their parent: walk backwards */
  for(int i=b->nn-1;i>=0;i--){BNode*n=&b->nd[i];
    if(n->cnt){for(int k=0;k<3;k++){n->lo[k]=1e30f;n->hi[k]=-1e30f;}for(int j=n->l;j<n->l+n->cnt;j++){float lo[3],hi[3];triBox(&b->t[j],lo,hi);for(int k=0;k<3;k++){if(lo[k]<n->lo[k])n->lo[k]=lo[k];if(hi[k]>n->hi[k])n->hi[k]=hi[k];}}}
    else{const BNode*a=&b->nd[n->l],*c=&b->nd[n->l+1];for(int k=0;k<3;k++){n->lo[k]=fminf(a->lo[k],c->lo[k]);n->hi[k]=fmaxf(a->hi[k],c->hi[k]);}}}
}
/* terrain + trench triangles, always the same count and order so craters only refit */
static void rtWallTris(BVH*b,int nx,int nzc,double ax,double az,double bx,double bz,double ta,double tb,double f,const double*col){
  if(nx>=0&&nzc>=0&&nx<N&&nzc<N){const int n=nzc*N+nx;if(ctype[n]==T_TRENCH){ta=tb=floorH[n];}}
  if(ta<f)ta=f;
  if(tb<f)tb=f;
  rtTriSet(bvAdd(b),ax,f,az,ax,ta,az,bx,f,bz,col[0],col[1],col[2]);rtTriSet(bvAdd(b),ax,ta,az,bx,tb,bz,bx,f,bz,col[0],col[1],col[2]);
}
static void rtTerrainTris(BVH*b){
  bvClear(b);double pl[3],du[3];for(int k=0;k<3;k++){pl[k]=LUSHC[TX_PLANK][k]/255;du[k]=LUSHC[TX_DUCK][k]/255;}
  for(int cz=0;cz<N;cz++)for(int cx=0;cx<N;cx++){
    const int c=cz*N+cx,i=cz*NV+cx;const double X0=cx*CELL,X1=X0+CELL,Z0=cz*CELL,Z1=Z0+CELL;
    if(ctype[c]==T_TRENCH){const double f=floorH[c];
      rtTriSet(bvAdd(b),X0,f,Z0,X0,f,Z1,X1,f,Z1,du[0],du[1],du[2]);rtTriSet(bvAdd(b),X0,f,Z0,X1,f,Z1,X1,f,Z0,du[0],du[1],du[2]);
      rtWallTris(b,cx-1,cz,X0,Z0,X0,Z1,hgt[i],hgt[i+NV],f,pl);rtWallTris(b,cx+1,cz,X1,Z0,X1,Z1,hgt[i+1],hgt[i+NV+1],f,pl);
      rtWallTris(b,cx,cz-1,X0,Z0,X1,Z0,hgt[i],hgt[i+1],f,pl);rtWallTris(b,cx,cz+1,X0,Z1,X1,Z1,hgt[i+NV],hgt[i+NV+1],f,pl);continue;}
    const double h00=hgt[i],h10=hgt[i+1],h01=hgt[i+NV],h11=hgt[i+NV+1];const double*L=LTER[ctype[c]],q=lnz[c],tn=ctint[c]/255.0;
    const double r=(L[0]+(L[3]-L[0])*q)*tn,g=(L[1]+(L[4]-L[1])*q)*tn,bl=(L[2]+(L[5]-L[2])*q)*tn;
    if(((cx+cz)&1)==0){rtTriSet(bvAdd(b),X0,h00,Z0,X1,h11,Z1,X1,h10,Z0,r,g,bl);rtTriSet(bvAdd(b),X0,h00,Z0,X0,h01,Z1,X1,h11,Z1,r,g,bl);}
    else{rtTriSet(bvAdd(b),X0,h00,Z0,X0,h01,Z1,X1,h10,Z0,r,g,bl);rtTriSet(bvAdd(b),X1,h10,Z0,X0,h01,Z1,X1,h11,Z1,r,g,bl);}
  }
}
static void rtStaticList(BVH*b,const Static*list,int nList){
  for(int s=0;s<nList;s++){const Static*o=&list[s];if(o->tree)continue; /* the round LUSH trees stand in for them */
    for(int t=0;t<o->n;t++){const float*P=o->P+t*9;const double*A=LUSHC[o->T[t]],j=o->J[t]/255.0;
    rtTriSet(bvAdd(b),P[0],P[1],P[2],P[3],P[4],P[5],P[6],P[7],P[8],A[0]*o->C[t*3]*j,A[1]*o->C[t*3+1]*j,A[2]*o->C[t*3+2]*j);}}
}
static void rtStaticTris(BVH*b){bvClear(b);rtStaticList(b,statics,nStatics);rtStaticList(b,LSTv,nLST);if(peace)rtStaticList(b,PSTv,nPST);}
static void rtPrepareScene(void){
  const int key=nStatics*4096+nLST+(peace?(nPST+1)*7919:0);
  if(rtStaticsBuilt!=key){rtStaticTris(&bvS);bvBuild(&bvS);rtStaticsBuilt=key;}
  if(rtTerrainDirty){const int had=bvT.nd!=NULL,old=bvT.nt;
    if(had){ /* regenerate in build order: the build permuted tris, so rebuild into a scratch list and scatter */
      BVH tmp={0};rtTerrainTris(&tmp);
      if(tmp.nt==old){for(int i=0;i<old;i++)bvT.t[i]=tmp.t[bvT.idx[i]];bvRefit(&bvT);}
      else{free(bvT.t);bvT.t=tmp.t;bvT.nt=tmp.nt;bvT.cap=tmp.cap;tmp.t=NULL;bvBuild(&bvT);}
      free(tmp.t);
    }else{rtTerrainTris(&bvT);bvBuild(&bvT);}
    rtTerrainDirty=0;}
}
/* ---- rays ---- */
typedef struct{float o[3],d[3],id[3],oid[3];float t;int hit;const BVH*hb;}Ray;
/* slab test: entry distance, or -1 on a miss (oid = origin * inverse direction, saves a subtract per slab) */
static inline float boxT(const BNode*n,const Ray*r,float tmax){
  float t0=0,t1=tmax;
  for(int k=0;k<3;k++){float a=n->lo[k]*r->id[k]-r->oid[k],b=n->hi[k]*r->id[k]-r->oid[k];if(a>b){const float t=a;a=b;b=t;}if(a>t0)t0=a;if(b<t1)t1=b;}
  return t0<=t1?t0:-1;
}
static inline float triHit(const RTri*t,const Ray*r){ /* Moller-Trumbore, two-sided */
  const float*d=r->d,*e1=t->e1,*e2=t->e2;
  const float px=d[1]*e2[2]-d[2]*e2[1],py=d[2]*e2[0]-d[0]*e2[2],pz=d[0]*e2[1]-d[1]*e2[0],det=e1[0]*px+e1[1]*py+e1[2]*pz;
  if(det>-1e-9f&&det<1e-9f)return -1;
  const float inv=1/det,sx=r->o[0]-t->a[0],sy=r->o[1]-t->a[1],sz=r->o[2]-t->a[2],u=(sx*px+sy*py+sz*pz)*inv;if(u<0||u>1)return -1;
  const float qx=sy*e1[2]-sz*e1[1],qy=sz*e1[0]-sx*e1[2],qz=sx*e1[1]-sy*e1[0],v=(d[0]*qx+d[1]*qy+d[2]*qz)*inv;if(v<0||u+v>1)return -1;
  return (e2[0]*qx+e2[1]*qy+e2[2]*qz)*inv;
}
static int bvTrace(const BVH*b,Ray*r,int any){
  if(!b->nd||b->nt==0)return 0;
  const BNode*nd=b->nd;if(boxT(&nd[0],r,r->t)<0)return 0;
  int st[96],sp=0,found=0,ni=0;float sd[96];
  for(;;){
    const BNode*n=&nd[ni];
    if(n->cnt){for(int j=n->l;j<n->l+n->cnt;j++){const float t=triHit(&b->t[j],r);if(t>1e-4f&&t<r->t){r->t=t;r->hit=j;r->hb=b;found=1;if(any)return 1;}}}
    else{ /* test both children, descend into the nearer, stack the other with its entry distance */
      int a=n->l,c=a+1;float ta=boxT(&nd[a],r,r->t),tc=boxT(&nd[c],r,r->t);
      if(ta>=0&&tc>=0){if(tc<ta){const int q=a;a=c;c=q;const float t=ta;ta=tc;tc=t;}if(sp<96){st[sp]=c;sd[sp++]=tc;}ni=a;continue;}
      if(ta>=0){ni=a;continue;}
      if(tc>=0){ni=c;continue;}
    }
    for(;;){if(!sp)return found;--sp;if(sd[sp]<=r->t){ni=st[sp];break;}} /* skip stacked nodes now behind the nearest hit */
  }
}
static void rayInit(Ray*r,const float*o,const float*d,float tmax){for(int k=0;k<3;k++){r->o[k]=o[k];r->d[k]=d[k];r->id[k]=1/(fabsf(d[k])>1e-12f?d[k]:1e-12f);r->oid[k]=o[k]*r->id[k];}r->t=tmax;r->hit=-1;r->hb=NULL;}
/* dynamic occluders (drones, player), refreshed every frame, shadow rays only */
#define RT_MAXOCC 96
static float occ[RT_MAXOCC][4];static int nOcc=0;
static int occHit(const float*o,const float*d,float tmax){
  for(int i=0;i<nOcc;i++){const float lx=occ[i][0]-o[0],ly=occ[i][1]-o[1],lz=occ[i][2]-o[2],tc=lx*d[0]+ly*d[1]+lz*d[2];if(tc<0||tc>tmax+occ[i][3])continue;
    const float d2=lx*lx+ly*ly+lz*lz-tc*tc;if(d2<occ[i][3]*occ[i][3])return 1;}
  return 0;
}
static int shadowed(const float*o,const float*d,float tmax,int dyn){
  if(dyn&&occHit(o,d,tmax))return 1;
  if(inCh){Ray r;rayInit(&r,o,d,tmax);return bvTrace(&bvK,&r,1);}
  Ray r;rayInit(&r,o,d,tmax);if(bvTrace(&bvT,&r,1))return 1;rayInit(&r,o,d,tmax);return bvTrace(&bvS,&r,1);
}
static int closest(const float*o,const float*d,float tmax,Ray*r){rayInit(r,o,d,tmax);if(inCh){bvTrace(&bvK,r,0);return r->hit>=0;}bvTrace(&bvT,r,0);bvTrace(&bvS,r,0);return r->hit>=0;}
static void skyRad(const float*d,float*o){
  const double e=asin(clampd(d[1],-1,1)),a=atan2(d[0],d[2]);
  const int u=(int)floor(a/TAU*LSKW)&(LSKW-1),r=clampi((int)floor((SKE1-e)/(SKE1-SKE0)*LSKH),0,LSKH-1);const uint32_t p=LSKY[r*LSKW+u];
  double k=1.0/255;if(d[0]*LX+d[1]*LY+d[2]*LZ>0.92)k*=0.5; /* the sun disc is lit explicitly: keep it out of the bounce */
  o[0]=(float)(((p>>16)&255)*k);o[1]=(float)(((p>>8)&255)*k);o[2]=(float)((p&255)*k);
}
static inline uint32_t rtRand(uint32_t*s){uint32_t x=*s;x^=x<<13;x^=x>>17;x^=x<<5;*s=x;return x;}
static inline float rtF(uint32_t*s){return (rtRand(s)>>8)*(1.0f/16777216.0f);}
static void onb(const float*n,float*t,float*b){ /* branchless orthonormal basis (Duff et al.) */
  const float s=n[2]>=0?1.0f:-1.0f,a=-1/(s+n[2]),bb=n[0]*n[1]*a;
  t[0]=1+s*n[0]*n[0]*a;t[1]=s*bb;t[2]=-s*n[0];b[0]=bb;b[1]=s+n[1]*n[1]*a;b[2]=-n[1];}
/* lighting model, in units where 1.0 shows the texture at full brightness */
static const float SUNC[3]={1.16f,1.02f,0.84f};  /* warm late-morning sun */
#define RT_SKYK 0.62f
#define RT_SUNR 0.035f   /* sun disc radius for soft shadow jitter */
#define RT_AMBQ 0.26f    /* stands in for light beyond the first bounce */
#define RT_HIST 20       /* longest temporal history, in traced frames */
static float rtSkyAmb[3]={0.6f,0.75f,0.95f};static int rtSkyAmbOK=0;
static const float RT_SKYC[3]={0.86f,0.96f,1.14f};  /* blue-ish skylight tint for the ambient term */
static const float CH_GLOW[3]={0.30f,0.22f,0.12f};   /* Chambord: candle and hearth light filling the halls, beyond the first bounce */
/* per-pixel buffers */
static float*rtL=NULL,*rtLp=NULL,*rtZ=NULL,*rtZp=NULL,*rtNp=NULL,*rtOut=NULL,*rtW=NULL;static uint8_t*rtCnt=NULL,*rtCntp=NULL,*rtFp=NULL;
static int rtHistOK=0;static uint32_t rtFrame=0;
static double PCX,PCY,PCZ,PM[9],PHW,PHH,PFOC;
static void rtResize(void){
  const size_t n=(size_t)W*H;
  gAlb=realloc(gAlb,4*n);gEmi=realloc(gEmi,4*n);gNrm=realloc(gNrm,sizeof(float)*3*n);gFlg=realloc(gFlg,n);
  rtL=realloc(rtL,sizeof(float)*3*n);rtLp=realloc(rtLp,sizeof(float)*3*n);rtOut=realloc(rtOut,sizeof(float)*3*n);rtZ=realloc(rtZ,sizeof(float)*n);rtZp=realloc(rtZp,sizeof(float)*n);
  rtNp=realloc(rtNp,sizeof(float)*3*n);rtCnt=realloc(rtCnt,n);rtCntp=realloc(rtCntp,n);rtFp=realloc(rtFp,n);
  gWz=realloc(gWz,sizeof(float)*n);gWn=realloc(gWn,sizeof(float)*3*n);gWc=realloc(gWc,4*n);gWa=realloc(gWa,n);rtW=realloc(rtW,sizeof(float)*4*n);
  gMat=realloc(gMat,n);rtDn=realloc(rtDn,sizeof(float)*3*n);rtDa=realloc(rtDa,sizeof(float)*3*n);rtDc=realloc(rtDc,sizeof(float)*n);rtDm=realloc(rtDm,sizeof(float)*n);
  rtSv=realloc(rtSv,sizeof(float)*n);rtSvp=realloc(rtSvp,sizeof(float)*n);rtSpec=realloc(rtSpec,sizeof(float)*3*n);rtRf=realloc(rtRf,sizeof(float)*3*n);memset(gMat,0,n);
  memset(gFlg,0,n);memset(gEmi,0,4*n);memset(gWz,0,sizeof(float)*n);rtHistOK=0;
}
/* sunlight on the sunny side of a triangle, traced once at its centre and cached: bounce light is blurry, so that is plenty */
static float rtSunVis(RTri*h){
  float v=h->sv;if(v>=0)return v;
  const float ld[3]={(float)LX,(float)LY,(float)LZ};float n[3]={h->n[0],h->n[1],h->n[2]};float ndl=n[0]*ld[0]+n[1]*ld[1]+n[2]*ld[2];
  if(ndl<0){ndl=-ndl;n[0]=-n[0];n[1]=-n[1];n[2]=-n[2];}
  const float q[3]={h->a[0]+(h->e1[0]+h->e2[0])/3+n[0]*0.05f,h->a[1]+(h->e1[1]+h->e2[1])/3+n[1]*0.05f,h->a[2]+(h->e1[2]+h->e2[2])/3+n[2]*0.05f};
  v=shadowed(q,ld,60,0)?0:ndl;h->sv=v;return v;
}
static void rtTracePixel(int x,int y){
  const int i=y*W+x;const uint8_t fl=gFlg[i];
  float*Lo=rtL+i*3;
  if(!(fl&1)){Lo[0]=Lo[1]=Lo[2]=1;rtZ[i]=0;rtCnt[i]=0;return;}
  const double z=(fl&4?60.0:1.0)/zb[i];rtZ[i]=(float)z;
  const double xc=(x+0.5-HW)*z/FOC,yc=(HH-(y+0.5))*z/FOC;
  const double px=M00*xc+M10*yc+M20*z+CX,py=M11*yc+M21*z+CY,pz=M02*xc+M12*yc+M22*z+CZ;
  const float*nr=gNrm+i*3;
  /* reproject into last frame first: a pixel with good history is only re-traced every 4th frame (2x2 rotating pattern) */
  int cnt=0,hj=-1;const float*hist=NULL;const int det=gMat[i]!=0;
  if(rtHistOK){int j=-1;double pzc=z;
    if(fl&4)j=i; /* the viewmodel rides with the camera */
    else{const double dx=px-PCX,dy=py-PCY,dz=pz-PCZ,qx=PM[0]*dx+PM[2]*dz,qy=PM[3]*dx+PM[4]*dy+PM[5]*dz,qz=PM[6]*dx+PM[7]*dy+PM[8]*dz;
      if(qz>NEAR){const int sx=(int)floor(PHW+qx*PFOC/qz),sy=(int)floor(PHH-qy*PFOC/qz);if(sx>=0&&sy>=0&&sx<W&&sy<H){j=sy*W+sx;pzc=qz;}}}
    if(j>=0&&(rtFp[j]&5)==(fl&5)&&fabs(rtZp[j]-pzc)<0.04*pzc+0.05&&rtNp[j*3]*nr[0]+rtNp[j*3+1]*nr[1]+rtNp[j*3+2]*nr[2]>0.85){cnt=rtCntp[j];hist=rtLp+j*3;hj=j;}}
  if(hist&&cnt>=3&&(int)((x&1)|((y&1)<<1))!=(int)(rtFrame&3)){Lo[0]=hist[0];Lo[1]=hist[1];Lo[2]=hist[2];rtCnt[i]=(uint8_t)cnt;rtSv[i]=rtSvp[hj];return;}
  const float eps=(float)(0.03+z*0.0015);
  float o[3]={(float)px+nr[0]*eps,(float)py+nr[1]*eps,(float)pz+nr[2]*eps};
  if(!(fl&4)&&!inCh){const int c=cellAt(px,pz);if(c>=0&&ctype[c]!=T_TRENCH){const float h=(float)terrainH(px,pz)+0.04f;if(o[1]<h)o[1]=h;}} /* LUSH bumps dip under the traced ground */
  uint32_t rs=(uint32_t)i*2654435761u^(rtFrame*0x9E3779B9u)^0x68bc21ebu;if(!rs)rs=1;rtRand(&rs);
  float t1[3],b1[3];
  float L[3]={0,0,0};
  float sv=0;
  {
  /* direct sun, jittered over the disc */
  {float st[3],sb[3];const float ld[3]={(float)LX,(float)LY,(float)LZ};onb(ld,st,sb);
    const float r=RT_SUNR*sqrtf(rtF(&rs)),a=(float)TAU*rtF(&rs),cu=r*cosf(a),cv=r*sinf(a);
    float d[3]={ld[0]+st[0]*cu+sb[0]*cv,ld[1]+st[1]*cu+sb[1]*cv,ld[2]+st[2]*cu+sb[2]*cv};const float dl=1/sqrtf(d[0]*d[0]+d[1]*d[1]+d[2]*d[2]);d[0]*=dl;d[1]*=dl;d[2]*=dl;
    const float ndl=nr[0]*d[0]+nr[1]*d[1]+nr[2]*d[2];
    if(det){if(nr[0]*ld[0]+nr[1]*ld[1]+nr[2]*ld[2]>0&&!shadowed(o,d,90,!(fl&4)))sv=1;}  /* detail pixels: the sun is applied per pixel with the bumped normal */
    else if(ndl>0&&!shadowed(o,d,90,!(fl&4)))for(int k=0;k<3;k++)L[k]+=SUNC[k]*ndl;}
  /* one diffuse bounce: cosine-weighted, so the estimator is just the incoming radiance */
  {onb(nr,t1,b1);const float r1=rtF(&rs),r2=rtF(&rs),rr_=sqrtf(r1),a=(float)TAU*r2,u=rr_*cosf(a),v=rr_*sinf(a),w=sqrtf(fmaxf(0,1-r1));
    const float d[3]={t1[0]*u+b1[0]*v+nr[0]*w,t1[1]*u+b1[1]*v+nr[1]*w,t1[2]*u+b1[2]*v+nr[2]*w};
    Ray r;
    if(!closest(o,d,30,&r)){for(int k=0;k<3;k++)L[k]+=rtSkyAmb[k]*RT_SKYK;} /* open sky: its average, so misses add no noise */
    else{const RTri*h=&r.hb->t[r.hit];float hn[3]={h->n[0],h->n[1],h->n[2]};if(hn[0]*d[0]+hn[1]*d[1]+hn[2]*d[2]>0){hn[0]=-hn[0];hn[1]=-hn[1];hn[2]=-hn[2];}
      const float vis=hn[0]*(float)LX+hn[1]*(float)LY+hn[2]*(float)LZ>0?rtSunVis((RTri*)h):0;
      for(int k=0;k<3;k++)L[k]+=h->c[k]*(SUNC[k]*vis+RT_AMBQ*RT_SKYC[k]+(inCh?CH_GLOW[k]:0));}
  }
  }
  /* temporal accumulation with the reprojected history */
  if(hist){const float a=1.0f/(cnt+1);for(int k=0;k<3;k++)L[k]=hist[k]+(L[k]-hist[k])*a;if(det)sv=rtSvp[hj]+(sv-rtSvp[hj])*a;}
  else cnt=0;
  rtSv[i]=sv;
  rtCnt[i]=(uint8_t)(cnt<RT_HIST?cnt+1:RT_HIST);
  Lo[0]=L[0];Lo[1]=L[1];Lo[2]=L[2];
}
/* water: traced every frame, one mirror ray (deterministic, so no noise) plus the sun glint */
static void rtWaterPixel(int x,int y){
  const int i=y*W+x;if(gWz[i]<=0)return;
  const double z=1.0/gWz[i],xc=(x+0.5-HW)*z/FOC,yc=(HH-(y+0.5))*z/FOC;
  const double px=M00*xc+M10*yc+M20*z+CX,py=M11*yc+M21*z+CY,pz=M02*xc+M12*yc+M22*z+CZ;
  float n[3]={gWn[i*3],gWn[i*3+1]+0.6f,gWn[i*3+2]};{const float l=1/sqrtf(n[0]*n[0]+n[1]*n[1]+n[2]*n[2]);n[0]*=l;n[1]*=l;n[2]*=l;} /* calm the facets a little */
  float d[3]={(float)(px-CX),(float)(py-CY),(float)(pz-CZ)};{const float l=1/sqrtf(d[0]*d[0]+d[1]*d[1]+d[2]*d[2]);d[0]*=l;d[1]*=l;d[2]*=l;}
  float dn=d[0]*n[0]+d[1]*n[1]+d[2]*n[2];if(dn>-0.02f)dn=-0.02f;
  float r[3]={d[0]-2*dn*n[0],d[1]-2*dn*n[1],d[2]-2*dn*n[2]};if(r[1]<0.03f){r[1]=0.03f;const float l=1/sqrtf(r[0]*r[0]+r[1]*r[1]+r[2]*r[2]);r[0]*=l;r[1]*=l;r[2]*=l;}
  const float o[3]={(float)px+n[0]*0.04f,(float)py+n[1]*0.04f,(float)pz+n[2]*0.04f},ld[3]={(float)LX,(float)LY,(float)LZ};
  float rc[3];Ray ray;
  if(closest(o,r,80,&ray)){const RTri*h=&ray.hb->t[ray.hit];float hn[3]={h->n[0],h->n[1],h->n[2]};if(hn[0]*r[0]+hn[1]*r[1]+hn[2]*r[2]>0){hn[0]=-hn[0];hn[1]=-hn[1];hn[2]=-hn[2];}
    const float vis=hn[0]*ld[0]+hn[1]*ld[1]+hn[2]*ld[2]>0?rtSunVis((RTri*)h):0;
    for(int k=0;k<3;k++)rc[k]=h->c[k]*(SUNC[k]*vis+0.42f*RT_SKYC[k]);
    const float f=(float)clampd((ray.t-FOG0)*FOGK,0,1);rc[0]+=((float)FR/255-rc[0])*f;rc[1]+=((float)FG/255-rc[1])*f;rc[2]+=((float)FB/255-rc[2])*f;}
  else{const double e=asin(clampd(r[1],-1,1)),a=atan2(r[0],r[2]);const int u=(int)floor(a/TAU*LSKW)&(LSKW-1),rw=clampi((int)floor((SKE1-e)/(SKE1-SKE0)*LSKH),0,LSKH-1);
    const uint32_t p=LSKY[rw*LSKW+u];rc[0]=((p>>16)&255)/255.0f;rc[1]=((p>>8)&255)/255.0f;rc[2]=(p&255)/255.0f;}
  const int sun=!shadowed(o,ld,90,1);const float ndl=fmaxf(0,n[0]*ld[0]+n[1]*ld[1]+n[2]*ld[2]);
  const uint32_t wc=gWc[i];const float lit=0.5f+(sun?0.62f*ndl:0);
  const float c=1+dn,fr=0.08f+0.92f*c*c*c*c;
  const float sp=r[0]*ld[0]+r[1]*ld[1]+r[2]*ld[2],spec=(sun&&sp>0)?powf(sp,400)*5+powf(sp,40)*0.5f:0;
  float*W4=rtW+i*4;
  W4[0]=(((wc>>16)&255)/255.0f*lit)*(1-fr)+rc[0]*fr+spec*SUNC[0];
  W4[1]=(((wc>>8)&255)/255.0f*lit)*(1-fr)+rc[1]*fr+spec*SUNC[1];
  W4[2]=((wc&255)/255.0f*lit)*(1-fr)+rc[2]*fr+spec*SUNC[2];
  W4[3]=fminf(1,gWa[i]/255.0f+fr*0.5f+spec);
}
/* Chambord detail pixels: rebuild the relief, and trace a mirror ray off the bumped normal for polished materials */
static void rtDetailPixel(int x,int y){
  const int i=y*W+x;const int m=gMat[i];if(!(gFlg[i]&1)||!m)return;
  const double z=rtZ[i],xc=(x+0.5-HW)*z/FOC,yc=(HH-(y+0.5))*z/FOC;
  const double p[3]={M00*xc+M10*yc+M20*z+CX,M11*yc+M21*z+CY,M02*xc+M12*yc+M22*z+CZ};
  const float*n=gNrm+i*3;float*dn=rtDn+i*3;
  kDetail(m,p,n,z/FOC,dn,rtDa+i*3,rtDc+i,rtDm+i);
  float*sp=rtSpec+i*3,*rf=rtRf+i*3;sp[0]=sp[1]=sp[2]=0;rf[0]=rf[1]=rf[2]=0;
  const float gl=KMG[m];if(gl<=0)return;
  float d[3]={(float)(p[0]-CX),(float)(p[1]-CY),(float)(p[2]-CZ)};{const float l=1/sqrtf(d[0]*d[0]+d[1]*d[1]+d[2]*d[2]);d[0]*=l;d[1]*=l;d[2]*=l;}
  float dd=d[0]*dn[0]+d[1]*dn[1]+d[2]*dn[2];if(dd>-0.02f)dd=-0.02f;
  float r[3]={d[0]-2*dd*dn[0],d[1]-2*dd*dn[1],d[2]-2*dd*dn[2]};
  {const float rn=r[0]*n[0]+r[1]*n[1]+r[2]*n[2];if(rn<0.03f){for(int k=0;k<3;k++)r[k]+=n[k]*(0.03f-rn);const float l=1/sqrtf(r[0]*r[0]+r[1]*r[1]+r[2]*r[2]);r[0]*=l;r[1]*=l;r[2]*=l;}}
  const float ld[3]={(float)LX,(float)LY,(float)LZ};
  const float c=1+dd,c5=c*c*c*c*c,met=KMM[m],f0=met>0?0.65f:0.04f,w=gl*(f0+(1-f0)*c5);
  const float rl=r[0]*ld[0]+r[1]*ld[1]+r[2]*ld[2],hl=rl>0?rtSv[i]*(powf(rl,60+gl*500)*(3+gl*14)):0;
  const uint32_t a=gAlb[i];const float tn[3]={met>0?((a>>16)&255)/255.0f:1,met>0?((a>>8)&255)/255.0f:1,met>0?(a&255)/255.0f:1};
  for(int k=0;k<3;k++)sp[k]=hl*SUNC[k]*gl*tn[k];
  if(w<0.012f){for(int k=0;k<3;k++)rf[k]=w*0.35f*RT_SKYC[k]*tn[k];return;}   /* too faint to be worth a ray */
  if((x+y+rtFrame)&1){rf[0]=-1;return;}                                     /* checkerboard: the shade pass borrows the neighbours' */
  const float eps=(float)(0.02+z*0.0012),o[3]={(float)p[0]+n[0]*eps,(float)p[1]+n[1]*eps,(float)p[2]+n[2]*eps};
  float rc[3];Ray ray;
  if(closest(o,r,70,&ray)){const RTri*h=&ray.hb->t[ray.hit];float hn[3]={h->n[0],h->n[1],h->n[2]};if(hn[0]*r[0]+hn[1]*r[1]+hn[2]*r[2]>0){hn[0]=-hn[0];hn[1]=-hn[1];hn[2]=-hn[2];}
    const float vis=hn[0]*ld[0]+hn[1]*ld[1]+hn[2]*ld[2]>0?rtSunVis((RTri*)h):0;
    for(int k=0;k<3;k++)rc[k]=h->c[k]*(SUNC[k]*vis+0.4f*RT_SKYC[k]);
    const float f=(float)clampd((ray.t-FOG0)*FOGK,0,1);rc[0]+=((float)FR/255-rc[0])*f;rc[1]+=((float)FG/255-rc[1])*f;rc[2]+=((float)FB/255-rc[2])*f;}
  else skyRad(r,rc);
  for(int k=0;k<3;k++)rf[k]=rc[k]*w*tn[k];
}
#define RT_EXPO 1.42f  /* exposure: the LUSH palette wants to come out bright */
#define RT_SAT 1.22f   /* a little extra saturation after tone mapping */
static inline int tone(float x){ /* extended Reinhard, white at 2.2 */
  x*=RT_EXPO;x=x*(1+x/4.84f)/(1+x);return x>=1?255:x<=0?0:(int)(x*255+0.5f);}
static void rtShadePixel(int x,int y){
  const int i=y*W+x;const uint8_t fl=gFlg[i];uint32_t c;
  if(!fl)c=pix[i];
  else{const uint32_t a=gAlb[i];double r=(a>>16)&255,g=(a>>8)&255,b=a&255;
    if(fl&1){ /* edge-aware 5x5 over the accumulated light (3x3 once the history is long) */
      const float*n0=gNrm+i*3;const float z0=rtZ[i];const int cn=rtCnt[i],R=cn>=8?1:2,det=gMat[i]!=0;float sw=1+cn*0.4f,s[3],svf=det?rtSv[i]*sw:0;for(int k=0;k<3;k++)s[k]=rtL[i*3+k]*sw;
      for(int oy=-R;oy<=R;oy++)for(int ox=-R;ox<=R;ox++){if(!ox&&!oy)continue;const int X=x+ox,Y=y+oy;if(X<0||Y<0||X>=W||Y>=H)continue;const int j=Y*W+X;
        if((gFlg[j]&5)!=(fl&5)||fabsf(rtZ[j]-z0)>0.025f*z0*(abs(ox)+abs(oy))+0.03f)continue;
        if((gMat[j]!=0)!=det)continue;
        const float*nj=gNrm+j*3;const float nd=n0[0]*nj[0]+n0[1]*nj[1]+n0[2]*nj[2];if(nd<0.8f)continue;
        const float w=(nd-0.8f)*5/(float)(abs(ox)+abs(oy));for(int k=0;k<3;k++)s[k]+=rtL[j*3+k]*w;if(det)svf+=rtSv[j]*w;sw+=w;}
      if(det){ /* the filtered bounce light, darkened in the hollows, plus the sun on the bumped normal, plus the mirror */
        const int m=gMat[i];const float*dn=rtDn+i*3,*da=rtDa+i*3,*sp=rtSpec+i*3;const float ndl=fmaxf(0,dn[0]*(float)LX+dn[1]*(float)LY+dn[2]*(float)LZ),sun=svf/sw*ndl*rtDm[i],cv=rtDc[i],kd=1-KMM[m]*0.75f;
        float mr[3]={0,0,0};const float*rf=rtRf+i*3;
        if(rf[0]>=0){mr[0]=rf[0];mr[1]=rf[1];mr[2]=rf[2];}
        else{int nn=0;static const int NB[4][2]={{-1,0},{1,0},{0,-1},{0,1}};
          for(int q=0;q<4;q++){const int X=x+NB[q][0],Y=y+NB[q][1];if(X<0||Y<0||X>=W||Y>=H)continue;const int j=Y*W+X;if(gMat[j]!=m||rtRf[j*3]<0||fabsf(rtZ[j]-z0)>0.05f*z0+0.05f)continue;
            for(int k=0;k<3;k++)mr[k]+=rtRf[j*3+k];nn++;}
          if(nn>1)for(int k=0;k<3;k++)mr[k]/=nn;}
        const double cl[3]={r,g,b};float o3[3];for(int k=0;k<3;k++)o3[k]=(float)(cl[k]/255)*da[k]*kd*(s[k]/sw*cv+SUNC[k]*sun)+(sp[k]+mr[k])*cv;
        r=tone(o3[0]);g=tone(o3[1]);b=tone(o3[2]);}
      else{r=tone((float)(r/255*s[0]/sw));g=tone((float)(g/255*s[1]/sw));b=tone((float)(b/255*s[2]/sw));}
      const double l=0.3*r+0.59*g+0.11*b;r=clampd(l+(r-l)*RT_SAT,0,255);g=clampd(l+(g-l)*RT_SAT,0,255);b=clampd(l+(b-l)*RT_SAT,0,255);}
    if(!(fl&4)){const double z=(fl&1)?rtZ[i]:1.0/zb[i],f=clampd((z-FOG0)*FOGK,0,1);r+=(FR-r)*f;g+=(FG-g)*f;b+=(FB-b)*f;}
    c=PACK(r,g,b);}
  if(gWz[i]>0){const float*W4=rtW+i*4;const double f=clampd((1.0/gWz[i]-FOG0)*FOGK,0,1),a=W4[3];
    double r=tone(W4[0]),g=tone(W4[1]),b=tone(W4[2]);r+=(FR-r)*f;g+=(FG-g)*f;b+=(FB-b)*f;
    c=PACK(((c>>16)&255)*(1-a)+r*a,((c>>8)&255)*(1-a)+g*a,(c&255)*(1-a)+b*a);}
  const uint32_t e=gEmi[i];
  if(e){int r=(int)((c>>16)&255)+(int)((e>>16)&255),g=(int)((c>>8)&255)+(int)((e>>8)&255),b=(int)(c&255)+(int)(e&255);
    if(r>255)r=255;
    if(g>255)g=255;
    if(b>255)b=255;
    c=PACK(r,g,b);}
  pix[i]=c;
}
/* ---- threads: rows interleaved across workers ---- */
static int rtNT=1;
typedef struct{int k,pass;}RtJob;
static void*rtWorker(void*p){const RtJob*j=p;for(int y=j->k;y<H;y+=rtNT)for(int x=0;x<W;x++){if(j->pass==0){rtTracePixel(x,y);rtWaterPixel(x,y);rtDetailPixel(x,y);}else rtShadePixel(x,y);}return NULL;}
static void rtRun(int pass){
  pthread_t th[32];RtJob jb[32];
  for(int k=1;k<rtNT;k++){jb[k]=(RtJob){k,pass};if(pthread_create(&th[k],NULL,rtWorker,&jb[k])){jb[k].k=-1;}}
  jb[0]=(RtJob){0,pass};rtWorker(&jb[0]);
  for(int k=1;k<rtNT;k++){if(jb[k].k<0){RtJob q={k,pass};rtWorker(&q);}else pthread_join(th[k],NULL);}
}
/* cosine-weighted average of the LUSH sky over the upper hemisphere (the sun disc is lit on its own) */
static void rtSkyAverage(void){
  double acc[3]={0,0,0},wsum=0;uint32_t rs=12345;
  for(int i=0;i<4096;i++){const float r1=rtF(&rs),r2=rtF(&rs),rr_=sqrtf(r1),a=(float)TAU*r2,d[3]={rr_*cosf(a),sqrtf(1-r1),rr_*sinf(a)};float sk[3];skyRad(d,sk);for(int k=0;k<3;k++)acc[k]+=sk[k];wsum+=1;}
  for(int k=0;k<3;k++)rtSkyAmb[k]=(float)(acc[k]/wsum);
  rtSkyAmbOK=1;
}
static void chBuildBVH(void);
static void rtResolve(void){
  if(!rtSkyAmbOK&&LSKY)rtSkyAverage();
  if(rtNT<=1){const long n=sysconf(_SC_NPROCESSORS_ONLN);rtNT=(int)clampd(n>0?(double)n:1,1,32);}
  if(inCh!=rtWasCh){rtHistOK=0;rtWasCh=inCh;}
  nOcc=0;
  if(inCh){if(!bvK.nd)chBuildBVH();
    {const double bh[3]={0.45,0.95,1.38},br[3]={0.2,0.24,0.17},k=1-PL.ch*0.35;for(int s=0;s<3;s++){occ[nOcc][0]=(float)PL.x;occ[nOcc][1]=(float)(PL.y+bh[s]*k);occ[nOcc][2]=(float)PL.z;occ[nOcc][3]=(float)br[s];nOcc++;}}}
  else{
  rtPrepareScene();
  for(int i=0;i<nDrones&&nOcc<RT_MAXOCC;i++){const Drone*d=&drones[i];occ[nOcc][0]=(float)d->x;occ[nOcc][1]=(float)d->y;occ[nOcc][2]=(float)d->z;occ[nOcc][3]=(float)(d->cfg->rad*d->cfg->scale*0.55);nOcc++;}
  if(gstate!=GS_MENU){const double bh[3]={0.45,0.95,1.38},br[3]={0.2,0.24,0.17},k=PL.alive?1-PL.ch*0.35:0.3;
    for(int s=0;s<3&&nOcc<RT_MAXOCC;s++){occ[nOcc][0]=(float)PL.x;occ[nOcc][1]=(float)(PL.y+bh[s]*k);occ[nOcc][2]=(float)PL.z;occ[nOcc][3]=(float)br[s];nOcc++;}}
  }
  rtFrame++;
  rtRun(0);rtRun(1);
  /* this frame becomes the history */
  float*t=rtLp;rtLp=rtL;rtL=t;t=rtZp;rtZp=rtZ;rtZ=t;t=rtSvp;rtSvp=rtSv;rtSv=t;uint8_t*u=rtCntp;rtCntp=rtCnt;rtCnt=u;
  memcpy(rtFp,gFlg,(size_t)W*H);memcpy(rtNp,gNrm,sizeof(float)*3*(size_t)W*H);
  PCX=CX;PCY=CY;PCZ=CZ;PM[0]=M00;PM[1]=0;PM[2]=M02;PM[3]=M10;PM[4]=M11;PM[5]=M12;PM[6]=M20;PM[7]=M21;PM[8]=M22;PHW=HW;PHH=HH;PFOC=FOC;rtHistOK=1;
}


enum{OV_MENU,OV_PAUSE,OV_DEAD};
static void showOverlay(int kind);
static int projectPt(double x,double y,double z,double*o);
static void setFar(double far,double fog0){FAR=far;FOG0=fog0;FOGK=1.0/(far-fog0);}
static void grabMouse(void);
/* flat-colour material in any renderer (the colour is what LUSH shows; the textured modes divide the texture back out) */
static void cMat(int tex,double r,double g,double b,double L,int blend,int two){
  const double*A=LUSHY?LUSHC[tex]:TEXA[tex];
  setMat(tex,r/maxd(8,A[0]),g/maxd(8,A[1]),b/maxd(8,A[2]),L,blend,two);
  if(MODE==3){const double k=blend==2?1:L*0.8;setWire(mind(255,r*k),mind(255,g*k),mind(255,b*k));}
}
/* world triangle with wire edges (mask bits ab, bc, ca) */
static void ctri(double ax,double ay,double az,double bx,double by,double bz,double cx,double cy,double cz,int mask){
  camXf(ax,ay,az,0);camXf(bx,by,bz,5);camXf(cx,cy,cz,10);CV[3]=CV[4]=CV[8]=CV[9]=CV[13]=CV[14]=0;tri3(mask);
}
/* ---- the Starrett C604R-6 steel rule with No. 4 (4R) graduations: a measuring tool you can take out anywhere (G) ----
   6 in x 3/4 in x 3/64 in, spring-tempered steel, satin chrome, end graduated. Front: quick-reading 32nds along the
   top edge (figured 8 16 24), 64ths along the bottom edge (figured 16 32 48), one row of inch figures. Back: 8ths and
   16ths. Take it out, F or click sets the zero end on the surface under the crosshair, the rule lies along the line to
   where you aim and reads to the nearest 1/64 in; F again leaves it lying there, once more starts a new measurement. */
#define RULE_L 0.1524
#define RULE_W 0.01905
#define RULE_T 0.0011906
#define RULE_IN 0.0254
static Mesh M_RULE,M_RULEMID,M_RULELO;static int ruleBuilt=0,ruleOut=0,msState=0,aimOK=0;
static double msA[3],msB[3],msN[3],aimP[3],aimN[3];
/* 3x5 glyphs, rows top to bottom, 3 bits each (MSB left) */
static int rGlyph(char c){
  switch(c){
  case '0':case 'O':return 0x7B6F;case '1':return 0x2C97;case '2':return 0x73E7;case '3':return 0x73CF;case '4':return 0x5BC9;
  case '5':case 'S':return 0x79CF;case '6':return 0x79EF;case '7':return 0x72A4;case '8':return 0x7BEF;case '9':return 0x7BCF;
  case 'T':return 0x7492;case 'A':return 0x2BED;case 'R':return 0x6BAD;case 'E':return 0x79A7;case 'U':return 0x5B6F;case 'N':case 'M':return 0x5FED;
  case 'C':return 0x7927;case 'L':return 0x4927;case 'H':return 0x5BED;case 'o':return 0x01EF;case '.':return 0x0002;
  case 'P':return 0x6BA4;case 'D':return 0x6B6E;case 'I':return 0x7497;case 'G':return 0x796F;
  default:return 0;}
}
/* a string of glyphs on the front (y=T) or the back (y=0), centred on (x,z), h tall */
static void rText(MB*mb,const char*s,double x,double z,double h,int back,Col3 ink){
  const double p=h/5,adv=p*4;const int n=(int)strlen(s);const double x0=x-(n*adv-p)/2;
  const double y=back?-0.00004:RULE_T+0.00004;const V3 nr=back?V(0,-1,0):V(0,1,0);
  for(int i=0;i<n;i++){const int g=rGlyph(s[i]);
    for(int r=0;r<5;r++)for(int c=0;c<3;c++){if(!(g>>(14-r*3-c)&1))continue;
      const double gx=back?x0+(n-1-i)*adv+(2-c)*p:x0+i*adv+c*p,gz=z+h/2-(r+1)*p;
      mbQuadN(mb,V(gx,y,gz),V(gx+p,y,gz),V(gx+p,y,gz+p),V(gx,y,gz+p),TX_FLAT,ink,nr,0);}}
}
static void rLine(MB*mb,double x,double z0,double z1,int back,Col3 ink){
  const double w=0.00006,y=back?-0.00004:RULE_T+0.00004;const V3 nr=back?V(0,-1,0):V(0,1,0);
  mbQuadN(mb,V(x-w,y,z0),V(x+w,y,z0),V(x+w,y,z1),V(x-w,y,z1),TX_FLAT,ink,nr,0);}
/* line lengths in mm, from the edge */
static double rLen32(int i){return i%32==0?5.5:i%16==0?4.4:i%8==0?3.6:i%4==0?3.0:i%2==0?2.4:1.7;}
static double rLen64(int j){return j%64==0?5.5:j%32==0?4.6:j%16==0?3.9:j%8==0?3.3:j%4==0?2.7:j%2==0?2.1:1.5;}
static void ruleFront(MB*mb,int full,Col3 ink){
  const double mm=0.001;
  for(int i=1;i<192;i++){if(!full&&i%4)continue;const double x=i*RULE_IN/32,l=rLen32(i)*mm;rLine(mb,x,RULE_W-l,RULE_W,0,ink);
    if(full&&i%8==0&&i%32){char b[4];snprintf(b,sizeof b,"%d",i%32);rText(mb,b,x,RULE_W-l-0.95*mm,1.3*mm,0,ink);}}
  for(int j=1;j<384;j++){if(!full&&j%8)continue;const double x=j*RULE_IN/64,l=rLen64(j)*mm;rLine(mb,x,0,l,0,ink);
    if(full&&j%16==0&&j%64){char b[4];snprintf(b,sizeof b,"%d",j%64);rText(mb,b,x,l+0.95*mm,1.3*mm,0,ink);}}
  for(int k=1;k<6;k++){char b[2]={(char)('0'+k),0};rText(mb,b,k*RULE_IN+1.8*mm,RULE_W*0.5,3.2*mm,0,ink);}
  if(!full)return;
  rText(mb,"STARRETT",0.5*RULE_IN,RULE_W*0.5+1.0*mm,1.2*mm,0,ink);rText(mb,"USA",0.5*RULE_IN,RULE_W*0.5-1.0*mm,1.0*mm,0,ink);
  rText(mb,"No.4R",5.5*RULE_IN,RULE_W*0.5,1.3*mm,0,ink);
}
static void ruleBuild(void){
  if(ruleBuilt)return;
  ruleBuilt=1;
  const Col3 CH=CL(200/255.0,203/255.0,207/255.0),INK=CL(20/255.0,20/255.0,22/255.0);MB mb;const double mm=0.001;
  mbInit(&mb,32);mbBox(&mb,0,0,0,RULE_L,RULE_T,RULE_W,TX_FLAT,CH,NULL);M_RULELO=mbMesh(&mb);
  mbInit(&mb,32);mbBox(&mb,0,0,0,RULE_L,RULE_T,RULE_W,TX_FLAT,CH,NULL);ruleFront(&mb,0,INK);M_RULEMID=mbMesh(&mb);
  mbInit(&mb,32);mbBox(&mb,0,0,0,RULE_L,RULE_T,RULE_W,TX_FLAT,CH,NULL);ruleFront(&mb,1,INK);
  /* back: 8ths along one edge, 16ths along the other, inch figures, the catalogue number */
  for(int i=1;i<48;i++){const double x=i*RULE_IN/8,l=(i%8==0?5.5:i%4==0?4.0:i%2==0?3.2:2.5)*mm;rLine(&mb,x,0,l,1,INK);}
  for(int i=1;i<96;i++){const double x=i*RULE_IN/16,l=(i%16==0?5.5:i%8==0?4.2:i%4==0?3.4:i%2==0?2.8:2.1)*mm;rLine(&mb,x,RULE_W-l,RULE_W,1,INK);}
  for(int k=1;k<6;k++){char b[2]={(char)('0'+k),0};rText(&mb,b,k*RULE_IN-1.8*mm,RULE_W*0.5,3.2*mm,1,INK);}
  rText(&mb,"C604R",RULE_L-0.55*RULE_IN,RULE_W*0.5,1.3*mm,1,INK);
  M_RULE=mbMesh(&mb);
}
/* a rule frame: zero end at o, length along u, face normal n, width toward w = u x n */
static M34 ruleFrame(const double*o,const double*u,const double*n){
  const double w[3]={u[1]*n[2]-u[2]*n[1],u[2]*n[0]-u[0]*n[2],u[0]*n[1]-u[1]*n[0]};
  return mRaw(u[0],n[0],w[0],o[0],u[1],n[1],w[1],o[1],u[2],n[2],w[2],o[2]);}
static void ruleDraw(M34 M,double dist,int cam){
  const Mesh*m=dist<0.9?&M_RULE:dist<5?&M_RULEMID:&M_RULELO;
  RT_MID=KM_STEEL;drawMeshO(m,M,DO(.cam=cam));RT_MID=0;}
/* the surface under the crosshair, read back from the depth buffer before anything else goes on top */
static int rulePoint(int x,int y,double*P){const float zv=zb[y*W+x];if(zv<=1.0f/90)return 0;const double z=1.0/zv,xc=(x+0.5-HW)*z/FOC,yc=(HH-(y+0.5))*z/FOC;
  P[0]=M00*xc+M10*yc+M20*z+CX;P[1]=M11*yc+M21*z+CY;P[2]=M02*xc+M12*yc+M22*z+CZ;return 1;}
/* plane through P, A, B; true when A2 and B2 (two pixels out) lie on it as well */
static int rulePlane(const double*P,const double*A,const double*B,const double*A2,const double*B2,double tol,double*n){
  const double a[3]={A[0]-P[0],A[1]-P[1],A[2]-P[2]},b[3]={B[0]-P[0],B[1]-P[1],B[2]-P[2]};
  n[0]=a[1]*b[2]-a[2]*b[1];n[1]=a[2]*b[0]-a[0]*b[2];n[2]=a[0]*b[1]-a[1]*b[0];const double l=hyp3(n[0],n[1],n[2]);if(l<1e-14)return 0;
  for(int i=0;i<3;i++)n[i]/=l;
  return fabs((A2[0]-P[0])*n[0]+(A2[1]-P[1])*n[1]+(A2[2]-P[2])*n[2])<tol&&fabs((B2[0]-P[0])*n[0]+(B2[1]-P[1])*n[1]+(B2[2]-P[2])*n[2])<tol;}
static void ruleAim(void){
  aimOK=0;if(!ruleOut||gstate!=GS_PLAY)return;
  const int cx=W/2,cy=H/2;if(cx<3||cy<3)return;
  double P[3],S[8][3];  /* L R U D, then L2 R2 U2 D2 */
  if(!rulePoint(cx,cy,P))return;
  int ok[8];for(int q=0;q<8;q++){const int k=q<4?1:2,dx=(q&3)==0?-k:(q&3)==1?k:0,dy=(q&3)==2?-k:(q&3)==3?k:0;ok[q]=rulePoint(cx+dx,cy+dy,S[q]);}
  const double f[3]={M20,M21,M22};  /* the exact view ray through the crosshair */
  const double v[3]={P[0]-CX,P[1]-CY,P[2]-CZ},dist=hyp3(v[0],v[1],v[2]),tol=1e-4+dist*3e-4;
  /* find the face under the crosshair: the four quadrants round the centre sample, each checked two pixels out,
     so an edge right next to the crosshair still gives the face it belongs to */
  double n[3];int flat=0;
  for(int qd=0;qd<4&&!flat;qd++){const int h=qd&1,vv=2+(qd>>1);if(!ok[h]||!ok[vv]||!ok[h+4]||!ok[vv+4])continue;
    flat=rulePlane(P,S[h],S[vv],S[h+4],S[vv+4],tol,n);}
  if(!flat){n[0]=-f[0];n[1]=-f[1];n[2]=-f[2];}
  if(n[0]*f[0]+n[1]*f[1]+n[2]*f[2]>0)for(int i=0;i<3;i++)n[i]=-n[i];
  /* on a face, slide the point onto the true centre ray (the sample sits half a pixel off it) */
  const double fn=f[0]*n[0]+f[1]*n[1]+f[2]*n[2];
  if(flat&&fn<-0.05){const double t=(v[0]*n[0]+v[1]*n[1]+v[2]*n[2])/fn;P[0]=CX+f[0]*t;P[1]=CY+f[1]*t;P[2]=CZ+f[2]*t;}
  for(int i=0;i<3;i++){aimP[i]=P[i];aimN[i]=n[i];}aimOK=1;
  if(msState==1)for(int i=0;i<3;i++)msB[i]=aimP[i];
}
static void rDot(double x,double y,double z,double s){camXf(x,y,z,0);const double a=CV[0],b=CV[1],c=CV[2];cvSet(0,a-s,b-s*0.6,c,0,0);cvSet(5,a+s,b-s*0.6,c,0,0);cvSet(10,a,b+s,c,0,0);tri3(0);}
static double ruleDist(void){return hyp3(msB[0]-msA[0],msB[1]-msA[1],msB[2]-msA[2]);}
/* the measurement: the rule laid from A toward B, flat on the face at A when it can be, walked end to end past 6 in */
static void ruleDrawWorld(void){
  if(!ruleOut||!msState||gstate==GS_MENU)return;
  ruleBuild();
  double u[3]={msB[0]-msA[0],msB[1]-msA[1],msB[2]-msA[2]};double l=hyp3(u[0],u[1],u[2]);
  if(l<1e-5){u[0]=M00;u[1]=0;u[2]=M02;const double d=u[0]*msN[0]+u[2]*msN[2];for(int i=0;i<3;i++)u[i]-=msN[i]*d;l=hyp3(u[0],u[1],u[2]);if(l<1e-6)return;}
  for(int i=0;i<3;i++)u[i]/=l;
  double n[3];{const double d=msN[0]*u[0]+msN[1]*u[1]+msN[2]*u[2];for(int i=0;i<3;i++)n[i]=msN[i]-u[i]*d;}
  double nl=hyp3(n[0],n[1],n[2]);
  if(nl<0.2){const double c[3]={CX-msA[0],CY-msA[1],CZ-msA[2]},d=c[0]*u[0]+c[1]*u[1]+c[2]*u[2];for(int i=0;i<3;i++)n[i]=c[i]-u[i]*d;nl=hyp3(n[0],n[1],n[2]);if(nl<1e-6)return;}
  for(int i=0;i<3;i++)n[i]/=nl;
  const double w[3]={u[1]*n[2]-u[2]*n[1],u[2]*n[0]-u[0]*n[2],u[0]*n[1]-u[1]*n[0]};
  const double sh=-RULE_W*0.5;  /* the line A-B runs down the middle of the blade */
  const double d=ruleDist();const int walks=(int)floor(d/RULE_L-1e-9);
  for(int k=0;k<=walks&&k<40;k++){const double o[3]={msA[0]+u[0]*RULE_L*k+n[0]*0.0002+w[0]*sh,msA[1]+u[1]*RULE_L*k+n[1]*0.0002+w[1]*sh,msA[2]+u[2]*RULE_L*k+n[2]*0.0002+w[2]*sh};
    const double cd=hyp3(o[0]+u[0]*RULE_L*0.5-CX,o[1]+u[1]*RULE_L*0.5-CY,o[2]+u[2]*RULE_L*0.5-CZ);
    ruleDraw(ruleFrame(o,u,n),cd,0);}
  /* the reading: a red hairline across the rule at B */
  const double h=0.00025,lift=RULE_T+0.0004,e0=sh-0.004,e1=sh+RULE_W+0.004;
  double q[4][3];for(int c=0;c<4;c++){const double a=(c==1||c==2)?h:-h,e=c>=2?e1:e0;for(int i=0;i<3;i++)q[c][i]=msA[i]+u[i]*(d+a)+n[i]*lift+w[i]*e;}
  RT_SELF=1;cMat(TX_FLAT,235,40,30,1,0,1);
  ctri(q[0][0],q[0][1],q[0][2],q[1][0],q[1][1],q[1][2],q[2][0],q[2][1],q[2][2],0);ctri(q[0][0],q[0][1],q[0][2],q[2][0],q[2][1],q[2][2],q[3][0],q[3][1],q[3][2],0);
  /* and a small bead at A, so you can find the zero end again */
  cMat(TX_FLAT,255,210,80,1,0,1);rDot(msA[0]+n[0]*0.003,msA[1]+n[1]*0.003,msA[2]+n[2]*0.003,0.004);
  RT_SELF=0;
}
/* in hand: face tilted up toward you, zero end on the left */
static void drawRuleVM(void){
  if(msState)return;
  ruleBuild();
  const double bx=sin(PL.bob)*0.006*PL.bobAmt,by=-fabs(cos(PL.bob))*0.006*PL.bobAmt,t=0.95;
  const double o[3]={-0.076+bx,-0.092+by-PL.landDip*0.2,0.2},u[3]={1,0,0},n[3]={0,cos(t),-sin(t)};
  ZS=60;NOFOG=1;setWire(230,230,240);ruleDraw(ruleFrame(o,u,n),0,1);ZS=1;NOFOG=0;
}
static void ruleToggle(void){
  ruleOut=!ruleOut;msState=0;
  if(ruleOut){ruleBuild();toast("STARRETT No. 4 STEEL RULE \xc2\xb7 F or click: zero end here \xc2\xb7 again: read it \xc2\xb7 G: put it away",0xffe8eef4,3.6);}
  sndNoise(0,0.05,FT_BP,5200,3,0.05,0.2,0);sndTone(0,0.08,OSC_SINE,2600,2500,0.015,0.2,0);
}
static void ruleClick(void){
  if(msState==1){if(!aimOK)return;for(int i=0;i<3;i++)msB[i]=aimP[i];msState=2;sndNoise(0,0.04,FT_BP,3800,4,0.06,0,0);sndTone(0,0.06,OSC_SINE,2200,2200,0.012,0,0);return;}
  if(!aimOK){toast("Aim the crosshair at something to measure",0xffe8eef4,1.6);return;}
  for(int i=0;i<3;i++){msA[i]=aimP[i];msB[i]=aimP[i];msN[i]=aimN[i];}msState=1;
  sndNoise(0,0.03,FT_BP,4600,4,0.06,0,0);sndTone(0,0.05,OSC_SINE,3000,3000,0.01,0,0);
}
/* inches to the nearest 64th, the way a machinist says it */
static void ruleFmt(double m,char*o,size_t n){
  long q=lround(m/RULE_IN*64);const long ft=q/(64*12);q-=ft*64*12;const long in=q/64;long num=q%64,den=64;while(num&&!(num&1)){num>>=1;den>>=1;}
  char fr[48]="";if(num)snprintf(fr,sizeof fr,"%s%ld/%ld",in?" ":"",num,den);
  if(ft)snprintf(o,n,"%ld ft %ld%s in",ft,in,fr);else if(in||!num)snprintf(o,n,"%ld%s in",in,fr);else snprintf(o,n,"%s in",fr);
}
/* droned: the signal comes back in PEACE. Same spot, full health, the drones fly home */
static void droneToPeace(void){
  PL.alive=1;PL.hp=100;PL.hurt=0;PL.stam=100;PL.exhausted=0;PL.deathT=0;PL.vx=PL.vz=PL.vy=0;PL.grounded=1;PL.mantleOn=0;PL.crouch=0;
  PL.y=groundAt(PL.x,PL.z,PL.y+1);PL.ecam=PL.y+0.4;nMunis=0;shake=0;flashT=0.6;
  gstate=GS_PLAY;deadShown=1;grabMouse();
  toast("DRONED. YOU WAKE UP IN PEACE.",0xff9fd8ff,3.4);
  if(!peace)togglePeace();
}

/* =====================================================================
 *  PEACE mode (P). The drones fly home and the dachas come back:
 *  overgrown summer gardens with fruit trees, berry bushes and vegetable
 *  beds, off-duty guys from the brigade gardening, bees, hens, a cat, a
 *  crane well and a samovar. Click or F uses things, R eats from the
 *  basket. All of it is native-only and kept in its own lists (built on
 *  first use with its own seed), so the war world is untouched.
 * ===================================================================== */
enum{IT_APPLE,IT_PEAR,IT_CHERRY,IT_PLUM,IT_APRICOT,IT_RASPB,IT_CURRANT,IT_GOOSEB,IT_STRAWB,IT_TOMATO,IT_CUKE,IT_CABBAGE,IT_CARROT,IT_BEET,
  IT_POTATO,IT_PUMPKIN,IT_PEPPER,IT_CORN,IT_MELON,IT_SEEDS,IT_HONEY,IT_EGG,IT_MILK,IT_WOOL,IT_COCONUT,IT_COUNT};
typedef struct{const char*one,*many,*dish;double c[3],g[3],sz,ay;int food;}ItemDef;
static const ItemDef ITM[IT_COUNT]={
  {"APPLE","APPLES","a charlotka",{0.86,0.16,0.10},{0.55,0.75,0.25},0.085,1,8},
  {"PEAR","PEARS","compote",{0.88,0.82,0.30},{0.50,0.70,0.25},0.08,1.3,8},
  {"CHERRY","CHERRIES","varenyky",{0.62,0.04,0.08},{0.60,0.75,0.30},0.04,1,3},
  {"PLUM","PLUMS","povydlo",{0.38,0.14,0.48},{0.50,0.65,0.30},0.06,1.15,5},
  {"APRICOT","APRICOTS","apricot jam",{0.98,0.58,0.16},{0.60,0.75,0.30},0.06,1,5},
  {"RASPBERRY","RASPBERRIES","raspberry jam",{0.88,0.16,0.30},{0.70,0.80,0.50},0.04,1.2,2},
  {"CURRANT","CURRANTS","kysil",{0.16,0.08,0.22},{0.50,0.70,0.30},0.035,1,2},
  {"GOOSEBERRY","GOOSEBERRIES","gooseberry jam",{0.66,0.82,0.32},{0.50,0.70,0.30},0.04,1.1,2},
  {"STRAWBERRY","STRAWBERRIES","varenyky",{0.95,0.12,0.14},{0.85,0.90,0.70},0.05,1.2,3},
  {"TOMATO","TOMATOES","a summer salad",{0.92,0.18,0.10},{0.40,0.70,0.25},0.08,0.9,6},
  {"CUCUMBER","CUCUMBERS","pickles",{0.22,0.52,0.16},{0.50,0.80,0.30},0.05,2.6,5},
  {"CABBAGE","CABBAGES","holubtsi",{0.72,0.90,0.54},{0.45,0.70,0.35},0.22,0.9,10},
  {"CARROT","CARROTS","borshch",{0.98,0.48,0.08},{0.55,0.60,0.20},0.05,1,5},
  {"BEET","BEETS","borshch",{0.52,0.06,0.20},{0.50,0.30,0.30},0.07,1,6},
  {"POTATO","POTATOES","deruny",{0.80,0.64,0.42},{0.60,0.55,0.40},0.07,0.8,8},
  {"PUMPKIN","PUMPKINS","pumpkin porridge",{0.98,0.52,0.08},{0.35,0.60,0.20},0.3,0.72,14},
  {"PEPPER","PEPPERS","stuffed peppers",{0.96,0.80,0.10},{0.30,0.60,0.20},0.06,1.4,5},
  {"CORN COB","CORN COBS","grilled corn",{0.98,0.86,0.32},{0.55,0.75,0.35},0.05,3,8},
  {"WATERMELON","WATERMELONS","a picnic",{0.18,0.50,0.16},{0.30,0.60,0.20},0.26,0.85,14},
  {"SUNFLOWER","SUNFLOWERS","seeds for the winter",{0.98,0.78,0.10},{0.50,0.70,0.20},0.3,1,4},
  {"HONEY JAR","HONEY JARS","medivnyk",{0.95,0.66,0.12},{0.95,0.66,0.12},0.08,1,12},
  {"EGG","EGGS","syrnyky",{0.96,0.92,0.82},{0.96,0.92,0.82},0.04,1.3,6},
  {"JUG OF MILK","JUGS OF MILK","syrnyky",{0.97,0.97,0.95},{0.97,0.97,0.95},0.08,1.4,10},
  {"BAG OF WOOL","BAGS OF WOOL","warm socks",{0.92,0.9,0.82},{0.92,0.9,0.82},0.1,1,0},
  {"COCONUT","COCONUTS","pina coladas",{0.46,0.3,0.16},{0.42,0.58,0.22},0.13,1.08,9},
};
enum{PK_TREE,PK_BUSH,PK_BED,PK_HIVE,PK_COOP,PK_WELL,PK_TABLE,PK_BENCH,PK_CAT,PK_SWING};
#define PSLOT 18
typedef struct{int k,it,plot,ns;double x,y,z,r,wet,cd,aux,ph;float sp[PSLOT][3];float gr[PSLOT];}PThing;
#define PMAXT 640
static PThing pth[PMAXT];static int nPth=0;
typedef struct{double x,z,yaw,tx,tz,t,lineT,walk,talkYaw;int st,plot,target,shirt,hat,tool,want,wantN,gifts,name,met;char line[168];}Gard;
#define PMAXG 24
static Gard gard[PMAXG];static int nGard=0;
typedef struct{double x,z,yaw,tx,tz,t,peck,walk,flee;int plot,col;}Hen;
static Hen hens[80];static int nHens=0;
typedef struct{double x,z,yaw,hx,hz;char n[40];int visited;}Plot;
#define PMAXP 12
static Plot plots[PMAXP];static int nPlots=0;
static int peaceBuilt=0,pWater=0,pHarv=0,pGifts=0,basket[IT_COUNT],pTgt=-1,pTgtG=-1;
static double birdT=1,peaceT=0,swingT=0;
static char pPrompt[120];
static Mesh M_PSUN,M_PCONE,M_PJAR,M_PCAN,M_PHOE;
static const char*PLOTN[PMAXP]={"VYSHNYA","YABLUNKA","SONIASHNYK","KALYNA","BARVINOK","MALVA","CHORNOBRYVTSI","LYPA","HRUSHKA","VERBA","MAK","RUTA"};
static const char*GNAME[16]={"KAVUN","SHAMAN","BORSCH","DIDO","TOPOL","VARENYK","OSA","HRIB","BOTSMAN","KUM","LIS","BAMBUK","DOC","ZHUK","FERMER","SOVA"};
static const double SHIRTS[8][3]={{0.30,0.36,0.22},{0.86,0.86,0.82},{0.20,0.34,0.62},{0.62,0.18,0.16},{0.92,0.80,0.30},{0.26,0.26,0.28},{0.40,0.52,0.30},{0.60,0.66,0.72}};
static const char*GLINES[]={
  "Tomatoes this year? Like fists. Big fists.","My grandmother planted this cherry. It still knows me.",
  "Quiet, eh? You can hear the bees again.","Water in the evening, never at noon. Rule one.",
  "Dill grows anywhere. Dill is unstoppable.","Take a pear. Take two. They fall on my head anyway.",
  "Sit, have some tea. The samovar is still warm.","First summer in years I count bees, not drones.",
  "Potatoes are the real army. Underground, patient.","Mind the hives. The bees are still on duty.",
  "The nettles took the whole east side. We let them.","I dug a trench once. Now I dig for carrots. Better.",
  "Fill the can at the well, the crane does the work.","The cat runs this dacha. We only live here.",
  "Hear that? Orioles. They came back too.","Pick what's red. Leave what's green. Simple."};
#define NGL ((int)(sizeof GLINES/sizeof GLINES[0]))
static void pSay(Gard*g,const char*s){snprintf(g->line,sizeof g->line,"%s",s);g->lineT=4.5;}

/* ---- building helpers: a plot frame (origin + yaw) maps local metres to the world ---- */
static double pcX,pcZ,pcC,pcS,pcYaw;static int pcPlot;
static void plotFrame(int i){const Plot*p=&plots[i];pcX=p->x;pcZ=p->z;pcC=cos(p->yaw);pcS=sin(p->yaw);pcYaw=p->yaw;pcPlot=i;}
static void lw(double lx,double lz,double*wx,double*wz){*wx=pcX+pcC*lx+pcS*lz;*wz=pcZ-pcS*lx+pcC*lz;}
static void pStaticW(MB*mb,double wx,double wz,double yaw,double dy){const double g=terrainH(wx,wz);addStaticTo(mb,mC(2,mT(wx,g+dy,wz),mRY(yaw)),&PSTv,&nPST,&capPST);}
static void pStatic(MB*mb,double lx,double lz,double yaw,double dy){double wx,wz;lw(lx,lz,&wx,&wz);pStaticW(mb,wx,wz,pcYaw+yaw,dy);}
static void pBox(double lx,double lz,double hx,double hz,double yaw,double h){double wx,wz;lw(lx,lz,&wx,&wz);
  addCol((Coll){.k=1,.pc=1,.x=wx,.z=wz,.hx=hx,.hz=hz,.c=cos(pcYaw+yaw),.s=sin(pcYaw+yaw),.top=terrainH(wx,wz)+h});}
static void pCirc(double wx,double wz,double r,double h){addCol((Coll){.k=0,.pc=1,.x=wx,.z=wz,.r=r,.top=terrainH(wx,wz)+h});}
static PThing*pThing(int k,int it,double wx,double wz,double r){if(nPth>=PMAXT)return NULL;PThing*t=&pth[nPth++];memset(t,0,sizeof*t);
  t->k=k;t->it=it;t->plot=pcPlot;t->x=wx;t->z=wz;t->y=terrainH(wx,wz);t->r=r;t->ph=RNG()*TAU;return t;}
static void pSlot(PThing*t,double x,double y,double z){if(t->ns>=PSLOT)return;t->sp[t->ns][0]=(float)x;t->sp[t->ns][1]=(float)y;t->sp[t->ns][2]=(float)z;
  t->gr[t->ns]=(float)clampd(rr(0.55,1.6),0,1.2);t->ns++;}
static Col3 cjit(double r,double g,double b,double j){const double k=1+rr(-j,j);return CL(r*k,g*k,b*k);}
/* a clump of weeds / tall grass: thin two-sided blades */
static void weeds(MB*mb,double x,double z,double h,int n,Col3 c){
  for(int i=0;i<n;i++){const double a=RNG()*TAU,l=h*rr(0.6,1.2),bx=x+rr(-0.15,0.15),bz=z+rr(-0.15,0.15),lean=rr(0.1,0.45);
    const double tx=bx+sin(a)*lean*l,tz=bz+cos(a)*lean*l,wx=cos(a)*0.05,wz=-sin(a)*0.05;
    mbTri(mb,V(bx-wx,0,bz-wz),V(bx+wx,0,bz+wz),V(tx,l,tz),TX_FLAT,cjit(c.r,c.g,c.b,0.15),7,1,NULL,NULL);}}
static void flowerDots(MB*mb,double x,double y,double z,double r,int n,Col3 c){for(int i=0;i<n;i++){const int st=mb->n;mbOcta(mb,r,TX_FLAT,c);
  mbXf(mb,st,mT(x+rr(-0.2,0.2),y+rr(-0.15,0.2),z+rr(-0.2,0.2)));}}

/* ---- the buildings and plants ---- */
static void pHouse(double lx,double lz,const double*paint,int roofKind){
  MB mb;mbInit(&mb,32);const double hl=2.4,hw=1.9,wh=2.5;const Col3 pc=CL(paint[0],paint[1],paint[2]),wc=CL(0.95,0.95,0.92),gl=CL(0.16,0.2,0.24);
  const Col3 rc=roofKind==0?CL(0.42,0.62,0.48):roofKind==1?W1:CL(0.62,0.66,0.7);const int rt=roofKind==1?TX_ROOF:TX_FLAT;
  mbBox(&mb,-hl-0.1,-0.7,-hw-0.1,hl+0.1,0.4,hw+0.1,TX_CONC,CL(0.8,0.78,0.74),"b");
  mbBox(&mb,-hl,0.4,-hw,hl,wh,hw,TX_PLANK,pc,"b");
  /* front: door in the middle, a window each side; windows on the gables and the back */
  mbBox(&mb,-0.45,0.4,-hw-0.06,0.45,2.15,-hw+0.02,TX_PLANK,CL(0.5,0.36,0.26),"b");
  for(int s=-1;s<=1;s+=2){const double x=s*1.45;
    mbBox(&mb,x-0.55,1.05,-hw-0.08,x+0.55,2.0,-hw+0.02,TX_FLAT,wc,"b");mbBox(&mb,x-0.45,1.15,-hw-0.1,x+0.45,1.9,-hw,TX_FLAT,gl,NULL);
    mbBox(&mb,x-0.03,1.15,-hw-0.12,x+0.03,1.9,-hw-0.08,TX_FLAT,wc,NULL);
    mbBox(&mb,x-0.9,1.0,-hw-0.1,x-0.56,2.05,-hw-0.04,TX_FLAT,CL(0.18,0.36,0.66),NULL);mbBox(&mb,x+0.56,1.0,-hw-0.1,x+0.9,2.05,-hw-0.04,TX_FLAT,CL(0.18,0.36,0.66),NULL);
    mbBox(&mb,s*hl-0.05,1.05,-0.5,s*hl+0.05,1.95,0.5,TX_FLAT,wc,NULL);mbBox(&mb,fmin(s*hl+s*0.04,s*hl+s*0.07),1.15,-0.4,fmax(s*hl+s*0.04,s*hl+s*0.07),1.85,0.4,TX_FLAT,gl,NULL);}
  mbBox(&mb,-1.0,1.1,hw-0.02,0.0,1.9,hw+0.08,TX_FLAT,wc,NULL);mbBox(&mb,-0.92,1.18,hw+0.02,-0.08,1.82,hw+0.1,TX_FLAT,gl,NULL);
  /* gable roof */
  const double ry=wh+1.4,ex=hl+0.4,ez=hw+0.55;
  mbQuadN(&mb,V(-ex,wh-0.15,-ez),V(ex,wh-0.15,-ez),V(ex,ry,0),V(-ex,ry,0),rt,rc,V(0,0.8,-0.6),1);
  mbQuadN(&mb,V(-ex,wh-0.15,ez),V(ex,wh-0.15,ez),V(ex,ry,0),V(-ex,ry,0),rt,rc,V(0,0.8,0.6),1);
  for(int s=-1;s<=1;s+=2){V3 n=V(s,0,0);mbTri(&mb,V(s*hl,wh,-hw),V(s*hl,wh,hw),V(s*hl,ry-0.05,0),TX_PLANK,pc,7,0,&n,NULL);
    mbBox(&mb,s*hl-0.06,ry-0.9,-0.18,s*hl+0.06,ry-0.45,0.18,TX_FLAT,wc,NULL);}
  mbBox(&mb,1.1,wh,0.5,1.55,ry+0.6,0.95,TX_BRICK,W1,"b");
  /* porch: deck, posts, little roof, steps */
  mbBox(&mb,-1.6,0,-hw-1.5,1.6,0.38,-hw,TX_PLANK,CL(0.86,0.78,0.66),"b");
  mbBox(&mb,-0.6,0,-hw-1.9,0.6,0.19,-hw-1.5,TX_PLANK,CL(0.8,0.72,0.6),"b");
  for(int s=-1;s<=1;s+=2)mbBox(&mb,s*1.5-0.07,0.38,-hw-1.45,s*1.5+0.07,2.3,-hw-1.31,TX_PLANK,wc,NULL);
  mbQuadN(&mb,V(-1.8,2.3,-hw-1.7),V(1.8,2.3,-hw-1.7),V(1.8,2.55,-hw),V(-1.8,2.55,-hw),rt,rc,V(0,1,-0.3),1);
  mbBox(&mb,-1.55,0.38,-hw-1.48,-1.45,1.0,-hw-0.1,TX_PLANK,wc,NULL);mbBox(&mb,-1.55,0.95,-hw-1.48,-0.7,1.02,-hw-1.38,TX_PLANK,wc,NULL);
  /* overgrowth: ivy and hops up the walls, a wild grape over the porch roof, nettles and lopukh at the base */
  const Col3 iv=CL(0.24,0.52,0.2);
  for(int i=0;i<7;i++){const int side=(int)floor(RNG()*4);double x,z;if(side<2){x=rr(-hl,hl);z=side?hw+0.1:-hw-0.1;}else{x=side==2?hl+0.1:-hl-0.1;z=rr(-hw,hw);}
    const double y=rr(0.3,2.1),s=rr(0.35,0.7);lushBlob(&mb,x,y,z,s*0.8,s*1.2,s*0.8,cjit(iv.r,iv.g,iv.b,0.2),(int)(RNG()*999));}
  for(int i=0;i<3;i++)lushBlob(&mb,rr(-1.6,1.6),2.55,-hw-rr(0.3,1.4),rr(0.4,0.7),0.25,rr(0.4,0.7),cjit(0.3,0.58,0.22,0.15),(int)(RNG()*999));
  lushBlob(&mb,-ex+0.3,wh+0.3,-hw+0.4,0.7,0.5,0.9,cjit(0.26,0.5,0.2,0.1),(int)(RNG()*999));
  for(int i=0;i<14;i++){const double x=rr(-hl-0.4,hl+0.4),z=RNG()<0.5?rr(-hw-0.4,-hw-0.1):rr(hw+0.1,hw+0.5);if(fabs(x)<1.7&&z<0)continue;weeds(&mb,x,z,rr(0.5,1.2),5,CL(0.3,0.55,0.22));}
  pStatic(&mb,lx,lz,0,-0.05);
  pBox(lx,lz,hl+0.1,hw+0.1,0,wh+1.2);
  {double px=0,pz=-hw-0.75;double wx,wz;lw(lx+px,lz+pz,&wx,&wz);addCol((Coll){.k=1,.pc=1,.x=wx,.z=wz,.hx=1.6,.hz=0.75,.c=cos(pcYaw),.s=sin(pcYaw),.top=terrainH(wx,wz)+0.33});}
  /* the cat on the porch */
  {double wx,wz;lw(lx+0.9,lz-hw-0.9,&wx,&wz);PThing*t=pThing(PK_CAT,(int)floor(RNG()*3),wx,wz,0.3);if(t){t->y=terrainH(wx,wz)+0.33;t->aux=0;}}
}
static void pFence(double hx,double hz,double gate){
  const Col3 wood=CL(0.66,0.6,0.5),paintc=RNG()<0.5?CL(0.48,0.62,0.4):CL(0.88,0.86,0.8);
  for(int side=0;side<4;side++){const int alongX=side<2;const double half=alongX?hx:hz,fix=side==0?-hz:side==1?hz:side==2?-hx:hx;
    for(double t=-half;t<half-0.01;t+=2.0){const double t1=mind(half,t+2.0);if(side==0&&t1>-gate&&t<gate)continue;
      if(RNG()<0.08)continue; /* a gap where the fence fell */
      const double mid=(t+t1)/2,len=t1-t;MB mb;mbInit(&mb,32);const double lean=RNG()<0.15?rr(-0.25,0.25):0;
      mbBox(&mb,-len/2,0,-0.05,-len/2+0.1,1.15,0.05,TX_PLANK,wood,"b");
      mbBox(&mb,-len/2,0.35,-0.02,len/2,0.43,0.03,TX_PLANK,wood,NULL);mbBox(&mb,-len/2,0.85,-0.02,len/2,0.93,0.03,TX_PLANK,wood,NULL);
      for(double p=-len/2+0.25;p<len/2-0.05;p+=0.3)if(RNG()<0.9){const double ph=rr(0.95,1.1);mbBox(&mb,p-0.05,0.05,0.03,p+0.05,ph,0.06,TX_PLANK,paintc,"b");
        mbQuadN(&mb,V(p-0.05,ph,0.03),V(p+0.05,ph,0.03),V(p,ph+0.1,0.03),V(p,ph+0.1,0.03),TX_PLANK,paintc,V(0,0,1),1);}
      if(RNG()<0.45)lushBlob(&mb,rr(-len/2,len/2),rr(0.5,1.0),0.1,rr(0.4,0.8),rr(0.4,0.7),0.35,cjit(0.28,0.55,0.22,0.2),(int)(RNG()*999));
      for(int k=0;k<3;k++)weeds(&mb,rr(-len/2,len/2),rr(-0.3,0.3),rr(0.5,1.1),4,CL(0.32,0.56,0.22));
      if(lean!=0)mbXf(&mb,0,mRX(lean));
      double lx,lz,yaw;if(alongX){lx=mid;lz=fix;yaw=0;}else{lx=fix;lz=mid;yaw=M_PI/2;}
      pStatic(&mb,lx,lz,yaw,0);pBox(lx,lz,alongX?len/2:0.08,alongX?0.08:len/2,0,1.0);}}
  /* the gate, left swung open */
  MB mb;mbInit(&mb,32);const double gw=gate*0.95;mbBox(&mb,0,0.1,-0.03,gw,0.18,0.03,TX_PLANK,wood,NULL);mbBox(&mb,0,0.95,-0.03,gw,1.03,0.03,TX_PLANK,wood,NULL);
  for(double p=0.08;p<gw;p+=0.28)mbBox(&mb,p-0.05,0.05,0.03,p+0.05,1.12,0.06,TX_PLANK,paintc,NULL);
  mbXf(&mb,0,mRY(-1.9));pStatic(&mb,-gate,-hz,0,0);
}
static void pFruitTree(double lx,double lz,int it){
  double wx,wz;lw(lx,lz,&wx,&wz);MB mb;mbInit(&mb,32);const double h=rr(1.5,2.1),cr=it==IT_CHERRY?rr(1.3,1.7):rr(1.5,2.0);
  mbCyl(&mb,0,0,-0.3,h+0.4,0.16,0.11,6,TX_BARK,W1,0);
  for(int k=0;k<3;k++){const int st=mb.n;mbCyl(&mb,0,0,0,1.1,0.07,0.04,5,TX_BARK,W1,0);const double a=k*2.1+rr(-0.4,0.4);mbXf(&mb,st,mC(3,mT(0,h*0.8,0),mRY(a),mRZ(0.8)));}
  const double lc=it==IT_PEAR?0.9:it==IT_CHERRY?1.05:1;const Col3 leaf=CL(0.26*lc,0.54*lc,0.2);
  double bx[4],by[4],bz[4],br[4];int nb=it==IT_PEAR?3:4;
  for(int k=0;k<nb;k++){const double a=k*TAU/nb+rr(-0.5,0.5),d=k?cr*0.55:0;bx[k]=sin(a)*d;bz[k]=cos(a)*d;by[k]=h+cr*(k?rr(0.5,0.8):0.9)*(it==IT_PEAR?1.25:1);br[k]=cr*(k?rr(0.6,0.75):0.85);
    lushBlob(&mb,bx[k],by[k],bz[k],br[k],br[k]*(it==IT_PEAR?1.15:0.8),br[k],cjit(leaf.r,leaf.g,leaf.b,0.12),(int)(RNG()*999));}
  if(it==IT_CHERRY||it==IT_APPLE)for(int k=0;k<5;k++){const double a=RNG()*TAU;lushBlob(&mb,sin(a)*cr*0.9,h+cr*rr(0.6,1.1),cos(a)*cr*0.9,0.4,0.3,0.4,cjit(leaf.r*1.1,leaf.g*1.1,leaf.b,0.1),(int)(RNG()*999));}
  for(int k=0;k<4;k++)weeds(&mb,rr(-0.8,0.8),rr(-0.8,0.8),rr(0.3,0.8),4,CL(0.34,0.58,0.24));
  pStaticW(&mb,wx,wz,0,0);pCirc(wx,wz,0.25,h+1);
  PThing*t=pThing(PK_TREE,it,wx,wz,cr*0.8);if(!t)return;
  const int n=it==IT_CHERRY||it==IT_PLUM?PSLOT:14;
  for(int i=0;i<n;i++){const int k=(int)floor(RNG()*nb);double dx=rr(-1,1),dy=rr(-0.9,0.3),dz=rr(-1,1);const double l=hyp3(dx,dy,dz);dx/=l;dy/=l;dz/=l;
    const double ry=it==IT_PEAR?1.15:0.8;pSlot(t,bx[k]+dx*br[k]*0.95,by[k]+dy*br[k]*ry*0.95-0.05,bz[k]+dz*br[k]*0.95);}
}
static void pBush(double lx,double lz,int it){
  double wx,wz;lw(lx,lz,&wx,&wz);MB mb;mbInit(&mb,32);const double r=it==IT_RASPB?0.55:0.6;
  const Col3 c=it==IT_CURRANT?CL(0.22,0.46,0.2):it==IT_GOOSEB?CL(0.3,0.5,0.24):CL(0.3,0.56,0.24);
  double bx[3],by[3],bz[3];
  for(int k=0;k<3;k++){bx[k]=rr(-0.35,0.35);bz[k]=rr(-0.35,0.35);by[k]=it==IT_RASPB?rr(0.6,1.1):rr(0.4,0.65);
    lushBlob(&mb,bx[k],by[k],bz[k],r,it==IT_RASPB?r*1.3:r*0.85,r,cjit(c.r,c.g,c.b,0.12),(int)(RNG()*999));}
  if(it==IT_RASPB)for(int k=0;k<6;k++){const int st=mb.n;mbCyl(&mb,0,0,0,1.5,0.02,0.015,4,TX_BARK,CL(0.7,0.5,0.45),0);mbXf(&mb,st,mC(2,mRY(RNG()*TAU),mRZ(rr(0.1,0.4))));}
  pStaticW(&mb,wx,wz,0,0);
  PThing*t=pThing(PK_BUSH,it,wx,wz,0.7);if(!t)return;
  for(int i=0;i<14;i++){const int k=(int)floor(RNG()*3);double dx=rr(-1,1),dy=rr(-0.7,0.6),dz=rr(-1,1);const double l=hyp3(dx,dy,dz);dx/=l;dy/=l;dz/=l;
    const double ry=it==IT_RASPB?1.3:0.85;pSlot(t,bx[k]+dx*r*0.95,by[k]+dy*r*ry*0.95,bz[k]+dz*r*0.95);}
}
/* a raised bed of one crop, 3.2 x 1 m, along the local x axis */
static void pBed(double lx,double lz,double yaw,int it){
  MB mb;mbInit(&mb,32);const double L=1.6,Wd=0.5;const Col3 wood=CL(0.62,0.52,0.4);
  mbBox(&mb,-L,-0.3,-Wd,L,0.18,Wd,TX_PLOW,CL(0.8,0.72,0.66),"b");
  mbBox(&mb,-L-0.05,-0.3,-Wd-0.05,L+0.05,0.24,-Wd,TX_PLANK,wood,"b");mbBox(&mb,-L-0.05,-0.3,Wd,L+0.05,0.24,Wd+0.05,TX_PLANK,wood,"b");
  mbBox(&mb,-L-0.05,-0.3,-Wd,-L,0.24,Wd,TX_PLANK,wood,"b");mbBox(&mb,L,-0.3,-Wd,L+0.05,0.24,Wd,TX_PLANK,wood,"b");
  double sl[PSLOT][3];int ns=0;const Col3 lf=CL(0.3,0.58,0.24);
  const int rows=(it==IT_PUMPKIN||it==IT_MELON||it==IT_CORN||it==IT_SEEDS)?1:2,per=it==IT_PUMPKIN||it==IT_MELON?3:it==IT_CABBAGE?4:it==IT_SEEDS?5:6;
  for(int r=0;r<rows;r++)for(int i=0;i<per;i++){const double x=-L+(i+0.5)*(2*L/per)+rr(-0.06,0.06),z=rows==1?rr(-0.05,0.05):(r?0.24:-0.24)+rr(-0.04,0.04),y=0.18;
    switch(it){
      case IT_STRAWB:lushBlob(&mb,x,y+0.08,z,0.16,0.08,0.16,cjit(0.26,0.56,0.22,0.1),i*7+r);sl[ns][0]=x+0.08;sl[ns][1]=y+0.05;sl[ns][2]=z-0.1;break;
      case IT_TOMATO:mbBox(&mb,x-0.015,y,z-0.015,x+0.015,y+1.2,z+0.015,TX_PLANK,wood,NULL);lushBlob(&mb,x,y+0.45,z,0.22,0.3,0.22,cjit(lf.r,lf.g,lf.b,0.1),i*7+r);
        lushBlob(&mb,x,y+0.9,z,0.18,0.26,0.18,cjit(lf.r,lf.g,lf.b,0.1),i*7+r+3);sl[ns][0]=x+rr(-0.12,0.12);sl[ns][1]=y+rr(0.35,0.85);sl[ns][2]=z-0.2;break;
      case IT_CUKE:lushBlob(&mb,x,y+0.5,z,0.2,0.45,0.14,cjit(0.28,0.56,0.22,0.1),i*7+r);sl[ns][0]=x+rr(-0.1,0.1);sl[ns][1]=y+rr(0.3,0.7);sl[ns][2]=z+(z<0?-0.16:0.16);break;
      case IT_CABBAGE:lushBlob(&mb,x,y+0.07,z,0.34,0.1,0.34,cjit(0.4,0.64,0.42,0.1),i*7+r);sl[ns][0]=x;sl[ns][1]=y+0.17;sl[ns][2]=z;break;
      case IT_CARROT:case IT_BEET:weeds(&mb,x,z,it==IT_CARROT?0.4:0.3,5,it==IT_CARROT?CL(0.34,0.66,0.24):CL(0.3,0.42,0.22));sl[ns][0]=x;sl[ns][1]=y+0.01;sl[ns][2]=z;break;
      case IT_POTATO:lushBlob(&mb,x,y+0.25,z,0.25,0.25,0.22,cjit(0.3,0.52,0.24,0.1),i*7+r);flowerDots(&mb,x,y+0.48,z,0.03,3,CL(0.9,0.88,0.95));
        sl[ns][0]=x+0.15;sl[ns][1]=y+0.02;sl[ns][2]=z-0.12;break;
      case IT_PUMPKIN:case IT_MELON:for(int k=0;k<4;k++)lushBlob(&mb,x+rr(-0.4,0.4),y+0.06,z+rr(-0.4,0.4),0.28,0.1,0.28,cjit(0.28,0.54,0.22,0.12),i*9+k);
        sl[ns][0]=x;sl[ns][1]=y+0.08;sl[ns][2]=z;break;
      case IT_PEPPER:lushBlob(&mb,x,y+0.25,z,0.18,0.24,0.18,cjit(0.24,0.5,0.2,0.1),i*7+r);sl[ns][0]=x+rr(-0.1,0.1);sl[ns][1]=y+0.22;sl[ns][2]=z-0.16;break;
      case IT_CORN:mbBox(&mb,x-0.025,y,z-0.025,x+0.025,y+1.9,z+0.025,TX_FLAT,CL(0.5,0.68,0.3),NULL);
        for(int k=0;k<5;k++){const double a=RNG()*TAU,hy=y+0.4+k*0.3;mbTri(&mb,V(x,hy,z),V(x,hy+0.08,z),V(x+sin(a)*0.55,hy+0.25,z+cos(a)*0.55),TX_FLAT,CL(0.4,0.64,0.26),7,1,NULL,NULL);}
        mbTri(&mb,V(x,y+1.9,z),V(x+0.08,y+2.15,z),V(x-0.08,y+2.15,z),TX_FLAT,CL(0.85,0.75,0.45),7,1,NULL,NULL);
        sl[ns][0]=x+0.06;sl[ns][1]=y+1.0;sl[ns][2]=z;break;
      default: /* sunflowers */
        mbCyl(&mb,x,z,y,y+2.1,0.04,0.03,5,TX_FLAT,CL(0.42,0.6,0.26),0);
        for(int k=0;k<4;k++){const double a=k*1.6+RNG(),hy=y+0.5+k*0.35;mbTri(&mb,V(x,hy,z),V(x+sin(a)*0.35,hy+0.1,z+cos(a)*0.35),V(x+sin(a+0.6)*0.3,hy-0.1,z+cos(a+0.6)*0.3),TX_FLAT,CL(0.34,0.58,0.22),7,1,NULL,NULL);}
        sl[ns][0]=x;sl[ns][1]=y+2.15;sl[ns][2]=z-0.06;break;}
    ns++;}
  if(it!=IT_SEEDS)for(int k=0;k<4;k++)weeds(&mb,rr(-L,L),rr(-Wd,Wd),rr(0.2,0.5),3,CL(0.36,0.6,0.26));
  double wx,wz;lw(lx,lz,&wx,&wz);const double gy=pcYaw+yaw,c=cos(gy),s=sin(gy);pStaticW(&mb,wx,wz,gy,0);
  PThing*t=pThing(PK_BED,it,wx,wz,L*0.9);if(!t)return;t->aux=gy;
  for(int i=0;i<ns;i++)pSlot(t,c*sl[i][0]+s*sl[i][2],sl[i][1],-s*sl[i][0]+c*sl[i][2]);
  addCol((Coll){.k=1,.pc=1,.x=wx,.z=wz,.hx=L+0.05,.hz=Wd+0.05,.c=c,.s=s,.top=terrainH(wx,wz)+0.22});
}
static void pFlowerBed(double lx,double lz){
  MB mb;mbInit(&mb,32);static const double FC[6][3]={{0.95,0.5,0.7},{0.98,0.6,0.1},{0.92,0.2,0.2},{0.98,0.9,0.95},{0.6,0.4,0.9},{0.98,0.85,0.2}};
  for(int i=0;i<9;i++){const double x=rr(-1.2,1.2),z=rr(-0.4,0.4);const double*f=FC[(int)floor(RNG()*6)];
    if(RNG()<0.35){mbCyl(&mb,x,z,0,rr(1.3,1.9),0.025,0.02,4,TX_FLAT,CL(0.36,0.58,0.24),0);for(int k=0;k<5;k++){const int st=mb.n;mbOcta(&mb,0.07,TX_FLAT,CL(f[0],f[1],f[2]));mbXf(&mb,st,mT(x+rr(-0.06,0.06),rr(0.6,1.7),z+rr(-0.06,0.06)));}}
    else{lushBlob(&mb,x,0.18,z,0.2,0.18,0.2,cjit(0.28,0.56,0.22,0.1),i*13);flowerDots(&mb,x,0.32,z,0.05,5,CL(f[0],f[1],f[2]));}}
  pStatic(&mb,lx,lz,0,0);
}
static void pWell(double lx,double lz){
  /* a crane well (zhuravel): log box, a forked post, a long sweep with a bucket on one end and a stone on the other */
  double wx,wz;lw(lx,lz,&wx,&wz);MB mb;mbInit(&mb,32);const Col3 lg=CL(0.8,0.72,0.62);
  for(int k=0;k<4;k++){const double y=k*0.22;mbBox(&mb,-0.6,y,-0.6,0.6,y+0.2,-0.45,TX_BARK,lg,NULL);mbBox(&mb,-0.6,y,0.45,0.6,y+0.2,0.6,TX_BARK,lg,NULL);
    mbBox(&mb,-0.6,y+0.1,-0.45,-0.45,y+0.3,0.45,TX_BARK,lg,NULL);mbBox(&mb,0.45,y+0.1,-0.45,0.6,y+0.3,0.45,TX_BARK,lg,NULL);}
  mbBox(&mb,-0.45,0.4,-0.45,0.45,0.45,0.45,TX_FLAT,CL(0.12,0.16,0.2),NULL);
  mbCyl(&mb,3.6,0,-0.3,3.6,0.14,0.11,6,TX_BARK,W1,0);
  {const int st=mb.n;mbCyl(&mb,0,0,-2.2,4.2,0.07,0.05,5,TX_BARK,W1,1);mbXf(&mb,st,mC(2,mT(3.6,3.5,0),mRZ(M_PI/2-0.5)));}
  {const double ex=3.6-4.2*cos(0.5),ey=3.5+4.2*sin(0.5);mbBox(&mb,ex-0.01,0.95,-0.01,ex+0.01,ey,0.01,TX_FLAT,CL(0.5,0.45,0.35),NULL);
    mbCyl(&mb,ex,0,0.7,0.98,0.16,0.19,7,TX_FLAT,CL(0.5,0.55,0.6),1);
    const double sx=3.6+2.2*cos(0.5),sy=3.5-2.2*sin(0.5);const int st=mb.n;mbIco(&mb,0.3,TX_CONC,W1);mbXf(&mb,st,mT(sx,sy-0.2,0));}
  for(int k=0;k<6;k++)weeds(&mb,rr(-1,1),rr(-1,1),rr(0.4,0.9),4,CL(0.32,0.56,0.22));
  pStaticW(&mb,wx,wz,pcYaw+M_PI,0);pCirc(wx,wz,0.75,0.9);{double px,pz;lw(lx-3.6,lz,&px,&pz);pCirc(px,pz,0.18,3.6);}
  pThing(PK_WELL,0,wx,wz,0.8);
}
static void pTable(double lx,double lz){
  double wx,wz;lw(lx,lz,&wx,&wz);MB mb;mbInit(&mb,32);const Col3 wd=CL(0.72,0.6,0.46);
  mbBox(&mb,-0.8,0.72,-0.45,0.8,0.78,0.45,TX_PLANK,wd,NULL);mbBox(&mb,-0.82,0.78,-0.47,0.82,0.79,0.47,TX_FLAT,CL(0.95,0.93,0.88),NULL);
  for(double x=-0.7;x<0.75;x+=0.35)mbBox(&mb,x-0.04,0.785,-0.48,x+0.04,0.795,0.48,TX_FLAT,CL(0.82,0.14,0.12),NULL);
  for(int sx=-1;sx<=1;sx+=2)for(int sz=-1;sz<=1;sz+=2)mbBox(&mb,sx*0.7-0.04,0,sz*0.35-0.04,sx*0.7+0.04,0.72,sz*0.35+0.04,TX_PLANK,wd,"b");
  for(int sz=-1;sz<=1;sz+=2){mbBox(&mb,-0.8,0.42,sz*0.75-0.14,0.8,0.47,sz*0.75+0.14,TX_PLANK,wd,NULL);mbBox(&mb,-0.7,0,sz*0.75-0.04,-0.62,0.42,sz*0.75+0.04,TX_PLANK,wd,"b");mbBox(&mb,0.62,0,sz*0.75-0.04,0.7,0.42,sz*0.75+0.04,TX_PLANK,wd,"b");}
  /* samovar, cups, a bowl of apples */
  const Col3 br=CL(0.86,0.62,0.26);mbCyl(&mb,0.2,0,0.79,0.86,0.1,0.13,8,TX_FLAT,br,1);mbCyl(&mb,0.2,0,0.86,1.12,0.15,0.17,8,TX_FLAT,br,1);mbCyl(&mb,0.2,0,1.12,1.2,0.12,0.06,8,TX_FLAT,br,1);
  mbBox(&mb,0.03,0.95,-0.015,0.08,0.98,0.015,TX_FLAT,br,NULL);mbCyl(&mb,0.2,0,1.2,1.28,0.05,0.06,6,TX_FLAT,CL(0.95,0.95,0.95),1);
  for(int k=0;k<3;k++)mbCyl(&mb,-0.2-k*0.2,(k-1)*0.22,0.79,0.86,0.04,0.045,6,TX_FLAT,CL(0.95,0.95,0.98),1);
  mbCyl(&mb,-0.45,0.25,0.79,0.86,0.12,0.16,8,TX_FLAT,CL(0.4,0.6,0.85),1);flowerDots(&mb,-0.45,0.88,0.25,0.045,5,CL(0.85,0.2,0.12));
  pStaticW(&mb,wx,wz,pcYaw,0);pBox(lx,lz,0.82,0.47,0,0.79);
  PThing*t=pThing(PK_TABLE,0,wx,wz,1.0);if(t){t->sp[0][0]=(float)(cos(pcYaw)*0.2);t->sp[0][2]=(float)(-sin(pcYaw)*0.2);}
}
static void pBench(double lx,double lz,double yaw,int swing){
  double wx,wz;lw(lx,lz,&wx,&wz);MB mb;mbInit(&mb,32);const Col3 wd=CL(0.7,0.58,0.44);
  if(swing){ /* a swing bench under a frame */
    for(int s=-1;s<=1;s+=2){const int st=mb.n;mbBox(&mb,-0.05,0,-0.05,0.05,2.3,0.05,TX_PLANK,wd,"b");mbXf(&mb,st,mC(2,mT(s*1.0,0,-0.5),mRX(-0.22)));
      const int s2=mb.n;mbBox(&mb,-0.05,0,-0.05,0.05,2.3,0.05,TX_PLANK,wd,"b");mbXf(&mb,s2,mC(2,mT(s*1.0,0,0.5),mRX(0.22)));}
    mbBox(&mb,-1.1,2.22,-0.06,1.1,2.32,0.06,TX_PLANK,wd,NULL);
    mbQuadN(&mb,V(-1.2,2.5,-0.7),V(1.2,2.5,-0.7),V(1.2,2.35,0.7),V(-1.2,2.35,0.7),TX_FLAT,CL(0.86,0.3,0.24),V(0,1,0.1),1);
  }else{
    mbBox(&mb,-0.9,0.42,-0.2,0.9,0.47,0.2,TX_PLANK,wd,NULL);mbBox(&mb,-0.9,0.5,0.17,0.9,0.85,0.22,TX_PLANK,wd,NULL);
    for(int s=-1;s<=1;s+=2)mbBox(&mb,s*0.75-0.05,0,-0.18,s*0.75+0.05,0.42,0.18,TX_PLANK,wd,"b");}
  pStaticW(&mb,wx,wz,pcYaw+yaw,0);
  PThing*t=pThing(swing?PK_SWING:PK_BENCH,0,wx,wz,0.8);if(t)t->aux=pcYaw+yaw;
  if(!swing)pBox(lx,lz,0.9,0.2,yaw,0.47);
}
static void pHives(double lx,double lz){
  static const double HC[4][3]={{0.95,0.82,0.3},{0.4,0.62,0.86},{0.9,0.9,0.86},{0.5,0.74,0.4}};
  for(int i=0;i<3;i++){double wx,wz;lw(lx+i*1.1,lz+rr(-0.2,0.2),&wx,&wz);MB mb;mbInit(&mb,32);const double*c=HC[(int)floor(RNG()*4)];
    mbBox(&mb,-0.3,0,-0.25,0.3,0.25,0.25,TX_PLANK,CL(0.6,0.5,0.4),"b");mbBox(&mb,-0.28,0.25,-0.24,0.28,0.85,0.24,TX_FLAT,CL(c[0],c[1],c[2]),NULL);
    mbBox(&mb,-0.34,0.85,-0.3,0.34,0.92,0.3,TX_FLAT,CL(0.6,0.62,0.66),NULL);mbBox(&mb,-0.12,0.3,-0.26,0.12,0.33,-0.24,TX_FLAT,CL(0.1,0.08,0.06),NULL);
    pStaticW(&mb,wx,wz,pcYaw+rr(-0.2,0.2),0);pCirc(wx,wz,0.35,0.92);PThing*t=pThing(PK_HIVE,IT_HONEY,wx,wz,0.45);if(t)t->cd=rr(0,10);}
}
static void pCoop(double lx,double lz){
  double wx,wz;lw(lx,lz,&wx,&wz);MB mb;mbInit(&mb,32);const Col3 wd=CL(0.7,0.6,0.48);
  mbBox(&mb,-0.8,0.3,-0.6,0.8,1.4,0.6,TX_PLANK,wd,NULL);for(int s=-1;s<=1;s+=2)for(int t=-1;t<=1;t+=2)mbBox(&mb,s*0.75-0.05,0,t*0.55-0.05,s*0.75+0.05,0.3,t*0.55+0.05,TX_PLANK,wd,"b");
  mbQuadN(&mb,V(-0.95,1.3,-0.75),V(0.95,1.3,-0.75),V(0.95,1.8,0),V(-0.95,1.8,0),TX_ROOF,W1,V(0,1,-0.6),1);mbQuadN(&mb,V(-0.95,1.3,0.75),V(0.95,1.3,0.75),V(0.95,1.8,0),V(-0.95,1.8,0),TX_ROOF,W1,V(0,1,0.6),1);
  for(int s=-1;s<=1;s+=2){V3 n=V(s,0,0);mbTri(&mb,V(s*0.8,1.4,-0.6),V(s*0.8,1.4,0.6),V(s*0.8,1.8,0),TX_PLANK,wd,7,0,&n,NULL);}
  mbBox(&mb,-0.2,0.6,-0.62,0.2,1.0,-0.6,TX_FLAT,CL(0.1,0.08,0.06),NULL);
  {const int st=mb.n;mbBox(&mb,-0.15,0,-0.02,0.15,0.9,0.02,TX_PLANK,wd,NULL);mbXf(&mb,st,mC(2,mT(0,0,-0.62),mRX(-1.1)));}
  mbBox(&mb,-0.8,0,-0.6,0.8,0.02,0.6,TX_HAY,W1,NULL);
  pStaticW(&mb,wx,wz,pcYaw,0);pBox(lx,lz,0.8,0.6,0,1.6);
  PThing*t=pThing(PK_COOP,IT_EGG,wx,wz,0.9);if(t)t->aux=2;
  const int nh=3+(int)floor(RNG()*3);for(int i=0;i<nh&&nHens<80;i++){Hen*h=&hens[nHens++];memset(h,0,sizeof*h);double hx,hz;lw(lx+rr(-2,2),lz-rr(1.2,3),&hx,&hz);
    h->x=h->tx=hx;h->z=h->tz=hz;h->yaw=RNG()*TAU;h->plot=pcPlot;h->col=(int)floor(RNG()*3);h->t=RNG()*3;}
}
static void pGreenhouse(double lx,double lz,int it){
  /* a film tunnel, ends open, a few panels torn */
  MB mb;mbInit(&mb,32);const double L=1.8,R=1.3;const Col3 fc=CL(0.86,0.92,0.94),fr=CL(0.75,0.78,0.8);
  for(int i=0;i<8;i++){const double a0=i*M_PI/8,a1=(i+1)*M_PI/8;
    for(int s=0;s<2;s++){const double z0=-L+s*L,z1=z0+L;if(RNG()<0.12)continue;
      mbQuadN(&mb,V(cos(a0)*R,sin(a0)*R*1.4,z0),V(cos(a1)*R,sin(a1)*R*1.4,z0),V(cos(a1)*R,sin(a1)*R*1.4,z1),V(cos(a0)*R,sin(a0)*R*1.4,z1),TX_FLAT,fc,V(cos((a0+a1)/2),sin((a0+a1)/2),0),1);}}
  for(int k=0;k<3;k++){const double z=-L+k*L;for(int i=0;i<8;i++){const double a0=i*M_PI/8,a1=(i+1)*M_PI/8;mbBox(&mb,fmin(cos(a0),cos(a1))*R-0.03,fmin(sin(a0),sin(a1))*R*1.4-0.03,z-0.03,fmax(cos(a0),cos(a1))*R+0.03,fmax(sin(a0),sin(a1))*R*1.4+0.03,z+0.03,TX_FLAT,fr,NULL);}}
  lushBlob(&mb,R*0.8,R*0.6,-L*0.5,0.5,0.7,0.6,cjit(0.28,0.54,0.22,0.1),(int)(RNG()*99));
  pStatic(&mb,lx,lz,0,0);
  for(int s=-1;s<=1;s+=2){double wx,wz;lw(lx+s*R,lz,&wx,&wz);addCol((Coll){.k=1,.pc=1,.x=wx,.z=wz,.hx=0.06,.hz=L,.c=cos(pcYaw),.s=sin(pcYaw),.top=terrainH(wx,wz)+1.2});}
  pBed(lx,lz,M_PI/2,it);
}
static void pDecor(double lx,double lz,int kind){
  MB mb;mbInit(&mb,32);const Col3 wd=CL(0.66,0.56,0.44);double r=0.5,h=1;
  switch(kind){
    case 0: /* outhouse */
      mbBox(&mb,-0.5,0,-0.5,0.5,2.0,0.5,TX_PLANK,wd,"b");mbQuadN(&mb,V(-0.6,2.15,-0.65),V(0.6,2.15,-0.65),V(0.6,1.95,0.65),V(-0.6,1.95,0.65),TX_ROOF,CL(0.7,0.7,0.7),V(0,1,-0.1),1);
      mbBox(&mb,-0.08,1.55,-0.52,0.08,1.7,-0.5,TX_FLAT,CL(0.1,0.08,0.06),NULL);r=0.55;h=2;break;
    case 1: /* woodpile */
      for(int k=0;k<14;k++){const int st=mb.n;mbCyl(&mb,0,0,-0.5,0.5,0.1,0.1,6,TX_BARK,CL(0.85,0.75,0.62),1);mbXf(&mb,st,mC(2,mT(-0.6+(k%5)*0.24+(k/5)*0.12,0.1+(k/5)*0.19,0),mRX(M_PI/2)));}
      mbQuadN(&mb,V(-0.8,1.0,-0.6),V(0.8,1.0,-0.6),V(0.8,0.85,0.6),V(-0.8,0.85,0.6),TX_ROOF,CL(0.6,0.6,0.6),V(0,1,-0.1),1);
      for(int s=-1;s<=1;s+=2){mbBox(&mb,s*0.78-0.04,0,0.55,s*0.78+0.04,0.95,0.62,TX_PLANK,wd,"b");}r=0.7;h=0.7;break;
    case 2:{ /* clothesline with washing */
      for(int s=-1;s<=1;s+=2){mbBox(&mb,s*1.8-0.04,0,-0.04,s*1.8+0.04,1.9,0.04,TX_PLANK,wd,"b");}mbBox(&mb,-1.8,1.8,-0.005,1.8,1.81,0.005,TX_FLAT,CL(0.9,0.9,0.9),NULL);
      static const double CC[5][3]={{0.95,0.95,0.95},{0.3,0.45,0.75},{0.85,0.25,0.22},{0.95,0.85,0.3},{0.4,0.45,0.3}};
      for(double x=-1.5;x<1.5;x+=rr(0.6,0.9)){const double*c=CC[(int)floor(RNG()*5)],w=rr(0.3,0.5),hh2=rr(0.4,0.8);mbQuadN(&mb,V(x,1.8,0),V(x+w,1.8,0),V(x+w,1.8-hh2,0.02),V(x,1.8-hh2,0.02),TX_FLAT,CL(c[0],c[1],c[2]),V(0,0,1),1);}
      r=0;break;}
    case 3: /* scarecrow */
      mbBox(&mb,-0.04,0,-0.04,0.04,2.0,0.04,TX_PLANK,wd,"b");mbBox(&mb,-0.7,1.45,-0.03,0.7,1.52,0.03,TX_PLANK,wd,NULL);
      mbBox(&mb,-0.28,0.9,-0.12,0.28,1.55,0.12,TX_FLAT,CL(0.3,0.42,0.72),NULL);mbBox(&mb,-0.6,1.38,-0.08,0.6,1.55,0.08,TX_FLAT,CL(0.3,0.42,0.72),NULL);
      {const int st=mb.n;mbIco(&mb,0.17,TX_HAY,W1);mbXf(&mb,st,mT(0,1.75,0));}mbCyl(&mb,0,0,1.86,1.88,0.32,0.32,8,TX_HAY,W1,1);mbCyl(&mb,0,0,1.88,2.02,0.15,0.13,8,TX_HAY,W1,1);
      r=0;break;
    case 4: /* rain barrel and a wheelbarrow */
      mbCyl(&mb,0,0,0,0.9,0.32,0.3,8,TX_FLAT,CL(0.3,0.45,0.72),1);mbCyl(&mb,0,0,0.88,0.9,0.28,0.28,8,TX_FLAT,CL(0.2,0.3,0.4),1);
      {const int st=mb.n;mbBox(&mb,-0.3,0.3,-0.4,0.3,0.6,0.4,TX_FLAT,CL(0.4,0.5,0.45),NULL);mbCyl(&mb,0,0.55,0.05,0.25,0.2,0.2,6,TX_DRONE,W1,1);
        for(int s=-1;s<=1;s+=2){mbBox(&mb,s*0.25-0.02,0.45,0.4,s*0.25+0.02,0.5,1.1,TX_PLANK,wd,NULL);}mbXf(&mb,st,mC(2,mT(1.0,0,0.3),mRY(0.7)));}
      r=0.4;h=0.9;break;
    default: /* banya: a little log sauna with a stovepipe */
      for(int k=0;k<9;k++){mbBox(&mb,-1.2,k*0.24,-1.0,1.2,k*0.24+0.24,-0.85,TX_BARK,CL(0.85,0.72,0.58),NULL);mbBox(&mb,-1.2,k*0.24,0.85,1.2,k*0.24+0.24,1.0,TX_BARK,CL(0.85,0.72,0.58),NULL);
        mbBox(&mb,-1.2,k*0.24+0.12,-0.85,-1.05,k*0.24+0.36,0.85,TX_BARK,CL(0.85,0.72,0.58),NULL);mbBox(&mb,1.05,k*0.24+0.12,-0.85,1.2,k*0.24+0.36,0.85,TX_BARK,CL(0.85,0.72,0.58),NULL);}
      mbQuadN(&mb,V(-1.4,2.1,-1.2),V(1.4,2.1,-1.2),V(1.4,2.9,0),V(-1.4,2.9,0),TX_ROOF,W1,V(0,1,-0.6),1);mbQuadN(&mb,V(-1.4,2.1,1.2),V(1.4,2.1,1.2),V(1.4,2.9,0),V(-1.4,2.9,0),TX_ROOF,W1,V(0,1,0.6),1);
      for(int s=-1;s<=1;s+=2){V3 n=V(s,0,0);mbTri(&mb,V(s*1.2,2.15,-1),V(s*1.2,2.15,1),V(s*1.2,2.85,0),TX_BARK,CL(0.85,0.72,0.58),7,0,&n,NULL);}
      mbBox(&mb,-0.35,0,-1.02,0.35,1.7,-0.98,TX_PLANK,CL(0.5,0.38,0.28),NULL);mbCyl(&mb,0.7,0.4,2.4,3.3,0.08,0.08,6,TX_DRONE,W1,1);
      r=1.25;h=2.2;
      pStatic(&mb,lx,lz,0,0);pBox(lx,lz,1.2,1.0,0,h);return;}
  for(int k=0;k<5;k++)weeds(&mb,rr(-0.8,0.8),rr(-0.8,0.8),rr(0.4,1.0),4,CL(0.32,0.56,0.22));
  pStatic(&mb,lx,lz,0,0);if(r>0){double wx,wz;lw(lx,lz,&wx,&wz);pCirc(wx,wz,r,h);}
}
static void pGardener(double lx,double lz){
  if(nGard>=PMAXG){return;}Gard*g=&gard[nGard];memset(g,0,sizeof*g);lw(lx,lz,&g->x,&g->z);g->tx=g->x;g->tz=g->z;g->yaw=RNG()*TAU;g->plot=pcPlot;
  g->shirt=(int)floor(RNG()*8);g->hat=(int)floor(RNG()*4);g->tool=(int)floor(RNG()*3);g->target=-1;g->name=(nGard*7+3)%16;g->want=-1;g->t=RNG()*3;nGard++;}

static int plotOK(double x,double z,double hx,double hz){
  for(double dz=-hz-1;dz<=hz+1;dz+=1)for(double dx=-hx-1;dx<=hx+1;dx+=1){const double px=x+dx,pz=z+dz;const int c=cellAt(px,pz);
    if(c<0||ctype[c]==T_TRENCH||ctype[c]==T_ROAD||ctype[c]==T_FOREST)return 0;
    const IList*l=colsNear(px,pz);for(int i=0;i<l->n;i++)if(insideCol(&cols[l->v[i]],px,pz,1.2))return 0;
    if(waterLevelAt(px,pz)>terrainH(px,pz)-0.6)return 0;}
  double lo=1e9,hi=-1e9;for(double dz=-hz;dz<=hz;dz+=2)for(double dx=-hx;dx<=hx;dx+=2){const double h=terrainH(x+dx,z+dz);lo=mind(lo,h);hi=maxd(hi,h);}
  return hi-lo<1.8;
}
static void critterSpawn(void);
static void peaceBuild(void){
  if(peaceBuilt){return;}peaceBuilt=1;
  const uint32_t saved=rngState;rngSeed(19910824);
  /* pick dacha plots: open land, no trenches, roads, tree lines, wrecks or water */
  nPlots=0;
  for(int tries=0;tries<4000&&nPlots<PMAXP;tries++){
    const double x=rr(14,WORLD-14),z=rr(14,WORLD-14),hx=8,hz=7;int ok=1;
    for(int i=0;i<nPlots;i++)if(hyp2(x-plots[i].x,z-plots[i].z)<26){ok=0;break;}
    if(!ok||hyp2(x-spawnX,z-spawnZ)<14)continue;
    if(!plotOK(x,z,maxd(hx,hz),maxd(hx,hz)))continue;
    Plot*p=&plots[nPlots];p->x=x;p->z=z;p->hx=hx;p->hz=hz;p->yaw=floor(RNG()*4)*M_PI/2+rr(-0.12,0.12);snprintf(p->n,sizeof p->n,"DACHA \"%s\"",PLOTN[nPlots]);nPlots++;}
  static const double PAINT[6][3]={{0.46,0.64,0.86},{0.5,0.74,0.5},{0.95,0.85,0.5},{0.9,0.66,0.6},{0.9,0.9,0.86},{0.62,0.5,0.4}};
  static const int TREES[5]={IT_APPLE,IT_PEAR,IT_CHERRY,IT_PLUM,IT_APRICOT},BUSHES[3]={IT_RASPB,IT_CURRANT,IT_GOOSEB};
  static const int CROPS[11]={IT_STRAWB,IT_TOMATO,IT_CUKE,IT_CABBAGE,IT_CARROT,IT_BEET,IT_POTATO,IT_PUMPKIN,IT_PEPPER,IT_CORN,IT_MELON};
  for(int pi=0;pi<nPlots;pi++){
    plotFrame(pi);const Plot*p=&plots[pi];const double hx=p->hx,hz=p->hz;
    pFence(hx,hz,1.1);
    pHouse(-hx+3.2,hz-2.6,PAINT[(int)floor(RNG()*6)],(int)floor(RNG()*3));
    pFlowerBed(-hx+1.6,-0.3);
    /* beds in rows on the sunny half */
    const int nb=3+(int)floor(RNG()*3);for(int i=0;i<nb;i++){const int it=CROPS[(int)floor(RNG()*11)];pBed(1.8+(i%2)*3.9,-hz+1.6+(i/2)*1.9,0,it);}
    /* fruit trees at the back and along the side */
    const int nt=3+(int)floor(RNG()*2);for(int i=0;i<nt;i++)pFruitTree(-1.0+(i+0.5)*(7.4/nt)+rr(-0.4,0.4),rr(4.0,5.6),TREES[(int)floor(RNG()*5)]);
    /* berry bushes along the left fence */
    for(int i=0;i<2;i++)pBush(-hx+0.9,-hz+1.3+i*1.5,BUSHES[(int)floor(RNG()*3)]);
    pBush(1.2,-hz+0.8,BUSHES[(int)floor(RNG()*3)]);
    /* sunflowers along the front fence */
    pBed(-hx+4.6,-hz+0.9,0,IT_SEEDS);
    pTable(-1.0,0.8);
    pBench(2.4,1.2,0,(int)(RNG()<0.4));
    if(pi%2==0)pWell(-3.0,-3.0);else pDecor(-1.6,-2.4,4);
    if(pi%4==3)pDecor(hx-2.2,0.8,5);else if(pi%3!=1)pHives(hx-3.2,0.2);else pGreenhouse(hx-2.0,0.9,RNG()<0.5?IT_TOMATO:IT_CUKE);
    if(pi%2==1)pCoop(-hx+2.2,-1.9);else pDecor(-hx+2.2,-1.9,1);
    pDecor(hx-0.9,hz-0.9,0);
    if(RNG()<0.6)pDecor(3.75,-hz+5.3,3);
    if(RNG()<0.5)pDecor(-0.5,2.7,2);
    /* tall grass and nettles everywhere the gardeners lost the fight */
    {MB mb;mbInit(&mb,32);for(int k=0;k<40;k++){const double x=rr(-hx,hx),z=rr(-hz,hz);weeds(&mb,x,z,rr(0.3,1.1),4,cjit(0.34,0.58,0.24,0.1));}
      for(int k=0;k<12;k++){const double x=rr(-hx,hx),z=rr(-hz,hz);lushBlob(&mb,x,0.15,z,0.3,0.25,0.3,cjit(0.3,0.54,0.22,0.12),k);
        if(RNG()<0.5)flowerDots(&mb,x,0.4,z,0.04,4,RNG()<0.5?CL(0.98,0.98,0.95):CL(0.98,0.85,0.2));}
      pStatic(&mb,0,0,0,0);} /* peaceSettle() seats these on the ground */
    const int ng=1+(int)(RNG()<0.6);for(int i=0;i<ng;i++)pGardener(rr(-2,3),rr(-3,2));
  }
  critterSpawn();
  rngState=saved;
}
/* the plot-wide weed batch is placed at the plot centre's height: re-seat each triangle on the terrain */
static void peaceSettle(void){
  for(int s=0;s<nPST;s++){Static*o=&PSTv[s];if(o->r<6)continue;
    for(int t=0;t<o->n;t++){float*q=o->P+t*9;const double cx=(q[0]+q[3]+q[6])/3,cz=(q[2]+q[5]+q[8])/3,lo=fminf(q[1],fminf(q[4],q[7]));const double d=terrainH(cx,cz)-lo;
      if(fabs(d)<4)for(int k=0;k<3;k++)q[k*3+1]+=(float)d;}}
}
static void peaceMeshes(void){
  MB b;
  /* sunflower head: brown disc ringed with petals */
  mbInit(&b,32);mbCyl(&b,0,0,-0.04,0.04,0.55,0.55,10,TX_FLAT,CL(0.36,0.22,0.12),1);
  for(int i=0;i<14;i++){const double a=i*TAU/14,a1=a+0.22,a2=a-0.22;mbTri(&b,V(cos(a1)*0.5,0,sin(a1)*0.5),V(cos(a)*1.0,0,sin(a)*1.0),V(cos(a2)*0.5,0,sin(a2)*0.5),TX_FLAT,CL(1,0.82,0.12),7,1,NULL,NULL);}
  mbXf(&b,0,mRX(M_PI/2-0.35));M_PSUN=mbMesh(&b);
  mbInit(&b,32);mbCyl(&b,0,0,-1,0.25,0.15,1,6,TX_FLAT,W1,1);M_PCONE=mbMesh(&b);
  mbInit(&b,32);mbCyl(&b,0,0,0,0.12,0.06,0.06,7,TX_FLAT,CL(0.95,0.66,0.12),1);mbCyl(&b,0,0,0.12,0.15,0.065,0.065,7,TX_FLAT,CL(0.95,0.95,0.9),1);M_PJAR=mbMesh(&b);
  mbInit(&b,32);mbCyl(&b,0,0,0,0.26,0.12,0.11,7,TX_FLAT,CL(0.3,0.6,0.36),1);{const int st=b.n;mbCyl(&b,0,0,0,0.32,0.02,0.03,4,TX_FLAT,CL(0.3,0.6,0.36),1);mbXf(&b,st,mC(2,mT(0,0.08,0.1),mRX(1.0)));}
  mbBox(&b,-0.01,0.26,-0.1,0.01,0.34,0.1,TX_FLAT,CL(0.25,0.5,0.3),NULL);M_PCAN=mbMesh(&b);
  mbInit(&b,32);mbBox(&b,-0.018,0,-0.018,0.018,1.4,0.018,TX_PLANK,W1,NULL);mbBox(&b,-0.09,1.38,-0.02,0.09,1.42,0.14,TX_DRONE,W1,NULL);M_PHOE=mbMesh(&b);
}

/* ---- simulation ---- */
static int ripeSlot(const PThing*t){int best=-1;double bg=0.999;for(int i=0;i<t->ns;i++)if(t->gr[i]>bg){bg=t->gr[i];best=i;}return best;}
static int ripeCount(const PThing*t){int n=0;for(int i=0;i<t->ns;i++)if(t->gr[i]>=1)n++;return n;}
static int basketTotal(void){int n=0;for(int i=0;i<IT_COUNT;i++)n+=basket[i];return n;}
static void sndPluck(void){sndNoise(0,0.05,FT_BP,1900,3,0.12,0,0);sndTone(0,0.07,OSC_SINE,820,520,0.07,0,0);}
static void sndChirp(double pan){const double f=rnd(2600,4200);const int n=2+(int)(frand()*3);for(int i=0;i<n;i++)sndTone(i*0.11,0.07,OSC_SINE,f,f*rnd(1.1,1.4),0.025,pan,0);}
static void sndPour(void){sndNoise(0,0.7,FT_BP,2200,0.8,0.08,0,3200);}
/* ---- animals (PEACE): mammoths, cows, sheep, llamas, emus, dogs, cats and songbirds ----
 * Each one has a home and a roam radius, wanders between open spots (no
 * trenches, wrecks, houses, tree lines or water), grazes or pecks when it
 * stops, makes its noise now and then, and reacts to you. */
enum{SP_MAMMOTH,SP_COW,SP_SHEEP,SP_LLAMA,SP_EMU,SP_DOG,SP_CAT,SP_BIRD,SP_HORSE,SP_GOAT,SP_HARE,SP_COUNT};
typedef struct{const char*n;double walk,run,fleeD,roam,rad,s0,s1;}SpDef;
static const SpDef SPD[SP_COUNT]={
  {"MAMMOTH",1.0,2.4,0,26,1.6,10,22},{"COW",0.7,2.2,0,14,0.7,8,18},{"SHEEP",0.8,3.2,2.6,12,0.45,4,11},{"LLAMA",1.0,3.0,0,14,0.5,10,22},
  {"EMU",1.6,7.5,0,22,0.4,8,16},{"DOG",1.7,5.5,0,10,0.35,7,15},{"CAT",0.6,3.5,0,7,0.25,14,30},{"SONGBIRD",0.6,6.5,4.5,20,0.08,2,6},
  {"HORSE",1.3,6.0,0,22,0.55,9,20},{"GOAT",0.8,3.6,0,12,0.32,6,14},{"HARE",1.0,9.0,6,18,0.14,40,80}};
typedef struct{int sp,col,st;double x,y,z,yaw,tx,tz,ty,t,walk,flee,head,hx,hz,cd,follow,snd,sc,shorn,wag,ph;}Critter;
#define MAXC 300
static Critter crit[MAXC];static int nCrit=0,pTgtC=-1;
static int critOpen(double x,double z,double pad,int big){
  if(x<2||z<2||x>WORLD-2||z>WORLD-2){return 0;}const int c=cellAt(x,z);if(c<0||ctype[c]==T_TRENCH||(big&&ctype[c]==T_FOREST))return 0;
  if(waterLevelAt(x,z)>terrainH(x,z)-0.3)return 0;
  const IList*l=colsNear(x,z);for(int i=0;i<l->n;i++)if(insideCol(&cols[l->v[i]],x,z,pad))return 0;return 1;}
static int critPath(double x0,double z0,double x1,double z1,double pad,int big){for(int k=1;k<=4;k++){const double f=k/4.0;if(!critOpen(lerp(x0,x1,f),lerp(z0,z1,f),pad,big))return 0;}return 1;}
static int critBig(const Critter*c){return c->sp<=SP_EMU||c->sp==SP_HORSE;}
static Critter*addCrit(int sp,double x,double z,int col){if(nCrit>=MAXC)return NULL;Critter*c=&crit[nCrit++];memset(c,0,sizeof*c);
  c->sp=sp;c->col=col;c->x=c->tx=c->hx=x;c->z=c->tz=c->hz=z;c->y=terrainH(x,z);c->yaw=RNG()*TAU;c->sc=rr(0.92,1.08);c->t=RNG()*5;c->snd=rr(SPD[sp].s0,SPD[sp].s1);c->ph=RNG()*TAU;return c;}
static int farFromPlots(double x,double z,double m){for(int i=0;i<nPlots;i++)if(hyp2(x-plots[i].x,z-plots[i].z)<11+m)return 0;return 1;}
static int findOpen(double*x,double*z,double pad,double m){
  for(int k=0;k<600;k++){const double px=rr(12,WORLD-12),pz=rr(12,WORLD-12);if(!farFromPlots(px,pz,m))continue;int ok=1;
    for(int j=0;j<9&&ok;j++){const double a=j*TAU/8,r=j?6:0;ok=critOpen(px+sin(a)*r,pz+cos(a)*r,pad,1);}
    if(ok){*x=px;*z=pz;return 1;}}
  return 0;}
static void herd(int sp,int groups,int n0,int n1,double pad,double m,int ncol){
  for(int g=0;g<groups;g++){double x,z;if(!findOpen(&x,&z,pad,m))continue;const int n=n0+(int)floor(RNG()*(n1-n0+1));
    for(int i=0;i<n;i++){double px=x+rr(-4,4),pz=z+rr(-4,4);if(!critOpen(px,pz,pad,1)){px=x;pz=z;}
      Critter*c=addCrit(sp,px,pz,(int)floor(RNG()*ncol));if(!c)continue;c->hx=x;c->hz=z;if(i==n-1&&n>2&&sp!=SP_EMU)c->sc*=0.58; /* a calf / lamb / cria */}}}
static void critterSpawn(void){
  nCrit=0;
  herd(SP_MAMMOTH,2,3,4,2.2,14,3);herd(SP_COW,4,2,3,1.0,3,3);herd(SP_SHEEP,3,5,8,0.6,3,1);herd(SP_LLAMA,2,2,3,0.7,4,3);herd(SP_EMU,2,3,4,0.6,6,1);
  for(int i=0;i<nCrit;i++)if(crit[i].sp==SP_SHEEP&&RNG()<0.12)crit[i].col=1; /* the black sheep */
  for(int pi=0;pi<nPlots;pi++){plotFrame(pi);
    for(int k=0;k<20;k++){double x,z;lw(rr(-6,6),rr(-5,5),&x,&z);if(critOpen(x,z,0.4,0)){Critter*c=addCrit(SP_DOG,x,z,(int)floor(RNG()*4));if(c){c->hx=plots[pi].x;c->hz=plots[pi].z;}break;}}
    if(pi%2)for(int k=0;k<20;k++){double x,z;lw(rr(-6,6),rr(-5,5),&x,&z);if(critOpen(x,z,0.3,0)){Critter*c=addCrit(SP_CAT,x,z,(int)floor(RNG()*4));if(c){c->hx=plots[pi].x;c->hz=plots[pi].z;}break;}}
    /* a flock of songbirds around every dacha */
    const int nb=4+(int)floor(RNG()*4),kind=(int)floor(RNG()*5);
    for(int i=0;i<nb;i++){double x,z;lw(rr(-9,9),rr(-12,-7),&x,&z);Critter*c=addCrit(SP_BIRD,x,z,RNG()<0.75?kind:(int)floor(RNG()*5));if(c){c->hx=plots[pi].x;c->hz=plots[pi].z;}}}
  for(int g=0;g<6;g++){double x,z;if(!findOpen(&x,&z,0.3,0))continue;const int nb=3+(int)floor(RNG()*4),kind=(int)floor(RNG()*5);for(int i=0;i<nb;i++)addCrit(SP_BIRD,x+rr(-3,3),z+rr(-3,3),kind);}
  /* horses (ride them, they're quicker than mammoths), goats, and hares that bolt when you come near */
  herd(SP_HORSE,3,3,5,1.0,8,4);herd(SP_GOAT,3,3,6,0.5,3,3);
  for(int g=0;g<14;g++){double x,z;if(!findOpen(&x,&z,0.2,2))continue;addCrit(SP_HARE,x,z,(int)floor(RNG()*2));}
}
/* ---- behaviour ---- */
static void critTarget(Critter*c){const SpDef*s=&SPD[c->sp];const int big=critBig(c);
  for(int k=0;k<8;k++){const double a=frand()*TAU,r=sqrt(frand())*s->roam,tx=c->hx+sin(a)*r,tz=c->hz+cos(a)*r;
    if(critOpen(tx,tz,s->rad*c->sc,big)&&critPath(c->x,c->z,tx,tz,s->rad*c->sc*0.6,big)){c->tx=tx;c->tz=tz;return;}}
  c->tx=c->x;c->tz=c->z;}
static void critFlee(Critter*c,double fx,double fz,double dist){const double ax=c->x-fx,az=c->z-fz;double l=hyp2(ax,az);if(l<0.01){l=1;}
  const double tx=c->x+ax/l*dist,tz=c->z+az/l*dist;if(critOpen(tx,tz,SPD[c->sp].rad,critBig(c))){c->tx=tx;c->tz=tz;}c->flee=1.6;}
static void critSound(const Critter*c,double d){
  const double g=clampd(1-d/55,0,1),pan=panOf(c->x,c->z),k=c->sc<0.8?1.35:1;if(g<=0)return;
  switch(c->sp){
    case SP_MAMMOTH:sndTone(0,1.1,OSC_SAW,250*k,430*k,0.06*g,pan,1);sndTone(0.05,1.0,OSC_SAW,320*k,540*k,0.045*g,pan,1);sndNoise(0,1.0,FT_BP,700,2,0.05*g,pan,1300);break;
    case SP_COW:sndTone(0,1.3,OSC_SAW,140*k,104*k,0.07*g,pan,1);break;
    case SP_SHEEP:sndTone(0,0.5,OSC_SAW,380*k,330*k,0.04*g,pan,1);sndTone(0.12,0.4,OSC_SAW,384*k,336*k,0.03*g,pan,0);break;
    case SP_LLAMA:sndTone(0,0.8,OSC_SINE,320*k,290*k,0.05*g,pan,1);break;
    case SP_EMU:for(int i=0;i<4;i++)sndTone(i*0.18,0.15,OSC_SINE,78,62,0.12*g,pan,0);break;
    case SP_DOG:for(int i=0;i<2;i++){sndNoise(i*0.22,0.1,FT_BP,950,2,0.07*g,pan,0);sndTone(i*0.22,0.12,OSC_SAW,540,360,0.05*g,pan,0);}break;
    case SP_CAT:sndTone(0,0.25,OSC_SINE,650,900,0.03*g,pan,1);sndTone(0.25,0.35,OSC_SINE,900,600,0.03*g,pan,0);break;
    case SP_HORSE:sndTone(0,0.35,OSC_SAW,520*k,900*k,0.04*g,pan,0);sndTone(0.3,0.7,OSC_SAW,900*k,420*k,0.04*g,pan,0);for(int i=0;i<4;i++)sndTone(0.3+i*0.12,0.1,OSC_SAW,700*k,640*k,0.02*g,pan,0);break;
    case SP_GOAT:for(int i=0;i<3;i++)sndTone(i*0.11,0.12,OSC_SAW,460*k,420*k,0.04*g,pan,0);break;
    case SP_HARE:break;
    default:if(d<25)sndChirp(pan);break;}}
static void birdTakeOff(Critter*c,double fx,double fz){
  c->st=1;double l=hyp2(c->x-fx,c->z-fz);if(l<0.01)l=1;
  /* land somewhere else near home: the ground, or the top of a fruit tree */
  const double a=frand()*TAU,r=rnd(4,SPD[SP_BIRD].roam);c->tx=c->hx+sin(a)*r;c->tz=c->hz+cos(a)*r;c->ty=0;
  if(frand()<0.5)for(int i=0;i<nPth;i++){const PThing*t=&pth[(i*7+(int)(frand()*nPth))%nPth];if(t->k==PK_TREE&&hyp2(t->x-c->hx,t->z-c->hz)<25){c->tx=t->x;c->tz=t->z;
      double top=0;for(int s=0;s<t->ns;s++)top=maxd(top,t->sp[s][1]);c->ty=top+0.25;break;}}
  c->tx=clampd(c->tx,3,WORLD-3);c->tz=clampd(c->tz,3,WORLD-3);c->flee=0.5;}
static void birdUpdate(Critter*c,double dt,double pd){
  if(c->st==0){
    c->y=terrainH(c->x,c->z)+c->ty;c->head=maxd(0,sin(peaceT*9+c->ph))*(c->ty>0?0:1);
    if(c->t<=0){if(c->ty==0){const double a=frand()*TAU;c->x+=sin(a)*0.25;c->z+=cos(a)*0.25;c->yaw=a;}c->t=rnd(0.3,1.8);}
    int scare=pd<SPD[SP_BIRD].fleeD+(hyp2(PL.vx,PL.vz)>5?3:0);
    for(int i=0;i<nCrit&&!scare;i++){const Critter*o=&crit[i];if((o->sp==SP_DOG||o->sp==SP_CAT)&&hyp2(o->x-c->x,o->z-c->z)<2)scare=1;}
    if(scare)birdTakeOff(c,PL.x,PL.z);else if(frand()<dt*0.03)birdTakeOff(c,c->x,c->z);
    return;}
  /* flying: cruise high, glide down to the landing spot */
  const double dx=c->tx-c->x,dz=c->tz-c->z,d=hyp2(dx,dz),gy=terrainH(c->tx,c->tz)+c->ty,cruise=maxd(terrainH(c->x,c->z)+5,gy+2);
  const double wantY=d<4?gy:cruise;c->yaw=atan2(dx,dz);
  if(d>0.08){const double v=mind(d,6.5*dt*(d<4?0.6:1));c->x+=dx/d*v;c->z+=dz/d*v;}
  c->y+=clampd(wantY-c->y,-4*dt,3.5*dt);c->walk+=dt*(d<4?14:26);
  if(d<0.1&&fabs(c->y-gy)<0.08){c->st=0;c->t=rnd(0.5,2);c->y=gy;}}
static void critUpdate(double dt){
  for(int i=0;i<nCrit;i++){Critter*c=&crit[i];const SpDef*s=&SPD[c->sp];
    c->t-=dt;c->flee=maxd(0,c->flee-dt);c->cd=maxd(0,c->cd-dt);c->wag=maxd(0,c->wag-dt);c->follow=maxd(0,c->follow-dt);c->shorn=maxd(0,c->shorn-dt);
    const double pd=hyp2(PL.x-c->x,PL.z-c->z);
    c->snd-=dt;if(c->snd<=0){c->snd=rnd(s->s0,s->s1);if(pd<55&&(c->sp!=SP_BIRD||c->st==0))critSound(c,pd);}
    if(c->sp==SP_BIRD){birdUpdate(c,dt,pd);continue;}
    if(i==pRide){c->y=terrainH(c->x,c->z);continue;}
    double spd=s->walk;int loose=0;
    if(s->fleeD>0&&pd<s->fleeD&&c->flee<=0)critFlee(c,PL.x,PL.z,6);
    if(c->sp==SP_EMU&&c->follow<=0){if(hyp2(PL.vx,PL.vz)>6&&pd<6&&c->flee<=0)critFlee(c,PL.x,PL.z,12);
      else if(pd<12&&pd>3&&c->flee<=0&&frand()<dt*0.4){const double a=atan2(c->x-PL.x,c->z-PL.z);c->tx=PL.x+sin(a)*2.2;c->tz=PL.z+cos(a)*2.2;c->t=4;}}
    if((c->sp==SP_DOG||c->sp==SP_EMU)&&c->follow>0){const double bx=PL.x-sin(PL.yaw+0.7)*1.6,bz=PL.z-cos(PL.yaw+0.7)*1.6;
      if(hyp2(bx-c->x,bz-c->z)>1.2){c->tx=bx;c->tz=bz;}spd=pd>4?s->run:s->walk*1.6;loose=1;}
    else if(c->sp==SP_DOG&&pd<7&&pd>1.6&&c->cd<=0&&frand()<dt*0.5){const double a=atan2(c->x-PL.x,c->z-PL.z);c->tx=PL.x+sin(a)*1.3;c->tz=PL.z+cos(a)*1.3;c->wag=4;c->cd=12;spd=s->run;}
    if(c->flee>0)spd=s->run;
    const double dx=c->tx-c->x,dz=c->tz-c->z,d=hyp2(dx,dz);
    if(d>0.15){const double want=atan2(dx,dz),turn=wrapA(want-c->yaw);c->yaw+=turn*mind(1,dt*(c->sp==SP_MAMMOTH?1.4:4.5));
      const double v=spd*clampd(cos(turn),0.15,1)*(c->sc<0.8&&c->sp!=SP_DOG?1.15:1),nx=c->x+sin(c->yaw)*v*dt,nz=c->z+cos(c->yaw)*v*dt;
      if(loose||critOpen(nx,nz,s->rad*c->sc*0.5,critBig(c))){c->x=nx;c->z=nz;}else critTarget(c);
      c->walk+=dt*v*(c->sp==SP_MAMMOTH?1.3:c->sp==SP_EMU?2.6:3.4)/maxd(0.45,c->sc);c->head=maxd(0,c->head-dt*2);}
    else{c->head=mind(1,c->head+dt*1.2);if(c->t<=0){critTarget(c);c->t=rnd(3,11);}}
    c->y=terrainH(c->x,c->z);
    if(s->rad>=0.45){const double rr2=s->rad*c->sc+0.32;if(pd<rr2&&pd>0.001&&pRide<0){PL.x=c->x+(PL.x-c->x)/pd*rr2;PL.z=c->z+(PL.z-c->z)/pd*rr2;}}
  }
}
/* ---- riding a mammoth ---- */
static void rideUpdate(double dt){
  Critter*c=&crit[pRide];const int hs=c->sp==SP_HORSE;
  const double turn=((K[KC_D]||K[KC_RIGHT])?1:0)-((K[KC_A]||K[KC_LEFT])?1:0),go=((K[KC_W]||K[KC_UP])?1:0)-((K[KC_S]||K[KC_DOWN])?0.5:0);
  c->yaw+=turn*(hs?1.8:0.8)*dt;PL.yaw+=turn*(hs?1.8:0.8)*dt;
  const double sp=go*((K[KC_LSHIFT]||K[KC_RSHIFT])?(hs?8.5:2.6):(hs?2.8:1.2)),nx=c->x+sin(c->yaw)*sp*dt,nz=c->z+cos(c->yaw)*sp*dt;
  if(critOpen(nx,nz,1.0,0)){c->x=nx;c->z=nz;}
  c->walk+=dt*fabs(sp)*(hs?2.2:1.3);c->tx=c->x;c->tz=c->z;c->hx=c->x;c->hz=c->z;c->t=6;c->head=0;
  const double bob=fabs(sin(c->walk))*(hs?0.12:0.08)*mind(1,fabs(sp));
  PL.x=c->x-sin(c->yaw)*(hs?0.1:0.3)*c->sc;PL.z=c->z-cos(c->yaw)*(hs?0.1:0.3)*c->sc;PL.y=terrainH(c->x,c->z)+(hs?1.02:3.45)*c->sc+bob;PL.vx=PL.vz=PL.vy=0;PL.grounded=1;PL.crouch=1;PL.ch=1;
}
static void critDismount(void){Critter*c=&crit[pRide];pRide=-1;PL.crouch=0;
  for(int k=0;k<8;k++){const double a=c->yaw+M_PI/2+k*M_PI/4,x=c->x+sin(a)*2.6*c->sc,z=c->z+cos(a)*2.6*c->sc;if(critOpen(x,z,0.4,0)||k==7){PL.x=x;PL.z=z;break;}}
  PL.y=groundAt(PL.x,PL.z,1e9);PL.grounded=1;toast(c->sp==SP_HORSE?"YOU HOP OFF THE HORSE":"YOU SLIDE DOWN THE MAMMOTH",0xffe8e4d2,1.4);}
static void critUse(int i){
  Critter*c=&crit[i];const double pan=panOf(c->x,c->z);
  switch(c->sp){
    case SP_MAMMOTH:if(c->sc>0.8){pRide=i;pSit=0;score+=10;critSound(c,0);toast("YOU CLIMB ONTO THE MAMMOTH",0xff7dff8a,2.4);toast("W/S walk \xc2\xb7 A/D turn \xc2\xb7 SHIFT hurry \xc2\xb7 F get off",0xffe8e4d2,3.5);}
      else{score+=5;critSound(c,0);toast("THE MAMMOTH CALF WRAPS ITS TRUNK AROUND YOUR ARM",0xffffd27a,2);}break;
    case SP_COW:if(c->cd<=0&&c->sc>0.8){c->cd=60;basket[IT_MILK]++;pHarv++;score+=10;sndPour();toast("+1 JUG OF MILK",0xfff4f4ee,1.6);}
      else{score+=3;critSound(c,0);toast("THE COW CHEWS AND CONSIDERS YOU",0xffe8e4d2,1.6);}break;
    case SP_SHEEP:if(c->shorn<=0&&c->sc>0.8){c->shorn=150;basket[IT_WOOL]++;pHarv++;score+=10;sndNoise(0,0.6,FT_HP,3000,1,0.08,pan,0);critSound(c,0);toast("+1 BAG OF WOOL \xc2\xb7 THE SHEEP LOOKS SURPRISED",0xfff4ecd2,2);}
      else{score+=3;critSound(c,0);toast("THE SHEEP LEANS INTO YOU",0xffe8e4d2,1.4);}break;
    case SP_LLAMA:score+=5;if(frand()<0.25){PL.hurt=mind(1,PL.hurt+0.25);sndNoise(0,0.15,FT_BP,1800,1,0.12,pan,0);toast("THE LLAMA SPAT ON YOU",0xffffc040,1.8);}
      else{critSound(c,0);toast("THE LLAMA HUMS AT YOU",0xffffd27a,1.6);}break;
    case SP_EMU:if(basket[IT_SEEDS]>0){basket[IT_SEEDS]--;c->follow=45;score+=10;critSound(c,0);toast("THE EMU LOVES SUNFLOWER SEEDS. IT FOLLOWS YOU NOW.",0xff7dff8a,2.4);}
      else{score+=3;toast("THE EMU STARES INTO YOUR SOUL \xc2\xb7 (IT WANTS SUNFLOWER SEEDS)",0xffe8e4d2,2.2);}break;
    case SP_DOG:c->follow=120;c->wag=5;score+=5;critSound(c,0);toast(c->col==1?"GOOD BOY. HE FOLLOWS YOU NOW.":"GOOD DOG. IT FOLLOWS YOU NOW.",0xff7dff8a,2);break;
    case SP_CAT:score+=5;c->wag=3;sndNoise(0,1.4,FT_LP,110,3,0.22,0,0);c->tx=c->x;c->tz=c->z;c->t=6;toast(c->col==2?"THE CAT ALLOWS IT":"THE CAT PURRS",0xffffd27a,1.4);break;
    case SP_HORSE:if(c->sc>0.8){pRide=i;pSit=0;score+=10;critSound(c,0);toast("YOU SWING UP ONTO THE HORSE",0xff7dff8a,2.4);toast("W/S walk \xc2\xb7 A/D turn \xc2\xb7 SHIFT gallop \xc2\xb7 F get off",0xffe8e4d2,3.5);}
      else{score+=5;critSound(c,0);toast("THE FOAL NUZZLES YOUR POCKETS",0xffffd27a,2);}break;
    case SP_GOAT:score+=5;if(frand()<0.3){PL.hurt=mind(1,PL.hurt+0.15);shake+=0.3;sndNoise(0,0.1,FT_LP,300,1,0.3,pan,0);toast("THE GOAT HEADBUTTS YOU",0xffffc040,1.6);}
      else{critSound(c,0);c->cd=8;toast("THE GOAT TRIES TO EAT YOUR SLEEVE",0xffffd27a,1.6);}break;
    case SP_HARE:score+=20;toast("YOU CAUGHT UP WITH A HARE. IT IS NOT IMPRESSED.",0xffffd27a,2);critFlee(c,PL.x,PL.z,14);break;
    default:break;}
}
static void critPrompt(const Critter*c){
  switch(c->sp){
    case SP_MAMMOTH:snprintf(pPrompt,sizeof pPrompt,c->sc>0.8?"*F* ride the mammoth":"*F* pat the mammoth calf");break;
    case SP_COW:snprintf(pPrompt,sizeof pPrompt,c->cd<=0&&c->sc>0.8?"*F* milk the cow":"*F* pat the cow");break;
    case SP_SHEEP:snprintf(pPrompt,sizeof pPrompt,c->shorn<=0&&c->sc>0.8?"*F* shear the sheep":"*F* pat the sheep");break;
    case SP_LLAMA:snprintf(pPrompt,sizeof pPrompt,"*F* pet the llama");break;
    case SP_EMU:snprintf(pPrompt,sizeof pPrompt,basket[IT_SEEDS]>0?"*F* feed the emu a sunflower":"*F* pat the emu");break;
    case SP_DOG:snprintf(pPrompt,sizeof pPrompt,c->follow>0?"*F* pet the dog \xc2\xb7 it's with you":"*F* pet the dog");break;
    case SP_CAT:snprintf(pPrompt,sizeof pPrompt,"*F* pet the cat");break;
    case SP_HORSE:snprintf(pPrompt,sizeof pPrompt,c->sc>0.8?"*F* ride the horse":"*F* pat the foal");break;
    case SP_GOAT:snprintf(pPrompt,sizeof pPrompt,"*F* scratch the goat");break;
    case SP_HARE:snprintf(pPrompt,sizeof pPrompt,"*F* pat the hare (if you can)");break;
    default:break;}}
/* ---- drawing: blocky bodies like the gardeners, legs swinging in diagonal pairs ---- */
static void legs4(M34 b,double hx,double hy,double fz,double bz,double len,double w,double ph,double amp,int tex,const double*col){
  for(int k=0;k<4;k++){const double x=(k&1)?hx:-hx,z=k<2?fz:bz,a=sin(ph+((k==0||k==3)?0:M_PI))*amp;
    const M34 l=mMul(b,mC(2,mT(x,hy,z),mRX(a)));part3(l,0,-len/2,0,w,len,w,tex,col);}}
static void drawMammoth(const Critter*c){
  static const double FUR[3][3]={{0.46,0.3,0.18},{0.54,0.38,0.22},{0.34,0.24,0.17}},IV[3]={0.96,0.92,0.8};
  const double*f=FUR[c->col%3];const double dk[3]={f[0]*0.72,f[1]*0.72,f[2]*0.72},sw=sin(peaceT*1.2+c->ph)*0.22,mv=c->head<0.5?1:0;
  const M34 root=mC(3,mT(c->x,c->y,c->z),mRY(c->yaw),mS(c->sc,c->sc,c->sc));
  legs4(root,0.62,1.95,1.0,-1.0,1.95,0.6,c->walk,0.32*mv,TX_FLAT,dk);
  part3(root,0,2.45,0,1.9,1.6,3.0,TX_FLAT,f);part3(root,0,3.2,0.5,1.45,0.55,1.5,TX_FLAT,f);part3(root,0,2.95,-0.9,1.6,0.75,1.3,TX_FLAT,f);
  part3(root,0,1.55,0,2.0,0.35,2.9,TX_FLAT,dk);part3(root,0,1.85,1.2,1.6,0.6,0.5,TX_FLAT,dk);
  const M34 tail=mMul(root,mC(2,mT(0,2.6,-1.5),mRX(0.3+sin(peaceT*2+c->ph)*0.2)));part3(tail,0,-0.35,-0.05,0.12,0.7,0.12,TX_FLAT,dk);
  const M34 head=mMul(root,mC(2,mT(0,2.95,1.6),mRX(c->head*0.35)));
  part3(head,0,0,0.25,1.1,1.25,0.8,TX_FLAT,f);part3(head,0,0.7,0.1,0.8,0.4,0.6,TX_FLAT,f);
  for(int s=-1;s<=1;s+=2)part3(head,s*0.6,0.1,0.05,0.12,0.5,0.4,TX_FLAT,dk);
  const M34 t1=mMul(head,mC(2,mT(0,-0.35,0.62),mRX(-0.25-sw*0.4)));part3(t1,0,-0.42,0,0.34,0.85,0.34,TX_FLAT,f);
  const M34 t2=mMul(t1,mC(2,mT(0,-0.82,0),mRX(0.15+sw*0.6+c->head*0.3)));part3(t2,0,-0.36,0,0.27,0.72,0.27,TX_FLAT,f);
  const M34 t3=mMul(t2,mC(2,mT(0,-0.7,0),mRX(0.55+sw)));part3(t3,0,-0.22,0,0.2,0.45,0.2,TX_FLAT,dk);
  for(int s=-1;s<=1;s+=2){const M34 s1=mMul(head,mC(3,mT(s*0.33,-0.45,0.55),mRY(s*0.3),mRX(-1.0)));part3(s1,0,-0.45,0,0.13,0.9,0.13,TX_FLAT,IV);
    const M34 s2=mMul(s1,mC(2,mT(0,-0.88,0),mRX(-0.8)));part3(s2,0,-0.4,0,0.11,0.8,0.11,TX_FLAT,IV);
    const M34 s3=mMul(s2,mC(2,mT(0,-0.78,0),mRX(-0.9)));part3(s3,0,-0.25,0,0.09,0.5,0.09,TX_FLAT,IV);}
}
static void drawCow(const Critter*c){
  static const double BASE[3][3]={{0.95,0.94,0.9},{0.55,0.36,0.2},{0.95,0.92,0.88}},PATCH[3][3]={{0.12,0.11,0.11},{0.48,0.3,0.17},{0.62,0.26,0.16}},PK[3]={0.92,0.62,0.62},HN[3]={0.92,0.88,0.76};
  const double*b=BASE[c->col%3],*p=PATCH[c->col%3];const double mv=c->head<0.5?1:0;
  const M34 root=mC(3,mT(c->x,c->y,c->z),mRY(c->yaw),mS(c->sc,c->sc,c->sc));
  legs4(root,0.26,0.86,0.62,-0.62,0.86,0.17,c->walk,0.42*mv,TX_FLAT,b);
  part3(root,0,1.12,0,0.76,0.66,1.62,TX_FLAT,b);part3(root,0.02,1.18,0.3,0.79,0.42,0.48,TX_FLAT,p);part3(root,-0.02,1.06,-0.42,0.79,0.38,0.42,TX_FLAT,p);
  part3(root,0,0.74,-0.42,0.3,0.14,0.3,TX_FLAT,PK);
  const M34 tail=mMul(root,mC(2,mT(0,1.38,-0.8),mRZ(sin(peaceT*2.4+c->ph)*0.35)));part3(tail,0,-0.4,-0.02,0.05,0.8,0.05,TX_FLAT,b);
  const M34 head=mMul(root,mC(2,mT(0,1.28,0.8),mRX(c->head*1.05)));
  part3(head,0,-0.05,0.28,0.36,0.42,0.55,TX_FLAT,b);part3(head,0,-0.2,0.58,0.32,0.2,0.12,TX_FLAT,PK);
  for(int s=-1;s<=1;s+=2){part3(head,s*0.2,0.2,0.18,0.06,0.16,0.06,TX_FLAT,HN);part3(head,s*0.26,0.06,0.18,0.18,0.06,0.1,TX_FLAT,p);}
}
static void drawSheep(const Critter*c){
  static const double WOOL[2][3]={{0.95,0.93,0.86},{0.22,0.2,0.2}},SKIN[3]={0.78,0.7,0.68},FACE[2][3]={{0.2,0.18,0.17},{0.12,0.11,0.11}};
  const double*w=WOOL[c->col&1],*fc=FACE[c->col&1];const double mv=c->head<0.5?1:0,sh=c->shorn>0?0.62:1;
  const M34 root=mC(3,mT(c->x,c->y,c->z),mRY(c->yaw),mS(c->sc,c->sc,c->sc));
  legs4(root,0.14,0.52,0.28,-0.28,0.52,0.08,c->walk,0.5*mv,TX_FLAT,fc);
  drawMeshO(&M_ICO,mMul(root,mC(2,mT(0,0.78,0),mS(0.42*sh,0.36*sh,0.58*sh))),DO(.tint=c->shorn>0?SKIN:w));
  if(c->shorn<=0)drawMeshO(&M_ICO,mMul(root,mC(2,mT(0,0.98,0.05),mS(0.3,0.2,0.4))),DO(.tint=w));
  const M34 head=mMul(root,mC(2,mT(0,0.92,0.5),mRX(c->head*1.0)));part3(head,0,-0.05,0.12,0.18,0.22,0.3,TX_FLAT,fc);
  if(c->shorn<=0)part3(head,0,0.08,0.02,0.22,0.1,0.2,TX_FLAT,w);
  for(int s=-1;s<=1;s+=2)part3(head,s*0.13,0.02,0.04,0.14,0.05,0.07,TX_FLAT,fc);
}
static void drawLlama(const Critter*c){
  static const double FUR[3][3]={{0.95,0.93,0.88},{0.55,0.38,0.24},{0.84,0.68,0.46}},BL[3][3]={{0.85,0.18,0.22},{0.2,0.5,0.8},{0.95,0.7,0.1}};
  const double*f=FUR[c->col%3];const double mv=c->head<0.5?1:0;
  const M34 root=mC(3,mT(c->x,c->y,c->z),mRY(c->yaw),mS(c->sc,c->sc,c->sc));
  legs4(root,0.17,0.98,0.4,-0.4,0.98,0.12,c->walk,0.38*mv,TX_FLAT,f);
  part3(root,0,1.18,0,0.46,0.46,1.02,TX_FLAT,f);if(c->sc>0.8)part3(root,0,1.42,-0.05,0.48,0.05,0.55,TX_FLAT,BL[(c->col+(int)(c->ph*3))%3]);
  part3(root,0,1.32,-0.52,0.12,0.2,0.12,TX_FLAT,f);
  const M34 neck=mMul(root,mC(2,mT(0,1.3,0.45),mRX(-0.12+c->head*1.25)));part3(neck,0,0.38,0,0.2,0.76,0.22,TX_FLAT,f);
  part3(neck,0,0.82,0.12,0.22,0.22,0.4,TX_FLAT,f);for(int s=-1;s<=1;s+=2)part3(neck,s*0.07,1.02,0.04,0.05,0.22,0.05,TX_FLAT,f);
}
static void drawEmu(const Critter*c){
  static const double BODY[3]={0.38,0.32,0.27},NECK[3]={0.4,0.46,0.56},LEG[3]={0.45,0.42,0.38},BK[3]={0.2,0.18,0.16};
  const M34 root=mC(3,mT(c->x,c->y,c->z),mRY(c->yaw),mS(c->sc,c->sc,c->sc));const double mv=c->head<0.5?1:0;
  for(int s=-1;s<=1;s+=2){const double a=sin(c->walk+(s>0?0:M_PI))*0.7*mv;const M34 hip=mMul(root,mC(2,mT(s*0.1,0.98,0),mRX(a)));part3(hip,0,-0.48,0,0.07,0.96,0.07,TX_FLAT,LEG);part3(hip,0,-0.96,0.06,0.12,0.04,0.18,TX_FLAT,LEG);}
  drawMeshO(&M_ICO,mMul(root,mC(2,mT(0,1.15,0),mS(0.33,0.3,0.46))),DO(.tint=BODY));
  const M34 neck=mMul(root,mC(2,mT(0,1.3,0.32),mRX(-0.25+c->head*1.7)));part3(neck,0,0.32,0,0.08,0.66,0.08,TX_FLAT,NECK);
  part3(neck,0,0.68,0.04,0.11,0.1,0.15,TX_FLAT,NECK);part3(neck,0,0.66,0.15,0.05,0.04,0.08,TX_FLAT,BK);
}
static void drawDog(const Critter*c){
  static const double FUR[4][3]={{0.86,0.64,0.32},{0.15,0.13,0.12},{0.9,0.88,0.84},{0.45,0.3,0.18}},NOSE[3]={0.06,0.05,0.05};
  const double*f=FUR[c->col&3];const double dk[3]={f[0]*0.7,f[1]*0.7,f[2]*0.7};const int moving=hyp2(c->tx-c->x,c->tz-c->z)>0.15;
  const M34 root=mC(3,mT(c->x,c->y,c->z),mRY(c->yaw),mS(c->sc,c->sc,c->sc));
  legs4(root,0.1,0.33,0.22,-0.22,0.33,0.08,c->walk,moving?0.6:0,TX_FLAT,f);
  part3(root,0,0.46,0,0.26,0.26,0.62,TX_FLAT,f);
  const M34 head=mMul(root,mC(2,mT(0,0.6,0.36),mRX(moving?0:-0.15)));part3(head,0,0.03,0.02,0.22,0.22,0.22,TX_FLAT,f);part3(head,0,-0.02,0.17,0.12,0.1,0.14,TX_FLAT,f);
  part3(head,0,0.0,0.25,0.05,0.04,0.03,TX_FLAT,NOSE);for(int s=-1;s<=1;s+=2)part3(head,s*0.12,0.06,-0.02,0.04,0.15,0.08,TX_FLAT,dk);
  const M34 tail=mMul(root,mC(3,mT(0,0.55,-0.3),mRY(sin(peaceT*(c->wag>0||c->follow>0?20:4)+c->ph)*0.6),mRX(-0.7)));part3(tail,0,0.12,0,0.05,0.25,0.05,TX_FLAT,f);
}
static void drawWalkCat(const Critter*c){
  static const double FUR[4][3]={{0.95,0.6,0.25},{0.45,0.45,0.48},{0.12,0.1,0.1},{0.95,0.94,0.9}};const double*f=FUR[c->col&3];
  const int moving=hyp2(c->tx-c->x,c->tz-c->z)>0.15;const M34 root=mC(3,mT(c->x,c->y,c->z),mRY(c->yaw),mS(c->sc,c->sc,c->sc));
  legs4(root,0.06,0.16,0.13,-0.13,0.16,0.05,c->walk,moving?0.6:0,TX_FLAT,f);
  part3(root,0,0.23,0,0.17,0.17,0.38,TX_FLAT,f);const M34 hd=mMul(root,mT(0,0.33,0.22));part3(hd,0,0,0,0.16,0.14,0.13,TX_FLAT,f);
  part3(hd,-0.05,0.09,0,0.04,0.06,0.03,TX_FLAT,f);part3(hd,0.05,0.09,0,0.04,0.06,0.03,TX_FLAT,f);
  const M34 tl=mMul(root,mC(2,mT(0,0.28,-0.18),mRX(-0.9+sin(peaceT*2+c->ph)*0.2)));part3(tl,0,0.17,0,0.04,0.34,0.04,TX_FLAT,f);
}
static void drawBird(const Critter*c){
  static const double BODY[5][3]={{0.98,0.84,0.12},{0.5,0.38,0.26},{0.25,0.5,0.86},{1.0,0.72,0.08},{0.56,0.46,0.36}},
    WING[5][3]={{0.12,0.12,0.12},{0.42,0.32,0.22},{0.2,0.32,0.6},{0.1,0.1,0.1},{0.42,0.34,0.26}},
    BREAST[5][3]={{0.98,0.88,0.3},{0.95,0.42,0.12},{0.98,0.88,0.25},{1.0,0.76,0.12},{0.76,0.7,0.6}},BEAK[3]={0.95,0.6,0.2};
  const int k=c->col%5;const M34 root=mC(2,mT(c->x,c->y,c->z),mRY(c->yaw));
  drawMeshO(&M_ICO,mMul(root,mC(2,mT(0,0.06,0),mS(0.045,0.042,0.07))),DO(.tint=BODY[k]));
  drawMeshO(&M_OCTA,mMul(root,mC(2,mT(0,0.05,0.03),mS(0.038,0.035,0.04))),DO(.tint=BREAST[k]));
  const M34 hd=mMul(root,mC(2,mT(0,0.1,0.055),mRX(c->head*0.8)));drawMeshO(&M_ICO,mMul(hd,mS(0.03,0.03,0.03)),DO(.tint=BODY[k]));
  drawMeshO(&M_OCTA,mMul(hd,mC(2,mT(0,-0.005,0.035),mS(0.01,0.01,0.02))),DO(.tint=BEAK));
  part3(root,0,0.07,-0.08,0.02,0.01,0.06,TX_FLAT,WING[k]);
  const double fl=c->st?0.25+sin(c->walk)*0.9:0.05;
  for(int s=-1;s<=1;s+=2){const M34 w=mMul(root,mC(2,mT(s*0.03,0.075,-0.005),mRZ(s*fl)));part3(w,s*0.045,0,0,0.09,0.008,0.055,TX_FLAT,WING[k]);}
}
static void drawHorse(const Critter*c){
  static const double COAT[4][3]={{0.5,0.3,0.16},{0.16,0.13,0.12},{0.88,0.86,0.82},{0.62,0.55,0.48}},MANE[4][3]={{0.18,0.1,0.06},{0.08,0.07,0.07},{0.7,0.68,0.64},{0.25,0.22,0.2}},HOOF[3]={0.12,0.1,0.09};
  const double*f=COAT[c->col&3],*m=MANE[c->col&3];const int moving=hyp2(c->tx-c->x,c->tz-c->z)>0.15;const double mv=c->head<0.5?1:0;
  const M34 root=mC(3,mT(c->x,c->y,c->z),mRY(c->yaw),mS(c->sc,c->sc,c->sc));
  legs4(root,0.17,1.0,0.55,-0.55,1.0,0.12,c->walk,(moving?0.5:0)*mv+(moving?0.2:0),TX_FLAT,f);
  for(int k=0;k<4;k++)part3(root,(k&1)?0.17:-0.17,0.04,k<2?0.55:-0.55,0.13,0.08,0.13,TX_FLAT,HOOF);
  part3(root,0,1.25,0,0.5,0.55,1.45,TX_FLAT,f);
  const M34 tail=mMul(root,mC(2,mT(0,1.4,-0.72),mRX(0.35+sin(peaceT*2+c->ph)*0.15)));part3(tail,0,-0.35,-0.05,0.1,0.75,0.1,TX_FLAT,m);
  const M34 neck=mMul(root,mC(2,mT(0,1.38,0.62),mRX(-0.55+c->head*1.35)));part3(neck,0,0.38,0.05,0.26,0.8,0.32,TX_FLAT,f);part3(neck,0,0.42,-0.13,0.08,0.82,0.1,TX_FLAT,m);
  const M34 head=mMul(neck,mC(2,mT(0,0.78,0.12),mRX(1.25)));part3(head,0,0,0.22,0.22,0.24,0.58,TX_FLAT,f);
  for(int s=-1;s<=1;s+=2)part3(head,s*0.07,0.15,-0.02,0.05,0.14,0.05,TX_FLAT,f);
  if(pRide>=0&&&crit[pRide]==c){static const double SAD[3]={0.35,0.18,0.08};part3(root,0,1.55,0.05,0.54,0.08,0.6,TX_FLAT,SAD);}
}
static void drawGoat(const Critter*c){
  static const double COAT[3][3]={{0.95,0.94,0.9},{0.55,0.38,0.24},{0.2,0.18,0.17}},HN[3]={0.55,0.5,0.42};
  const double*f=COAT[c->col%3];const double mv=c->head<0.5?1:0;
  const M34 root=mC(3,mT(c->x,c->y,c->z),mRY(c->yaw),mS(c->sc,c->sc,c->sc));
  legs4(root,0.12,0.5,0.25,-0.25,0.5,0.07,c->walk,0.5*mv,TX_FLAT,f);
  part3(root,0,0.68,0,0.32,0.34,0.72,TX_FLAT,f);
  const M34 tl=mMul(root,mC(2,mT(0,0.84,-0.36),mRX(-0.8)));part3(tl,0,0.06,0,0.06,0.14,0.05,TX_FLAT,f);
  const M34 head=mMul(root,mC(2,mT(0,0.88,0.38),mRX(-0.3+c->head*1.1)));part3(head,0,0.08,0.12,0.18,0.2,0.32,TX_FLAT,f);part3(head,0,-0.08,0.2,0.05,0.14,0.05,TX_FLAT,f);
  for(int s=-1;s<=1;s+=2){const M34 h=mMul(head,mC(3,mT(s*0.06,0.18,0.02),mRZ(s*0.2),mRX(-0.9)));part3(h,0,0.1,0,0.04,0.22,0.04,TX_FLAT,HN);part3(head,s*0.12,0.1,0.05,0.12,0.04,0.06,TX_FLAT,f);}
}
static void drawHare(const Critter*c){
  static const double FUR[2][3]={{0.6,0.48,0.34},{0.7,0.62,0.52}},TL[3]={0.95,0.95,0.92};const double*f=FUR[c->col&1];
  const int moving=hyp2(c->tx-c->x,c->tz-c->z)>0.15;const double hop=moving?fabs(sin(c->walk*0.8))*0.22:0;
  const M34 root=mC(3,mT(c->x,c->y+hop,c->z),mRY(c->yaw),mS(c->sc,c->sc,c->sc));
  drawMeshO(&M_ICO,mMul(root,mC(2,mT(0,0.16,0),mS(0.12,0.12,0.2))),DO(.tint=f));drawMeshO(&M_ICO,mMul(root,mC(2,mT(0,0.25,0.17),mS(0.08,0.08,0.1))),DO(.tint=f));
  for(int s=-1;s<=1;s+=2){const M34 e=mMul(root,mC(3,mT(s*0.035,0.3,0.14),mRZ(s*0.15),mRX(moving?-0.6:-0.15)));part3(e,0,0.1,0,0.03,0.2,0.05,TX_FLAT,f);}
  drawMeshO(&M_ICO,mMul(root,mC(2,mT(0,0.17,-0.2),mS(0.05,0.05,0.05))),DO(.tint=TL));
  part3(root,0,0.05,-0.05,0.18,0.08,0.22,TX_FLAT,f);
}
static void drawCritters(void){
  for(int i=0;i<nCrit;i++){const Critter*c=&crit[i];const double d=hyp2(c->x-CX,c->z-CZ);
    switch(c->sp){
      case SP_MAMMOTH:if(d<80){setWire(220,170,110);drawMammoth(c);}break;
      case SP_COW:if(d<60){setWire(255,255,255);drawCow(c);}break;
      case SP_SHEEP:if(d<55){setWire(240,240,220);drawSheep(c);}break;
      case SP_LLAMA:if(d<55){setWire(255,220,170);drawLlama(c);}break;
      case SP_EMU:if(d<55){setWire(170,190,220);drawEmu(c);}break;
      case SP_DOG:if(d<45){setWire(255,200,120);drawDog(c);}break;
      case SP_CAT:if(d<35){setWire(255,200,120);drawWalkCat(c);}break;
      case SP_HORSE:if(d<65){setWire(240,200,150);drawHorse(c);}break;
      case SP_GOAT:if(d<50){setWire(240,240,220);drawGoat(c);}break;
      case SP_HARE:if(d<40){setWire(220,200,160);drawHare(c);}break;
      default:if(d<(c->st?45:28)){setWire(255,255,120);drawBird(c);}break;}}
}
static void gWant(Gard*g){
  /* ask for something this plot or a neighbour grows */
  int cand[32],nc=0;for(int i=0;i<nPth&&nc<32;i++){const PThing*t=&pth[i];if((t->k==PK_TREE||t->k==PK_BUSH||t->k==PK_BED||t->k==PK_HIVE||t->k==PK_COOP)&&hyp2(t->x-g->x,t->z-g->z)<45)cand[nc++]=t->k==PK_HIVE?IT_HONEY:t->k==PK_COOP?IT_EGG:t->it;}
  if(!nc){g->want=-1;return;}
  g->want=cand[(int)floor(frand()*nc)];const int big=ITM[g->want].sz>0.2||g->want==IT_HONEY;g->wantN=big?1+(int)floor(frand()*2):g->want==IT_EGG?2+(int)floor(frand()*3):3+(int)floor(frand()*5);
}
static void peaceUse(void){
  if(pRide>=0){critDismount();return;}
  if(pSit){pSit=0;PL.crouch=0;return;}
  if(pTgtB>=0){beachUse(pTgtB);return;}
  if(pTgtC>=0){critUse(pTgtC);return;}
  if(pTgtG>=0){Gard*g=&gard[pTgtG];g->st=3;g->t=0;g->talkYaw=atan2(PL.x-g->x,PL.z-g->z);char b[160];
    if(!g->met){g->met=1;snprintf(b,sizeof b,"They call me \"%s\". %s",GNAME[g->name],GLINES[(int)floor(frand()*NGL)]);pSay(g,b);if(g->want<0)gWant(g);return;}
    if(g->want>=0&&basket[g->want]>=g->wantN){basket[g->want]-=g->wantN;const int pts=60+g->wantN*15+(int)(ITM[g->want].sz*200);score+=pts;pGifts++;g->gifts++;
      snprintf(b,sizeof b,"Dyakuyu! That's %s sorted. Here, have some honey.",ITM[g->want].dish);pSay(g,b);basket[IT_HONEY]++;
      char t[96];snprintf(t,sizeof t,"GIFT FOR \"%s\" +%d \xc2\xb7 GOT A HONEY JAR",GNAME[g->name],pts);toast(t,0xff7dff8a,2.6);sndCheckpoint();g->want=-1;return;}
    if(g->want<0)gWant(g);
    if(g->want>=0&&frand()<0.6){snprintf(b,sizeof b,"Bring me %d %s? I'm making %s.",g->wantN,g->wantN>1?ITM[g->want].many:ITM[g->want].one,ITM[g->want].dish);pSay(g,b);}
    else pSay(g,GLINES[(int)floor(frand()*NGL)]);
    return;}
  if(pTgt<0)return;
  PThing*t=&pth[pTgt];char b[96];
  switch(t->k){
    case PK_TREE:case PK_BUSH:case PK_BED:{const int s=ripeSlot(t);
      if(s>=0){t->gr[s]=0;basket[t->it]++;pHarv++;score+=10;sndPluck();
        const float*q=t->sp[s];const double x=t->x+q[0],y=t->y+q[1],z=t->z+q[2];
        for(int i=0;i<4;i++)addPart((Part){.k=0,.x=x,.y=y,.z=z,.vx=rnd(-1,1),.vy=rnd(0.5,2),.vz=rnd(-1,1),.life=0.5,.max=0.5,.size=0.03,.rot=rnd(0,TAU),.col={0.3,0.6,0.2},.hasCol=1});
        snprintf(b,sizeof b,"+1 %s  (%d)",ITM[t->it].one,basket[t->it]);toast(b,0xffffe08a,1.2);}
      else if(pWater>0&&t->wet<=0){pWater--;t->wet=40;score+=5;sndPour();
        for(int i=0;i<10;i++)addPart((Part){.k=0,.x=t->x+rnd(-t->r,t->r)*0.6,.y=t->y+1.2,.z=t->z+rnd(-t->r,t->r)*0.6,.vx=rnd(-.3,.3),.vy=rnd(-1,0),.vz=rnd(-.3,.3),.life=0.6,.max=0.6,.size=0.04,.col={0.4,0.65,1},.hasCol=1});
        toast("WATERED \xc2\xb7 IT GROWS FASTER NOW",0xff9fd8ff,1.6);}
      break;}
    case PK_HIVE:if(t->cd<=0){basket[IT_HONEY]++;pHarv++;score+=20;t->cd=45;sndNoise(0,0.9,FT_BP,240,6,0.12,0,260);
        if(frand()<0.3){PL.hurt=mind(1,PL.hurt+0.35);shake+=0.25;toast("+1 HONEY JAR \xc2\xb7 A BEE GOT YOU. WORTH IT.",0xffffc040,2);}else toast("+1 HONEY JAR",0xffffc040,1.4);}break;
    case PK_COOP:if(t->aux>=1){const int n=(int)t->aux;basket[IT_EGG]+=n;pHarv+=n;score+=8*n;t->aux=0;snprintf(b,sizeof b,"+%d EGG%s",n,n>1?"S":"");toast(b,0xfff4ecd2,1.4);sndPluck();}break;
    case PK_WELL:if(pWater<8){pWater=8;sndNoise(0,0.5,FT_BP,600,1,0.1,0,1400);sndPour();toast("WATERING CAN FULL \xc2\xb7 8 WATERINGS",0xff9fd8ff,1.8);}
      else{PL.hp=mind(100,PL.hp+10);PL.stam=100;sndPour();toast("COLD WELL WATER",0xff9fd8ff,1.4);}break;
    case PK_TABLE:if(t->cd<=0){PL.hp=mind(100,PL.hp+25);PL.stam=100;t->cd=20;score+=5;sndPour();toast("A GLASS OF TEA FROM THE SAMOVAR",0xffffd27a,1.8);}break;
    case PK_BENCH:case PK_SWING:pSit=1+(t->k==PK_SWING);PL.crouch=1;PL.vx=PL.vz=0;PL.x=t->x;PL.z=t->z;PL.yaw=t->aux+M_PI;swingT=0;
      toast(t->k==PK_SWING?"YOU SWING A LITTLE. BIRDS. WIND. NOTHING ELSE.":"YOU SIT A WHILE. IT IS QUIET.",0xffe8e4d2,2.4);break;
    case PK_CAT:t->aux=2.5;score+=5;sndNoise(0,1.4,FT_LP,110,3,0.22,0,0);
      for(int i=0;i<4;i++)addPart((Part){.k=3,.x=t->x+rnd(-.2,.2),.y=t->y+0.4,.z=t->z+rnd(-.2,.2),.vx=rnd(-.3,.3),.vy=rnd(.6,1.2),.vz=rnd(-.3,.3),.life=0.9,.max=0.9,.size=0.04});
      toast(t->it==0?"THE CAT PURRS":t->it==1?"THE CAT ALLOWS IT":"THE CAT HEADBUTTS YOUR HAND",0xffffd27a,1.4);break;
  }
}
static int peaceCanRepeat(void){if(pTgt<0||pTgtG>=0)return 0;const PThing*t=&pth[pTgt];return (t->k==PK_TREE||t->k==PK_BUSH||t->k==PK_BED)&&ripeCount(t)>0;}
static void peaceEat(void){
  int best=-1;for(int i=0;i<IT_COUNT;i++)if(basket[i]>0&&i!=IT_HONEY&&ITM[i].food>0&&(best<0||ITM[i].food<ITM[best].food))best=i;
  if(best<0&&basket[IT_HONEY]>0)best=IT_HONEY;
  if(best<0){toast("THE BASKET IS EMPTY",0xffb9b39a,1.2);return;}
  basket[best]--;PL.hp=mind(100,PL.hp+ITM[best].food*2);PL.stam=mind(100,PL.stam+ITM[best].food*4);sndNoise(0,0.12,FT_BP,1300,1.5,0.12,0,0);sndNoise(0.16,0.1,FT_BP,1100,1.5,0.1,0,0);
  char b[64];if(best==IT_MILK)snprintf(b,sizeof b,"DRANK A JUG OF MILK");else snprintf(b,sizeof b,best==IT_HONEY?"A SPOON OF HONEY":"ATE %s %s",best==IT_EGG?"AN":"A",ITM[best].one);toast(b,0xffffe08a,1.4);
}
static void peaceTarget(void){
  pTgt=-1;pTgtG=-1;pTgtC=-1;pTgtB=-1;pPrompt[0]=0;if(!PL.alive)return;
  if(pRide>=0){snprintf(pPrompt,sizeof pPrompt,"*F* get off \xc2\xb7 W/S walk \xc2\xb7 A/D turn");return;}
  double best=1e9;const double fx=sin(PL.yaw),fz=cos(PL.yaw);
  for(int i=0;i<nPth;i++){const PThing*t=&pth[i];const double dx=t->x-PL.x,dz=t->z-PL.z,d=hyp2(dx,dz),e=d-t->r;if(e>1.7||fabs(t->y-PL.y)>2.5)continue;
    const double al=d>0.01?(dx*fx+dz*fz)/d:1;if(al<0.2&&e>0.4)continue;const double sc=e+(1-al)*1.2;if(sc<best){best=sc;pTgt=i;}}
  for(int i=0;i<nGard;i++){const Gard*g=&gard[i];const double dx=g->x-PL.x,dz=g->z-PL.z,d=hyp2(dx,dz);if(d>2.4)continue;const double al=d>0.01?(dx*fx+dz*fz)/d:1;if(al<0.3)continue;
    const double sc=d-0.6+(1-al)*1.2;if(sc<best){best=sc;pTgtG=i;pTgt=-1;}}
  for(int i=0;i<nCrit;i++){const Critter*c=&crit[i];if(c->sp==SP_BIRD)continue;const double dx=c->x-PL.x,dz=c->z-PL.z,d=hyp2(dx,dz),e=d-SPD[c->sp].rad*c->sc;if(e>1.5)continue;
    const double al=d>0.01?(dx*fx+dz*fz)/d:1;if(al<0.3&&e>0.3)continue;const double sc=e+(1-al)*1.2;if(sc<best){best=sc;pTgtC=i;pTgt=-1;pTgtG=-1;}}
  if(pSit){snprintf(pPrompt,sizeof pPrompt,"*F* stand up");return;}
  if(beachTarget(best)){pTgt=-1;pTgtG=-1;pTgtC=-1;return;}
  if(pTgtC>=0){critPrompt(&crit[pTgtC]);return;}
  if(pTgtG>=0){const Gard*g=&gard[pTgtG];
    if(g->want>=0&&basket[g->want]>=g->wantN)snprintf(pPrompt,sizeof pPrompt,"*F* give \"%s\" %d %s",GNAME[g->name],g->wantN,g->wantN>1?ITM[g->want].many:ITM[g->want].one);
    else{snprintf(pPrompt,sizeof pPrompt,"*F* talk to \"%s\"",GNAME[g->name]);}return;}
  if(pTgt<0){return;}const PThing*t=&pth[pTgt];
  switch(t->k){
    case PK_TREE:case PK_BUSH:case PK_BED:{const int n=ripeCount(t);
      if(n)snprintf(pPrompt,sizeof pPrompt,"*F* pick %s \xc2\xb7 %d ripe",ITM[t->it].one,n);
      else if(t->wet>0)snprintf(pPrompt,sizeof pPrompt,"%s \xc2\xb7 watered, growing",ITM[t->it].many);
      else if(pWater>0)snprintf(pPrompt,sizeof pPrompt,"*F* water the %s",ITM[t->it].many);
      else{snprintf(pPrompt,sizeof pPrompt,"%s \xc2\xb7 not ripe \xc2\xb7 fill a can at a well",ITM[t->it].many);}break;}
    case PK_HIVE:if(t->cd<=0)snprintf(pPrompt,sizeof pPrompt,"*F* take honey (bees!)");else snprintf(pPrompt,sizeof pPrompt,"the bees are busy \xc2\xb7 %ds",(int)ceil(t->cd));break;
    case PK_COOP:if(t->aux>=1)snprintf(pPrompt,sizeof pPrompt,"*F* collect %d egg%s",(int)t->aux,t->aux>=2?"s":"");else snprintf(pPrompt,sizeof pPrompt,"no eggs yet");break;
    case PK_WELL:snprintf(pPrompt,sizeof pPrompt,pWater<8?"*F* fill the watering can":"*F* drink");break;
    case PK_TABLE:if(t->cd<=0)snprintf(pPrompt,sizeof pPrompt,"*F* tea from the samovar");else snprintf(pPrompt,sizeof pPrompt,"the samovar is heating up");break;
    case PK_BENCH:snprintf(pPrompt,sizeof pPrompt,"*F* sit");break;
    case PK_SWING:snprintf(pPrompt,sizeof pPrompt,"*F* swing");break;
    case PK_CAT:snprintf(pPrompt,sizeof pPrompt,"*F* pet the cat");break;
  }
}
/* ---- the beach (PEACE): sand and surf past the north edge (z > WORLD), a beach party with DJ Kokos,
 *      the Coconut Funworld fort, dancers, a drum and bass soundtrack and a D&B race ---- */
#define BPLEV 1.3     /* party pad: stage, dance floor, bonfire */
#define BFLEV 2.7     /* fort pad */
#define BFX0 121.0
#define BFX1 137.0
#define BFZ0 195.5
#define BFZ1 204.5
static double bSS(double a,double b,double x){const double t=clampd((x-a)/(b-a),0,1);return t*t*(3-2*t);}
static double bPad(double x,double z,double x0,double x1,double z0,double z1){return bSS(x0-3,x0,x)*(1-bSS(x1,x1+3,x))*bSS(z0-3,z0,z)*(1-bSS(z1,z1+3,z));}
/* sand height south of the map edge: the land's own edge, a low dune, then a gentle slope into the sea (shore near z 212) */
static double beachH(double x,double z){
  const double u=z-WORLD,e=terrainH(clampd(x,0,WORLD-0.001),WORLD-0.001);
  const double dune=0.5*sin(clampd(u/6,0,1)*M_PI)*(0.65+0.35*sin(x*0.21)+0.2*sin(x*0.57+1.3));
  const double plane=0.9-0.075*(u-8)+0.1*sin(x*0.13)+0.05*sin(x*0.41+z*0.2);
  double h=lerp(e+dune,plane,bSS(3,16,u));
  h=lerp(h,BPLEV,bPad(x,z,84,108,195,204));
  h=lerp(h,BFLEV,bPad(x,z,BFX0-1,BFX1+1,195,205));
  return h<-3.2?-3.2:h;
}
static double sandAt(double x,double z){return x<0||x>WORLD?-3.2:beachH(x,z);}
static int beachBuilt=0,bRace=0,bDance=0,bSeen=0;   /* bRace: 1 countdown, 2 racing, 3 results */
static double bT=0,bBeat=0,bRaceT=0,bCount=0,bBest=0,bBarCd=0,bFireCd=0,bDanceN=0,bEndT=0;
static int64_t mT0=-1;static long mStep=0;
static Mesh M_BSKIRT,M_BLEI;
static void skiMeshes(void);static void buildIslands(void);static void seaLifeBuild(void);
typedef struct{double x,y,z,yaw,ph,lineT;int style,skin,hair,flw,name;char line[100];}Dancer;
#define BMAXD 16
static Dancer dnc[BMAXD];static int nDnc=0;
static const char*DNAME[16]={"KOKOSKA","PALMA","MANGO","LAGUNA","HVYLIA","SONECHKO","PERLYNA","MALYNKA","ZORIA","CHAIKA","KORAL","LILIA","IRIS","BRIZ","VISHNIA","DJ KOKOS"};
static const char*DLINES[]={"Welcome to Coconut Funworld!","174 BPM. Keep up, soldier!","The bass is louder than the drones ever were.",
  "Talk to DJ Kokos and race the jet skis!","Peace tastes like coconut.","Sand in my shoes, bass in my bones.","High five! Now dance!",
  "The sea came back. So did we.","Grab a cocktail at the fort bar!","Last summer we hid. This summer we dance.","Shake the palms, the coconuts are ripe!"};
#define NDL ((int)(sizeof DLINES/sizeof DLINES[0]))
static void dSay(Dancer*d,const char*s){snprintf(d->line,sizeof d->line,"%s",s);d->lineT=4;}
enum{BS_DJ,BS_BAR,BS_FIRE,BS_FLOOR,BS_DANCE,BS_DANCER=16,BS_SL=40};

/* ---- building ---- */
static void bAdd(MB*mb){addStaticTo(mb,I3,&PSTv,&nPST,&capPST);}
static void bBoxCol(double x0,double z0,double x1,double z1,double top){addCol((Coll){.k=1,.pc=1,.x=(x0+x1)/2,.z=(z0+z1)/2,.hx=(x1-x0)/2,.hz=(z1-z0)/2,.c=1,.s=0,.top=top});}
static void bMeshes(void){
  MB b;mbInit(&b,32);
  for(int i=0;i<16;i++){const double a0=i*TAU/16,a1=(i+1)*TAU/16,rb=(i&1)?0.25:0.23,yb=(i&1)?-0.42:-0.38;const Col3 c=(i&1)?CL(0.82,0.7,0.38):CL(0.46,0.66,0.26);
    mbQuadN(&b,V(sin(a0)*0.16,0,cos(a0)*0.16),V(sin(a1)*0.16,0,cos(a1)*0.16),V(sin(a1)*rb,yb,cos(a1)*rb),V(sin(a0)*rb,yb,cos(a0)*rb),TX_HAY,c,V(sin((a0+a1)/2),0.3,cos((a0+a1)/2)),1);}
  mbCyl(&b,0,0,-0.03,0.04,0.165,0.165,10,TX_FLAT,CL(1,0.42,0.7),0);M_BSKIRT=mbMesh(&b);
  mbInit(&b,32);static const double LC[4][3]={{1,0.4,0.7},{1,0.85,0.2},{1,1,0.95},{1,0.55,0.2}};
  for(int i=0;i<12;i++){const double a=i*TAU/12;const int st=b.n;mbOcta(&b,0.045,TX_FLAT,CL(LC[i&3][0],LC[i&3][1],LC[i&3][2]));mbXf(&b,st,mT(sin(a)*0.13,-0.02*cos(a),cos(a)*0.12));}
  M_BLEI=mbMesh(&b);mbFree(&b);
  skiMeshes();
}
static void bPalm(double x,double z,double lean,double lyaw){
  MB mb;mbInit(&mb,32);const double h=rr(5.2,7.8),g=beachH(x,z),sx=sin(lyaw),sz=cos(lyaw);
  for(int k=0;k<8;k++){const double t0=k/8.0,t1=(k+1)/8.0,ax=sx*lean*t0*t0,az=sz*lean*t0*t0,bx=sx*lean*t1*t1,bz=sz*lean*t1*t1,ya=h*t0,yb=h*t1;
    const double dx=bx-ax,dz=bz-az,dy=yb-ya,len=hyp3(dx,dy,dz),tilt=atan2(hyp2(dx,dz),dy);const int st=mb.n;
    mbCyl(&mb,0,0,-0.05,len,0.2-0.06*t0,0.2-0.06*t1,6,TX_BARK,k&1?CL(0.86,0.76,0.6):CL(0.74,0.64,0.5),0);mbXf(&mb,st,mC(3,mT(ax,ya,az),mRY(atan2(dx,dz)),mRX(tilt)));}
  const double tx=sx*lean,tz=sz*lean;
  for(int f=0;f<9;f++){const double a=f*TAU/9+rr(-0.2,0.2),ca=sin(a),cz=cos(a),L=rr(2.4,3.2),droop=rr(0.6,1.2);
    double px=tx,py=h,pz=tz;const Col3 c=cjit(0.3,0.6,0.22,0.12);
    for(int s=1;s<=5;s++){const double t=s/5.0,nx=tx+ca*L*t,nz=tz+cz*L*t,ny=h+0.5*t-droop*t*t*1.6,w=0.42*sin(t*M_PI)+0.08;
      const double qx=cz*w,qz=-ca*w;
      mbTri(&mb,V(px,py,pz),V(nx+qx,ny-0.12,nz+qz),V(nx,ny,nz),TX_LEAF,c,0,1,NULL,NULL);
      mbTri(&mb,V(px,py,pz),V(nx,ny,nz),V(nx-qx,ny-0.12,nz-qz),TX_LEAF,c,0,1,NULL,NULL);
      mbTri(&mb,V(px,py,pz),V(nx,ny,nz),V(px,py+0.02,pz),TX_LEAF,c,3,1,NULL,NULL);
      px=nx;py=ny;pz=nz;}}
  {const int st=mb.n;mbIco(&mb,0.3,TX_BARK,CL(0.55,0.42,0.28));mbXf(&mb,st,mT(tx,h-0.1,tz));}
  addStaticTo(&mb,mT(x,g-0.1,z),&PSTv,&nPST,&capPST);pCirc(x,z,0.25,h);
  PThing*t=pThing(PK_TREE,IT_COCONUT,x,z,0.9);if(!t)return;t->y=g-0.1;
  for(int i=0;i<6;i++){const double a=i*TAU/6+rr(-0.3,0.3);pSlot(t,tx+sin(a)*0.33,h-0.32-rr(0,0.12),tz+cos(a)*0.33);}
}
static void bUmbrella(double x,double z){
  MB mb;mbInit(&mb,32);static const double UC[5][3]={{0.95,0.25,0.35},{0.2,0.6,0.95},{1,0.8,0.15},{0.3,0.8,0.5},{1,0.5,0.75}};
  const double*c1=UC[(int)floor(RNG()*5)];const double tl=rr(-0.15,0.15),g=beachH(x,z);
  {const int st=mb.n;mbCyl(&mb,0,0,-0.4,2.4,0.035,0.035,5,TX_FLAT,CL(0.95,0.95,0.92),0);
    for(int i=0;i<10;i++){const double a0=i*TAU/10,a1=(i+1)*TAU/10;const Col3 c=(i&1)?CL(0.98,0.98,0.95):CL(c1[0],c1[1],c1[2]);
      mbTri(&mb,V(0,2.55,0),V(sin(a0)*1.5,2.05,cos(a0)*1.5),V(sin(a1)*1.5,2.05,cos(a1)*1.5),TX_FLAT,c,2,1,NULL,NULL);}
    mbXf(&mb,st,mRX(tl));}
  for(int k=-1;k<=1;k+=2){const double lx=k*0.9;const Col3 cu=CL(c1[0]*0.9,c1[1]*0.9,c1[2]*0.9);
    mbBox(&mb,lx-0.32,0.18,-0.9,lx+0.32,0.3,0.6,TX_PLANK,CL(0.9,0.86,0.8),NULL);
    {const int st=mb.n;mbBox(&mb,lx-0.32,0,-0.02,lx+0.32,0.7,0.1,TX_PLANK,CL(0.9,0.86,0.8),NULL);mbXf(&mb,st,mC(2,mT(0,0.25,0.6),mRX(-0.5)));}
    mbBox(&mb,lx-0.28,0.3,-0.85,lx+0.28,0.36,0.55,TX_FLAT,cu,NULL);}
  if(RNG()<0.6){const double tx=rr(-0.5,0.5);mbBox(&mb,tx+1.4,0.01,-0.9,tx+2.2,0.03,0.9,TX_FLAT,RNG()<0.5?CL(0.2,0.75,0.85):CL(1,0.55,0.3),NULL);}
  addStaticTo(&mb,mC(2,mT(x,g,z),mRY(rr(-0.4,0.4))),&PSTv,&nPST,&capPST);
  pCirc(x,z,0.12,2.4);
}
static void bSurfboard(double x,double z){
  MB mb;mbInit(&mb,32);const Col3 c=RNG()<0.5?CL(1,0.45,0.2):CL(0.3,0.85,0.95);
  mbBox(&mb,-0.26,0,-0.04,0.26,2.0,0.04,TX_FLAT,c,NULL);mbBox(&mb,-0.08,0.1,-0.05,0.08,1.9,0.05,TX_FLAT,CL(0.98,0.98,0.95),NULL);
  {const int st=mb.n;mbOcta(&mb,0.27,TX_FLAT,c);mbXf(&mb,st,mC(2,mT(0,2.0,0),mS(1,0.9,0.15)));}
  addStaticTo(&mb,mC(3,mT(x,beachH(x,z)-0.4,z),mRY(rr(0,TAU)),mRZ(rr(-0.15,0.15))),&PSTv,&nPST,&capPST);pCirc(x,z,0.2,1.8);
}
static void bTorch(MB*mb,double x,double z,double y){mbCyl(mb,x,z,y-0.4,y+1.9,0.05,0.045,5,TX_BARK,CL(0.85,0.75,0.55),0);mbCyl(mb,x,z,y+1.75,y+2.05,0.09,0.12,6,TX_HAY,W1,1);}
static void bStage(void){
  const double L=BPLEV;const Col3 dk=CL(0.16,0.16,0.18),sil=CL(0.78,0.8,0.84),pk=CL(1,0.35,0.7),bm=CL(0.86,0.8,0.55);
  MB mb;mbInit(&mb,32);
  mbBox(&mb,91,L-1,193.2,101,L+0.9,196.6,TX_PLANK,CL(0.5,0.42,0.36),"b");mbBox(&mb,91.1,L-0.3,196.6,100.9,L+0.88,196.64,TX_FLAT,dk,NULL);
  mbBox(&mb,94.2,L+0.9,194.7,97.8,L+1.9,195.6,TX_FLAT,dk,"b");mbBox(&mb,94.2,L+1.0,195.6,97.8,L+1.8,195.64,TX_FLAT,pk,NULL);
  for(int s=-1;s<=1;s+=2){mbCyl(&mb,96+s*1.1,195.1,L+1.9,L+1.95,0.3,0.3,10,TX_FLAT,CL(0.1,0.1,0.1),1);}
  mbBox(&mb,95.6,L+1.9,194.85,96.4,L+1.98,195.4,TX_FLAT,CL(0.3,0.3,0.34),NULL);
  /* truss frame */
  for(int sx=-1;sx<=1;sx+=2)for(int sz=0;sz<2;sz++){const double px=96+sx*4.7,pz=sz?196.3:193.5;mbBox(&mb,px-0.15,L-0.5,pz-0.15,px+0.15,L+5.5,pz+0.15,TX_FLAT,sil,NULL);}
  mbBox(&mb,91.15,L+5.2,196.15,100.85,L+5.5,196.45,TX_FLAT,sil,NULL);mbBox(&mb,91.15,L+5.2,193.35,100.85,L+5.5,193.65,TX_FLAT,sil,NULL);
  for(int sx=-1;sx<=1;sx+=2)mbBox(&mb,96+sx*4.7-0.15,L+5.2,193.5,96+sx*4.7+0.15,L+5.5,196.3,TX_FLAT,sil,NULL);
  /* banner over the stage */
  mbBox(&mb,92.5,L+4.3,196.2,99.5,L+5.15,196.26,TX_FLAT,pk,NULL);
  /* speaker stacks */
  for(int s=-1;s<=1;s+=2){const double cx=96+s*6.8;mbBox(&mb,cx-0.8,L-0.3,194.6,cx+0.8,L+3.0,196.0,TX_FLAT,dk,"b");
    for(int k=0;k<3;k++){const double y=L+0.55+k*0.95;const int st=mb.n;mbCyl(&mb,0,0,0,0.06,k==0?0.55:0.32,k==0?0.45:0.25,10,TX_FLAT,CL(0.32,0.32,0.36),1);mbXf(&mb,st,mC(2,mT(cx,y,196.0),mRX(M_PI/2)));}}
  /* dance floor deck */
  mbBox(&mb,91.8,L-0.6,197,100.2,L+0.22,203.2,TX_PLANK,CL(0.36,0.34,0.38),"b");
  addStaticTo(&mb,I3,&PSTv,&nPST,&capPST);
  bBoxCol(91,193.2,101,196.6,L+0.9);bBoxCol(91.8,197,100.2,203.2,L+0.22);
  for(int s=-1;s<=1;s+=2){bBoxCol(96+s*6.8-0.8,194.6,96+s*6.8+0.8,196.0,L+3);}
  /* bonfire with log benches, torches and string-light poles */
  mbInit(&mb,32);
  for(int i=0;i<10;i++){const double a=i*TAU/10;const int st=mb.n;mbIco(&mb,0.22,TX_CONC,CL(0.6,0.58,0.55));mbXf(&mb,st,mT(86+sin(a)*0.9,L+0.05,201.5+cos(a)*0.9));}
  for(int i=0;i<4;i++){const int st=mb.n;mbCyl(&mb,0,0,-0.6,0.6,0.09,0.09,5,TX_BARK,W1,1);mbXf(&mb,st,mC(4,mT(86,L+0.3,201.5),mRY(i*M_PI/4),mRX(M_PI/2-0.6),mT(0,0,0)));}
  for(int i=0;i<3;i++){const double a=0.9+i*1.5;const int st=mb.n;mbCyl(&mb,0,0,-1,1,0.22,0.22,7,TX_BARK,bm,1);mbXf(&mb,st,mC(3,mT(86+sin(a)*2.6,L+0.2,201.5+cos(a)*2.6),mRY(a+M_PI/2),mRX(M_PI/2)));
    addCol((Coll){.k=1,.pc=1,.x=86+sin(a)*2.6,.z=201.5+cos(a)*2.6,.hx=1,.hz=0.22,.c=cos(a+M_PI/2),.s=sin(a+M_PI/2),.top=L+0.42});}
  static const double TP[6][2]={{84.6,196.2},{84.6,204.6},{107.4,196.2},{107.4,204.6},{90,206},{102,206}};
  for(int i=0;i<6;i++)bTorch(&mb,TP[i][0],TP[i][1],beachH(TP[i][0],TP[i][1]));
  static const double LP[5][2]={{84.5,198},{84.5,205.4},{96,206.4},{107.5,205.4},{107.5,198}};
  for(int i=0;i<5;i++){const double g=beachH(LP[i][0],LP[i][1]);mbCyl(&mb,LP[i][0],LP[i][1],g-0.4,BPLEV+3.6,0.07,0.06,5,TX_BARK,CL(0.85,0.78,0.5),0);pCirc(LP[i][0],LP[i][1],0.1,3);}
  addStaticTo(&mb,I3,&PSTv,&nPST,&capPST);
}
static void bFort(void){
  const double L=BFLEV;const Col3 lg=CL(0.86,0.74,0.56),pk=CL(1,0.38,0.72),tq=CL(0.2,0.82,0.84);
  /* palisade, one static per side; the gate faces the party (west) */
  for(int side=0;side<4;side++){MB mb;mbInit(&mb,32);const int alongX=side<2;const double a0=alongX?BFX0:BFZ0,a1=alongX?BFX1:BFZ1,fix=side==0?BFZ0:side==1?BFZ1:side==2?BFX0:BFX1;
    for(double p=a0;p<=a1+0.01;p+=0.44){if(side==2&&p>198.4&&p<201.6)continue;const double x=alongX?p:fix,z=alongX?fix:p,ht=rr(3.0,3.4);
      mbCyl(&mb,x,z,L-0.6,L+ht,0.21,0.21,6,TX_BARK,cjit(lg.r,lg.g,lg.b,0.08),0);mbCyl(&mb,x,z,L+ht,L+ht+0.45,0.21,0.0,6,TX_BARK,lg,0);}
    {const double y=L+2.2;if(alongX)mbBox(&mb,a0,y,fix-0.3,a1,y+0.16,fix-0.22,TX_BARK,lg,NULL);else{mbBox(&mb,fix-0.3,y,a0,fix-0.22,y+0.16,a1,TX_BARK,lg,NULL);}}
    bAdd(&mb);
    if(side==2){bBoxCol(BFX0-0.25,BFZ0,BFX0+0.25,198.4,L+3.2);bBoxCol(BFX0-0.25,201.6,BFX0+0.25,BFZ1,L+3.2);}
    else if(alongX){bBoxCol(BFX0,fix-0.25,BFX1,fix+0.25,L+3.2);}else{bBoxCol(fix-0.25,BFZ0,fix+0.25,BFZ1,L+3.2);}}
  MB mb;mbInit(&mb,32);
  /* corner towers: four posts, a deck at 4 m, a railing and a flag pole */
  for(int cx=0;cx<2;cx++)for(int cz=0;cz<2;cz++){const double tx=cx?BFX1:BFX0,tz=cz?BFZ1:BFZ0;
    for(int px=-1;px<=1;px+=2)for(int pz=-1;pz<=1;pz+=2)mbCyl(&mb,tx+px*1.05,tz+pz*1.05,L-0.5,L+5.1,0.14,0.13,6,TX_BARK,lg,0);
    mbBox(&mb,tx-1.3,L+4.0,tz-1.3,tx+1.3,L+4.25,tz+1.3,TX_PLANK,CL(0.8,0.68,0.5),NULL);
    for(int s=0;s<4;s++){const double o=s<2?(s?1.25:-1.25):0;if(s<2)mbBox(&mb,tx-1.3,L+4.95,tz+o-0.05,tx+1.3,L+5.05,tz+o+0.05,TX_BARK,lg,NULL);
      else mbBox(&mb,tx+(s==3?1.25:-1.25)-0.05,L+4.95,tz-1.3,tx+(s==3?1.25:-1.25)+0.05,L+5.05,tz+1.3,TX_BARK,lg,NULL);}
    mbCyl(&mb,tx+1.15,tz+1.15,L+4.25,L+7.2,0.04,0.035,5,TX_FLAT,CL(0.9,0.9,0.92),0);}
  /* the gate: two big posts, a lintel log and the sign board */
  for(int s=-1;s<=1;s+=2)mbCyl(&mb,BFX0,200+s*1.6,L-0.6,L+4.7,0.3,0.28,7,TX_BARK,lg,1);
  {const int st=mb.n;mbCyl(&mb,0,0,-2.1,2.1,0.24,0.24,7,TX_BARK,lg,1);mbXf(&mb,st,mC(2,mT(BFX0,L+4.4,200),mRX(M_PI/2)));}
  mbBox(&mb,BFX0-0.32,L+3.45,198.5,BFX0-0.2,L+4.15,201.5,TX_FLAT,pk,NULL);
  {const int st=mb.n;mbIco(&mb,0.26,TX_BARK,CL(0.55,0.4,0.25));mbXf(&mb,st,mT(BFX0-0.4,L+3.8,198.5));}
  {const int st=mb.n;mbIco(&mb,0.26,TX_BARK,CL(0.55,0.4,0.25));mbXf(&mb,st,mT(BFX0-0.4,L+3.8,201.5));}
  /* tiki bar: bamboo counter, thatched roof, bottles, stools */
  mbBox(&mb,130.4,L,198,131.2,L+1.1,202,TX_PLANK,CL(0.9,0.8,0.5),"b");mbBox(&mb,130.25,L+1.1,197.9,131.35,L+1.18,202.1,TX_PLANK,CL(0.7,0.5,0.32),NULL);
  for(double z=198.2;z<202;z+=0.3)mbCyl(&mb,130.36,z,L,L+1.08,0.05,0.05,5,TX_FLAT,(((int)((z-198)*3.4))&1)?CL(0.86,0.8,0.42):CL(0.6,0.75,0.35),0);
  for(int px=0;px<2;px++)for(int pz=0;pz<2;pz++)mbCyl(&mb,px?133.4:129.9,pz?202.5:197.5,L,L+2.6,0.07,0.07,5,TX_BARK,CL(0.86,0.8,0.5),0);
  {const double y0=L+2.5,y1=L+3.5,ax=128.9,bx=134.4,az=196.6,bz=203.4,mx=131.65,mz=200;
    mbTri(&mb,V(ax,y0,az),V(bx,y0,az),V(mx,y1,mz),TX_HAY,W1,7,1,NULL,NULL);mbTri(&mb,V(bx,y0,az),V(bx,y0,bz),V(mx,y1,mz),TX_HAY,W1,7,1,NULL,NULL);
    mbTri(&mb,V(bx,y0,bz),V(ax,y0,bz),V(mx,y1,mz),TX_HAY,W1,7,1,NULL,NULL);mbTri(&mb,V(ax,y0,bz),V(ax,y0,az),V(mx,y1,mz),TX_HAY,W1,7,1,NULL,NULL);}
  mbBox(&mb,133.2,L+1.2,198.2,133.5,L+1.26,201.8,TX_PLANK,W1,NULL);
  {static const double BC[5][3]={{0.3,0.7,0.35},{0.75,0.45,0.15},{0.25,0.5,0.9},{0.95,0.85,0.4},{0.9,0.3,0.4}};
    for(int i=0;i<10;i++){const double*c=BC[i%5];mbCyl(&mb,133.35,198.4+i*0.36,L+1.26,L+1.55,0.05,0.05,5,TX_FLAT,CL(c[0],c[1],c[2]),1);mbCyl(&mb,133.35,198.4+i*0.36,L+1.55,L+1.65,0.05,0.02,5,TX_FLAT,CL(c[0],c[1],c[2]),1);}}
  for(int i=0;i<3;i++){const double z=198.8+i*1.2;mbCyl(&mb,129.5,z,L,L+0.7,0.05,0.05,4,TX_FLAT,CL(0.4,0.4,0.42),0);mbCyl(&mb,129.5,z,L+0.7,L+0.78,0.2,0.2,8,TX_FLAT,i==1?pk:tq,1);}
  /* bean bags and a rug in the yard */
  mbBox(&mb,124,L+0.01,198.4,127.4,L+0.03,201.6,TX_FLAT,CL(0.95,0.55,0.35),NULL);
  for(int i=0;i<4;i++){const int st=mb.n;mbIco(&mb,0.45,TX_FLAT,i&1?pk:tq);mbXf(&mb,st,mC(2,mT(124.6+(i&1)*2.2,L+0.25,198.9+(i>>1)*2.2),mS(1,0.55,1)));}
  bAdd(&mb);
  bBoxCol(130.25,197.9,131.35,202.1,L+1.18);bBoxCol(133.1,198.1,133.6,201.9,L+1.6);
  for(int cx=0;cx<2;cx++)for(int cz=0;cz<2;cz++)bBoxCol((cx?BFX1:BFX0)-1.2,(cz?BFZ1:BFZ0)-1.2,(cx?BFX1:BFX0)+1.2,(cz?BFZ1:BFZ0)+1.2,L+3.2);
  for(int s=-1;s<=1;s+=2)pCirc(BFX0,200+s*1.6,0.32,L+4.7);
}
static void bDancer(double x,double y,double z,double yaw,int style){
  if(nDnc>=BMAXD){return;}Dancer*d=&dnc[nDnc];memset(d,0,sizeof*d);d->x=x;d->y=y;d->z=z;d->yaw=yaw;d->style=style;d->ph=RNG();
  d->skin=(int)floor(RNG()*5);d->hair=(int)floor(RNG()*6);d->flw=(int)floor(RNG()*4);d->name=nDnc;nDnc++;}
/* ---- more plants in PEACE: tropical plants along the beach, and hollyhocks, lupins, lilacs and
 *      peonies around the dachas and out in the meadows. All on their own seeds. ---- */
static void tropPlant(MB*mb,int k,double x,double y,double z){
  switch(k){
    case 0:{ /* banana: a soft trunk, huge drooping leaves and a bunch */
      const double h=rr(1.8,2.8);mbCyl(mb,x,z,y-0.2,y+h,0.15,0.1,6,TX_BARK,CL(0.55,0.62,0.32),0);
      for(int f=0;f<7;f++){const double a=f*TAU/7+rr(-0.3,0.3),ca=sin(a),cz=cos(a),L=rr(1.5,2.2);double px=x,py=y+h,pz=z;const Col3 c=cjit(0.36,0.72,0.26,0.1);
        for(int s=1;s<=3;s++){const double t=s/3.0,nx=x+ca*L*t,nz=z+cz*L*t,ny=y+h+0.7*t-1.1*t*t,w=0.42*sin(t*M_PI*0.85)+0.06,qx=cz*w,qz=-ca*w;
          mbTri(mb,V(px,py,pz),V(nx+qx,ny,nz+qz),V(nx,ny+0.04,nz),TX_LEAF,c,0,1,NULL,NULL);mbTri(mb,V(px,py,pz),V(nx,ny+0.04,nz),V(nx-qx,ny,nz-qz),TX_LEAF,c,0,1,NULL,NULL);px=nx;py=ny;pz=nz;}}
      {const int st=mb->n;mbOcta(mb,0.2,TX_FLAT,CL(0.72,0.8,0.25));mbXf(mb,st,mC(2,mT(x+0.18,y+h-0.35,z),mS(0.9,1.4,0.9)));}break;}
    case 1:{ /* hibiscus bush with big flowers */
      const double r=rr(0.55,0.85);{const int st=mb->n;mbIco(mb,r,TX_LEAF,cjit(0.24,0.5,0.2,0.1));mbXf(mb,st,mC(2,mT(x,y+r*0.6,z),mS(1,0.8,1)));}
      static const double HC[4][3]={{0.95,0.12,0.2},{1,0.42,0.62},{1,0.55,0.12},{1,0.9,0.25}};const double*c=HC[(int)floor(RNG()*4)];
      for(int i=0;i<8;i++){const double a=RNG()*TAU,e=rr(0.0,1.2);wfHead(mb,x+cos(a)*cos(e)*r*1.02,y+r*0.6+sin(e)*r*0.8,z+sin(a)*cos(e)*r*1.02,0.13,0.9,CL(c[0],c[1],c[2]));}break;}
    case 2:{ /* agave: a rosette of spiky blue-green blades */
      for(int i=0;i<11;i++){const double a=i*TAU/11+rr(-0.2,0.2),ca=sin(a),cz=cos(a),L=rr(0.7,1.15),up=rr(0.4,0.9);
        mbTri(mb,V(x+cz*0.09,y,z-ca*0.09),V(x+ca*L*0.75,y+up*L,z+cz*L*0.75),V(x-cz*0.09,y,z+ca*0.09),TX_FLAT,CL(0.42,0.62,0.52),0,1,NULL,NULL);}break;}
    case 3:{ /* bird of paradise: paddle leaves and orange-and-blue flower heads */
      for(int i=0;i<5;i++){const double a=RNG()*TAU,ca=sin(a)*0.25,cz=cos(a)*0.25,h=rr(0.9,1.4);
        mbTri(mb,V(x,y,z),V(x+ca+cz*0.18,y+h,z+cz-ca*0.18),V(x+ca-cz*0.18,y+h,z+cz+ca*0.18),TX_LEAF,CL(0.22,0.5,0.28),0,1,NULL,NULL);}
      for(int i=0;i<3;i++){const double a=RNG()*TAU,ca=sin(a),cz=cos(a),h=rr(1.0,1.3),bx=x+ca*0.2,bz=z+cz*0.2;
        mbTri(mb,V(bx,y,bz),V(bx+0.02,y+h,bz),V(bx-0.02,y+h,bz),TX_FLAT,CL(0.3,0.5,0.25),0,1,NULL,NULL);
        mbTri(mb,V(bx,y+h,bz),V(bx+ca*0.35,y+h+0.05,bz+cz*0.35),V(bx,y+h+0.3,bz),TX_FLAT,CL(1,0.5,0.08),0,1,NULL,NULL);
        mbTri(mb,V(bx,y+h,bz),V(bx+ca*0.3,y+h+0.02,bz+cz*0.3),V(bx+cz*0.08,y+h+0.12,bz-ca*0.08),TX_FLAT,CL(0.2,0.35,0.95),0,1,NULL,NULL);}break;}
    default:{ /* monstera clump: broad split leaves low to the ground */
      for(int i=0;i<6;i++){const double a=i*TAU/6+rr(-0.3,0.3),ca=sin(a),cz=cos(a),L=rr(0.8,1.2),h=rr(0.4,0.8),w=0.38;
        const V3 b=V(x,y,z),m=V(x+ca*L*0.55,y+h,z+cz*L*0.55),t=V(x+ca*L,y+h*0.7,z+cz*L);const Col3 c=cjit(0.16,0.46,0.2,0.1);
        mbTri(mb,b,V(m.v[0]+cz*w,m.v[1]-0.05,m.v[2]-ca*w),t,TX_LEAF,c,0,1,NULL,NULL);mbTri(mb,b,t,V(m.v[0]-cz*w,m.v[1]-0.05,m.v[2]+ca*w),TX_LEAF,c,0,1,NULL,NULL);}break;}
  }
}
static void beachPlants(void){
  MB ch[12];for(int i=0;i<12;i++)mbInit(&ch[i],32);
  for(int k=0;k<150;k++){const double x=rr(2,190),z=WORLD+rr(0.3,9.5);const int kind=(int)floor(RNG()*5);
    if(bPad(x,z,84,108,195,204)>0.01||bPad(x,z,BFX0-1,BFX1+1,195,205)>0.01)continue;
    const double g=beachH(x,z);if(g<0.35)continue;
    const int n=kind==0?1:1+(int)floor(RNG()*2);
    for(int i=0;i<n;i++){const double px=x+rr(-1.2,1.2),pz=z+rr(-0.8,0.8);tropPlant(&ch[clampi((int)floor(px/16),0,11)],kind,px,beachH(px,pz)-0.05,pz);}}
  for(int i=0;i<12;i++)addStaticTo(&ch[i],I3,&PSTv,&nPST,&capPST);
}
static void gardenPlant(MB*mb,int k,double x,double y,double z){
  switch(k){
    case 0:{ /* hollyhock: a tall stalk hung with flowers, biggest at the bottom */
      static const double HC[5][3]={{1,0.45,0.65},{0.85,0.1,0.25},{1,0.95,0.85},{1,0.82,0.3},{0.55,0.15,0.35}};const double*c=HC[(int)floor(RNG()*5)];const double h=rr(1.6,2.3);
      mbTri(mb,V(x-0.03,y,z),V(x+0.03,y,z),V(x,y+h,z),TX_FLAT,CL(0.3,0.5,0.22),0,1,NULL,NULL);
      for(int i=0;i<7;i++){const double t=0.35+i*0.09,a=i*2.4;wfHead(mb,x+sin(a)*0.06,y+h*t,z+cos(a)*0.06,0.12*(1.1-t*0.6),0.9,CL(c[0],c[1],c[2]));}
      for(int i=0;i<3;i++){const double a=RNG()*TAU;mbTri(mb,V(x,y+0.15+i*0.2,z),V(x+sin(a)*0.35,y+0.25+i*0.2,z+cos(a)*0.35),V(x+sin(a+0.6)*0.3,y+0.3+i*0.2,z+cos(a+0.6)*0.3),TX_LEAF,CL(0.28,0.5,0.22),0,1,NULL,NULL);}break;}
    case 1:{ /* lupins: spikes in blue, purple, pink and white */
      static const double LC[4][3]={{0.35,0.4,0.95},{0.6,0.3,0.85},{1,0.5,0.75},{0.97,0.95,0.98}};const int n=3+(int)floor(RNG()*4);
      for(int i=0;i<n;i++){const double*c=LC[(int)floor(RNG()*4)];const double px=x+rr(-0.35,0.35),pz=z+rr(-0.35,0.35),h=rr(0.6,1.0);
        mbTri(mb,V(px-0.02,y,pz),V(px+0.02,y,pz),V(px,y+h*0.55,pz),TX_FLAT,CL(0.3,0.52,0.22),0,1,NULL,NULL);
        mbTri(mb,V(px-0.07,y+h*0.5,pz),V(px+0.07,y+h*0.5,pz),V(px,y+h,pz),TX_FLAT,CL(c[0],c[1],c[2]),0,1,NULL,NULL);
        mbTri(mb,V(px,y+h*0.5,pz-0.07),V(px,y+h*0.5,pz+0.07),V(px,y+h,pz),TX_FLAT,CL(c[0]*0.85,c[1]*0.85,c[2]*0.85),0,1,NULL,NULL);}
      for(int i=0;i<5;i++){const double a=i*TAU/5;mbTri(mb,V(x,y+0.15,z),V(x+sin(a)*0.3,y+0.12,z+cos(a)*0.3),V(x+sin(a+0.5)*0.3,y+0.12,z+cos(a+0.5)*0.3),TX_LEAF,CL(0.3,0.55,0.25),0,1,NULL,NULL);}break;}
    case 2:{ /* lilac: a big bush with purple and white flower cones */
      const double r=rr(0.9,1.3);{const int st=mb->n;mbIco(mb,r,TX_LEAF,cjit(0.24,0.46,0.2,0.1));mbXf(mb,st,mC(2,mT(x,y+r,z),mS(1,1.05,1)));}
      const int wh=RNG()<0.3;for(int i=0;i<9;i++){const double a=RNG()*TAU,e=rr(0.1,1.2);const int st=mb->n;mbOcta(mb,0.17,TX_FLAT,wh?CL(0.96,0.94,0.98):CL(0.72,0.5,0.86));
        mbXf(mb,st,mC(2,mT(x+cos(a)*cos(e)*r,y+r+sin(e)*r,z+sin(a)*cos(e)*r),mS(1,1.7,1)));}break;}
    default:{ /* peonies */
      static const double PC[3][3]={{1,0.6,0.75},{0.95,0.2,0.4},{1,0.92,0.92}};const double*c=PC[(int)floor(RNG()*3)];
      {const int st=mb->n;mbIco(mb,0.4,TX_LEAF,CL(0.22,0.48,0.22));mbXf(mb,st,mC(2,mT(x,y+0.3,z),mS(1,0.7,1)));}
      for(int i=0;i<5;i++){const double a=RNG()*TAU;const int st=mb->n;mbIco(mb,0.1,TX_FLAT,CL(c[0],c[1],c[2]));mbXf(mb,st,mT(x+cos(a)*0.3,y+0.55,z+sin(a)*0.3));}break;}
  }
}
static void pMeadows(void){
  const uint32_t saved=rngState;rngSeed(20260615);
  MB ch[144];for(int i=0;i<144;i++)mbInit(&ch[i],32);
  #define GP(k,wx,wz) do{const double _x=(wx),_z=(wz);gardenPlant(&ch[clampi((int)floor(_z/16),0,11)*12+clampi((int)floor(_x/16),0,11)],k,_x,terrainH(_x,_z)-0.03,_z);}while(0)
  /* hollyhocks along every front fence, lilacs at the corners, peonies by the gate */
  for(int pi=0;pi<nPlots;pi++){plotFrame(pi);const Plot*p=&plots[pi];double wx,wz;
    for(int i=0;i<7;i++){lw(rr(-p->hx+0.5,p->hx-0.5),-p->hz-0.55,&wx,&wz);if(critOpen(wx,wz,0.1,0))GP(0,wx,wz);}
    for(int c=0;c<4;c++){if(RNG()<0.35)continue;lw((c&1?1:-1)*(p->hx+1.6),(c&2?1:-1)*(p->hz+1.6),&wx,&wz);if(critOpen(wx,wz,0.6,0))GP(2,wx,wz);}
    for(int i=0;i<3;i++){lw(rr(-p->hx+1,p->hx-1),-p->hz-1.3,&wx,&wz);if(critOpen(wx,wz,0.3,0))GP(3,wx,wz);}}
  /* lupin meadows out on the steppe */
  for(int m=0;m<26;m++){const double cx=rr(10,WORLD-10),cz=rr(10,WORLD-10);if(!farFromPlots(cx,cz,2))continue;
    const int n=6+(int)floor(RNG()*10);for(int i=0;i<n;i++){const double x=cx+rr(-4,4),z=cz+rr(-4,4);if(critOpen(x,z,0.2,0))GP(1,x,z);}}
  #undef GP
  for(int i=0;i<144;i++)addStaticTo(&ch[i],I3,&PSTv,&nPST,&capPST);
  rngState=saved;
}
static void beachBuild(void){
  if(beachBuilt){return;}beachBuilt=1;bBuild=1;
  const uint32_t saved=rngState;rngSeed(20260704);pcPlot=-1;
  bMeshes();
  /* sand, 16 m chunks; 2 m cells to z 232, then coarser under the sea */
  double ZR[32];int nz=0;for(double z=WORLD;z<232.01;z+=2)ZR[nz++]=z;ZR[nz++]=236;ZR[nz++]=242;ZR[nz++]=250;ZR[nz++]=260;
  for(int cx=0;cx<12;cx++){MB mb;mbInit(&mb,32);const double x0=cx*16.0;
    for(int j=0;j<nz-1;j++)for(int i=0;i<8;i++){const double xa=x0+i*2,xb=xa+2,za=ZR[j],zb=ZR[j+1];
      const double h00=beachH(xa,za),h10=beachH(xb,za),h01=beachH(xa,zb),h11=beachH(xb,zb),hm=(h00+h10+h01+h11)/4,k=clampd((hm-0.2)/0.6,0,1),j2=1+rr(-0.03,0.03);
      const Col3 c=hm<-0.4?CL(0.62*j2,0.66*j2,0.62*j2):CL(lerp(0.74,1,k)*j2,lerp(0.68,1,k)*j2,lerp(0.6,1,k)*j2);
      mbQuadN(&mb,V(xa,h00,za),V(xb,h10,za),V(xb,h11,zb),V(xa,h01,zb),TX_SAND,c,V(0,1,0),0);
      if((cx==0&&i==0)||(cx==11&&i==7)){const double ex=cx==0?xa:xb,h0=cx==0?h00:h10,h1=cx==0?h01:h11;
        mbQuadN(&mb,V(ex,h0,za),V(ex,h1,zb),V(ex,-3.6,zb),V(ex,-3.6,za),TX_SAND,CL(0.8,0.74,0.62),V(cx==0?-1:1,0,0),0);}}
    /* dune grass and shells */
    for(int k=0;k<16;k++){const double x=rr(x0,x0+16),z=WORLD+rr(0.4,6);if(bPad(x,z,84,108,195,204)>0.01||bPad(x,z,BFX0-1,BFX1+1,195,205)>0.01)continue;
      const int st=mb.n;weeds(&mb,0,0,rr(0.4,0.95),5,cjit(0.56,0.62,0.3,0.1));mbXf(&mb,st,mT(x,beachH(x,z)-0.05,z));}
    for(int k=0;k<6;k++){const double x=rr(x0,x0+16),z=WORLD+rr(9,19);const int st=mb.n;mbOcta(&mb,0.06,TX_FLAT,RNG()<0.5?CL(1,0.9,0.85):CL(1,0.6,0.5));mbXf(&mb,st,mC(2,mT(x,beachH(x,z)+0.01,z),mS(1.3,0.4,1)));}
    bAdd(&mb);}
  bStage();bFort();
  /* palms: around the party and the fort, then up and down the shore */
  static const double PP[8][2]={{84.2,195.6},{108.2,196},{83,205.6},{109,205.8},{124.8,196.9},{125,203.2},{118,197.5},{139.5,203}};
  for(int i=0;i<8;i++)bPalm(PP[i][0],PP[i][1],rr(0.5,1.6),rr(-0.6,0.6));
  double used[64][2];int nu=0;
  for(int tries=0;tries<400&&nu<34;tries++){const double x=rr(4,188),z=WORLD+rr(1.5,7.5);if(fabs(x-96)<16||fabs(x-129)<13)continue;int ok=1;
    for(int i=0;i<nu;i++){if(hyp2(x-used[i][0],z-used[i][1])<5){ok=0;break;}}if(!ok)continue;used[nu][0]=x;used[nu][1]=z;nu++;
    if(nu%3==0)bUmbrella(x,z+1.5);else{bPalm(x,z,rr(0.6,1.9),rr(-0.5,0.5));if(RNG()<0.25)bSurfboard(x+rr(-1.5,1.5),z+2.2);}}
  /* the Coconut Funworld dancers */
  static const double FL[10][2]={{93,198.3},{95.3,198.1},{97.6,198.4},{99.2,198.2},{93.6,200.4},{96.2,200.3},{98.8,200.6},{94.3,202.4},{96.9,202.5},{99.3,202.3}};
  for(int i=0;i<10;i++)bDancer(FL[i][0]+rr(-0.2,0.2),BPLEV+0.22,FL[i][1]+rr(-0.2,0.2),M_PI+rr(-0.4,0.4),i%5);
  bDancer(92.2,BPLEV+0.9,195.7,0.2,0);bDancer(99.8,BPLEV+0.9,195.7,-0.2,1);
  bDancer(BFX0,BFLEV+4.25,BFZ0,-M_PI/2-0.4,2);bDancer(BFX0,BFLEV+4.25,BFZ1,-M_PI/2+0.4,4);
  bDancer(132.2,BFLEV,200,-M_PI/2,6);dnc[nDnc-1].name=13;
  bDancer(96,BPLEV+0.9,194.5,0,5);dnc[nDnc-1].name=15;
  buildIslands();beachPlants();seaLifeBuild();
  bBuild=0;rngState=saved;
}

/* ---- drum and bass: a small sequencer on the audio clock, 174 BPM ---- */
static void dnbStep(long k,double g,double pan,int hard){
  const int st=(int)(k%16),bar=(int)((k/16)%8);
  static const double ROOT[8]={41.2,41.2,49.0,36.7,41.2,41.2,55.0,49.0},CH[3]={1,1.189,1.498};
  const double r=ROOT[bar],pc=pan*0.3;
  if(st==0||st==10||(hard&&st==13&&(bar&1))){sndTone(0,0.24,OSC_SINE,170,44,0.55*g,pc,0);sndNoise(0,0.018,FT_HP,2500,0.7,0.12*g,pc,0);}
  if(st==4||st==12){sndNoise(0,0.22,FT_BP,1900,0.7,0.34*g,pc,1100);sndTone(0,0.1,OSC_SINE,240,170,0.16*g,pc,0);}
  else if(hard&&(st==7||st==9||st==15))sndNoise(0,0.07,FT_BP,2200,1,0.09*g,pc,0);
  if(hard&&bar==7&&st>=12)sndNoise(0,0.08,FT_BP,2000+st*80,0.8,0.18*g,pc,0);
  if(st==6||st==14)sndNoise(0,0.14,FT_HP,7500,0.7,0.07*g,clampd(pan+0.25,-1,1),0);
  else if(!(st&1)||hard)sndNoise(0,0.03,FT_HP,9000,0.7,((st&1)?0.035:0.06)*g,clampd(pan+0.2,-1,1),0);
  if(st==0){sndTone(0,0.62,OSC_SAW,r*2,r*2,0.06*g,clampd(pan-0.15,-1,1),0);sndTone(0,0.62,OSC_SAW,r*2*1.012,r*2*1.012,0.06*g,clampd(pan+0.15,-1,1),0);sndTone(0,0.7,OSC_SINE,r,r,0.22*g,pc,0);}
  if(st==8&&(bar&1)){sndTone(0,0.32,OSC_SAW,r*3,r*2,0.05*g,pan,0);sndTone(0,0.36,OSC_SINE,r*1.5,r,0.16*g,pc,0);}
  if(st==11&&hard)sndTone(0,0.2,OSC_SAW,r*4,r*2,0.045*g,pan,0);
  if((st==3||st==11)&&(bar>=4||hard))for(int q=0;q<3;q++)sndTone(0,0.12,OSC_SQUARE,r*8*CH[q],r*8*CH[q],0.018*g,clampd(pan+(q-1)*0.3,-1,1),0);
  if(st==0&&(bar&3)==0)for(int q=0;q<3;q++)sndTone(0,3.6,OSC_SINE,r*16*CH[q],r*16*CH[q],0.02*g,(q-1)*0.6,1);
}
#define BSTEP (60.0/174/4)
static int64_t stepAt(long k){return mT0+(int64_t)floor(k*BSTEP*SR+0.5);}
static void dnbUpdate(void){
  const double fb=bT*174/60;
  if(!auLive()||muted){mT0=-1;bBeat=fb;return;}
  const double d=hyp2(PL.x-96,PL.z-197);double g=bRace?1:clampd(1-(d-14)/85,0,1);g*=g;
  if(g<0.004){mT0=-1;bBeat=fb;return;}
  pthread_mutex_lock(&AU.mu);const int64_t now=AU.t;pthread_mutex_unlock(&AU.mu);
  if(mT0<0){mT0=now+(int64_t)(0.12*SR);mStep=0;}
  while(stepAt(mStep)<now)mStep++;
  const double pan=bRace?0:panOf(96,195);
  while(stepAt(mStep)<now+(int64_t)(0.2*SR)){sndAt=stepAt(mStep);dnbStep(mStep,g*0.8,pan,bRace>=2);sndAt=-1;mStep++;}
  bBeat=(double)(now-mT0)/SR*174/60;
}

/* ---- the sea ---- */
static double seaY(double x,double z,double*foam){
  const double ph=(z-212)/9.0+bT*0.45+0.6*sin(x*0.031)+0.3*sin(x*0.083+1.7),fr=ph-floor(ph),c=pow(0.5+0.5*cos(TAU*fr),5);
  const double grow=bSS(203,213,z)*(1-0.65*bSS(226,280,z)),A=0.06+0.38*grow;
  if(foam)*foam=clampd((c-0.3)/0.45,0,1)*grow*(1-bSS(215,236,z));
  return A*(c-0.25)+0.05*sin(x*0.9+bT*1.7)+0.04*sin(z*1.3-bT*2.1+x*0.4);
}
static void seaTri(double ax,double ay,double az,double bx,double by,double bz,double cx,double cy,double cz,double foam,int mask){
  const double ux=bx-ax,uy=by-ay,uz=bz-az,vx=cx-ax,vy=cy-ay,vz=cz-az;
  double nx=uy*vz-uz*vy,ny=uz*vx-ux*vz,nzz=ux*vy-uy*vx;double nl=hyp3(nx,ny,nzz);if(nl==0)nl=1;if(ny<0)nl=-nl;nx/=nl;ny/=nl;nzz/=nl;
  const double mx=(ax+bx+cx)/3,my=(ay+by+cy)/3,mz=(az+bz+cz)/3;
  double ex=mx-CX,ey=my-CY,ez=mz-CZ;double el=hyp3(ex,ey,ez);if(el==0)el=1;ex/=el;ey/=el;ez/=el;
  const double dn=ex*nx+ey*ny+ez*nzz;if(dn>=0)return;
  const double dep=my-sandAt(mx,mz),dk=clampd(dep/2.5,0,1),sh=dep<0.15?(1-maxd(0,dep)/0.15)*(0.65+0.35*sin(bT*3+mx*2.3+mz*1.7)):0,fm=maxd(foam,sh*0.8);
  double r=lerp(52,14,dk),g=lerp(196,92,dk),b=lerp(186,150,dk),a=clampd(0.55+dep*0.3,0.55,dep>2.4?1:0.9);
  if(MODE==3){const double k=0.55+0.45*fm;setWire(60*k+190*fm,150*k+100*fm,255*k);MCR=MCG=MCB=0;MBL=0;MTWO=1;}
  else if(MODE==RTM){r=lerp(r,245,fm);g=lerp(g,250,fm);b=lerp(b,250,fm);MCR=r;MCG=g;MCB=b;MA=maxd(a,0.92*fm);MBL=3;MTWO=1;}
  else if(LUSHY){
    const double ry=ey-2*dn*ny,sp=(ex-2*dn*nx)*LX+ry*LY+(ez-2*dn*nzz)*LZ,fr=0.1+0.9*pow(1+dn,4),t=ry>0?sqrt(mind(1,asin(mind(1,ry))/1.25)):0;
    r=lerp(r,lerp(LFOG[0],LZEN[0],t),fr);g=lerp(g,lerp(LFOG[1],LZEN[1],t),fr);b=lerp(b,lerp(LFOG[2],LZEN[2],t),fr);
    const double dif=0.84+0.3*maxd(0,nx*LX+ny*LY+nzz*LZ);r*=dif;g*=dif;b*=dif;
    const double spec=sp>0?pow(sp,10)*0.5+pow(sp,60)*1.4:0;if(spec>0.01){r+=spec*255;g+=spec*250;b+=spec*230;a=maxd(a,mind(1,spec));}
    r=lerp(r,248,fm);g=lerp(g,252,fm);b=lerp(b,252,fm);a=maxd(a,0.92*fm);
    MCR=r>255?255:r;MCG=g>255?255:g;MCB=b>255?255:b;MA=a;MBL=3;MTWO=1;}
  else{const double dif=0.75+0.35*maxd(0,nx*LX+ny*LY+nzz*LZ);r=lerp(r*0.8*dif,240,fm);g=lerp(g*0.8*dif,245,fm);b=lerp(b*0.85*dif,245,fm);MCR=mind(255,r);MCG=mind(255,g);MCB=mind(255,b);MA=maxd(a,0.9*fm);MBL=3;MTWO=1;}
  camXf(ax,ay,az,0);camXf(bx,by,bz,5);camXf(cx,cy,cz,10);CV[3]=CV[4]=CV[8]=CV[9]=CV[13]=CV[14]=0;tri3(MODE==3?mask:0);MTWO=0;MBL=0;
}
static int seaList(double*o,int max,double a,double b,double cam){int n=0;double v=a;o[n++]=v;
  while(v<b&&n<max){const double d=fabs(v-cam),st=d<14?1.5:d<30?3:d<56?6:12;v=(floor(v/st+1e-6)+1)*st;if(v>b)v=b;o[n++]=v;}return n;}
static void drawSea(void){
  if(CZ+FAR<200)return;
  static double SXv[128],SZv[96],SY[128*96],SF[128*96],SS[128*96];
  const int nx=seaList(SXv,128,CX-FAR,CX+FAR,CX),nz=seaList(SZv,96,200,maxd(204,CZ+FAR),CZ);
  for(int j=0;j<nz;j++)for(int i=0;i<nx;i++){const int o=j*nx+i;SY[o]=seaY(SXv[i],SZv[j],&SF[o]);SS[o]=sandAt(SXv[i],SZv[j]);}
  for(int j=0;j+1<nz;j++)for(int i=0;i+1<nx;i++){const int a=j*nx+i,b=a+1,c=a+nx+1,d=a+nx;
    if(mind(mind(SS[a],SS[b]),mind(SS[c],SS[d]))>maxd(maxd(SY[a],SY[b]),maxd(SY[c],SY[d]))+0.05)continue;
    const double x0=SXv[i],x1=SXv[i+1],z0=SZv[j],z1=SZv[j+1];
    seaTri(x0,SY[a],z0,x1,SY[b],z0,x1,SY[c],z1,(SF[a]+SF[b]+SF[c])/3,1);seaTri(x0,SY[a],z0,x1,SY[c],z1,x0,SY[d],z1,(SF[a]+SF[c]+SF[d])/3,4);}
}

/* ---- the party: lit dance floor, string lights, lasers, fire, flags and the dancers ---- */
static const double NEON[5][3]={{1,0.24,0.7},{0.16,0.9,1},{1,0.86,0.16},{0.6,0.24,1},{0.47,1,0.32}};
static void glowBox(double x,double y,double z,double sx,double sy,double sz,M34 R,const double*c){drawMeshO(&M_UNIT,mC(3,mT(x,y,z),R,mS(sx,sy,sz)),DO(.lit=1,.tint=c));}
static void drawDancer(const Dancer*d){
  static const double SKN[5][3]={{1.2,1.0,0.86},{1.08,0.82,0.64},{0.86,0.6,0.44},{0.62,0.42,0.3},{1.25,1.08,0.95}};
  static const double HRC[6][3]={{0.08,0.06,0.05},{0.34,0.2,0.1},{0.95,0.8,0.45},{0.72,0.26,0.1},{1,0.45,0.75},{0.2,0.8,0.8}};
  static const double FLC[4][3]={{1,0.3,0.55},{1,0.85,0.2},{1,1,1},{1,0.5,0.15}},BRN[3]={0.5,0.32,0.17},SND[3]={0.9,0.5,0.3},BK[3]={0.1,0.1,0.12};
  const double*SK=SKN[d->skin],*HR=HRC[d->hair],*FC=FLC[d->flw];
  const double b=bBeat+(d->style==5?0:d->ph*0.12),pulse=fabs(sin(M_PI*b)),sw=sin(M_PI*b);
  double sway=0,bounce=0.06*pulse,spin=0,shift=0,nod=0.1*pulse,lean=0.05,az[2]={0.25,0.25},ax[2]={0,0},ex[2]={-0.3,-0.3},leg[2]={0,0};
  switch(d->style){
    case 0:for(int s=0;s<2;s++){az[s]=2.5+0.3*sin(M_PI*b+s*M_PI);ex[s]=-0.35;}sway=0.06*sw;break;
    case 1:sway=0.13*sw;for(int s=0;s<2;s++){az[s]=1.25+0.35*sin(M_PI*b*0.5+s*M_PI);ax[s]=-0.35;ex[s]=-0.5-0.4*sin(M_PI*b+s);}bounce=0.03*pulse;break;
    case 2:az[1]=0.3;ax[1]=-(2.3+0.6*pulse);ex[1]=-0.3;az[0]=0.7;ax[0]=0.4;ex[0]=-1.7;sway=0.04*sw;break;
    case 3:spin=b*M_PI*0.5;az[0]=az[1]=1.45;ex[0]=ex[1]=-0.2;break;
    case 4:shift=0.25*sin(M_PI*b*0.5);for(int s=0;s<2;s++){leg[s]=-0.55*maxd(0,sin(M_PI*b+s*M_PI));ax[s]=-0.5-0.5*sin(M_PI*b+s*M_PI);ex[s]=-1.5;}break;
    case 5:az[1]=0.55;ax[1]=-2.3;ex[1]=-2.3;az[0]=0.15;ax[0]=-0.95;ex[0]=-0.5+0.25*sin(M_PI*b*2);nod=0.22*pulse;bounce=0.03*pulse;break;
    case 7:for(int s=0;s<2;s++){az[s]=0.22;ax[s]=-1.2;ex[s]=-0.3;leg[s]=-1.3;}bounce=0;sway=0;lean=0.32;nod=0.06*pulse;break; /* on a jet ski */
    default:{const double sh=0.25*sin(bT*17);for(int s=0;s<2;s++){az[s]=0.25;ax[s]=-1.5+sh;ex[s]=-1.3;}sway=0.08*sw;bounce=0.02*pulse;}break;}
  const M34 root=mC(3,mT(d->x+cos(d->yaw)*shift,d->y,d->z-sin(d->yaw)*shift),mRY(d->yaw+spin),mT(0,0,0));
  const M34 hips=mMul(root,mC(2,mT(sway,0.9-bounce,0),mRZ(-sway*1.2)));
  for(int s=0;s<2;s++){const double side=s?1:-1,kb=0.35*pulse*(d->style==1?0.4:1)+(leg[s]<0?-leg[s]*1.4:0);
    const M34 hip=mMul(hips,mC(2,mT(side*0.085,0,0),mRX(-0.18*pulse+leg[s]+sway*side*0.6)));part3(hip,0,-0.22,0,0.13,0.44,0.14,TX_SKIN,SK);
    const M34 kn=mMul(hip,mC(2,mT(0,-0.44,0),mRX(kb)));part3(kn,0,-0.2,0,0.11,0.42,0.12,TX_SKIN,SK);part3(kn,0,-0.43,0.04,0.1,0.05,0.22,TX_FLAT,SND);}
  drawMeshO(&M_BSKIRT,mMul(hips,mT(0,0.03,0)),DO());
  const M34 torso=mMul(hips,mC(2,mRZ(sway*1.6),mRX(lean)));
  part3(torso,0,0.27,0,0.3,0.52,0.18,TX_SKIN,SK);
  for(int s=-1;s<=1;s+=2)drawMeshO(&M_ICO,mMul(torso,mC(2,mT(s*0.075,0.38,0.085),mS(0.075,0.07,0.05))),DO(.tint=BRN));
  part3(torso,0,0.39,0,0.31,0.025,0.185,TX_FLAT,BRN);
  drawMeshO(&M_BLEI,mMul(torso,mT(0,0.5,0)),DO());
  const M34 head=mMul(torso,mC(2,mT(0,0.62,0.01),mRX(nod)));
  part3(head,0,0,0,0.18,0.2,0.19,TX_SKIN,SK);part3(head,0,0.08,-0.01,0.2,0.08,0.21,TX_FLAT,HR);
  part3(mMul(head,mRX(-0.15*sw)),0,-0.12,-0.09,0.2,0.36,0.06,TX_FLAT,HR);part3(head,-0.095,-0.02,-0.02,0.03,0.2,0.15,TX_FLAT,HR);part3(head,0.095,-0.02,-0.02,0.03,0.2,0.15,TX_FLAT,HR);
  drawMeshO(&M_OCTA,mMul(head,mC(2,mT(0.1,0.07,0.03),mS(0.06,0.06,0.06))),DO(.tint=FC));
  part3(head,-0.045,0.02,0.096,0.03,0.025,0.01,TX_FLAT,BK);part3(head,0.045,0.02,0.096,0.03,0.025,0.01,TX_FLAT,BK);
  if(d->style==5){part3(head,0,0.115,0,0.23,0.03,0.05,TX_FLAT,BK);part3(head,-0.11,0,0,0.05,0.11,0.11,TX_FLAT,BK);part3(head,0.11,0,0,0.05,0.11,0.11,TX_FLAT,BK);}
  for(int s=0;s<2;s++){const double side=s?1:-1;
    const M34 shd=mMul(torso,mC(3,mT(side*0.19,0.48,0),mRZ(side*az[s]),mRX(ax[s])));part3(shd,0,-0.13,0,0.085,0.27,0.085,TX_SKIN,SK);
    const M34 el=mMul(shd,mC(2,mT(0,-0.27,0),mRX(ex[s])));part3(el,0,-0.12,0,0.075,0.25,0.075,TX_SKIN,SK);part3(el,0,-0.27,0,0.075,0.08,0.075,TX_SKIN,SK);
    part3(el,0,-0.2,0,0.09,0.03,0.09,TX_FLAT,FC);}
  if(d->style==6&&fmod(bT,6)<4){const M34 sh=mMul(torso,mT(0,0.42+0.12*sin(bT*17),0.36));part3(sh,0,0,0,0.09,0.2,0.09,TX_FLAT,FC);}
}
static double bulbPt(int seg,double t,double*y,double*z){
  static const double LP[7][3]={{91.3,0,196.3},{84.5,0,198},{84.5,0,205.4},{96,0,206.4},{107.5,0,205.4},{107.5,0,198},{100.7,0,196.3}};
  const double*a=LP[seg],*b=LP[seg+1],ya=seg==0?BPLEV+5.3:BPLEV+3.5,yb=seg==5?BPLEV+5.3:BPLEV+3.5;
  *y=lerp(ya,yb,t)-0.7*sin(t*M_PI);*z=lerp(a[2],b[2],t);return lerp(a[0],b[0],t);}
/* ---- the magic river (PEACE): a ribbon of water that rises out of the sea and flows UPHILL, its waves
 *      rolling up the slope, over a floating island and off a lip in a waterfall. Floating islands with
 *      waterfalls (one pours upward), a rainbow, giant lotus flowers, glowing orbs, koi and flying fish.
 *      The jet ski race runs out to sea, up the river, off the lip and back to the party. ---- */
#define RV_NC 10
static const double RVC[RV_NC][4]={{139,221,-0.2,5},{153,225.5,0.6,5},{165,235,2.2,4.6},{171.5,249,4.6,4.4},{166,263.5,7.2,4.4},
  {152,271.5,9.6,4.6},{137,270,11.4,5.2},{125,263.5,12.3,6.6},{113.5,260.5,12.8,5.4},{103,259.5,13.0,4.6}};
#define RV_MAX 200
static double rvX[RV_MAX],rvZ[RV_MAX],rvY[RV_MAX],rvW[RV_MAX],rvS[RV_MAX],rvTX[RV_MAX],rvTZ[RV_MAX],rvLen=0;static int rvN=0;
#define RV_FLOW 5.0
/* floating islands: x, z, top, radius (0 is the one the river crosses) */
#define NFI 5
static const double FI[NFI][4]={{126,265,11.7,10},{91,287,21,7},{163,293,17,6.5},{58,299,27,5},{187,263,9,4}};
#define NJG 12
#define NLAP 2
#define NJGT (NJG*NLAP)
typedef struct{double x,z,s;}JGate;     /* s >= 0: a gate on the river, that far up it */
static JGate JG[NJG];
static void rvBuild(void){
  if(rvN)return;
  for(int k=0;k<RV_NC-1;k++){const double*p0=RVC[k>0?k-1:0],*p1=RVC[k],*p2=RVC[k+1],*p3=RVC[k+2<RV_NC?k+2:RV_NC-1];
    const int ns=16,last=k==RV_NC-2;
    for(int j=0;j<ns+(last?1:0);j++){const double t=(double)j/ns,t2=t*t,t3=t2*t;double v[4];
      for(int c=0;c<4;c++)v[c]=0.5*(2*p1[c]+(-p0[c]+p2[c])*t+(2*p0[c]-5*p1[c]+4*p2[c]-p3[c])*t2+(-p0[c]+3*p1[c]-3*p2[c]+p3[c])*t3);
      rvX[rvN]=v[0];rvZ[rvN]=v[1];rvY[rvN]=v[2];rvW[rvN]=v[3];rvN++;}}
  rvS[0]=0;for(int i=1;i<rvN;i++)rvS[i]=rvS[i-1]+hyp2(rvX[i]-rvX[i-1],rvZ[i]-rvZ[i-1]);rvLen=rvS[rvN-1];
  for(int i=0;i<rvN;i++){const int a=i>0?i-1:0,b=i<rvN-1?i+1:rvN-1;const double dx=rvX[b]-rvX[a],dz=rvZ[b]-rvZ[a],l=hyp2(dx,dz);rvTX[i]=dx/l;rvTZ[i]=dz/l;}
  static const JGate G0[NJG]={{121,219.5,-1},{133,222,-1},{0,0,8},{0,0,36},{0,0,64},{0,0,96},{0,0,0},{52,250,-1},{50,236,-1},{62,226,-1},{80,221,-1},{95,219,-1}};
  for(int i=0;i<NJG;i++)JG[i]=G0[i];JG[6].s=rvLen-1.5;
}
/* river centreline at distance s: position, height, half width, tangent */
static int rvIdx(double s){int a=0,b=rvN-1;if(s<=0)return 0;if(s>=rvLen)return rvN-2;while(b-a>1){const int m=(a+b)/2;if(rvS[m]<=s)a=m;else b=m;}return a;}
static void rvAt(double s,double*x,double*z,double*y,double*w,double*tx,double*tz){
  const int i=rvIdx(s);const double f=clampd((s-rvS[i])/maxd(1e-6,rvS[i+1]-rvS[i]),0,1);
  if(x)*x=lerp(rvX[i],rvX[i+1],f);if(z)*z=lerp(rvZ[i],rvZ[i+1],f);if(y)*y=lerp(rvY[i],rvY[i+1],f);if(w)*w=lerp(rvW[i],rvW[i+1],f);
  if(tx){double a=lerp(rvTX[i],rvTX[i+1],f),b=lerp(rvTZ[i],rvTZ[i+1],f);const double l=hyp2(a,b);*tx=a/l;*tz=b/l;}}
/* nearest point: distance up the river and signed offset across it (search near hint, or everywhere) */
static void rvProject(double x,double z,int hint,double*s,double*u,int*idx){
  int i0=0,i1=rvN-2;if(hint>=0){i0=hint-10<0?0:hint-10;i1=hint+10>rvN-2?rvN-2:hint+10;}
  double bd=1e18,bs=0,bu=0;int bi=0;
  for(int i=i0;i<=i1;i++){const double ax=rvX[i],az=rvZ[i],dx=rvX[i+1]-ax,dz=rvZ[i+1]-az,l2=dx*dx+dz*dz;
    double f=((x-ax)*dx+(z-az)*dz)/l2;const double fc=clampd(f,0,1);const double px=ax+dx*fc,pz=az+dz*fc,d=(x-px)*(x-px)+(z-pz)*(z-pz);
    if(d<bd){bd=d;bi=i;const double tx=lerp(rvTX[i],rvTX[i+1],fc),tz=lerp(rvTZ[i],rvTZ[i+1],fc);
      if(i==0&&f<0)bs=f*sqrt(l2);else if(i==rvN-2&&f>1)bs=rvS[i]+f*sqrt(l2);else bs=rvS[i]+fc*sqrt(l2);bu=(x-px)*tz-(z-pz)*tx;}}
  *s=bs;*u=bu;if(idx)*idx=bi;}
/* waves on the river roll UP it: the crests move towards larger s */
static double rvWave(double s,double u){const double c=0.5+0.5*cos(TAU*(s/7.5-bT*0.85));return 0.3*c*c*c+0.035*sin(u*1.7+bT*3.1+s*0.6);}
static double rvSurf(double s,double u){double y;rvAt(s,NULL,NULL,&y,NULL,NULL,NULL);return y+rvWave(s,u);}

/* ---- jet skis: you plus half the ravers; one physics for everybody ---- */
typedef struct{double x,z,y,vy,yaw,spd,s,u,en,lean,pitch,skill,lane,finT,eng,wakeT,stuck;int riv,air,gate,fin,dn,hint,place;}Ski;
#define NSKI 7
static Ski sk[NSKI];static int nSki=0,skPlace=0;
static Mesh M_JSKI,M_JSKI2,M_LOTUS;
static const double SKC[NSKI][3]={{1,0.86,0.12},{1,0.3,0.62},{0.2,0.86,1},{0.6,0.3,1},{0.45,1,0.35},{1,0.5,0.15},{0.95,0.95,0.98}};
static void skiMeshes(void){
  MB b;mbInit(&b,32);const Col3 Wh=CL(1,1,1);
  /* hull: a flat-bottomed wedge, +Z forward */
  const V3 H[10]={V(-0.42,0.08,-1.25),V(0.42,0.08,-1.25),V(0.42,0.08,0.75),V(-0.42,0.08,0.75),V(0,0.02,1.45),
                  V(-0.45,0.42,-1.3),V(0.45,0.42,-1.3),V(0.45,0.42,0.75),V(-0.45,0.42,0.75),V(0,0.36,1.5)};
  static const int HF[16][3]={{0,1,2},{0,2,3},{3,2,4},{5,7,6},{5,8,7},{8,9,7},{0,5,6},{0,6,1},{1,6,7},{1,7,2},{0,3,8},{0,8,5},{3,4,9},{3,9,8},{2,7,9},{2,9,4}};
  mbPoly(&b,H,HF,16,TX_FLAT,Wh);
  mbBox(&b,-0.12,0.42,0.55,0.12,0.6,1.05,TX_FLAT,Wh,"");
  M_JSKI=mbMesh(&b);mbFree(&b);
  mbInit(&b,32);const Col3 Dk=CL(0.16,0.16,0.18),St=CL(0.95,0.95,0.95),Gl=CL(0.3,0.5,0.6);
  mbBox(&b,-0.24,0.42,-1.05,0.24,0.62,0.15,TX_FLAT,Dk,"");mbBox(&b,-0.46,0.12,-1.2,-0.44,0.2,0.7,TX_FLAT,St,"");mbBox(&b,0.44,0.12,-1.2,0.46,0.2,0.7,TX_FLAT,St,"");
  mbBox(&b,-0.05,0.55,0.38,0.05,0.9,0.46,TX_FLAT,Dk,"");mbBox(&b,-0.4,0.86,0.36,0.4,0.92,0.44,TX_FLAT,Dk,"");
  mbTri(&b,V(-0.16,0.6,0.62),V(0.16,0.6,0.62),V(0,0.86,0.5),TX_FLAT,Gl,7,1,NULL,NULL);
  mbBox(&b,-0.3,0.02,-1.32,0.3,0.12,-1.22,TX_FLAT,Dk,"");
  M_JSKI2=mbMesh(&b);mbFree(&b);
  /* a giant lotus: two rings of petals around a seed head */
  mbInit(&b,32);
  for(int r=0;r<2;r++)for(int i=0;i<8;i++){const double a=(i+r*0.5)*TAU/8,ca=sin(a),cz=cos(a),L=r?1.5:2.1,up=r?0.9:0.45,w=r?0.42:0.6;const Col3 c=r?CL(1,0.62,0.82):CL(1,0.84,0.92);
    const V3 o=V(ca*0.3,0.05,cz*0.3),t=V(ca*L,up+0.25,cz*L),m1=V(ca*L*0.55+cz*w,up*0.4+0.1,cz*L*0.55-ca*w),m2=V(ca*L*0.55-cz*w,up*0.4+0.1,cz*L*0.55+ca*w);
    mbTri(&b,o,m1,t,TX_FLAT,c,7,1,NULL,NULL);mbTri(&b,o,t,m2,TX_FLAT,c,7,1,NULL,NULL);}
  for(int i=0;i<9;i++){const double a=i*TAU/9;const int st=b.n;mbOcta(&b,1.6,TX_FLAT,CL(0.2,0.55,0.25));mbXf(&b,st,mC(2,mT(sin(a)*1.6,-0.02,cos(a)*1.6),mS(1,0.04,1)));}
  mbCyl(&b,0,0,0.05,0.45,0.32,0.38,8,TX_FLAT,CL(1,0.86,0.25),1);
  M_LOTUS=mbMesh(&b);mbFree(&b);
}
static double skiSurf(const Ski*k){return k->riv?rvSurf(k->s,k->u):seaY(k->x,k->z,NULL);}
static void skiSpray(const Ski*k,int n,double up){
  for(int i=0;i<n;i++){const double bx=k->x-sin(k->yaw)*1.3+rnd(-0.3,0.3),bz=k->z-cos(k->yaw)*1.3+rnd(-0.3,0.3);
    addPart((Part){.k=0,.x=bx,.y=k->y+0.15,.z=bz,.vx=rnd(-1.5,1.5)-sin(k->yaw)*2,.vy=rnd(1,2.5)*up,.vz=rnd(-1.5,1.5)-cos(k->yaw)*2,.life=0.55,.max=0.55,.size=rnd(0.05,0.09),.col={0.85,0.95,1},.hasCol=1});}}
static void skiStep(Ski*k,double steer,double thr,int boost,double dt){
  const double ox=k->x,oz=k->z;
  if(boost&&k->en>2&&!k->air){k->en-=30*dt;}else{boost=0;k->en=mind(100,k->en+8*dt);}
  const double ga=k->air?0.25:1;
  k->yaw+=steer*(1.2+1.0*mind(1,k->spd/9))*dt*ga;
  k->lean+=(clampd(steer*mind(1,k->spd/8),-1,1)*0.42-k->lean)*mind(1,dt*6);
  if(!k->air){const double top=(17.5+(boost?6.5:0))*k->skill,want=thr>=0?thr*top:thr*5;k->spd+=(want-k->spd)*mind(1,(want>k->spd?0.75:1.4)*dt);}
  else k->spd*=exp(-0.05*dt);
  double vx=sin(k->yaw)*k->spd,vz=cos(k->yaw)*k->spd;
  if(k->riv){double tx,tz;rvAt(k->s,NULL,NULL,NULL,NULL,&tx,&tz);vx+=tx*RV_FLOW;vz+=tz*RV_FLOW;}
  k->x+=vx*dt;k->z+=vz*dt;
  /* where are we: on the river, or on the sea */
  double s,u;int idx;rvProject(k->x,k->z,k->riv?k->hint:-1,&s,&u,&idx);
  if(k->riv){
    k->hint=idx;k->s=s;k->u=u;
    if(s>=rvLen){k->riv=0;k->spd+=RV_FLOW;k->air=1;k->vy=maxd(k->vy,1.5);sndNoise(0,0.9,FT_LP,900,0.6,0.1,panOf(k->x,k->z),300);} /* off the lip */
    else if(s<-0.5){k->riv=0;}
    else{double w;rvAt(s,NULL,NULL,NULL,&w,NULL,NULL);const double lim=w-0.75;
      if(fabs(u)>lim){double tx,tz;rvAt(s,NULL,NULL,NULL,NULL,&tx,&tz);const double nx=tz,nz=-tx,sg=u>0?1:-1;k->x-=nx*(fabs(u)-lim)*sg;k->z-=nz*(fabs(u)-lim)*sg;k->u=sg*lim;
        const double ry=atan2(tx,tz),d=wrapA(k->yaw-ry);if(d*sg>0)k->yaw=ry+d*0.35;if(k->stuck<=0){k->spd*=0.82;k->stuck=0.25;sndNoise(0,0.12,FT_BP,1400,1,0.06,panOf(k->x,k->z),0);}}}}
  else if(s>-1&&s<rvLen-4){double ry,w;rvAt(maxd(0,s),NULL,NULL,&ry,&w,NULL,NULL);
    if(fabs(u)<w-0.4&&k->y>ry-0.9&&k->y<ry+1.4){k->riv=1;k->hint=idx;k->s=s;k->u=u;}}
  k->stuck=maxd(0,k->stuck-dt);
  /* height: follow the water, leave it when it drops away faster than you fall */
  const double surf=skiSurf(k);
  if(k->air){k->vy-=13*dt;k->y+=k->vy*dt;
    if(k->y<=surf){const double hit=-k->vy;k->y=surf;k->air=0;k->vy=0;if(hit>5){k->spd*=0.86;skiSpray(k,hit>10?14:6,1.6);
      sndNoise(0,0.5,FT_LP,700,0.7,mind(0.3,0.03*hit)*clampd(1-hyp2(k->x-PL.x,k->z-PL.z)/60,0,1),panOf(k->x,k->z),200);}}}
  else{const double vs=(surf-k->y)/dt;
    if(vs<k->vy-13*dt-0.5){k->air=1;k->vy-=13*dt;k->y+=k->vy*dt;}
    else{k->vy=clampd(vs,-20,5.5);k->y=surf;}}
  /* the beach is sand: skis run aground and slide back off it */
  if(!k->riv&&!k->air){const double sd=sandAt(k->x,k->z);if(sd>surf-0.22){k->x=ox;k->z=oz;k->spd*=exp(-5*dt);k->yaw+=wrapA(atan2(0.0,1.0)-k->yaw)*mind(1,dt*1.5);}}
  k->x=clampd(k->x,-40,235);k->z=clampd(k->z,WORLD+6,310);
  k->pitch+=(clampd(-k->vy*0.06,-0.45,0.45)-k->pitch)*mind(1,dt*5);
  if(!k->air&&k->spd>4){k->wakeT-=dt;if(k->wakeT<=0){k->wakeT=hyp2(k->x-CX,k->z-CZ)<40?0.07:0.3;skiSpray(k,1,1);}}
}
static double skiProgress(const Ski*k){
  if(k->fin)return 1e6-k->finT;
  if(k->gate>=NJGT)return 1e5;
  const JGate*g=&JG[k->gate%NJG];double d;
  if(g->s>=0)d=k->riv?g->s-k->s:hyp2(k->x-rvX[0],k->z-rvZ[0])+g->s;else d=hyp2(k->x-g->x,k->z-g->z);
  return k->gate*1000-d;}
static void skiCheckGate(Ski*k,int me,double raceT){
  if(k->fin||k->gate>=NJGT)return;const JGate*g=&JG[k->gate%NJG];int pass;
  if(g->s>=0)pass=k->riv&&k->s>=g->s;else pass=hyp2(k->x-g->x,k->z-g->z)<6.5&&k->y<5;
  if(!pass)return;k->gate++;
  if(me){sndCheckpoint();double gx,gy,gz;if(g->s>=0){rvAt(g->s,&gx,&gz,&gy,NULL,NULL,NULL);}else{gx=g->x;gz=g->z;gy=0;}
    for(int i=0;i<10;i++)addPart((Part){.k=3,.x=gx+rnd(-3,3),.y=gy+rnd(0.5,4),.z=gz+rnd(-1,1),.vx=rnd(-2,2),.vy=rnd(0,3),.vz=rnd(-2,2),.life=0.7,.max=0.7,.size=0.07});}
  if(k->gate>=NJGT){k->fin=1;k->finT=raceT;k->place=++skPlace;}
}
/* AI: aim along the course, lanes keep them apart, the river is followed by its centreline */
static void skiAI(Ski*k,double dt){
  double tx,tz;
  if(k->fin){skiStep(k,0,0.15,0,dt);return;}
  const JGate*g=&JG[k->gate%NJG];
  if(k->riv){double x,z,w,a,b;const double s=mind(rvLen,k->s+8);rvAt(s,&x,&z,NULL,&w,&a,&b);tx=x+b*k->lane*w*0.45;tz=z-a*k->lane*w*0.45;if(s>=rvLen-0.01){tx+=a*10;tz+=b*10;}}
  else if(g->s>=0){const double mx=rvX[0]-rvTX[0]*6,mz=rvZ[0]-rvTZ[0]*6;const double d=hyp2(k->x-mx,k->z-mz);
    if(d>4&&hyp2(k->x-rvX[0],k->z-rvZ[0])>5){tx=mx;tz=mz;}else{tx=rvX[3];tz=rvZ[3];}}
  else{tx=g->x+k->lane*1.8;tz=g->z+k->lane*0.6;
    /* past the lip we're still in the air: nothing to steer */}
  const double want=atan2(tx-k->x,tz-k->z),d=wrapA(want-k->yaw),st=clampd(d*2.4,-1,1);
  const int boost=k->en>45&&fabs(d)<0.25&&frand()<0.6;
  skiStep(k,st,1-0.45*fabs(st),boost,dt);
}
static void skiPlace(Ski*k,double x,double z,double yaw){memset(k,0,sizeof*k);k->x=x;k->z=z;k->yaw=yaw;k->y=seaY(x,z,NULL);k->en=100;k->skill=1;k->hint=-1;k->dn=-1;}
/* the player's ski drives the soldier: you sit on it, the camera follows */
static void skiSyncPlayer(void){const Ski*k=&sk[0];PL.x=k->x;PL.z=k->z;PL.y=k->y+0.06;PL.yaw=k->yaw;PL.vx=PL.vz=PL.vy=0;PL.grounded=1;PL.crouch=1;PL.ch=1;PL.bobAmt=0;}

/* ---- drawing the river, the islands' waterfalls and the rest of the magic ---- */
static void rvQuad(double ax,double ay,double az,double bx,double by,double bz,double cx,double cy,double cz,double dx,double dy,double dz){ctri(ax,ay,az,bx,by,bz,cx,cy,cz,3);ctri(ax,ay,az,cx,cy,cz,dx,dy,dz,6);}
static double rvLight(double ax,double ay,double az,double bx,double by,double bz,double cx,double cy,double cz){
  const double ux=bx-ax,uy=by-ay,uz=bz-az,vx=cx-ax,vy=cy-ay,vz=cz-az;double nx=uy*vz-uz*vy,ny=uz*vx-ux*vz,nz=ux*vy-uy*vx;const double l=hyp3(nx,ny,nz);if(l<1e-9)return 1;
  nx/=l;ny/=l;nz/=l;if(ny<0){nx=-nx;ny=-ny;nz=-nz;}return AMB+DIF*maxd(0,nx*LX+ny*LY+nz*LZ);}
static void drawRiver(void){
  rvBuild();
  enum{RC=4};static double PX[RV_MAX][RC+1],PY[RV_MAX][RC+1],PZ[RV_MAX][RC+1];
  int i0=-1,i1=-1;
  for(int i=0;i<rvN;i++){const double d=hyp2(rvX[i]-CX,rvZ[i]-CZ);if(d<FAR+12){if(i0<0)i0=i;i1=i;}}
  if(i0<0)return;i0=i0>0?i0-1:0;i1=i1<rvN-1?i1+1:rvN-1;
  for(int i=i0;i<=i1;i++){const double nx=rvTZ[i],nz=-rvTX[i],w=rvW[i];
    for(int c=0;c<=RC;c++){const double u=-w+2*w*c/RC;PX[i][c]=rvX[i]+nx*u;PZ[i][c]=rvZ[i]+nz*u;PY[i][c]=rvY[i]+rvWave(rvS[i],u);}}
  /* the water: turquoise into violet, crests lit up as they roll uphill */
  for(int i=i0;i<i1;i++){const double s=rvS[i],hue=0.5+0.5*sin(s*0.05-bT*0.4);
    for(int c=0;c<RC;c++){
      const double cr=0.5+0.5*cos(TAU*((s+0.5)/7.5-bT*0.85)),fo=cr*cr*cr*cr*(c==0||c==RC-1?0.8:1),sh=0.08*sin(s*1.3+c*2.1+bT*4);
      double r=lerp(28,120,hue)+sh*80,g=lerp(196,110,hue)+sh*60,b=lerp(214,246,hue);r=lerp(r,236,fo*0.85);g=lerp(g,250,fo*0.85);b=lerp(b,255,fo*0.85);
      const double L=rvLight(PX[i][c],PY[i][c],PZ[i][c],PX[i][c+1],PY[i][c+1],PZ[i][c+1],PX[i+1][c],PY[i+1][c],PZ[i+1][c])*1.08;
      if(fo>0.5)RT_SELF=1;cMat(TX_FLAT,mind(255,r),mind(255,g),mind(255,b),L,0,1);
      rvQuad(PX[i][c],PY[i][c],PZ[i][c],PX[i+1][c],PY[i+1][c],PZ[i+1][c],PX[i+1][c+1],PY[i+1][c+1],PZ[i+1][c+1],PX[i][c+1],PY[i][c+1],PZ[i][c+1]);RT_SELF=0;}}
  /* crystal banks and the glassy underside */
  for(int i=i0;i<i1;i++){
    for(int sd=0;sd<2;sd++){const int c=sd?RC:0;const double ya=rvY[i]-0.05,yb=rvY[i+1]-0.05,pu=0.75+0.25*sin(bT*3+i*0.7);const double*nc=NEON[(i/3+sd)%5];
      const double ax=PX[i][c],az=PZ[i][c],bx=PX[i+1][c],bz=PZ[i+1][c];
      RT_SELF=1;cMat(TX_FLAT,nc[0]*255*pu,nc[1]*255*pu,nc[2]*255*pu,1,0,1);rvQuad(ax,ya,az,bx,yb,bz,bx,yb+0.55,bz,ax,ya+0.55,az);RT_SELF=0;
      cMat(TX_FLAT,46,40,120,0.75,0,1);rvQuad(ax,ya,az,bx,yb,bz,bx,yb-0.9,bz,ax,ya-0.9,az);}
    cMat(TX_FLAT,30,26,84,0.6,0,1);rvQuad(PX[i][0],rvY[i]-0.95,PZ[i][0],PX[i+1][0],rvY[i+1]-0.95,PZ[i+1][0],PX[i+1][RC],rvY[i+1]-0.95,PZ[i+1][RC],PX[i][RC],rvY[i]-0.95,PZ[i][RC]);}
}
/* a curtain of falling (or rising, dir<0) water between two heights, stripes moving with the flow */
static void waterfall(double x,double z,double ytop,double ybot,double ux,double uz,double hw,double ox,double oz,double dir,int lip){
  const int NY=10,NXs=4;
  for(int j=0;j<NY;j++){const double fa=(double)j/NY,fb=(double)(j+1)/NY,ya=lerp(ytop,ybot,fa),yb=lerp(ytop,ybot,fb);
    const double pa=lip?sqrt(fa)*4:0,pb=lip?sqrt(fb)*4:0,wa=hw*(1+fa*0.35),wb=hw*(1+fb*0.35);
    for(int i=0;i<NXs;i++){const double ua=-1+2.0*i/NXs,ub=-1+2.0*(i+1)/NXs;
      const double st=0.5+0.5*sin((ya+yb)*0.45+dir*bT*7+0.6*sin(i*2.3+(ya+yb)*0.2)),k=0.85+0.15*st;
      RT_SELF=1;cMat(TX_FLAT,lerp(150,250,st)*k,lerp(220,252,st)*k,255*k,1,0,1);
      rvQuad(x+ux*ua*wa+ox*pa,ya,z+uz*ua*wa+oz*pa,x+ux*ub*wa+ox*pa,ya,z+uz*ub*wa+oz*pa,x+ux*ub*wb+ox*pb,yb,z+uz*ub*wb+oz*pb,x+ux*ua*wb+ox*pb,yb,z+uz*ua*wb+oz*pb);RT_SELF=0;}}
}
static void waterColumn(double x,double z,double y0,double y1,double r,double dir){
  const int NY=8,NA=8;
  for(int j=0;j<NY;j++){const double ya=lerp(y0,y1,(double)j/NY),yb=lerp(y0,y1,(double)(j+1)/NY),ra=r*(1-0.35*j/NY),rb=r*(1-0.35*(j+1)/NY);
    for(int a=0;a<NA;a++){const double a0=a*TAU/NA+ya*0.15,a1=(a+1)*TAU/NA+ya*0.15,st=0.5+0.5*sin(ya*1.1-dir*bT*8+a*2.3),k=0.8+0.2*st;
      RT_SELF=1;cMat(TX_FLAT,lerp(120,240,st)*k,lerp(210,250,st)*k,255*k,1,0,1);
      rvQuad(x+cos(a0)*ra,ya,z+sin(a0)*ra,x+cos(a1)*ra,ya,z+sin(a1)*ra,x+cos(a1)*rb,yb,z+sin(a1)*rb,x+cos(a0)*rb,yb,z+sin(a0)*rb);RT_SELF=0;}}
}
static void drawFish(double x,double y,double z,double yaw,double pit,const double*c,double s){
  const M34 M=mC(4,mT(x,y,z),mRY(yaw),mRX(pit),mS(s,s,s));drawMeshO(&M_ICO,mMul(M,mS(0.12,0.12,0.32)),DO(.tint=c));
  const M34 T=mMul(M,mC(2,mT(0,0,-0.36),mRY(sin(bT*14+x)*0.5)));part3(T,0,0,-0.1,0.02,0.22,0.2,TX_FLAT,c);}
static void drawMagic(void){
  if(CZ<WORLD-10)return;
  rvBuild();
  setWire(120,255,255);drawRiver();
  /* the lip: the river pours off the end into the sea */
  {double x,z,y,w,tx,tz;rvAt(rvLen,&x,&z,&y,&w,&tx,&tz);if(hyp2(x-CX,z-CZ)<FAR+20){waterfall(x+tx*0.2,z+tz*0.2,y+0.1,-0.2,tz,-tx,w,tx,tz,1,1);
    static const double FM[3]={0.95,0.98,1};for(int i=0;i<6;i++){const double a=i*1.05+bT*0.6,f=0.75+0.25*sin(bT*5+i);drawMeshO(&M_ICO,mC(2,mT(x+tx*4+sin(a)*w*0.8,0.2,z+tz*4+cos(a)*w*0.8),mS(1.4*f,0.6*f,1.4*f)),DO(.lit=1,.tint=FM));}}}
  /* island waterfalls: three pour down, one pours UP out of the sea into the island above */
  for(int i=1;i<NFI;i++){const double*f=FI[i];if(hyp2(f[0]-CX,f[1]-CZ)>FAR+30)continue;
    if(i==1){waterColumn(f[0],f[1],-0.3,f[2]-f[3]*0.9,1.5,-1);
      static const double KC[3][3]={{1,0.45,0.1},{1,0.92,0.85},{0.95,0.25,0.15}};
      for(int q=0;q<5;q++){const double t=fmod(bT*0.22+q/5.0,1),y=t*(f[2]-f[3]*0.9),a=bT*1.5+q*1.26;drawFish(f[0]+cos(a)*1.7,y,f[1]+sin(a)*1.7,a+M_PI,-1.2,KC[q%3],1.2);}}
    else{const double ex=f[0],ez=f[1]-f[3]*0.92;waterfall(ex,ez,f[2]-0.1,-0.2,1,0,1.3+0.15*f[3],0,-1,1,1);}}
  /* rainbow over the island, unfogged like a real one */
  {const double cx=126,cz=278,cy=-4,R=34;if(hyp2(cx-CX,cz-CZ)<FAR+40){static const double RB[6][3]={{1,0.15,0.15},{1,0.55,0.1},{1,0.95,0.2},{0.25,0.95,0.3},{0.2,0.5,1},{0.55,0.25,0.95}};
    NOFOG=1;for(int b=0;b<6;b++){const double r0=R-b*1.4,r1=r0-1.4;cMat(TX_FLAT,RB[b][0]*70,RB[b][1]*70,RB[b][2]*70,1,2,1);
      for(int k=0;k<20;k++){const double a0=0.25+k*(M_PI-0.5)/20,a1=0.25+(k+1)*(M_PI-0.5)/20;
        rvQuad(cx+cos(a0)*r0,cy+sin(a0)*r0,cz,cx+cos(a1)*r0,cy+sin(a1)*r0,cz,cx+cos(a1)*r1,cy+sin(a1)*r1,cz,cx+cos(a0)*r1,cy+sin(a0)*r1,cz);}}NOFOG=0;}}
  /* giant lotus flowers riding the swell */
  for(int i=0;i<12;i++){const double x=40+hash2(i,1,601)*150,z=226+hash2(i,2,601)*42;if(hyp2(x-CX,z-CZ)>70)continue;
    const double sc=0.7+0.6*hash2(i,3,601);setWire(255,160,220);drawMeshO(&M_LOTUS,mC(3,mT(x,seaY(x,z,NULL)+0.02,z),mRY(hash2(i,4,601)*TAU+bT*0.05),mS(sc,sc,sc)),DO());}
  /* glowing orbs drifting over the river */
  for(int i=0;i<30;i++){const double s=fmod(i*5.3+bT*1.2,rvLen);double x,z,y,w,tx,tz;rvAt(s,&x,&z,&y,&w,&tx,&tz);if(hyp2(x-CX,z-CZ)>60)continue;
    const double u=(hash2(i,1,611)*2-1)*w*1.1,h=1.4+1.6*hash2(i,2,611)+0.4*sin(bT*1.7+i);const double*c=NEON[i%5];const double t[3]={c[0]*0.9+0.1,c[1]*0.9+0.1,c[2]*0.9+0.1},sz=0.11+0.04*sin(bT*4+i);
    drawMeshO(&M_ICO,mC(2,mT(x+tz*u,y+h,z-tx*u),mS(sz,sz,sz)),DO(.lit=1,.tint=t));}
  /* flying fish skipping across the bay */
  static const double FF[3]={0.55,0.75,0.95};
  for(int i=0;i<6;i++){const double per=3.2+hash2(i,1,621),t=fmod(bT+hash2(i,2,621)*per,per)/per;if(t>0.35)continue;
    const double u=t/0.35,cyc=floor((bT+hash2(i,2,621)*per)/per),bx=50+hash2(i,(int)cyc,622)*130,bz=230+hash2(i,(int)cyc+7,622)*30,a=hash2(i,(int)cyc+3,622)*TAU,L=9;
    const double x=bx+sin(a)*L*u,z=bz+cos(a)*L*u,y=sin(u*M_PI)*2.2;if(hyp2(x-CX,z-CZ)>55)continue;drawFish(x,y,z,a,-cos(u*M_PI)*0.9,FF,1.3);}
}
/* island meshes go into the peace statics */
static void fiPalm(MB*mb,double x,double y,double z,double h,double lean,double ly){
  const double sx=sin(ly),sz=cos(ly);
  for(int k=0;k<6;k++){const double t0=k/6.0,t1=(k+1)/6.0,ax=sx*lean*t0*t0,az=sz*lean*t0*t0,bx=sx*lean*t1*t1,bz=sz*lean*t1*t1,dx=bx-ax,dz=bz-az,dy=h/6,len=hyp3(dx,dy,dz),tilt=atan2(hyp2(dx,dz),dy);
    const int st=mb->n;mbCyl(mb,0,0,-0.05,len,0.18-0.05*t0,0.18-0.05*t1,5,TX_BARK,k&1?CL(0.86,0.76,0.6):CL(0.74,0.64,0.5),0);mbXf(mb,st,mC(4,mT(x,y,z),mT(ax,h*t0,az),mRY(atan2(dx,dz)),mRX(tilt)));}
  const double tx=x+sx*lean,tz=z+sz*lean,ty=y+h;
  for(int f=0;f<7;f++){const double a=f*TAU/7+rr(-0.2,0.2),ca=sin(a),cz=cos(a),L=rr(2,2.8);double px=tx,py=ty,pz=tz;const Col3 c=cjit(0.28,0.66,0.26,0.12);
    for(int s=1;s<=4;s++){const double t=s/4.0,nx=tx+ca*L*t,nz=tz+cz*L*t,ny=ty+0.4*t-1.4*t*t,w=0.4*sin(t*M_PI)+0.08,qx=cz*w,qz=-ca*w;
      mbTri(mb,V(px,py,pz),V(nx+qx,ny-0.1,nz+qz),V(nx,ny,nz),TX_LEAF,c,0,1,NULL,NULL);mbTri(mb,V(px,py,pz),V(nx,ny,nz),V(nx-qx,ny-0.1,nz-qz),TX_LEAF,c,0,1,NULL,NULL);px=nx;py=ny;pz=nz;}}
}
static void buildIslands(void){
  rvBuild();
  for(int i=0;i<NFI;i++){const double cx=FI[i][0],cz=FI[i][1],top=FI[i][2],R=FI[i][3];MB mb;mbInit(&mb,32);
    enum{NA=12};double ring[5][NA][3];static const double RR[5]={1,0.92,0.7,0.42,0.12},RY[5]={0,-0.5,-0.32,-0.62,-0.92};
    for(int r=0;r<5;r++)for(int a=0;a<NA;a++){const double an=a*TAU/NA,j=r?0.85+0.3*RNG():1;ring[r][a][0]=cx+cos(an)*R*RR[r]*j;ring[r][a][2]=cz+sin(an)*R*RR[r]*j;ring[r][a][1]=top+(r?RY[r]*R*(0.9+0.2*RNG())+(r==1?R*0.45:0):0);}
    for(int a=0;a<NA;a++){const int b=(a+1)%NA;mbTri(&mb,V(cx,top+0.15,cz),V(ring[0][b][0],top,ring[0][b][2]),V(ring[0][a][0],top,ring[0][a][2]),TX_FLAT,CL(0.42,0.78,0.3),0,0,NULL,NULL);
      for(int r=0;r<4;r++){const Col3 c=r==0?CL(0.38,0.58,0.26):cjit(0.5-0.04*r,0.4-0.04*r,0.36-0.03*r,0.08);
        mbQuadN(&mb,V(ring[r][a][0],ring[r][a][1],ring[r][a][2]),V(ring[r][b][0],ring[r][b][1],ring[r][b][2]),V(ring[r+1][b][0],ring[r+1][b][1],ring[r+1][b][2]),V(ring[r+1][a][0],ring[r+1][a][1],ring[r+1][a][2]),TX_CONC,c,V(cos(a*TAU/NA),-0.3,sin(a*TAU/NA)),1);}
      mbTri(&mb,V(ring[4][a][0],ring[4][a][1],ring[4][a][2]),V(ring[4][b][0],ring[4][b][1],ring[4][b][2]),V(cx,top-R*1.05,cz),TX_CONC,CL(0.34,0.28,0.26),7,1,NULL,NULL);}
    /* palms, bushes and glowing flowers on top (the river island keeps its middle clear) */
    const int np=i==0?3:2+(int)(R/3);
    for(int k=0;k<np;k++){const double a=RNG()*TAU,d=R*(i==0?0.78:rr(0.2,0.65));fiPalm(&mb,cx+cos(a)*d,top,cz+sin(a)*d,rr(3.5,5.5),rr(0.4,1.2),rr(0,TAU));}
    for(int k=0;k<(int)(R*2.2);k++){const double a=RNG()*TAU,d=R*rr(0.25,0.92);const double x=cx+cos(a)*d,z=cz+sin(a)*d;if(i==0){double s,u;rvProject(x,z,-1,&s,&u,NULL);if(fabs(u)<7.5)continue;}
      const int st=mb.n;mbIco(&mb,rr(0.4,0.9),TX_LEAF,cjit(0.25,0.6,0.25,0.15));mbXf(&mb,st,mC(2,mT(x,top+0.3,z),mS(1,0.7,1)));
      static const double FC[4][3]={{1,0.4,0.8},{0.4,0.9,1},{1,0.9,0.3},{0.75,0.5,1}};const double*fc=FC[(int)(RNG()*4)];flowerDots(&mb,x,top+0.75,z,0.08,5,CL(fc[0],fc[1],fc[2]));}
    /* vines hanging off the rock */
    for(int k=0;k<10;k++){const double a=RNG()*TAU,x=cx+cos(a)*R*0.97,z=cz+sin(a)*R*0.97,L=rr(1.5,R*0.8);mbBox(&mb,x-0.05,top-L,z-0.05,x+0.05,top,z+0.05,TX_LEAF,CL(0.3,0.6,0.25),NULL);}
    addStaticTo(&mb,I3,&PSTv,&nPST,&capPST);}
}
/* gates: neon arches, on the sea or straddling the river */
static void jgPos(int i,double*x,double*y,double*z,double*yaw,double*hw){
  const JGate*g=&JG[i];
  if(g->s>=0){double w,tx,tz;rvAt(g->s,x,z,y,&w,&tx,&tz);*yaw=atan2(tx,tz);*hw=w+0.4;}
  else{*x=g->x;*z=g->z;*y=0;const double px=i?(JG[i-1].s>=0?rvX[rvN-1]:JG[i-1].x):100,pz=i?(JG[i-1].s>=0?rvZ[rvN-1]:JG[i-1].z):220;*yaw=atan2(g->x-px,g->z-pz);*hw=3.4;}}
static void drawJGate(int i,int hot){
  double x,y,z,yaw,hw;jgPos(i,&x,&y,&z,&yaw,&hw);if(hyp2(x-CX,z-CZ)>FAR+10)return;
  const double*col=hot?NEON[((int)floor(bBeat))&1?0:1]:NEON[3];double k[3];const double gl=hot?0.75+0.35*exp(-(bBeat-floor(bBeat))*3):0.5;for(int q=0;q<3;q++)k[q]=col[q]*gl;
  const double c=cos(yaw),s=sin(yaw);const M34 R=mRY(yaw);
  for(int sd=-1;sd<=1;sd+=2)glowBox(x+c*hw*sd,y+2.0,z-s*hw*sd,0.22,4.6,0.22,R,k);
  glowBox(x,y+4.3,z,hw*2+0.2,0.24,0.24,R,k);
  if(hot){static const double WH[3]={1,1,1};glowBox(x,y+3.85,z,1.2,0.5,0.06,R,WH);}
}
static void drawSkis(void){
  for(int i=0;i<nSki;i++){const Ski*k=&sk[i];if(hyp2(k->x-CX,k->z-CZ)>FAR+5)continue;
    const M34 M=mC(4,mT(k->x,k->y,k->z),mRY(k->yaw),mRZ(-k->lean),mRX(k->pitch));
    setWire(255,230,90);drawMeshO(&M_JSKI,M,DO(.tint=SKC[i]));drawMesh(&M_JSKI2,M);
    if(k->dn>=0){Dancer d=dnc[k->dn];d.x=k->x-sin(k->yaw)*0.35;d.z=k->z-cos(k->yaw)*0.35;d.y=k->y-0.28;d.yaw=k->yaw;d.style=7;setWire(255,140,220);drawDancer(&d);}}
}
/* ---- shore and sea life (PEACE): crabs on the sand, flamingos in the shallows, dolphins and turtles offshore ---- */
enum{SL_CRAB,SL_FLAMINGO,SL_DOLPHIN,SL_TURTLE};
typedef struct{int k;double x,z,y,yaw,tx,tz,t,ph,walk,flee,leg;}SeaLife;
#define MAXSL 48
static SeaLife sl[MAXSL];static int nSl=0;
static double waterDepth(double x,double z){return seaY(x,z,NULL)-sandAt(x,z);}
static void seaLifeBuild(void){
  nSl=0;
  for(int i=0;i<18;i++){SeaLife*c=&sl[nSl++];memset(c,0,sizeof*c);c->k=SL_CRAB;for(int t=0;t<40;t++){c->x=rr(4,188);c->z=WORLD+rr(9,19);if(fabs(c->x-96)>14&&fabs(c->x-129)>11)break;}c->tx=c->x;c->tz=c->z;c->ph=RNG()*TAU;}
  static const double FL[2][2]={{34,214},{168,214}};
  for(int g=0;g<2;g++)for(int i=0;i<5;i++){SeaLife*c=&sl[nSl++];memset(c,0,sizeof*c);c->k=SL_FLAMINGO;c->x=c->tx=FL[g][0]+rr(-5,5);c->z=c->tz=FL[g][1]+rr(-1.5,1.5);c->yaw=RNG()*TAU;c->ph=RNG()*TAU;c->leg=RNG()<0.4;}
  for(int i=0;i<5;i++){SeaLife*c=&sl[nSl++];memset(c,0,sizeof*c);c->k=SL_DOLPHIN;c->x=rr(30,170);c->z=rr(236,262);c->ph=RNG()*TAU;c->t=rr(0,6);}
  for(int i=0;i<4;i++){SeaLife*c=&sl[nSl++];memset(c,0,sizeof*c);c->k=SL_TURTLE;c->x=rr(30,170);c->z=rr(222,240);c->yaw=RNG()*TAU;c->ph=RNG()*TAU;}
}
static void seaLifeUpdate(double dt){
  for(int i=0;i<nSl;i++){SeaLife*c=&sl[i];c->t-=dt;c->flee=maxd(0,c->flee-dt);const double pd=hyp2(PL.x-c->x,PL.z-c->z);
    switch(c->k){
      case SL_CRAB:{ /* scuttle sideways between spots on the wet sand, bolt from you */
        if(pd<3&&c->flee<=0){const double a=atan2(c->x-PL.x,c->z-PL.z)+rnd(-0.6,0.6);c->tx=c->x+sin(a)*4;c->tz=c->z+cos(a)*4;c->flee=1.2;}
        else if(c->t<=0){c->t=rnd(1.5,5);c->tx=clampd(c->x+rnd(-3,3),2,190);c->tz=clampd(c->z+rnd(-2,2),WORLD+8,WORLD+21);}
        const double dx=c->tx-c->x,dz=c->tz-c->z,d=hyp2(dx,dz),sp=c->flee>0?3.2:0.8;
        if(d>0.05&&sandAt(c->tx,c->tz)>seaY(c->tx,c->tz,NULL)-0.1){c->x+=dx/d*mind(d,sp*dt);c->z+=dz/d*mind(d,sp*dt);c->yaw+=wrapA(atan2(dx,dz)+M_PI/2-c->yaw)*mind(1,dt*4);c->walk+=dt*sp*14;}
        else c->tx=c->x,c->tz=c->z;
        c->y=sandAt(c->x,c->z);break;}
      case SL_FLAMINGO:{ /* wade slowly, sometimes on one leg */
        if(c->t<=0){c->t=rnd(4,12);if(frand()<0.5){c->leg=!c->leg;}else{const double a=frand()*TAU;const double tx=c->x+sin(a)*3,tz=c->z+cos(a)*3,dp=waterDepth(tx,tz);if(dp>0.08&&dp<0.6){c->tx=tx;c->tz=tz;c->leg=0;}}}
        if(pd<4&&c->flee<=0){const double a=atan2(c->x-PL.x,c->z-PL.z);const double tx=c->x+sin(a)*5,tz=c->z+cos(a)*5;if(waterDepth(tx,tz)>0.05){c->tx=tx;c->tz=tz;}c->flee=3;c->leg=0;}
        const double dx=c->tx-c->x,dz=c->tz-c->z,d=hyp2(dx,dz),sp=c->flee>0?1.8:0.5;
        if(d>0.05){c->x+=dx/d*mind(d,sp*dt);c->z+=dz/d*mind(d,sp*dt);c->yaw+=wrapA(atan2(dx,dz)-c->yaw)*mind(1,dt*3);c->walk+=dt*sp*4;}
        c->y=sandAt(c->x,c->z);break;}
      case SL_DOLPHIN:{ /* swim a loop, leaping out every few seconds */
        c->ph+=dt*0.22;c->x+=sin(c->ph)*7*dt;c->z+=cos(c->ph)*7*dt;c->yaw=c->ph;c->z=clampd(c->z,232,280);
        if(c->t<=0)c->t=rnd(3,7);
        const double j=c->t<1.1?sin(c->t/1.1*M_PI):-0.6;c->y=j>0?j*2.2-0.3:-0.7;c->walk=c->t<1.1?(c->t/1.1):0;
        if(c->t<0.05&&hyp2(c->x-PL.x,c->z-PL.z)<60)for(int q=0;q<6;q++)addPart((Part){.k=0,.x=c->x,.y=0.1,.z=c->z,.vx=rnd(-1.5,1.5),.vy=rnd(1.5,3.5),.vz=rnd(-1.5,1.5),.life=0.6,.max=0.6,.size=0.07,.col={0.85,0.95,1},.hasCol=1});
        break;}
      default:{ /* turtles paddle around just under the surface */
        c->ph+=dt*0.08;c->yaw=c->ph+M_PI/2;c->x+=sin(c->yaw)*1.2*dt;c->z+=cos(c->yaw)*1.2*dt;c->walk+=dt*2;c->y=seaY(c->x,c->z,NULL)-0.25+0.1*sin(peaceT*0.7+i);break;}
    }}
}
static void drawSeaLife(void){
  static const double CRAB[3]={0.92,0.36,0.14},CRD[3]={0.7,0.22,0.08},BK[3]={0.05,0.05,0.05},PINK[3]={1,0.5,0.62},PNK2[3]={0.95,0.4,0.55},BEAK[3]={0.15,0.12,0.12},
    DOL[3]={0.48,0.54,0.62},DOLB[3]={0.86,0.88,0.9},SHELL[3]={0.42,0.36,0.2},SKIN[3]={0.45,0.55,0.38};
  for(int i=0;i<nSl;i++){const SeaLife*c=&sl[i];const double d=hyp2(c->x-CX,c->z-CZ);
    switch(c->k){
      case SL_CRAB:if(d<30){setWire(255,120,60);const M34 r=mC(2,mT(c->x,c->y,c->z),mRY(c->yaw));
        drawMeshO(&M_ICO,mMul(r,mC(2,mT(0,0.08,0),mS(0.17,0.06,0.13))),DO(.tint=CRAB));
        for(int s=-1;s<=1;s+=2){for(int l=0;l<3;l++){const M34 lg=mMul(r,mC(3,mT(s*0.13,0.06,-0.07+l*0.07),mRZ(s*(0.6+0.3*sin(c->walk+l*2+s))),mT(s*0.07,0,0)));part3(lg,0,0,0,0.14,0.02,0.02,TX_FLAT,CRD);}
          const M34 cl=mMul(r,mC(2,mT(s*0.1,0.09,0.15),mRY(s*0.4+0.3*sin(peaceT*3+c->ph))));part3(cl,0,0,0.04,0.07,0.04,0.09,TX_FLAT,CRAB);
          part3(r,s*0.04,0.15,0.1,0.015,0.06,0.015,TX_FLAT,CRD);part3(r,s*0.04,0.19,0.1,0.025,0.025,0.025,TX_FLAT,BK);}}break;
      case SL_FLAMINGO:if(d<50){setWire(255,140,180);const M34 r=mC(2,mT(c->x,c->y,c->z),mRY(c->yaw));const double mv=hyp2(c->tx-c->x,c->tz-c->z)>0.05;
        for(int s=-1;s<=1;s+=2){const int up=c->leg&&s>0;const double a=mv?sin(c->walk+(s>0?0:M_PI))*0.4:0;
          const M34 hp=mMul(r,mC(2,mT(s*0.06,1.0,0),mRX(a)));part3(hp,0,-0.25,0,0.03,0.5,0.03,TX_FLAT,PNK2);
          const M34 kn=mMul(hp,mC(2,mT(0,-0.5,0),mRX(up?-2.6:0)));part3(kn,0,-0.24,0,0.03,0.48,0.03,TX_FLAT,PNK2);}
        drawMeshO(&M_ICO,mMul(r,mC(2,mT(0,1.12,-0.02),mS(0.17,0.16,0.3))),DO(.tint=PINK));part3(r,0,1.14,-0.32,0.12,0.06,0.16,TX_FLAT,PNK2);
        const double bob=0.15*sin(peaceT*0.9+c->ph);const M34 n1=mMul(r,mC(2,mT(0,1.18,0.2),mRX(-0.3+bob)));part3(n1,0,0.22,0,0.05,0.44,0.05,TX_FLAT,PINK);
        const M34 n2=mMul(n1,mC(2,mT(0,0.44,0),mRX(0.9)));part3(n2,0,0.15,0,0.045,0.3,0.045,TX_FLAT,PINK);
        const M34 hd=mMul(n2,mC(2,mT(0,0.3,0.03),mRX(1.0)));part3(hd,0,0,0.03,0.07,0.07,0.1,TX_FLAT,PINK);part3(hd,0,-0.03,0.11,0.035,0.05,0.09,TX_FLAT,BEAK);}break;
      case SL_DOLPHIN:if(d<80&&c->y>-0.65){setWire(150,180,220);const double pit=c->walk>0?-(c->walk-0.5)*2.2:0;const M34 r=mC(3,mT(c->x,c->y,c->z),mRY(c->yaw),mRX(pit));
        drawMeshO(&M_ICO,mMul(r,mS(0.32,0.3,1.0)),DO(.tint=DOL));drawMeshO(&M_ICO,mMul(r,mC(2,mT(0,-0.08,0.05),mS(0.26,0.2,0.8))),DO(.tint=DOLB));
        part3(r,0,0,1.05,0.1,0.1,0.35,TX_FLAT,DOL);part3(mMul(r,mC(2,mT(0,0.3,-0.1),mRX(-0.5))),0,0.12,0,0.04,0.3,0.22,TX_FLAT,DOL);
        part3(mMul(r,mT(0,0,-1.0)),0,0,-0.15,0.6,0.04,0.25,TX_FLAT,DOL);for(int s=-1;s<=1;s+=2)part3(mMul(r,mC(2,mT(s*0.3,-0.12,0.35),mRZ(s*0.5))),s*0.12,0,0,0.25,0.03,0.15,TX_FLAT,DOL);}break;
      default:if(d<45){setWire(140,200,120);const M34 r=mC(2,mT(c->x,c->y,c->z),mRY(c->yaw));const double fl=sin(c->walk)*0.5;
        drawMeshO(&M_ICO,mMul(r,mS(0.45,0.16,0.55)),DO(.tint=SHELL));part3(r,0,0.02,0.58,0.16,0.12,0.2,TX_FLAT,SKIN);
        for(int s=-1;s<=1;s+=2){part3(mMul(r,mC(3,mT(s*0.38,0,0.25),mRY(s*(0.4+fl)),mT(s*0.18,0,0))),0,0,0,0.38,0.03,0.16,TX_FLAT,SKIN);
          part3(mMul(r,mC(3,mT(s*0.3,0,-0.35),mRY(s*(-0.3-fl*0.5)),mT(s*0.08,0,0))),0,0,0,0.18,0.03,0.12,TX_FLAT,SKIN);}}break;
    }}
}
static int seaLifeTarget(double*bs){int bk=-1;const double fx=sin(PL.yaw),fz=cos(PL.yaw);
  for(int i=0;i<nSl;i++){const SeaLife*c=&sl[i];if(c->k>SL_FLAMINGO)continue;const double dx=c->x-PL.x,dz=c->z-PL.z,d=hyp2(dx,dz);if(d>2.2)continue;const double al=d>0.01?(dx*fx+dz*fz)/d:1;if(al<0.3)continue;
    const double sc=d-0.6+(1-al)*1.2;if(sc<*bs){*bs=sc;bk=i;}}return bk;}
static int dOnSki(int i){for(int k=1;k<nSki;k++)if(sk[k].dn==i)return 1;return 0;}
static void drawBeach(void){
  if(CZ<WORLD-90)return;
  const double dp=hyp2(96-CX,200-CZ),df=hyp2(129-CX,200-CZ);
  if(dp<110){
    /* dance floor tiles */
    const int bi=(int)floor(bBeat),pat=(bi/16)&3;const double hit=0.35+0.65*exp(-(bBeat-bi)*3.2);setWire(255,80,200);
    for(int j=0;j<6;j++)for(int i=0;i<8;i++){int on,ci;
      switch(pat){case 0:on=((i+j+bi)&1);ci=bi%5;break;case 1:{const int r=(int)floor(hyp2(i-3.5,j-2.5));on=(r==(bi%4));ci=(r+bi/4)%5;}break;
        case 2:on=(i==(bi%8))||(j==((bi/2)%6));ci=(i+j)%5;break;default:on=hash2(i+bi*7,j,333)<0.45;ci=(int)(hash2(i,j+bi,334)*5);}
      const double k=on?hit*1.15:0.12;double t[3];for(int q=0;q<3;q++)t[q]=NEON[ci][q]*k+0.05;
      glowBox(92.3+i*1.05,BPLEV+0.235,197.55+j*1.0,0.96,0.03,0.92,I3,t);}
    /* string lights */
    setWire(255,230,120);
    for(int sg=0;sg<6;sg++)for(int q=0;q<7;q++){double y,z;const double x=bulbPt(sg,(q+0.5)/7,&y,&z);const int ci=(sg*7+q+(int)floor(bBeat/2))%5;double t[3];for(int c=0;c<3;c++)t[c]=NEON[ci][c]*1.1;
      drawMeshO(&M_OCTA,mC(2,mT(x,y,z),mS(0.1,0.13,0.1)),DO(.lit=1,.tint=t));}
    /* stage par cans on the truss, and lasers out over the sea */
    for(int q=0;q<6;q++){double t[3];const int ci=(q+(int)floor(bBeat))%5;for(int c=0;c<3;c++)t[c]=NEON[ci][c]*(0.6+0.6*hit);drawMeshO(&M_ICO,mC(2,mT(92.4+q*1.44,BPLEV+5.05,196.35),mS(0.16,0.16,0.16)),DO(.lit=1,.tint=t));}
    setWire(120,255,140);
    for(int q=0;q<4;q++){const double ya=sin(bT*0.7+q*1.6)*0.9,pa=-0.06+0.1*sin(bT*0.45+q),Ln=45;static const double LZ0[3]={0.05,0.55,0.12},LZ1[3]={0.5,0.08,0.45};
      drawMeshO(&M_UNIT,mC(5,mT(96+(q-1.5)*1.2,BPLEV+5.3,196.4),mRY(ya),mRX(-pa),mT(0,0,Ln/2),mS(0.06,0.06,Ln)),DO(.lit=1,.blend=2,.tint=q&1?LZ0:LZ1));}
    /* bonfire and torches */
    setWire(255,160,60);
    {static const double FO[3]={1,0.45,0.08},FY[3]={1,0.85,0.3};for(int q=0;q<5;q++){const double a=q*1.3+bT*0.7,f=0.8+0.3*sin(bT*11+q*2.1);
        drawMeshO(&M_ICO,mC(2,mT(86+sin(a)*0.25,BPLEV+0.45+0.2*f,201.5+cos(a)*0.25),mS(0.32*f,0.7*f,0.32*f)),DO(.lit=1,.tint=FO));}
      drawMeshO(&M_ICO,mC(2,mT(86,BPLEV+0.5,201.5),mS(0.25,0.45+0.1*sin(bT*13),0.25)),DO(.lit=1,.tint=FY));
      static const double TP[6][2]={{84.6,196.2},{84.6,204.6},{107.4,196.2},{107.4,204.6},{90,206},{102,206}};
      for(int q=0;q<6;q++){const double f=0.8+0.25*sin(bT*12+q*1.9);drawMeshO(&M_ICO,mC(2,mT(TP[q][0],beachH(TP[q][0],TP[q][1])+2.2+0.1*f,TP[q][1]),mS(0.13*f,0.26*f,0.13*f)),DO(.lit=1,.tint=FO));}}
    /* the DJ's spinning records */
    {static const double WH[3]={0.9,0.9,0.9};for(int s=-1;s<=1;s+=2)part3(mC(2,mT(96+s*1.1,BPLEV+1.96,195.1),mRY(bT*3.5*s)),0,0,0.14,0.03,0.01,0.26,TX_FLAT,WH);}
  }
  if(df<110){ /* flags on the fort towers */
    static const double FA[3]={1,0.38,0.72},FB[3]={0.2,0.82,0.84};
    for(int cx=0;cx<2;cx++)for(int cz=0;cz<2;cz++){const double tx=(cx?BFX1:BFX0)+1.15,tz=(cz?BFZ1:BFZ0)+1.15,w=0.35*sin(bT*2.3+cx*2+cz);
      part3(mC(2,mT(tx,BFLEV+6.85,tz),mRY(M_PI/2+0.6+w)),0,0,0.5,0.03,0.6,1.0,TX_FLAT,(cx+cz)&1?FA:FB);}
  }
  for(int i=0;i<nDnc;i++){const Dancer*d=&dnc[i];if(!dOnSki(i)&&hyp2(d->x-CX,d->z-CZ)<70){setWire(255,140,220);drawDancer(d);}}
  rvBuild();
  if(bRace){setWire(255,80,220);if(bRace==1)drawJGate(0,1);else{const int g=sk[0].gate;for(int i=g;i<NJGT&&i<g+3;i++)drawJGate(i%NJG,i==g);}}
  else if(dp<90){setWire(170,90,255);drawJGate(0,0);}
  drawSkis();
  drawSeaLife();
  drawMagic();
  drawSea();
}

/* ---- simulation ---- */
static void beachReset(void){bRace=0;nSki=0;bDance=0;mT0=-1;bSeen=0;bBest=0;bBarCd=0;bFireCd=0;for(int i=0;i<nDnc;i++)dnc[i].lineT=0;}
static void beachOff(void){bRace=0;nSki=0;bDance=0;mT0=-1;PL.crouch=0;if(PL.z>WORLD-1){PL.z=WORLD-1.5;PL.y=terrainH(PL.x,PL.z);PL.vy=0;}}
static void fmtRace(char*b,size_t n,double t){snprintf(b,n,"%d:%04.1f",(int)(t/60),fmod(t,60));}
/* half the ravers (every other one on the floor, and a stage dancer) jump on jet skis with you */
static const int RACERS[NSKI-1]={0,2,4,6,8,10};
static void raceStart(void){
  rvBuild();bRace=1;bCount=3.5;bDance=0;pSit=0;skPlace=0;nSki=0;
  static const int SLOT[NSKI]={3,0,1,2,4,5,6};
  for(int i=0;i<NSKI;i++){Ski*k=&sk[nSki++];skiPlace(k,100,218+SLOT[i]*2.6,M_PI/2);
    if(i){k->dn=RACERS[i-1];k->skill=0.9+0.11*hash2(i,(int)bT,641);k->lane=(i%3)-1;}}
  skiSyncPlayer();PL.pitch=-0.08;
  toast("DJ KOKOS DROPS THE BEAT \xc2\xb7 JET SKI RACE!",0xffff6ad5,2.6);toast("W throttle \xc2\xb7 A/D steer \xc2\xb7 SHIFT boost \xc2\xb7 up the magic river, off the falls",0xffe8e4d2,4);
  dSay(&dnc[nDnc-1],"Six of my dancers against you. Out to sea, up the river, off the falls. GO GO GO!");
  for(int i=0;i<NSKI-1;i++)dSay(&dnc[RACERS[i]],i&1?"Jet ski time!":"See you at the waterfall!");
}
static void raceEnd(void){
  bRace=0;nSki=0;PL.crouch=0;PL.ch=0;PL.x=96;PL.z=WORLD+16.5;PL.y=beachH(PL.x,PL.z);PL.vx=PL.vz=PL.vy=0;PL.yaw=M_PI;PL.pitch=0;PL.grounded=1;
}
static int skiRank(int i){int r=1;const double p=skiProgress(&sk[i]);for(int k=0;k<nSki;k++)if(k!=i&&skiProgress(&sk[k])>p)r++;return r;}
static const char*ORD[8]={"1ST","2ND","3RD","4TH","5TH","6TH","7TH","8TH"};
static void raceUpdate(double dt){
  if(!bRace||!nSki)return;
  if(bRace==1){const double prev=bCount;bCount-=dt;
    for(int i=0;i<nSki;i++){Ski*k=&sk[i];k->y=seaY(k->x,k->z,NULL);k->spd=0;}
    if(ceil(prev)!=ceil(bCount)&&bCount>0)sndTone(0,0.14,OSC_SQUARE,660,660,0.08,0,0);
    if(bCount<=0){bRace=2;bRaceT=0;sndTone(0,0.35,OSC_SQUARE,1320,1320,0.09,0,0);toast("GO!",0xffff6ad5,1.0);}
    skiSyncPlayer();return;}
  bRaceT+=dt;
  Ski*p=&sk[0];const int g0=p->gate;
  if(bRace==2&&!p->fin){
    const double st=((K[KC_D]||K[KC_RIGHT])?1:0)-((K[KC_A]||K[KC_LEFT])?1:0),th=(K[KC_W]||K[KC_UP])?1:(K[KC_S]||K[KC_DOWN])?-1:0.12;
    skiStep(p,st,th,K[KC_LSHIFT]||K[KC_RSHIFT]||K[KC_SPACE],dt);skiCheckGate(p,1,bRaceT);
    p->eng-=dt;if(p->eng<=0){p->eng=0.09;const double f=70+p->spd*7+(p->air?60:0);sndTone(0,0.12,OSC_SAW,f,f*1.04,0.014,0,0);sndNoise(0,0.1,FT_BP,600+p->spd*40,1,0.02,0,0);}}
  else skiStep(p,0,0.1,0,dt);
  for(int i=1;i<nSki;i++){skiAI(&sk[i],dt);skiCheckGate(&sk[i],0,bRaceT);}
  /* skis bump each other apart */
  for(int i=0;i<nSki;i++)for(int j=i+1;j<nSki;j++){Ski*a=&sk[i],*b=&sk[j];const double dx=b->x-a->x,dz=b->z-a->z,d=hyp2(dx,dz);
    if(d<1.5&&d>0.001&&fabs(a->y-b->y)<1){const double push=(1.5-d)*0.5;a->x-=dx/d*push;a->z-=dz/d*push;b->x+=dx/d*push;b->z+=dz/d*push;}}
  if(p->gate!=g0){char b[96],t[16];fmtRace(t,sizeof t,bRaceT);
    if(p->fin){const int pl=p->place,pts=pl==1?1000:pl==2?700:pl==3?500:300;score+=pts;const int nb=bBest<=0||bRaceT<bBest;if(nb)bBest=bRaceT;
      snprintf(b,sizeof b,"FINISH %s \xc2\xb7 %s PLACE \xc2\xb7 +%d%s",t,ORD[pl-1],pts,nb?" \xc2\xb7 NEW BEST":"");toast(b,0xffff6ad5,4);
      for(int q=0;q<6;q++)sndTone(q*0.09,0.2,OSC_SQUARE,523*pow(1.26,q%3)*(q>=3?2:1),523*pow(1.26,q%3)*(q>=3?2:1),0.06,0,0);
      dSay(&dnc[nDnc-1],pl==1?"FIRST! The whole beach is screaming for you!":"Nice ride! Again? Talk to me any time.");bRace=3;bEndT=0;}
    else if(p->gate%NJG==3)toast("UP THE MAGIC RIVER \xc2\xb7 IT FLOWS UPHILL",0xff2fe6ff,2);
    else if(p->gate%NJG==7)toast("OFF THE FALLS!",0xff2fe6ff,1.6);
    else if(p->gate==NJG){snprintf(b,sizeof b,"LAP 2 \xc2\xb7 %s \xc2\xb7 %s",t,ORD[skiRank(0)-1]);toast(b,0xffff6ad5,1.6);}
    else{snprintf(b,sizeof b,"GATE %d/%d \xc2\xb7 %s \xc2\xb7 %s",p->gate%NJG,NJG,t,ORD[skiRank(0)-1]);toast(b,0xffff6ad5,0.9);}}
  if(bRace==3){bEndT+=dt;if(bEndT>7){raceEnd();return;}}
  if(bRaceT>240&&bRace==2){toast("THE RACE TIMED OUT",0xffb9b39a,2);raceEnd();return;}
  skiSyncPlayer();
}
static void beachUpdate(double dt){
  bT+=dt;bBarCd=maxd(0,bBarCd-dt);bFireCd=maxd(0,bFireCd-dt);
  const double pb=bBeat;dnbUpdate();
  if(!bSeen&&PL.z>WORLD+2){bSeen=1;score+=100;toast("THE SEA! \xc2\xb7 +100",0xff9fd8ff,2.4);}
  /* waves crashing on the shore near you */
  {const double ph=2/9.0+bT*0.45+0.6*sin(PL.x*0.031)+0.3*sin(PL.x*0.083+1.7);static long last=0;const long k=(long)floor(ph);
    if(k!=last){last=k;const double d=fabs(PL.z-213);if(d<70)sndNoise(0,1.7,FT_LP,1500,0.5,0.17*clampd(1-d/70,0,1),panOf(PL.x,213),240);}}
  if(PL.z>WORLD&&hyp2(PL.vx,PL.vz)>1){const double dep=seaY(PL.x,PL.z,NULL)-beachH(PL.x,PL.z);
    if(dep>0.08&&frand()<dt*14)addPart((Part){.k=0,.x=PL.x+rnd(-.3,.3),.y=PL.y+dep,.z=PL.z+rnd(-.3,.3),.vx=rnd(-1,1)+PL.vx*0.2,.vy=rnd(1,2.5),.vz=rnd(-1,1)+PL.vz*0.2,.life=0.5,.max=0.5,.size=0.05,.col={0.75,0.9,1},.hasCol=1});
    if(dep>0.08&&frand()<dt*3)sndNoise(0,0.18,FT_BP,1200,0.8,0.06,0,600);}
  /* fire */
  if(hyp2(PL.x-86,PL.z-201.5)<60){
    if(frand()<dt*3)addPart((Part){.k=1,.x=86+rnd(-.2,.2),.y=BPLEV+1.2,.z=201.5+rnd(-.2,.2),.vx=rnd(-.1,.1),.vy=rnd(.6,1),.vz=rnd(-.1,.1),.life=2.4,.max=2.4,.size=rnd(.15,.25),.rot=rnd(0,TAU),.rv=.3,.grow=0.8});
    if(frand()<dt*4)addPart((Part){.k=3,.x=86+rnd(-.3,.3),.y=BPLEV+0.8,.z=201.5+rnd(-.3,.3),.vx=rnd(-.4,.4),.vy=rnd(1.5,3),.vz=rnd(-.4,.4),.life=0.9,.max=0.9,.size=0.03});}
  /* dancers chat when you come close */
  for(int i=0;i<nDnc;i++){Dancer*d=&dnc[i];d->lineT=maxd(0,d->lineT-dt);
    if(d->lineT<=0&&hyp2(PL.x-d->x,PL.z-d->z)<3.2&&fabs(PL.y-d->y)<2&&frand()<dt*0.12)dSay(d,DLINES[(int)floor(frand()*NDL)]);}
  /* you, dancing */
  if(bDance){if(K[KC_W]||K[KC_A]||K[KC_S]||K[KC_D]||K[KC_UP]||K[KC_DOWN]||PL.jumpBuf>0)bDance=0;
    else if(floor(bBeat)!=floor(pb)&&bBeat>pb){PL.landDip=0.16;score+=2;bDanceN+=1;PL.stam=mind(100,PL.stam+4);
      if(fmod(bDanceN,32)==0)toast("THE FLOOR IS YOURS \xc2\xb7 +64",0xffff6ad5,1.6);}}
  seaLifeUpdate(dt);
  raceUpdate(dt);
}
static int onFloor(void){return PL.x>91.8&&PL.x<100.2&&PL.z>197&&PL.z<203.2&&PL.y>BPLEV;}
static int beachTarget(double best){
  pTgtB=-1;
  if(bRace==1){snprintf(pPrompt,sizeof pPrompt,"get ready\xe2\x80\xa6 %d",(int)ceil(bCount));return 1;}
  if(bRace){pPrompt[0]=0;return 1;}
  if(bDance){snprintf(pPrompt,sizeof pPrompt,"*F* stop dancing \xc2\xb7 or just walk off");pTgtB=BS_DANCE;return 1;}
  if(PL.z<WORLD-6)return 0;
  const double fx=sin(PL.yaw),fz=cos(PL.yaw);
  static const double SP[3][3]={{96,197.3,1.6},{129.6,200,1.2},{86,201.5,2.5}};
  double bs=best;int bk=-1;
  for(int i=0;i<3;i++){const double dx=SP[i][0]-PL.x,dz=SP[i][1]-PL.z,d=hyp2(dx,dz),e=d-SP[i][2];if(e>0.9)continue;const double al=d>0.01?(dx*fx+dz*fz)/d:1;if(al<0.2&&e>0.3)continue;
    const double sc=e-0.5+(1-al);if(sc<bs){bs=sc;bk=i;}}
  for(int i=0;i<nDnc;i++){const Dancer*d=&dnc[i];const double dx=d->x-PL.x,dz=d->z-PL.z,dd=hyp2(dx,dz);if(dd>2.1||fabs(d->y-PL.y)>1.2)continue;const double al=dd>0.01?(dx*fx+dz*fz)/dd:1;if(al<0.35)continue;
    const double sc=dd-0.8+(1-al)*1.2;if(sc<bs){bs=sc;bk=BS_DANCER+i;}}
  {const int k=seaLifeTarget(&bs);if(k>=0)bk=BS_SL+k;}
  if(bk<0&&onFloor()&&best>0.6)bk=BS_FLOOR;
  if(bk<0)return 0;
  pTgtB=bk;
  switch(bk){
    case BS_DJ:snprintf(pPrompt,sizeof pPrompt,"*F* drop the beat \xc2\xb7 start the jet ski race");break;
    case BS_BAR:snprintf(pPrompt,sizeof pPrompt,bBarCd<=0?"*F* order a coconut cocktail":"the bartender is shaking one up");break;
    case BS_FIRE:snprintf(pPrompt,sizeof pPrompt,"*F* warm your hands at the bonfire");break;
    case BS_FLOOR:snprintf(pPrompt,sizeof pPrompt,"*F* dance");break;
    default:if(bk>=BS_SL){snprintf(pPrompt,sizeof pPrompt,sl[bk-BS_SL].k==SL_CRAB?"*F* say hi to the crab":"*F* admire the flamingo");break;}
      {const Dancer*d=&dnc[bk-BS_DANCER];snprintf(pPrompt,sizeof pPrompt,d->style==5?"*F* talk to %s":"*F* high five %s",DNAME[d->name]);}}
  return 1;
}
static void beachUse(int k){
  switch(k){
    case BS_DJ:if(!bRace)raceStart();break;
    case BS_BAR:if(bBarCd<=0){bBarCd=12;PL.hp=100;PL.stam=100;score+=5;sndPour();toast("A COCONUT COCKTAIL \xc2\xb7 TINY UMBRELLA INCLUDED",0xffffd27a,2.2);
        for(int i=0;i<nDnc;i++)if(dnc[i].style==6)dSay(&dnc[i],"Coconut, pineapple, a tiny umbrella. Na zdorovya!");}break;
    case BS_FIRE:if(bFireCd<=0){bFireCd=8;PL.hp=mind(100,PL.hp+15);toast("WARM. THE FIRE CRACKLES IN TIME WITH THE BASS.",0xffffb060,2);
        for(int i=0;i<8;i++)addPart((Part){.k=3,.x=86,.y=BPLEV+0.8,.z=201.5,.vx=rnd(-1,1),.vy=rnd(2,4),.vz=rnd(-1,1),.life=1,.max=1,.size=0.04});}break;
    case BS_FLOOR:bDance=1;bDanceN=0;toast("YOU DANCE. NOBODY IS FILMING. PROBABLY.",0xffff6ad5,2);break;
    case BS_DANCE:bDance=0;break;
    default:if(k>=BS_SL&&k<BS_SL+nSl){SeaLife*c=&sl[k-BS_SL];score+=3;
        if(c->k==SL_CRAB){c->flee=1.5;c->tx=c->x+(c->x-PL.x)*2;c->tz=c->z+(c->z-PL.z)*2;toast(frand()<0.5?"THE CRAB WAVES A CLAW AT YOU":"THE CRAB SCUTTLES OFF SIDEWAYS",0xffffb060,1.6);}
        else{c->leg=1;c->t=8;sndTone(0,0.25,OSC_SAW,300,260,0.04,0,0);toast("THE FLAMINGO STANDS ON ONE LEG, UNIMPRESSED",0xffff8ab8,1.8);}break;}
      if(k>=BS_DANCER&&k<BS_DANCER+nDnc){Dancer*d=&dnc[k-BS_DANCER];
        if(d->style==5)dSay(d,"Wanna race the jet skis? Press F on my booth and I'll drop the beat.");
        else{score+=5;sndNoise(0,0.05,FT_BP,1500,1,0.25,0,0);dSay(d,DLINES[(int)floor(frand()*NDL)]);toast("HIGH FIVE +5",0xffff6ad5,1);}}}
}
static void updatePeace(double dt){
  peaceT+=dt;
  for(int i=0;i<nPth;i++){PThing*t=&pth[i];t->wet=maxd(0,t->wet-dt);t->cd=maxd(0,t->cd-dt);
    if(t->k==PK_COOP){t->aux=mind(4,t->aux+dt/22);}
    else if(t->k==PK_CAT)t->aux=maxd(0,t->aux-dt);
    else{const double rate=(t->wet>0?3.2:1)/(t->k==PK_TREE?55:t->k==PK_BUSH?40:48);for(int s=0;s<t->ns;s++)if(t->gr[s]<1.2)t->gr[s]=(float)mind(1.2,t->gr[s]+rate*dt*(0.7+0.6*hash2(i,s,31)));}}
  /* gardeners: walk to a plant, work it, sometimes chat */
  for(int i=0;i<nGard;i++){Gard*g=&gard[i];g->t+=dt;g->lineT=maxd(0,g->lineT-dt);
    const double pd=hyp2(PL.x-g->x,PL.z-g->z);
    if(g->st==3){g->yaw+=wrapA(g->talkYaw-g->yaw)*mind(1,dt*6);if(g->t>4.5){g->st=1;g->t=5;}continue;}
    if(g->st==0){const double dx=g->tx-g->x,dz=g->tz-g->z,d=hyp2(dx,dz);
      if(d<0.25){g->st=1;g->t=0;if(g->target>=0){const PThing*t=&pth[g->target];g->yaw=atan2(t->x-g->x,t->z-g->z);}}
      else{const double sp=1.2;g->x+=dx/d*sp*dt;g->z+=dz/d*sp*dt;g->yaw+=wrapA(atan2(dx,dz)-g->yaw)*mind(1,dt*5);g->walk+=dt*sp*2.6;}}
    else if(g->st==1){
      if(g->target>=0&&g->tool==1&&pth[g->target].k!=PK_HIVE){PThing*t=&pth[g->target];t->wet=maxd(t->wet,20);
        if(frand()<dt*12){const double fx=sin(g->yaw),fz=cos(g->yaw);addPart((Part){.k=0,.x=g->x+fx*0.75,.y=terrainH(g->x,g->z)+0.6,.z=g->z+fz*0.75,.vx=fx*0.8,.vy=-0.5,.vz=fz*0.8,.life=0.5,.max=0.5,.size=0.03,.col={0.4,0.65,1},.hasCol=1});}}
      if(g->tool==0&&g->target>=0&&frand()<dt*3){const double fx=sin(g->yaw),fz=cos(g->yaw);const double x=g->x+fx*1.2,z=g->z+fz*1.2;
        addPart((Part){.k=0,.x=x,.y=terrainH(x,z)+0.25,.z=z,.vx=rnd(-.4,.4),.vy=rnd(.6,1.3),.vz=rnd(-.4,.4),.life=0.5,.max=0.5,.size=0.04,.rot=rnd(0,TAU)});}
      if(g->t>8+hash2(i,(int)peaceT,5)*6){
        /* next job in the same plot */
        int cand[64],nc=0;for(int k=0;k<nPth&&nc<64;k++){const PThing*t=&pth[k];if(t->plot==g->plot&&(t->k==PK_TREE||t->k==PK_BUSH||t->k==PK_BED||t->k==PK_HIVE||t->k==PK_TABLE))cand[nc++]=k;}
        if(nc){g->target=cand[(int)floor(frand()*nc)];const PThing*t=&pth[g->target];double ax=g->x-t->x,az=g->z-t->z;double l=hyp2(ax,az);if(l<0.01){ax=1;az=0;l=1;}
          const double rd=t->r+(t->k==PK_TREE?0.3:0.55);g->tx=t->x+ax/l*rd;g->tz=t->z+az/l*rd;g->st=0;g->t=0;
          g->tool=t->k==PK_TREE?2:t->k==PK_BED?(frand()<0.5?0:1):t->k==PK_BUSH?(frand()<0.5?1:2):2;}}
    }
    if(g->st!=3&&pd<3&&g->lineT<=0&&frand()<dt*0.15){g->st=3;g->t=2;g->talkYaw=atan2(PL.x-g->x,PL.z-g->z);
      if(!g->met){char b[160];snprintf(b,sizeof b,"Hey, I'm \"%s\". %s",GNAME[g->name],GLINES[(int)floor(frand()*NGL)]);pSay(g,b);g->met=1;if(g->want<0)gWant(g);}
      else pSay(g,GLINES[(int)floor(frand()*NGL)]);}
  }
  /* hens wander, peck, and scatter from you */
  for(int i=0;i<nHens;i++){Hen*h=&hens[i];h->t-=dt;h->flee=maxd(0,h->flee-dt);const double pd=hyp2(PL.x-h->x,PL.z-h->z);
    if(pd<1.8&&h->flee<=0){const double k=3/maxd(pd,0.1);h->tx=h->x+(h->x-PL.x)*k;h->tz=h->z+(h->z-PL.z)*k;h->flee=0.9;if(frand()<0.4)sndTone(0,0.08,OSC_SAW,700,900,0.03,0,0);}
    const double dx=h->tx-h->x,dz=h->tz-h->z,d=hyp2(dx,dz);
    if(d>0.1){const double sp=h->flee>0?2.6:0.6;h->x+=dx/d*mind(d,sp*dt);h->z+=dz/d*mind(d,sp*dt);h->yaw+=wrapA(atan2(dx,dz)-h->yaw)*mind(1,dt*8);h->walk+=dt*sp*9;h->peck=0;}
    else{h->peck+=dt;if(h->t<=0){const Plot*p=&plots[h->plot];plotFrame(h->plot);double nx,nz;lw(rnd(-p->hx+1.5,p->hx-1.5),rnd(-p->hz+1.5,p->hz-1.5),&nx,&nz);
      h->tx=h->x+clampd(nx-h->x,-3,3);h->tz=h->z+clampd(nz-h->z,-3,3);h->t=rnd(2,6);}}
  }
  /* visiting dachas */
  for(int i=0;i<nPlots;i++){Plot*p=&plots[i];if(p->visited)continue;const double dx=PL.x-p->x,dz=PL.z-p->z,lx=cos(p->yaw)*dx-sin(p->yaw)*dz,lz=sin(p->yaw)*dx+cos(p->yaw)*dz;
    if(fabs(lx)<p->hx&&fabs(lz)<p->hz){p->visited=1;score+=50;char b[80];snprintf(b,sizeof b,"%s \xc2\xb7 +50",p->n);toast(b,0xff7dff8a,2.4);}}
  /* summer sounds and a slow heal */
  birdT-=dt;if(birdT<=0){birdT=rnd(0.8,3.5);sndChirp(rnd(-1,1));}
  PL.hp=mind(100,PL.hp+dt*1.5);
  if(pSit){PL.stam=mind(100,PL.stam+dt*30);PL.hp=mind(100,PL.hp+dt*4);swingT+=dt;}
  for(int i=0;i<nPth;i++){const PThing*t=&pth[i];if(t->k!=PK_TABLE)continue;if(hyp2(t->x-PL.x,t->z-PL.z)<30&&frand()<dt*2.5)
    addPart((Part){.k=1,.x=t->x+t->sp[0][0],.y=t->y+1.3,.z=t->z+t->sp[0][2],.vx=rnd(-.05,.05),.vy=rnd(.3,.5),.vz=rnd(-.05,.05),.life=2,.max=2,.size=rnd(.04,.07),.rot=rnd(0,TAU),.rv=.3,.grow=0.6});}
  critUpdate(dt);
  beachUpdate(dt);
  peaceTarget();
}

/* ---- drawing ---- */
static void drawProduce(const PThing*t,int i){
  const ItemDef*d=&ITM[t->it];const double g=t->gr[i];if(g<0.2)return;
  const double k=clampd((g-0.45)/0.55,0,1),s=d->sz*(0.45+0.55*mind(1,g));
  const double col[3]={d->g[0]+(d->c[0]-d->g[0])*k,d->g[1]+(d->c[1]-d->g[1])*k,d->g[2]+(d->c[2]-d->g[2])*k};
  const double x=t->x+t->sp[i][0],y=t->y+t->sp[i][1],z=t->z+t->sp[i][2];
  if(t->it==IT_SEEDS){drawMeshO(&M_PSUN,mC(3,mT(x,y,z),mRY(t->aux+M_PI),mS(s,s,s)),DO());return;}
  if(t->it==IT_CARROT){drawMeshO(&M_PCONE,mC(2,mT(x,y+s*0.3,z),mS(s,s*2.2,s)),DO(.tint=col));return;}
  const Mesh*m=s<0.06?&M_OCTA:&M_ICO;const double ay=d->ay;
  M34 Mw=mC(2,mT(x,y-(ay>1.5?s*ay*0.5:0)+(t->k==PK_BED&&ay<1?s*ay*0.6:0),z),mS(s,s*ay,s));
  if(t->it==IT_PEAR)Mw=mC(2,mT(x,y-s*0.3,z),mS(s,s*ay,s));
  drawMeshO(m,Mw,DO(.tint=col));
}
static void drawGardener(const Gard*g){
  const double gy=terrainH(g->x,g->z),walking=g->st==0,ph=g->walk,amp=walking?1:0,tt=peaceT*1.0+g->x;
  int tool=g->tool;double bend=0,armL=0,armR=0,armRz=0;
  if(g->st==1){if(tool==0){const double s=maxd(0,sin(tt*3.6));bend=0.3+0.25*s;armL=armR=-1.0-0.9*s;}
    else if(tool==1){bend=0.15;armR=-0.9;armL=-0.2;}
    else{bend=-0.1;armL=-0.7;armR=-2.6+0.3*sin(tt*2.3);}}
  else if(g->st==3){armR=-0.7+0.35*sin(tt*5);armRz=0.2;armL=0.1;}
  const M34 root=mC(2,mT(g->x,gy,g->z),mRY(g->yaw));
  const M34 hips=mMul(root,mT(0,0.95+fabs(sin(ph))*0.04*amp,0));
  const M34 torso=mMul(hips,mRX(0.06*amp+bend));
  setWire(120,255,160);
  static const double Wt[3]={1,1,1},SK[3]={1.05,0.92,0.85},BO[3]={0.45,0.4,0.36};
  const double*sh=SHIRTS[g->shirt];
  part3(torso,0,0.3,0,0.42,0.6,0.24,TX_FLAT,sh);
  const M34 head=mMul(torso,mT(0,0.72,0.02));part3(head,0,0,0,0.2,0.22,0.22,TX_SKIN,SK);
  static const double HC[4][3]={{0.9,0.86,0.72},{0.4,0.46,0.3},{0.86,0.24,0.2},{0.3,0.3,0.32}};
  if(g->hat==0){part3(head,0,0.1,0,0.42,0.03,0.42,TX_FLAT,HC[0]);part3(head,0,0.16,0,0.24,0.1,0.24,TX_FLAT,HC[0]);}
  else if(g->hat==1){part3(head,0,0.1,0,0.24,0.1,0.25,TX_OLIVE,Wt);part3(head,0,0.08,0.15,0.22,0.03,0.14,TX_OLIVE,Wt);}
  else if(g->hat==2)part3(head,0,0.09,0,0.23,0.08,0.24,TX_FLAT,HC[2]);
  for(int side=-1;side<=1;side+=2){
    const double q=ph+(side>0?0:M_PI),a=sin(q)*0.75*amp,kneel=g->st==1&&tool==0?0.2:0;
    const M34 hip=mMul(hips,mC(2,mT(side*0.12,0,0),mRX(-a+kneel)));part3(hip,0,-0.22,0,0.17,0.46,0.18,TX_CAMO,Wt);
    const M34 knee=mMul(hip,mC(2,mT(0,-0.45,0),mRX(maxd(0,sin(q-1.3))*1.1*amp)));part3(knee,0,-0.21,0,0.15,0.44,0.16,TX_CAMO,Wt);part3(knee,0,-0.45,0.05,0.16,0.1,0.28,TX_DRONE,BO);
    const double arm=side>0?armR:armL,sw=walking?-sin(q)*0.55:0;
    const M34 shd=mMul(torso,mC(3,mT(side*0.27,0.55,0),mRX(arm+sw),mRZ(side*(-0.08-(side>0?armRz:0)))));part3(shd,0,-0.12,0,0.13,0.26,0.13,TX_FLAT,sh);
    const M34 el=mMul(shd,mC(2,mT(0,-0.26,0),mRX(g->st==1&&tool==2?0:-0.25)));part3(el,0,-0.14,0,0.1,0.28,0.1,TX_SKIN,SK);
    const M34 hand=mMul(el,mT(0,-0.3,0));
    if(side>0){if(tool==0&&g->st!=3)drawMesh(&M_PHOE,mMul(hand,mC(2,mRX(M_PI/2+0.2),mT(0,-0.7,0))));
      else if(tool==1)drawMesh(&M_PCAN,mMul(hand,mC(2,mT(0,-0.2,0),mRX(g->st==1?0.6:0))));}
    else if(tool==2&&g->st!=0)part3(hand,0,-0.05,0.05,0.18,0.12,0.24,TX_HAY,Wt);
  }
}
static void drawHen(const Hen*h){
  static const double HC[3][3]={{0.95,0.93,0.88},{0.7,0.42,0.2},{0.3,0.26,0.24}},RD[3]={0.9,0.12,0.1},YL[3]={1,0.75,0.2};
  const double gy=terrainH(h->x,h->z),bob=fabs(sin(h->walk))*0.03,pk=h->peck>0?maxd(0,sin(h->peck*7))*0.6:0;
  const M34 root=mC(2,mT(h->x,gy+0.2+bob,h->z),mRY(h->yaw));
  part3(root,0,0,0,0.2,0.18,0.3,TX_FLAT,HC[h->col]);part3(root,0,0.06,-0.17,0.14,0.16,0.08,TX_FLAT,HC[h->col]);
  const M34 nk=mMul(root,mC(2,mT(0,0.08,0.12),mRX(pk)));part3(nk,0,0.12,0.04,0.11,0.13,0.11,TX_FLAT,HC[h->col]);part3(nk,0,0.2,0.04,0.03,0.05,0.08,TX_FLAT,RD);part3(nk,0,0.12,0.12,0.04,0.03,0.06,TX_FLAT,YL);
  part3(root,-0.05,-0.15,0,0.02,0.12,0.02,TX_FLAT,YL);part3(root,0.05,-0.15,0,0.02,0.12,0.02,TX_FLAT,YL);
}
static void drawCat(const PThing*t){
  static const double C[3][3]={{0.95,0.6,0.25},{0.45,0.45,0.48},{0.12,0.1,0.1}};const double*c=C[t->it%3];
  const double wag=sin(peaceT*(t->aux>0?7:1.5)+t->ph)*0.5,pur=t->aux>0?sin(peaceT*30)*0.01:0;
  const M34 root=mC(2,mT(t->x,t->y+0.11+pur,t->z),mRY(t->ph));
  part3(root,0,0,0,0.22,0.2,0.4,TX_FLAT,c);const M34 hd=mMul(root,mT(0,0.12,0.22));part3(hd,0,0,0,0.18,0.15,0.14,TX_FLAT,c);
  part3(hd,-0.06,0.1,0,0.04,0.06,0.03,TX_FLAT,c);part3(hd,0.06,0.1,0,0.04,0.06,0.03,TX_FLAT,c);
  part3(mMul(root,mC(2,mT(0,0,-0.2),mRY(wag))),0,0.02,-0.18,0.04,0.04,0.34,TX_FLAT,c);
}
static void drawPeace(void){
  if(!peace)return;
  for(int i=0;i<nPth;i++){const PThing*t=&pth[i];const double dc=hyp2(t->x-CX,t->z-CZ);if(dc>60)continue;
    if(t->k==PK_TREE||t->k==PK_BUSH||t->k==PK_BED){setWire(255,140,90);for(int s=0;s<t->ns;s++)drawProduce(t,s);}
    else if(t->k==PK_HIVE&&dc<30){setWire(255,220,80);static const double BY[3]={1,0.8,0.1};for(int b=0;b<6;b++){const double a=peaceT*(1.5+b*0.3)+b*1.1+t->ph;
        drawMeshO(&M_OCTA,mC(2,mT(t->x+sin(a)*0.7,t->y+1.0+0.3*sin(a*1.7),t->z+cos(a*1.3)*0.7),mS(0.025,0.02,0.025)),DO(.tint=BY));}
      if(t->cd<=0)drawMesh(&M_PJAR,mT(t->x,t->y+0.92,t->z));}
    else if(t->k==PK_COOP&&t->aux>=1){static const double EG[3]={0.96,0.92,0.82};for(int e=0;e<(int)t->aux;e++)drawMeshO(&M_ICO,mC(2,mT(t->x-0.3+e*0.18,t->y+0.37,t->z-0.25),mS(0.035,0.045,0.035)),DO(.tint=EG));}
    else if(t->k==PK_CAT&&dc<40){setWire(255,200,120);drawCat(t);}
    else if(t->k==PK_SWING&&dc<40){setWire(255,200,120);const double sw=pSit==2&&hyp2(PL.x-t->x,PL.z-t->z)<0.5?sin(swingT*1.8)*0.35:sin(peaceT*0.7+t->ph)*0.05;static const double WD[3]={0.7,0.58,0.44},CU[3]={0.95,0.85,0.6};
      const M34 piv=mC(3,mT(t->x,t->y+2.2,t->z),mRY(t->aux),mRX(sw));part3(piv,0,-1.75,0,1.6,0.06,0.45,TX_PLANK,WD);part3(piv,0,-1.45,0.2,1.6,0.6,0.06,TX_PLANK,WD);part3(piv,0,-1.68,-0.02,1.5,0.06,0.4,TX_FLAT,CU);
      for(int s=-1;s<=1;s+=2)part3(piv,s*0.78,-0.88,0,0.02,1.75,0.02,TX_FLAT,WD);}
  }
  drawCritters();
  for(int i=0;i<nGard;i++)if(hyp2(gard[i].x-CX,gard[i].z-CZ)<70)drawGardener(&gard[i]);
  setWire(255,240,200);for(int i=0;i<nHens;i++)if(hyp2(hens[i].x-CX,hens[i].z-CZ)<50)drawHen(&hens[i]);
  drawBeach();
  sgDraw();tgDraw();
}

/* =====================================================================
 *  CHAMBORD (C only). In PEACE a slipgate hums behind one of the dachas;
 *  walk through it and you are on the avenue in front of the Chateau de
 *  Chambord, rebuilt to walk through: the keep with its four round towers
 *  and its Greek-cross halls on three floors, the double-helix staircase
 *  in the middle (two flights that never meet), the coffered vaults of the
 *  second floor, the roof terraces with the lantern, chimneys, dormers and
 *  the fleur-de-lis on top, the wings, the chapel tower, the courtyard,
 *  the moat with its bridges, the parterres and the Cosson, the forest.
 *  It is full of enchanted things. Everything static carries a surface
 *  material, so in RAYTRACE the stone, slate, wood and gilt get their
 *  relief traced per pixel (see kDetail). The slipgate stands in front of
 *  the south bridge and takes you back. Kept in its own lists, so neither
 *  the war nor PEACE frames change.
 * ===================================================================== */
#define KB 15.0       /* keep body half size */
#define KTR 6.5       /* keep tower radius */
#define KTY 21.0      /* roof terrace */
#define KSR 4.45      /* staircase well */
#define KNS 28        /* steps per turn of each helix (one turn per floor) */
#define KUP 40        /* steps of helix A above the terrace, up the lantern */
#define KGZ (-112.0)  /* the slipgate, on the avenue south of the chateau */
#define KRMAX 300.0
static const double KFY[4]={0,7,14,21};
typedef struct{uint8_t k;float x,z,hx,hz,c,s,r,y0,y1;}KCol;  /* k: 0 cylinder, 1 box (yaw c,s), 2 slab with a round hole at (c,s) radius r, 3 ring sector r hx..hz angles c..s */
static KCol*kcol=NULL;static int nKcol=0,capKcol=0;
#define KGN 80
#define KGC 8.0
static IList kgrid[KGN*KGN];
static Static*KSTv=NULL;static int nKST=0,capKST=0;
static int chBuilt=0;static double chT=0,chGateCD=0,chPrevD=0,chPrevDH=0,chFlash=0;
static char chWhere[80],chPrompt[120],chSay[160];static double chSayT=0;static int chSayI=-1,chSeen=0;
/* the dacha slipgate */
static int sgPlot=-1,sgBuilt=0;static double sgX,sgZ,sgY,sgYaw;
static void kAddCol(KCol k){
  if(nKcol==capKcol){capKcol=capKcol?capKcol*2:1024;kcol=realloc(kcol,sizeof(KCol)*capKcol);}
  const int id=nKcol;kcol[nKcol++]=k;
  double rad;if(k.k==0)rad=k.r;else if(k.k==3)rad=k.hz;else rad=hyp2(k.hx,k.hz);rad+=1;
  const double cx=k.x,cz=k.z;
  const int x0=clampi((int)floor((cx-rad)/KGC)+KGN/2,0,KGN-1),x1=clampi((int)floor((cx+rad)/KGC)+KGN/2,0,KGN-1),z0=clampi((int)floor((cz-rad)/KGC)+KGN/2,0,KGN-1),z1=clampi((int)floor((cz+rad)/KGC)+KGN/2,0,KGN-1);
  for(int z=z0;z<=z1;z++)for(int x=x0;x<=x1;x++){IList*l=&kgrid[z*KGN+x];if(l->n==l->cap){l->cap=l->cap?l->cap*2:8;l->v=realloc(l->v,sizeof(int)*l->cap);}l->v[l->n++]=id;}
}
static const IList*kNear(double x,double z){const int gx=(int)floor(x/KGC)+KGN/2,gz=(int)floor(z/KGC)+KGN/2;if(gx<0||gz<0||gx>=KGN||gz>=KGN)return &EMPTYL;return &kgrid[gz*KGN+gx];}
static int kIn(const KCol*k,double x,double z,double pad){
  const double dx=x-k->x,dz=z-k->z;
  switch(k->k){
  case 0:return dx*dx+dz*dz<(k->r+pad)*(k->r+pad);
  case 1:{const double lx=k->c*dx-k->s*dz,lz=k->s*dx+k->c*dz;return fabs(lx)<k->hx+pad&&fabs(lz)<k->hz+pad;}
  case 2:return fabs(dx)<k->hx&&fabs(dz)<k->hz&&hyp2(x-k->c,z-k->s)>k->r;
  default:{const double r=hyp2(dx,dz);if(r<k->hx-pad||r>k->hz+pad)return 0;double a=atan2(dx,dz)-k->c;a-=floor(a/TAU)*TAU;return a<=k->s-k->c;}
  }
}
/* where the ground is: inside the chateau the courtyard, outside lawns, the moat and the Cosson */
static int kFoot(double x,double z){
  if(x>-62&&x<62&&z>-70&&z<15)return 1;
  const double ax=fabs(x);
  return hyp2(ax-62,z-13)<9||hyp2(ax-62,z+70)<8||hyp2(ax-KB,z-KB)<KTR;
}
static int kMoat(double x,double z){return x>-84&&x<84&&z>-92&&z<37&&!kFoot(x,z);}
static double kTerr(double x,double z){
  if(kFoot(x,z))return 0;
  if(kMoat(x,z))return -1.7;
  double h=0;const double rv=fabs(z-96);if(rv<8)h=-1.8*kss(8,4.5,rv);
  const double r=hyp2(x,z*0.9);if(r>150)h+=2.4*kss(150,260,r)*vnoise(x/40+9,z/40+9,77,0);
  return h;
}
static double chGround(double x,double z,double feet){
  double g=chWorld?trTerr(x,z):kTerr(x,z);const IList*l=kNear(x,z);
  for(int i=0;i<l->n;i++){const KCol*k=&kcol[l->v[i]];if(k->y1<=g||feet<k->y1-STEP)continue;if(kIn(k,x,z,0))g=k->y1;}
  return g;
}
static double chPush(double x,double z,double feet,double*ox,double*oz){
  double bx=x,bz=z,top=-1e9;const IList*l=kNear(x,z);
  for(int i=0;i<l->n;i++){const KCol*k=&kcol[l->v[i]];if(k->k==2||k->y1<=feet+STEP||k->y0>=feet+1.75)continue;
    if(!kIn(k,bx,bz,PR))continue;
    if(k->k==0){double dx=bx-k->x,dz=bz-k->z,d=hyp2(dx,dz);if(d<1e-4){dx=1;d=1;}bx=k->x+dx/d*(k->r+PR);bz=k->z+dz/d*(k->r+PR);}
    else if(k->k==1){const double dx=bx-k->x,dz=bz-k->z,lx=k->c*dx-k->s*dz,lz=k->s*dx+k->c*dz,ex=k->hx+PR,ez=k->hz+PR;double nlx=lx,nlz=lz;
      if(ex-fabs(lx)<ez-fabs(lz))nlx=(lx<0?-1:1)*ex;else nlz=(lz<0?-1:1)*ez;bx=k->x+k->c*nlx+k->s*nlz;bz=k->z-k->s*nlx+k->c*nlz;}
    else{const double dx=bx-k->x,dz=bz-k->z,d=maxd(hyp2(dx,dz),1e-4),to=(d-k->hx<k->hz-d)?k->hx-PR:k->hz+PR;bx=k->x+dx/d*to;bz=k->z+dz/d*to;}
    if(k->y1>top)top=k->y1;}
  *ox=bx;*oz=bz;return top;
}
/* ---- building ---- */
static Col3 kc(int tex,double r,double g,double b){const double*A=LUSHC[tex];return CL(r/maxd(8,A[0]),g/maxd(8,A[1]),b/maxd(8,A[2]));}
static Col3 K_TUF,K_TUFD,K_SLATE,K_WOOD,K_DARKW,K_TILE,K_COB,K_GRASS,K_GRAV,K_GOLD,K_WST,K_MUD,K_WHITE,K_RED,K_BLUE,K_BLACK,K_HEDGE;
static void kCols(void){
  K_TUF=kc(TX_CONC,232,220,190);K_TUFD=kc(TX_CONC,206,192,160);K_SLATE=kc(TX_CONC,78,86,104);K_WOOD=kc(TX_PLANK,158,104,60);K_DARKW=kc(TX_PLANK,96,62,40);
  K_TILE=kc(TX_BRICK,190,96,62);K_COB=kc(TX_ROAD,176,164,140);K_GRASS=kc(TX_GRASS,98,158,64);K_GRAV=kc(TX_SAND,214,198,160);K_GOLD=kc(TX_FLAT,236,186,72);
  K_WST=kc(TX_CONC,168,160,138);K_MUD=kc(TX_DIRT,70,62,46);K_WHITE=kc(TX_FLAT,236,232,224);K_RED=kc(TX_FLAT,150,30,34);K_BLUE=kc(TX_FLAT,34,52,128);K_BLACK=kc(TX_FLAT,40,38,40);
  K_HEDGE=kc(TX_LEAF,52,110,46);
}
static void kAdd(MB*mb){addStaticTo(mb,I3,&KSTv,&nKST,&capKST);}
/* box rotated by yaw about its centre (local x along (c,-s)), optionally solid */
static void kOBox(MB*mb,double cx,double cz,double hx,double hz,double yaw,double y0,double y1,int tex,Col3 col,int mat,int coll){
  const double c=cos(yaw),s=sin(yaw);V3 P[8];
  for(int k=0;k<8;k++){const double lx=(k&1)?hx:-hx,lz=(k&2)?hz:-hz;P[k]=V(cx+c*lx+s*lz,(k&4)?y1:y0,cz-s*lx+c*lz);}
  mbMat=mat;
  const V3 ex=V(c,0,-s),ez=V(s,0,c);
  mbQuadN(mb,P[0],P[2],P[6],P[4],tex,col,V(-ex.v[0],0,-ex.v[2]),0);mbQuadN(mb,P[1],P[3],P[7],P[5],tex,col,ex,0);
  mbQuadN(mb,P[0],P[1],P[5],P[4],tex,col,V(-ez.v[0],0,-ez.v[2]),0);mbQuadN(mb,P[2],P[3],P[7],P[6],tex,col,ez,0);
  mbQuadN(mb,P[4],P[5],P[7],P[6],tex,col,V(0,1,0),0);if(y0>-1.6)mbQuadN(mb,P[0],P[1],P[3],P[2],tex,col,V(0,-1,0),0);
  mbMat=0;
  if(coll)kAddCol((KCol){.k=1,.x=(float)cx,.z=(float)cz,.hx=(float)hx,.hz=(float)hz,.c=(float)c,.s=(float)s,.y0=(float)y0,.y1=(float)y1});
}
static void kBox(MB*mb,double x0,double y0,double z0,double x1,double y1,double z1,int tex,Col3 col,int mat,int coll){
  kOBox(mb,(x0+x1)/2,(z0+z1)/2,fabs(x1-x0)/2,fabs(z1-z0)/2,0,y0,y1,tex,col,mat,coll);}
typedef struct{double s0,s1,y0,y1;int win;}KOp;
/* a straight wall a->b of thickness th from y0 to y1, with door and window openings; windows get Chambord's stone cross */
static void kWall(MB*mb,double ax,double az,double bx,double bz,double th,double y0,double y1,const KOp*op,int nop,int mat){
  const double L=hyp2(bx-ax,bz-az),ux=(bx-ax)/L,uz=(bz-az)/L,yaw=atan2(-uz,ux);
  #define KPC(s0,s1,ya,yb) do{const double s0_=(s0),s1_=(s1);if(s1_-s0_>0.01&&(yb)-(ya)>0.01){const double sm=(s0_+s1_)/2;kOBox(mb,ax+ux*sm,az+uz*sm,(s1_-s0_)/2,th/2,yaw,(ya),(yb),TX_CONC,K_TUF,mat,1);}}while(0)
  double s=0;
  for(int i=0;i<nop;i++){const KOp*o=&op[i];KPC(s,o->s0,y0,y1);KPC(o->s0,o->s1,y0,o->y0);KPC(o->s0,o->s1,o->y1,y1);
    if(o->win){const double sm=(o->s0+o->s1)/2,ty=o->y0+0.62*(o->y1-o->y0);
      kOBox(mb,ax+ux*sm,az+uz*sm,0.08,th*0.18,yaw,o->y0,o->y1,TX_CONC,K_TUF,KM_CARVE,1);
      kOBox(mb,ax+ux*sm,az+uz*sm,(o->s1-o->s0)/2,th*0.18,yaw,ty-0.08,ty+0.08,TX_CONC,K_TUF,KM_CARVE,0);}
    s=o->s1;}
  KPC(s,L,y0,y1);
  #undef KPC
}
/* a round wall: chord segments between angles a0..a1 (x=sin a, z=cos a); win[] per segment: 0 solid, 1 window, 2 door */
static void kRing(MB*mb,double cx,double cz,double rIn,double rOut,double y0,double y1,double a0,double a1,int seg,const int*kind,double wy0,double wy1,int mat){
  const double rm=(rIn+rOut)/2,th=rOut-rIn,da=(a1-a0)/seg,ext=th*tan(da/2)+0.05;
  for(int i=0;i<seg;i++){const double sa=a0+i*da,sb=sa+da,ax=cx+sin(sa)*rm,az=cz+cos(sa)*rm,bx=cx+sin(sb)*rm,bz=cz+cos(sb)*rm;
    const double L=hyp2(bx-ax,bz-az),ux=(bx-ax)/L,uz=(bz-az)/L;const double Ax=ax-ux*ext/2,Az=az-uz*ext/2,Bx=bx+ux*ext/2,Bz=bz+uz*ext/2,LL=L+ext;
    const int k=kind?kind[i]:0;
    if(k==1){const KOp o={LL/2-0.7,LL/2+0.7,wy0,wy1,1};kWall(mb,Ax,Az,Bx,Bz,th,y0,y1,&o,1,mat);}
    else if(k==2){const KOp o={LL/2-0.9,LL/2+0.9,y0,y0+3.2,0};kWall(mb,Ax,Az,Bx,Bz,th,y0,y1,&o,1,mat);}
    else kWall(mb,Ax,Az,Bx,Bz,th,y0,y1,NULL,0,mat);}
}
/* square slab with a round hole, both faces, as a fan between the hole and the square */
static void kSlab(MB*mb,double cx,double cz,double h,double hole,double y0,double y1,int mtop,Col3 ctop,int ttop,int mbot,Col3 cbot,int tbot,int coll){
  const int S=32;
  for(int i=0;i<S;i++){const double a0=i*TAU/S,a1=(i+1)*TAU/S;double P[2][2],Q[2][2];
    for(int k=0;k<2;k++){const double a=k?a1:a0,sx=sin(a),sz=cos(a),m=maxd(fabs(sx),fabs(sz));P[k][0]=cx+sx*hole;P[k][1]=cz+sz*hole;Q[k][0]=cx+sx/m*h;Q[k][1]=cz+sz/m*h;}
    for(int r=0;r<3;r++){const double t0=r/3.0,t1=(r+1)/3.0;   /* three rings, so the PSX renderer's affine warp stays small */
      #define SL(k,t) (P[k][0]+(Q[k][0]-P[k][0])*(t)),(P[k][1]+(Q[k][1]-P[k][1])*(t))
      double A0[2]={SL(0,t0)},A1[2]={SL(1,t0)},B1[2]={SL(1,t1)},B0[2]={SL(0,t1)};
      #undef SL
      mbMat=mtop;mbQuadN(mb,V(A0[0],y1,A0[1]),V(A1[0],y1,A1[1]),V(B1[0],y1,B1[1]),V(B0[0],y1,B0[1]),ttop,ctop,V(0,1,0),0);
      mbMat=mbot;mbQuadN(mb,V(A0[0],y0,A0[1]),V(A1[0],y0,A1[1]),V(B1[0],y0,B1[1]),V(B0[0],y0,B0[1]),tbot,cbot,V(0,-1,0),0);}
    mbMat=KM_CARVE;mbQuadN(mb,V(P[0][0],y0,P[0][1]),V(P[1][0],y0,P[1][1]),V(P[1][0],y1,P[1][1]),V(P[0][0],y1,P[0][1]),TX_CONC,K_TUF,V(-sin((a0+a1)/2),0,-cos((a0+a1)/2)),0);}
  mbMat=0;
  if(coll)kAddCol((KCol){.k=2,.x=(float)cx,.z=(float)cz,.hx=(float)h,.hz=(float)h,.c=(float)cx,.s=(float)cz,.r=(float)hole,.y0=(float)y0,.y1=(float)y1});
}
/* wedge between radii r0..r1, angles a0..a1, heights y0..y1 */
static void kWedge(MB*mb,double cx,double cz,double r0,double r1,double a0,double a1,double y0,double y1,int tex,Col3 col,int mat){
  V3 P[8];for(int k=0;k<8;k++){const double a=(k&1)?a1:a0,r=(k&2)?r1:r0;P[k]=V(cx+sin(a)*r,(k&4)?y1:y0,cz+cos(a)*r);}
  const double am=(a0+a1)/2;mbMat=mat;
  mbQuadN(mb,P[4],P[5],P[7],P[6],tex,col,V(0,1,0),0);mbQuadN(mb,P[0],P[1],P[3],P[2],tex,col,V(0,-1,0),0);
  mbQuadN(mb,P[2],P[3],P[7],P[6],tex,col,V(sin(am),0,cos(am)),0);mbQuadN(mb,P[0],P[1],P[5],P[4],tex,col,V(-sin(am),0,-cos(am)),0);
  mbQuadN(mb,P[0],P[2],P[6],P[4],tex,col,V(-cos(a0),0,sin(a0)),0);mbQuadN(mb,P[1],P[3],P[7],P[5],tex,col,V(cos(a1),0,-sin(a1)),0);
  mbMat=0;
}
static void kSector(double cx,double cz,double r0,double r1,double a0,double a1,double y0,double y1){
  kAddCol((KCol){.k=3,.x=(float)cx,.z=(float)cz,.hx=(float)r0,.hz=(float)r1,.c=(float)a0,.s=(float)a1,.y0=(float)y0,.y1=(float)y1});}
static void kCylCol(double x,double z,double r,double y0,double y1){kAddCol((KCol){.k=0,.x=(float)x,.z=(float)z,.r=(float)r,.y0=(float)y0,.y1=(float)y1});}
static void kCyl(MB*mb,double cx,double cz,double y0,double y1,double r0,double r1,int seg,int tex,Col3 col,int mat,int caps){mbMat=mat;mbCyl(mb,cx,cz,y0,y1,r0,r1,seg,tex,col,caps);mbMat=0;}
/* pitched roof over a rectangle, ridge along x (alongX) or z, slate slopes and stone gables */
static void kRoof(MB*mb,double x0,double z0,double x1,double z1,double y0,double rise,int alongX){
  const double ym=y0+rise;
  if(alongX){const double zm=(z0+z1)/2;mbMat=KM_SLATE;
    mbQuadN(mb,V(x0,y0,z0),V(x1,y0,z0),V(x1,ym,zm),V(x0,ym,zm),TX_CONC,K_SLATE,V(0,z1-zm,-rise),0);
    mbQuadN(mb,V(x0,y0,z1),V(x1,y0,z1),V(x1,ym,zm),V(x0,ym,zm),TX_CONC,K_SLATE,V(0,z1-zm,rise),0);
    mbMat=KM_TUF;mbTri(mb,V(x0,y0,z0),V(x0,y0,z1),V(x0,ym,zm),TX_CONC,K_TUF,7,0,&(V3){{-1,0,0}},NULL);mbTri(mb,V(x1,y0,z0),V(x1,y0,z1),V(x1,ym,zm),TX_CONC,K_TUF,7,0,&(V3){{1,0,0}},NULL);}
  else{const double xm=(x0+x1)/2;mbMat=KM_SLATE;
    mbQuadN(mb,V(x0,y0,z0),V(x0,y0,z1),V(xm,ym,z1),V(xm,ym,z0),TX_CONC,K_SLATE,V(-rise,x1-xm,0),0);
    mbQuadN(mb,V(x1,y0,z0),V(x1,y0,z1),V(xm,ym,z1),V(xm,ym,z0),TX_CONC,K_SLATE,V(rise,x1-xm,0),0);
    mbMat=KM_TUF;mbTri(mb,V(x0,y0,z0),V(x1,y0,z0),V(xm,ym,z0),TX_CONC,K_TUF,7,0,&(V3){{0,0,-1}},NULL);mbTri(mb,V(x0,y0,z1),V(x1,y0,z1),V(xm,ym,z1),TX_CONC,K_TUF,7,0,&(V3){{0,0,1}},NULL);}
  mbMat=0;
  kAddCol((KCol){.k=1,.x=(float)((x0+x1)/2),.z=(float)((z0+z1)/2),.hx=(float)(fabs(x1-x0)/2),.hz=(float)(fabs(z1-z0)/2),.c=1,.s=0,.y0=(float)y0,.y1=(float)(y0+rise*0.7)}); /* bump into it, never stand on it */
}
/* a Chambord chimney: tall stack with slate inlays, a carved cornice and little arcades on top */
static void kChimney(MB*mb,double x,double z,double y0,double h,double w,double d){
  kBox(mb,x-w/2,y0,z-d/2,x+w/2,y0+h,z+d/2,TX_CONC,K_TUF,KM_INLAY,1);
  kBox(mb,x-w/2-0.15,y0+h,z-d/2-0.15,x+w/2+0.15,y0+h+0.35,z+d/2+0.15,TX_CONC,K_TUF,KM_CARVE,0);
  for(int sx=-1;sx<=1;sx+=2)for(int sz=-1;sz<=1;sz+=2)kBox(mb,x+sx*(w/2-0.1)-0.1,y0+h+0.35,z+sz*(d/2-0.1)-0.1,x+sx*(w/2-0.1)+0.1,y0+h+1.4,z+sz*(d/2-0.1)+0.1,TX_CONC,K_TUF,KM_CARVE,0);
  kBox(mb,x-w/2-0.1,y0+h+1.4,z-d/2-0.1,x+w/2+0.1,y0+h+1.7,z+d/2+0.1,TX_CONC,K_TUF,KM_CARVE,0);
  kCyl(mb,x,z,y0+h+1.7,y0+h+2.6,mind(w,d)*0.32,0.05,6,TX_CONC,K_SLATE,KM_SLATE,0);
}
/* a dormer on a roof edge facing (fx,fz) */
static void kDormer(MB*mb,double x,double z,double y0,double fx,double fz){
  const double yaw=atan2(fx,fz);
  kOBox(mb,x,z,0.9,0.5,yaw,y0,y0+2.4,TX_CONC,K_TUF,KM_CARVE,1);
  kOBox(mb,x+fx*0.52,z+fz*0.52,0.45,0.04,yaw,y0+0.5,y0+1.9,TX_FLAT,kc(TX_FLAT,40,46,58),0,0);
  const double c=cos(yaw),s=sin(yaw),ex=c,ez=-s;mbMat=KM_SLATE;   /* little pointed gable */
  mbTri(mb,V(x-ex+fx*0.55,y0+2.4,z-ez+fz*0.55),V(x+ex+fx*0.55,y0+2.4,z+ez+fz*0.55),V(x+fx*0.55,y0+3.6,z+fz*0.55),TX_CONC,K_TUF,7,1,NULL,NULL);
  mbTri(mb,V(x-ex+fx*0.55,y0+2.4,z-ez+fz*0.55),V(x-ex-fx*0.5,y0+2.4,z-ez-fz*0.5),V(x+fx*0.55,y0+3.6,z+fz*0.55),TX_CONC,K_SLATE,7,1,NULL,NULL);
  mbTri(mb,V(x+ex+fx*0.55,y0+2.4,z+ez+fz*0.55),V(x+ex-fx*0.5,y0+2.4,z+ez-fz*0.5),V(x+fx*0.55,y0+3.6,z+fz*0.55),TX_CONC,K_SLATE,7,1,NULL,NULL);
  mbMat=0;
}
/* a pinnacle turret: small round tower with a cone and a gilt ball */
static void kTurret(MB*mb,double x,double z,double y0,double r,double h){
  kCyl(mb,x,z,y0,y0+h,r,r,10,TX_CONC,K_TUF,KM_TUF,0);kCylCol(x,z,r,y0,y0+h);
  kCyl(mb,x,z,y0+h,y0+h+0.3,r+0.15,r+0.15,10,TX_CONC,K_TUF,KM_CARVE,1);
  kCyl(mb,x,z,y0+h+0.3,y0+h+r*2.6,r+0.1,0.06,10,TX_CONC,K_SLATE,KM_SLATE,0);
  mbMat=KM_GILT;{const int st=mb->n;mbIco(mb,0.16,TX_FLAT,K_GOLD);mbXf(mb,st,mT(x,y0+h+r*2.6+0.12,z));}mbMat=0;
}
/* a fireplace against a wall facing (fx,fz) */
static void kFireplace(MB*mb,double x,double z,double y0,double fx,double fz,double ceil){
  const double yaw=atan2(fx,fz),c=cos(yaw),s=sin(yaw);
  #define LP(a,b) (x+c*(a)+s*(b)),(z-s*(a)+c*(b))
  kOBox(mb,LP(-1.25,0.45),0.22,0.45,yaw,y0,y0+1.9,TX_CONC,K_TUF,KM_CARVE,1);
  kOBox(mb,LP(1.25,0.45),0.22,0.45,yaw,y0,y0+1.9,TX_CONC,K_TUF,KM_CARVE,1);
  kOBox(mb,LP(0,0.5),1.5,0.55,yaw,y0+1.9,y0+2.4,TX_CONC,K_TUF,KM_CARVE,0);
  kOBox(mb,LP(0,0.3),1.35,0.35,yaw,y0+2.4,ceil,TX_CONC,K_TUF,KM_INLAY,0);
  kOBox(mb,LP(0,0.12),1.0,0.1,yaw,y0,y0+1.85,TX_FLAT,kc(TX_FLAT,34,28,26),0,0);
  kOBox(mb,LP(0,0.55),0.6,0.2,yaw,y0,y0+0.25,TX_PLANK,K_DARKW,KM_PARQ,0);
  #undef LP
}
/* a canopy bed */
static void kBed(MB*mb,double x,double z,double y0,double yaw,Col3 drape){
  const double c=cos(yaw),s=sin(yaw);
  #define LP(a,b) (x+c*(a)+s*(b)),(z-s*(a)+c*(b))
  kOBox(mb,x,z,0.95,1.15,yaw,y0,y0+0.65,TX_PLANK,K_DARKW,KM_PARQ,1);
  kOBox(mb,LP(0,0.05),0.9,1.05,yaw,y0+0.65,y0+0.85,TX_FLAT,K_WHITE,KM_WEAVE,0);
  for(int a=-1;a<=1;a+=2)for(int b=-1;b<=1;b+=2)kOBox(mb,LP(a*0.9,b*1.1),0.07,0.07,yaw,y0,y0+2.9,TX_PLANK,K_DARKW,KM_CARVE,0);
  kOBox(mb,x,z,1.0,1.2,yaw,y0+2.9,y0+3.2,TX_FLAT,drape,KM_WEAVE,0);
  kOBox(mb,LP(0,-1.18),1.0,0.04,yaw,y0+0.85,y0+2.9,TX_FLAT,drape,KM_WEAVE,0);
  #undef LP
}
static void kTable(MB*mb,double x,double z,double y0,double hx,double hz){
  kBox(mb,x-hx,y0+0.74,z-hz,x+hx,y0+0.82,z+hz,TX_PLANK,K_WOOD,KM_PARQ,0);
  for(int a=-1;a<=1;a+=2)for(int b=-1;b<=1;b+=2)kBox(mb,x+a*(hx-0.1)-0.05,y0,z+b*(hz-0.1)-0.05,x+a*(hx-0.1)+0.05,y0+0.74,z+b*(hz-0.1)+0.05,TX_PLANK,K_DARKW,KM_PARQ,0);
  kAddCol((KCol){.k=1,.x=(float)x,.z=(float)z,.hx=(float)hx,.hz=(float)hz,.c=1,.s=0,.y0=(float)y0,.y1=(float)(y0+0.82)});
}
/* a tapestry on a wall facing (fx,fz) */
static void kTapestry(MB*mb,double x,double z,double y0,double fx,double fz,double w,double h,Col3 col){
  const double yaw=atan2(fx,fz);
  kOBox(mb,x,z,w/2,0.03,yaw,y0,y0+h,TX_FLAT,col,KM_WEAVE,0);
  kOBox(mb,x+fx*0.04,z+fz*0.04,w/2+0.1,0.05,yaw,y0+h,y0+h+0.12,TX_PLANK,K_DARKW,KM_PARQ,0);
}
/* the stone ring of a slipgate, facing yaw, standing on y */
static void kGateRing(MB*mb,double x,double y,double z,double yaw,Col3 stone,int mat){
  const double c=cos(yaw),s=sin(yaw),R=1.9,cy=y+2.15;
  for(int i=0;i<18;i++){const double a0=i*TAU/18,a1=(i+1)*TAU/18;
    for(int q=0;q<4;q++){ /* square-section ring: 4 faces per segment */
      const double o[4][2]={{-0.22,-0.22},{0.22,-0.22},{0.22,0.22},{-0.22,0.22}};const int A=q,B=(q+1)&3;
      V3 P[4];const double aa[2]={a0,a1};
      for(int k=0;k<4;k++){const double a=aa[k==1||k==2],rr=R+o[(k<2)?A:B][0],dd=o[(k<2)?A:B][1],lx=sin(a)*rr,ly=cos(a)*rr;P[k]=V(x+c*lx+s*dd,cy+ly,z-s*lx+c*dd);}
      const double am=(a0+a1)/2,mo[2]={(o[A][0]+o[B][0])/2,(o[A][1]+o[B][1])/2},nl=hyp2(mo[0],mo[1]);
      const double nlx=sin(am)*mo[0]/nl,nly=cos(am)*mo[0]/nl,nd=mo[1]/nl;mbMat=mat;
      mbQuadN(mb,P[0],P[1],P[2],P[3],TX_FLAT,stone,V(c*nlx+s*nd,nly,-s*nlx+c*nd),0);mbMat=0;}
    if(i%3==0){const double a=a0,lx=sin(a)*(R+0.3),ly=cos(a)*(R+0.3);const int st=mb->n;mbMat=KM_GILT;mbOcta(mb,0.16,TX_FLAT,CL(1,0.8,0.3));mbMat=0;mbXf(mb,st,mT(x+c*lx,cy+ly,z-s*lx));}}
  for(int sd=-1;sd<=1;sd+=2){const double px=x+c*sd*1.9,pz=z-s*sd*1.9;const int st=mb->n;mbMat=mat;mbBox(mb,-0.5,y-0.4,-0.5,0.5,y+0.35,0.5,TX_FLAT,stone,NULL);mbMat=0;
    mbXf(mb,st,mC(2,mT(px,0,pz),mRY(yaw)));}
}
/* ---- the chateau ---- */
static void kHelices(void){
  const double da=TAU/KNS;
  for(int hx=0;hx<2;hx++){const double a0=hx?M_PI:0;const int nst=hx?3*KNS:3*KNS+KUP;MB mb;mbInit(&mb,32);
    for(int j=0;j<nst;j++){const double top=(j+1)*0.25,a=a0+j*da;const double r1=j>=3*KNS+3?3.0:4.4;
      kWedge(&mb,0,0,1.2,r1,a,a+da,top-0.25,top,TX_CONC,K_TUF,KM_TUF);kSector(0,0,1.2,r1,a,a+da,top-0.28,top);
      int nearF=0;for(int k=0;k<4;k++)if(fabs(top-KFY[k])<=0.5)nearF=1;
      if(!hx&&fabs(top-31)<=0.5)nearF=1;
      if(!nearF){kWedge(&mb,0,0,r1,r1+0.25,a,a+da,top,top+1.0,TX_CONC,K_TUF,KM_CARVE);kSector(0,0,r1-0.05,r1+0.3,a,a+da,top,top+1.0);}
      if((j%14)==13){kAdd(&mb);mbInit(&mb,32);}}
    kAdd(&mb);}
  /* the open core: six slender columns and a band at every floor */
  {MB mb;mbInit(&mb,32);for(int i=0;i<6;i++){const double a=i*TAU/6;kCyl(&mb,sin(a)*1.0,cos(a)*1.0,0,33.2,0.16,0.16,6,TX_CONC,K_TUF,KM_CARVE,0);}
    for(int k=0;k<5;k++){const double y=k<4?KFY[k]:31;kCyl(&mb,0,0,y-0.6,y,1.25,1.25,12,TX_CONC,K_TUF,KM_CARVE,1);}
    kCylCol(0,0,1.2,0,33.2);kAdd(&mb);}
  /* the cage: eight pillars around the well on every floor, and a railing with gaps where the flights land */
  for(int f=0;f<4;f++){MB mb;mbInit(&mb,32);const double y=KFY[f];
    if(f<3)for(int i=0;i<8;i++){const double a=M_PI/8+i*M_PI/4,x=sin(a)*4.85,z=cos(a)*4.85;kCyl(&mb,x,z,y,y+6.5,0.3,0.3,8,TX_CONC,K_TUF,KM_CARVE,0);kCylCol(x,z,0.3,y,y+6.5);
      kBox(&mb,x-0.42,y+6.1,z-0.42,x+0.42,y+6.5,z+0.42,TX_CONC,K_TUF,KM_CARVE,0);}
    const int NS=36;const double dg=TAU/NS;
    for(int i=0;i<NS;i++){const double a=i*dg,am=a+dg/2;int gap=0;
      for(int h=0;h<2;h++){const double e=wrapA(am-(h?M_PI:0));if(e>-3.2*da&&e<2.2*da)gap=1;}
      if(gap)continue;kWedge(&mb,0,0,KSR,KSR+0.3,a,a+dg,y,y+1.0,TX_CONC,K_TUF,KM_CARVE);kSector(0,0,KSR-0.05,KSR+0.35,a,a+dg,y,y+1.0);}
    kAdd(&mb);}
}
static void kLantern(void){
  MB mb;mbInit(&mb,32);const double da=TAU/KNS,aEnd=(3*KNS+KUP)*da;
  for(int i=0;i<8;i++){const double a=i*M_PI/4+M_PI/8,x=sin(a)*5.1,z=cos(a)*5.1;kOBox(&mb,x,z,0.45,0.45,a,KTY,30.5,TX_CONC,K_TUF,KM_INLAY,1);
    kOBox(&mb,sin(a+M_PI/8)*5.1,cos(a+M_PI/8)*5.1,1.6,0.35,a+M_PI/8+M_PI/2,28.6,30.5,TX_CONC,K_TUF,KM_CARVE,0);}
  kSlab(&mb,0,0,5.7,3.0,30.5,31,KM_TILE,K_TILE,TX_BRICK,KM_CARVE,K_TUF,TX_CONC,1);
  for(int i=0;i<32;i++){const double a=i*TAU/32;kWedge(&mb,0,0,5.3,5.6,a,a+TAU/32,31,32.0,TX_CONC,K_TUF,KM_CARVE);}
  kAddCol((KCol){.k=3,.x=0,.z=0,.hx=5.25f,.hz=5.75f,.c=0,.s=(float)TAU,.y0=31,.y1=32});
  for(int i=0;i<8;i++){const double a=aEnd+M_PI/8+i*M_PI/4,x=sin(a)*2.8,z=cos(a)*2.8;kCyl(&mb,x,z,31,33.2,0.16,0.16,6,TX_CONC,K_TUF,KM_CARVE,0);kCylCol(x,z,0.16,31,33.2);}
  kRing(&mb,0,0,2.55,3.1,33.2,37,0,TAU,12,NULL,0,0,KM_INLAY);
  kCyl(&mb,0,0,37,37.4,3.35,3.35,16,TX_CONC,K_TUF,KM_CARVE,1);
  kCyl(&mb,0,0,37.4,40.6,3.2,0.35,16,TX_CONC,K_SLATE,KM_SLATE,0);
  kCyl(&mb,0,0,33.0,33.2,3.0,3.0,16,TX_CONC,K_TUF,KM_COFFER,1);
  /* the fleur-de-lis */
  mbMat=KM_GILT;
  {const int st=mb.n;mbIco(&mb,0.45,TX_FLAT,K_GOLD);mbXf(&mb,st,mT(0,40.9,0));}
  for(int r=0;r<2;r++){const double yaw=r*M_PI/2;const int st=mb.n;
    mbBox(&mb,-0.12,40.9,-0.05,0.12,43.4,0.05,TX_FLAT,K_GOLD,NULL);
    for(int sd=-1;sd<=1;sd+=2){mbTri(&mb,V(sd*0.1,41.3,0),V(sd*1.05,42.2,0),V(sd*0.15,42.3,0),TX_FLAT,K_GOLD,7,1,NULL,NULL);mbTri(&mb,V(sd*1.05,42.2,0),V(sd*0.75,43.0,0),V(sd*0.15,42.3,0),TX_FLAT,K_GOLD,7,1,NULL,NULL);}
    mbTri(&mb,V(-0.25,43.0,0),V(0.25,43.0,0),V(0,44.2,0),TX_FLAT,K_GOLD,7,1,NULL,NULL);
    mbBox(&mb,-0.6,41.15,-0.08,0.6,41.35,0.08,TX_FLAT,K_GOLD,NULL);
    mbXf(&mb,st,mRY(yaw));}
  mbMat=0;
  kAdd(&mb);
}
/* one floor of the keep: outer walls, tower rings, the cross of halls, and what is in them */
static void kKeepFloor(int f){
  const double y=KFY[f],yt=KFY[f+1]-0.5;MB mb;
  /* outer walls between the towers */
  for(int sd=0;sd<4;sd++){const double nx=sd==0?0:sd==1?0:sd==2?1:-1,nz=sd==0?1:sd==1?-1:0,tx=nz,tz=-nx;mbInit(&mb,32);
    const double cx=nx*KB,cz=nz*KB,ax=cx-tx*8.5,az=cz-tz*8.5,bx=cx+tx*8.5,bz=cz+tz*8.5;
    KOp op[3];for(int w=0;w<3;w++){const double s=2.8+w*5.7;op[w]=(KOp){s-0.8,s+0.8,y+1.0,y+4.6,1};}
    if(f==0){op[1]=(KOp){7.2,9.8,y,y+3.8,0};}
    kWall(&mb,ax,az,bx,bz,1.4,f==0?-1.7:y,KFY[f+1],op,3,KM_TUF);
    /* string course and pilasters on the outside face */
    kOBox(&mb,cx+nx*0.75,cz+nz*0.75,8.5,0.12,atan2(-tz,tx),KFY[f+1]-0.45,KFY[f+1]-0.1,TX_CONC,K_TUF,KM_CARVE,0);
    for(int p=0;p<4;p++){const double s=p==0?0.9:p==1?5.65:p==2?11.35:16.1;kOBox(&mb,ax+tx*s+nx*0.76,az+tz*s+nz*0.76,0.32,0.08,atan2(-tz,tx),y+0.2,KFY[f+1]-0.45,TX_CONC,K_TUF,KM_CARVE,0);}
    kAdd(&mb);}
  /* tower rings, with three windows each floor */
  for(int t=0;t<4;t++){const double sx=(t&1)?1:-1,sz=(t&2)?1:-1,ao=atan2(sx,sz);mbInit(&mb,32);
    int kind[12]={0};kind[2]=kind[6]=kind[9]=1;if(f==0)kind[6]=1;
    kRing(&mb,sx*KB,sz*KB,5.3,KTR,f==0?-1.7:y,KFY[f+1],ao-3*M_PI/4,ao+3*M_PI/4,12,kind,y+1.0,y+4.4,KM_TUF);
    kCyl(&mb,sx*KB,sz*KB,KFY[f+1]-0.45,KFY[f+1]-0.1,KTR+0.12,KTR+0.12,24,TX_CONC,K_TUF,KM_CARVE,0);
    if(f>0){kCyl(&mb,sx*KB,sz*KB,y-0.5,y,5.4,5.4,20,TX_PLANK,K_WOOD,KM_PARQ,1);kCylCol(sx*KB,sz*KB,5.4,y-0.5,y);}
    kAdd(&mb);}
  /* the cross: walls between the halls and the corner apartments, a door in each */
  for(int q=0;q<4;q++){const double sx=(q&1)?1:-1,sz=(q&2)?1:-1;mbInit(&mb,32);
    const KOp d={4.0,5.6,y,y+3.2,0};
    kWall(&mb,sx*5,sz*5,sx*5,sz*(KB-0.7),0.8,y,yt,&d,1,KM_TUF);
    kWall(&mb,sx*5,sz*5,sx*(KB-0.7),sz*5,0.8,y,yt,&d,1,KM_TUF);
    /* a fireplace in every apartment, against the hall wall */
    kFireplace(&mb,sx*5.45,sz*7.4,y,sx,0,yt);
    kAdd(&mb);}
  /* floors and ceilings */
  mbInit(&mb,32);
  if(f==0){kSlab(&mb,0,0,KB-0.6,KSR,-0.05,0.0,KM_TILE,K_TILE,TX_BRICK,KM_TILE,K_TILE,TX_BRICK,0);kCyl(&mb,0,0,-0.06,0,KSR+0.05,KSR+0.05,28,TX_BRICK,K_TILE,KM_TILE,1);}
  kSlab(&mb,0,0,KB-0.6,KSR,yt,KFY[f+1],f==2?KM_TUF:KM_PARQ,f==2?K_TUFD:K_WOOD,f==2?TX_CONC:TX_PLANK,KM_TUF,K_TUFD,TX_CONC,1);
  kAdd(&mb);
  if(f<2){ /* French ceilings: oak beams across the halls */
    mbInit(&mb,32);
    for(int arm=0;arm<4;arm++){const double ax=arm==2?1:arm==3?-1:0,az=arm==0?1:arm==1?-1:0;
      for(double s=6.2;s<14.2;s+=1.35){const double cx=ax*s,cz=az*s;if(ax!=0)kBox(&mb,cx-0.13,yt-0.38,-5,cx+0.13,yt,5,TX_PLANK,K_DARKW,KM_PARQ,0);else kBox(&mb,-5,yt-0.38,cz-0.13,5,yt,cz+0.13,TX_PLANK,K_DARKW,KM_PARQ,0);}}
    kAdd(&mb);
  }else{ /* the coffered barrel vaults of the second floor */
    const int NVS=12;
    for(int arm=0;arm<4;arm++){mbInit(&mb,32);const int alongZ=arm<2;const double sg=(arm==0||arm==2)?1:-1;const double s0=5,s1=KB-0.7;
      for(int i=0;i<NVS;i++){const double p0=-M_PI/2+i*M_PI/NVS,p1=p0+M_PI/NVS;const double w0=5*sin(p0),h0=17.5+3*cos(p0),w1=5*sin(p1),h1=17.5+3*cos(p1);
        V3 A,B,C,D;const double pm=(p0+p1)/2,nw=-sin(pm)/5,nh=-cos(pm)/3;
        if(alongZ){A=V(w0,h0,sg*s0);B=V(w1,h1,sg*s0);C=V(w1,h1,sg*s1);D=V(w0,h0,sg*s1);mbMat=KM_COFFER;mbQuadN(&mb,A,B,C,D,TX_CONC,K_TUF,V(nw,nh,0),0);
          mbMat=KM_TUF;mbQuadN(&mb,V(w0,h0,sg*s0),V(w1,h1,sg*s0),V(w1,yt,sg*s0),V(w0,yt,sg*s0),TX_CONC,K_TUF,V(0,0,-sg),0);}
        else{A=V(sg*s0,h0,w0);B=V(sg*s0,h1,w1);C=V(sg*s1,h1,w1);D=V(sg*s1,h0,w0);mbMat=KM_COFFER;mbQuadN(&mb,A,B,C,D,TX_CONC,K_TUF,V(0,nh,nw),0);
          mbMat=KM_TUF;mbQuadN(&mb,V(sg*s0,h0,w0),V(sg*s0,h1,w1),V(sg*s0,yt,w1),V(sg*s0,yt,w0),TX_CONC,K_TUF,V(-sg,0,0),0);}}
      mbMat=0;kAdd(&mb);}
  }
  /* rooms */
  mbInit(&mb,32);
  if(f==0){
    kTable(&mb,-10,0,0,3.2,0.6);for(int b=-1;b<=1;b+=2)kBox(&mb,-13,0,b*1.2-0.2,-7,0.45,b*1.2+0.2,TX_PLANK,K_WOOD,KM_PARQ,1);
    for(int b=-1;b<=1;b+=2)kBox(&mb,b*4.2-0.25,0,-13.5,b*4.2+0.25,0.45,-6.5,TX_PLANK,K_WOOD,KM_PARQ,1);
    for(int i=0;i<4;i++){const double x=7+i*2;for(int b=-1;b<=1;b+=2){kBox(&mb,x-0.35,3.0,b*4.55-0.06,x+0.35,3.7,b*4.55+0.06,TX_PLANK,K_DARKW,KM_PARQ,0);
      for(int t=-1;t<=1;t+=2){kOBox(&mb,x+t*0.35,b*4.35,0.05,0.05,0,3.6,4.4,TX_FLAT,kc(TX_FLAT,226,214,190),0,0);kOBox(&mb,x+t*0.6,b*4.3,0.25,0.04,0,4.25,4.32,TX_FLAT,kc(TX_FLAT,226,214,190),0,0);}}}
    for(int b=-1;b<=1;b+=2){kTapestry(&mb,b*4.55,11,1.2,-b,0,3.5,3.4,K_RED);kTapestry(&mb,-b*4.55,9,1.2,b,0,3,3.2,K_BLUE);}
  }else if(f==1){
    kBed(&mb,10.5,11,y,M_PI*0.25,K_BLUE);kBed(&mb,-10.5,-11,y,M_PI*1.25,K_RED);kBed(&mb,10.5,-11,y,-M_PI*0.25,kc(TX_FLAT,40,96,60));kBed(&mb,-10.5,11,y,M_PI*0.75,kc(TX_FLAT,120,40,110));
    for(int b=-1;b<=1;b+=2){for(int i=0;i<3;i++)kBox(&mb,6.5+i*2.5,y,b*4.0-0.3,8.3+i*2.5,y+3.4,b*4.0+0.3,TX_PLANK,K_DARKW,KM_PARQ,1);}
    for(int b=-1;b<=1;b+=2){kTapestry(&mb,b*4.55,-10,y+1.2,-b,0,4,3.6,kc(TX_FLAT,46,92,70));kTapestry(&mb,b*4.55,10,y+1.2,-b,0,4,3.6,kc(TX_FLAT,128,46,40));}
    kTable(&mb,-10,0,y,1.2,1.2);
  }else{
    for(int b=-1;b<=1;b+=2){kTapestry(&mb,b*4.55,10,y+1.3,-b,0,4.5,3.4,kc(TX_FLAT,70,60,120));kTapestry(&mb,10,b*4.55,y+1.3,0,-b,4.5,3.4,kc(TX_FLAT,120,90,40));}
    kTable(&mb,0,-10,y,0.9,2.2);
  }
  kAdd(&mb);
}
static void kKeepRoof(void){
  MB mb;mbInit(&mb,32);
  kSlab(&mb,0,0,KB,KSR,KTY-0.5,KTY,KM_TILE,kc(TX_BRICK,206,180,150),TX_BRICK,0,K_TUF,TX_CONC,1);
  kAdd(&mb);
  /* cornice and the balustrade round the terrace */
  for(int sd=0;sd<4;sd++){const double nx=sd==0?0:sd==1?0:sd==2?1:-1,nz=sd==0?1:sd==1?-1:0,tx=nz,tz=-nx,yaw=atan2(-tz,tx);mbInit(&mb,32);
    kOBox(&mb,nx*(KB+0.3),nz*(KB+0.3),8.6,0.6,yaw,KTY-0.6,KTY+0.1,TX_CONC,K_TUF,KM_CARVE,0);
    kOBox(&mb,nx*(KB-0.25),nz*(KB-0.25),8.5,0.25,yaw,KTY,KTY+1.15,TX_CONC,K_TUF,KM_CARVE,1);
    kAdd(&mb);}
  /* low slate roofs on the arms of the cross, a dormer at the end of each */
  mbInit(&mb,32);
  kRoof(&mb,-3.5,6.5,3.5,13.5,KTY,4.2,0);kRoof(&mb,-3.5,-13.5,3.5,-6.5,KTY,4.2,0);kRoof(&mb,6.5,-3.5,13.5,3.5,KTY,4.2,1);kRoof(&mb,-13.5,-3.5,-6.5,3.5,KTY,4.2,1);
  kDormer(&mb,0,13.3,KTY,0,1);kDormer(&mb,0,-13.3,KTY,0,-1);kDormer(&mb,13.3,0,KTY,1,0);kDormer(&mb,-13.3,0,KTY,-1,0);
  kAdd(&mb);
  /* the tower cones with their lanterns, the chimneys and the stair turrets */
  for(int t=0;t<4;t++){const double sx=(t&1)?1:-1,sz=(t&2)?1:-1,cx=sx*KB,cz=sz*KB;mbInit(&mb,32);
    kCyl(&mb,cx,cz,KTY-0.6,KTY+0.2,KTR+0.35,KTR+0.35,24,TX_CONC,K_TUF,KM_CARVE,1);
    kCyl(&mb,cx,cz,KTY+0.2,KTY+10.5,KTR+0.1,0.5,24,TX_CONC,K_SLATE,KM_SLATE,0);kCylCol(cx,cz,KTR+0.2,KTY,KTY+10.5);
    kTurret(&mb,cx,cz,KTY+10.0,0.55,1.6);
    for(int d=0;d<3;d++){const double a=atan2(sx,sz)+(d-1)*0.9,dx=sin(a),dz=cos(a);kDormer(&mb,cx+dx*(KTR-0.6),cz+dz*(KTR-0.6),KTY+0.2,dx,dz);}
    kChimney(&mb,sx*6.9,sz*12.3,KTY,5.2+hash2(t,1,1101)*2,1.1,1.6);
    kChimney(&mb,sx*12.3,sz*6.9,KTY,4.6+hash2(t,2,1101)*2,1.6,1.1);
    kChimney(&mb,sx*2.2,sz*9.8,KTY,6.2,0.9,1.3);
    kTurret(&mb,sx*9.6,sz*9.6,KTY,0.95,4.6);
    kAdd(&mb);}
  kLantern();
}
/* a wing: ground floor hall you can walk through, upper windows blind on two storey wings, roof with dormers and chimneys.
   outSide is the moat side (0 z0, 1 z1, 2 x0, 3 x1); the opposite long side faces the courtyard (an arcade if arcade) */
static void kWing(double x0,double z0,double x1,double z1,double h,int alongX,int outSide,double courtDoor,double moatDoor,int arcade,int openEnd){
  MB mb;mbInit(&mb,32);
  const double th=1.0;
  for(int sd=0;sd<4;sd++){double ax,az,bx,bz;
    if(sd==0){ax=x0;az=z0;bx=x1;bz=z0;}else if(sd==1){ax=x0;az=z1;bx=x1;bz=z1;}else if(sd==2){ax=x0;az=z0;bx=x0;bz=z1;}else{ax=x1;az=z0;bx=x1;bz=z1;}
    if(sd==openEnd)continue;
    const double L=hyp2(bx-ax,bz-az);const int lng=(sd<2)==(alongX!=0),moat=sd==outSide,court=lng&&sd==(outSide^1);
    if(arcade&&court){for(double s=0;s<=L+0.01;s+=4.5){const double px=ax+(bx-ax)*s/L,pz=az+(bz-az)*s/L;kBox(&mb,px-0.45,0,pz-0.45,px+0.45,4.6,pz+0.45,TX_CONC,K_TUF,KM_CARVE,1);}
      kWall(&mb,ax,az,bx,bz,th,4.6,h,NULL,0,KM_TUF);continue;}
    KOp op[24];int n=0;
    if(lng)for(double s=3;s<L-2.5&&n<20;s+=5.5){const double dp=court?courtDoor:moat?moatDoor:NAN;const int dr=!isnan(dp)&&fabs((alongX?dp-x0:dp-z0)-s)<2.8;
      op[n++]=dr?(KOp){s-1.2,s+1.2,0,3.6,0}:(KOp){s-0.75,s+0.75,1.0,4.4,1};}
    kWall(&mb,ax,az,bx,bz,th,moat?-1.7:0,h,op,n,KM_TUF);
    if(lng&&h>8){const double ox=sd==2?-1:sd==3?1:0,oz=sd==0?-1:sd==1?1:0;   /* blind upper windows: dark panes with the stone cross */
      for(double s=3;s<L-2.5;s+=5.5){const double px=ax+(bx-ax)*s/L+ox*0.52,pz=az+(bz-az)*s/L+oz*0.52,hw=0.75,ux=(bx-ax)/L,uz=(bz-az)/L,yaw=atan2(-uz,ux);
        kOBox(&mb,px,pz,hw,0.03,yaw,8,11.4,TX_FLAT,kc(TX_FLAT,36,42,54),0,0);
        kOBox(&mb,px+ox*0.04,pz+oz*0.04,0.08,0.04,yaw,8,11.4,TX_CONC,K_TUF,KM_CARVE,0);kOBox(&mb,px+ox*0.04,pz+oz*0.04,hw,0.04,yaw,10.0,10.16,TX_CONC,K_TUF,KM_CARVE,0);}}
  }
  kAdd(&mb);mbInit(&mb,32);
  if(h>8){kBox(&mb,x0+th/2,6.5,z0+th/2,x1-th/2,7.0,z1-th/2,TX_CONC,K_TUFD,KM_TUF,0);
    for(double s=(alongX?x0:z0)+1.5;s<(alongX?x1:z1)-1;s+=1.4){if(alongX)kBox(&mb,s-0.12,6.15,z0+th/2,s+0.12,6.5,z1-th/2,TX_PLANK,K_DARKW,KM_PARQ,0);else kBox(&mb,x0+th/2,6.15,s-0.12,x1-th/2,6.5,s+0.12,TX_PLANK,K_DARKW,KM_PARQ,0);}}
  else kBox(&mb,x0+th/2,h-0.5,z0+th/2,x1-th/2,h,z1-th/2,TX_PLANK,K_WOOD,KM_PARQ,0);
  kBox(&mb,x0-0.3,h-0.1,z0-0.3,x1+0.3,h+0.35,z1+0.3,TX_CONC,K_TUF,KM_CARVE,0);
  kRoof(&mb,x0-0.2,z0-0.2,x1+0.2,z1+0.2,h+0.35,alongX?(z1-z0)*0.55:(x1-x0)*0.55,alongX);
  const double L=alongX?x1-x0:z1-z0;
  for(double s=4;s<L-3;s+=7){for(int sd=-1;sd<=1;sd+=2){const double x=alongX?x0+s:(sd<0?x0:x1),z=alongX?(sd<0?z0:z1):z0+s;kDormer(&mb,x,z,h+0.35,alongX?0:sd,alongX?sd:0);}}
  for(double s=9;s<L-5;s+=13){const double x=alongX?x0+s:(x0+x1)/2,z=alongX?(z0+z1)/2:z0+s;kChimney(&mb,x,z,h+1,4.5,1.0,1.4);}
  kAdd(&mb);
}
/* the ground: courtyard setts, lawns, parterres, the avenue, the moat bed and the Cosson */
static int kGroundMat(double x,double z,Col3*c,int*tex){
  if(fabs(x)<5.5&&z<-92){*c=K_GRAV;*tex=TX_SAND;return KM_GRAVEL;}            /* the avenue */
  if(z>40&&z<86&&fabs(x)<72){const double px=fmod(fabs(x),18),pz=fmod(z-40,12),r=hyp2(x,z-62);
    if(px<2.6||pz<2.2||(r>6&&r<9.5)||fabs(x)<3){*c=K_GRAV;*tex=TX_SAND;return KM_GRAVEL;}}
  if(fabs(z-96)<6.5){*c=kc(TX_DIRT,96,84,62);*tex=TX_DIRT;return KM_GRAVEL;}
  *c=K_GRASS;*tex=TX_GRASS;return KM_LAWN;
}
static void kGround(void){
  const double CS=12;
  for(int bz=0;bz<13;bz++)for(int bx=0;bx<13;bx++){MB mb;mbInit(&mb,16);
    for(int jz=0;jz<4;jz++)for(int jx=0;jx<4;jx++){const int ix=bx*4+jx-25,iz=bz*4+jz-25;if(ix>=25||iz>=25)continue;
      const double x0=ix*CS,z0=4+iz*CS,x1=x0+CS,z1=z0+CS;
      if(x0>=-84&&x1<=84&&z0>=-92&&z1<=40)continue;
      const int sub=(z0<108&&z1>40&&fabs(x0+6)<90)||(fabs(x0+6)<14&&z1<=-92);const int n=sub?4:1;const double d=CS/n;
      for(int a=0;a<n;a++)for(int b=0;b<n;b++){const double ax=x0+b*d,az=z0+a*d,cx=ax+d,cz=az+d;Col3 c;int tex;const int m=kGroundMat(ax+d/2,az+d/2,&c,&tex);
        const double h00=kTerr(ax,az),h10=kTerr(cx,az),h11=kTerr(cx,cz),h01=kTerr(ax,cz);mbMat=m;
        mbTri(&mb,V(ax,h00,az),V(cx,h10,az),V(cx,h11,cz),tex,c,3,0,&(V3){{0,1,0}},NULL);mbTri(&mb,V(ax,h00,az),V(cx,h11,cz),V(ax,h01,cz),tex,c,6,0,&(V3){{0,1,0}},NULL);}}
    mbMat=0;kAdd(&mb);}
  /* inside the walls */
  for(int bz=0;bz<3;bz++)for(int bx=0;bx<4;bx++){MB mb;mbInit(&mb,16);
    for(int jz=0;jz<5;jz++)for(int jx=0;jx<5;jx++){const double x0=-62+(bx*5+jx)*6.2,z0=-70+(bz*5+jz)*5.666,x1=x0+6.2,z1=z0+5.666;
      if(x0>=-KB&&x1<=KB&&z0>=-KB&&z1<=KB)continue;
      const int court=x0>=-53.5&&x1<=53.5&&z0>=-62.5&&z1<=6.5;mbMat=court?KM_COBBLE:KM_TILE;
      mbQuadN(&mb,V(x0,0,z0),V(x1,0,z0),V(x1,0,z1),V(x0,0,z1),court?TX_ROAD:TX_BRICK,court?K_COB:K_TILE,V(0,1,0),0);}
    mbMat=0;kAdd(&mb);}
  {MB mb;mbInit(&mb,16);const double T[6][3]={{62,13,9},{-62,13,9},{62,-70,8},{-62,-70,8},{KB,KB,KTR},{-KB,KB,KTR}};
    for(int i=0;i<6;i++)kCyl(&mb,T[i][0],T[i][1],-0.06,0,T[i][2]-0.4,T[i][2]-0.4,20,TX_BRICK,K_TILE,KM_TILE,1);kAdd(&mb);}
  /* the moat bed and its stone banks */
  {static const double S[4][4]={{-84,15,84,40},{-84,-92,84,-70},{-84,-70,-62,15},{62,-70,84,15}};
    for(int i=0;i<4;i++){MB mb;mbInit(&mb,16);mbMat=KM_GRAVEL;
      for(double x=S[i][0];x<S[i][2]-0.01;x+=11)for(double z=S[i][1];z<S[i][3]-0.01;z+=11){const double x1=mind(x+11,S[i][2]),z1=mind(z+11,S[i][3]);
        mbQuadN(&mb,V(x,-1.7,z),V(x1,-1.7,z),V(x1,-1.7,z1),V(x,-1.7,z1),TX_DIRT,K_MUD,V(0,1,0),0);}
      mbMat=0;kAdd(&mb);}
    MB mb;mbInit(&mb,32);
    const double gaps[3][4]={{-4.5,4.5,0,0},{-4,4,1,0},{-34.5,-25.5,2,0}};(void)gaps;
    /* north bank (gap for the bridge), south bank (gap), west, east (gap) */
    kBox(&mb,-84.8,-1.7,40,-4,0.9,40.8,TX_CONC,K_WST,KM_WSTONE,1);kBox(&mb,4,-1.7,40,84.8,0.9,40.8,TX_CONC,K_WST,KM_WSTONE,1);
    kBox(&mb,-84.8,-1.7,-92.8,-4.5,0.9,-92,TX_CONC,K_WST,KM_WSTONE,1);kBox(&mb,4.5,-1.7,-92.8,84.8,0.9,-92,TX_CONC,K_WST,KM_WSTONE,1);
    kBox(&mb,-84.8,-1.7,-92,-84,0.9,40,TX_CONC,K_WST,KM_WSTONE,1);
    kBox(&mb,84,-1.7,-92,84.8,0.9,-34.5,TX_CONC,K_WST,KM_WSTONE,1);kBox(&mb,84,-1.7,-25.5,84.8,0.9,40,TX_CONC,K_WST,KM_WSTONE,1);
    kAdd(&mb);}
}
/* bridges: deck, parapets and piers */
static void kBridge(double x0,double z0,double x1,double z1,int alongZ){
  MB mb;mbInit(&mb,32);
  kBox(&mb,x0,-0.5,z0,x1,0.02,z1,TX_ROAD,K_COB,KM_COBBLE,1);
  if(alongZ){for(int sd=0;sd<2;sd++){const double x=sd?x1-0.25:x0+0.25;kBox(&mb,x-0.25,0.02,z0,x+0.25,1.0,z1,TX_CONC,K_TUF,KM_TUF,1);}
    for(double z=z0+5;z<z1-2;z+=6.5)kBox(&mb,x0+0.3,-1.8,z-1,x1-0.3,-0.5,z+1,TX_CONC,K_WST,KM_WSTONE,0);}
  else{for(int sd=0;sd<2;sd++){const double z=sd?z1-0.25:z0+0.25;kBox(&mb,x0,0.02,z-0.25,x1,1.0,z+0.25,TX_CONC,K_TUF,KM_TUF,1);}
    for(double x=x0+5;x<x1-2;x+=6.5)kBox(&mb,x-1,-1.8,z0+0.3,x+1,-0.5,z1-0.3,TX_CONC,K_WST,KM_WSTONE,0);}
  kAdd(&mb);
}
static void kTree(MB*mb,double x,double z,double s,int seed){
  const double g=kTerr(x,z);kCyl(mb,x,z,g-0.2,g+3.2*s,0.28*s,0.2*s,5,TX_BARK,CL(1,1,1),0,0);kCylCol(x,z,0.4*s,g,g+4);
  const double t=hash2(seed,1,1201);const Col3 c=kc(TX_FLAT,lerp(40,74,t),lerp(92,128,t),lerp(36,50,t));
  lushBlob(mb,x,g+4.6*s,z,2.4*s,2.2*s,2.4*s,c,seed);lushBlob(mb,x+0.8*s,g+5.9*s,z-0.4*s,1.6*s,1.5*s,1.6*s,c,seed+1);
}
static void kGrounds(void){
  /* the forest all round, an avenue of limes down to the gate, topiary in the parterres */
  for(int ring=0;ring<12;ring++){MB mb;mbInit(&mb,32);
    for(int i=0;i<26;i++){const int id=ring*26+i;const double a=(ring+hash2(id,1,1211))*TAU/12,r=lerp(175,290,hash2(id,2,1211)),x=sin(a)*r,z=cos(a)*r;
      if(fabs(x)<14&&z<0)continue;
      if(fabs(z-96)<10)continue;
      kTree(&mb,x,z,0.9+0.5*hash2(id,3,1211),id);}
    kAdd(&mb);}
  {MB mb;mbInit(&mb,32);for(double z=-104;z>-270;z-=13)for(int sd=-1;sd<=1;sd+=2)kTree(&mb,sd*9.5,z,0.85,(int)(-z*3+sd));kAdd(&mb);}
  {MB mb;mbInit(&mb,32);
    for(double x=-63;x<=63;x+=18)for(double z=46;z<=82;z+=12){if(hyp2(x,z-62)<12)continue;
      kCyl(&mb,x,z,0,0.3,0.7,0.7,8,TX_LEAF,K_HEDGE,KM_LAWN,0);kCyl(&mb,x,z,0.3,2.6,0.75,0.05,8,TX_LEAF,K_HEDGE,KM_LAWN,0);kCylCol(x,z,0.6,0,2.6);}
    /* the fountain basin in the middle of the parterres */
    kRing(&mb,0,62,4.6,5.2,0,0.7,0,TAU,16,NULL,0,0,KM_CARVE);kCyl(&mb,0,62,-0.4,-0.38,4.7,4.7,16,TX_CONC,K_WST,KM_WSTONE,0);kCyl(&mb,0,62,0,1.6,0.5,0.35,8,TX_CONC,K_TUF,KM_CARVE,1);
    kAdd(&mb);}
  kBridge(-4,-92,4,-70,1);kBridge(-3.5,15,3.5,40,1);kBridge(62,-34,84,-26,0);kBridge(-4.5,86,4.5,106,1);
  /* the slipgate home */
  {MB mb;mbInit(&mb,32);kGateRing(&mb,0,0,KGZ,0,kc(TX_FLAT,150,140,170),KM_CARVE);
    kCylCol(-1.9,KGZ,0.45,0,1);kCylCol(1.9,KGZ,0.45,0,1);
    kCyl(&mb,0,KGZ,-0.1,0.12,4.2,4.4,20,TX_ROAD,K_COB,KM_COBBLE,0);kAdd(&mb);}
}
/* the outer buildings: wings, galleries, corner towers, chapel, gatehouse, chess board */
static void kGalleryWing(int sd);static void kMarvels(void);static void kSynthRooms(void);
static void kOuter(void){
  kWing(-53.6,6,-19,15,14,1,1,-36.5,NAN,0,2);kWing(19,6,53.6,15,14,1,1,36.5,NAN,0,3);
  kGalleryWing(1);kGalleryWing(-1);kMarvels();kSynthRooms();   /* the side galleries, with their new upper floors */
  kWing(-53,-70,-6,-62,7,1,0,NAN,NAN,1,-1);kWing(6,-70,53,-62,7,1,0,NAN,NAN,1,-1);
  /* the east side door to its bridge */
  /* Porte Royale: gatehouse with a passage and a lantern */
  {MB mb;mbInit(&mb,32);
    kBox(&mb,-6.5,-1.7,-72,-3,12,-60,TX_CONC,K_TUF,KM_TUF,1);kBox(&mb,3,-1.7,-72,6.5,12,-60,TX_CONC,K_TUF,KM_TUF,1);
    kBox(&mb,-3,5.8,-72,3,12,-60,TX_CONC,K_TUF,KM_TUF,1);kBox(&mb,-3.1,5.3,-72.2,3.1,5.8,-59.8,TX_CONC,K_TUF,KM_CARVE,0);
    for(int sd=-1;sd<=1;sd+=2)for(int e=0;e<2;e++){const double z=e?-59.7:-72.3;kBox(&mb,sd*4.75-0.4,0,z-0.12,sd*4.75+0.4,11.4,z+0.12,TX_CONC,K_TUF,KM_CARVE,0);}
    kBox(&mb,-6.9,11.6,-72.4,6.9,12.2,-59.6,TX_CONC,K_TUF,KM_CARVE,0);
    kRoof(&mb,-6.9,-72.4,6.9,-59.6,12.2,5,0);kTurret(&mb,0,-66,16.0,0.8,2.6);
    kAdd(&mb);}
  /* front corner towers: the chapel (west) and the king's cabinet (east) */
  for(int sd=-1;sd<=1;sd+=2){MB mb;mbInit(&mb,32);const double cx=sd*62,cz=13;
    int kind[16]={0};for(int i=0;i<16;i++)kind[i]=(i%2)?1:0;
    const int door=sd<0?4:11;kind[door]=2;   /* toward the front wing */
    kRing(&mb,cx,cz,7.8,9,-1.7,7,0,TAU,16,kind,1.2,5.4,KM_TUF);
    int k2[16];for(int i=0;i<16;i++)k2[i]=(i%2)?1:0;kRing(&mb,cx,cz,7.8,9,7,18,0,TAU,16,k2,8.2,13.5,KM_TUF);
    kCyl(&mb,cx,cz,17.4,18.4,9.3,9.3,28,TX_CONC,K_TUF,KM_CARVE,1);
    kCyl(&mb,cx,cz,18.4,31,9.1,0.6,28,TX_CONC,K_SLATE,KM_SLATE,0);kTurret(&mb,cx,cz,30.5,0.7,2);
    kCyl(&mb,cx,cz,17.0,17.4,7.9,7.9,24,TX_CONC,K_TUF,KM_COFFER,0);
    for(int d=0;d<4;d++){const double a=d*M_PI/2+M_PI/4,dx=sin(a),dz=cos(a);kDormer(&mb,cx+dx*8.3,cz+dz*8.3,18.4,dx,dz);}
    if(sd<0){ /* chapel: altar, pews, a gilt cross */
      kBox(&mb,cx-1.6,0,cz+5.2,cx+1.6,1.1,cz+6.4,TX_CONC,K_TUF,KM_CARVE,1);
      mbMat=KM_GILT;mbBox(&mb,cx-0.06,1.1,cz+5.7,cx+0.06,2.4,cz+5.9,TX_FLAT,K_GOLD,NULL);mbBox(&mb,cx-0.4,1.9,cz+5.7,cx+0.4,2.02,cz+5.9,TX_FLAT,K_GOLD,NULL);mbMat=0;
      for(int r=0;r<5;r++)for(int s2=-1;s2<=1;s2+=2)kBox(&mb,cx+s2*2.8-1.6,0,cz-3+r*1.5,cx+s2*2.8+1.6,0.5,cz-2.6+r*1.5,TX_PLANK,K_WOOD,KM_PARQ,1);
    }else{kFireplace(&mb,cx,cz+7.4,0,0,-1,4.5);kTable(&mb,cx,cz,0,1.4,0.8);}
    kAdd(&mb);}
  /* rear corner towers: low, unfinished, with a flat top */
  for(int sd=-1;sd<=1;sd+=2){MB mb;mbInit(&mb,32);const double cx=sd*62,cz=-70;int kind[16]={0};for(int i=1;i<16;i+=3)kind[i]=1;
    kRing(&mb,cx,cz,6.8,8,-1.7,12.6,0,TAU,16,kind,4,7,KM_TUF);kCyl(&mb,cx,cz,12.1,12.8,8.25,8.25,24,TX_CONC,K_TUF,KM_CARVE,0);
    kCyl(&mb,cx,cz,12.0,12.2,6.9,6.9,20,TX_CONC,K_TUFD,KM_TUF,0);kAdd(&mb);}
  /* the giant chess board in the courtyard */
  {MB mb;mbInit(&mb,32);mbMat=KM_MARBLE;
    for(int i=0;i<8;i++)for(int j=0;j<8;j++){const double x=24+i*1.5,z=-52+j*1.5;const Col3 c=((i+j)&1)?kc(TX_FLAT,232,226,214):kc(TX_FLAT,52,50,56);
      mbQuadN(&mb,V(x,0.08,z),V(x+1.5,0.08,z),V(x+1.5,0.08,z+1.5),V(x,0.08,z+1.5),TX_FLAT,c,V(0,1,0),0);}
    mbMat=KM_CARVE;mbBox(&mb,23.6,0,-52.4,36.4,0.07,-39.6,TX_CONC,K_TUF,NULL);mbMat=0;kAdd(&mb);}
}
/* ---- the enchanted things ---- */
typedef struct{double x,y,z,yaw,hy,x0,z0,x1,z1,t,bow,clank;int patrol,line;}KArm;
#define KNA 11
static KArm karm[KNA];static int nKarm=0;
#define KNC 96
static double kcand[KNC][4];static int nKcand=0;
typedef struct{int kind,side,i,j,pi,pj;double t;}KPiece;
static KPiece kps[16];static double kChessT=2;
typedef struct{double px,pz,tx,tz,nx,nz,range,y0,y1,ph;}KSal;
static const KSal KSALS[10]={{0,-15.75,1,0,0,-1,6,1,12,0},{15.75,0,0,1,1,0,6,2,13,1.3},{-15.75,0,0,-1,-1,0,6,8,18,2.1},{0,15.75,-1,0,0,1,6,0.5,16,3.3},
  {30,5.45,1,0,0,-1,9,1.5,6,4.1},{-30,5.45,1,0,0,-1,9,8,12,5.2},{52.45,-30,0,1,-1,0,14,5,6.6,6.3},{-52.45,-20,0,-1,1,0,14,5,6.6,0.7},{-30,-61.45,1,0,0,1,12,5,6.6,1.9},{30,-61.45,-1,0,0,1,12,5,6.6,2.6}};
static Mesh M_KRING;static int kSeenN=0;static uint32_t kSeen[64];
static double kBunny[6][5];   /* x z hop-t home-x home-z */
static double kStagA=0,kStagFade=1;
static const char*KLINES[]={"Halt! Who goes... oh, a gardener. Carry on.","I have guarded this hall since 1547. The pay is terrible.","Do not touch the tapestries. They bite.",
  "Two flights on that staircase. I have never once met myself on it.","The salamanders keep the hearths warm. Do not feed them.","Four hundred and twenty-six rooms and not one sofa.",
  "The king was here for seven weeks. We still talk about it.","The books upstairs fly. Mostly in the daytime.","Mind the moat. The koi are judgmental.","I squeak when I bow. Do not tell the others."};
#define NKL ((int)(sizeof KLINES/sizeof KLINES[0]))
static const char*KFACTS[]={"Chambord was begun in 1519 for King Francis I.","The double staircase: two flights wind round each other and never meet.",
  "Leonardo da Vinci may have inspired the staircase. He died in 1519, the year work began.","426 rooms, 282 fireplaces, 77 staircases.",
  "The salamander was Francis I's emblem. His motto: Nutrisco et extinguo, I nourish and I extinguish.","Moliere's Le Bourgeois gentilhomme was first played here, for Louis XIV, in 1670.",
  "The park's wall runs about 32 km: the largest enclosed park in Europe.","Francis I spent only about seven weeks here in all.",
  "The roof terraces let the court watch the hunts and the festivities.","In 1939 the Louvre's treasures, the Mona Lisa among them, were sheltered here.",
  "The keep is a Greek cross: four halls meeting at the staircase, an apartment in each corner.","The lantern rises to about 56 m and ends in a fleur-de-lis."};
#define NKF ((int)(sizeof KFACTS/sizeof KFACTS[0]))
static int kFact=0;
static void chDynInit(void){
  nKarm=0;
  static const double A[KNA][7]={ /* x z floor yaw patrol: x1 z1 */
    {3.6,-7.5,0,-M_PI/2,0,0,0},{-3.6,-7.5,0,M_PI/2,0,0,0},{3.6,-12,0,-M_PI/2,0,0,0},{-3.6,-12,0,M_PI/2,0,0,0},
    {-2.6,6.5,0,0,1,-2.6,13.2},{-9,3.8,1,M_PI,0,0,0},{-11.5,-3.8,1,0,0,0,0},{7,0.8,2,M_PI/2,1,13.4,0.8},
    {2.6,-16.6,0,M_PI,0,0,0},{-2.6,-16.6,0,M_PI,0,0,0},{36,12,0,M_PI,1,46,12}};
  for(int i=0;i<KNA;i++){KArm*a=&karm[nKarm++];memset(a,0,sizeof*a);a->x=a->x0=A[i][0];a->z=a->z0=A[i][1];a->y=KFY[(int)A[i][2]];a->yaw=A[i][3];a->patrol=(int)A[i][4];a->x1=A[i][5];a->z1=A[i][6];a->t=i*1.7;a->line=i%NKL;}
  karm[KNA-1].y=0;
  nKcand=0;
  for(int f=0;f<3;f++)for(int arm=0;arm<8&&nKcand<KNC;arm++){
    const double ax=arm==2?1:arm==3?-1:0,az=arm==0?1:arm==1?-1:0;const int apt=arm>=4;const double sx=(arm&1)?1:-1,sz=(arm&2)?1:-1;
    const int n=apt?2:6;for(int k=0;k<n&&nKcand<KNC;k++){const int id=f*100+arm*10+k;double x,z;
      if(apt){x=sx*(8+5*hash2(id,1,1301));z=sz*(8+5*hash2(id,2,1301));}
      else{const double s=6.5+7*hash2(id,1,1301),w=(hash2(id,2,1301)-0.5)*7;x=ax?ax*s:w;z=az?az*s:w;}
      kcand[nKcand][0]=x;kcand[nKcand][2]=z;kcand[nKcand][1]=KFY[f]+(f==2?3.6:4.0)+hash2(id,3,1301)*1.3;kcand[nKcand][3]=hash2(id,4,1301)*TAU;nKcand++;}}
  for(int k=0;k<6&&nKcand<KNC;k++){kcand[nKcand][0]=-62+sin(k*1.1)*4.5;kcand[nKcand][2]=13+cos(k*1.1)*4.5;kcand[nKcand][1]=4+k*0.6;kcand[nKcand][3]=k;nKcand++;}
  static const int KIND[8]={1,2,3,4,5,3,2,1};
  for(int s=0;s<2;s++)for(int i=0;i<8;i++){KPiece*p=&kps[s*8+i];p->kind=KIND[i];p->side=s;p->i=p->pi=i;p->j=p->pj=s?7:0;p->t=1;}
  for(int k=0;k<6;k++){kBunny[k][0]=kBunny[k][3]=-54+k*20.5;kBunny[k][1]=kBunny[k][4]=k&1?52:74;kBunny[k][2]=k*0.7;}
  MB b;mbInit(&b,32);for(int i=0;i<24;i++){const double am=(i+0.5)*TAU/24,L=2*sin(M_PI/24)+0.012;const int st=b.n;
    mbBox(&b,-L/2,-0.045,-0.045,L/2,0.045,0.045,TX_FLAT,W1,NULL);mbXf(&b,st,mC(2,mT(sin(am),cos(am),0),mRZ(-am)));}
  M_KRING=mbMesh(&b);
}
static int kOcc(int i,int j){for(int k=0;k<16;k++)if(kps[k].i==i&&kps[k].j==j)return 1;return 0;}
static void kDot(double x,double y,double z,double s){camXf(x,y,z,0);const double a=CV[0],b=CV[1],c=CV[2];cvSet(0,a-s,b-s*0.6,c,0,0);cvSet(5,a+s,b-s*0.6,c,0,0);cvSet(10,a,b+s,c,0,0);tri3(0);}
/* swirling slipgate surface in the plane of a gate facing yaw */
static void kGateSwirl(double x,double y,double z,double yaw,double t){
  const double c=cos(yaw),s=sin(yaw),cy=y+2.15,R=1.72;
  #define GP(lx,ly) (x+c*(lx)),(cy+(ly)),(z-s*(lx))
  RT_SELF=1;cMat(TX_FLAT,46,14,84,1,0,1);
  for(int i=0;i<24;i++){const double a0=i*TAU/24,a1=(i+1)*TAU/24;ctri(GP(0,0),GP(sin(a0)*R,cos(a0)*R),GP(sin(a1)*R,cos(a1)*R),0);}
  RT_SELF=0;
  for(int k=0;k<3;k++)for(int i=0;i<18;i++){const double r0=R*i/18,r1=R*(i+1)/18,a0=t*1.8+k*TAU/3+r0*2.4,a1=t*1.8+k*TAU/3+r1*2.4,w=0.22;
    const double f=1-i/18.0;cMat(TX_FLAT,(k==1?60:140)*f,(k==2?200:90)*f,255*f,1,2,1);
    ctri(GP(sin(a0)*r0,cos(a0)*r0),GP(sin(a1)*r1,cos(a1)*r1),GP(sin(a1+w)*r1,cos(a1+w)*r1),0);ctri(GP(sin(a0)*r0,cos(a0)*r0),GP(sin(a1+w)*r1,cos(a1+w)*r1),GP(sin(a0+w)*r0,cos(a0+w)*r0),0);}
  for(int i=0;i<16;i++){const double a=t*(0.7+0.1*(i%5))+i*0.9,r=R*(0.4+0.6*hash2(i,1,1401));cMat(TX_FLAT,200,180,255,1,2,1);
    const double fx=-s*0.05*(i%3);kDot(x+c*sin(a)*r+fx,cy+cos(a)*r,z-s*sin(a)*r+c*0.05*(i%3),0.04);}
  #undef GP
}
static void kDrawArmour(const KArm*a){
  static const double ST[3]={0.8,0.82,0.88},DK[3]={0.12,0.12,0.14},PLM[3]={0.86,0.12,0.14},WD[3]={0.45,0.3,0.18};
  const double sw=a->patrol?sin(a->t*3.2)*0.4:0;
  const M34 R=mC(3,mT(a->x,a->y,a->z),mRY(a->yaw),mT(0,0,0));
  RT_MID=KM_GILT;
  for(int s=-1;s<=1;s+=2){const M34 L=mMul(R,mC(2,mT(s*0.13,0.92,0),mRX(s*sw)));part3(L,0,-0.46,0,0.17,0.92,0.2,TX_FLAT,ST);part3(L,0,-0.88,0.06,0.18,0.1,0.32,TX_FLAT,ST);}
  const M34 B=mMul(R,mC(2,mT(0,0.9,0),mRX(-a->bow)));
  part3(B,0,0.05,0,0.5,0.22,0.34,TX_FLAT,ST);part3(B,0,0.4,0,0.56,0.56,0.34,TX_FLAT,ST);
  for(int s=-1;s<=1;s+=2){part3(B,s*0.36,0.62,0,0.24,0.15,0.32,TX_FLAT,ST);const M34 Ar=mMul(B,mC(2,mT(s*0.37,0.58,0),mRX(-a->bow*1.2-s*sw*0.6)));part3(Ar,0,-0.3,0,0.13,0.58,0.15,TX_FLAT,ST);}
  const M34 Hd=mMul(B,mC(2,mT(0,0.86,0),mRY(a->hy)));part3(Hd,0,0.02,0,0.3,0.36,0.32,TX_FLAT,ST);
  RT_MID=0;part3(Hd,0,0.04,0.165,0.22,0.04,0.02,TX_FLAT,DK);part3(Hd,0,0.3,-0.04,0.06,0.26,0.34,TX_FLAT,PLM);
  part3(B,0.5,0.3,0.18,0.05,2.6,0.05,TX_FLAT,WD);RT_MID=KM_GILT;part3(B,0.5,1.6,0.25,0.02,0.34,0.24,TX_FLAT,ST);RT_MID=0;
}
static void kDrawSal(const KSal*q,double t){
  const double s=q->range*sin(t*0.23+q->ph),h=lerp(q->y0,q->y1,0.5+0.5*sin(t*0.17+q->ph*2)),ds=q->range*0.23*cos(t*0.23+q->ph),dh=(q->y1-q->y0)*0.5*0.17*cos(t*0.17+q->ph*2);
  const double px=q->px+q->tx*s+q->nx*0.06,py=h,pz=q->pz+q->tz*s+q->nz*0.06;
  double fx=q->tx*ds,fy=dh,fz=q->tz*ds;double l=hyp3(fx,fy,fz);if(l<1e-6){fx=q->tx;fy=0;fz=q->tz;l=1;}fx/=l;fy/=l;fz/=l;
  const double nx=q->nx,ny=0,nz=q->nz,sx=ny*fz-nz*fy,sy=nz*fx-nx*fz,sz=nx*fy-ny*fx;
  const M34 M=mRaw(sx,nx,fx,px,sy,ny,fy,py,sz,nz,fz,pz);
  const double fl=0.8+0.2*sin(t*13+q->ph*5),BO[3]={1*fl,0.42*fl,0.08*fl},SP[3]={1,0.85,0.2};
  drawMeshO(&M_UNIT,mMul(M,mRaw(0.13,0,0,0,0,0.07,0,0.04,0,0,0.44,0)),DO(.lit=1,.tint=BO));
  drawMeshO(&M_UNIT,mMul(M,mRaw(0.11,0,0,0,0,0.07,0,0.05,0,0,0.13,0.27)),DO(.lit=1,.tint=BO));
  const double wg=sin(t*6+q->ph)*0.5;const M34 T=mMul(M,mC(2,mT(0,0.03,-0.2),mRY(wg)));drawMeshO(&M_UNIT,mMul(T,mRaw(0.06,0,0,0,0,0.04,0,0,0,0,0.36,-0.18)),DO(.lit=1,.tint=BO));
  for(int a=-1;a<=1;a+=2)for(int b=-1;b<=1;b+=2){const double st=sin(t*5+a*b+q->ph)*0.05;drawMeshO(&M_UNIT,mMul(M,mRaw(0.14,0,0,a*0.11,0,0.03,0,0.02,0,0,0.04,b*0.13+st)),DO(.lit=1,.tint=BO));}
  for(int k=0;k<3;k++)drawMeshO(&M_UNIT,mMul(M,mRaw(0.025,0,0,0.02*(k-1),0,0.025,0,0.08,0,0,0.025,0.05-k*0.12)),DO(.lit=1,.tint=SP));
}
static void kDrawPiece(const KPiece*p){
  const double u=clampd(p->t,0,1),e=u*u*(3-2*u),fi=lerp(p->pi,p->i,e),fj=lerp(p->pj,p->j,e),hop=sin(u*M_PI)*0.7;
  const double x=24+fi*1.5+0.75,z=-52+fj*1.5+0.75,y=0.08+hop;
  const double C[3]={p->side?0.2:0.94,p->side?0.2:0.92,p->side?0.23:0.86};
  const M34 M=mC(2,mT(x,y,z),mRY(p->side?M_PI:0));RT_MID=KM_MARBLE;
  part3(M,0,0.1,0,0.95,0.2,0.95,TX_FLAT,C);part3(M,0,0.3,0,0.7,0.2,0.7,TX_FLAT,C);
  const double hgt=p->kind==5?1.6:p->kind==4?1.5:p->kind==3?1.3:1.0;part3(M,0,0.4+hgt/2,0,0.42,hgt,0.42,TX_FLAT,C);
  if(p->kind==1){for(int k=0;k<4;k++){const double a=k*M_PI/2;part3(M,sin(a)*0.25,0.4+hgt+0.12,cos(a)*0.25,0.2,0.25,0.2,TX_FLAT,C);}part3(M,0,0.4+hgt,0,0.65,0.12,0.65,TX_FLAT,C);}
  else if(p->kind==2){const M34 H=mMul(M,mC(2,mT(0,1.5,0.1),mRX(-0.5)));part3(H,0,0,0.2,0.36,0.4,0.8,TX_FLAT,C);part3(H,0,0.3,-0.1,0.12,0.3,0.2,TX_FLAT,C);}
  else if(p->kind==3)drawMeshO(&M_OCTA,mMul(M,mC(2,mT(0,0.4+hgt+0.25,0),mS(0.28,0.42,0.28))),DO(.tint=C));
  else if(p->kind==4){drawMeshO(&M_ICO,mMul(M,mC(2,mT(0,0.4+hgt+0.2,0),mS(0.32,0.25,0.32))),DO(.tint=C));for(int k=0;k<5;k++){const double a=k*TAU/5;part3(M,sin(a)*0.25,0.4+hgt+0.42,cos(a)*0.25,0.08,0.2,0.08,TX_FLAT,C);}}
  else if(p->kind==5){part3(M,0,0.4+hgt+0.35,0,0.12,0.7,0.12,TX_FLAT,C);part3(M,0,0.4+hgt+0.45,0,0.45,0.12,0.12,TX_FLAT,C);}
  RT_MID=0;
}
static void kDrawStag(double t){
  const double a=kStagA,r=125,x=sin(a)*r,z=-26+cos(a)*r,y=kTerr(x,z),yaw=a+M_PI/2,k=kStagFade*(0.75+0.25*sin(t*2.3));
  const double G[3]={0.42*k,0.55*k,0.72*k},AN[3]={0.6*k,0.66*k,0.8*k};const M34 M=mC(2,mT(x,y,z),mRY(yaw));
  #define GB(M_,ox,oy,oz,sx,sy,sz,T) drawMeshO(&M_UNIT,mMul(M_,mRaw(sx,0,0,ox,0,sy,0,oy,0,0,sz,oz)),DO(.lit=1,.blend=2,.tint=T))
  GB(M,0,1.45,0,0.55,0.6,1.5,G);
  for(int a2=-1;a2<=1;a2+=2)for(int b=-1;b<=1;b+=2){const double sw=sin(t*4.2+(a2*b>0?0:M_PI))*0.45;const M34 L=mMul(M,mC(2,mT(a2*0.2,1.25,b*0.6),mRX(sw)));GB(L,0,-0.62,0,0.12,1.25,0.12,G);}
  const M34 NK=mMul(M,mC(2,mT(0,1.75,0.7),mRX(-0.6)));GB(NK,0,0.4,0,0.26,0.9,0.3,G);
  const M34 Hh=mMul(NK,mC(2,mT(0,0.9,0.1),mRX(0.9)));GB(Hh,0,0,0.18,0.24,0.26,0.55,G);
  for(int s=-1;s<=1;s+=2){const M34 A=mMul(Hh,mC(3,mT(s*0.1,0.12,-0.05),mRZ(-s*0.5),mRX(-0.3)));GB(A,0,0.45,0,0.05,0.9,0.05,AN);
    for(int tn=0;tn<3;tn++){const M34 T=mMul(A,mC(2,mT(0,0.3+tn*0.22,0),mRX(0.9)));GB(T,0,0.16,0,0.04,0.32,0.04,AN);}}
  #undef GB
}
static void kDrawBooks(double t){
  static const double BC[5][3]={{0.55,0.12,0.1},{0.12,0.25,0.5},{0.15,0.4,0.2},{0.5,0.35,0.1},{0.35,0.12,0.4}},PG[3]={0.95,0.92,0.82};
  const double cx=9.6,cy=KFY[1]+3.4,cz=0;
  for(int b=0;b<18;b++){const double th=t*0.55+b*TAU/18,r=2.3+0.5*sin(b*1.7+t*0.8),x=cx+sin(th)*r,z=cz+cos(th)*r*0.85,y=cy+0.9*sin(t*0.9+b*2.1);
    const double fl=0.35+0.45*(0.5+0.5*sin(t*7+b));const M34 M=mC(3,mT(x,y,z),mRY(th+M_PI/2),mRX(0.15*sin(t+b)));
    part3(M,0,0,0,0.04,0.05,0.3,TX_FLAT,PG);
    for(int s=-1;s<=1;s+=2){const M34 C=mMul(M,mRZ(s*fl));part3(C,s*0.13,0,0,0.26,0.02,0.32,TX_FLAT,BC[b%5]);}}
}
static void kDrawArmillary(double t){
  const double cx=9.6,cy=KFY[2]+3.0,cz=0;static const double GD[3]={1,0.78,0.3},BL[3]={0.2,0.35,0.9};
  RT_MID=KM_GILT;
  drawMeshO(&M_KRING,mC(4,mT(cx,cy,cz),mRY(t*0.35),mRX(0.4),mS(1.6,1.6,1.6)),DO(.tint=GD));
  drawMeshO(&M_KRING,mC(4,mT(cx,cy,cz),mRY(-t*0.5),mRZ(1.1),mS(1.3,1.3,1.3)),DO(.tint=GD));
  drawMeshO(&M_KRING,mC(4,mT(cx,cy,cz),mRX(t*0.7),mRY(M_PI/2),mS(1.0,1.0,1.0)),DO(.tint=GD));
  drawMeshO(&M_KRING,mC(4,mT(cx,cy,cz),mRZ(0.41),mRX(M_PI/2),mS(1.85,1.85,1.85)),DO(.tint=GD));
  drawMeshO(&M_ICO,mC(2,mT(cx,cy,cz),mS(0.34,0.34,0.34)),DO(.tint=GD));
  RT_MID=0;
  for(int k=0;k<5;k++){const double a=t*(0.9-k*0.12)+k*1.3,r=0.55+k*0.25;const double C[3]={0.4+0.12*k,0.55,1-0.1*k};drawMeshO(&M_ICO,mC(2,mT(cx+sin(a)*r,cy+0.2*sin(a*2),cz+cos(a)*r),mS(0.07,0.07,0.07)),DO(.lit=1,.tint=C));(void)BL;}
  part3(mT(cx,KFY[2],cz),0,0.6,0,0.3,1.2,0.3,TX_PLANK,NULL);
}
static void kDrawOrnithopter(double t){
  static const double WD[3]={0.62,0.42,0.24},SL[3]={0.95,0.88,0.7},SK[3]={0.9,0.7,0.55},RD[3]={0.6,0.12,0.1};
  const double ph=t*0.22,r=19,x=sin(ph)*r,z=cos(ph)*r,y=49+2*sin(t*0.5),yaw=ph+M_PI/2,fl=sin(t*3.1)*0.55;
  const M34 M=mC(3,mT(x,y,z),mRY(yaw),mRZ(0.18));
  part3(M,0,0,0,0.28,0.28,3.2,TX_PLANK,WD);part3(M,0,0.25,-2.0,1.8,0.05,1.0,TX_FLAT,SL);part3(M,0,0.55,-2.1,0.05,0.6,0.9,TX_FLAT,SL);
  for(int s=-1;s<=1;s+=2){const M34 Wg=mMul(M,mC(2,mT(s*0.15,0.1,0.2),mRZ(s*fl)));part3(Wg,s*2.3,0,0,4.6,0.04,1.7,TX_FLAT,SL);part3(Wg,s*2.3,0.04,0.8,4.6,0.08,0.08,TX_PLANK,WD);
    for(int k=1;k<4;k++)part3(Wg,s*k*1.15,0.04,0.1,0.06,0.06,1.5,TX_PLANK,WD);}
  part3(M,0,-0.35,0.3,0.3,0.4,0.6,TX_FLAT,RD);part3(M,0,0.0,0.45,0.2,0.2,0.2,TX_FLAT,SK);
}
static void kDrawKoi(double t){
  static const double KC[3][3]={{1,0.45,0.12},{0.95,0.92,0.86},{1,0.78,0.2}};
  const double X0=-73,X1=73,Z0=-81,Z1=27.5,P=2*(X1-X0)+2*(Z1-Z0);
  for(int i=0;i<18;i++){const double p=fmod(t*(1.1+0.25*hash2(i,1,1501))+i*P/18+1000*P,P);double x,z,hx,hz;
    if(p<X1-X0){x=X0+p;z=Z0;hx=1;hz=0;}else if(p<X1-X0+Z1-Z0){x=X1;z=Z0+(p-(X1-X0));hx=0;hz=1;}else if(p<2*(X1-X0)+Z1-Z0){x=X1-(p-(X1-X0)-(Z1-Z0));z=Z1;hx=-1;hz=0;}else{x=X0;z=Z1-(p-2*(X1-X0)-(Z1-Z0));hx=0;hz=-1;}
    const double off=(hash2(i,2,1501)-0.5)*14+2*sin(t*0.4+i);x+=hz*off;z-=hx*off;if(hyp2(x-CX,z-CZ)>70)continue;
    const double yaw=atan2(hx,hz)+0.25*sin(t*3+i),wg=sin(t*6+i)*0.4;const M34 M=mC(2,mT(x,-1.25-0.15*sin(t+i),z),mRY(yaw));const double*C=KC[i%3];
    drawMeshO(&M_ICO,mMul(M,mS(0.14,0.1,0.38)),DO(.lit=1,.tint=C));const M34 T=mMul(M,mC(2,mT(0,0,-0.35),mRY(wg)));drawMeshO(&M_UNIT,mMul(T,mRaw(0.01,0,0,0,0,0.16,0,0,0,0,0.22,-0.1)),DO(.lit=1,.tint=C,.two=1));}
}
static void kDrawBunnies(double t){
  static const double HG[3]={0.22,0.48,0.2};(void)t;
  for(int k=0;k<6;k++){const double*b=kBunny[k];const double hp=clampd(b[2],0,1),y=sin(hp*M_PI)*0.9;const M34 M=mC(2,mT(b[0],y,b[1]),mRY(k*1.3+hp*0.4));RT_MID=KM_LAWN;
    drawMeshO(&M_ICO,mMul(M,mC(2,mT(0,0.75,0),mS(0.75,0.65,0.9))),DO(.tint=HG));drawMeshO(&M_ICO,mMul(M,mC(2,mT(0,1.35,0.65),mS(0.42,0.4,0.42))),DO(.tint=HG));
    for(int s=-1;s<=1;s+=2)part3(M,s*0.15,1.95,0.6,0.14,0.75,0.1,TX_LEAF,HG);RT_MID=0;}
}
static void kDrawFountain(double t){
  for(int i=0;i<110;i++){const double T=3.2+1.6*hash2(i,1,1601),u=fmod(t/T+hash2(i,2,1601),1),a=hash2(i,3,1601)*TAU+u*1.2,r=0.6+3.2*hash2(i,4,1601)*(1-u*0.5);
    const double x=sin(a)*r,z=62+cos(a)*r,y=0.2+u*9.5,f=(1-u)*(u<0.1?u*10:1);cMat(TX_FLAT,150*f,200*f,255*f,1,2,1);kDot(x,y,z,0.06);}
}
static void kDrawWisps(double t){
  for(int i=0;i<14;i++){const double a=t*0.3+i*0.45,x=sin(a+i)*(3+i*0.4),z=KGZ+cos(a*1.3)*(2.5+i*0.3)+(i&1?3:-3),y=0.8+1.4*(0.5+0.5*sin(t*1.1+i*2.3));
    const double f=0.6+0.4*sin(t*5+i);cMat(TX_FLAT,170*f,255*f,140*f,1,2,1);kDot(x,y,z,0.07);}
}
/* ---- where you are ---- */
/* ---- the side galleries' upper floors ------------------------------------------------------------------------
 *  Both arcaded side wings get a real first floor, reached by a stair along their south end wall.
 *  East: a museum and workshop of technical marvels (Maudslay's bench micrometer, gauge blocks, a difference engine
 *  fragment, an Antikythera reconstruction in progress, a flyball governor, a granite surface plate with three cast
 *  iron plates being scraped flat, an engine lathe, bench vises, a Bridgeport knee mill, a Stirling engine).
 *  West: rooms of records, a wall of modular synthesizer that Richard D James plays (melodic microtuned acid, in
 *  17 notes to the octave, made up as it goes), and a tape room. */
#define GUF 5.6    /* upper floor level */
#define GWH 10.5   /* eaves */
static Col3 K_IRON,K_GRAN,K_STEEL,K_PAINT,K_PAINT2,K_PANEL,K_BRASS,K_BLK,K_OAK,K_CREAM;
static Mesh M_KCYL,M_KGEAR;static int kGalMeshes=0;
static void kWorkCols(void){
  K_IRON=kc(TX_FLAT,74,76,80);K_GRAN=kc(TX_FLAT,36,36,40);K_STEEL=kc(TX_FLAT,178,182,188);K_PAINT=kc(TX_FLAT,112,124,118);K_PAINT2=kc(TX_FLAT,58,82,124);
  K_PANEL=kc(TX_FLAT,196,198,202);K_BRASS=kc(TX_FLAT,198,156,74);K_BLK=kc(TX_FLAT,26,26,28);K_OAK=kc(TX_FLAT,150,104,62);K_CREAM=kc(TX_FLAT,226,218,196);
}
/* horizontal cylinder along x (axis 0) or z (axis 2) from a0 to a1, centred on (b,y): b is z for axis x, x for axis z */
static void kHCyl(MB*mb,int axis,double a0,double a1,double b,double y,double r,int seg,Col3 col,int mat){
  const int st=mb->n;mbMat=mat;mbCyl(mb,0,0,0,a1-a0,r,r,seg,TX_FLAT,col,1);mbMat=0;
  mbXf(mb,st,axis==0?mC(2,mT(a0,y,b),mRZ(-M_PI/2)):mC(2,mT(b,y,a0),mRX(M_PI/2)));}
static void kWorkMeshes(void){
  if(kGalMeshes)return;
  kGalMeshes=1;MB mb;const Col3 W1=CL(1,1,1);
  mbInit(&mb,32);mbCyl(&mb,0,0,0,1,1,1,12,TX_FLAT,W1,1);M_KCYL=mbMesh(&mb);
  /* a gear, radius 1 at the tips, 0..1 thick along y, 24 teeth */
  mbInit(&mb,32);{const int T=24,NP=T*4;V3 P[96];for(int i=0;i<NP;i++){const double a=i*TAU/NP,r=(i%4==1||i%4==2)?1.0:0.86;P[i]=V(sin(a)*r,0,cos(a)*r);}
    const V3 up=V(0,1,0),dn=V(0,-1,0);
    for(int i=0;i<NP;i++){const V3 a=P[i],b=P[(i+1)%NP];const V3 a1=V(a.v[0],1,a.v[2]),b1=V(b.v[0],1,b.v[2]);
      mbTri(&mb,V(0,1,0),a1,b1,TX_FLAT,W1,0,0,&up,NULL);mbTri(&mb,V(0,0,0),a,b,TX_FLAT,W1,0,0,&dn,NULL);
      const double mx=(a.v[0]+b.v[0])/2,mz=(a.v[2]+b.v[2])/2;mbQuadN(&mb,a,b,b1,a1,TX_FLAT,W1,V(mx,0,mz),0);}}
  M_KGEAR=mbMesh(&mb);
}
static const M34 KI={{1,0,0,0,0,1,0,0,0,0,1,0}};
static void kBoxD(double x0,double y0,double z0,double x1,double y1,double z1,const double*c){part3(KI,(x0+x1)/2,(y0+y1)/2,(z0+z1)/2,fabs(x1-x0),fabs(y1-y0),fabs(z1-z0),TX_FLAT,c);}
/* a cylinder from a to b of radius r, turned by ang about its axis */
static void kCylP(double ax,double ay,double az,double bx,double by,double bz,double r,double ang,const double*c,int lit){
  double u[3]={bx-ax,by-ay,bz-az};const double l=hyp3(u[0],u[1],u[2]);if(l<1e-9)return;for(int i=0;i<3;i++)u[i]/=l;
  double t[3]={0,0,0};if(fabs(u[1])<0.9)t[1]=1;else t[0]=1;
  double a[3]={t[1]*u[2]-t[2]*u[1],t[2]*u[0]-t[0]*u[2],t[0]*u[1]-t[1]*u[0]};const double al=hyp3(a[0],a[1],a[2]);for(int i=0;i<3;i++)a[i]/=al;
  double b[3]={a[1]*u[2]-a[2]*u[1],a[2]*u[0]-a[0]*u[2],a[0]*u[1]-a[1]*u[0]};
  const double cs=cos(ang),sn=sin(ang);double A[3],B[3];for(int i=0;i<3;i++){A[i]=a[i]*cs+b[i]*sn;B[i]=-a[i]*sn+b[i]*cs;}
  drawMeshO(&M_KCYL,mRaw(A[0]*r,u[0]*l,B[0]*r,ax,A[1]*r,u[1]*l,B[1]*r,ay,A[2]*r,u[2]*l,B[2]*r,az),DO(.texp1=TX_FLAT+1,.lit=lit,.tint=c));}
/* a gear centred at p, axis along unit (ax,ay,az) through its centre, radius r, thickness th, turned by ang */
static void kGearD(double px,double py,double pz,int axis,double r,double th,double ang,const double*c){
  M34 R=axis==0?mRZ(-M_PI/2):axis==2?mRX(M_PI/2):mT(0,0,0);
  drawMeshO(&M_KGEAR,mC(4,mT(px,py,pz),R,mRY(ang),mC(2,mT(0,-th/2,0),mS(r,th,r))),DO(.texp1=TX_FLAT+1,.tint=c));}

/* the wing itself */
static void kGalleryWing(int sd){
  MB mb;mbInit(&mb,32);
  const double xc=sd*53.0,xm=sd*62.0,x0=fmin(xc,xm),x1=fmax(xc,xm),z0=-62,z1=6,th=1.0,L=z1-z0;
  for(double s=0;s<=L+0.01;s+=4.5){const double pz=z0+s;kBox(&mb,xc-0.45,0,pz-0.45,xc+0.45,4.6,pz+0.45,TX_CONC,K_TUF,KM_CARVE,1);}
  KOp up[16],lo[16];int nu=0,nl=0;const double door=sd>0?-30:NAN;
  for(double s=3;s<L-2.5&&nl<14;s+=5.5){
    const int dr=!isnan(door)&&fabs(door-z0-s)<2.8;lo[nl++]=dr?(KOp){s-1.2,s+1.2,0,3.6,0}:(KOp){s-0.75,s+0.75,1.0,4.4,1};
    if(z0+s<0.5)up[nu++]=(KOp){s-0.75,s+0.75,GUF+1.0,GUF+3.8,1};}
  kWall(&mb,xc,z0,xc,z1,th,4.6,GWH,up,nu,KM_TUF);
  kWall(&mb,xm,z0,xm,z1,th,-1.7,GUF,lo,nl,KM_TUF);kWall(&mb,xm,z0,xm,z1,th,GUF,GWH,up,nu,KM_TUF);
  kWall(&mb,x0,z0,x1,z0,th,0,GWH,NULL,0,KM_TUF);kWall(&mb,x0,z1,x1,z1,th,0,GWH,NULL,0,KM_TUF);
  kAdd(&mb);mbInit(&mb,32);
  #define SX(a) (sd*(a))
  #define KBX(xa,y0,za,xb,y1,zb,...) kBox(&mb,fmin(SX(xa),SX(xb)),y0,za,fmax(SX(xa),SX(xb)),y1,zb,__VA_ARGS__)
  /* the stair: 22 steps along the south end wall, climbing toward the courtyard */
  const double sx0=60.2,run=0.28,sz0=-61.5,sz1=-59.8;const int NS=22;const double hx0=sx0-NS*run,hx1=sx0;
  for(int i=0;i<NS;i++)KBX(sx0-i*run,0,sz0,sx0-(i+1)*run,(i+1)*GUF/NS,sz1,TX_CONC,K_TUFD,KM_TUF,1);
  /* the floor, with the stairwell left open */
  KBX(53.5,5.2,sz0,hx0,GUF,sz1,TX_PLANK,K_WOOD,KM_PARQ,1);KBX(hx1,5.2,sz0,61.5,GUF,sz1,TX_PLANK,K_WOOD,KM_PARQ,1);
  KBX(53.5,5.2,sz1,61.5,GUF,5.5,TX_PLANK,K_WOOD,KM_PARQ,1);
  /* balustrade round the stairwell, open where the stair arrives */
  KBX(hx0+1.4,GUF,sz1,hx1+0.14,GUF+1.0,sz1+0.14,TX_CONC,K_TUF,KM_CARVE,1);KBX(hx1,GUF,sz0,hx1+0.14,GUF+1.0,sz1,TX_CONC,K_TUF,KM_CARVE,1);
  /* beams under the floor and over the rooms, the ceiling */
  for(double z=-58.4;z<5;z+=1.6){KBX(53.5,4.9,z-0.12,61.5,5.2,z+0.12,TX_PLANK,K_DARKW,KM_PARQ,0);KBX(53.5,GWH-0.8,z-0.12,61.5,GWH-0.5,z+0.12,TX_PLANK,K_DARKW,KM_PARQ,0);}
  KBX(53.5,GWH-0.5,-61.5,61.5,GWH,5.5,TX_PLANK,K_WOOD,KM_PARQ,0);
  /* the rooms: cross walls with doors down the middle */
  const double cw[4]={sd>0?-46:-44,sd>0?-28:-16,sd>0?-12:NAN,2};
  for(int k=0;k<4;k++){const double z=cw[k];if(isnan(z))continue;const KOp d={3.1,4.9,GUF,GUF+2.6,0};kWall(&mb,SX(53.5),z,SX(61.5),z,0.3,GUF,GWH-0.5,&d,k<3,KM_TUF);}
  kBox(&mb,x0-0.3,GWH-0.1,z0-0.3,x1+0.3,GWH+0.35,z1+0.3,TX_CONC,K_TUF,KM_CARVE,0);
  kRoof(&mb,x0-0.2,z0-0.2,x1+0.2,z1+0.2,GWH+0.35,(x1-x0)*0.42,0);
  for(double s=4;s<L-3;s+=7)for(int e=-1;e<=1;e+=2)kDormer(&mb,e<0?x0:x1,z0+s,GWH+0.35,e,0);
  for(double s=9;s<L-5;s+=13)kChimney(&mb,(x0+x1)/2,z0+s,GWH+1,4.5,1.0,1.4);
  kAdd(&mb);
  #undef KBX
  #undef SX
}

/* ---- east: the museum and the workshop ---- */
#define KF GUF
static const double KLX=60.0,KLY=GUF+1.2;          /* lathe spindle axis (along z), headstock at +z */
static const double KMX=58.865,KMZ=-5.0;           /* Bridgeport spindle */
static void kPlinth(MB*mb,double x,double z,double hx,double hz,double h){kBox(mb,x-hx,KF,z-hz,x+hx,KF+h,z+hz,TX_FLAT,K_OAK,KM_PARQ,1);kBox(mb,x-hx-0.03,KF+h-0.03,z-hz-0.03,x+hx+0.03,KF+h,z+hz+0.03,TX_FLAT,K_OAK,KM_PARQ,0);}
static void kPlaque(MB*mb,double x,double z,int alongZ,double h){kOBox(mb,x,z,0.16,0.012,alongZ?M_PI/2:0,KF+h-0.3,KF+h-0.12,TX_FLAT,K_BRASS,KM_GILT,0);}  /* on the front of a plinth h tall */
static void kBench(MB*mb,double x0,double z0,double x1,double z1,double h){
  kBox(mb,x0,KF+h-0.06,z0,x1,KF+h,z1,TX_FLAT,K_OAK,KM_PARQ,1);
  for(int i=0;i<4;i++){const double x=(i&1)?x1-0.08:x0+0.08,z=(i&2)?z1-0.08:z0+0.08;kBox(mb,x-0.04,KF,z-0.04,x+0.04,KF+h-0.06,z+0.04,TX_FLAT,K_OAK,KM_PARQ,0);}
  kBox(mb,x0+0.05,KF+0.18,z0+0.05,x1-0.05,KF+0.21,z1-0.05,TX_FLAT,K_OAK,KM_PARQ,0);}
static void kMarvels(void){
  kWorkCols();kWorkMeshes();
  MB mb;mbInit(&mb,32);
  /* MUSEUM: Maudslay's bench micrometer */
  kPlinth(&mb,60.3,-56,0.45,1.0,0.9);kPlaque(&mb,59.84,-56,1,0.9);
  kBox(&mb,60.15,KF+0.9,-56.6,60.45,KF+0.97,-55.4,TX_FLAT,K_IRON,KM_IRON,0);
  kBox(&mb,60.2,KF+0.97,-56.55,60.4,KF+1.12,-56.45,TX_FLAT,K_IRON,KM_IRON,0);kBox(&mb,60.2,KF+0.97,-55.75,60.4,KF+1.12,-55.65,TX_FLAT,K_IRON,KM_IRON,0);
  kHCyl(&mb,2,-56.5,-55.3,60.3,KF+1.06,0.012,8,K_STEEL,KM_STEEL);kHCyl(&mb,2,-56.6,-56.45,60.3,KF+1.06,0.02,8,K_STEEL,KM_STEEL);
  /* gauge blocks in their case, and a wrung stack */
  kPlinth(&mb,60.3,-51,0.45,0.9,0.9);kPlaque(&mb,59.84,-51,1,0.9);
  kBox(&mb,60.0,KF+0.9,-51.6,60.6,KF+0.95,-50.4,TX_FLAT,K_OAK,KM_PARQ,0);kBox(&mb,60.58,KF+0.95,-51.6,60.62,KF+1.25,-50.4,TX_FLAT,K_OAK,KM_PARQ,0);
  kBox(&mb,60.02,KF+0.95,-51.58,60.56,KF+0.96,-50.42,TX_FLAT,kc(TX_FLAT,110,30,40),0,0);
  for(int r=0;r<5;r++)for(int i=0;i<16;i++){const double z=-51.5+i*0.066,x=60.07+r*0.1,h=0.004+0.003*(i%5)+0.012*(r==4?i/16.0:0);
    kBox(&mb,x,KF+0.96,z,x+0.035,KF+0.96+0.009+h,z+0.009+0.025*(r>=3?i/16.0:0.2),TX_FLAT,K_STEEL,KM_STEEL,0);}
  for(int k=0;k<6;k++)kBox(&mb,60.08,KF+0.9+k*0.02,-50.25-0.005*k,60.115,KF+0.92+k*0.02,-50.24-0.005*k+0.009,TX_FLAT,K_STEEL,KM_STEEL,0);
  /* a fragment of the Difference Engine: brass plates, three columns of figure wheels */
  kPlinth(&mb,54.5,-50.5,0.5,0.9,0.75);kPlaque(&mb,55.01,-50.5,1,0.75);
  kBox(&mb,54.1,KF+0.75,-51.2,54.9,KF+0.79,-49.8,TX_FLAT,K_BRASS,KM_GILT,0);kBox(&mb,54.1,KF+1.55,-51.2,54.9,KF+1.59,-49.8,TX_FLAT,K_BRASS,KM_GILT,0);
  for(int c=0;c<3;c++){const double z=-50.95+c*0.45;kCyl(&mb,54.5,z,KF+0.79,KF+1.55,0.012,0.012,8,TX_FLAT,K_STEEL,KM_STEEL,0);
    for(int k=0;k<6;k++)kCyl(&mb,54.5,z,KF+0.86+k*0.11,KF+0.9+k*0.11,0.11,0.11,16,TX_FLAT,K_BRASS,KM_GILT,1);}
  for(int k=0;k<4;k++){const double x=k&1?54.85:54.15,z=k&2?-49.85:-51.15;kCyl(&mb,x,z,KF+0.79,KF+1.55,0.02,0.02,8,TX_FLAT,K_BRASS,KM_GILT,0);}
  /* the Antikythera bench: the case taking shape, parts laid out, a lamp */
  kBench(&mb,53.75,-48.7,55.55,-47.4,0.85);kPlaque(&mb,54.65,-48.71,0,0.85);
  kBox(&mb,54.48,KF+0.85,-48.05,54.82,KF+0.86,-47.85,TX_FLAT,K_OAK,KM_PARQ,0);
  kBox(&mb,54.48,KF+0.86,-47.87,54.82,KF+1.04,-47.85,TX_FLAT,K_OAK,KM_PARQ,0);
  for(int i=0;i<7;i++){const double x=53.95+i*0.08,z=-48.45+0.05*(i&1);kCyl(&mb,x,z,KF+0.85,KF+0.856,0.015+0.008*(i%3),0.015+0.008*(i%3),12,TX_FLAT,K_BRASS,KM_GILT,1);}
  kCyl(&mb,55.35,-47.6,KF+0.85,KF+1.3,0.012,0.012,6,TX_FLAT,K_BLK,0,0);kCyl(&mb,55.25,-47.75,KF+1.26,KF+1.32,0.08,0.05,10,TX_FLAT,K_BLK,0,0);
  /* the model engine with its flyball governor */
  kPlinth(&mb,57.5,-56,0.5,0.5,0.6);kPlaque(&mb,57.5,-56.51,0,0.6);
  kBox(&mb,57.15,KF+0.6,-56.25,57.85,KF+0.64,-55.75,TX_FLAT,K_IRON,KM_IRON,0);kHCyl(&mb,0,57.2,57.48,-56.1,KF+0.72,0.06,12,K_PAINT2,0);
  kCyl(&mb,57.7,-55.9,KF+0.64,KF+0.95,0.01,0.01,6,TX_FLAT,K_BRASS,KM_GILT,0);
  kAdd(&mb);mbInit(&mb,32);
  /* METROLOGY: the granite surface plate on its stand */
  kBox(&mb,56.9,KF+0.65,-37.9,58.1,KF+0.9,-36.1,TX_FLAT,K_GRAN,KM_GRANITE,1);
  kBox(&mb,57.0,KF+0.55,-37.8,58.0,KF+0.65,-36.2,TX_FLAT,K_PAINT2,KM_PAINT,0);
  for(int k=0;k<4;k++){const double x=k&1?57.9:57.1,z=k&2?-36.3:-37.7;kBox(&mb,x-0.04,KF,z-0.04,x+0.04,KF+0.55,z+0.04,TX_FLAT,K_PAINT2,KM_PAINT,0);}
  kBox(&mb,57.05,KF+0.15,-37.75,57.95,KF+0.19,-36.25,TX_FLAT,K_PAINT2,KM_PAINT,0);
  /* the scraping bench: blue, scrapers, a surface gauge */
  kBench(&mb,60.5,-44,61.4,-38.5,0.88);
  kCyl(&mb,60.9,-43.3,KF+0.88,KF+0.94,0.04,0.04,12,TX_FLAT,kc(TX_FLAT,30,50,150),0,1);
  for(int i=0;i<3;i++)kBox(&mb,60.7+i*0.15,KF+0.88,-42.6,60.72+i*0.15,KF+0.9,-42.2+0.05*i,TX_FLAT,K_STEEL,KM_STEEL,0);
  kBox(&mb,60.8,KF+0.88,-40.3,61.0,KF+0.9,-40.1,TX_FLAT,K_IRON,KM_IRON,0);kCyl(&mb,60.9,-40.2,KF+0.9,KF+1.2,0.008,0.008,6,TX_FLAT,K_STEEL,KM_STEEL,0);
  kBox(&mb,60.6,KF+0.88,-39.4,61.3,KF+0.93,-38.8,TX_FLAT,K_IRON,KM_IRON,0);
  kAdd(&mb);mbInit(&mb,32);
  /* LATHE ROOM: an engine lathe, headstock to your left as you face it */
  kBox(&mb,59.6,KF,-19.3,60.5,KF+0.85,-18.2,TX_FLAT,K_PAINT,KM_PAINT,1);kBox(&mb,59.6,KF,-21.5,60.5,KF+0.85,-20.5,TX_FLAT,K_PAINT,KM_PAINT,1);
  kBox(&mb,59.45,KF+0.85,-21.6,60.65,KF+0.9,-18.1,TX_FLAT,K_IRON,KM_IRON,1);
  kBox(&mb,59.75,KF+0.9,-21.5,60.25,KF+1.0,-18.3,TX_FLAT,K_PAINT,KM_PAINT,0);
  kBox(&mb,59.77,KF+1.0,-21.5,59.82,KF+1.015,-19.4,TX_FLAT,K_STEEL,KM_STEEL,0);kBox(&mb,60.18,KF+1.0,-21.5,60.23,KF+1.015,-19.4,TX_FLAT,K_STEEL,KM_STEEL,0);
  kBox(&mb,59.6,KF+1.0,-19.4,60.4,KF+1.45,-18.3,TX_FLAT,K_PAINT,KM_PAINT,1);kBox(&mb,59.6,KF+0.9,-18.3,60.45,KF+1.5,-18.1,TX_FLAT,K_PAINT,KM_PAINT,0);
  kHCyl(&mb,2,-19.48,-19.4,KLX,KLY,0.05,12,K_PAINT,0);
  for(int i=0;i<3;i++)kHCyl(&mb,0,59.55,59.6,-18.9+i*0.18,KF+1.3-i*0.07,0.03,8,K_BLK,0);
  kHCyl(&mb,2,-21.4,-19.4,59.62,KF+0.93,0.009,8,K_STEEL,KM_STEEL);kHCyl(&mb,2,-21.4,-19.4,59.62,KF+0.88,0.007,8,K_STEEL,KM_STEEL);
  kBox(&mb,59.8,KF+1.0,-20.95,60.2,KF+1.27,-20.45,TX_FLAT,K_PAINT,KM_PAINT,0);kHCyl(&mb,2,-20.45,-20.2,KLX,KLY,0.03,10,K_PAINT,0);
  kHCyl(&mb,2,-20.2,-20.08,KLX,KLY,0.012,8,K_STEEL,KM_STEEL);kHCyl(&mb,2,-21.1,-20.95,KLX,KLY,0.05,10,K_STEEL,KM_STEEL);
  kPlaque(&mb,59.59,-20.0,1,0.85);
  /* the vise bench */
  kBench(&mb,53.6,-26,54.5,-19.5,0.86);
  for(int k=0;k<2;k++){const double z=k?-21.0:-24.5;kBox(&mb,54.0,KF+0.86,z-0.09,54.42,KF+0.92,z+0.09,TX_FLAT,K_PAINT2,KM_PAINT,0);
    kBox(&mb,54.0,KF+0.92,z-0.1,54.1,KF+1.06,z+0.1,TX_FLAT,K_PAINT2,KM_PAINT,0);kBox(&mb,54.1,KF+0.98,z-0.1,54.11,KF+1.06,z+0.1,TX_FLAT,K_STEEL,KM_STEEL,0);}
  kAdd(&mb);mbInit(&mb,32);
  /* MILL ROOM: a Bridgeport knee mill, the operator facing east */
  kBox(&mb,58.9,KF,KMZ-0.5,60.2,KF+0.12,KMZ+0.5,TX_FLAT,K_PAINT,KM_PAINT,1);
  kBox(&mb,59.35,KF+0.12,KMZ-0.3,60.0,KF+1.55,KMZ+0.3,TX_FLAT,K_PAINT,KM_PAINT,1);
  kBox(&mb,58.6,KF+0.5,KMZ-0.3,59.35,KF+0.95,KMZ+0.3,TX_FLAT,K_PAINT,KM_PAINT,1);
  kCyl(&mb,58.95,KMZ,KF+0.12,KF+0.5,0.04,0.04,8,TX_FLAT,K_STEEL,KM_STEEL,0);
  kBox(&mb,58.62,KF+0.95,KMZ-0.2,59.32,KF+1.04,KMZ+0.2,TX_FLAT,K_PAINT,KM_PAINT,0);
  kCyl(&mb,59.67,KMZ,KF+1.55,KF+1.65,0.3,0.3,16,TX_FLAT,K_PAINT,KM_PAINT,1);
  kBox(&mb,58.72,KF+1.65,KMZ-0.17,59.95,KF+1.86,KMZ+0.17,TX_FLAT,K_PAINT,KM_PAINT,0);
  kBox(&mb,58.7,KF+1.42,KMZ-0.15,59.05,KF+1.7,KMZ+0.15,TX_FLAT,K_PAINT,KM_PAINT,0);
  kCyl(&mb,58.92,KMZ,KF+1.86,KF+2.16,0.12,0.12,14,TX_FLAT,K_PAINT,KM_PAINT,1);kCyl(&mb,58.92,KMZ,KF+2.16,KF+2.22,0.07,0.04,10,TX_FLAT,K_PAINT,KM_PAINT,1);
  kCyl(&mb,KMX,KMZ,KF+1.33,KF+1.42,0.04,0.04,12,TX_FLAT,K_STEEL,KM_STEEL,1);
  kBox(&mb,58.55,KF+0.68,KMZ-0.06,58.6,KF+0.78,KMZ+0.06,TX_FLAT,K_STEEL,KM_STEEL,0);
  for(int i=0;i<3;i++){const double a=i*TAU/3;kBox(&mb,58.68,KF+1.5+sin(a)*0.09-0.008,KMZ+0.16+cos(a)*0.09-0.008,58.7,KF+1.5+sin(a)*0.09+0.008,KMZ+0.16+cos(a)*0.09+0.008,TX_FLAT,K_BLK,0,0);}
  kPlaque(&mb,58.59,-5.0,1,0.92);
  /* a cabinet of tooling, and the Stirling engine bench */
  kBox(&mb,60.7,KF,-9.5,61.4,KF+1.1,-8.2,TX_FLAT,K_PAINT2,KM_PAINT,1);
  for(int i=0;i<4;i++)kBox(&mb,60.69,KF+0.12+i*0.25,-9.45,60.7,KF+0.3+i*0.25,-8.25,TX_FLAT,K_STEEL,KM_STEEL,0);
  kBench(&mb,53.6,-8.5,54.5,-4.5,0.86);
  kBox(&mb,53.85,KF+0.86,-6.85,54.2,KF+0.88,-6.25,TX_FLAT,K_BRASS,KM_GILT,0);kCyl(&mb,54.02,-6.7,KF+0.88,KF+1.0,0.035,0.035,12,TX_FLAT,K_STEEL,KM_STEEL,1);
  kCyl(&mb,54.02,-6.4,KF+0.88,KF+0.98,0.02,0.02,10,TX_FLAT,K_BRASS,KM_GILT,1);kBox(&mb,53.94,KF+0.88,-6.25,53.98,KF+1.12,-6.21,TX_FLAT,K_BRASS,KM_GILT,0);
  for(int i=0;i<5;i++)kCyl(&mb,54.25,-5.2+i*0.1,KF+0.86,KF+0.87,0.01+0.004*i,0.01+0.004*i,8,TX_FLAT,K_BRASS,KM_GILT,1);
  kAdd(&mb);
}
/* ---- west: records, the modular studio, the tape room ---- */
#define KNLED 90
static double kLed[KNLED][4];static int nKLed=0;      /* x y z colour */
static const double KRX=-60.55,KRZ=-34.25;           /* where Richard stands, facing the modular */
static void kSynthRooms(void){
  kWorkCols();kWorkMeshes();
  MB mb;mbInit(&mb,32);
  /* RECORD ROOM: low cabinets of records under the windows, tall shelves on the north wall */
  kBox(&mb,-61.5,KF,-58.0,-61.0,KF+0.9,-45.0,TX_FLAT,K_OAK,KM_PARQ,1);
  for(int sh=0;sh<2;sh++){const double x=-61.5,y0=KF+0.06+sh*0.43;double z=-57.9;int i=0;
    while(z<-45.1){const double w=0.03+0.12*hash2(i,sh,2101),e=fmin(z+w,-45.1);const double h=0.31+0.02*hash2(i,sh,2102),t=hash2(i,sh,2103);
      const Col3 c=kc(TX_FLAT,60+180*hash2(i,sh,2104),50+170*hash2(i,sh,2105)*t,50+190*hash2(i,sh,2106)*(1-t));
      kBox(&mb,x+0.05,y0,z,-60.98,y0+h,e,TX_FLAT,c,0,0);z=e+0.002;i++;}
    kBox(&mb,-61.5,KF+0.42+sh*0.43,-58.0,-60.97,KF+0.45+sh*0.43,-45.0,TX_FLAT,K_OAK,KM_PARQ,0);}
  for(int side=0;side<2;side++){const double xa=side?-56.4:-61.4,xb=side?-53.6:-58.6;
    kBox(&mb,xa,KF,-44.6,xb,KF+2.3,-44.15,TX_FLAT,K_OAK,KM_PARQ,1);
    for(int sh=0;sh<5;sh++){const double y0=KF+0.08+sh*0.44;double x=xa+0.04;int i=side*1000+sh*100;
      while(x<xb-0.06){const double w=0.03+0.1*hash2(i,7,2111),e=fmin(x+w,xb-0.04),h=0.31+0.03*hash2(i,7,2112);
        const Col3 c=kc(TX_FLAT,40+200*hash2(i,7,2113),40+200*hash2(i,7,2114),40+200*hash2(i,7,2115));
        kBox(&mb,x,y0,-44.62,e,y0+h,-44.6+0.32,TX_FLAT,c,0,0);x=e+0.002;i++;}}}
  /* the turntable console, a rug, two armchairs */
  kBox(&mb,-58.1,KF,-52.4,-56.9,KF+0.72,-51.6,TX_FLAT,K_OAK,KM_PARQ,1);
  kBox(&mb,-57.75,KF+0.72,-52.25,-57.25,KF+0.8,-51.85,TX_FLAT,K_BLK,0,0);
  kBox(&mb,-59.5,KF,-56.0,-55.5,KF+0.012,-48.0,TX_FLAT,kc(TX_FLAT,120,40,36),KM_WEAVE,0);
  for(int k=0;k<2;k++){const double x=k?-56.2:-58.8,z=-55.0;kBox(&mb,x-0.45,KF,z-0.45,x+0.45,KF+0.42,z+0.45,TX_FLAT,kc(TX_FLAT,70,90,60),KM_WEAVE,1);
    kBox(&mb,x-0.45,KF+0.42,z-0.45,x+0.45,KF+1.0,z-0.3,TX_FLAT,kc(TX_FLAT,70,90,60),KM_WEAVE,0);
    for(int s=-1;s<=1;s+=2)kBox(&mb,x+s*0.45-0.08,KF+0.42,z-0.45,x+s*0.45+0.08,KF+0.62,z+0.45,TX_FLAT,kc(TX_FLAT,70,90,60),KM_WEAVE,0);}
  for(int k=0;k<2;k++){const double z=k?-51.0:-53.0;kBox(&mb,-59.6,KF,z-0.15,-59.3,KF+0.85,z+0.15,TX_FLAT,K_BLK,0,1);kCyl(&mb,-59.29,z,KF+0.55,KF+0.56,0.09,0.09,12,TX_FLAT,kc(TX_FLAT,60,60,64),0,0);}
  /* crates of records on the floor */
  for(int k=0;k<3;k++){const double x=-54.0,z=-50.0+k*0.45;kBox(&mb,x-0.2,KF,z-0.18,x+0.2,KF+0.3,z+0.18,TX_FLAT,kc(TX_FLAT,40+k*70,120,160-k*40),0,1);}
  kAdd(&mb);mbInit(&mb,32);
  kCylCol(KRX,KRZ,0.32,KF,KF+1.8);
  /* STUDIO: the modular wall, between two windows, its rows of modules facing the room */
  const double mz0=-36.2,mz1=-32.3,fx=-61.08;
  kBox(&mb,-61.5,KF,mz0-0.05,-61.1,KF+2.85,mz1+0.05,TX_FLAT,K_OAK,KM_PARQ,1);
  nKLed=0;
  for(int row=0;row<4;row++){const double y0=KF+0.8+row*0.5,y1=y0+0.44;double z=mz0;int i=row*100;
    kBox(&mb,fx-0.02,y0-0.03,mz0,fx+0.005,y0,mz1,TX_FLAT,K_BLK,0,0);
    while(z<mz1-0.05){static const double WS[5]={0.08,0.12,0.16,0.2,0.32};const double w=WS[(int)(hash2(i,1,2201)*5)];const double e=fmin(z+w,mz1);
      const int dark=hash2(i,2,2202)<0.3;mbMat=KM_PANEL;
      mbQuadN(&mb,V(fx,y0,z),V(fx,y0,e),V(fx,y1,e),V(fx,y1,z),TX_FLAT,dark?K_BLK:K_PANEL,V(1,0,0),0);mbMat=0;
      const int nk=(int)((e-z)/0.06);
      for(int k=0;k<nk;k++){const double kz=z+(k+0.5)*(e-z)/nk;
        for(int r=0;r<3;r++){const double ky=y1-0.08-r*0.12;const double sz=r==0?0.022:0.015;
          if(hash2(i*7+k,r,2203)<0.75){const int st=mb.n;mbCyl(&mb,0,0,0,0.025,sz,sz*0.85,8,TX_FLAT,hash2(i,k,2204)<0.5?K_BLK:K_CREAM,1);mbXf(&mb,st,mC(2,mT(fx,ky,kz),mRZ(-M_PI/2)));}
          else kBox(&mb,fx,ky-0.008,kz-0.008,fx+0.012,ky+0.008,kz+0.008,TX_FLAT,K_STEEL,KM_STEEL,0);}
        const double jy=y0+0.06;kBox(&mb,fx,jy-0.007,kz-0.007,fx+0.01,jy+0.007,kz+0.007,TX_FLAT,K_BLK,0,0);
        if(nKLed<KNLED&&hash2(i,k,2205)<0.55){double*l=kLed[nKLed++];l[0]=fx+0.008;l[1]=y1-0.035;l[2]=kz;l[3]=floor(hash2(i,k,2206)*4);}}
      z=e+0.002;i++;}}
  /* patch cables hanging between the rows */
  for(int c=0;c<26;c++){const double za=mz0+0.1+3.7*hash2(c,1,2211),zb=fmin(mz1-0.05,fmax(mz0+0.05,za+(hash2(c,2,2212)-0.5)*1.2));
    const int ra=(int)(hash2(c,3,2213)*4),rb=(int)(hash2(c,4,2214)*4);const double ya=KF+0.86+ra*0.5,yb=KF+0.86+rb*0.5,sag=0.12+0.25*hash2(c,5,2215);
    static const double CC[6][3]={{230,60,50},{250,200,40},{60,170,240},{240,240,240},{40,40,40},{240,110,200}};const double*cc=CC[c%6];const Col3 col=kc(TX_FLAT,cc[0],cc[1],cc[2]);
    for(int s=0;s<10;s++){const double t0=s/10.0,t1=(s+1)/10.0;
      const double y0=ya+(yb-ya)*t0-sag*4*t0*(1-t0),y1=ya+(yb-ya)*t1-sag*4*t1*(1-t1),z0=za+(zb-za)*t0,z1=za+(zb-za)*t1,x0=fx+0.03+0.05*sin(t0*M_PI),x1=fx+0.03+0.05*sin(t1*M_PI),w=0.004;
      mbQuadN(&mb,V(x0,y0-w,z0),V(x1,y1-w,z1),V(x1,y1+w,z1),V(x0,y0+w,z0),TX_FLAT,col,V(1,0,0),1);}}
  /* the desk with the microtonal keyboard and a mixer, the monitors, a sofa, a rug */
  kBox(&mb,-59.6,KF,-36.4,-56.6,KF+0.01,-31.9,TX_FLAT,kc(TX_FLAT,40,56,96),KM_WEAVE,0);
  kBench(&mb,-59.4,-37.8,-58.5,-36.5,0.78);
  kBox(&mb,-59.3,KF+0.78,-37.65,-58.6,KF+0.83,-36.65,TX_FLAT,K_BLK,0,0);
  for(int r=0;r<5;r++)for(int k=0;k<12;k++){const double x=-59.25+r*0.13,z=-37.6+k*0.08+(r&1)*0.04;kCyl(&mb,x,z,KF+0.83,KF+0.845,0.03,0.03,6,TX_FLAT,(k*3+r*2)%17<5?K_BLK:K_CREAM,0,1);}
  kBench(&mb,-59.4,-32.0,-58.5,-30.9,0.78);kBox(&mb,-59.3,KF+0.78,-31.9,-58.6,KF+0.84,-31.0,TX_FLAT,kc(TX_FLAT,70,70,74),0,0);
  for(int k=0;k<2;k++){const double z=k?-30.6:-38.2;kCyl(&mb,-58.4,z,KF,KF+1.0,0.03,0.03,6,TX_FLAT,K_BLK,0,0);kBox(&mb,-58.55,KF+1.0,z-0.13,-58.25,KF+1.42,z+0.13,TX_FLAT,K_BLK,0,1);
    kHCyl(&mb,0,-58.25,-58.24,z,KF+1.12,0.07,12,kc(TX_FLAT,90,90,96),0);kHCyl(&mb,0,-58.25,-58.24,z,KF+1.33,0.03,10,kc(TX_FLAT,120,120,126),0);}
  kBox(&mb,-54.5,KF,-37.0,-53.6,KF+0.45,-33.0,TX_FLAT,kc(TX_FLAT,150,60,40),KM_WEAVE,1);kBox(&mb,-53.85,KF+0.45,-37.0,-53.6,KF+0.95,-33.0,TX_FLAT,kc(TX_FLAT,150,60,40),KM_WEAVE,0);
  kAdd(&mb);mbInit(&mb,32);
  /* TAPE ROOM: a reel-to-reel against the wall, a table with the drum machine, the little silver box and a scope */
  kBox(&mb,-61.4,KF,-12.95,-60.4,KF+0.9,-11.85,TX_FLAT,kc(TX_FLAT,88,70,52),KM_PARQ,1);
  kBox(&mb,-61.4,KF+0.9,-12.95,-61.1,KF+1.65,-11.85,TX_FLAT,kc(TX_FLAT,150,150,154),KM_PANEL,1);
  kBox(&mb,-61.1,KF+0.98,-12.5,-61.06,KF+1.06,-12.3,TX_FLAT,K_STEEL,KM_STEEL,0);
  kBench(&mb,-59.6,-3.7,-55.4,-2.8,0.8);
  kBox(&mb,-59.4,KF+0.8,-3.6,-58.6,KF+0.86,-3.0,TX_FLAT,kc(TX_FLAT,210,206,198),0,0);
  kBox(&mb,-58.3,KF+0.8,-3.5,-57.7,KF+0.84,-3.05,TX_FLAT,K_PANEL,KM_PANEL,0);
  for(int k=0;k<13;k++)kBox(&mb,-58.27+k*0.042,KF+0.84,-3.42,-58.24+k*0.042,KF+0.846,-3.37,TX_FLAT,k%2?K_BLK:K_CREAM,0,0);
  for(int k=0;k<6;k++)mbCyl(&mb,-58.2+k*0.09,-3.18,KF+0.84,KF+0.86,0.012,0.01,8,TX_FLAT,K_BLK,1);
  kBox(&mb,-57.1,KF+0.8,-3.5,-56.5,KF+1.1,-3.0,TX_FLAT,kc(TX_FLAT,150,152,156),KM_PANEL,0);
  kBox(&mb,-57.0,KF+0.88,-3.51,-56.75,KF+1.05,-3.5,TX_FLAT,kc(TX_FLAT,10,30,16),0,0);
  kBox(&mb,-56.2,KF+0.8,-3.45,-55.6,KF+1.0,-3.05,TX_FLAT,K_BLK,0,0);
  kAdd(&mb);
}

/* ---- the moving parts ---- */
static struct{
  double lathe,lr,lr0,lz,lph,millT,mill,mz,mdep,vise[2],viseW[2],gov,govW,diff,diffW,stir,warp;
  int lrun,mrun,mpass,plStep,plPhase,plPair;double plT,plErr[3],antik;
}KW={0};
#define KPL_N 3
static const double KPLZ[3]={-37.55,-37.0,-36.45},KPLX=57.25;
static void kGalInit(void){
  memset(&KW,0,sizeof KW);KW.lr=KW.lr0=0.0254;KW.lz=-20.07;KW.vise[0]=0.02;KW.vise[1]=0.08;KW.viseW[0]=0.02;KW.viseW[1]=0.08;KW.govW=0.6;KW.gov=0.6;
  KW.plErr[0]=38;KW.plErr[1]=44;KW.plErr[2]=51;KW.plPhase=-1;KW.mdep=0;KW.mz=0;
}
static double kPlateSpots(int p){return clampd(1.5+(60-KW.plErr[p])*0.42,1.5,24);}
static const char*kPlName="ABC";
/* the generative acid in the studio (and on the turntable in the record room) */
#define AC_BPM 132.0
static struct{uint32_t seed;int deg[16],oct[16],gate[16],acc[16],sld[16];int side,rec;double vis,lastF;long bars;}KA={0};
static int64_t acT0=-1;static long acStep=0;
static const double KA17[7]={0,3,5,7,10,12,14};   /* degrees of 17 equal steps to the octave: neutral thirds and sixths */
static void acidGen(uint32_t seed){
  KA.seed=seed;uint32_t s=seed*2654435761u+12345u;
  #define AR() ((s=s*1664525u+1013904223u),(s>>8)/16777216.0)
  for(int i=0;i<16;i++){KA.gate[i]=AR()<0.72||i==0;KA.deg[i]=(int)(AR()*7);if(i%4==0&&AR()<0.6)KA.deg[i]=0;KA.oct[i]=AR()<0.25?1:AR()<0.12?-1:0;KA.acc[i]=AR()<0.3;KA.sld[i]=AR()<0.22;}
  #undef AR
}
static double acidHz(int deg,int oct,double base){return base*pow(2.0,oct+KA17[deg%7]/17.0);}
static void acidStep(long k,double g,double pan){
  const int st=(int)(k%16);const long bar=k/16;const double sd=60.0/AC_BPM/4;
  const double wow=1+0.012*KW.warp*sin(k*0.9)+0.003*sin(k*0.13);
  /* drums: four on the floor, claps, ticking hats, drill rolls at the end of each eight bars */
  if(st%4==0)sndTone(0,0.24,OSC_SINE,140,42,0.5*g,pan*0.3,0);
  if(st==4||st==12)sndNoise(0,0.16,FT_BP,1500,0.9,0.22*g,pan,900);
  if(st%2==0)sndNoise(0,0.025,FT_HP,8500,0.7,0.05*g,clampd(pan+0.25,-1,1),0);else if(st%4==3)sndNoise(0,0.1,FT_HP,7000,0.7,0.035*g,clampd(pan+0.3,-1,1),0);
  if(bar%8==7&&st>=8){const int n=st>=12?4:2;for(int q=0;q<n;q++)sndNoise(q*sd/n,0.035,FT_BP,1600+st*140+q*220,1.4,0.13*g,clampd(pan-0.2+0.1*q,-1,1),0);}
  /* the acid line */
  const int i=st;if(KA.gate[i]){const double f=acidHz(KA.deg[i],KA.oct[i],55)*wow,f0=KA.sld[i]&&KA.lastF>0?KA.lastF:f;
    const double sweep=0.5+0.5*sin(k*0.021+KA.seed*0.37),fc=(KA.acc[i]?2600:1300)*(0.35+sweep);
    sndAcid(0,KA.sld[(i+1)%16]?sd*1.05:sd*0.62,(bar/4)%2?OSC_SQUARE:OSC_SAW,f0,f,fc,140,KA.acc[i]?17:12,(KA.acc[i]?0.12:0.085)*g,pan);KA.lastF=f;}
  /* a melodic line above it, every other bar */
  if(bar%2==1&&(st==0||st==3||st==6||st==10||st==13)){const int d=(KA.deg[(st*5)%16]+st/3)%7;const double f=acidHz(d,3,55)*wow;
    sndTone(0,sd*2.6,OSC_SINE,f,f,0.035*g,clampd(pan+0.35,-1,1),0);sndTone(0,sd*2.6,OSC_SINE,f*1.003,f*1.003,0.02*g,clampd(pan-0.35,-1,1),0);}
  /* slow chords every two bars */
  if(st==0&&bar%2==0){const int r=KA.deg[(bar/2)%16]%7;for(int q=0;q<3;q++){const double f=acidHz((r+q*2)%7,2+((r+q*2)>=7),55)*wow;sndTone(0,sd*30,OSC_SINE,f,f,0.022*g,(q-1)*0.5,1);}}
  if(st==15&&bar%4==3){acidGen(KA.seed+(uint32_t)(KA.side*7919+1));}  /* every four bars it mutates a little */
}
static void acidUpdate(double dt){
  const double sd=60.0/AC_BPM/4;
  /* the studio is the source; the record room has its own when a record is on */
  const double ds=hyp2(PL.x-KRX,PL.z-KRZ),dr=hyp2(PL.x+57.5,PL.z+52);const int up=PL.y>GUF-0.8&&PL.x<-53.3&&PL.z<2.2;
  double gs=clampd(1-(ds-5)/34,0,1),gr=KA.rec?clampd(1-(dr-5)/26,0,1):0;gs*=gs;gr*=gr;if(!up){gs*=0.22;gr*=0.22;}
  const double g=fmax(gs,gr),pan=gs>=gr?panOf(KRX,KRZ):panOf(-57.5,-52);
  if(!auLive()||muted||g<0.004){acT0=-1;KA.vis+=dt/sd;return;}
  pthread_mutex_lock(&AU.mu);const int64_t now=AU.t;pthread_mutex_unlock(&AU.mu);
  if(acT0<0){acT0=now+(int64_t)(0.12*SR);acStep=(long)KA.vis+1;acT0-=(int64_t)floor(acStep*sd*SR+0.5);}
  #define ACAT(k) (acT0+(int64_t)floor((k)*sd*SR+0.5))
  while(ACAT(acStep)<now)acStep++;
  while(ACAT(acStep)<now+(int64_t)(0.2*SR)){sndAt=ACAT(acStep);acidStep(acStep,g*0.9,pan);sndAt=-1;acStep++;}
  KA.vis=(double)(now-acT0)/SR/sd;
  #undef ACAT
}
/* things you can work with F */
typedef struct{double x,y,z,r;const char*prompt;}KItem;
enum{KI_MAUD,KI_GAUGE,KI_DIFF,KI_ANTIK,KI_GOV,KI_PLATES,KI_LATHE,KI_VISE1,KI_VISE2,KI_MILL,KI_STIR,KI_TT,KI_RDJ,KI_TAPE,KI_BOX,KI_N};
static const KItem KITEMS[KI_N]={
  {60.3,GUF,-56,1.5,"*F* read about Maudslay's bench micrometer"},{60.3,GUF,-51,1.5,"*F* read about the gauge blocks"},
  {54.5,GUF,-50.5,1.5,"*F* turn the Difference Engine's crank"},{54.65,GUF,-48,1.3,"*F* look at the Antikythera reconstruction"},
  {57.5,GUF,-56,1.4,"*F* open the steam valve"},{57.5,GUF,-37,2.0,"*F* scrape and test the plates (three-plate method)"},
  {59.0,GUF,-19.9,1.9,"*F* start the lathe"},{54.9,GUF,-24.5,0.9,"*F* work the vise"},{54.9,GUF,-21.0,0.9,"*F* work the vise"},
  {58.0,GUF,-5.0,1.7,"*F* start the Bridgeport"},{54.9,GUF,-6.5,1.1,"*F* nudge the Stirling engine"},
  {-57.5,GUF,-52,1.5,"*F* put a record on"},{-59.8,GUF,-34.25,1.9,"*F* watch Richard D James play"},
  {-60.0,GUF,-12.4,1.5,"*F* warp the tape"},{-58.0,GUF,-4.0,1.6,"*F* new pattern on the little silver box"}};
static int kItNear(void){
  int bi=-1;double bd=1e9;
  for(int i=0;i<KI_N;i++){const KItem*k=&KITEMS[i];if(fabs(PL.y-k->y)>1.4)continue;const double d=hyp2(PL.x-k->x,PL.z-k->z);if(d<k->r&&d<bd){bd=d;bi=i;}}
  return bi;
}
static void kItPrompt(void){
  const int i=kItNear();if(i<0)return;
  const char*p=KITEMS[i].prompt;
  if(i==KI_LATHE&&KW.lrun)p="*F* stop the lathe";else if(i==KI_MILL&&KW.mrun)p="*F* stop the Bridgeport";
  else if(i==KI_PLATES&&KW.plPhase>=0)p="Rubbing, scraping, testing...";else if(i==KI_TT&&KA.rec)p="*F* turn the record over";
  snprintf(chPrompt,sizeof chPrompt,"%s",p);
}
static void kSay(const char*s,double t){snprintf(chSay,sizeof chSay,"%s",s);chSayT=t;chSayI=-2;}
static int kItUse(void){
  const int i=kItNear();if(i<0)return 0;
  static int rdjLine=0;char b[160];
  switch(i){
  case KI_MAUD:kSay("Henry Maudslay's bench micrometer, about 1805. His shop called it the Lord Chancellor: its screw settled every argument about size.",7);break;
  case KI_GAUGE:kSay("Johansson gauge blocks. Wring two together and they cling: a set of 81 stacks into thousands of lengths, each true to a few millionths of an inch.",7);break;
  case KI_DIFF:{KW.diffW+=1;static int n=0;n++;snprintf(b,sizeof b,"Clunk. The columns add their differences: n\xc2\xb2 + n + 41 = %d. Charles Babbage's fragment, 1832.",n*n+n+41);kSay(b,5);
    sndNoise(0,0.08,FT_BP,900,3,0.12,0,0);sndNoise(0.25,0.06,FT_BP,1300,3,0.1,0,0);}break;
  case KI_ANTIK:KW.antik=6;kSay("An Antikythera mechanism, being rebuilt from the surviving fragments: a hand crank, bronze gears, the Sun and Moon on the front dial. Watch it turn.",7);break;
  case KI_GOV:KW.govW=KW.govW>1.5?0.6:2.4;kSay(KW.govW>1.5?"Full steam: the balls fly out and the governor closes the throttle. James Watt fitted these to his engines from 1788.":"The valve eases and the balls drop back in.",5);
    sndNoise(0,0.6,FT_HP,3000,0.7,0.06,0,0);break;
  case KI_PLATES:if(KW.plPhase<0){KW.plPhase=0;KW.plT=0;KW.plPair=KW.plStep%3;
      snprintf(b,sizeof b,"Blue on plate %c, then rub %c face down on it...",kPlName[KW.plPair],kPlName[(KW.plPair+1)%3]);kSay(b,3);}break;
  case KI_LATHE:KW.lrun=!KW.lrun;if(KW.lrun&&KW.lr<=0.0127+1e-6){KW.lr=KW.lr0=0.0254;KW.lz=-20.07;}
    kSay(KW.lrun?"The lathe spins up: a 2 in steel bar, turned down 0.100 in a pass to 1.000 in.":"The lathe runs down.",4);sndTone(0,0.6,OSC_SAW,60,140,0.04,0.3,1);break;
  case KI_VISE1:case KI_VISE2:{const int v=i==KI_VISE2;KW.viseW[v]=KW.viseW[v]>0.05?0.0:0.12;kSay(KW.viseW[v]>0.05?"You spin the handle. The jaw opens.":"You spin the handle. The jaw closes and bites.",2.5);
    sndNoise(0,0.3,FT_BP,2400,2,0.05,0,0);}break;
  case KI_MILL:KW.mrun=!KW.mrun;kSay(KW.mrun?"The Bridgeport hums: a 1/2 in end mill cuts a slot in an aluminium block, 2 mm deeper each pass.":"The spindle winds down.",4);sndTone(0,0.6,OSC_SAW,80,180,0.04,0.3,1);break;
  case KI_STIR:KW.stir=fmin(3,KW.stir+1.2);kSay("A Stirling engine, half built: no exhaust and no valves, only a candle's warmth on the hot end, and it turns.",5);break;
  case KI_TT:KA.rec=1;KA.side^=1;acidGen(KA.seed*31+7+KA.side);kSay(KA.side?"Side B. Melodic microtuned acid, pressed in Cornwall.":"Side A. Melodic microtuned acid, pressed in Cornwall.",4);
    sndNoise(0,0.4,FT_LP,900,0.7,0.06,0,0);break;
  case KI_RDJ:{static const char*L[6]={
      "Richard D James is tuning an oscillator to seventeen notes per octave. He doesn't look up.",
      "He pulls a patch cable and the acid line folds back on itself.",
      "He nudges a clock divider and the hi-hats tumble into a drill roll.",
      "He sends the bassline a few cents flat on purpose, and nods.",
      "He hands you a cable. You plug it in somewhere. It sounds better.",
      "He turns the filter up until the room squelches, then lets it settle."};
    kSay(L[rdjLine++%6],5);acidGen(KA.seed*1103515245u+(uint32_t)rdjLine);}break;
  case KI_TAPE:KW.warp=1;kSay("The tape warps: wow and flutter bend every note on the way past the heads.",4);break;
  case KI_BOX:acidGen(KA.seed+0x9e3779b9u);kSay("A new 16-step pattern on the little silver box: slides, accents, a lot of resonance.",4);break;
  }
  return 1;
}
static void kGalUpdate(double dt){
  /* lathe: passes from the free end toward the chuck, 0.050 in off the diameter each time */
  if(KW.lrun){KW.lph+=dt*28;KW.lz+=dt*0.12;
    if(KW.lz>-19.56){KW.lr0=KW.lr;KW.lz=-20.07;if(KW.lr<=0.0127+1e-6){KW.lrun=0;kSay("Finished: 1.000 in diameter. Take out your rule (G) and check it.",6);}else KW.lr=fmax(0.0127,KW.lr-0.00127);}}
  else if(KW.lph>0)KW.lph+=dt*2;
  /* mill: the table feeds the block under the cutter, then returns; the slot gets deeper */
  if(KW.mrun){KW.millT+=dt;const double ph=fmod(KW.millT,9.0);KW.mz=ph<6?-0.12+0.24*ph/6:0.12-0.24*(ph-6)/3;
    if(ph<dt){KW.mpass++;KW.mdep=fmin(0.03,KW.mdep+0.002);if(KW.mdep>=0.03-1e-6){KW.mrun=0;KW.millT=0;KW.mz=0;kSay("The slot is cut, 30 mm deep. The block is yours to measure.",5);}}}
  for(int v=0;v<2;v++)KW.vise[v]+=(KW.viseW[v]-KW.vise[v])*fmin(1,dt*2.5);
  KW.gov+=(KW.govW-KW.gov)*fmin(1,dt*0.8);KW.diff+=(KW.diffW-KW.diff)*fmin(1,dt*3);KW.stir=fmax(0.8,KW.stir-dt*0.15);KW.warp=fmax(0,KW.warp-dt*0.15);KW.antik=fmax(0,KW.antik-dt);
  /* the three plates */
  if(KW.plPhase>=0){KW.plT+=dt;
    if(KW.plPhase==0&&KW.plT>2.4){KW.plPhase=1;KW.plT=0;kSay("The high spots show blue. Scrape them down.",2.5);}
    else if(KW.plPhase==1&&KW.plT>2.2){KW.plPhase=2;KW.plT=0;
      for(int q=0;q<2;q++){const int p=(KW.plPair+q)%3;KW.plErr[p]=KW.plErr[p]*0.7+0.5;}}
    else if(KW.plPhase==2&&KW.plT>2.6){KW.plPhase=-1;KW.plStep++;char b[160];
      const double mx=fmax(KW.plErr[0],fmax(KW.plErr[1],KW.plErr[2]));
      if(mx<3)snprintf(b,sizeof b,"Tested on the granite: A %.1f, B %.1f, C %.1f \xc2\xb5m. Three plates that all fit each other must all be flat.",KW.plErr[0],KW.plErr[1],KW.plErr[2]);
      else snprintf(b,sizeof b,"Tested on the granite: A %.0f, B %.0f, C %.0f \xc2\xb5m out of flat \xc2\xb7 %.0f spots per square inch. Again.",KW.plErr[0],KW.plErr[1],KW.plErr[2],kPlateSpots(KW.plPair));
      kSay(b,7);sndTone(0,0.15,OSC_SINE,1200,1200,0.03,0,0);}
    if(KW.plPhase==1&&fmod(KW.plT,0.35)<dt)sndNoise(0,0.07,FT_BP,3200,3,0.04,0,0);}
  if(KW.lrun&&fmod(chT,0.5)<dt&&hyp2(PL.x-59.5,PL.z+22)<12)sndNoise(0,0.5,FT_BP,2600,2,0.02,0,0);
  if(KW.mrun&&fmod(chT,0.4)<dt&&hyp2(PL.x-58.8,PL.z+5)<12)sndNoise(0,0.4,FT_BP,4200,3,0.02,0,0);
  acidUpdate(dt);
}
static void kDrawGalleries(double t){
  static const double STL[3]={0.72,0.74,0.78},IRN[3]={0.3,0.31,0.33},BRS[3]={0.8,0.62,0.3},PNT[3]={0.44,0.49,0.46},BLU[3]={0.12,0.22,0.6},BLK[3]={0.1,0.1,0.11},
    ALU[3]={0.82,0.83,0.85},SKIN[3]={0.86,0.68,0.56},HOOD[3]={0.16,0.16,0.19},TROU[3]={0.12,0.13,0.17},HAIR[3]={0.33,0.22,0.14},CU[3]={0.85,0.5,0.3},VNL[3]={0.06,0.06,0.07};
  const int east=CX>30&&hyp2(CX-57.5,CZ+28)<60,west=CX<-30&&hyp2(CX+57.5,CZ+28)<60;
  if(east){
    setWire(220,220,230);
    /* the micrometer's wheel, the governor, the difference engine's crank, the Antikythera gears */
    if(hyp2(CX-60,CZ+54)<14){
      RT_MID=KM_GILT;kGearD(60.3,KF+1.06,-55.32,2,0.12,0.02,t*0.05,BRS);
      const double w=t*KW.gov*7,sp=0.25+0.55*clampd((KW.gov-0.6)/1.8,0,1);
      kGearD(57.32,KF+0.72,-55.9,0,0.1,0.02,w,IRN);
      for(int s=0;s<2;s++){const double a=w+s*M_PI,bx=57.7+sin(a)*0.12*sin(sp*1.2),bz=-55.9+cos(a)*0.12*sin(sp*1.2),by=KF+0.95-0.12*cos(sp*1.2);
        kCylP(57.7,KF+0.95,-55.9,bx,by,bz,0.004,0,BRS,0);drawMeshO(&M_ICO,mC(2,mT(bx,by,bz),mS(0.025,0.025,0.025)),DO(.texp1=TX_FLAT+1,.tint=BRS));}
      kCylP(54.5,KF+1.59,-50.5,54.5,KF+1.7,-50.5,0.01,0,STL,0);{const double a=KW.diff*TAU;kCylP(54.5,KF+1.7,-50.5,54.5+sin(a)*0.15,KF+1.7,-50.5+cos(a)*0.15,0.008,0,STL,0);}
      const double av=t*(KW.antik>0?1.2:0.15);
      kGearD(54.65,KF+0.98,-47.9,2,0.075,0.004,av,BRS);kGearD(54.57,KF+0.96,-47.93,2,0.045,0.004,-av*0.075/0.045,BRS);kGearD(54.75,KF+0.93,-47.93,2,0.035,0.004,-av*2.1,BRS);
      kGearD(54.58,KF+1.0,-47.96,2,0.028,0.004,av*2.7,BRS);kGearD(54.05,KF+0.86,-48.2,1,0.05,0.004,0.3,BRS);RT_MID=0;}
    /* the three plates on the granite, the height gauge, a rule lying there */
    if(hyp2(CX-57.5,CZ+37)<16){
      const int ph=KW.plPhase;const int pa=KW.plPair,pb=(pa+1)%3;
      for(int p=0;p<3;p++){double px=KPLX,pz=KPLZ[p],py=KF+0.9;
        if(ph==0&&p==pb){const double a=KW.plT*5;px=KPLX+0.03*sin(a);pz=KPLZ[pa]+0.05*cos(a*0.7);py=KF+0.96;}
        RT_MID=KM_IRON;kBoxD(px-0.15,py,pz-0.225,px+0.15,py+0.06,pz+0.225,IRN);RT_MID=0;
        kBoxD(px-0.17,py+0.02,pz-0.03,px-0.15,py+0.035,pz+0.03,IRN);kBoxD(px+0.15,py+0.02,pz-0.03,px+0.17,py+0.035,pz+0.03,IRN);
        if(ph==0&&p==pb)continue;
        /* the transfer: blue where the plate bears, more and finer as it comes flat */
        if(hyp2(px-CX,pz-CZ)<5&&(p==pa||p==pb||KW.plStep>0)){const double bear=clampd(1-KW.plErr[p]/60,0.08,0.92),cs=0.3/fmax(4,sqrt(kPlateSpots(p)*1.6)*3.2);
          const double sh=ph==1&&(p==pa||p==pb)?1-0.5*clampd(KW.plT/2.2,0,1):1;cMat(TX_FLAT,40,70,170,1,0,1);
          for(double u=-0.14;u<0.14;u+=cs)for(double v=-0.215;v<0.215;v+=cs){const int iu=(int)floor(u/cs*3+KW.plErr[p]),iv=(int)floor(v/cs*3+p*31);
            if(hash2(iu,iv,2301+p)<=bear*sh){const double r=cs*0.32,ox=px+u+cs*0.5,oz=pz+v+cs*0.5,y=py+0.0605;
              ctri(ox-r,y,oz-r,ox+r,y,oz-r,ox+r,y,oz+r,0);ctri(ox-r,y,oz-r,ox+r,y,oz+r,ox-r,y,oz+r,0);}}}}
      if(ph==1){const int p=(int)(KW.plT/1.1)?pb:pa;const double a=fmod(KW.plT,1.1)/1.1,sx=KPLX-0.12+0.24*a,sz=KPLZ[p]+0.1*sin(KW.plT*17);
        kCylP(sx-0.25,KF+1.2,sz,sx,KF+0.965,sz,0.008,0,STL,0);}
      /* height gauge: base, column, arm, dial */
      const double gz=ph==2?-37.75+1.5*clampd(KW.plT/2.4,0,1):-36.3,gx=57.75,dial=ph==2?sin(KW.plT*9)*KW.plErr[(int)clampd((gz+37.8)/0.55,0,2)]*0.02:0;
      kBoxD(gx-0.06,KF+0.9,gz-0.08,gx+0.06,KF+0.93,gz+0.08,STL);kCylP(gx,KF+0.93,gz,gx,KF+1.25,gz,0.012,0,STL,0);
      kBoxD(gx-0.5,KF+1.03,gz-0.012,gx,KF+1.05,gz+0.012,STL);kCylP(gx-0.5,KF+1.04,gz-0.02,gx-0.5,KF+1.04,gz+0.02,0.03,0,ALU,0);
      kCylP(gx-0.5,KF+1.04,gz+0.021,gx-0.5+sin(dial)*0.025,KF+1.04+cos(dial)*0.025,gz+0.021,0.0015,0,BLK,1);
      kCylP(gx-0.5,KF+1.01,gz,gx-0.5,KF+0.97,gz,0.003,0,STL,0);
      {const double o[3]={57.45,KF+0.9,-36.2},u[3]={1,0,0},n[3]={0,1,0};ruleBuild();ruleDraw(ruleFrame(o,u,n),hyp3(57.48-CX,KF+0.9-CY,-36.25-CZ),0);}}
    /* lathe: chuck and jaws, the bar (turned and not yet turned), the carriage and the tool, chips */
    if(hyp2(CX-60,CZ+22)<16){
      const double a=KW.lph,cz=-19.4,ez=-20.08,tz=KW.lrun?KW.lz:ez-0.06;
      kCylP(KLX,KLY,cz,KLX,KLY,cz-0.08,0.09,a,STL,0);
      for(int j=0;j<3;j++){const double ja=a+j*TAU/3,r=KW.lr0+0.02;kCylP(KLX+sin(ja)*r,KLY+cos(ja)*r,cz-0.08,KLX+sin(ja)*r,KLY+cos(ja)*r,cz-0.11,0.014,ja,STL,0);}
      RT_MID=KM_STEEL;
      if(KW.lrun&&tz>ez){kCylP(KLX,KLY,cz-0.08,KLX,KLY,tz,KW.lr0,a,STL,0);kCylP(KLX,KLY,tz,KLX,KLY,ez,KW.lr,a,STL,0);}
      else kCylP(KLX,KLY,cz-0.08,KLX,KLY,ez,KW.lr0,a,STL,0);
      RT_MID=0;
      const double cr=KW.lrun?KW.lr:KW.lr0+0.01;
      kBoxD(59.65,KF+1.0,tz-0.16,60.35,KF+1.08,tz+0.16,PNT);kBoxD(59.55,KF+0.82,tz-0.2,59.65,KF+1.06,tz+0.2,PNT);
      kBoxD(59.7,KF+1.08,tz-0.08,59.95-cr,KF+1.15,tz+0.08,PNT);kBoxD(59.86-cr,KF+1.15,tz-0.04,59.94-cr,KF+1.24,tz+0.04,BLK);
      kBoxD(59.92-cr,KLY-0.006,tz-0.006,KLX-cr+0.001,KLY+0.006,tz+0.006,STL);
      kCylP(59.55,KF+0.95,tz+0.1,59.5,KF+0.95,tz+0.1,0.06,a*0.1,STL,0);
      if(KW.lrun){cMat(TX_FLAT,120,90,70,1,0,1);for(int c=0;c<10;c++){const double ph=fmod(t*2.3+c*0.37,1.0),x=KLX-cr-0.02-ph*0.06,y=KLY-ph*0.35-0.02*sin(c+t*9),z=tz+0.02*sin(c*2.1+t*7);kDot(x,y,z,0.006);}}
      /* the vises: moving jaw, screw and handle */
      for(int v=0;v<2;v++){const double z=v?-21.0:-24.5,o=KW.vise[v],jx=54.13+o;
        kBoxD(jx,KF+0.92,z-0.1,jx+0.1,KF+1.06,z+0.1,BLU);kBoxD(jx,KF+0.98,z-0.1,jx+0.01,KF+1.06,z+0.1,STL);
        kCylP(54.1,KF+0.96,z,jx+0.25,KF+0.96,z,0.01,0,STL,0);const double ha=o*40;kCylP(jx+0.24,KF+0.96-sin(ha)*0.13,z-cos(ha)*0.13,jx+0.24,KF+0.96+sin(ha)*0.13,z+cos(ha)*0.13,0.006,0,STL,0);}}
    /* the Bridgeport: table, vise, the block and its slot, the spindle, chips */
    if(hyp2(CX-58.8,CZ+5)<16){
      const double tz=KMZ+KW.mz,ty=KF+1.04;
      kBoxD(58.75,ty,tz-0.535,58.98,ty+0.07,tz+0.535,PNT);
      for(int k=0;k<3;k++)kBoxD(58.79+k*0.07,ty+0.07,tz-0.535,58.80+k*0.07,ty+0.071,tz+0.535,BLK);
      for(int s=-1;s<=1;s+=2){kCylP(58.865,ty+0.035,tz+s*0.535,58.865,ty+0.035,tz+s*0.62,0.008,0,STL,0);kCylP(58.865,ty+0.035,tz+s*0.62,58.865,ty+0.035,tz+s*0.64,0.06,KW.mz*30,STL,0);}
      kBoxD(58.77,ty+0.07,tz-0.12,58.96,ty+0.12,tz+0.12,BLU);kBoxD(58.77,ty+0.12,tz-0.12,58.96,ty+0.17,tz-0.09,BLU);kBoxD(58.77,ty+0.12,tz+0.09,58.96,ty+0.17,tz+0.12,BLU);
      const double bt=ty+0.17,bz0=tz-0.075,bz1=tz+0.075,wv=0.00635,top=bt+0.03,d1=KW.mdep,d0=fmax(0,KW.mdep-0.002),cutz=KW.mrun?fmin(bz1,fmax(bz0,KMZ+0.0)):bz1;
      RT_MID=KM_STEEL;kBoxD(KMX-0.04,ty+0.12,bz0,KMX-wv,top,bz1,ALU);kBoxD(KMX+wv,ty+0.12,bz0,KMX+0.04,top,bz1,ALU);
      (void)cutz;{const double cz=KMZ;const int feed=KW.mrun&&fmod(KW.millT,9.0)<6;
        if(feed&&cz>bz0&&cz<bz1){kBoxD(KMX-wv,ty+0.12,bz0,KMX+wv,top-d0,cz,ALU);kBoxD(KMX-wv,ty+0.12,cz,KMX+wv,top-d1,bz1,ALU);}
        else kBoxD(KMX-wv,ty+0.12,bz0,KMX+wv,top-(feed&&cz>=bz1?d0:d1),bz1,ALU);}
      RT_MID=0;
      const double sa=KW.mrun?t*40:0,bot=top-KW.mdep+(KW.mrun?0:0.02);
      kCylP(KMX,KF+1.33,KMZ,KMX,bot,KMZ,wv,sa,STL,0);kBoxD(KMX-0.001,bot,KMZ-wv,KMX+0.001,KF+1.3,KMZ+wv,BLK);
      if(KW.mrun&&KW.mz>-0.075&&KW.mz<0.075){cMat(TX_FLAT,200,204,210,1,0,1);for(int c=0;c<8;c++){const double a=t*13+c*0.8,r=0.02+0.04*fmod(t*3+c*0.31,1.0);kDot(KMX+sin(a)*r,top+0.01+0.02*fmod(c*0.7+t*5,1.0),KMZ+cos(a)*r,0.004);}}
      /* the Stirling engine's flywheel and its candle */
      const double sa2=t*KW.stir*3;kGearD(54.02,KF+1.0,-6.55,2,0.07,0.006,sa2,BRS);kCylP(54.02,KF+1.0,-6.55,54.02+0.03*sin(sa2),KF+1.0+0.03*cos(sa2),-6.4,0.003,0,STL,0);
      kCylP(54.02,KF+0.86,-6.9,54.02,KF+0.92,-6.9,0.012,0,SKIN,0);static const double FL[3]={1,0.75,0.3};drawMeshO(&M_ICO,mC(2,mT(54.02,KF+0.935,-6.9),mS(0.006,0.014,0.006)),DO(.lit=1,.tint=FL));}
  }
  if(west){
    setWire(200,200,255);
    /* the turntable, spinning when a record is on */
    if(hyp2(CX+57.5,CZ+52)<14){const double a=KA.rec?t*3.49:0;kCylP(-57.5,KF+0.8,-52.05,-57.5,KF+0.812,-52.05,0.15,a,BLK,0);kCylP(-57.5,KF+0.812,-52.05,-57.5,KF+0.815,-52.05,0.145,a,VNL,0);
      kCylP(-57.5,KF+0.815,-52.05,-57.5,KF+0.817,-52.05,0.045,a,KA.side?CU:BRS,0);kCylP(-57.5+0.03*sin(a),KF+0.818,-52.05+0.03*cos(a),-57.5+0.03*sin(a),KF+0.819,-52.05+0.03*cos(a),0.006,0,BLK,0);
      const double ta=KA.rec?0.45:0.1;kCylP(-57.32,KF+0.83,-51.9,-57.32-sin(ta)*0.2,KF+0.83,-51.9-cos(ta)*0.2,0.004,0,STL,0);}
    /* the modular's lights on the beat, and Richard */
    if(hyp2(CX-KRX,CZ-KRZ)<22){const double v=KA.vis;const long st=(long)floor(v);const double fr=v-floor(v);
      for(int i=0;i<nKLed;i++){const double*l=kLed[i];const int k=(int)l[3];const int on=k==0?(st+i)%4==0:k==1?KA.gate[(st+i)%16]:k==2?(int)(hash2((int)st,i,2401)*3)==0:((st/4+i)&1);
        if(!on&&fr>0.5)continue;
        const double b=on?1-fr*0.7:0.25;static const double LC[4][3]={{255,60,40},{80,255,90},{255,190,40},{80,160,255}};
        cMat(TX_FLAT,LC[k][0]*b,LC[k][1]*b,LC[k][2]*b,1,0,1);RT_SELF=1;kDot(l[0],l[1],l[2],0.009);RT_SELF=0;}
      /* Richard D James at the modular: low-poly, swaying on the beat, reaching for the knobs */
      const double beat=v/4,bp=beat-floor(beat),sway=0.05*sin(beat*M_PI),nod=0.12*pow(sin(bp*M_PI),2),reach=1.15+0.28*sin(t*1.3)+0.1*sin(t*3.1),reach2=0.5+0.35*sin(t*0.9+1);
      const M34 R=mC(2,mT(KRX,KF,KRZ),mRY(-M_PI/2));
      for(int s=-1;s<=1;s+=2){part3(R,s*0.1,0.45,0,0.14,0.9,0.16,TX_FLAT,TROU);part3(R,s*0.1,0.04,0.05,0.12,0.08,0.28,TX_FLAT,BLK);}
      const M34 B=mMul(R,mC(2,mT(0,0.9,0),mRZ(sway)));part3(B,0,0.32,0,0.44,0.66,0.26,TX_FLAT,HOOD);
      for(int s=-1;s<=1;s+=2){const M34 A=mMul(B,mC(2,mT(s*0.27,0.58,0),mRX(-(s>0?reach:reach2))));part3(A,0,-0.28,0,0.12,0.56,0.13,TX_FLAT,HOOD);part3(A,0,-0.6,0,0.09,0.1,0.1,TX_FLAT,SKIN);}
      const M34 Hd=mMul(B,mC(2,mT(0,0.7,0),mRX(nod)));part3(Hd,0,0.13,0,0.22,0.26,0.24,TX_FLAT,SKIN);part3(Hd,0,0.27,-0.02,0.24,0.06,0.25,TX_FLAT,HAIR);
      part3(Hd,0,0.18,-0.12,0.23,0.14,0.04,TX_FLAT,HAIR);part3(Hd,0,0.04,0.115,0.16,0.07,0.02,TX_FLAT,HAIR);}
    /* the tape room: reels, the drum machine's running light, the scope */
    if(hyp2(CX+58,CZ+7)<16){const double rs=t*(2.2+KW.warp*1.5*sin(t*4));
      for(int k=0;k<2;k++){const double z=k?-12.15:-12.65;kCylP(-61.1,KF+1.38,z,-61.08,KF+1.38,z,0.13,rs*(k?1.3:1),ALU,0);kCylP(-61.08,KF+1.38,z,-61.07,KF+1.38,z,0.08,0,CU,0);
        for(int sp=0;sp<3;sp++){const double a=rs*(k?1.3:1)+sp*TAU/3;kBoxD(-61.075,KF+1.38+cos(a)*0.06-0.006,z+sin(a)*0.06-0.006,-61.06,KF+1.38+cos(a)*0.06+0.006,z+sin(a)*0.06+0.006,BLK);}}
      const int st=(int)((long)floor(KA.vis)%16);for(int k=0;k<16;k++){static const double LO[3]={0.3,0.3,0.32},HI[3]={1,0.35,0.2},AC_[3]={1,0.75,0.3};
        const double x=-59.37+k*0.047;if(k==st)drawMeshO(&M_UNIT,mC(2,mT(x+0.012,KF+0.866,-3.15),mS(0.025,0.012,0.04)),DO(.lit=1,.tint=HI));
        else drawMeshO(&M_UNIT,mC(2,mT(x+0.012,KF+0.864,-3.15),mS(0.025,0.008,0.04)),DO(.tint=KA.gate[k]?AC_:LO));}
      cMat(TX_FLAT,80,255,120,1,2,1);RT_SELF=1;const double ph=KA.vis;
      for(int i=0;i<30;i++){const double u0=i/30.0,u1=(i+1)/30.0;
        #define SCW(u) (0.5*(fmod((u)*3+ph,1.0)*2-1)*exp(-fmod((u)*3+ph,1.0)*1.5)+0.15*sin(((u)+ph)*37))
        const double x0=-57.0+u0*0.25,x1=-57.0+u1*0.25,y0=KF+0.965+SCW(u0)*0.06,y1=KF+0.965+SCW(u1)*0.06,z=-3.515;
        #undef SCW
        ctri(x0,y0-0.002,z,x1,y1-0.002,z,x1,y1+0.002,z,0);ctri(x0,y0-0.002,z,x1,y1+0.002,z,x0,y0+0.002,z,0);}
      RT_SELF=0;}
  }
}
static void kWhereAt(double x,double y,double z,char*o,size_t n){
  const int inKeep=(fabs(x)<KB+0.8&&fabs(z)<KB+0.8)||hyp2(fabs(x)-KB,fabs(z)-KB)<KTR;
  if(inKeep&&y<-0.5){snprintf(o,n,"THE MOAT");return;}
  if(inKeep){
    if(y>30.4){snprintf(o,n,"THE LANTERN");return;}
    if(y>20.4){snprintf(o,n,hyp2(x,z)<5.6?"THE LANTERN":"THE ROOF TERRACES");return;}
    const int f=y<6?0:y<13?1:2;static const char*FL[3]={"GROUND FLOOR","FIRST FLOOR","SECOND FLOOR"};
    if(hyp2(x,z)<5.2){snprintf(o,n,"THE DOUBLE STAIRCASE \xc2\xb7 %s",FL[f]);return;}
    const char*r;
    if(hyp2(fabs(x)-KB,fabs(z)-KB)<KTR-0.5)r="TOWER ROOM";
    else if(fabs(x)<5)r=z>0?(f==0?"ENTRANCE HALL":"NORTH HALL"):(f==0?"GUARD HALL":"SOUTH HALL");
    else if(fabs(z)<5)r=x>0?(f==0?"TROPHY HALL":f==1?"THE FLYING LIBRARY":"THE ARMILLARY"):(f==0?"BANQUET HALL":"WEST HALL");
    else r=f==1?"ROYAL APARTMENT":"APARTMENT";
    snprintf(o,n,"%s \xc2\xb7 %s%s",FL[f],r,f==2&&(fabs(x)<5||fabs(z)<5)?" \xc2\xb7 COFFERED VAULT":"");return;}
  if(kFoot(x,z)){
    if(hyp2(x+62,z-13)<9){snprintf(o,n,"THE CHAPEL");return;}
    if(hyp2(x-62,z-13)<9){snprintf(o,n,"THE KING'S CABINET");return;}
    if(z>5.5){snprintf(o,n,x>0?"FRANCIS I WING":"WEST WING");return;}
    if(fabs(x)>53.3&&z<2.2&&y>GUF-0.6){const char*r;  /* the side galleries' upper floors */
      if(x>0)r=z<-46?"THE MUSEUM OF MARVELS":z<-28?"THE METROLOGY ROOM":z<-12?"THE LATHE ROOM":"THE MILL ROOM";
      else r=z<-44?"THE RECORD ROOM":z<-16?"THE MODULAR STUDIO":"THE TAPE ROOM";
      snprintf(o,n,"%s \xc2\xb7 %s",x>0?"EAST GALLERY":"WEST GALLERY",r);return;}
    if(fabs(x)>53.3&&z<-59.6&&y>0.4){snprintf(o,n,"THE GALLERY STAIRS");return;}
    if(fabs(x)>52.5||z<-61.5){snprintf(o,n,fabs(x)<6.5&&z<-59?"PORTE ROYALE":"THE GALLERIES");return;}
    snprintf(o,n,x>23&&x<37&&z>-53&&z<-39?"COURTYARD \xc2\xb7 THE CHESS GAME":"THE COURTYARD");return;}
  if(kMoat(x,z)){snprintf(o,n,y>-0.4?"BRIDGE OVER THE MOAT":"THE MOAT");return;}
  if(hyp2(x,z-KGZ)<9){snprintf(o,n,"THE SLIPGATE");return;}
  if(z>40&&z<86&&fabs(x)<72){snprintf(o,n,"THE PARTERRES");return;}
  if(fabs(z-96)<10){snprintf(o,n,"THE COSSON");return;}
  if(z<-92&&fabs(x)<14){snprintf(o,n,"THE AVENUE");return;}
  snprintf(o,n,hyp2(x,z)>170?"THE FOREST OF CHAMBORD":"THE PARK");
}
/* the dacha end: pick a free spot just outside one of the plots, set the stone ring there */
static void sgSetup(void){
  if(sgBuilt||!nPlots)return;sgBuilt=1;kCols();
  for(int pi=0;pi<nPlots&&sgPlot<0;pi++){const Plot*p=&plots[pi];plotFrame(pi);
    const double cand[3][2]={{0,p->hz+3.6},{-p->hx-3.6,0},{p->hx+3.6,0}};
    for(int c=0;c<3&&sgPlot<0;c++){double wx,wz;lw(cand[c][0],cand[c][1],&wx,&wz);int ok=1;double lo=1e9,hi=-1e9;
      for(double dz=-3;dz<=3&&ok;dz+=1)for(double dx=-3;dx<=3&&ok;dx+=1){const double px=wx+dx,pz=wz+dz;const int ce=cellAt(px,pz);
        if(ce<0||ctype[ce]==T_TRENCH||ctype[ce]==T_ROAD||ctype[ce]==T_FOREST){ok=0;break;}
        const IList*l=colsNear(px,pz);for(int i=0;i<l->n;i++)if(insideCol(&cols[l->v[i]],px,pz,0.6)){ok=0;break;}
        if(waterLevelAt(px,pz)>terrainH(px,pz)-0.4)ok=0;const double h=terrainH(px,pz);lo=mind(lo,h);hi=maxd(hi,h);}
      if(!ok||hi-lo>1.2)continue;
      const double dx=wx-p->x,dz=wz-p->z;sgPlot=pi;sgX=wx;sgZ=wz;sgY=terrainH(wx,wz);
      sgYaw=atan2(dx,dz);}}
  if(sgPlot<0){sgPlot=0;plotFrame(0);lw(0,plots[0].hz+3.6,&sgX,&sgZ);sgY=terrainH(sgX,sgZ);sgYaw=plots[0].yaw;}
  MB mb;mbInit(&mb,32);kGateRing(&mb,sgX,sgY,sgZ,sgYaw,CL(0.62,0.58,0.7),KM_CARVE);addStaticTo(&mb,I3,&PSTv,&nPST,&capPST);rtStaticsBuilt=-1;
}
static void chBuild(void){
  if(chBuilt)return;chBuilt=1;kCols();
  kHelices();for(int f=0;f<3;f++)kKeepFloor(f);kKeepRoof();kOuter();kGround();kGrounds();
  chDynInit();kGalInit();acidGen(20261216u);
}
static void chBuildBVH(void){bvClear(&bvK);rtStaticList(&bvK,KSTv,nKST);bvBuild(&bvK);}
static void sndGate(void){for(int i=0;i<5;i++)sndTone(i*0.07,0.5,OSC_SINE,440*pow(1.335,i),440*pow(1.335,i)*1.01,0.045,0,1);sndNoise(0,0.8,FT_BP,1800,0.7,0.05,0,0);}
static void chEnter(void){
  chBuild();
  for(int i=0;i<nDrones;i++)if(drones[i].voice>=0)stopVoice(drones[i].voice);
  nDrones=0;nMunis=0;nParts=0;
  if(pRide>=0)critDismount();pSit=0;PL.crouch=0;
  inCh=1;rtHistOK=0;setFar(240,70);
  PL.x=0;PL.z=KGZ+3.5;PL.y=0;PL.ecam=PL.y+1.62;PL.yaw=0;PL.pitch=0.06;PL.vx=PL.vz=PL.vy=0;PL.grounded=1;PL.surface=0;PL.inTrench=PL.underRoof=PL.hidden=0;PL.mantleOn=0;
  chPrevD=PL.z-KGZ;chGateCD=1.2;chFlash=1;chT=0;flashT=0;
  sndGate();toast("THROUGH THE SLIPGATE",0xffc8a0ff,2.6);
}
static void chLeave(void){
  inCh=0;rtHistOK=0;setFar(82,26);
  const double fx=sin(sgYaw),fz=cos(sgYaw);PL.x=sgX+fx*2.6;PL.z=sgZ+fz*2.6;PL.yaw=sgYaw;PL.pitch=0;PL.vx=PL.vz=PL.vy=0;PL.grounded=1;PL.mantleOn=0;
  PL.y=groundAt(PL.x,PL.z,terrainH(PL.x,PL.z)+0.5);PL.ecam=PL.y+1.62;
  chPrevDH=2.6;chGateCD=1.2;chFlash=1;
  sndGate();{char b[96];snprintf(b,sizeof b,"BACK AT %s",plots[sgPlot].n);toast(b,0xffc8a0ff,2.6);}
}
/* the dacha side: walk through the ring */
static void sgUpdate(double dt){
  if(sgPlot<0)return;chGateCD-=dt;chFlash=maxd(0,chFlash-dt*1.5);
  const double dx=PL.x-sgX,dz=PL.z-sgZ,d=dx*sin(sgYaw)+dz*cos(sgYaw),l=dx*cos(sgYaw)-dz*sin(sgYaw);
  if(chGateCD<=0&&chPrevDH*d<=0&&fabs(l)<1.4&&PL.y<sgY+2.6&&!bRace&&PL.alive)chEnter();
  else chPrevDH=d;
}
static void chUse(void){
  if(chWorld){trUse();return;}
  /* armour, books, chess, fountain, salamanders, bunnies, the gate */
  int bi=-1;double bd=2.8;for(int i=0;i<nKarm;i++){const KArm*a=&karm[i];if(fabs(a->y-PL.y)>2)continue;const double d=hyp2(a->x-PL.x,a->z-PL.z);if(d<bd){bd=d;bi=i;}}
  if(bi>=0){KArm*a=&karm[bi];a->bow=0.9;a->line=(a->line+1+(int)(frand()*3))%NKL;snprintf(chSay,sizeof chSay,"%s",KLINES[a->line]);chSayT=4.5;chSayI=bi;
    sndNoise(0,0.18,FT_BP,2600,3,0.08,0,0);sndNoise(0.12,0.14,FT_BP,3400,3,0.06,0,0);return;}
  if(fabs(PL.y-KFY[1])<2&&hyp2(PL.x-9.6,PL.z)<5.5){snprintf(chSay,sizeof chSay,"%s",KFACTS[kFact%NKF]);kFact++;chSayT=6;chSayI=-2;
    for(int i=0;i<4;i++)sndNoise(i*0.05,0.06,FT_HP,3000,0.7,0.05,0,0);return;}
  if(fabs(PL.y-KFY[2])<2&&hyp2(PL.x-9.6,PL.z)<5){snprintf(chSay,sizeof chSay,"The rings turn by themselves. The little planets hum when you lean close.");chSayT=4;chSayI=-2;
    for(int i=0;i<3;i++)sndTone(i*0.15,0.6,OSC_SINE,523*pow(1.5,i),523*pow(1.5,i),0.04,0,1);return;}
  if(PL.x>22&&PL.x<38&&PL.z>-54&&PL.z<-38&&PL.y<1.5){kChessT=0;snprintf(chSay,sizeof chSay,"The pieces ignore you and play on. Black is winning.");chSayT=3.5;chSayI=-2;return;}
  if(hyp2(PL.x,PL.z-62)<7){score+=5;snprintf(chSay,sizeof chSay,"You toss a coin into the fountain. It falls upward. +5");chSayT=3;chSayI=-2;sndTone(0,0.4,OSC_SINE,1800,2400,0.04,0,0);return;}
  for(int k=0;k<6;k++)if(hyp2(PL.x-kBunny[k][0],PL.z-kBunny[k][1])<3){kBunny[k][2]=0;snprintf(chSay,sizeof chSay,"The topiary rabbit hops. Leaves everywhere.");chSayT=2.5;chSayI=-2;return;}
  if(hyp2(PL.x,PL.z-KGZ)<5){snprintf(chSay,sizeof chSay,"Walk through the ring to go back to the dacha.");chSayT=3;chSayI=-2;return;}
  if(kItUse())return;
  for(int i=0;i<10;i++){const KSal*q=&KSALS[i];if(PL.y<GUF-1&&fabs(q->nx*(PL.x-q->px)+q->nz*(PL.z-q->pz))<3&&hyp2(PL.x-q->px,PL.z-q->pz)<q->range+3){
    snprintf(chSay,sizeof chSay,"\"Nutrisco et extinguo.\" The salamander winks.");chSayT=3;chSayI=-2;sndNoise(0,0.4,FT_LP,600,0.7,0.1,0,0);return;}}
}
static void chUpdate(double dt){
  if(chWorld){trUpdate(dt);return;}
  chT+=dt;chGateCD-=dt;chFlash=maxd(0,chFlash-dt*1.5);chSayT=maxd(0,chSayT-dt);
  /* the gate home */
  {const double d=PL.z-KGZ;if(chGateCD<=0&&chPrevD*d<=0&&fabs(PL.x)<1.4&&PL.y<2.6){chLeave();return;}chPrevD=d;}
  /* armour: patrol, turn their heads to you, straighten up after a bow */
  for(int i=0;i<nKarm;i++){KArm*a=&karm[i];a->bow=maxd(0,a->bow-dt*0.8);
    if(a->patrol){a->t+=dt;const double u=0.5-0.5*cos(a->t*0.25),nx=lerp(a->x0,a->x1,u),nz=lerp(a->z0,a->z1,u);if(hyp2(nx-a->x,nz-a->z)>1e-4)a->yaw=atan2(nx-a->x,nz-a->z);a->x=nx;a->z=nz;
      a->clank-=dt;if(a->clank<=0){a->clank=0.5;const double dd=hyp2(a->x-PL.x,a->z-PL.z);if(dd<14&&fabs(a->y-PL.y)<3)sndNoise(0,0.06,FT_BP,2200+frand()*600,4,0.05*(1-dd/14),clampd(sin(atan2(a->x-PL.x,a->z-PL.z)-PL.yaw),-1,1)*0.7,0);}}
    const double dx=PL.x-a->x,dz=PL.z-a->z,d=hyp2(dx,dz);double want=0;if(d<9&&fabs(PL.y-a->y)<3)want=clampd(wrapA(atan2(dx,dz)-a->yaw),-1.2,1.2);a->hy+=(want-a->hy)*mind(1,dt*3);
    if(d<0.75&&fabs(PL.y-a->y)<1.5){PL.x=a->x+dx/maxd(d,1e-3)*0.75;PL.z=a->z+dz/maxd(d,1e-3)*0.75;}}
  /* chess plays itself */
  for(int k=0;k<16;k++)kps[k].t=mind(1.2,kps[k].t+dt);
  kChessT-=dt;if(kChessT<=0){kChessT=2.6+frand()*1.6;
    for(int tries=0;tries<20;tries++){KPiece*p=&kps[(int)(frand()*16)];int di,dj;
      if(p->kind==2){static const int KN[8][2]={{1,2},{2,1},{-1,2},{-2,1},{1,-2},{2,-1},{-1,-2},{-2,-1}};const int q=(int)(frand()*8);di=KN[q][0];dj=KN[q][1];}
      else{di=(int)(frand()*3)-1;dj=(p->side?-1:1)*((int)(frand()*2));if(!di&&!dj)continue;if(p->kind>=3&&frand()<0.5){di*=2;dj*=2;}}
      const int ni=p->i+di,nj=p->j+dj;if(ni<0||nj<0||ni>7||nj>7||kOcc(ni,nj))continue;
      p->pi=p->i;p->pj=p->j;p->i=ni;p->j=nj;p->t=0;if(hyp2(PL.x-30,PL.z+46)<25)sndNoise(0.95,0.1,FT_BP,700,2,0.08,0,0);break;}}
  /* topiary rabbits hop round their beds */
  for(int k=0;k<6;k++){double*b=kBunny[k];const double was=b[2];b[2]+=dt*1.4;if(b[2]>3.0+k*0.3){b[2]=0;}
    if(was<1&&b[2]<1){const double a=k*2.1+chT*0.3;b[0]+=sin(a)*dt*1.8;b[1]+=cos(a)*dt*1.8;}
    b[0]=b[3]+clampd(b[0]-b[3],-4,4);b[1]=b[4]+clampd(b[1]-b[4],-3,3);}
  /* the white stag walks the park, fades near you and comes back */
  kStagA+=dt*1.4/125;{const double x=sin(kStagA)*125,z=-26+cos(kStagA)*125,d=hyp2(x-PL.x,z-PL.z);kStagFade+=((d<10?0:1)-kStagFade)*mind(1,dt*1.5);}
  /* where you are; new places score */
  kWhereAt(PL.x,PL.y,PL.z,chWhere,sizeof chWhere);
  {uint32_t h=2166136261u;for(const char*p=chWhere;*p;p++)h=(h^(uint8_t)*p)*16777619u;int seen=0;for(int i=0;i<kSeenN;i++)if(kSeen[i]==h)seen=1;
    if(!seen&&kSeenN<64){kSeen[kSeenN++]=h;if(kSeenN>1){score+=25;char b[120];snprintf(b,sizeof b,"%s \xc2\xb7 +25",chWhere);toast(b,0xffffd78a,2.2);}chSeen=kSeenN;}}
  kGalUpdate(dt);
  /* the prompt */
  chPrompt[0]=0;
  {int near=0;for(int i=0;i<nKarm;i++)if(fabs(karm[i].y-PL.y)<2&&hyp2(karm[i].x-PL.x,karm[i].z-PL.z)<2.8)near=1;
    if(near)snprintf(chPrompt,sizeof chPrompt,"*F* talk to the armour");
    else if(fabs(PL.y-KFY[1])<2&&hyp2(PL.x-9.6,PL.z)<5.5)snprintf(chPrompt,sizeof chPrompt,"*F* catch a flying book");
    else if(fabs(PL.y-KFY[2])<2&&hyp2(PL.x-9.6,PL.z)<5)snprintf(chPrompt,sizeof chPrompt,"*F* touch the armillary");
    else if(hyp2(PL.x,PL.z-62)<7)snprintf(chPrompt,sizeof chPrompt,"*F* toss a coin");
    else if(hyp2(PL.x,PL.z-KGZ)<5)snprintf(chPrompt,sizeof chPrompt,"Walk through the ring to go home");
    else kItPrompt();}
  /* sounds: birds outside, a chime now and then */
  birdT-=dt;if(birdT<=0){birdT=rnd(1.2,4);if(PL.y<1||PL.y>20){if(!(fabs(PL.x)<KB&&fabs(PL.z)<KB&&PL.y<20))sndChirp(rnd(-1,1));}}
  PL.hp=mind(100,PL.hp+dt*2);
}
/* ---- drawing ---- */
static void kWaterTri(double ax,double ay,double az,double bx,double by,double bz,double cx,double cy,double cz,double dep){
  const double ux=bx-ax,uy=by-ay,uz=bz-az,vx=cx-ax,vy=cy-ay,vz=cz-az;double nx=uy*vz-uz*vy,ny=uz*vx-ux*vz,nzz=ux*vy-uy*vx;double nl=hyp3(nx,ny,nzz);if(nl==0)nl=1;nx/=nl;ny/=nl;nzz/=nl;if(ny<0){nx=-nx;ny=-ny;nzz=-nzz;}
  const double mx=(ax+bx+cx)/3,my=(ay+by+cy)/3,mz=(az+bz+cz)/3;double ex=mx-CX,ey=my-CY,ez=mz-CZ;double el=hyp3(ex,ey,ez);if(el==0)el=1;ex/=el;ey/=el;ez/=el;
  const double dn=ex*nx+ey*ny+ez*nzz,dk=clampd(dep/1.2,0,1);
  if(MODE==RTM){MCR=lerp(40,18,dk);MCG=lerp(110,70,dk);MCB=lerp(110,86,dk);MA=0.62+0.2*dk;MBL=3;MTWO=1;}
  else{const double ry=ey-2*dn*ny,sp=(ex-2*dn*nx)*LX+ry*LY+(ez-2*dn*nzz)*LZ,fr=0.1+0.9*pow(1+mind(0,dn),4),t=ry>0?sqrt(mind(1,asin(mind(1,ry))/1.25)):0;
    double r=lerp(44,18,dk),g=lerp(130,74,dk),b=lerp(126,92,dk);r=lerp(r,lerp(LFOG[0],LZEN[0],t),fr);g=lerp(g,lerp(LFOG[1],LZEN[1],t),fr);b=lerp(b,lerp(LFOG[2],LZEN[2],t),fr);
    double a=0.7+0.2*dk;const double spec=sp>0?pow(sp,10)*0.5+pow(sp,60)*1.4:0;if(spec>0.01){r+=spec*255;g+=spec*250;b+=spec*230;a=maxd(a,mind(1,spec));}
    if(MODE==3){setWire(60,150,200);}
    MCR=r>255?255:r;MCG=g>255?255:g;MCB=b>255?255:b;MA=a;MBL=3;MTWO=1;}
  camXf(ax,ay,az,0);camXf(bx,by,bz,5);camXf(cx,cy,cz,10);CV[3]=CV[4]=CV[8]=CV[9]=CV[13]=CV[14]=0;tri3(0);
}
static double kWave(double x,double z){return -0.9+0.03*sin(x*0.9+lushT*1.3)+0.025*sin(z*1.1-lushT*1.1)+0.015*sin((x+z)*2.3+lushT*2.1);}
static void kWaterRect(double x0,double z0,double x1,double z1,double cs,double dep){
  const double cx=(x0+x1)/2,cz=(z0+z1)/2,r=hyp2(x1-x0,z1-z0)/2;if(hyp2(cx-CX,cz-CZ)-r>FAR)return;
  for(double x=x0;x<x1-0.01;x+=cs)for(double z=z0;z<z1-0.01;z+=cs){const double xa=mind(x+cs,x1),za=mind(z+cs,z1);if(hyp2(x+cs/2-CX,z+cs/2-CZ)>FAR+cs)continue;
    const double h00=kWave(x,z),h10=kWave(xa,z),h11=kWave(xa,za),h01=kWave(x,za);
    kWaterTri(x,h00,z,xa,h10,z,xa,h11,za,dep);kWaterTri(x,h00,z,xa,h11,za,x,h01,za,dep);}
}
static void chRender(void){
  if(chWorld){trRender();return;}
  if(MODE==3){FR=FG=FB=0;}else if(LUSHY){FR=LFOG[0];FG=LFOG[1];FB=LFOG[2];}else{FR=FOGC[0];FG=FOGC[1];FB=FOGC[2];}
  triCount=0;
  if(LUSHY)lushInit();
  drawSky();memset(zb,0,sizeof(float)*W*H);
  setWire(230,212,160);drawStatics(KSTv,nKST);
  /* the enchanted things */
  const double t=chT;
  setWire(255,220,140);
  for(int i=0;i<nKcand;i++){const double*c=kcand[i];if(hyp3(c[0]-CX,c[1]-CY,c[2]-CZ)>36)continue;const double y=c[1]+0.12*sin(t*1.3+c[3]);static const double WX[3]={0.96,0.94,0.86},FL[3]={1,0.8,0.35},GL[3]={0.22,0.13,0.04};
    part3(mT(c[0],y,c[2]),0,0,0,0.06,0.28,0.06,TX_FLAT,WX);const double fk=1+0.15*sin(t*17+c[3]*7);
    drawMeshO(&M_ICO,mC(2,mT(c[0],y+0.2,c[2]),mS(0.035*fk,0.075*fk,0.035*fk)),DO(.lit=1,.tint=FL));drawMeshO(&M_ICO,mC(2,mT(c[0],y+0.2,c[2]),mS(0.2,0.2,0.2)),DO(.lit=1,.blend=2,.tint=GL));}
  setWire(200,210,230);for(int i=0;i<nKarm;i++)if(hyp2(karm[i].x-CX,karm[i].z-CZ)<45)kDrawArmour(&karm[i]);
  setWire(255,140,60);for(int i=0;i<10;i++)if(hyp2(KSALS[i].px-CX,KSALS[i].pz-CZ)<80)kDrawSal(&KSALS[i],t);
  setWire(240,240,240);if(hyp2(30-CX,-46-CZ)<90)for(int k=0;k<16;k++)kDrawPiece(&kps[k]);
  setWire(200,160,255);if(hyp2(9.6-CX,-CZ)<30)kDrawBooks(t);
  setWire(255,210,90);if(hyp2(9.6-CX,-CZ)<30)kDrawArmillary(t);
  setWire(230,200,150);kDrawOrnithopter(t);
  setWire(160,200,255);if(kStagFade>0.03)kDrawStag(t);
  setWire(255,150,80);kDrawKoi(t);
  setWire(90,200,90);if(hyp2(-CX,62-CZ)<120)kDrawBunnies(t);
  kDrawGalleries(t);
  if(thirdPerson){setWire(255,120,60);drawSoldier();}
  /* water: the moat, the Cosson, the fountain */
  kWaterRect(-84,15,84,40,4.2,0.8);kWaterRect(-84,-92,84,-70,4.2,0.8);kWaterRect(-84,-70,-62,15,4.4,0.8);kWaterRect(62,-70,84,15,4.4,0.8);
  kWaterRect(-260,89,260,103,6.5,1.4);
  {const double cx=0,cz=62;for(int i=0;i<16;i++){const double a0=i*TAU/16,a1=(i+1)*TAU/16;kWaterTri(cx,0.25,cz,cx+sin(a0)*4.6,0.25,cz+cos(a0)*4.6,cx+sin(a1)*4.6,0.25,cz+cos(a1)*4.6,0.5);}}
  if(hyp2(-CX,62-CZ)<120)kDrawFountain(t);
  if(hyp2(-CX,KGZ-CZ)<90){kDrawWisps(t);kGateSwirl(0,0,KGZ,0,t);}
  ruleAim();ruleDrawWorld();if(!thirdPerson&&PL.alive&&ruleOut)drawRuleVM();
  if(MODE==RTM)rtResolve();
  if(LUSHY)drawFlare();
}
/* the dacha side, drawn with PEACE */
static void sgDraw(void){
  if(sgPlot<0||hyp2(sgX-CX,sgZ-CZ)>FAR+5)return;
  kGateSwirl(sgX,sgY,sgZ,sgYaw,peaceT);
  for(int i=0;i<10;i++){const double a=peaceT*0.5+i*0.63,r=2.6+0.6*sin(peaceT+i),y=sgY+0.6+1.8*(0.5+0.5*sin(peaceT*1.2+i*1.9)),f=0.6+0.4*sin(peaceT*5+i);
    cMat(TX_FLAT,190*f,150*f,255*f,1,2,1);kDot(sgX+sin(a)*r,y,sgZ+cos(a)*r,0.06);}
}

/* =====================================================================
 *  THE TALLWOOD (C only). In PEACE a second slipgate, ringed in green
 *  stone, hums behind another dacha. Through it is a forest of giant
 *  trees 300 m tall. Treehouses stand on platforms ringed round their
 *  trunks, joined by rope bridges, a hollow-log tunnel, elevators on
 *  ropes, swinging vines, zip lines, a spiral slide and root stairs.
 *  Strange, happy creatures live up there and go about their business:
 *  each makes something, carries it across the network to trade with a
 *  neighbour and brings the swap home. Every area (each tree and the
 *  forest floor) has its own modular synth making its sound; walk up to
 *  its rack and press F to turn the knobs.
 *  It reuses the Chambord machinery (colliders, statics, the BVH, the
 *  water and the gate): inCh stays 1, chWorld says which world, and
 *  trSwap() swaps the live lists with a stash on the way in and out.
 * ===================================================================== */
#define TRN 8
#define TNL 6
#define TGZ (-70.0)   /* the slipgate home, on the forest floor south of the Grandmother Tree */
#define TPX (-20.0)   /* the Mirror Pond */
#define TPZ 95.0
#define TPR 24.0
#define TNS 56        /* root stair steps, 0.25 m each, up to the low ring */
static const double TLY[TNL]={14,52,96,148,204,262};
static const char*const TLN[TNL]={"THE LOW RING","THE BRANCH RING","THE MARKET RING","THE CLOUD RING","THE SKY RING","THE CROWN RING"};
typedef struct{double x,z,r0;const char*n;int lv,style;double bark[3],leaf[3],wood[3],roof[3];}TTree;
static const TTree TT[TRN]={
  {0,0,17,"THE GRANDMOTHER TREE",0x3f,0,{150,84,60},{52,124,50},{178,126,80},{186,74,58}},
  {125,55,13,"THE LANTERN OAK",0x17,1,{112,88,66},{214,148,44},{164,116,72},{132,66,128}},
  {-128,48,12,"THE MOSSBELL SPRUCE",0x1b,2,{98,88,74},{40,112,104},{150,122,92},{72,132,92}},
  {70,-112,12,"THE HONEYCOMB ASH",0x0d,3,{142,130,112},{132,172,62},{212,164,74},{232,172,44}},
  {-88,-104,12,"THE MUSHROOM TOWER",0x07,4,{122,98,92},{124,96,156},{184,154,124},{204,62,62}},
  {18,168,13,"THE WHISTLING PINE",0x2d,0,{122,82,58},{32,94,62},{170,122,82},{62,92,164}},
  {-205,-55,11,"THE STARGAZER CEDAR",0x29,1,{132,112,102},{124,154,174},{152,132,122},{44,54,116}},
  {200,-50,11,"THE BLOSSOM ELM",0x13,2,{102,82,72},{242,164,194},{192,152,122},{232,124,164}},
};
enum{TE_BRIDGE,TE_LOG,TE_VINE,TE_ZIP,TE_STAIR,TE_LIFT,TE_SLIDE};
typedef struct{int a,ka,b,kb,type;}TConn;
static const TConn TCON[]={
  {0,1,1,1,TE_BRIDGE},{0,3,2,3,TE_BRIDGE},{0,2,3,2,TE_BRIDGE},{0,1,4,1,TE_BRIDGE},{0,5,5,5,TE_BRIDGE},{1,2,5,2,TE_BRIDGE},
  {1,4,7,4,TE_BRIDGE},{2,3,6,3,TE_BRIDGE},{2,1,4,1,TE_BRIDGE},{3,0,7,0,TE_BRIDGE},{3,2,4,2,TE_LOG},
  {0,1,2,1,TE_VINE},{4,2,6,3,TE_VINE},{1,0,7,0,TE_VINE},{5,2,0,2,TE_VINE},{3,3,7,4,TE_VINE},{2,4,6,5,TE_VINE},
  {0,5,7,1,TE_ZIP},{5,3,1,0,TE_ZIP},{6,3,2,0,TE_ZIP},{1,4,3,0,TE_ZIP}};
#define TNC ((int)(sizeof TCON/sizeof TCON[0]))
/* things the creatures make and trade: one per tree, two from the floor */
#define TNI 10
static const char*const TIN[TNI]={"acorn bread","lantern jam","moss cushions","honeycomb","puffball soup","whistle flutes","star charts","blossom tea","glow pebbles","pond pearls"};
static const double TIC[TNI][3]={{0.8,0.55,0.3},{1,0.6,0.15},{0.35,0.7,0.35},{1,0.8,0.2},{0.9,0.85,0.75},{0.6,0.45,0.3},{0.3,0.4,0.9},{1,0.6,0.75},{0.4,1,0.9},{0.95,0.95,1}};
/* the world's pieces */
typedef struct{int t,k;double a,x,y,z,yaw;int style,item;}THouse;
#define TMH 96
static THouse thouse[TMH];static int nTH=0;
typedef struct{int c;double a[2],x[2],y[2],z[2],len,sag;int fl;}TSpan;   /* a bridge, vine or zip: ends 0 and 1 */
static TSpan tspan[TNC];
typedef struct{int t,ns,stop[TNL+1],fl,w[4],gate[TNL+1];double a,cx,cz,sy[TNL+1],per,ph,y,py;int dock;double left;}TLift;
static TLift tlift[TRN];
typedef struct{int side,busy;double sw,swT;}TVineS;
static TVineS tvine[TNC];
static double tStairA[TRN];      /* angle of the top step of each root stair */
static double tSlA,tSlR;         /* the spiral slide round the Mushroom Tower, from the branch ring */
#define TSLT 1.625               /* turns */
typedef struct{double x,y,z,r,g,b,s;}TLamp;
static TLamp*tlamp=NULL;static int nTL=0,capTL=0;
typedef struct{double x,y,z,yaw;int area;}TRack;
static TRack track[TRN+1];
static int trBuilt=0,trMade=0;
static double trT=0;
/* the stash: whichever of Chambord and the Tallwood is not live */
static struct{KCol*col;int n,cap;IList grid[KGN*KGN];Static*st;int nst,capst;BVH bv;}trStash;
static void trSwap(void){
  {KCol*c=kcol;kcol=trStash.col;trStash.col=c;int t=nKcol;nKcol=trStash.n;trStash.n=t;t=capKcol;capKcol=trStash.cap;trStash.cap=t;}
  for(int i=0;i<KGN*KGN;i++){const IList l=kgrid[i];kgrid[i]=trStash.grid[i];trStash.grid[i]=l;}
  {Static*s=KSTv;KSTv=trStash.st;trStash.st=s;int t=nKST;nKST=trStash.nst;trStash.nst=t;t=capKST;capKST=trStash.capst;trStash.capst=t;}
  {const BVH b=bvK;bvK=trStash.bv;trStash.bv=b;}
}
static double trR(int t,double y){const double u=clampd(y/300,0,1);return TT[t].r0*(1-0.6*pow(u,0.8))*(1+0.12*exp(-maxd(y,0)/4));}
static double trRo(int t,int k){return trR(t,TLY[k])+9;}
static void trAt(int t,double r,double a,double*x,double*z){*x=TT[t].x+sin(a)*r;*z=TT[t].z+cos(a)*r;}
static double trAng(int t,double x,double z){return atan2(x-TT[t].x,z-TT[t].z);}
static double trRsi(int t){return TT[t].r0*1.12+0.4;}
static double trRc(int t){return trRo(t,0)+1.9;}
static double trTerr(double x,double z){
  double h=1.4*(vnoise(x/38+3,z/38+7,4401,0)-0.5)+0.6*(vnoise(x/13,z/13,4402,0)-0.5);
  for(int t=0;t<TRN;t++){const double d=hyp2(x-TT[t].x,z-TT[t].z),R=trRc(t)+6;if(d<R+16)h*=kss(R,R+16,d);}
  {const double d=hyp2(x,z-TGZ);if(d<22)h*=kss(10,22,d);}
  {const double d=hyp2(x-TPX,(z-TPZ)*1.3);h-=2.6*kss(TPR+8,TPR-6,d);}
  const double r=hyp2(x,z);if(r>240)h+=5*kss(240,300,r)*(0.5+vnoise(x/30,z/30,4403,0));
  return h;
}
/* ---- building helpers ---- */
static Col3 tcol(int tex,const double*c,double k){return kc(tex,c[0]*k,c[1]*k,c[2]*k);}
static void tSec(int t,double r0,double r1,double a0,double a1,double y0,double y1){
  kAddCol((KCol){.k=3,.x=(float)TT[t].x,.z=(float)TT[t].z,.hx=(float)r0,.hz=(float)r1,.c=(float)a0,.s=(float)a1,.y0=(float)y0,.y1=(float)y1});}
static int tBoxC(double cx,double cz,double hx,double hz,double yaw,double y0,double y1){
  kAddCol((KCol){.k=1,.x=(float)cx,.z=(float)cz,.hx=(float)hx,.hz=(float)hz,.c=(float)cos(yaw),.s=(float)sin(yaw),.y0=(float)y0,.y1=(float)y1});return nKcol-1;}
/* a square prism from a to b, w0 wide at a and w1 at b */
static void tBeam(MB*mb,V3 a,V3 b,double w0,double w1,int tex,Col3 col,int mat){
  double d[3]={b.v[0]-a.v[0],b.v[1]-a.v[1],b.v[2]-a.v[2]};const double l=hyp3(d[0],d[1],d[2]);if(l<1e-6)return;for(int k=0;k<3;k++)d[k]/=l;
  double u[3]={0,1,0};if(fabs(d[1])>0.9){u[0]=1;u[1]=0;}
  double s1[3]={d[1]*u[2]-d[2]*u[1],d[2]*u[0]-d[0]*u[2],d[0]*u[1]-d[1]*u[0]};const double sl=hyp3(s1[0],s1[1],s1[2]);for(int k=0;k<3;k++)s1[k]/=sl;
  const double s2[3]={s1[1]*d[2]-s1[2]*d[1],s1[2]*d[0]-s1[0]*d[2],s1[0]*d[1]-s1[1]*d[0]};
  static const double C[4][2]={{-1,-1},{1,-1},{1,1},{-1,1}};V3 A[4],B[4];
  for(int i=0;i<4;i++){A[i]=V(a.v[0]+(s1[0]*C[i][0]+s2[0]*C[i][1])*w0/2,a.v[1]+(s1[1]*C[i][0]+s2[1]*C[i][1])*w0/2,a.v[2]+(s1[2]*C[i][0]+s2[2]*C[i][1])*w0/2);
    B[i]=V(b.v[0]+(s1[0]*C[i][0]+s2[0]*C[i][1])*w1/2,b.v[1]+(s1[1]*C[i][0]+s2[1]*C[i][1])*w1/2,b.v[2]+(s1[2]*C[i][0]+s2[2]*C[i][1])*w1/2);}
  mbMat=mat;
  for(int i=0;i<4;i++){const int j=(i+1)&3;const double nx=s1[0]*(C[i][0]+C[j][0])+s2[0]*(C[i][1]+C[j][1]),ny=s1[1]*(C[i][0]+C[j][0])+s2[1]*(C[i][1]+C[j][1]),nz=s1[2]*(C[i][0]+C[j][0])+s2[2]*(C[i][1]+C[j][1]);
    mbQuadN(mb,A[i],A[j],B[j],B[i],tex,col,V(nx,ny,nz),0);}
  mbQuadN(mb,B[0],B[1],B[2],B[3],tex,col,V(d[0],d[1],d[2]),0);
  mbMat=0;
}
/* a lumpy ellipsoid: leaf clumps, mushroom caps, domes (lower half skipped when half) */
static void tBlob(MB*mb,double cx,double cy,double cz,double rx,double ry,double rz,int lon,int lat,double bump,int seed,int tex,Col3 col,int mat,int half){
  #define BP(i,j) blobP[(j)*(lon+1)+(i)]
  V3 blobP[(24+1)*(14+1)];if(lon>24)lon=24;if(lat>14)lat=14;
  for(int j=0;j<=lat;j++)for(int i=0;i<=lon;i++){const double th=(half?0.5:1.0)*M_PI*j/lat,ph=TAU*(i%lon)/lon;const double k=1+bump*(hash2(i%lon,j,seed)-0.5)*(j>0&&j<lat);
    BP(i,j)=V(cx+sin(th)*sin(ph)*rx*k,cy+cos(th)*ry*k,cz+sin(th)*cos(ph)*rz*k);}
  mbMat=mat;
  for(int j=0;j<lat;j++)for(int i=0;i<lon;i++){V3 a=BP(i,j),b=BP(i+1,j),c=BP(i+1,j+1),d=BP(i,j+1);const V3 n=V((a.v[0]+c.v[0])/2-cx,(a.v[1]+c.v[1])/2-cy,(a.v[2]+c.v[2])/2-cz);
    const double sh=0.86+0.28*hash2(i,j,seed+1);const Col3 cc=CL(col.r*sh,col.g*sh,col.b*sh);
    if(j==0)mbTri(mb,a,c,d,tex,cc,7,0,&n,NULL);else mbQuadN(mb,a,b,c,d,tex,cc,n,0);}
  if(half){V3 n=V(0,-1,0);for(int i=0;i<lon;i++)mbTri(mb,V(cx,cy,cz),BP(i,lat),BP(i+1,lat),tex,col,7,0,&n,NULL);}
  mbMat=0;
  #undef BP
}
static void tLamp(double x,double y,double z,double r,double g,double b,double s){
  if(nTL==capTL){capTL=capTL?capTL*2:512;tlamp=realloc(tlamp,sizeof(TLamp)*capTL);}tlamp[nTL++]=(TLamp){x,y,z,r,g,b,s};}
/* ---- reservations: which angles of each ring are taken ---- */
#define TRES 48
static double tres[TRN][TNL+1][TRES][2];static int ntres[TRN][TNL+1];  /* level TNL = the forest floor round the tree */
static void tReserve(int t,int k,double a,double hw){if(ntres[t][k]<TRES){tres[t][k][ntres[t][k]][0]=a;tres[t][k][ntres[t][k]][1]=hw;ntres[t][k]++;}}
static double tClear(int t,int k,double a,double hw){double m=1e9;for(int i=0;i<ntres[t][k];i++)m=mind(m,fabs(wrapA(a-tres[t][k][i][0]))-tres[t][k][i][1]-hw);return m;}
/* the free angle with the most room, near pref if it has room there */
static double tFree(int t,int k,double hw,double pref){double best=pref,bc=-1e9;
  for(int i=0;i<180;i++){const double a=pref+i*TAU/180,c=tClear(t,k,a,hw)-0.02*fabs(wrapA(a-pref));if(c>bc){bc=c;best=a;}}return wrapA(best);}
static int tmini(int a,int b){return a<b?a:b;}
static int tHas(int t,int k){return (TT[t].lv>>k)&1;}
/* ---- the trees ---- */
static void tTrunk(int t){
  const TTree*T=&TT[t];const int S=28;
  for(int part=0;part<5;part++){MB mb;mbInit(&mb,32);
    for(int j=part*10;j<part*10+10;j++){const double y0=j*6.0,y1=y0+6;
      for(int i=0;i<S;i++){const double a0=i*TAU/S,a1=(i+1)*TAU/S,am=(a0+a1)/2;
        #define TRV(ii,jj,a,y) V(T->x+sin(a)*trR(t,y)*(1+0.07*(hash2((ii)%S,jj,t*31+7)-0.5)),y,T->z+cos(a)*trR(t,y)*(1+0.07*(hash2((ii)%S,jj,t*31+7)-0.5)))
        const double sh=0.85+0.25*hash2(i,j,t*31+8);mbMat=KM_BARK;
        mbQuadN(&mb,TRV(i,j,a0,y0),TRV(i+1,j,a1,y0),TRV(i+1,j+1,a1,y1),TRV(i,j+1,a0,y1),TX_BARK,tcol(TX_BARK,T->bark,sh),V(sin(am),0.05,cos(am)),0);
        if(j==49){mbTri(&mb,TRV(i,j+1,a0,y1),TRV(i+1,j+1,a1,y1),V(T->x,y1+22,T->z),TX_BARK,tcol(TX_BARK,T->bark,sh*0.9),7,0,&(V3){{sin(am),0.4,cos(am)}},NULL);}
        #undef TRV
      }
      kCylCol(T->x,T->z,trR(t,y0)*0.985,y0,y1);}
    mbMat=0;kAdd(&mb);}
  /* buttress roots, clear of the stair, the lift and the paths */
  {MB mb;mbInit(&mb,32);for(int i=0;i<9;i++){const double a=i*TAU/9+t;if(tClear(t,TNL,a,0.12)<0)continue;
      const double r0=T->r0,len=r0*(0.7+0.3*hash2(i,t,4411));double x0,z0,x1,z1;trAt(t,r0*0.9,a,&x0,&z0);trAt(t,r0*0.9+len,a,&x1,&z1);
      tBeam(&mb,V(x0,6.5,z0),V(x1,-0.2,z1),2.6,0.9,TX_BARK,tcol(TX_BARK,T->bark,0.9),KM_BARK);
      double cx,cz;trAt(t,r0*0.9+len*0.45,a,&cx,&cz);tBoxC(cx,cz,0.7,len*0.45,a,-1,2.6);}
    kAdd(&mb);}
  /* branches and the crown; a branch never crosses a ring */
  for(int part=0;part<3;part++){MB mb;mbInit(&mb,32);
    for(int b=part;b<15;b+=3){double hb=120+12*b+8*hash2(b,t,4412);int bad=1;
      for(int tries=0;tries<6&&bad;tries++){bad=0;for(int k=0;k<TNL;k++)if(tHas(t,k)&&hb>TLY[k]-24&&hb<TLY[k]+5)bad=1;if(bad)hb+=7;}
      if(bad||hb>290)continue;
      const double ab=b*2.39996+t*1.3,len=34+30*hash2(b,t,4413),rise=12+16*hash2(b,t,4414),rb=trR(t,hb);
      double x0,z0,x1,z1,xm,zm;trAt(t,rb*0.6,ab,&x0,&z0);trAt(t,rb+len,ab,&x1,&z1);trAt(t,rb+len*0.55,ab+0.08,&xm,&zm);
      const Col3 bc=tcol(TX_BARK,T->bark,0.95);
      tBeam(&mb,V(x0,hb,z0),V(xm,hb+rise*0.4,zm),rb*0.5,rb*0.26,TX_BARK,bc,KM_BARK);tBeam(&mb,V(xm,hb+rise*0.4,zm),V(x1,hb+rise,z1),rb*0.26,1.2,TX_BARK,bc,KM_BARK);
      const double R=13+9*hash2(b,t,4415);tBlob(&mb,x1,hb+rise+R*0.25,z1,R,R*0.62,R,10,6,0.35,t*100+b,TX_LEAF,tcol(TX_LEAF,T->leaf,0.85+0.3*hash2(b,t,4416)),KM_LAWN,0);
      tBlob(&mb,xm,hb+rise*0.4+R*0.35,zm,R*0.6,R*0.4,R*0.6,8,5,0.35,t*100+b+50,TX_LEAF,tcol(TX_LEAF,T->leaf,0.8),KM_LAWN,0);}
    kAdd(&mb);}
  {MB mb;mbInit(&mb,32);const double cr=30+T->r0;
    tBlob(&mb,T->x,312,T->z,cr,cr*0.62,cr,14,8,0.3,t*100+90,TX_LEAF,tcol(TX_LEAF,T->leaf,1),KM_LAWN,0);
    for(int i=0;i<5;i++){const double a=i*TAU/5+t*0.7;double x,z;trAt(t,cr*0.75,a,&x,&z);tBlob(&mb,x,292+6*hash2(i,t,4417),z,cr*0.55,cr*0.4,cr*0.55,10,6,0.35,t*100+91+i,TX_LEAF,tcol(TX_LEAF,T->leaf,0.85),KM_LAWN,0);}
    kAdd(&mb);}
  /* hanging vines off the branches, for looks */
  {MB mb;mbInit(&mb,32);const Col3 vc=kc(TX_LEAF,40,96,44);
    for(int i=0;i<14;i++){const double a=i*2.1+t,r=trR(t,150)+12+40*hash2(i,t,4418),top=150+120*hash2(i,t,4419),L=25+45*hash2(i,t,4420);double x,z;trAt(t,r,a,&x,&z);
      int clash=0;for(int k=0;k<TNL;k++)if(tHas(t,k)&&TLY[k]<top&&TLY[k]>top-L&&r<trRo(t,k)+3)clash=1;if(clash)continue;
      for(int s=0;s<2;s++){const double c=s?0.5:0,dx=sin(a+M_PI/2+c)*0.35,dz=cos(a+M_PI/2+c)*0.35;
        mbQuadN(&mb,V(x-dx,top,z-dz),V(x+dx,top,z+dz),V(x+dx*0.4,top-L,z+dz*0.4),V(x-dx*0.4,top-L,z-dz*0.4),TX_LEAF,vc,V(dz,0,-dx),1);}}
    kAdd(&mb);}
}
/* the ring platform round a trunk at level k: plank deck on struts, a railing with gaps where things leave */
static void tRing(int t,int k){
  const TTree*T=&TT[t];const double y=TLY[k],rt=trR(t,y),ri=rt-0.5,ro=rt+9;const int S=40;
  const Col3 dk=tcol(TX_PLANK,T->wood,1),dd=tcol(TX_PLANK,T->wood,0.6),rl=tcol(TX_PLANK,T->wood,0.8);
  double h0=0,h1=0;const double rsi=trRsi(t),rso=rsi+3.2;
  if(k==0){const double da=0.75/((rsi+rso)/2);h1=tStairA[t]+0.04;h0=tStairA[t]-12*da;}
  MB mb;mbInit(&mb,32);
  for(int i=0;i<S;i++){const double a0=i*TAU/S,a1=(i+1)*TAU/S,am=(a0+a1)/2;
    const int hole=k==0&&fabs(wrapA(am-(h0+h1)/2))<(h1-h0)/2+TAU/S*0.5;
    double rr[2][2]={{ri,ro},{0,0}};int nr=1;if(hole){rr[0][0]=rso+0.05;if(rsi-0.05-ri>0.6){rr[1][0]=ri;rr[1][1]=rsi-0.05;nr=2;}}
    for(int q=0;q<nr;q++){const double r0=rr[q][0],r1=rr[q][1];
      #define RP(r,a,yy) V(T->x+sin(a)*(r),yy,T->z+cos(a)*(r))
      mbMat=KM_PARQ;mbQuadN(&mb,RP(r0,a0,y),RP(r1,a0,y),RP(r1,a1,y),RP(r0,a1,y),TX_PLANK,dk,V(0,1,0),0);
      mbMat=0;mbQuadN(&mb,RP(r0,a0,y-0.5),RP(r1,a0,y-0.5),RP(r1,a1,y-0.5),RP(r0,a1,y-0.5),TX_PLANK,dd,V(0,-1,0),0);
      mbQuadN(&mb,RP(r1,a0,y-0.5),RP(r1,a1,y-0.5),RP(r1,a1,y),RP(r1,a0,y),TX_PLANK,dd,V(sin(am),0,cos(am)),0);
      if(q==0&&hole)mbQuadN(&mb,RP(r0,a0,y-0.5),RP(r0,a1,y-0.5),RP(r0,a1,y),RP(r0,a0,y),TX_PLANK,dd,V(-sin(am),0,-cos(am)),0);
      tSec(t,r0,r1,a0,a1,y-0.5,y);}
    /* railing, unless something leaves here */
    if(tClear(t,k,am,(TAU/S)*0.5)>0){
      double px,pz;trAt(t,ro-0.12,a0,&px,&pz);mbMat=KM_CARVE;mbBox(&mb,px-0.09,y,pz-0.09,px+0.09,y+1.15,pz+0.09,TX_PLANK,rl,"b");
      tBeam(&mb,RP(ro-0.12,a0,y+1.1),RP(ro-0.12,a1,y+1.1),0.14,0.14,TX_PLANK,rl,KM_PARQ);tBeam(&mb,RP(ro-0.12,a0,y+0.55),RP(ro-0.12,a1,y+0.55),0.06,0.06,TX_PLANK,rl,0);
      tSec(t,ro-0.3,ro,a0,a1,y,y+1.15);
      if(i%3==1){double lx,lz;trAt(t,ro-0.12,am,&lx,&lz);tLamp(lx,y+1.6,lz,1,0.78,0.38,0.16);tBeam(&mb,V(lx,y+1.15,lz),V(lx,y+1.48,lz),0.03,0.03,TX_FLAT,CL(0.2,0.2,0.2),0);}}
    #undef RP
  }
  /* struts under the deck */
  for(int i=0;i<10;i++){const double a=(i+0.5)*TAU/10;double x0,z0,x1,z1;trAt(t,rt*0.97,a,&x0,&z0);trAt(t,ro-1.2,a,&x1,&z1);
    tBeam(&mb,V(x0,y-8,z0),V(x1,y-0.45,z1),0.5,0.35,TX_PLANK,dd,KM_PARQ);}
  kAdd(&mb);
}
/* the root stair: a helix of wedge steps round the trunk from the floor up to the low ring */
static void tStair(int t){
  const TTree*T=&TT[t];const double rsi=trRsi(t),rso=rsi+3.2,da=0.75/((rsi+rso)/2),a0=tStairA[t]-TNS*da;
  MB mb;mbInit(&mb,32);const Col3 sc=tcol(TX_PLANK,T->wood,0.9),bc=tcol(TX_BARK,T->bark,0.8);
  for(int j=0;j<TNS;j++){const double top=(j+1)*0.25,a=a0+j*da;
    kWedge(&mb,T->x,T->z,rsi,rso,a,a+da*1.04,top-0.22,top,TX_PLANK,sc,KM_PARQ);tSec(t,rsi,rso,a,a+da,top-0.28,top);
    if(j%3==0){double x,z;trAt(t,rso-0.15,a,&x,&z);mbBox(&mb,x-0.07,top,z-0.07,x+0.07,top+1.1,z+0.07,TX_PLANK,sc,"b");}
    if(j%2==0){double x,z;trAt(t,rso-0.2,a,&x,&z);if(top>1)tBeam(&mb,V(x,0,z),V(x,top-0.22,z),0.35,0.3,TX_BARK,bc,KM_BARK);}}
  for(int j=0;j<TNS-1;j+=3){double xa,za,xb,zb;trAt(t,rso-0.15,a0+j*da,&xa,&za);trAt(t,rso-0.15,a0+tmini(j+3,TNS-1)*da,&xb,&zb);
    tBeam(&mb,V(xa,(j+1)*0.25+1.05,za),V(xb,(tmini(j+3,TNS-1)+1)*0.25+1.05,zb),0.08,0.08,TX_PLANK,sc,0);}
  kAdd(&mb);
}
/* a treehouse on a ring at angle a (its door faces the trunk) */
static void tHouseBuild(MB*mb,const TTree*T,double x,double y,double z,double a,int style,int item,int seed){
  const double ox=sin(a),oz=cos(a),tx=cos(a),tz=-sin(a);const int t=seed%97,k=seed/97;
  const Col3 wc=tcol(TX_PLANK,T->wood,1.05),rc=tcol(TX_FLAT,T->roof,1),dc=kc(TX_FLAT,70,46,32),win=kc(TX_FLAT,255,214,120);
  double hd=1.8;
  switch(style){
  case 0:{ /* cottage: plank walls, a pitched shingle roof, a round door and a chimney */
    kOBox(mb,x,z,2.3,1.8,a,y,y+2.9,TX_PLANK,wc,KM_PARQ,1);
    const double ry=y+2.9;mbMat=KM_SLATE;
    #define HP(lt,lr,yy) V(x+tx*(lt)+ox*(lr),yy,z+tz*(lt)+oz*(lr))
    mbQuadN(mb,HP(-2.6,-2.2,ry),HP(2.6,-2.2,ry),HP(2.6,0,ry+1.9),HP(-2.6,0,ry+1.9),TX_FLAT,rc,V(-ox,1,-oz),0);
    mbQuadN(mb,HP(-2.6,2.2,ry),HP(2.6,2.2,ry),HP(2.6,0,ry+1.9),HP(-2.6,0,ry+1.9),TX_FLAT,rc,V(ox,1,oz),0);
    mbMat=KM_PARQ;mbTri(mb,HP(-2.3,-1.8,ry),HP(-2.3,1.8,ry),HP(-2.3,0,ry+1.6),TX_PLANK,wc,7,0,&(V3){{-tx,0,-tz}},NULL);mbTri(mb,HP(2.3,-1.8,ry),HP(2.3,1.8,ry),HP(2.3,0,ry+1.6),TX_PLANK,wc,7,0,&(V3){{tx,0,tz}},NULL);mbMat=0;
    {const V3 c=HP(1.2,0.8,ry);mbBox(mb,c.v[0]-0.25,ry,c.v[2]-0.25,c.v[0]+0.25,ry+2.6,c.v[2]+0.25,TX_BRICK,kc(TX_BRICK,150,80,60),"b");}
    for(int s=-1;s<=1;s+=2){const V3 c=HP(s*2.32,0,y+1.7);kOBox(mb,c.v[0],c.v[2],0.04,0.45,a,y+1.3,y+2.1,TX_FLAT,win,0,0);}
    #undef HP
    break;}
  case 1:{ /* lantern pod: a round house under a tall cone, lit windows all round */
    hd=2.1;kCyl(mb,x,z,y,y+3.2,2.1,2.1,12,TX_PLANK,wc,KM_PARQ,0);kCylCol(x,z,2.1,y,y+3.2);
    kCyl(mb,x,z,y+3.2,y+6.4,2.6,0.1,12,TX_FLAT,rc,KM_SLATE,1);
    for(int i=0;i<4;i++){const double b=a+M_PI/4+i*M_PI/2;tLamp(x+sin(b)*2.15,y+1.9,z+cos(b)*2.15,1,0.75,0.3,0.28);}
    tLamp(x,y+6.7,z,1,0.85,0.4,0.22);break;}
  case 2:{ /* moss hut: round walls under a mossy dome */
    hd=2.0;kCyl(mb,x,z,y,y+2.6,2.0,2.0,12,TX_PLANK,wc,KM_PARQ,0);kCylCol(x,z,2.0,y,y+2.6);
    tBlob(mb,x,y+2.5,z,2.5,1.9,2.5,12,5,0.25,t*1000+k*10+(int)(a*7),TX_LEAF,tcol(TX_LEAF,T->leaf,0.9),KM_LAWN,1);
    tBlob(mb,x+ox*0.3,y+4.5,z+oz*0.3,0.5,0.6,0.5,6,4,0.2,7,TX_FLAT,rc,0,0);break;}
  case 3:{ /* honey hall: hexagonal, golden, a little cone on top */
    hd=2.1;kCyl(mb,x,z,y,y+3.0,2.3,2.3,6,TX_FLAT,tcol(TX_FLAT,T->roof,1),KM_CARVE,0);kCylCol(x,z,2.2,y,y+3.0);
    kCyl(mb,x,z,y+3.0,y+3.3,2.6,2.6,6,TX_PLANK,wc,KM_PARQ,1);kCyl(mb,x,z,y+3.3,y+5.2,2.2,0.3,6,TX_FLAT,tcol(TX_FLAT,T->roof,0.75),KM_SLATE,1);
    tLamp(x-ox*2.3,y+2.2,z-oz*2.3,1,0.8,0.2,0.18);break;}
  default:{ /* mushroom house: a pale stem with a door, a big spotted cap */
    hd=1.7;kCyl(mb,x,z,y,y+3.0,1.7,1.5,12,TX_FLAT,kc(TX_FLAT,236,226,206),KM_CARVE,0);kCylCol(x,z,1.7,y,y+3.0);
    const Col3 cc=tcol(TX_FLAT,T->roof,1);tBlob(mb,x,y+2.8,z,3.4,2.0,3.4,14,5,0.12,t*1000+k*10+(int)(a*7),TX_FLAT,cc,KM_GILT,1);
    for(int i=0;i<7;i++){const double b=i*0.9+a,rr=1.2+1.6*hash2(i,k,4431);tBlob(mb,x+sin(b)*rr,y+2.8+2.0*sqrt(maxd(0,1-rr*rr/11.6))-0.05,z+cos(b)*rr,0.32,0.12,0.32,6,3,0,1,TX_FLAT,kc(TX_FLAT,250,246,236),0,0);}
    tLamp(x-ox*1.75,y+2.4,z-oz*1.75,0.6,0.9,1,0.16);break;}
  }
  /* round door, an awning and a shop counter with its goods, toward the trunk */
  {const double dx=x-ox*(hd+0.03),dz=z-oz*(hd+0.03);kOBox(mb,dx,dz,0.55,0.03,a,y,y+1.9,TX_FLAT,dc,KM_PARQ,0);
    tBlob(mb,dx,y+1.9,dz,0.55,0.4,0.05,8,3,0,1,TX_FLAT,dc,0,1);
    const double cx=x-ox*(hd+0.75)+tx*1.3,cz=z-oz*(hd+0.75)+tz*1.3;kTable(mb,cx,cz,y,0.55,0.3);
    for(int i=0;i<4;i++)kBox(mb,cx-0.4+i*0.24,y+0.82,cz-0.12,cx-0.24+i*0.24,y+0.98+0.06*(i&1),cz+0.12,TX_FLAT,kc(TX_FLAT,TIC[item][0]*235,TIC[item][1]*235,TIC[item][2]*235),0,0);
    const Col3 aw=(t+k)&1?kc(TX_FLAT,220,70,60):kc(TX_FLAT,70,120,200);mbMat=KM_WEAVE;
    mbQuadN(mb,V(x-ox*hd+tx*1.6,y+2.5,z-oz*hd+tz*1.6),V(x-ox*hd-tx*1.6,y+2.5,z-oz*hd-tz*1.6),V(x-ox*(hd+1.3)-tx*1.6,y+2.1,z-oz*(hd+1.3)-tz*1.6),V(x-ox*(hd+1.3)+tx*1.6,y+2.1,z-oz*(hd+1.3)+tz*1.6),TX_FLAT,aw,V(-ox,1,-oz),1);mbMat=0;}
}
/* ---- bridges, the log, vines and zip lines ---- */
static double tSpanY(const TSpan*s,double u){return lerp(s->y[0],s->y[1],u)-s->sag*4*u*(1-u);}
static void tSpanPt(const TSpan*s,double u,double*x,double*y,double*z){*x=lerp(s->x[0],s->x[1],u);*z=lerp(s->z[0],s->z[1],u);*y=tSpanY(s,u);}
static void tSpans(void){
  for(int c=0;c<TNC;c++){const TConn*C=&TCON[c];TSpan*s=&tspan[c];s->c=c;
    s->a[0]=trAng(C->a,TT[C->b].x,TT[C->b].z);s->a[1]=trAng(C->b,TT[C->a].x,TT[C->a].z);
    const int br=C->type==TE_BRIDGE||C->type==TE_LOG;const double in=br?0.4:0.7;
    trAt(C->a,trRo(C->a,C->ka)-in,s->a[0],&s->x[0],&s->z[0]);trAt(C->b,trRo(C->b,C->kb)-in,s->a[1],&s->x[1],&s->z[1]);
    s->y[0]=TLY[C->ka];s->y[1]=TLY[C->kb];s->len=hyp2(s->x[1]-s->x[0],s->z[1]-s->z[0]);
    s->sag=C->type==TE_BRIDGE?0.022*s->len:C->type==TE_VINE?mind(0.16*s->len,mind(s->y[0],s->y[1])-5):C->type==TE_ZIP?0.035*s->len:0;
    if(C->type==TE_VINE)tvine[c].side=0;}
}
static void tSpanBuild(int c){
  const TConn*C=&TCON[c];const TSpan*s=&tspan[c];const TTree*T=&TT[C->a];
  const double ux=(s->x[1]-s->x[0])/s->len,uz=(s->z[1]-s->z[0])/s->len,px=-uz,pz=ux,yaw=atan2(-uz,ux);
  MB mb;mbInit(&mb,32);
  if(C->type==TE_BRIDGE||C->type==TE_LOG){
    const int n=(int)ceil(s->len/2.0);const Col3 pk=tcol(TX_PLANK,T->wood,1),pk2=tcol(TX_PLANK,T->wood,0.82),rp=kc(TX_FLAT,150,120,80);
    for(int i=0;i<n;i++){const double u0=(double)i/n,u1=(double)(i+1)/n,um=(u0+u1)/2;double x,y,z;tSpanPt(s,um,&x,&y,&z);
      kOBox(&mb,x,z,s->len/n/2+0.04,1.15,yaw,y-0.18,y,TX_PLANK,(i&1)?pk:pk2,KM_PARQ,1);
      for(int sd=-1;sd<=1;sd+=2)tBoxC(x+px*sd*1.2,z+pz*sd*1.2,s->len/n/2,0.08,yaw,y,y+1.2);
      if(C->type==TE_BRIDGE&&i%2==0)for(int sd=-1;sd<=1;sd+=2){const double qx=x+px*sd*1.2,qz=z+pz*sd*1.2;mbBox(&mb,qx-0.06,y,qz-0.06,qx+0.06,y+1.2,qz+0.06,TX_PLANK,pk2,"b");}}
    if(C->type==TE_BRIDGE)for(int sd=-1;sd<=1;sd+=2)for(int h=0;h<2;h++){const double hy=h?1.15:0.6;
      for(int i=0;i<n;i+=2){const int j=i+2<n?i+2:n;double x0,y0,z0,x1,y1,z1;tSpanPt(s,(double)i/n,&x0,&y0,&z0);tSpanPt(s,(double)j/n,&x1,&y1,&z1);
        tBeam(&mb,V(x0+px*sd*1.2,y0+hy,z0+pz*sd*1.2),V(x1+px*sd*1.2,y1+hy,z1+pz*sd*1.2),0.07,0.07,TX_FLAT,rp,0);}}
    if(C->type==TE_LOG){ /* the hollow log: a tube of bark round the deck, glow mushrooms inside */
      const int SG=12;const double R=2.5,cy=s->y[0]+0.9;const Col3 bk=tcol(TX_BARK,TT[C->b].bark,0.8),in=kc(TX_PLANK,120,86,60);
      for(int i=0;i<n;i++){const double u0=(double)i/n,u1=(double)(i+1)/n;
        for(int g=0;g<SG;g++){const double b0=g*TAU/SG,b1=(g+1)*TAU/SG,bm=(b0+b1)/2;if(sin(bm)< -0.85)continue;
          #define LP(u,b) V(lerp(s->x[0],s->x[1],u)+px*cos(b)*R,cy+sin(b)*R,lerp(s->z[0],s->z[1],u)+pz*cos(b)*R)
          mbMat=KM_BARK;mbQuadN(&mb,LP(u0,b0),LP(u1,b0),LP(u1,b1),LP(u0,b1),TX_BARK,bk,V(px*cos(bm),sin(bm),pz*cos(bm)),0);
          mbMat=0;mbQuadN(&mb,LP(u0,b0),LP(u1,b0),LP(u1,b1),LP(u0,b1),TX_PLANK,in,V(-px*cos(bm),-sin(bm),-pz*cos(bm)),0);
          #undef LP
        }
        if(i%4==2){double x,y,z;tSpanPt(s,(u0+u1)/2,&x,&y,&z);const int sd=(i/4)&1?1:-1;tLamp(x+px*sd*1.6,y+0.5,z+pz*sd*1.6,0.4,1,0.8,0.2);
          tBlob(&mb,x+px*sd*1.7,y+0.35,z+pz*sd*1.7,0.35,0.18,0.35,6,3,0,i,TX_FLAT,kc(TX_FLAT,120,255,210),0,1);}}}
  }else if(C->type==TE_ZIP){ /* a post at each end; the cable sags between them */
    const Col3 pc=tcol(TX_BARK,T->bark,0.9),cb=kc(TX_FLAT,60,60,64);
    for(int e=0;e<2;e++){const double ex=s->x[e]+(e?-ux:ux)*0.6,ez=s->z[e]+(e?-uz:uz)*0.6,ey=s->y[e];
      tBeam(&mb,V(ex,ey-1,ez),V(ex,ey+4.2,ez),0.35,0.3,TX_BARK,pc,KM_BARK);tBeam(&mb,V(ex-px*0.8,ey+3.9,ez-pz*0.8),V(ex+px*0.8,ey+3.9,ez+pz*0.8),0.25,0.25,TX_BARK,pc,KM_BARK);}
    const int n=24;for(int i=0;i<n;i++){const double u0=(double)i/n,u1=(double)(i+1)/n;
      tBeam(&mb,V(lerp(s->x[0],s->x[1],u0),lerp(s->y[0]+3.4,s->y[1]+2.6,u0)-s->sag*4*u0*(1-u0),lerp(s->z[0],s->z[1],u0)),
                V(lerp(s->x[0],s->x[1],u1),lerp(s->y[0]+3.4,s->y[1]+2.6,u1)-s->sag*4*u1*(1-u1),lerp(s->z[0],s->z[1],u1)),0.06,0.06,TX_FLAT,cb,0);}
  }else{ /* a vine: a knot of leaves high above where it hangs from */
    double ax=(s->x[0]+s->x[1])/2,az=(s->z[0]+s->z[1])/2;const double ay=maxd(s->y[0],s->y[1])+30+0.22*s->len;
    tBlob(&mb,ax,ay+4,az,9,6,9,10,5,0.4,c*7,TX_LEAF,kc(TX_LEAF,50,120,50),KM_LAWN,0);
    for(int e=0;e<2;e++){double x,z;trAt(e?C->b:C->a,trRo(e?C->b:C->a,e?C->kb:C->ka)-0.3,s->a[e],&x,&z);const double y=s->y[e];
      tBeam(&mb,V(x,y,z),V(x,y+2.6,z),0.22,0.16,TX_BARK,tcol(TX_BARK,TT[e?C->b:C->a].bark,0.8),0);tLamp(x,y+2.8,z,0.5,1,0.4,0.14);}
  }
  kAdd(&mb);
}
/* ---- elevators: a car on a rope up a guide shaft beside the trunk, calling at every ring ---- */
#define TLDW 3.5   /* seconds at each stop */
#define TLV 11.0   /* average speed between stops, m/s */
static void tLiftSetup(int t){
  TLift*L=&tlift[t];L->t=t;L->ns=0;L->sy[L->ns]=0.2;L->stop[L->ns++]=-1;
  for(int k=0;k<TNL;k++)if(tHas(t,k)){L->sy[L->ns]=TLY[k];L->stop[L->ns++]=k;}
  trAt(t,trRc(t),L->a,&L->cx,&L->cz);
  L->per=0;for(int i=0;i<2*(L->ns-1);i++){const int a=i<L->ns-1?i:2*(L->ns-1)-i,b=i<L->ns-1?i+1:2*(L->ns-1)-i-1;L->per+=TLDW+maxd(4,fabs(L->sy[b]-L->sy[a])/TLV);}
  L->ph=hash2(t,1,4441)*L->per;L->y=L->py=L->sy[0];L->dock=0;
}
static double tLiftAt(const TLift*L,double time,int*dock,double*left){
  double u=fmod(time+L->ph,L->per);
  for(int i=0;i<2*(L->ns-1);i++){const int a=i<L->ns-1?i:2*(L->ns-1)-i,b=i<L->ns-1?i+1:2*(L->ns-1)-i-1;const double M=maxd(4,fabs(L->sy[b]-L->sy[a])/TLV);
    if(u<TLDW){*dock=a;*left=TLDW-u;return L->sy[a];}u-=TLDW;
    if(u<M){*dock=-1;*left=0;const double e=u/M,s=e*e*(3-2*e);return lerp(L->sy[a],L->sy[b],s);}u-=M;}
  *dock=0;*left=0;return L->sy[0];
}
static void tLiftBuild(int t){
  TLift*L=&tlift[t];const TTree*T=&TT[t];const double a=L->a,ox=sin(a),oz=cos(a),tx=cos(a),tz=-sin(a),rc=trRc(t),top=L->sy[L->ns-1];
  MB mb;mbInit(&mb,32);const Col3 pk=tcol(TX_PLANK,T->wood,0.95),bk=tcol(TX_BARK,T->bark,0.85),ir=kc(TX_FLAT,70,66,62);
  /* jetties out to the shaft, with a gate that only opens when the car is there */
  for(int i=1;i<L->ns;i++){const int k=L->stop[i];const double y=TLY[k],r0=trRo(t,k)-0.4,r1=rc-1.8;
    if(r1-r0>0.05){const double rm=(r0+r1)/2;double x,z;trAt(t,rm,a,&x,&z);kOBox(&mb,x,z,1.8,(r1-r0)/2,a,y-0.3,y,TX_PLANK,pk,KM_PARQ,1);
      for(int sd=-1;sd<=1;sd+=2)if(r1-r0>0.6){tBoxC(x+tx*sd*1.85,z+tz*sd*1.85,0.08,(r1-r0)/2,a,y,y+1.15);kOBox(&mb,x+tx*sd*1.85,z+tz*sd*1.85,0.06,(r1-r0)/2,a,y+1.0,y+1.12,TX_PLANK,pk,0,0);}}
    double gx,gz;trAt(t,r1-0.05,a,&gx,&gz);L->gate[i]=tBoxC(gx,gz,1.8,0.06,a,y,y+1.2);}
  L->gate[0]=-1;
  /* guide rails, the beam and wheel at the top */
  for(int sd=-1;sd<=1;sd+=2){double x,z;trAt(t,rc+1.95,a,&x,&z);x+=tx*sd*1.9;z+=tz*sd*1.9;tBeam(&mb,V(x,-0.5,z),V(x,top+9,z),0.22,0.22,TX_FLAT,ir,0);kCylCol(x,z,0.15,-0.5,top+9);}
  {double x0,z0;trAt(t,trR(t,top+9)*0.9,a,&x0,&z0);tBeam(&mb,V(x0,top+9,z0),V(L->cx+ox*2.2,top+9,L->cz+oz*2.2),0.7,0.5,TX_BARK,bk,KM_BARK);
    const int st=mb.n;mbCyl(&mb,0,0,-0.18,0.18,1.0,1.0,14,TX_FLAT,kc(TX_FLAT,120,90,50),1);mbXf(&mb,st,mC(3,mT(L->cx,top+8.2,L->cz),mRY(a),mRX(M_PI/2)));}
  kAdd(&mb);
  /* the car's own colliders, moved every frame */
  L->fl=tBoxC(L->cx,L->cz,1.8,1.8,a,0,0.2);
  L->w[0]=tBoxC(L->cx+ox*1.75,L->cz+oz*1.75,1.8,0.07,a,0.2,1.3);
  L->w[1]=tBoxC(L->cx+tx*1.75,L->cz+tz*1.75,0.07,1.8,a,0.2,1.3);L->w[2]=tBoxC(L->cx-tx*1.75,L->cz-tz*1.75,0.07,1.8,a,0.2,1.3);
  L->w[3]=tBoxC(L->cx-ox*1.75,L->cz-oz*1.75,1.8,0.07,a,-9999,-9999);
}
static void tColY(int i,double y0,double y1){if(i>=0&&i<nKcol){kcol[i].y0=(float)y0;kcol[i].y1=(float)y1;}}
static void tLiftMove(TLift*L,double time){
  L->py=L->y;L->y=tLiftAt(L,time,&L->dock,&L->left);const double y=L->y;
  tColY(L->fl,y-0.3,y);for(int i=0;i<3;i++)tColY(L->w[i],y,y+1.3);
  if(L->dock>=0)tColY(L->w[3],-9999,-9999);else tColY(L->w[3],y,y+1.3);
  for(int i=1;i<L->ns;i++){const double sy=L->sy[i];if(L->dock==i)tColY(L->gate[i],-9999,-9999);else tColY(L->gate[i],sy,sy+1.2);}
}
/* ---- the spiral slide round the Mushroom Tower, from the branch ring to the floor ---- */
#define TSLK 1
static void tSlidePt(double u,double*x,double*y,double*z,double*a){const double an=tSlA+u*TSLT*TAU;*a=an;trAt(4,tSlR,an,x,z);*y=0.35+(TLY[TSLK]-0.35)*(1-u)*(1-0.12*u*(1-u));}
static void tSlideBuild(void){
  MB mb;mbInit(&mb,32);const int n=150;const Col3 c1=kc(TX_FLAT,236,200,60),c2=kc(TX_FLAT,220,80,60),st=tcol(TX_BARK,TT[4].bark,0.8);
  for(int i=0;i<n;i++){const double u0=(double)i/n,u1=(double)(i+1)/n;double x0,y0,z0,a0,x1,y1,z1,a1;tSlidePt(u0,&x0,&y0,&z0,&a0);tSlidePt(u1,&x1,&y1,&z1,&a1);
    const Col3 cc=(i/3)&1?c1:c2;
    #define SP(r,a,y) V(TT[4].x+sin(a)*(r),y,TT[4].z+cos(a)*(r))
    mbQuadN(&mb,SP(tSlR-1,a0,y0+0.15),SP(tSlR+1,a0,y0-0.1),SP(tSlR+1,a1,y1-0.1),SP(tSlR-1,a1,y1+0.15),TX_FLAT,cc,V(0,1,0),1);
    mbQuadN(&mb,SP(tSlR+1,a0,y0-0.1),SP(tSlR+1.1,a0,y0+1.0),SP(tSlR+1.1,a1,y1+1.0),SP(tSlR+1,a1,y1-0.1),TX_FLAT,cc,V(-sin(a0),0,-cos(a0)),1);
    mbQuadN(&mb,SP(tSlR-1,a0,y0+0.15),SP(tSlR-1.05,a0,y0+0.7),SP(tSlR-1.05,a1,y1+0.7),SP(tSlR-1,a1,y1+0.15),TX_FLAT,cc,V(sin(a0),0,cos(a0)),1);
    if(i%8==4&&y0>2.5){tBeam(&mb,SP(trR(4,y0-2)*0.95,a0,y0-3.5),SP(tSlR,a0,y0-0.15),0.4,0.3,TX_BARK,st,KM_BARK);}
    #undef SP
  }
  {double x,z;const double r0=trRo(4,TSLK)-0.4,r1=tSlR-0.9;trAt(4,(r0+r1)/2,tSlA,&x,&z);const double y=TLY[TSLK];
    kOBox(&mb,x,z,1.3,(r1-r0)/2,tSlA,y-0.3,y,TX_PLANK,tcol(TX_PLANK,TT[4].wood,1),KM_PARQ,1);
    for(int sd=-1;sd<=1;sd+=2)tBoxC(x+cos(tSlA)*sd*1.35,z-sin(tSlA)*sd*1.35,0.08,(r1-r0)/2,tSlA,y,y+1.15);
    double ex,ez;trAt(4,r1+0.1,tSlA,&ex,&ez);tLamp(ex,y+2.2,ez,1,0.9,0.4,0.2);}
  kAdd(&mb);
}
/* ---- the synth racks: a wooden cabinet of modules under a brass horn ---- */
static void tRackBuild(MB*mb,double x,double y,double z,double yaw,const double*wood){
  const double fx=sin(yaw),fz=cos(yaw);const Col3 wc=kc(TX_PLANK,wood[0],wood[1],wood[2]);
  kOBox(mb,x,z,1.55,0.34,yaw,y+0.55,y+2.45,TX_PLANK,wc,KM_PARQ,1);
  for(int sx=-1;sx<=1;sx+=2)for(int sz=-1;sz<=1;sz+=2)kOBox(mb,x+cos(yaw)*sx*1.4+fx*sz*0.25,z-sin(yaw)*sx*1.4+fz*sz*0.25,0.07,0.07,yaw,y,y+0.56,TX_PLANK,wc,KM_PARQ,0);
  static const double MC[8][3]={{60,60,70},{70,50,50},{50,64,74},{66,66,50},{50,70,56},{72,56,74},{58,58,58},{74,62,48}};
  for(int m=0;m<8;m++){const double lx=-1.4+0.175+m*0.35;kOBox(mb,x+cos(yaw)*lx+fx*0.35,z-sin(yaw)*lx+fz*0.35,0.165,0.015,yaw,y+0.62,y+2.2,TX_FLAT,kc(TX_FLAT,MC[m][0],MC[m][1],MC[m][2]),KM_GILT,0);}
  kOBox(mb,x+fx*0.35,z+fz*0.35,1.45,0.015,yaw,y+2.24,y+2.4,TX_FLAT,kc(TX_FLAT,30,30,34),0,0);
  kCyl(mb,x-fx*0.05,z-fz*0.05,y+2.45,y+2.9,0.1,0.1,8,TX_FLAT,kc(TX_FLAT,200,160,70),KM_GILT,0);
  kCyl(mb,x-fx*0.05,z-fz*0.05,y+2.9,y+3.7,0.12,0.8,14,TX_FLAT,kc(TX_FLAT,220,176,80),KM_GILT,0);
}
/* ---- the forest floor ---- */
static const TTree TFLOOR={TPX,TPZ,TPR,"THE MOSSY FLOOR",0,4,{110,90,70},{60,120,60},{170,140,110},{150,110,200}};
static int tFloorFree(double x,double z,double pad){
  for(int t=0;t<TRN;t++)if(hyp2(x-TT[t].x,z-TT[t].z)<trRc(t)+pad+2)return 0;
  if(hyp2(x,z-TGZ)<10+pad)return 0;if(hyp2(x-TPX,(z-TPZ)*1.3)<TPR+4+pad)return 0;if(hyp2(x,z)>292)return 0;
  if(hyp2(x-track[TRN].x,z-track[TRN].z)<4+pad)return 0;
  /* under the slide, and the hollow log on the floor */
  if(hyp2(x-TT[4].x,z-TT[4].z)<tSlR+3+pad)return 0;if(fabs(x-56)<14+pad&&fabs(z-30)<4+pad)return 0;
  return 1;
}
static void tGround(void){
  const double CS=12;
  for(int bz=0;bz<4;bz++)for(int bx=0;bx<4;bx++){MB mb;mbInit(&mb,16);
    for(int jz=0;jz<13;jz++)for(int jx=0;jx<13;jx++){const double x0=-312+(bx*13+jx)*CS,z0=-312+(bz*13+jz)*CS;if(hyp2(x0+6,z0+6)>335)continue;
      const int sub=hyp2(x0+6-TPX,(z0+6-TPZ)*1.3)<TPR+18?4:1;const double d=CS/sub;
      for(int a=0;a<sub;a++)for(int b=0;b<sub;b++){const double ax=x0+b*d,az=z0+a*d,cx=ax+d,cz=az+d,mx=ax+d/2,mz=az+d/2;
        const double h00=trTerr(ax,az),h10=trTerr(cx,az),h11=trTerr(cx,cz),h01=trTerr(ax,cz),hm=(h00+h10+h11+h01)/4;
        double sh=0.8+0.3*vnoise(mx/20,mz/20,4451,0);int dark=0;for(int t=0;t<TRN;t++)if(hyp2(mx-TT[t].x,mz-TT[t].z)<70)dark=1;if(dark)sh*=0.85;
        Col3 c;int tex,mat;if(hm<-0.75){c=kc(TX_DIRT,96,82,58);tex=TX_DIRT;mat=KM_GRAVEL;}else{c=kc(TX_GRASS,72*sh,128*sh,58*sh);tex=TX_GRASS;mat=KM_LAWN;}
        mbMat=mat;mbTri(&mb,V(ax,h00,az),V(cx,h10,az),V(cx,h11,cz),tex,c,3,0,&(V3){{0,1,0}},NULL);mbTri(&mb,V(ax,h00,az),V(cx,h11,cz),V(ax,h01,cz),tex,c,6,0,&(V3){{0,1,0}},NULL);}}
    mbMat=0;kAdd(&mb);}
}
static void tFloor(void){
  uint32_t sd=4461;
  #define FR() (sd=sd*1664525u+1013904223u,(double)(sd>>8)/16777216.0)
  /* ordinary trees: tall for anywhere else, saplings here */
  {MB mb;mbInit(&mb,32);int n=0;
    for(int i=0;i<400&&n<110;i++){const double a=FR()*TAU,r=n<70?250+45*FR():60+190*FR(),x=sin(a)*r,z=cos(a)*r;if(!tFloorFree(x,z,4))continue;n++;
      const double h=22+18*FR(),y=trTerr(x,z),tr=0.5+0.3*FR();kCyl(&mb,x,z,y-0.5,y+h*0.4,tr,tr*0.7,7,TX_BARK,kc(TX_BARK,96,70,52),KM_BARK,0);kCylCol(x,z,tr,y-0.5,y+h*0.4);
      if(FR()<0.6){const double q1=FR(),q2=FR();const Col3 lc=kc(TX_LEAF,34+20*q1,86+30*q2,48);for(int c=0;c<3;c++)kCyl(&mb,x,z,y+h*(0.25+0.22*c),y+h*(0.55+0.2*c),h*(0.2-0.05*c),0.2,9,TX_LEAF,lc,KM_LAWN,1);}
      else tBlob(&mb,x,y+h*0.62,z,h*0.25,h*0.22,h*0.25,9,5,0.35,i,TX_LEAF,kc(TX_LEAF,60+40*FR(),130,50),KM_LAWN,0);
      if(n%12==0){kAdd(&mb);mbInit(&mb,32);}}
    kAdd(&mb);}
  /* giant mushrooms, some of them glowing underneath */
  {MB mb;mbInit(&mb,32);int n=0;
    for(int i=0;i<300&&n<34;i++){const double x=(FR()-0.5)*520,z=(FR()-0.5)*520;if(!tFloorFree(x,z,3))continue;n++;
      const double h=2+6*FR(),y=trTerr(x,z),r=0.25+0.12*h;const int glow=FR()<0.5;
      kCyl(&mb,x,z,y-0.3,y+h,r*1.2,r,9,TX_FLAT,kc(TX_FLAT,232,224,204),KM_CARVE,0);kCylCol(x,z,r,y-0.3,y+h);
      const double q1=FR(),q2=FR();const Col3 cc=glow?kc(TX_FLAT,80,150+80*q1,220):kc(TX_FLAT,200+40*q1,90+60*q2,60);
      tBlob(&mb,x,y+h-0.2,z,r*4.5,r*2.2,r*4.5,12,4,0.12,i,TX_FLAT,cc,KM_GILT,1);
      if(glow)for(int k=0;k<3;k++){const double b=k*2.1;tLamp(x+sin(b)*r*2.5,y+h-0.5,z+cos(b)*r*2.5,0.4,0.9,1,0.18);}}
    kAdd(&mb);}
  /* ferns and boulders */
  {MB mb;mbInit(&mb,32);int n=0;
    for(int i=0;i<900&&n<220;i++){const double x=(FR()-0.5)*560,z=(FR()-0.5)*560;if(!tFloorFree(x,z,1))continue;n++;const double y=trTerr(x,z);
      if(n%9==0){const double r=0.8+1.8*FR();tBlob(&mb,x,y-r*0.3,z,r*1.2,r,r,8,5,0.4,i,TX_CONC,kc(TX_CONC,120,124,110),KM_WSTONE,0);
        tBlob(&mb,x,y+r*0.55,z,r*0.9,r*0.35,r*0.8,8,3,0.3,i+1,TX_LEAF,kc(TX_LEAF,70,140,60),KM_LAWN,1);kCylCol(x,z,r,y-1,y+r*0.6);continue;}
      const double q1=FR(),q2=FR();const Col3 fc=kc(TX_LEAF,50+30*q1,120+40*q2,50);
      for(int f=0;f<5;f++){const double a=f*TAU/5+FR(),L=0.8+0.9*FR(),dx=sin(a),dz=cos(a);
        mbQuadN(&mb,V(x-dz*0.12,y,z+dx*0.12),V(x+dz*0.12,y,z-dx*0.12),V(x+dx*L+dz*0.3,y+0.7*L,z+dz*L-dx*0.3),V(x+dx*L-dz*0.3,y+0.7*L,z+dz*L+dx*0.3),TX_LEAF,fc,V(0,1,0),1);}
      if(FR()<0.35){static const double FL[4][3]={{0.5,0.6,1},{1,0.5,0.9},{0.6,1,0.8},{1,0.9,0.4}};const double*q=FL[(int)(FR()*4)];tLamp(x,y+0.5,z,q[0],q[1],q[2],0.1);}
      if(n%40==0){kAdd(&mb);mbInit(&mb,32);}}
    kAdd(&mb);}
  /* the hollow log lying on the floor: walk through it */
  {MB mb;mbInit(&mb,32);const double x0=42,x1=70,zc=30,R=2.4,y=trTerr(56,30);const Col3 bk=kc(TX_BARK,104,80,60),in=kc(TX_PLANK,130,96,66);
    for(int i=0;i<14;i++){const double u0=x0+(x1-x0)*i/14,u1=x0+(x1-x0)*(i+1)/14;
      for(int g=0;g<14;g++){const double b0=g*TAU/14,b1=(g+1)*TAU/14,bm=(b0+b1)/2;if(sin(bm)<-0.8)continue;
        mbMat=KM_BARK;mbQuadN(&mb,V(u0,y+1.2+sin(b0)*R,zc+cos(b0)*R),V(u1,y+1.2+sin(b0)*R,zc+cos(b0)*R),V(u1,y+1.2+sin(b1)*R,zc+cos(b1)*R),V(u0,y+1.2+sin(b1)*R,zc+cos(b1)*R),TX_BARK,bk,V(0,sin(bm),cos(bm)),0);
        mbMat=0;mbQuadN(&mb,V(u0,y+1.2+sin(b0)*R*0.94,zc+cos(b0)*R*0.94),V(u1,y+1.2+sin(b0)*R*0.94,zc+cos(b0)*R*0.94),V(u1,y+1.2+sin(b1)*R*0.94,zc+cos(b1)*R*0.94),V(u0,y+1.2+sin(b1)*R*0.94,zc+cos(b1)*R*0.94),TX_PLANK,in,V(0,-sin(bm),-cos(bm)),0);}
      if(i%3==1)tLamp((u0+u1)/2,y+0.3,zc+(i&2?1.5:-1.5),0.4,1,0.7,0.14);}
    for(int sd=-1;sd<=1;sd+=2)tBoxC(56,zc+sd*2.3,14,0.2,0,y-1,y+3.5);
    kAdd(&mb);}
  /* lily pads */
  {MB mb;mbInit(&mb,32);for(int i=0;i<26;i++){const double a=FR()*TAU,r=sqrt(FR())*(TPR-4),x=TPX+sin(a)*r,z=TPZ+cos(a)*r/1.3,s=0.5+0.6*FR();
      tBlob(&mb,x,-0.88,z,s,0.04,s,8,2,0.1,i,TX_LEAF,kc(TX_LEAF,60,140,60),0,1);if(i%5==0)tLamp(x,-0.7,z,1,0.6,0.9,0.12);}
    kAdd(&mb);}
  #undef FR
}
/* ---- the network: rings and the floor are nodes; bridges, the log, vines, zips, stairs, lifts and the slide are edges ---- */
#define TGN (TRN*TNL)
#define TNN (TGN+1)
typedef struct{int from,to,type,id,a,b;double cost;}TEdge;
static TEdge tedge[192];static int nTE=0;
static void tEdge(int f,int t,int ty,int id,int a,int b,double cost){if(nTE<192)tedge[nTE++]=(TEdge){f,t,ty,id,a,b,cost};}
static void tGraph(void){
  nTE=0;
  for(int c=0;c<TNC;c++){const TConn*C=&TCON[c];const int na=C->a*TNL+C->ka,nb=C->b*TNL+C->kb;const double L=tspan[c].len;
    if(C->type==TE_ZIP)tEdge(na,nb,TE_ZIP,c,0,1,L*0.3);
    else{const double k=C->type==TE_VINE?0.6:1;tEdge(na,nb,C->type,c,0,1,L*k+(C->type==TE_VINE?12:0));tEdge(nb,na,C->type,c,1,0,L*k+(C->type==TE_VINE?12:0));}}
  for(int t=0;t<TRN;t++){tEdge(TGN,t*TNL,TE_STAIR,t,0,0,45);tEdge(t*TNL,TGN,TE_STAIR,t,1,0,45);
    const TLift*L=&tlift[t];for(int i=0;i+1<L->ns;i++){const int n0=i?t*TNL+L->stop[i]:TGN,n1=t*TNL+L->stop[i+1];const double c=25+fabs(L->sy[i+1]-L->sy[i])*0.6;
      tEdge(n0,n1,TE_LIFT,t,i,i+1,c);tEdge(n1,n0,TE_LIFT,t,i+1,i,c);}}
  tEdge(4*TNL+TSLK,TGN,TE_SLIDE,0,0,0,50);
}
/* where an edge starts (s=0) and ends (s=1) */
static void tPort(const TEdge*e,int s,double*x,double*y,double*z){
  switch(e->type){
  case TE_BRIDGE:case TE_LOG:case TE_VINE:case TE_ZIP:{const int d=s?e->b:e->a;const TSpan*p=&tspan[e->id];*x=p->x[d];*y=p->y[d];*z=p->z[d];return;}
  case TE_STAIR:{const int t=e->id,top=(e->a==0)==(s==1);const double rsm=trRsi(t)+1.6,da=0.75/rsm;trAt(t,rsm,top?tStairA[t]:tStairA[t]-TNS*da+da*0.5,x,z);*y=top?TLY[0]:0;return;}
  case TE_LIFT:{const TLift*L=&tlift[e->id];const int st=s?e->b:e->a;trAt(e->id,trRc(e->id)-2.4,L->a,x,z);*y=st?L->sy[st]:0;return;}
  default:if(!s){trAt(4,tSlR-1.4,tSlA,x,z);*y=TLY[TSLK];}else{double a;tSlidePt(1,x,y,z,&a);*x+=cos(a)*3;*z-=sin(a)*3;*y=trTerr(*x,*z);}return;
  }
}
static double tPathCost=0;
static int tPath(int from,int to,int*out,int max){
  double dist[TNN];int prev[TNN],done[TNN];for(int i=0;i<TNN;i++){dist[i]=1e18;prev[i]=-1;done[i]=0;}dist[from]=0;
  for(;;){int u=-1;for(int i=0;i<TNN;i++)if(!done[i]&&dist[i]<1e17&&(u<0||dist[i]<dist[u]))u=i;if(u<0||u==to)break;done[u]=1;
    for(int e=0;e<nTE;e++)if(tedge[e].from==u){const double nd=dist[u]+tedge[e].cost;if(nd<dist[tedge[e].to]){dist[tedge[e].to]=nd;prev[tedge[e].to]=e;}}}
  if(from!=to&&prev[to]<0)return -1;
  tPathCost=dist[to];
  int n=0,tmp[64];for(int v=to;v!=from&&n<64;v=tedge[prev[v]].from)tmp[n++]=prev[v];if(n>max)return -1;
  for(int i=0;i<n;i++)out[i]=tmp[n-1-i];return n;
}
/* ---- the creatures ---- */
enum{WK_WALK,WK_GWALK,WK_LIFT,WK_VINE,WK_ZIP,WK_SLIDE,WK_TRADE,WK_HOME};
typedef struct{float x,y,z;uint8_t k;int8_t a,b;int16_t id;}TWp;
#define TWPN 420
enum{CK_BLOOMP,CK_SNOOT,CK_MOTH,CK_FROG,CK_TWIG,CK_SNAIL,CK_N};
static const char*const CKN[CK_N]={"bloomp","snoot","mothkin","puddlefrog","twiglet","housesnail"};
static const char*const CKHI[CK_N]={"Bloop bloop!","Hrrnk! Hello!","Oh! A visitor!","Ribbit and hello!","Creak creak, hello!","Slowly but surely, hello!"};
typedef struct{
  int kind,house,node,item,carry,partner,state,nwp,wi,sub,slot;
  double x,y,z,sx,sy,sz,yaw,ph,spd,timer,sayT,giftCD,rideT,hop;
  double c1[3],c2[3];char name[16],say[140];
  TWp wp[TWPN];
}TCrit;
#define TNCR 48
static TCrit tcr[TNCR];static int nTC=0,tTrades=0;
static int tHouseNode(int h){return thouse[h].k<0?TGN:thouse[h].t*TNL+thouse[h].k;}
static void tDoor(int h,double*x,double*y,double*z){const THouse*H=&thouse[h];const double dd=H->k<0?5.0:2.9;*x=H->x-sin(H->a)*dd;*z=H->z-cos(H->a)*dd;*y=H->k<0?trTerr(*x,*z):H->y;}
static const char*tHouseWhere(int h){return thouse[h].k<0?"the Mirror Pond":TT[thouse[h].t].n;}
static int tAdd(TCrit*c,double x,double y,double z,int k,int a,int b,int id){if(c->nwp>=TWPN-1)return 0;c->wp[c->nwp++]=(TWp){(float)x,(float)y,(float)z,(uint8_t)k,(int8_t)a,(int8_t)b,(int16_t)id};return 1;}
static double tRw(int t,int k){const double rt=trR(t,TLY[k]);return k==0?mind(rt+2.6,trRsi(t)-0.9):rt+2.6;}
static void tWalkRing(TCrit*c,int t,int k,double px,double pz,double qx,double qy,double qz){
  const double rw=tRw(t,k),y=TLY[k],ap=trAng(t,px,pz),aq=trAng(t,qx,qz),rp=hyp2(px-TT[t].x,pz-TT[t].z),rq=hyp2(qx-TT[t].x,qz-TT[t].z);double x,z;
  if(fabs(rp-rw)>0.4){trAt(t,rw,ap,&x,&z);tAdd(c,x,y,z,WK_WALK,0,0,0);}
  const double d=wrapA(aq-ap);const int n=(int)ceil(fabs(d)*rw/3);for(int i=1;i<n;i++){trAt(t,rw,ap+d*i/n,&x,&z);tAdd(c,x,y,z,WK_WALK,0,0,0);}
  if(fabs(rq-rw)>0.4){trAt(t,rw,aq,&x,&z);tAdd(c,x,y,z,WK_WALK,0,0,0);}
  tAdd(c,qx,qy,qz,WK_WALK,0,0,0);
}
static int tNearTree(double x,double z){for(int t=0;t<TRN;t++)if(hyp2(x-TT[t].x,z-TT[t].z)<TT[t].r0*2+1.5)return t;return -1;}
static void tWalkGround(TCrit*c,double px,double pz,double qx,double qz){
  const int ta=tNearTree(px,pz),tb=tNearTree(qx,qz);double x,z;
  if(ta>=0&&ta==tb){const double R=TT[ta].r0*2+2,ap=trAng(ta,px,pz),aq=trAng(ta,qx,qz),d=wrapA(aq-ap);const int n=(int)ceil(fabs(d)*R/4);
    trAt(ta,R,ap,&x,&z);tAdd(c,x,0,z,WK_GWALK,0,0,0);for(int i=1;i<=n;i++){trAt(ta,R,ap+d*i/n,&x,&z);tAdd(c,x,0,z,WK_GWALK,0,0,0);}
    tAdd(c,qx,0,qz,WK_GWALK,0,0,0);return;}
  double cx=px,cz=pz,ex=qx,ez=qz;
  if(ta>=0){trAt(ta,TT[ta].r0*2+2,trAng(ta,px,pz),&cx,&cz);tAdd(c,cx,0,cz,WK_GWALK,0,0,0);}
  if(tb>=0)trAt(tb,TT[tb].r0*2+2,trAng(tb,qx,qz),&ex,&ez);
  for(int it=0;it<6;it++){ /* step round trees and the pond */
    const double dx=ex-cx,dz=ez-cz,L=hyp2(dx,dz);if(L<1)break;int hit=-1;double bt=1e9,hx=0,hz=0,hr=0;
    for(int o=0;o<=TRN;o++){const double ox=o<TRN?TT[o].x:TPX,oz=o<TRN?TT[o].z:TPZ,R=o<TRN?TT[o].r0*2+2:TPR+4;
      if(o==ta||o==tb)continue;const double u=clampd(((ox-cx)*dx+(oz-cz)*dz)/(L*L),0,1),qx2=cx+dx*u,qz2=cz+dz*u;
      if(hyp2(qx2-ox,qz2-oz)<R&&u*L<bt&&u>0.01&&u<0.99){bt=u*L;hit=o;hx=ox;hz=oz;hr=R;}}
    if(hit<0)break;
    const double u=((hx-cx)*dx+(hz-cz)*dz)/(L*L),qx2=cx+dx*u,qz2=cz+dz*u;double nx=qx2-hx,nz=qz2-hz,nl=hyp2(nx,nz);if(nl<0.1){nx=-dz/L;nz=dx/L;nl=1;}
    cx=hx+nx/nl*(hr+3);cz=hz+nz/nl*(hr+3);tAdd(c,cx,0,cz,WK_GWALK,0,0,0);}
  if(tb>=0)tAdd(c,ex,0,ez,WK_GWALK,0,0,0);
  tAdd(c,qx,0,qz,WK_GWALK,0,0,0);
}
static void tWalkOn(TCrit*c,int node,double px,double pz,double qx,double qy,double qz){
  if(node==TGN)tWalkGround(c,px,pz,qx,qz);else tWalkRing(c,node/TNL,node%TNL,px,pz,qx,qy,qz);}
static void tTraverse(TCrit*c,const TEdge*e){
  double x,y,z;
  switch(e->type){
  case TE_BRIDGE:case TE_LOG:{const TSpan*s=&tspan[e->id];const int n=(int)ceil(s->len/2.5);for(int i=1;i<=n;i++){const double u=e->a?1-(double)i/n:(double)i/n;tSpanPt(s,u,&x,&y,&z);tAdd(c,x,y,z,WK_WALK,0,0,0);}break;}
  case TE_STAIR:{const int t=e->id;const double rsm=trRsi(t)+1.6,da=0.75/rsm,a0=tStairA[t]-TNS*da+da*0.5;
    for(int j=0;j<=TNS;j+=4){const int jj=e->a==0?j:TNS-j;trAt(t,rsm,a0+jj*da,&x,&z);tAdd(c,x,jj*0.25,z,WK_WALK,0,0,0);}break;}
  case TE_LIFT:tPort(e,1,&x,&y,&z);tAdd(c,x,y,z,WK_LIFT,e->a,e->b,e->id);break;
  case TE_VINE:tPort(e,1,&x,&y,&z);tAdd(c,x,y,z,WK_VINE,e->a,0,e->id);break;
  case TE_ZIP:tPort(e,1,&x,&y,&z);tAdd(c,x,y,z,WK_ZIP,0,0,e->id);break;
  default:tPort(e,1,&x,&y,&z);tAdd(c,x,y,z,WK_SLIDE,0,0,0);break;
  }
}
static int tRoute(TCrit*c,int house,int kind){
  int path[48];const int n=tPath(c->node,tHouseNode(house),path,48);if(n<0)return 0;
  c->nwp=0;c->wi=0;c->sub=0;double px=c->x,pz=c->z;int node=c->node;
  for(int i=0;i<n;i++){const TEdge*e=&tedge[path[i]];double sx,sy,sz;tPort(e,0,&sx,&sy,&sz);tWalkOn(c,node,px,pz,sx,sy,sz);tTraverse(c,e);
    double ex,ey,ez;tPort(e,1,&ex,&ey,&ez);px=ex;pz=ez;node=e->to;}
  double dx,dy,dz;tDoor(house,&dx,&dy,&dz);tWalkOn(c,node,px,pz,dx,dy,dz);
  if(!tAdd(c,dx,dy,dz,kind,0,0,house))return 0;
  c->sx=c->x;c->sy=c->y;c->sz=c->z;return 1;
}
/* rides, shared by the creatures and you: where you are at u in 0..1 */
static double tVineDur(int c){return 2.2+tspan[c].len/45;}
static void tVinePos(int c,int dir,double u,double*x,double*y,double*z){
  const TSpan*s=&tspan[c];const double e=0.5-0.5*cos(M_PI*clampd(u,0,1)),w=dir?1-e:e;
  *x=lerp(s->x[0],s->x[1],w);*z=lerp(s->z[0],s->z[1],w);*y=lerp(s->y[0],s->y[1],w)-s->sag*sin(M_PI*w)+0.05;}
static void tVineAnchor(int c,double*x,double*y,double*z){const TSpan*s=&tspan[c];*x=(s->x[0]+s->x[1])/2;*z=(s->z[0]+s->z[1])/2;*y=maxd(s->y[0],s->y[1])+30+0.22*s->len;}
static double tZipDur(int c){return 2.5+tspan[c].len/20;}
static void tZipCable(int c,double u,double*x,double*y,double*z){const TSpan*s=&tspan[c];*x=lerp(s->x[0],s->x[1],u);*z=lerp(s->z[0],s->z[1],u);*y=lerp(s->y[0]+3.4,s->y[1]+2.6,u)-s->sag*4*u*(1-u);}
static void tZipPos(int c,double t,double*x,double*y,double*z){const double u=pow(clampd(t/tZipDur(c),0,1),1.4);tZipCable(c,u,x,y,z);*y-=2.25;}
#define TSLD 13.0
static void tSlidePos(double t,double*x,double*y,double*z,double*a){const double u=clampd(t/TSLD,0,1);tSlidePt(u,x,y,z,a);*y+=0.2;}
/* who lives where */
static const char*const TNAMES[]={"Pim","Wobble","Tansy","Bramble","Fennick","Quill","Mopsy","Nib","Juniper","Bobbin","Clover","Pip","Hazel","Tumble","Fig","Moss",
  "Wren","Button","Dandy","Sorrel","Pudding","Twill","Nettle","Marlo","Bimble","Acorn","Lark","Puddle","Thimble","Basil","Kip","Willow",
  "Noodle","Fern","Biscuit","Rumble","Plum","Sprig","Loam","Toffee","Burdock","Minnow","Pebble","Dew","Hob","Saffy","Gumdrop","Ozzie"};
static void tCritsInit(void){
  nTC=0;uint32_t sd=4471;
  #define CR() (sd=sd*1664525u+1013904223u,(double)(sd>>8)/16777216.0)
  for(int h=0;h<nTH&&nTC<TNCR;h++)for(int r=0;r<(h%3==0?2:1)&&nTC<TNCR;r++){TCrit*c=&tcr[nTC];memset(c,0,sizeof*c);
    c->kind=thouse[h].k<0?(r?CK_FROG:CK_SNAIL):(int)(CR()*CK_N);if(c->kind>=CK_N)c->kind=CK_N-1;
    c->house=h;c->node=tHouseNode(h);c->item=c->carry=thouse[h].item;c->state=0;c->timer=1+CR()*14;c->slot=nTC%4;
    tDoor(h,&c->x,&c->y,&c->z);c->yaw=thouse[h].a+M_PI;c->spd=c->kind==CK_SNAIL?0.9:1.6+0.8*CR();c->ph=CR()*TAU;
    static const double PAL[12][3]={{1,0.55,0.6},{0.55,0.8,1},{1,0.85,0.4},{0.6,0.95,0.55},{0.85,0.6,1},{1,0.65,0.3},{0.4,0.85,0.8},{0.95,0.95,0.9},{0.7,0.5,0.35},{0.95,0.45,0.45},{0.5,0.6,0.95},{0.75,0.9,0.4}};
    const int p=(int)(CR()*12)%12,q=(p+3+(int)(CR()*6))%12;for(int k=0;k<3;k++){c->c1[k]=PAL[p][k];c->c2[k]=PAL[q][k];}
    if(c->kind==CK_TWIG){c->c1[0]=0.55;c->c1[1]=0.4;c->c1[2]=0.26;}if(c->kind==CK_FROG){c->c1[0]=0.35+0.2*CR();c->c1[1]=0.75;c->c1[2]=0.35;}
    snprintf(c->name,sizeof c->name,"%s",TNAMES[nTC%(int)(sizeof TNAMES/sizeof TNAMES[0])]);nTC++;}
  #undef CR
}
static void tChime(double x,double y,double z,int area,int deg){
  const double d=hyp3(x-PL.x,y-PL.y,z-PL.z);if(d>40)return;const double g=0.05*(1-d/40),pan=clampd(sin(atan2(x-PL.x,z-PL.z)-PL.yaw),-1,1)*0.7;
  const double f=440*pow(2,(msNote(&MS[area],deg)+12-69)/12.0);sndTone(0,0.6,OSC_SINE,f,f,g,pan,0);sndTone(0.12,0.7,OSC_SINE,f*1.5,f*1.5,g*0.7,pan,0);}
static void tCritSay(TCrit*c,const char*s){snprintf(c->say,sizeof c->say,"%s",s);c->sayT=4;}
static void tCritUpdate(TCrit*c,double dt){
  c->sayT-=dt;c->giftCD-=dt;c->hop=maxd(0,c->hop-dt*2);
  if(c->state==0){c->timer-=dt;if(c->timer>0)return;
    /* most trips are to a neighbour not too far off; now and then a long journey */
    int best=-1;double bc=1e18;const int far=frand()<0.25;int tmp[48];
    for(int tries=0;tries<5;tries++){const int p=(int)(frand()*nTH)%nTH;if(p==c->house||thouse[p].item==c->item)continue;
      if(tPath(c->node,tHouseNode(p),tmp,48)<0)continue;const double cost=far?-tPathCost:tPathCost;if(cost<bc){bc=cost;best=p;}}
    if(best>=0&&tRoute(c,best,WK_TRADE)){c->partner=best;c->state=1;c->carry=c->item;return;}
    c->timer=3;return;}
  if(c->wi>=c->nwp){c->state=0;c->timer=5;return;}
  TWp*w=&c->wp[c->wi];
  #define NEXTWP() do{c->wi++;c->sub=0;c->sx=c->x;c->sy=c->y;c->sz=c->z;}while(0)
  switch(w->k){
  case WK_WALK:case WK_GWALK:{
    const double dx=w->x-c->x,dz=w->z-c->z,d=hyp2(dx,dz),st=c->spd*dt;
    if(d>1e-4)c->yaw=atan2(dx,dz);c->ph+=st*3.2;
    if(d<=st){c->x=w->x;c->z=w->z;c->y=w->k==WK_GWALK?trTerr(c->x,c->z):w->y;NEXTWP();}
    else{c->x+=dx/d*st;c->z+=dz/d*st;if(w->k==WK_GWALK)c->y=trTerr(c->x,c->z);else{const double tot=hyp2(w->x-c->sx,w->z-c->sz);c->y=tot>1e-3?lerp(c->sy,w->y,1-d/tot):w->y;}}
    break;}
  case WK_LIFT:{TLift*L=&tlift[w->id];const double ox=cos(L->a)*((c->slot&1)?0.7:-0.7),oz=-sin(L->a)*((c->slot&1)?0.7:-0.7),fx=sin(L->a)*((c->slot&2)?0.6:-0.6),fz=cos(L->a)*((c->slot&2)?0.6:-0.6);
    if(c->sub==0){if(L->dock==w->a&&L->left>0.8)c->sub=1;else break;}
    if(c->sub==1){const double tx=L->cx+ox+fx,tz=L->cz+oz+fz;const double dx=tx-c->x,dz=tz-c->z,d=hyp2(dx,dz);
      if(d>0.05&&L->dock>=0){c->x+=dx/d*mind(d,c->spd*dt);c->z+=dz/d*mind(d,c->spd*dt);c->ph+=c->spd*dt*3.2;c->yaw=atan2(dx,dz);}else{c->x=tx;c->z=tz;}
      c->y=L->y;if(L->dock==w->b){w->k=WK_WALK;c->sub=0;c->sx=c->x;c->sy=c->y;c->sz=c->z;}}
    break;}
  case WK_VINE:{TVineS*v=&tvine[w->id];
    if(c->sub==0){if(v->busy||v->swT>0)break;if(v->side!=w->a){v->swT=tVineDur(w->id);break;}v->busy=1;c->sub=1;c->rideT=0;if(frand()<0.5)tCritSay(c,"Wheeeee!");}
    c->rideT+=dt;const double u=c->rideT/tVineDur(w->id);tVinePos(w->id,w->a,u,&c->x,&c->y,&c->z);c->y-=0.0;c->yaw=atan2(tspan[w->id].x[1-w->a]-tspan[w->id].x[w->a],tspan[w->id].z[1-w->a]-tspan[w->id].z[w->a]);
    if(u>=1){v->side=1-w->a;v->busy=0;NEXTWP();}break;}
  case WK_ZIP:{if(c->sub==0){c->sub=1;c->rideT=0;}c->rideT+=dt;tZipPos(w->id,c->rideT,&c->x,&c->y,&c->z);c->yaw=atan2(tspan[w->id].x[1]-tspan[w->id].x[0],tspan[w->id].z[1]-tspan[w->id].z[0]);
    if(c->rideT>=tZipDur(w->id)){c->x=w->x;c->y=w->y;c->z=w->z;NEXTWP();}break;}
  case WK_SLIDE:{if(c->sub==0){c->sub=1;c->rideT=0;}c->rideT+=dt;double a;tSlidePos(c->rideT,&c->x,&c->y,&c->z,&a);c->yaw=a+M_PI/2;
    if(c->rideT>=TSLD){c->x=w->x;c->z=w->z;c->y=trTerr(c->x,c->z);NEXTWP();}break;}
  case WK_TRADE:{if(c->sub==0){c->sub=1;c->timer=4;c->hop=1;const int area=thouse[w->id].k<0?TRN:thouse[w->id].t;tChime(c->x,c->y,c->z,area,c->kind+2);tTrades++;
      char b[140];snprintf(b,sizeof b,"%s for %s? A lovely swap!",TIN[c->item],TIN[thouse[w->id].item]);tCritSay(c,b);c->yaw=thouse[w->id].a;}
    c->timer-=dt;if(c->timer<=2&&c->carry==c->item){c->carry=thouse[w->id].item;c->hop=1;}
    if(c->timer<=0){c->node=tHouseNode(w->id);if(!tRoute(c,c->house,WK_HOME)){tDoor(c->house,&c->x,&c->y,&c->z);c->node=tHouseNode(c->house);c->state=0;c->timer=8;}}
    break;}
  default:c->state=0;c->timer=6+12*frand();c->node=tHouseNode(c->house);c->carry=c->item;break;
  }
  #undef NEXTWP
}
/* ---- each area's patch to start with ---- */
static const float TPRE[TRN+1][MP_N]={ /* VOL TEMPO ROOT SCALE WAVE OCT DENS CUT RES DEC LRATE LDEPTH LDEST ECHO FB DRONE KNOCK */
  {0.70f,0.45f,0.20f,0.05f,0.30f,0.60f,0.62f,0.50f,0.35f,0.30f,0.25f,0.35f,0.10f,0.35f,0.45f,0.25f,0.55f},  /* Grandmother: a busy market jingle */
  {0.60f,0.28f,0.45f,0.50f,0.90f,0.60f,0.42f,0.62f,0.20f,0.65f,0.12f,0.25f,0.50f,0.55f,0.62f,0.20f,0.12f},  /* Lantern Oak: lydian bells */
  {0.75f,0.22f,0.60f,0.35f,0.10f,0.35f,0.50f,0.40f,0.30f,0.55f,0.18f,0.70f,0.50f,0.45f,0.55f,0.55f,0.25f},  /* Mossbell: soft dorian, drifting left and right */
  {0.55f,0.68f,0.30f,0.78f,0.70f,0.35f,0.70f,0.32f,0.55f,0.18f,0.55f,0.40f,0.10f,0.25f,0.35f,0.15f,0.75f},  /* Honeycomb: buzzy squares, busy knocks */
  {0.55f,0.40f,0.10f,0.93f,0.50f,0.10f,0.55f,0.35f,0.75f,0.35f,0.20f,0.65f,0.10f,0.35f,0.50f,0.60f,0.45f},  /* Mushroom Tower: low resonant saw, hirajoshi */
  {0.60f,0.35f,0.70f,0.65f,0.10f,0.85f,0.40f,0.70f,0.20f,0.50f,0.55f,0.12f,0.30f,0.50f,0.55f,0.25f,0.20f},  /* Whistling Pine: whistles in whole tones */
  {0.60f,0.08f,0.35f,0.20f,0.90f,0.60f,0.35f,0.60f,0.25f,0.85f,0.08f,0.30f,0.90f,0.70f,0.75f,0.45f,0.05f},  /* Stargazer: slow bells, a long echo */
  {0.65f,0.55f,0.55f,0.05f,0.30f,0.85f,0.55f,0.65f,0.30f,0.25f,0.35f,0.30f,0.70f,0.35f,0.40f,0.10f,0.45f},  /* Blossom Elm: bright and bouncy */
  {0.70f,0.30f,0.15f,0.35f,0.10f,0.35f,0.30f,0.45f,0.40f,0.60f,0.10f,0.40f,0.10f,0.40f,0.50f,0.60f,0.35f}}; /* the floor: frogs and a drone */
static const char*const TSN[TRN+1]={"GRANDMOTHER","LANTERN OAK","MOSSBELL","HONEYCOMB","MUSHROOM TOWER","WHISTLING PINE","STARGAZER","BLOSSOM ELM","MOSSY FLOOR"};
static const char*trAreaName(int a){return a<TRN?TT[a].n:"THE MOSSY FLOOR";}
/* ---- build everything ---- */
static void trBuild(void){
  if(trBuilt)return;trBuilt=1;kCols();
  memset(ntres,0,sizeof ntres);nTH=0;nTL=0;
  tSpans();
  for(int c=0;c<TNC;c++){const TConn*C=&TCON[c];const double w=C->type==TE_BRIDGE||C->type==TE_LOG?1.7:1.3;
    tReserve(C->a,C->ka,tspan[c].a[0],w/trRo(C->a,C->ka));tReserve(C->b,C->kb,tspan[c].a[1],w/trRo(C->b,C->kb));}
  for(int t=0;t<TRN;t++){ /* the lift takes the angle clear on every ring */
    double best=0,bc=-1e9;for(int i=0;i<180;i++){const double a=i*TAU/180;double c=tClear(t,TNL,a,0.25);
      for(int k=0;k<TNL;k++)if(tHas(t,k))c=mind(c,tClear(t,k,a,2.4/trRo(t,k)));if(c>bc){bc=c;best=a;}}
    tlift[t].a=best;for(int k=0;k<TNL;k++)tReserve(t,k,best,2.5/trRo(t,k));tReserve(t,TNL,best,0.3);
    /* the root stair: its top needs a clear arc on the low ring, its whole sweep on the floor */
    const double rsm=trRsi(t)+1.6,da=0.75/rsm;bc=-1e9;
    for(int i=0;i<180;i++){const double a=i*TAU/180,c=mind(tClear(t,0,a-6*da,6*da+0.08),tClear(t,TNL,a-TNS*da/2,TNS*da/2+0.12));if(c>bc){bc=c;best=a;}}
    tStairA[t]=best;tReserve(t,0,best-6*da,6*da+0.1);tReserve(t,TNL,best-TNS*da/2,TNS*da/2+0.15);}
  { /* the slide leaves the branch ring of the Mushroom Tower where no bridge follows it round */
    double best=0,bm=-1e9;for(int i=0;i<180;i++){const double a=i*TAU/180;double m=1e9;
      for(int r=0;r<ntres[4][TSLK];r++){const double d=wrapA(tres[4][TSLK][r][0]-a),hw=tres[4][TSLK][r][1];m=mind(m,d<0?-0.3-hw-d:d>0.95+hw?d-0.95-hw:-1);}
      if(m>bm){bm=m;best=a;}}
    tSlA=best;tSlR=trRc(4)+4.6;tReserve(4,TSLK,best,1.6/trRo(4,TSLK));}
  for(int t=0;t<TRN;t++){const double rt=trR(t,TLY[0]),a=tFree(t,0,1.9/(rt+1.2)+0.03,t*1.7);tReserve(t,0,a,1.9/(rt+1.2)+0.03);
    trAt(t,rt+1.25,a,&track[t].x,&track[t].z);track[t].y=TLY[0];track[t].yaw=a;track[t].area=t;}
  track[TRN]=(TRack){8,0,TGZ+7,-M_PI/2,TRN};
  /* houses: up to five round each ring */
  for(int t=0;t<TRN;t++)for(int k=0;k<TNL;k++)if(tHas(t,k)){const double rt=trR(t,TLY[k]),hw=2.9/(rt+6.4);const int n=t==0?5:k==0?3:2+(k&1);
    for(int i=0;i<n&&nTH<TMH;i++){const double a=tFree(t,k,hw,i*2.4+k*0.9+t);if(tClear(t,k,a,hw)<0)break;tReserve(t,k,a,hw);
      THouse*H=&thouse[nTH++];H->t=t;H->k=k;H->a=a;trAt(t,rt+6.4,a,&H->x,&H->z);H->y=TLY[k];H->yaw=a;H->item=t;H->style=(i%3==2)?(TT[t].style+1+k)%5:TT[t].style;}}
  for(int i=0;i<4&&nTH<TMH;i++){THouse*H=&thouse[nTH++];const double a=0.5+i*TAU/4;H->t=-1;H->k=-1;H->a=a;H->x=TPX+sin(a)*(TPR+11);H->z=TPZ+cos(a)*(TPR+11)/1.3;
    H->y=trTerr(H->x,H->z)-0.1;H->item=8+(i&1);H->style=4;}
  /* the meshes */
  for(int t=0;t<TRN;t++){tTrunk(t);for(int k=0;k<TNL;k++)if(tHas(t,k))tRing(t,k);tStair(t);tLiftSetup(t);tLiftBuild(t);}
  for(int c=0;c<TNC;c++)tSpanBuild(c);
  tSlideBuild();
  {MB mb;mbInit(&mb,32);int last=-2;
    for(int h=0;h<nTH;h++){const THouse*H=&thouse[h];const int key=H->t*16+H->k;if(key!=last&&mb.n>2000){kAdd(&mb);mbInit(&mb,32);}last=key;
      tHouseBuild(&mb,H->t>=0?&TT[H->t]:&TFLOOR,H->x,H->y,H->z,H->a,H->style,H->item,(H->t+1)+97*(H->k+1));}
    for(int a=0;a<=TRN;a++)tRackBuild(&mb,track[a].x,track[a].y,track[a].z,track[a].yaw,a<TRN?TT[a].wood:TFLOOR.wood);
    kGateRing(&mb,0,0,TGZ,0,CL(0.5,0.68,0.5),KM_CARVE);
    kAdd(&mb);}
  tGround();tFloor();
  tGraph();
  nMS=TRN+1;for(int a=0;a<=TRN;a++)msInit(&MS[a],TPRE[a],4500+a*17);
}
/* ---- going in and out ---- */
static int tgPlot=-1,tgBuilt=0;static double tgX,tgZ,tgY,tgYaw,trGateCD=0,trPrevD=0,trPrevDH=0,trFlash=0;
static int trPanel=-1,trSel=0,trSeenN=0,trGifts=0;static uint32_t trSeen[64];
static char trWhere[96],trPrompt[140],trSayS[200];static double trSayT=0;static int trSayI=-1;
/* the rule in hand: the trigger and F lay it out and read it; F still works things that offer it */
static int ruleWeapon(void){
  if(!ruleOut||!PL.alive)return 0;
  static int rh=0;const int mw=fireReq||mouseHeld,fw=K[KC_F],w=mw||fw;fireReq=0;
  if(w&&!rh){if(fw&&!mw&&msState==0&&inCh&&(chWorld?trPrompt[0]:chPrompt[0]))chUse();else ruleClick();}
  rh=w;return 1;
}
typedef struct{int on,type,id,dir;double t;}TRideS;static TRideS trRide;
static void msGains(const double*w){
  if(auLive())pthread_mutex_lock(&AU.mu);for(int a=0;a<nMS;a++)MS[a].gainT=w?w[a]:0;if(auLive())pthread_mutex_unlock(&AU.mu);}
static void msSet(int a,int i,float v){if(auLive())pthread_mutex_lock(&AU.mu);MS[a].p[i]=v;if(auLive())pthread_mutex_unlock(&AU.mu);}
static void tgSetup(void){
  if(tgBuilt||!nPlots)return;tgBuilt=1;kCols();
  for(int pi=nPlots-1;pi>=0&&tgPlot<0;pi--){if(pi==sgPlot)continue;const Plot*p=&plots[pi];plotFrame(pi);
    const double cand[3][2]={{0,p->hz+3.6},{p->hx+3.6,0},{-p->hx-3.6,0}};
    for(int c=0;c<3&&tgPlot<0;c++){double wx,wz;lw(cand[c][0],cand[c][1],&wx,&wz);int ok=hyp2(wx-sgX,wz-sgZ)>20;double lo=1e9,hi=-1e9;
      for(double dz=-3;dz<=3&&ok;dz+=1)for(double dx=-3;dx<=3&&ok;dx+=1){const double px=wx+dx,pz=wz+dz;const int ce=cellAt(px,pz);
        if(ce<0||ctype[ce]==T_TRENCH||ctype[ce]==T_ROAD||ctype[ce]==T_FOREST){ok=0;break;}
        const IList*l=colsNear(px,pz);for(int i=0;i<l->n;i++)if(insideCol(&cols[l->v[i]],px,pz,0.6)){ok=0;break;}
        if(waterLevelAt(px,pz)>terrainH(px,pz)-0.4)ok=0;const double h=terrainH(px,pz);lo=mind(lo,h);hi=maxd(hi,h);}
      if(!ok||hi-lo>1.2)continue;
      tgPlot=pi;tgX=wx;tgZ=wz;tgY=terrainH(wx,wz);tgYaw=atan2(wx-p->x,wz-p->z);}}
  if(tgPlot<0){tgPlot=nPlots>1&&sgPlot==0?1:0;plotFrame(tgPlot);lw(-plots[tgPlot].hx-3.6,0,&tgX,&tgZ);tgY=terrainH(tgX,tgZ);tgYaw=plots[tgPlot].yaw-M_PI/2;}
  MB mb;mbInit(&mb,32);kGateRing(&mb,tgX,tgY,tgZ,tgYaw,CL(0.5,0.68,0.5),KM_CARVE);addStaticTo(&mb,I3,&PSTv,&nPST,&capPST);rtStaticsBuilt=-1;
}
static void tgDraw(void){
  if(tgPlot<0||hyp2(tgX-CX,tgZ-CZ)>FAR+5)return;
  kGateSwirl(tgX,tgY,tgZ,tgYaw,peaceT*1.1+2);
  for(int i=0;i<10;i++){const double a=peaceT*0.45+i*0.63,r=2.6+0.6*sin(peaceT+i),y=tgY+0.6+1.8*(0.5+0.5*sin(peaceT*1.3+i*1.7)),f=0.6+0.4*sin(peaceT*5+i);
    cMat(TX_FLAT,120*f,255*f,140*f,1,2,1);kDot(tgX+sin(a)*r,y,tgZ+cos(a)*r,0.07);}
}
static void trEnter(void){
  if(!chWorld){trSwap();chWorld=1;}
  trBuild();if(!trMade){tCritsInit();trMade=1;}
  for(int i=0;i<nDrones;i++)if(drones[i].voice>=0)stopVoice(drones[i].voice);
  nDrones=0;nMunis=0;nParts=0;
  if(pRide>=0)critDismount();pSit=0;PL.crouch=0;
  inCh=1;rtHistOK=0;setFar(520,150);
  PL.x=0;PL.z=TGZ+3.5;PL.y=trTerr(PL.x,PL.z);PL.ecam=PL.y+1.62;PL.yaw=0;PL.pitch=0.12;PL.vx=PL.vz=PL.vy=0;PL.grounded=1;PL.surface=0;PL.inTrench=PL.underRoof=PL.hidden=0;PL.mantleOn=0;
  trPrevD=PL.z-TGZ;trGateCD=1.2;trFlash=1;trPanel=-1;trRide.on=0;flashT=0;
  sndGate();toast("INTO THE TALLWOOD",0xffa8f0b0,2.6);
}
static void trLeave(void){
  inCh=0;rtHistOK=0;setFar(82,26);if(chWorld){trSwap();chWorld=0;}msGains(NULL);trPanel=-1;trRide.on=0;
  const double fx=sin(tgYaw),fz=cos(tgYaw);PL.x=tgX+fx*2.6;PL.z=tgZ+fz*2.6;PL.yaw=tgYaw;PL.pitch=0;PL.vx=PL.vz=PL.vy=0;PL.grounded=1;PL.mantleOn=0;
  PL.y=groundAt(PL.x,PL.z,terrainH(PL.x,PL.z)+0.5);PL.ecam=PL.y+1.62;
  trPrevDH=2.6;trGateCD=1.2;trFlash=1;
  sndGate();{char b[96];snprintf(b,sizeof b,"BACK AT %s",plots[tgPlot].n);toast(b,0xffa8f0b0,2.6);}
}
static void trReset(void){if(chWorld){trSwap();chWorld=0;}msGains(NULL);trPanel=-1;trRide.on=0;trGateCD=0;}
static void tgUpdate(double dt){
  if(tgPlot<0)return;trGateCD-=dt;trFlash=maxd(0,trFlash-dt*1.5);
  const double dx=PL.x-tgX,dz=PL.z-tgZ,d=dx*sin(tgYaw)+dz*cos(tgYaw),l=dx*cos(tgYaw)-dz*sin(tgYaw);
  if(trGateCD<=0&&trPrevDH*d<=0&&fabs(l)<1.4&&PL.y<tgY+2.6&&!bRace&&PL.alive)trEnter();
  else trPrevDH=d;
}
static int trHold(void){
  if(!inCh||!chWorld||(!trRide.on&&trPanel<0))return 0;
  PL.vx=PL.vz=0;if(trRide.on)PL.vy=0;PL.bobAmt=0;PL.jumpBuf=0;return 1;
}
/* ---- rides ---- */
static void trRideStart(int type,int id,int dir){
  trRide=(TRideS){1,type,id,dir,0};trPanel=-1;PL.mantleOn=0;
  if(type==TE_SLIDE){PL.yaw=tSlA+M_PI/2;sndNoise(0,TSLD,FT_BP,900,0.6,0.05,0,500);toast("WHEEEE!",0xffffd27a,1.5);}
  else{const TSpan*s=&tspan[id];PL.yaw=atan2(s->x[1-dir]-s->x[dir],s->z[1-dir]-s->z[dir]);
    if(type==TE_VINE){tvine[id].busy=1;sndNoise(0,tVineDur(id),FT_BP,500,0.5,0.06,0,1400);toast("HOLD ON!",0xffa8f0b0,1.2);}
    else{sndNoise(0,tZipDur(id),FT_BP,1800,2,0.05,0,3200);sndTone(0,tZipDur(id),OSC_SAW,180,420,0.015,0,1);}}
}
static void trRideUpdate(double dt){
  if(!trRide.on)return;trRide.t+=dt;double x=PL.x,y=PL.y,z=PL.z,T=1,a;
  switch(trRide.type){
  case TE_VINE:T=tVineDur(trRide.id);tVinePos(trRide.id,trRide.dir,trRide.t/T,&x,&y,&z);break;
  case TE_ZIP:T=tZipDur(trRide.id);tZipPos(trRide.id,trRide.t,&x,&y,&z);break;
  default:T=TSLD;tSlidePos(trRide.t,&x,&y,&z,&a);PL.yaw+=wrapA(a+M_PI/2-PL.yaw)*mind(1,dt*3);break;
  }
  PL.x=x;PL.y=y;PL.z=z;PL.vx=PL.vz=PL.vy=0;PL.grounded=0;PL.ecam=y+1.62;
  if(trRide.t<T)return;
  trRide.on=0;
  if(trRide.type==TE_SLIDE){double ex,ey,ez;const TEdge e={0,0,TE_SLIDE,0,0,0,0};tPort(&e,1,&ex,&ey,&ez);PL.x=ex;PL.z=ez;PL.vx=sin(PL.yaw)*4;PL.vz=cos(PL.yaw)*4;}
  else{const int c=trRide.id,e=trRide.type==TE_ZIP?1:1-trRide.dir,t=e?TCON[c].b:TCON[c].a;const double r=trRo(t,e?TCON[c].kb:TCON[c].ka)-2.2;
    trAt(t,r,tspan[c].a[e],&PL.x,&PL.z);if(trRide.type==TE_VINE){tvine[c].side=1-trRide.dir;tvine[c].busy=0;}}
  PL.y=chGround(PL.x,PL.z,PL.y+1.5);PL.ecam=PL.y+1.62;PL.grounded=1;PL.landDip=0.2;sndNoise(0,0.16,FT_LP,500,0.7,0.12,0,0);
}
/* ---- the synth panel ---- */
#define TPROWS (MP_N+2)
static const char*const MPNAME[MP_N]={"VOLUME","TEMPO","ROOT","SCALE","WAVE","OCTAVE","DENSITY","CUTOFF","RESONANCE","DECAY","LFO RATE","LFO DEPTH","LFO PATCH","ECHO","FEEDBACK","DRONE","KNOCK"};
static int msSteps(int i){return i==MP_ROOT?12:i==MP_SCALE?MS_NSC:i==MP_WAVE?MW_N:i==MP_OCT?4:i==MP_LDEST?ML_N:0;}
static void msValStr(const MSyn*m,int i,char*o,size_t n){
  static const char*NN[12]={"A","A#","B","C","C#","D","D#","E","F","F#","G","G#"};const float v=m->p[i];
  switch(i){
  case MP_TEMPO:snprintf(o,n,"%d BPM",(int)(50+130*v));break;
  case MP_ROOT:snprintf(o,n,"%s",NN[clampi((int)(v*11.99),0,11)]);break;
  case MP_SCALE:snprintf(o,n,"%s",MSCNAME[clampi((int)(v*MS_NSC),0,MS_NSC-1)]);break;
  case MP_WAVE:snprintf(o,n,"%s",MWNAME[clampi((int)(v*MW_N),0,MW_N-1)]);break;
  case MP_OCT:snprintf(o,n,"%+d",(int)(v*3.99)-1);break;
  case MP_CUT:snprintf(o,n,"%d HZ",(int)(60*pow(120,v)));break;
  case MP_DEC:snprintf(o,n,"%d MS",(int)(1000*(0.03+2.2*v*v)));break;
  case MP_LRATE:snprintf(o,n,"%.2f HZ",0.04+8*v*v);break;
  case MP_LDEST:snprintf(o,n,"\xe2\x96\xb6 %s",MLNAME[clampi((int)(v*ML_N),0,ML_N-1)]);break;
  default:snprintf(o,n,"%d%%",(int)(v*100+0.5));
  }
}
static void trAdj(int dir){
  MSyn*m=&MS[trPanel];
  if(trSel==MP_N){if(auLive())pthread_mutex_lock(&AU.mu);msMutate(m,(uint32_t)(frand()*1e9));if(auLive())pthread_mutex_unlock(&AU.mu);toast("NEW PATTERN",0xffa8f0b0,1);}
  else if(trSel==MP_N+1){if(auLive())pthread_mutex_lock(&AU.mu);memcpy(m->p,TPRE[trPanel],sizeof m->p);msMutate(m,4500+trPanel*17);if(auLive())pthread_mutex_unlock(&AU.mu);toast("PATCH RESET",0xffa8f0b0,1);}
  else{const int n=msSteps(trSel);float v=m->p[trSel];
    if(n){int k=clampi((int)(v*n),0,n-1)+dir;k=(k%n+n)%n;v=(k+0.5f)/n;}else v=(float)clampd(v+dir/32.0,0,1);msSet(trPanel,trSel,v);}
  sndTone(0,0.05,OSC_SINE,1200+trSel*40,1200+trSel*40,0.02,0,0);
}
static void trPanelInput(double dt){
  static int pu=0,pd=0,pa=0;static double rep=0;
  const int up=K[KC_W]||K[KC_UP],dn=K[KC_S]||K[KC_DOWN],dir=((K[KC_D]||K[KC_RIGHT])?1:0)-((K[KC_A]||K[KC_LEFT])?1:0);
  if(up&&!pu)trSel=(trSel+TPROWS-1)%TPROWS;if(dn&&!pd)trSel=(trSel+1)%TPROWS;
  if(dir){if(!pa){trAdj(dir);rep=0.35;}else if(trSel<MP_N){rep-=dt;if(rep<=0){trAdj(dir);rep=0.07;}}}
  pu=up;pd=dn;pa=dir!=0;
}
/* ---- where you are ---- */
static void trWhereAt(char*o,size_t n){
  const double x=PL.x,y=PL.y,z=PL.z;
  if(trRide.on){snprintf(o,n,"%s",trRide.type==TE_VINE?"SWINGING ON A VINE":trRide.type==TE_ZIP?"ON THE ZIP LINE":"DOWN THE SPIRAL SLIDE");return;}
  for(int t=0;t<TRN;t++){const TLift*L=&tlift[t];const double dx=x-L->cx,dz=z-L->cz,lx=cos(L->a)*dx-sin(L->a)*dz,lz=sin(L->a)*dx+cos(L->a)*dz;
    if(fabs(lx)<1.9&&fabs(lz)<1.9&&fabs(y-L->y)<1){snprintf(o,n,"%s \xc2\xb7 THE ELEVATOR",TT[t].n);return;}}
  for(int c=0;c<TNC;c++){const int ty=TCON[c].type;if(ty!=TE_BRIDGE&&ty!=TE_LOG)continue;const TSpan*s=&tspan[c];
    const double ux=(s->x[1]-s->x[0])/s->len,uz=(s->z[1]-s->z[0])/s->len,u=((x-s->x[0])*ux+(z-s->z[0])*uz)/s->len;
    if(u<0.03||u>0.97)continue;if(fabs(-(x-s->x[0])*uz+(z-s->z[0])*ux)<1.8&&fabs(y-tSpanY(s,u))<2){
      if(ty==TE_LOG)snprintf(o,n,"THE HOLLOW LOG \xc2\xb7 %s TO %s",TSN[TCON[c].a],TSN[TCON[c].b]);else snprintf(o,n,"ROPE BRIDGE \xc2\xb7 %s TO %s",TSN[TCON[c].a],TSN[TCON[c].b]);return;}}
  for(int t=0;t<TRN;t++){const double r=hyp2(x-TT[t].x,z-TT[t].z);
    for(int k=0;k<TNL;k++)if(tHas(t,k)&&fabs(y-TLY[k])<3&&r<trRo(t,k)+3){snprintf(o,n,"%s \xc2\xb7 %s",TT[t].n,TLN[k]);return;}
    if(r<trRsi(t)+4&&y>0.6&&y<12.5){snprintf(o,n,"%s \xc2\xb7 THE ROOT STAIR",TT[t].n);return;}}
  if(y>trTerr(x,z)+4){snprintf(o,n,"HIGH IN THE TALLWOOD");return;}
  if(fabs(x-56)<14&&fabs(z-30)<2.5){snprintf(o,n,"THE HOLLOW LOG ON THE FLOOR");return;}
  if(hyp2(x-TPX,(z-TPZ)*1.3)<TPR+14){snprintf(o,n,"THE MIRROR POND");return;}
  if(hyp2(x,z-TGZ)<10){snprintf(o,n,"THE SLIPGATE");return;}
  for(int t=0;t<TRN;t++)if(hyp2(x-TT[t].x,z-TT[t].z)<TT[t].r0*2.6){snprintf(o,n,"%s \xc2\xb7 THE ROOTS",TT[t].n);return;}
  snprintf(o,n,"THE MOSSY FLOOR");
}
/* what F does here: 1 rack, 2 vine, 3 zip, 4 slide, 5 creature, 6 gate; *arg says which */
static int trTarget(int*arg,int*arg2){
  for(int a=0;a<=TRN;a++){const TRack*r=&track[a];const double fx=r->x+sin(r->yaw)*1.3,fz=r->z+cos(r->yaw)*1.3;if(hyp2(PL.x-fx,PL.z-fz)<2.0&&fabs(PL.y-r->y)<1.5){*arg=a;return 1;}}
  for(int c=0;c<TNC;c++){const int ty=TCON[c].type;if(ty!=TE_VINE&&ty!=TE_ZIP)continue;const TSpan*s=&tspan[c];
    for(int e=0;e<(ty==TE_ZIP?1:2);e++)if(hyp2(PL.x-s->x[e],PL.z-s->z[e])<2.4&&fabs(PL.y-s->y[e])<1.6){*arg=c;*arg2=e;return ty==TE_VINE?2:3;}}
  {double x,y,z;const TEdge e={0,0,TE_SLIDE,0,0,0,0};tPort(&e,0,&x,&y,&z);if(hyp2(PL.x-x,PL.z-z)<2.2&&fabs(PL.y-y)<1.6)return 4;}
  {int bi=-1;double bd=2.8;for(int i=0;i<nTC;i++){const TCrit*c=&tcr[i];if(c->state==0||fabs(c->y-PL.y)>1.8)continue;const double d=hyp2(c->x-PL.x,c->z-PL.z);if(d<bd){bd=d;bi=i;}}if(bi>=0){*arg=bi;return 5;}}
  if(hyp2(PL.x,PL.z-TGZ)<5)return 6;
  return 0;
}
static void trUse(void){
  if(trPanel>=0){trPanel=-1;sndTone(0,0.08,OSC_SINE,700,500,0.03,0,0);return;}
  if(trRide.on)return;
  int a=0,b=0;const int k=trTarget(&a,&b);
  switch(k){
  case 1:trPanel=a;trSel=0;nToasts=0;sndTone(0,0.12,OSC_SINE,500,900,0.03,0,0);break;
  case 2:{TVineS*v=&tvine[a];if(v->busy||v->swT>0){snprintf(trSayS,sizeof trSayS,"Someone is on the vine. Wait for it to come back.");trSayT=2.5;trSayI=-1;}
    else if(v->side!=b){v->swT=tVineDur(a);snprintf(trSayS,sizeof trSayS,"You tug the rope. The vine swings back to you.");trSayT=2.5;trSayI=-1;sndNoise(0,0.8,FT_BP,600,0.5,0.05,0,1200);}
    else trRideStart(TE_VINE,a,b);break;}
  case 3:trRideStart(TE_ZIP,a,0);break;
  case 4:trRideStart(TE_SLIDE,0,0);break;
  case 5:{TCrit*c=&tcr[a];char st[120];c->hop=1;c->sayT=0;
    const TWp*w=c->wi<c->nwp?&c->wp[c->wi]:NULL;
    if(w&&w->k==WK_TRADE)snprintf(st,sizeof st,"Swapping %s for %s here!",TIN[c->item],TIN[thouse[c->partner].item]);
    else if(c->carry==c->item)snprintf(st,sizeof st,"Taking %s to %s.",TIN[c->item],tHouseWhere(c->partner));
    else snprintf(st,sizeof st,"Got %s! Home to %s.",TIN[c->carry],tHouseWhere(c->house));
    snprintf(trSayS,sizeof trSayS,"%s I'm %s the %s. %s",CKHI[c->kind],c->name,CKN[c->kind],st);
    if(c->giftCD<=0&&frand()<0.45){c->giftCD=90;score+=10;trGifts++;const size_t l=strlen(trSayS);snprintf(trSayS+l,sizeof trSayS-l," Have some %s! +10",TIN[c->carry]);}
    trSayT=5;trSayI=a;const double f=c->kind==CK_FROG?180:c->kind==CK_SNOOT?260:c->kind==CK_SNAIL?330:520;
    for(int i=0;i<3;i++)sndTone(i*0.09,0.08,OSC_SINE,f*(1+0.25*i),f*(1.1+0.25*i),0.04,0,0);break;}
  case 6:snprintf(trSayS,sizeof trSayS,"Walk through the green ring to go back to the dacha.");trSayT=3;trSayI=-1;break;
  default:break;
  }
}
static void trUpdate(double dt){
  trT+=dt;trGateCD-=dt;trFlash=maxd(0,trFlash-dt*1.5);trSayT=maxd(0,trSayT-dt);
  {const double d=PL.z-TGZ;if(trGateCD<=0&&trPrevD*d<=0&&fabs(PL.x)<1.4&&PL.y<2.6&&!trRide.on){trLeave();return;}trPrevD=d;}
  /* lifts carry whoever stands in them */
  for(int t=0;t<TRN;t++){TLift*L=&tlift[t];const double dx=PL.x-L->cx,dz=PL.z-L->cz,lx=cos(L->a)*dx-sin(L->a)*dz,lz=sin(L->a)*dx+cos(L->a)*dz;
    const int on=!trRide.on&&fabs(lx)<1.85&&fabs(lz)<1.85&&fabs(PL.y-L->y)<0.35&&PL.vy<=0.01;const double y0=L->y;tLiftMove(L,trT);
    if(on){PL.y+=L->y-y0;PL.ecam+=L->y-y0;if(L->dock<0&&(int)(trT*2)!=(int)((trT-dt)*2))sndNoise(0,0.2,FT_BP,300,2,0.02,0,0);}
    if(L->dock>0&&L->left>TLDW-0.1&&hyp3(L->cx-PL.x,L->y-PL.y,L->cz-PL.z)<25)sndTone(0,0.3,OSC_SINE,880,880,0.03,0,0);}
  for(int c=0;c<TNC;c++)if(tvine[c].swT>0){tvine[c].swT-=dt;if(tvine[c].swT<=0){tvine[c].swT=0;tvine[c].side=1-tvine[c].side;}}
  for(int i=0;i<nTC;i++){TCrit*c=&tcr[i];tCritUpdate(c,dt);
    if(c->state&&!trRide.on){const double dx=PL.x-c->x,dz=PL.z-c->z,d=hyp2(dx,dz);if(d<0.7&&fabs(PL.y-c->y)<1.2&&d>1e-3){PL.x=c->x+dx/d*0.7;PL.z=c->z+dz/d*0.7;}}
    if(c->state&&c->sayT<=0&&frand()<dt*0.04&&hyp2(c->x-PL.x,c->z-PL.z)<14){static const char*CH[]={"Morning!","Lovely day up here.","Mind the gap!","The lift is my favourite bit.","Busy busy!","Have you tried the synth?","Swap you a smile!","Tra la la."};tCritSay(c,CH[(int)(frand()*8)%8]);}}
  trRideUpdate(dt);
  if(trPanel>=0)trPanelInput(dt);
  /* what you hear: the areas round you, and the one you are playing */
  {double w[TRN+1],sum=0;const int low=PL.y<10;
    for(int t=0;t<TRN;t++){const double d=hyp2(PL.x-TT[t].x,PL.z-TT[t].z);w[t]=kss(TT[t].r0+105,TT[t].r0+30,d)*(low?0.6:1);}
    w[TRN]=low?1:0.12;if(trPanel>=0)w[trPanel]=maxd(w[trPanel],1.5);
    for(int a=0;a<=TRN;a++)sum+=w[a];if(sum>1)for(int a=0;a<=TRN;a++)w[a]/=sum;msGains(w);}
  trWhereAt(trWhere,sizeof trWhere);
  {uint32_t h=2166136261u;for(const char*p=trWhere;*p;p++)h=(h^(uint8_t)*p)*16777619u;int seen=0;for(int i=0;i<trSeenN;i++)if(trSeen[i]==h)seen=1;
    if(!seen&&trSeenN<64&&strcmp(trWhere,"HIGH IN THE TALLWOOD")){trSeen[trSeenN++]=h;if(trSeenN>1){score+=25;char b[140];snprintf(b,sizeof b,"%s \xc2\xb7 +25",trWhere);toast(b,0xffa8f0b0,2.2);}}}
  trPrompt[0]=0;
  if(trPanel<0&&!trRide.on){int a=0,b=0;switch(trTarget(&a,&b)){
    case 1:snprintf(trPrompt,sizeof trPrompt,"*F* play the %s synth",a<TRN?TSN[a]:"MOSSY FLOOR");break;
    case 2:{const TSpan*s=&tspan[a];const int o=b?TCON[a].a:TCON[a].b;snprintf(trPrompt,sizeof trPrompt,tvine[a].side==b&&!tvine[a].busy&&tvine[a].swT<=0?"*F* swing to %s":"*F* call the vine back (it is over at %s)",TSN[o]);(void)s;break;}
    case 3:snprintf(trPrompt,sizeof trPrompt,"*F* zip line down to %s",TSN[TCON[a].b]);break;
    case 4:snprintf(trPrompt,sizeof trPrompt,"*F* the spiral slide");break;
    case 5:snprintf(trPrompt,sizeof trPrompt,"*F* say hello to %s",tcr[a].name);break;
    case 6:snprintf(trPrompt,sizeof trPrompt,"Walk through the ring to go home");break;}}
  /* the air is thick with pollen: you fall like a seed */
  if(PL.vy<-14)PL.vy=-14;
  if(PL.y<trTerr(PL.x,PL.z)-3){PL.y=trTerr(PL.x,PL.z);PL.vy=0;PL.grounded=1;}
  birdT-=dt;if(birdT<=0){birdT=rnd(1.5,4.5);sndChirp(rnd(-1,1));}
  PL.hp=mind(100,PL.hp+dt*2);
}
/* ---- drawing ---- */
static void trRope(double x0,double y0,double z0,double x1,double y1,double z1,double w){
  const double dx=x1-x0,dy=y1-y0,dz=z1-z0,vx=(x0+x1)/2-CX,vy=(y0+y1)/2-CY,vz=(z0+z1)/2-CZ;
  double sx=dy*vz-dz*vy,sy=dz*vx-dx*vz,sz=dx*vy-dy*vx;const double l=hyp3(sx,sy,sz);if(l<1e-6)return;sx*=w/2/l;sy*=w/2/l;sz*=w/2/l;
  ctri(x0-sx,y0-sy,z0-sz,x0+sx,y0+sy,z0+sz,x1+sx,y1+sy,z1+sz,3);ctri(x0-sx,y0-sy,z0-sz,x1+sx,y1+sy,z1+sz,x1-sx,y1-sy,z1-sz,6);
}
static void tDrawCrit(const TCrit*c){
  static const double WH[3]={0.98,0.98,0.95},BK[3]={0.08,0.07,0.1},GL[3]={1,0.9,0.4},LF[3]={0.3,0.7,0.3},WD[3]={0.6,0.45,0.3},RF[3]={0.75,0.3,0.25};
  const int moving=c->state==1&&c->wi<c->nwp&&(c->wp[c->wi].k==WK_WALK||c->wp[c->wi].k==WK_GWALK||(c->wp[c->wi].k==WK_LIFT&&c->sub==1&&tlift[c->wp[c->wi].id].dock>=0));
  const double sw=moving?sin(c->ph)*0.55:0,bob=moving?fabs(sin(c->ph))*0.06:0,hop=sin(c->hop*M_PI)*0.35,t=trT+c->slot*1.3;
  const double*IC=TIC[c->carry];
  const M34 M=mC(2,mT(c->x,c->y+bob+hop,c->z),mRY(c->yaw));
  #define BALL(MM,x,y,z,sx,sy,sz,T) drawMeshO(&M_ICO,mMul(MM,mC(2,mT(x,y,z),mS(sx,sy,sz))),DO(.tint=T))
  switch(c->kind){
  case CK_BLOOMP:
    for(int s=-1;s<=1;s+=2){const M34 L=mMul(M,mC(2,mT(s*0.18,1.08,0),mRX(s*sw)));part3(L,0,-0.53,0,0.07,1.06,0.07,TX_FLAT,c->c2);part3(L,0,-1.05,0.08,0.18,0.07,0.28,TX_FLAT,c->c2);}
    BALL(M,0,1.5,0,0.55,0.5,0.55,c->c1);BALL(M,0,1.62,0.4,0.2,0.2,0.16,WH);BALL(M,0,1.63,0.53,0.09,0.09,0.06,BK);
    part3(M,0,1.95,0,0.62,0.04,0.62,TX_FLAT,BK);part3(M,0,2.12,0,0.36,0.32,0.36,TX_FLAT,BK);part3(M,0,2.0,0,0.38,0.06,0.38,TX_FLAT,c->c2);
    part3(M,0,1.0,0.22,0.34,0.24,0.3,TX_FLAT,IC);break;
  case CK_SNOOT:
    part3(M,0,0.85,0,0.66,0.56,1.1,TX_FLAT,c->c1);
    for(int a=-1;a<=1;a+=2)for(int b=-1;b<=1;b+=2){const M34 L=mMul(M,mC(2,mT(a*0.22,0.6,b*0.38),mRX((a*b>0?1:-1)*sw)));part3(L,0,-0.3,0,0.14,0.6,0.14,TX_FLAT,c->c2);}
    BALL(M,0,1.05,0.7,0.32,0.3,0.32,c->c1);for(int s=-1;s<=1;s+=2){BALL(M,s*0.15,1.15,0.95,0.07,0.07,0.05,BK);const M34 E=mMul(M,mC(2,mT(s*0.28,1.25,0.62),mRZ(s*(0.5+0.25*sin(t*3+s)))));part3(E,s*0.15,0,0,0.3,0.04,0.2,TX_FLAT,c->c2);}
    {M34 T=mMul(M,mT(0,0.98,0.98));for(int i=0;i<4;i++){T=mMul(T,mRX(0.25+0.22*sin(t*2.2+i*0.8)));part3(T,0,0,0.14,0.12-i*0.015,0.12-i*0.015,0.3,TX_FLAT,c->c1);T=mMul(T,mT(0,0,0.28));}}
    for(int s=-1;s<=1;s+=2)part3(M,s*0.42,0.95,-0.05,0.2,0.36,0.5,TX_FLAT,IC);break;
  case CK_MOTH:{
    for(int s=-1;s<=1;s+=2){const M34 L=mMul(M,mC(2,mT(s*0.12,0.55,0),mRX(s*sw)));part3(L,0,-0.28,0,0.07,0.56,0.07,TX_FLAT,BK);}
    BALL(M,0,1.0,0,0.32,0.55,0.28,c->c1);BALL(M,0,1.68,0.05,0.25,0.24,0.24,c->c1);for(int s=-1;s<=1;s+=2)BALL(M,s*0.12,1.72,0.24,0.08,0.09,0.05,BK);
    const double fl=0.35+0.35*sin(t*(moving?9:2.5));
    for(int s=-1;s<=1;s+=2){const M34 W=mMul(M,mC(3,mT(s*0.1,1.25,-0.22),mRY(s*fl),mRZ(s*0.2)));part3(W,s*0.45,0,0,0.9,1.0,0.03,TX_FLAT,c->c2);
      const M34 A=mMul(M,mC(2,mT(s*0.08,1.88,0.08),mRZ(-s*0.45)));part3(A,0,0.22,0,0.03,0.44,0.03,TX_FLAT,BK);
      drawMeshO(&M_ICO,mMul(A,mC(2,mT(0,0.46,0),mS(0.07,0.07,0.07))),DO(.lit=1,.tint=GL));}
    part3(M,0,0.95,0.3,0.3,0.24,0.14,TX_FLAT,IC);break;}
  case CK_FROG:{
    for(int s=-1;s<=1;s+=2){const M34 L=mMul(M,mC(2,mT(s*0.28,0.35,-0.05),mRX(s*sw)));part3(L,0,-0.15,0.1,0.18,0.36,0.42,TX_FLAT,c->c1);part3(L,0,-0.33,0.25,0.3,0.05,0.34,TX_FLAT,c->c1);}
    BALL(M,0,0.8,0,0.55,0.5,0.5,c->c1);BALL(M,0,0.72,0.2,0.42,0.36,0.34,WH);
    for(int s=-1;s<=1;s+=2){BALL(M,s*0.24,1.22,0.22,0.15,0.15,0.15,WH);BALL(M,s*0.25,1.24,0.34,0.07,0.08,0.05,BK);}
    part3(M,0,1.05,0.47,0.36,0.04,0.04,TX_FLAT,BK);
    const M34 U=mMul(M,mC(2,mT(0.32,0.9,0.1),mRY(t*0.6)));part3(U,0,0.75,0,0.05,1.6,0.05,TX_FLAT,WD);BALL(U,0,1.6,0,1.05,0.16,1.05,LF);
    part3(M,-0.42,0.75,0.12,0.26,0.26,0.26,TX_FLAT,IC);break;}
  case CK_TWIG:{
    for(int s=-1;s<=1;s+=2){const M34 L=mMul(M,mC(2,mT(s*0.1,0.8,0),mRX(s*sw)));part3(L,0,-0.4,0,0.07,0.8,0.07,TX_FLAT,c->c1);
      const M34 A=mMul(M,mC(3,mT(s*0.12,1.55,0),mRX(-s*sw*0.8),mRZ(s*0.35)));part3(A,0,-0.45,0,0.05,0.9,0.05,TX_FLAT,c->c1);}
    part3(M,0,1.2,0,0.14,0.9,0.12,TX_FLAT,c->c1);BALL(M,0,1.8,0,0.21,0.22,0.2,c->c1);for(int s=-1;s<=1;s+=2)BALL(M,s*0.08,1.84,0.17,0.05,0.06,0.04,BK);
    for(int i=0;i<6;i++){const M34 H=mMul(M,mC(3,mT(0,1.95,0),mRY(i*1.05+0.3*sin(t+i)),mRZ(0.5)));part3(H,0,0.18,0,0.16,0.36,0.04,TX_FLAT,LF);}
    part3(M,0,2.3,0,0.32,0.22,0.32,TX_FLAT,IC);break;}
  default:{ /* the housesnail: a little house on its shell, smoke from the chimney */
    const double str=moving?0.06*sin(c->ph*0.5):0;
    part3(M,0,0.18,0.1+str,0.5,0.34,1.5,TX_FLAT,c->c1);BALL(M,0,0.42,0.75,0.24,0.26,0.24,c->c1);
    for(int s=-1;s<=1;s+=2){const M34 E=mMul(M,mC(2,mT(s*0.1,0.6,0.82),mRZ(-s*0.25+0.1*sin(t*2+s))));part3(E,0,0.2,0,0.04,0.4,0.04,TX_FLAT,c->c1);BALL(E,0,0.42,0,0.07,0.07,0.07,BK);}
    BALL(M,0,0.82,-0.15,0.62,0.6,0.58,c->c2);
    part3(M,0,1.62,-0.15,0.5,0.42,0.5,TX_FLAT,WD);const M34 R=mMul(M,mC(2,mT(0,1.9,-0.15),mRZ(M_PI/4)));part3(R,0,0,0,0.42,0.42,0.6,TX_FLAT,RF);
    part3(M,0.14,2.05,-0.28,0.08,0.3,0.08,TX_FLAT,BK);part3(M,0,1.55,0.12,0.14,0.22,0.02,TX_FLAT,GL);
    for(int i=0;i<3;i++){const double u=fmod(t*0.4+i/3.0,1);cMat(TX_FLAT,200,200,210,1,2,1);kDot(c->x+0.14,c->y+2.25+u*1.2,c->z,0.08+0.1*u);}
    part3(M,-0.3,0.45,-0.55,0.24,0.24,0.24,TX_FLAT,IC);break;}
  }
  #undef BALL
}
static void tDrawLift(const TLift*L){
  static const double WD[3]={0.68,0.5,0.32},IR[3]={0.3,0.3,0.32},RP[3]={0.55,0.45,0.3};
  const double y=L->y,top=L->sy[L->ns-1];const M34 M=mC(2,mT(L->cx,y,L->cz),mRY(L->a));
  part3(M,0,-0.15,0,3.6,0.3,3.6,TX_PLANK,WD);
  for(int a=-1;a<=1;a+=2)for(int b=-1;b<=1;b+=2)part3(M,a*1.75,1.4,b*1.75,0.12,2.8,0.12,TX_FLAT,IR);
  part3(M,0,1.05,1.75,3.6,0.1,0.08,TX_PLANK,WD);for(int s=-1;s<=1;s+=2)part3(M,s*1.75,1.05,0,0.08,0.1,3.6,TX_PLANK,WD);
  if(L->dock<0)part3(M,0,1.05,-1.75,3.6,0.1,0.08,TX_PLANK,WD);
  part3(M,0,2.82,0,3.7,0.12,3.7,TX_PLANK,WD);part3(M,0,2.82,0,0.2,0.2,3.6,TX_FLAT,IR);part3(M,0,2.82,0,3.6,0.2,0.2,TX_FLAT,IR);
  cMat(TX_FLAT,150,120,80,1,0,1);trRope(L->cx,y+2.9,L->cz,L->cx,top+8.2,L->cz,0.08);
  const double ox=sin(L->a)*1.2,oz=cos(L->a)*1.2,cy=top+6-(y-L->sy[0])*0.9;trRope(L->cx+ox,cy+1.2,L->cz+oz,L->cx+ox,top+8.2,L->cz+oz,0.08);
  part3(mT(L->cx+ox,cy,L->cz+oz),0,0,0,0.9,1.6,0.9,TX_FLAT,RP);
  static const double LT[3]={1,0.85,0.4};drawMeshO(&M_ICO,mMul(M,mC(2,mT(0,2.6,0),mS(0.12,0.12,0.12))),DO(.lit=1,.tint=LT));
}
static void tDrawVine(int c){
  const TVineS*v=&tvine[c];double ax,ay,az,hx,hy,hz;tVineAnchor(c,&ax,&ay,&az);
  int rider=0;if(trRide.on&&trRide.type==TE_VINE&&trRide.id==c){hx=PL.x;hy=PL.y;hz=PL.z;rider=1;}
  for(int i=0;i<nTC&&!rider;i++){const TCrit*k=&tcr[i];if(k->state&&k->wi<k->nwp&&k->wp[k->wi].k==WK_VINE&&k->wp[k->wi].id==c&&k->sub==1){hx=k->x;hy=k->y;hz=k->z;rider=1;}}
  if(!rider){if(v->swT>0)tVinePos(c,v->side,1-v->swT/tVineDur(c),&hx,&hy,&hz);else{const TSpan*s=&tspan[c];hx=s->x[v->side];hy=s->y[v->side];hz=s->z[v->side];
      hx+=0.15*sin(trT*0.9+c);hz+=0.15*cos(trT*0.7+c);}}
  hy+=2.1;if(hyp2(hx-CX,hz-CZ)>FAR&&hyp2(ax-CX,az-CZ)>FAR)return;
  cMat(TX_LEAF,60,120,50,1,0,1);const int n=10;double px=ax,py=ay,pz=az;
  for(int i=1;i<=n;i++){const double u=(double)i/n,x=lerp(ax,hx,u),z=lerp(az,hz,u),y=lerp(ay,hy,u)-1.5*sin(M_PI*u);trRope(px,py,pz,x,y,z,0.16);px=x;py=y;pz=z;}
  static const double LF[3]={0.3,0.65,0.25},HD[3]={0.55,0.4,0.25};part3(mT(hx,hy,hz),0,0,0,0.12,0.5,0.12,TX_FLAT,HD);
  for(int i=0;i<4;i++)drawMeshO(&M_ICO,mC(3,mT(hx,hy+0.3,hz),mRY(i*1.6+c),mC(2,mT(0.18,0,0),mS(0.2,0.06,0.12))),DO(.tint=LF));
}
static void tDrawRack(int a){
  const TRack*r=&track[a];const MSyn*m=&MS[a];const double fx=sin(r->yaw),fz=cos(r->yaw),tx=cos(r->yaw),tz=-sin(r->yaw),y=r->y;
  #define RP(lx,ly,d) (r->x+tx*(lx)+fx*(d)),(y+(ly)),(r->z+tz*(lx)+fz*(d))
  static const int KMOD[MP_N]={3,0,0,0,1,1,0,2,2,3,4,4,4,5,5,6,7},KROW[MP_N]={2,0,2,3,0,1,1,0,1,0,0,1,2,0,1,0,0};
  static const double KN[3]={0.12,0.11,0.11},PT[3]={1,0.95,0.8};
  for(int i=0;i<MP_N;i++){const double lx=-1.4+0.175+KMOD[i]*0.35,ly=1.95-KROW[i]*0.34;const M34 K=mC(4,mT(RP(lx,ly,0.37)),mRY(r->yaw),mRX(M_PI/2),mRY(-(m->p[i]-0.5)*4.5));
    part3(K,0,0,0,0.13,0.06,0.13,TX_FLAT,KN);part3(K,0,0.035,0.035,0.02,0.02,0.06,TX_FLAT,PT);}
  for(int s=0;s<16;s++){const int on=s==m->shown,pl=m->prob[s]<m->p[MP_DENS];const double C[3]={on?1:pl?0.45:0.12,on?0.3:pl?0.08:0.05,on?0.2:0.04};
    drawMeshO(&M_UNIT,mC(3,mT(RP(-1.3+s*0.173,2.32,0.37)),mRY(r->yaw),mS(0.07,0.07,0.03)),DO(.lit=on,.tint=C));}
  for(int i=0;i<24;i++){const double v=clampd(m->scope[(m->sw+i*10)&255]*0.6,-0.5,0.5);static const double SC[3]={0.4,1,0.6};
    drawMeshO(&M_UNIT,mC(3,mT(RP(-1.38+0.0+i*0.025,0.85+v*0.18,0.37)),mRY(r->yaw),mS(0.02,0.02,0.02)),DO(.lit=1,.tint=SC));}
  /* the patch cables: audio path along the bottom, the LFO wherever it is patched */
  static const int DST[ML_N]={2,1,5,3,5};const int d=DST[clampi((int)(m->p[MP_LDEST]*ML_N),0,ML_N-1)];
  const int CA[6][2]={{0,1},{1,2},{2,3},{3,5},{6,5},{7,5}};static const double CC[7][3]={{230,70,60},{240,200,60},{70,160,240},{90,220,110},{240,130,40},{200,90,230},{255,255,255}};
  for(int k=0;k<7;k++){const int m0=k<6?CA[k][0]:4,m1=k<6?CA[k][1]:d;const double x0=-1.4+0.175+m0*0.35,x1=-1.4+0.175+m1*0.35,y0=k<6?0.78:0.95,y1=k<6?0.78:1.2;
    cMat(TX_FLAT,CC[k][0],CC[k][1],CC[k][2],1,0,1);double px=0,py=0,pz=0;
    for(int i=0;i<=8;i++){const double u=i/8.0,lx=lerp(x0,x1,u),ly=lerp(y0,y1,u)-(0.18+0.05*fabs(x1-x0))*sin(M_PI*u);double X,Y,Z;X=r->x+tx*lx+fx*0.42;Y=y+ly;Z=r->z+tz*lx+fz*0.42;
      if(i)trRope(px,py,pz,X,Y,Z,0.035);px=X;py=Y;pz=Z;}}
  #undef RP
}
static void trRender(void){
  if(MODE==3){FR=FG=FB=0;}else if(LUSHY){FR=LFOG[0];FG=LFOG[1];FB=LFOG[2];}else{FR=FOGC[0];FG=FOGC[1];FB=FOGC[2];}
  triCount=0;
  if(LUSHY)lushInit();
  drawSky();memset(zb,0,sizeof(float)*W*H);
  setWire(120,220,130);drawStatics(KSTv,nKST);
  setWire(255,220,140);
  for(int i=0;i<nTL;i++){const TLamp*l=&tlamp[i];const double d=hyp3(l->x-CX,l->y-CY,l->z-CZ);if(d>110)continue;const double fk=1+0.08*sin(trT*7+i),C[3]={l->r,l->g,l->b};
    drawMeshO(&M_ICO,mC(2,mT(l->x,l->y,l->z),mS(l->s*fk,l->s*fk,l->s*fk)),DO(.lit=1,.tint=C));
    if(d<45){const double G[3]={l->r*0.22,l->g*0.22,l->b*0.22};drawMeshO(&M_ICO,mC(2,mT(l->x,l->y,l->z),mS(l->s*3,l->s*3,l->s*3)),DO(.lit=1,.blend=2,.tint=G));}}
  setWire(230,200,150);for(int t=0;t<TRN;t++)if(hyp2(tlift[t].cx-CX,tlift[t].cz-CZ)<FAR)tDrawLift(&tlift[t]);
  setWire(120,240,120);for(int c=0;c<TNC;c++)if(TCON[c].type==TE_VINE)tDrawVine(c);
  setWire(255,230,160);for(int a=0;a<=TRN;a++)if(hyp3(track[a].x-CX,track[a].y-CY,track[a].z-CZ)<30)tDrawRack(a);
  setWire(255,170,220);for(int i=0;i<nTC;i++){const TCrit*c=&tcr[i];if(c->state==0)continue;if(hyp3(c->x-CX,c->y-CY,c->z-CZ)<90)tDrawCrit(c);}
  if(trRide.on&&trRide.type==TE_ZIP){static const double TR[3]={0.4,0.4,0.42};double x,y,z;tZipCable(trRide.id,pow(clampd(trRide.t/tZipDur(trRide.id),0,1),1.4),&x,&y,&z);part3(mT(x,y-0.15,z),0,0,0,0.3,0.3,0.5,TX_FLAT,TR);}
  if(thirdPerson){setWire(255,120,60);drawSoldier();}
  kWaterRect(TPX-TPR-8,TPZ-(TPR+8)/1.3,TPX+TPR+8,TPZ+(TPR+8)/1.3,3.6,0.9);
  if(hyp2(-CX,TGZ-CZ)<90){kGateSwirl(0,0,TGZ,0,trT);
    for(int i=0;i<14;i++){const double a=trT*0.3+i*0.45,x=sin(a+i)*(3+i*0.4),z=TGZ+cos(a*1.3)*(2.5+i*0.3)+(i&1?3:-3),y=0.8+1.4*(0.5+0.5*sin(trT*1.1+i*2.3)),f=0.6+0.4*sin(trT*5+i);
      cMat(TX_FLAT,120*f,255*f,150*f,1,2,1);kDot(x,y,z,0.07);}}
  ruleAim();ruleDrawWorld();if(!thirdPerson&&PL.alive&&ruleOut)drawRuleVM();
  if(MODE==RTM)rtResolve();
  if(LUSHY)drawFlare();
}

/* ---- switching ---- */
static void togglePeace(void){
  if(gstate!=GS_PLAY||!PL.alive)return;
  if(inCh){toast("THE SLIPGATE IS THE WAY HOME",0xffc8a0ff,2);return;}
  peace=!peace;rtStaticsBuilt=-1;
  if(peace){
    if(!peaceBuilt){peaceBuild();peaceSettle();pMeadows();}beachBuild();sgSetup();tgSetup();
    nMunis=0;OBJ.on=0;PL.reload=0;birdT=0.5;pSit=0;
    toast("PEACE. THE DRONES ARE GOING HOME.",0xff7dff8a,3);toast("Visit the dachas and the animals \xc2\xb7 F use \xc2\xb7 R eat \xc2\xb7 P back to war",0xffe8e4d2,4);toast("BEACH PARTY ON THE NORTH SHORE \xc2\xb7 COCONUT FUNWORLD \xc2\xb7 JET SKI RACE \xc2\xb7 THE MAGIC RIVER",0xffff6ad5,4);
    if(sgPlot>=0){char b[96];snprintf(b,sizeof b,"A SLIPGATE HUMS BEHIND %s",plots[sgPlot].n);toast(b,0xffc8a0ff,4);}
    if(tgPlot>=0){char b[96];snprintf(b,sizeof b,"A GREEN SLIPGATE BEHIND %s: THE TALLWOOD",plots[tgPlot].n);toast(b,0xffa8f0b0,4);}
    sndTone(0,0.5,OSC_SINE,523,523,0.06,0,1);sndTone(0.25,0.5,OSC_SINE,659,659,0.06,0,1);sndTone(0.5,0.9,OSC_SINE,784,784,0.06,0,1);
  }else{
    if(pRide>=0){critDismount();}beachOff();pSit=0;PL.crouch=0;spawnT=6;fpvT=18;nextObjective();
    toast("WAR. DRONES INBOUND.",0xffff5a3c,3);sndTone(0,0.4,OSC_SQUARE,330,220,0.06,0,0);
  }
}

static void peaceReset(void){trReset();ruleOut=0;msState=0;if(inCh){inCh=0;setFar(82,26);}chGateCD=0;peace=0;pSit=0;pRide=-1;beachReset();for(int i=0;i<nCrit;i++){crit[i].follow=0;crit[i].shorn=0;crit[i].cd=0;}pWater=0;pHarv=0;pGifts=0;memset(basket,0,sizeof basket);for(int i=0;i<nPlots;i++)plots[i].visited=0;
  for(int i=0;i<nGard;i++){gard[i].met=0;gard[i].want=-1;gard[i].lineT=0;}}
static void render3D(void){
  double cx,cy,cz,yaw,pit;
  if(gstate==GS_MENU){const double a=menuT*0.045;cx=96+sin(a)*46;cz=96+cos(a)*46;cy=terrainH(cx,cz)+17;yaw=atan2(96-cx,96-cz);pit=-0.26;}
  else{
    const double eye=lerp(1.62,1.0,PL.ch);
    PL.ecam+=(PL.y+eye-PL.ecam)*mind(1,lastDt*18);
    if(!PL.alive&&!thirdPerson){const double k=mind(1,PL.deathT*1.4);cx=PL.x;cz=PL.z;cy=lerp(PL.ecam,PL.y+0.35,k);yaw=PL.yaw;pit=lerp(PL.pitch,0.55,k);}
    else if(thirdPerson){
      const double head=PL.y+lerp(1.6,1.05,PL.ch),fx=sin(PL.yaw)*cos(PL.pitch),fy=sin(PL.pitch),fz=cos(PL.yaw)*cos(PL.pitch),rx=cos(PL.yaw),rz=-sin(PL.yaw);
      const double dd=PL.alive?3.6:3.6+PL.deathT;cx=PL.x-fx*dd+rx*0.6;cz=PL.z-fz*dd+rz*0.6;cy=head+0.35-fy*dd;const double g=inCh?-1e9:surfaceH(cx,cz)+0.4;if(cy<g)cy=g;yaw=PL.yaw;pit=PL.pitch;
    }else{cx=PL.x;cz=PL.z;cy=PL.ecam-fabs(sin(PL.bob))*0.05*PL.bobAmt-PL.landDip*0.3;yaw=PL.yaw;pit=PL.pitch;}
  }
  if(shake>0){yaw+=rnd(-1,1)*shake*0.02;pit+=rnd(-1,1)*shake*0.02;cy+=rnd(-1,1)*shake*0.05;}
  setCamera(cx,cy,cz,yaw,pit);
  SNAP=AFF=MODE==2;
  if(inCh){chRender();return;}
  if(MODE==3){FR=FG=FB=0;}else if(LUSHY){FR=LFOG[0];FG=LFOG[1];FB=LFOG[2];}else{FR=FOGC[0];FG=FOGC[1];FB=FOGC[2];}
  triCount=0;
  if(LUSHY){
    lushInit();drawSky();memset(zb,0,sizeof(float)*W*H);
    drawTerrainLush();drawStatics(statics,nStatics);if(peace)drawStatics(PSTv,nPST);drawStatics(LSTv,nLST);drawScenery();
    drawDynamic();drawWater();drawBlended();if(MODE==4)lushUnderwater();
  }else{
    drawSky();memset(zb,0,sizeof(float)*W*H);
    setWire(50,230,90);drawTerrain();drawStatics(statics,nStatics);if(peace){setWire(150,255,120);drawStatics(PSTv,nPST);}
    drawDynamic();drawBlended();
  }
  ruleAim();ruleDrawWorld();
  if(gstate!=GS_MENU&&!thirdPerson&&PL.alive){if(ruleOut)drawRuleVM();else if(!peace)drawViewModel();}
  if(MODE==RTM){rtResolve();lushUnderwater();}
  if(LUSHY)drawFlare();
}

/* =====================================================================
 *  2D: window framebuffer, blending, text
 * ===================================================================== */
static uint32_t*fb=NULL;            /* CW x CH, what gets sent to X */
static int*upX=NULL,*upY=NULL;      /* nearest-neighbour upscale tables */
static double gAlpha=1;             /* like ctx.globalAlpha */
static uint16_t*ovMap=NULL;         /* menu backdrop alpha (0..256) per pixel */
static uint8_t*vigMap=NULL;         /* hurt vignette ramp (0..255) per pixel */
static void buildMaps(void){
  free(ovMap);free(vigMap);ovMap=malloc(sizeof(uint16_t)*(size_t)CW*CH);vigMap=malloc((size_t)CW*CH);
  const double hx=CW/2.0,hy=CH/2.0,r0=CH*0.3,r1=CH*0.85;
  for(int y=0;y<CH;y++)for(int x=0;x<CW;x++){const size_t i=(size_t)y*CW+x;
    /* radial-gradient(ellipse at center, rgba(0,0,0,.1), rgba(0,0,0,.62)) */
    const double ex=(x+0.5-hx)/hx,ey=(y+0.5-hy)/hy,t=mind(1,sqrt((ex*ex+ey*ey)/2));ovMap[i]=(uint16_t)((0.1+0.52*t)*256);
    /* createRadialGradient(w/2,h/2,h*.3, w/2,h/2,h*.85) */
    const double dx=x+0.5-hx,dy=y+0.5-hy,d=sqrt(dx*dx+dy*dy);vigMap[i]=(uint8_t)(d<=r0?0:d>=r1?255:(d-r0)/(r1-r0)*255);}
}
#define RGBA(r,g,b,a) ((uint32_t)(((uint32_t)(int)((a)*255+0.5))<<24|(uint32_t)(r)<<16|(uint32_t)(g)<<8|(uint32_t)(b)))
#define HEX(h) (0xff000000u|(uint32_t)(h))
static inline void blendPx(uint32_t*d,uint32_t c,int a){ /* a: 0..256 */
  if(a<=0)return;
  if(a>=256){*d=c&0xffffff;return;}
  const uint32_t p=*d;const int ia=256-a;
  const uint32_t rb=((((p&0xff00ff)*ia)+((c&0xff00ff)*a))>>8)&0xff00ff,g=((((p&0x00ff00)*ia)+((c&0x00ff00)*a))>>8)&0x00ff00;*d=rb|g;}
static inline int alphaOf(uint32_t c){return (int)(((c>>24)&255)*gAlpha*256/255.0+0.5);}
static void fillRect(double x,double y,double w,double h,uint32_t c){
  int x0=(int)jsround(x),y0=(int)jsround(y),x1=(int)jsround(x+w),y1=(int)jsround(y+h);
  if(x0<0)x0=0;
  if(y0<0)y0=0;
  if(x1>CW)x1=CW;
  if(y1>CH)y1=CH;
  const int a=alphaOf(c);if(a<=0)return;
  for(int yy=y0;yy<y1;yy++){uint32_t*r=fb+(size_t)yy*CW;for(int xx=x0;xx<x1;xx++)blendPx(r+xx,c,a);}
}
static void strokeRect(double x,double y,double w,double h,double lw,uint32_t c){
  fillRect(x-lw/2,y-lw/2,w+lw,lw,c);fillRect(x-lw/2,y+h-lw/2,w+lw,lw,c);
  fillRect(x-lw/2,y+lw/2,lw,h-lw,c);fillRect(x+w-lw/2,y+lw/2,lw,h-lw,c);
}
/* simple scanline polygon fill (non-zero winding not needed: all shapes here are convex) */
static void fillPoly(const double*pts,int n,uint32_t c){
  double y0=1e9,y1=-1e9;for(int i=0;i<n;i++){if(pts[i*2+1]<y0)y0=pts[i*2+1];if(pts[i*2+1]>y1)y1=pts[i*2+1];}
  int ys=(int)ceil(y0-0.5),ye=(int)ceil(y1-0.5);if(ys<0)ys=0;if(ye>CH)ye=CH;const int a=alphaOf(c);if(a<=0)return;
  for(int y=ys;y<ye;y++){const double yc=y+0.5;double xs[16];int nx=0;
    for(int i=0;i<n&&nx<16;i++){const double ax=pts[i*2],ay=pts[i*2+1],bx=pts[((i+1)%n)*2],by=pts[((i+1)%n)*2+1];
      if((ay<=yc&&by>yc)||(by<=yc&&ay>yc))xs[nx++]=ax+(yc-ay)/(by-ay)*(bx-ax);}
    for(int i=1;i<nx;i++){double v=xs[i];int j=i-1;while(j>=0&&xs[j]>v){xs[j+1]=xs[j];j--;}xs[j+1]=v;}
    for(int i=0;i+1<nx;i+=2){int xa=(int)ceil(xs[i]-0.5),xb=(int)ceil(xs[i+1]-0.5);if(xa<0)xa=0;if(xb>CW)xb=CW;uint32_t*r=fb+(size_t)y*CW;for(int x=xa;x<xb;x++)blendPx(r+x,c,a);}
  }
}
static void thickLine(double x0,double y0,double x1,double y1,double w,uint32_t c){
  double dx=x1-x0,dy=y1-y0,l=hyp2(dx,dy);if(l<1e-6)return;const double nx=-dy/l*w/2,ny=dx/l*w/2;
  const double ex=dx/l*w/2,ey=dy/l*w/2; /* square caps so polyline corners close */
  const double p[8]={x0-ex+nx,y0-ey+ny,x1+ex+nx,y1+ey+ny,x1+ex-nx,y1+ey-ny,x0-ex-nx,y0-ey-ny};fillPoly(p,4,c);}

/* ---- embedded font: Courier 10 Pitch Bold, rasterized to a 1-bit atlas ----
 * (c) Copyright 1989-1992, Bitstream Inc., Cambridge, MA.
 * You are hereby granted permission under all Bitstream propriety rights to use,
 * copy, modify, sublicense, sell, and redistribute the 4 Bitstream Charter (r)
 * Type 1 outline fonts and the 4 Courier Type 1 outline fonts for any purpose
 * and without restriction; provided, that this notice is left intact on all
 * copies of such fonts and that Bitstream's trademark is acknowledged as shown
 * below on all unmodified copies of the 4 Charter Type 1 fonts.
 * BITSTREAM CHARTER is a registered trademark of Bitstream Inc.
 * Glyph order: ASCII 32..126, then U+00B7 U+00D7 U+2014 U+2013 U+25B6 U+25BC U+2212. */
#define FONT_PX 40 /* em size the glyphs were rasterized at */
#define FONT_CW 26
#define FONT_CH 44
#define FONT_BASE 32
#define FONT_NG 102
static const char FONT_BOLD_B64[]=
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAeAAAHgAAD8AAA"
"/AAAPwAAB4AAAeAAAHgAAB4AAAeAAAHgAAB4AAAeAAAHgAAB4AAAeAAADAAAAAAAAMAAAPwAAH+AAB/gAAf4AAD8AAAeAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAHh4AB8+AAfHgAHh4AB4eAAeHgADhwAA4cAAOHAADAwAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAMMAAH"
"nAAB5wAAecAAHnAABxwAAccAAHHAABxwAAccAB//4Af/+AH//gAHPAADzwAA88AAPPAAf/+AH//gB//4ADzgAA84AAOOAADjgAA44AAOOAADjgAA44AAOMAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAOAAADgAAA4AAB/8AB//gA//4Afz+AHwPgB8BwAfAMAH4AAB/gAAP+A"
"AD/4AAf/gAB/8AAD/gAAP4AcA+APAPgD4D4A/A+AP//gD//wAf/4AAP4AADwAAA8AAAPAAADwAAA8AAAGAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAD4AAB/gAA/8AAePAAHBwABwcAAcHAAHjwAA/8AAH+AAA+HgAAH4AAP4AAP4AAfwAAfwAAHh8AAh/gAA/8AAPHgADg4AB4OAAODgA"
"Dx4AA/8AAH+AAAfAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAB8AAB/4AA//A"
"AP/wAD44AA+AAAPgAAD8AAAfAAAH4AAB/HwA/58Af+fAPv/gD5/wB8P8AfB+AH4fgB/P8AP//wD//8Af+eAB8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAHgAAB4AAAeAAAHgAAB4AAAeAAAHgAAB4AAAeAAADAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AABgAAA4AAAeAAAPAAAHgAAD4AAA8AAAfAAAHwAAD4AAA+AAAfgAAHwAAB8AAAfAAAHwAAB8AAAfAAAHwAAB8AAAfgAAD4AAA+AAAPgAAB8AAAfAAAD4AAAe"
"AAAHwAAA8AAAHgAAAYAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAABgAAAeAAADwAAA8AAAHgAAB8AAAPgAAD4AAAfAAAHwAAB8AAA"
"PgAAD4AAA+AAAPgAAD4AAA+AAAPgAAD4AAA+AAAPgAAHwAAB8AAAfAAAPgAAD4AAB8AAAeAAAPgAADwAAB4AAAcAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAHgAAB4AAAeAAAHgAAx4wAfN+AH//gA//wAA/AAAPwAAH+AADzwAB8+AAeHgABAgAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAMAAAHgAAB4AAAeAAAHgAAB"
"4AAAeAAAHgAAB4AB///g///8P///B///gAHgAAB4AAAeAAAHgAAB4AAAeAAAHgAAB4AAAMAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAfg"
"AAP4AAD8AAA/AAAPgAAH4AAB8AAAfAAAHgAAD4AAA8AAAPAAADgAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAf/+AP//wD//8A///AP//wAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAD8AAB/gAAf4AAH+AAB/gAAPwAAB4AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"OAAAHgAAB4AAA+AAAPgAAHwAAB8AAAeAAAPgAADwAAB8AAAeAAAPgAADwAAB8AAAeAAAPgAADwAAB8AAAfAAAPgAAD4AAB8AAAfAAAPgAAD4AAA8AAAfAAAH"
"gAAA4AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAPwAAP/AAH/4AD//AB//4Afh+APwPwD8B8A+AfAPgHw"
"H4B+B+AfgfgH4H4B+B+AfgfgH4H4B+A+AfAPgHwD8B8A/A/AH4fgB//4AP/8AB/+AAP/AAA/AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAPAAA/wAAf8AAP/AAD/wAAZ8AAAfAAAHwAAB8AAAfAAAHwAAB8AAAfAAAHwAAB8AAAfAAAHwAAB8AAAfAAAHwAAB8AAA"
"fAAD//gB//8Af//AD//gAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAH8AAH/wAH/+AB//wA/n8A"
"PgfgB4H4AcB+AAAfgAAH4AAB8AAA/AAAPwAAH4AAD8AAB+AAA/AAAfgAAPwAAH4EAD8HgB+B4A//+AP//gH//4A//+AAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAfwAAf/AAP/4AH//AB8PwAMB8AAAfAAAHwAAB8AAA/AAB/gAA/gAAP8AAD/gAAH8AAA/gAA"
"H4AAA+AAAPgAAD4AAA+AHAfgD+fwA//8AP/+AA//AAD/AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AHgAAD8AAA/AAAfwAAP8AAD/AAB7wAAe8AAPPAADjwAB48AA8PAAPDwAHg8AB4PAA8D3AP//wD//8A///AH//gAAPAAADwAAP/gAH/8AB//AAf/gAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAf/8AH//gB//4Af/+AHwAAB8AAAfAAAHwAAB/+AAf/wAH/"
"+AB//wAfD+ADAfgAAD4AAA/AAAPwAAD8AAA+AAAPgAgH4A/v+AP//AD//gAf/wAB/wAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAA/gAB/4AA/+AA/+AAfwAAH4AAD8AAA+AAAfAAAHwAAB9/AA//4AP//AD//4A/x+APwPgD8D8A/AfAPgHwB8B8AfAfAHwPgA+H4"
"AP/8AB//AAP/AAA/AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAP//AD//wA//8Af//AHgHgAwB"
"4AAAeAAAPgAADwAAB8AAAfAAAHgAAD4AAA+AAAPgAAHwAAB8AAAfAAAPwAAD4AAA+AAAfgAAHwAAB8AAA/AAAPgAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAH+AAD/4AD//AB//4Afh+APwPwD4B8A+AfAPwPwB8D4Afh+AD//AAf/gAD/wAD//AB/P4AfA+APgHw"
"D4B8A+AfAPgHwD8D8Afh+AH//gA//wAH/4AAf4AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAfwAAf/"
"AAP/4AH//AB+PwA/A+APgPgD4D4A+A/APgPwD4D8A/B/AH4/wB//8AP//AB//gAP74AAA+AAAfgAAHwAAD8AAB+AAA/AAP/gAH/wAB/4AAfwAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAeAAAPwAAH+AAB/gA"
"Af4AAH+AAA/AAAAAAAAAAAAAAAAAAAAD8AAB/gAAf4AAH+AAB/gAAPwAAB4AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAD8AAB/gAAf4AAH+AAB/gAAPwAAB4AAAAAAAAAAAAAAAAfgAAP4AAD8AAA/AAAPgAAH"
"4AAB8AAAfAAAHgAAD4AAA8AAAPAAADgAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAOAAAPgAAf4AAf+A"
"Af+AAf+AAf+AAf+AAf8AAH8AAB/gAAP+AAA/4AAD/wAAP/AAA/8AAD/gAAP4AAA+AAABAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAH//+D///w///8H//+AAAAAAAAAAAAAAAAAAf//4P///D///wf/"
"/4AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAABwAAAfAAAH+AAB/4AAH/gAAf+AAB/4AAH/gAAP+AAA/gAAf4AAf8AAf8AA/8AA/8AA/8AAf8AAH8AAB8AAAIAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAB/AAD/8AA//gAP/8ADwfAA4H4AOA+AAAPgAAH4AAD8AAD/AAD/gAA/"
"gAAfgAAHwAAB8AAAOAAAAAAAAAAAAfAAAP4AAD+AAA/gAAP4AAB8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAYAAB/wAA/+AAf/wAPx8AHwPAB8D4AeA+APgHgDwf4A8P+APH/gDzx4A88eAPOHgDzh4A88+APP/gDx/8A+P/APgAAB4AAAfAAAHwAAA+AAAH/4AB/+A"
"AH/gAAfgAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAB/8AA//gAP/4AB/+AAD/wAA98AAPf"
"AAHz4AB4+AAePwAPB8ADwfAB//4Af/+AH//gD//8A8AfAPAHwHwB+H/B/5/4/+f+H/n/B/4AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAf/8AP//wD//+Af//wD8H8AfA/AHwPwB8D8AfB/AH//gB//wAf/+AH//wB8D+AfAPgHwD8B8A/AfAPw"
"HwP4H//+D///A///gH//gAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAD+MAD//gB//"
"4B//+Af5/gPwH4H4A+B+AHgfgB4PwAMD8AAA/AAAPwAAD8AAA/AAAPwAAB+AAAfgAAH8AOA/APgH+f8B//+AP//AA//AAD/AAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAH/8AD//4A///AH//4A/H/AHwfwB8B+AfAfgHwD4B8A/AfAPwHwD8B8A/A"
"fAPwHwD4B8B+AfAfgHwfwB8/8B//+A///AP//gB//gAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAf//wP//+D///gf//4D8A+AfAHgHwB4B8eeAfHiAH/4AB/+AAf/gAH/4AB8eAAfHnAHwB4B8AeAfAHgHwD4H//+D///g///4H//+AAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAB///gf//4H//+B///gHwB4B8AeAfAHgHx54B"
"8eMAf/gAH/4AB/+AAf/gAHx4AB8eAAfAAAHwAAB8AAAfAAAf+AAH/gAB/4AAf+AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAP4wAP/+AP//gH//4D/n+A/AfgfgD4H4A+B8AHg/ABwPwAAD8AAA/AAAPwf/j8H/4/B/+PwP/B+APgfgD4D8A+A/w"
"/gH//4A//+AD//AAP+AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAf8/4P/P/D/z/wf"
"8/4D8D8AfA+AHwPgB8D4AfA+AH//gB//4Af/+AH//gB8D4AfA+AHwPgB8D4AfA+AHwPwH/P+D/z/w/8/8H/P+AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAf/+AH//gB//4Af/+AAPwAAD8AAA/AAAPwAAD8AAA/AAAPwAAD8AAA/AAAPwAAD8"
"AAA/AAAPwAAD8AAA/AAH//gB//4Af/+AH//gAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAD//AB//wAf/8AD//AAB8AAAfAAAHwAAB8AAAfAAAHwAAB8AAAfADAHwB4B8AeAfAHgHwB8B8AfA/AHwPwB/P8Af/+AH//gA//wAB/gAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAf8f4P/P/D/z/wf8/4D8H4AfD8AHx+AB8/AAffgAH/w"
"AB/8AAf/gAH/8AB//gAfn4AHw/AB8PwAfB+AHwPgH/D/D/wfw/8H8H/A/AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAD/8AA//gAP/4AD/+AAD4AAA+AAAPgAAD4AAA+AAAPgAAD4AAA+AAAPgAAD4A8A+APAPgDwD4A8A+APAPgHw///8P///D"
"///w///8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAPwA/H+Af5/gH+f8D/h/A/"
"gfwP4H+H+B/h/gf8f4H/P+B9zvgfe74H3++B8/PgfPz4Hz8+B8eHgeDB4HwA+H+Af5/wP+f8D/n+Af4AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAfgf8P8P/D/j/w/4/8D/B8A/wfAP+HwD/h8A/8fAPvnwD758A+ffAPn3wD4/8A+P/APh/wD"
"4P8A+D/APgfwP/H8D/w/A/8PwH/B8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAD8A"
"AH/4AD//AB//4A///APwPwH4B+B+Afg/AD8PwA/D8APw/AD8PwA/D8APw/AD8PwA/D8APwfgH4H4B+A/A/AP//wB//4AP/8AB/+AAD8AAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAD//AB//8Af//wD//8Af//gDwH4A8B+APAPgDwH4A8B+APj/gD"
"//wA//8AP/8AD/8AA8AAAPAAADwAAB+AAA/8AAf/gAH/4AA/8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAA/AAB/+AA//wAf/+AP//wD8D8B+AfgfgH4PwA/D8APw/AD8PwA/D8APw/AD8PwA/D8APw/AD8H4B+B+AfgPwPwD/P8Af/+AD//AAf/"
"gAB/AAA4AAAf+GAP//gD//8B//+AOAeAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAB//wAf//AH//4B///AHwfwB8D8Af"
"AfgHwHwB8D8AfB/AH//gB//wAf/4AH/+AB8fgAfD8AHw/gB8H4AfA/Af8P+H/h/h/4P4f8B8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAfzgAf/8AP//AH//wD+H8A/AfAPgHwD8A4A/AAAP+AAD/+AAf/8AD//gAf/8AA//AAA/4HgD+B8AfgfAH"
"4H4B+B/A/Af//wH//4B//8AOf8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAf//4P/"
"//D///w///8Pj8fDw/Dw8Pw8PD8PDw/Dw8Pw8GD8GAA/AAAPwAAD8AAA/AAAPwAAD8AAA/AAAPwAB//4Af/+AH//gB//4AAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAD/h/w/4f+f+H/j/h/wPgHwD4B8A+AfAPgHwD4B8A+AfAPgHwD4B8A+Af"
"APgHwD4B8A+AfAPgHwD4B8A/A/AH8/gB//4AP/8AB/+AAH+AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAP+D/H/x/5/8f+f+D/h+APgPgDwD8B8AfAfAHwHgB+D4APg+AD4PAA/HwAHx4AB8eAAfvgAD7wAA/8AAH/AAB/gAAf4AAD+AAA/AAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAB/wP+f8D/n/A/5/wP+HwA+B8APgfHj4Hz8+"
"B8/PgfPz4Dz88A93vAPc7wD3O8A/z/AP4fwD+H8A/h/APwPwB8D4AfA+AHgHgB4B4AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAB/z/Af+/4H/v+B/z/gH4fAA+HwAHz4AA/8AAP+AAB/gAAPwAAD8AAA/gAAf4AAP/AAHz4AB4/AA+HwAfB+Af"
"8/8P/P/D/z/wf4/4AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAH/H+B/z/gf8/4"
"H/H+Afg+AD4fAA+HwAHx4AB8+AAPvAAD/wAAf4AAH8AAA/AAAPwAAD8AAA/AAAPwAAD8AAP/8AH//gA//4AP/8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAH//gB//4A//+AP//gD4PwA+D8APh+AD4/AAcPwACH4AAD8AAA/AAAfgAAPw4AD"
"4eAB+HgA/B4APgeAH4HgD//4A//+AP//gD//4AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAA/wAAf8AAH/AAB8AAAfAAAHwAAB8AAAfAAAHwAAB8AAAfAAAHwAAB8AAAfAAAHwAAB8AAAfAAAHwAAB8AAAfAAAHwAAB8AAAfAAAHwAAB8AAAfA"
"AAHwAAB/wAAf8AAD/AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAOAAAHgAAB8AAAPAAAD4AAA+AAAHwAAB8AAAPgAAD4AAAfAAAHwAAA8AAAPgAAB"
"4AAAfAAADwAAA+AAAHgAAB8AAAPAAAD4AAA+AAAHwAAB8AAAPgAAD4AAAeAAAHgAAA4AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAB/gAAf8AAH/AAAHwAAB8AAAfAAAHwAAB8AAAfAAAHwAAB8AAAfAAAHwAAB8AAAfAAAHwAAB8AAAfAAAHwAAB8AAAfA"
"AAHwAAB8AAAfAAAHwAAB8AAAfAAB/wAAf8AAH+AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAwAAAeAAAPwAAH+AAD/wAA8+AAeHgAPA8AHg"
"DgBgAYAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAP////////////////8AAAAAAAAAAAAAAAAAAAAAAGAAADwAAA/AAAP8"
"AAAfwAAA+AAABgAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA/4AA//gAf/8AH//AB8H4AAA+AAAPg"
"AP/4AP/+AH//gD+D4B+A+AfgPgHwD4B+A+Afg/4D//+A///gH/34AfgAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAH4AAD/AAA/wAAH8AAA/AAAHwAAB8AAAfAAAHz8AB//wAf/+AH//wB/n8AfgfgHwH4B8A/AfAPwHgD8B8A/AfAPwHwH4D+B+B/5/g///wP//4B+"
"/8AAH8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAD8MAH//g"
"D//4B//+A/x/gPwH4H4A+B+AHgfAAwHwAAB8AAAfAAAH4AAB+ADAPwD4D/D+Af//AD//wAf/wAA/wAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAP+AAD/gAA/4AAP+AAAPgAAB4AAAeAAAHgAPx4AP/+AH//gD//4A/n+AfgfgH4D4B8A+A/APgPwB4D8A+A/APgH4"
"D4B+B/AP5/4D///Af//wD/34APwAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAA/gAB/+AA//wAf/+APwPwD4B8B8APgfAD4H//+B///gf//4HwAAB8AAAfgAwD8A+A/g/gH//4A//8AH/+AAP8AAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA/wAA/+AAf/gAP/4AD4AAB+AAAfAAAHwAAP/8AH//gB//4Af/+AAfgAAHwAAB8AAAf"
"AAAHwAAB8AAAfAAAHwAAB8AAAfgAB//wAf/+AH//gA//wAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA/AAA/9+Af//wP//8H+P+B+B/AfgPgPwD4D8A+A/APgPwD4B8A+AfgfgH8P4A//+AH//gA//4AD+eAAAHgAAB4"
"AAA+AAAPgA8f4AP/8AH//AA//AAH/AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAH8AAB/AAAfwAAH8AAAfAAAHwAAB8AAAfPwAH3+AB//wAf/"
"+AH8fgB+D4AfA+AHwPgB8D4AfA+AHwPgB8D4AfA+AHwPgB8D4B/z/gf8/8H/P/B/x/gAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAeAAAHgAAB4AAA+AAAHgAAB4AAAAAAAAAAAAAAAH/AAD/wAA/8AAH/AAAHwAAB8AAAfAAAHwAAB8AAAfAAAHwAAB8AAAfAAAHwA"
"B//8A///AP//wB//8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAcAAAPgAAD4AAA+AAAPgAADwAAAA"
"AAAAAAAAAAB//AA//wAP/8AB//AAAHwAAB8AAAfAAAHwAAB8AAAfAAAHwAAB8AAAfAAAHwAAB8AAAfAAAHwAAB8AAAfAAAHwAAD8ABh+AA//gAP/wAD/4AAf"
"4AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAH8AAB/AAAfwAAH8AAAfAAAHwAAB8AAAfAAAHw/wB8f8AfH/AHw/wB8fgAfPwAH34AB/8AAf/gA"
"H/8AB//AAfn4AHw/AB8H4B/B/gfw/8H8P/B/B/gAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAB/g"
"AA/8AAP/AAD/wAAD8AAAfAAAHwAAB8AAAfAAAHwAAB8AAAfAAAHwAAB8AAAfAAAHwAAB8AAAfAAAHwAAB8AAAfAAAPwAD//8A///AP//wB//4AAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAePgf/38H///h///4fz8+B"
"8fHgeHx8Hh4fB4eHweHh8Hh4fB4eHweHh8Hh4fB8fHx/n5+f5/f3+fn9/n5+AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAPwAfn+AH//wB//+Af+/gB+D4Afg+AHwPgB8D4AfA+AHwPgB8D4AfA+AHwPgB8D8B/z/gf8"
"/8H/P/B/x/gAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"H+AAH/4AD//AB//4A/x/AfwP4H4B+B8APg/AD8PwA/D8APw/AD8HwA+B+AfgfwP4D+H8Af/+AD//gAf/gAB/gAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAD8AH7/wD//+A///wH/n8A/gfgHwH4B8A/AfAPwHgD8B8A/AfA"
"PgHwH4B+B+Afx/AH//wB//4Af/8AHn8AB4AAAeAAAHgAAD8AAH/8AB//AAf/wAD/8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAD8AAD/34B///A///wP5/4H4H8B+A+A/APgPwD4D8AeA/APgPwD4B+A+AfgfgD+P4A//+AH//gA//4AD+eAAAHgAAB4AAAeAAAPw"
"AA//gAP/4AD/+AA//AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAB8Afx/gP9/8D///A///wB/g4Afw"
"AAH4AAB8AAAfAAAHwAAB8AAAfAAAHwAAB8AAD//gB//4Af/+AD//gAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA/3AA//4Af/+AH5/gD8D4A+AcAPwAAD/4AAf/wAH//AAf/4AB//AAA/wDwD8A+AfAPwPwD/n4A//+A"
"P//AB3/AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAeAAAHwAAB8AAAfAAAHwAAB8A"
"AAfAAB//8Af//AH//wB//4AB8AAAfAAAHwAAB8AAAfAAAHwAAB8AAAfAcAH9/gB//4AP/8AB/+AAP8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAB+D+A/w/gP8P4B/D+APwPgB8D4AfA+AHwPgB8D4AfA+AHwPgB8D4A"
"fA+AHwfgB+P+Af//gD//4Af5+AD8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAH+H+D/z/w/8/8H/H+A/A/AHwPgA+DwAPh8AD4fAAfPgAHz4AA+8AAP/AAD/gAAf4AAH8AAA/AAAPgAAB4AAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAB/gH+/4B//+Af//gH/PgAfB4eHgeHh4H"
"z8+B8/PgfPz4Dz++A9zvAPc7wD/P8A/z/AH4fwB+H4Afh+ADwPAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA/x/Af8/4H/P+B/x/AD8fAAfPgAD/wAAf4AAD8AAA/AAAf4AAP/AAHz4AD4fAD+P+B/z/gf8/4D+P8AAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAH+H+D/z/w/"
"8/8H/H+A/A/AHwPgA+DwAPh8AD4fAAfPgAHz4AA+8AAP/AAB/gAAf4AAH8AAA/AAAPgAAD4AAA8AAAfAAAHwAA//AAf/4AH/+AA//AAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAH//AB//4Af/+AH//AB4PwAeH4AHD8AAB+AAA/AAAfgAAPwwAH4eAD8HgA+B"
"4Af/+AP//gD//4Af/+AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA+AAAfwAA"
"P8AAD4AAA8AAAfAAAHwAAB8AAAfAAAHwAAB8AAAeAAAPgAAf4AAH4AAB+AAAf4AAA+AAAHgAAB8AAAfAAAHwAAB8AAAfAAAHwAAA8AAAPgAAD/AAAfwAAD4A"
"AAAAAAAAAAAAAAAAAAAAAAAMAAAHgAAB4AAAeAAAHgAAB4AAAeAAAHgAAB4AAAeAAAHgAAB4AAAeAAAHgAAB4AAAeAAAHgAAB4AAAeAAAHgAAB4AAAeAAAHg"
"AAB4AAAeAAAHgAAB4AAAeAAAHgAAB4AAAeAAAHgAAB4AAAeAAAHgAAB4AAAeAAAHgAAB4AAAeAAAHgAAB4AAAMAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAfAAAH8AAB/AAAH4AAAeAAAHgAAB4AAAeAAAHgAAB4AAAeAAAHwAAB+AAAP4AAB/AAAfwAAP4AAH4AAB8AAAeAAAHgAAB4AAAeAAAHgAAB4AA"
"AeAAAfgAAfwAAH8AAB8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAP4D"
"gP//4H//+B///AeD/gAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAABwAAA+AAAfwAAH8AAB/AAAPgAABwAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAHADAB4B4"
"AfA+AH4fgA/PwAH/4AA/8AAH+AAA/AAAf4AAP/AAH/4AD8/AB+H4AfA+AHgHgAAAQAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAD////////////9/"
"///AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAP////////////3///8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAACAAAA4AAAPAAAD8AAA/wAAP+AAD/4AA//AAP/8AD//wA//+AP//4D//4A/"
"/8AP/8AD/8AA/+AAP+AAD/AAA/AAAPAAADgAAAgAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAD///gf//wH//8A//+AP//gB//wAf/8AD/+AA//gAH/wAB/8AAP+AAD/gAAfwAAH8AAA+AAAPgAABwAAAcAAACAAAAgAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAf//wH//8B///Af//wAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAA";
static const char FONT_REG_B64[]=
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAOAAAHgAAB4AAA"
"eAAAHgAAB4AAAeAAAHgAAB4AAAeAAAHgAAB4AAAeAAAHgAAB4AAAeAAADAAAAAAAAAAAAHgAAD8AAB/gAAf4AAD8AAAeAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAHh4AB8+AAfHgAHh4AB4eAAeHgADhwAA4cAAOHAADAwAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAMYAAD"
"HAAAxwAAMcAADHAAAxgAAMYAAHGAABxgAAcYAB//4Af/+AD//AAHOAABzgAAc4AAHOAAf/+AH//gA//wABjgAAY4AAGOAABjgAAYwAAGMAADjAAA4wAAGMAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAGAAADgAAA4AAB/IAA//AAf/wAPA8ADgHAB4AwAeAAADgAAA+AAAH4A"
"AB/wAAH/AAAf4AAA/AAAD4AAAeAHAHgBwB4AeAeAH4fAB//gAf/wAAPgAABwAAAcAAAHAAABwAAAcAAAGAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAA+AAAf4AAPfAAHBwABwMAAcDAAHAwAA48AAP+AAA/DgAAH4AAH4AAP4AAPwAAPwAAHj8AAB/wAA8cAAMDgADA4AAwOAAODgA"
"DzwAAf4AAB8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAYAAAfwAAP+A"
"AHjgABwAAAcAAAHAAAB4AAAOAAADwAAA+AAAfw4AP8eAHnngB49wAcP4AHB+ABwPgAeD4AHx/gA//4AH8eAA8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAHgAAB4AAAeAAAHgAAB4AAAeAAAHgAAB4AAAeAAADAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAGAAADgAABwAAAcAAAPAAADgAAB4AAAeAAAPAAADwAAA8AAAeAAAHgAAB4AAAeAAAHgAAB4AAAeAAAHgAAB4AAAeAAADwAAA8AAAPAAABwAAAeAAADgAAA8"
"AAAHAAABwAAAOAAABgAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAYAAAHAAAA4AAAOAAADwAAAcAAAHgAAA4AAAPAAADwAAA8AAA"
"HgAAB4AAAeAAAHgAAB4AAAeAAAHgAAB4AAAeAAAHgAADwAAA8AAAPAAADgAAB4AAAeAAAPAAADgAAA4AAAcAAAGAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAHgAAB4AAAeAAADAAAwwwAfM+AH//gAf/gAAeAAAPwAAH+AADzwAA4cAAeHgABAgAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAMAAADAAAB4AAAeAAAHgAAB"
"4AAAeAAAHgAAB4AA///Af//4H//+AAeAAAHgAAB4AAAeAAAHgAAB4AAAeAAADAAAAwAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAfg"
"AAH4AAD8AAA/AAAPgAAD4AAB8AAAfAAAHgAAB4AAA8AAAPAAABgAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAP//wD//8A///AP//wAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAB4AAA/AAAf4AAH+AAB/gAAPwAAB4AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"GAAADgAAA4AAAcAAAHAAADgAAA4AAAcAAAHAAADgAAA4AAAeAAAHAAADwAAA4AAAeAAAHAAABwAAA4AAAOAAAHAAABwAAA4AAAOAAAHAAABwAAA8AAAOAAAD"
"gAAAwAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAHwAAH+AAD/wAB4eAAcDgAPA8ADgHAA4BwAeAeAHgHg"
"BwA4AcAOAHADgBwA4AcAOAHADgBwA4AeAeAHgHgA4BwAOAcADwPAAcDgAHh4AA/8AAH+AAA/AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAOAAA/gAAf4AAP+AAADgAAA4AAAOAAADgAAA4AAAOAAADgAAA4AAAOAAADgAAA4AAAOAAADgAAA4AAAOAAADgAAA4AAA"
"OAAADgAAf/wAP/+AD//gAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAH8AAH/gAD/8AB8HgAeA8A"
"HAPAAgBwAAAcAAAHAAADwAAA8AAAeAAAHgAADwAAB4AAA8AAAeAAAPAAAHgAADwAAB4AAA8AwAeAMAP//AD//wAf/8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAPwAAP/AAP/4ADweAAwDwAAA8AAAHAAABwAAA8AAAOAAAPAAAfgAAH8AAA/gAAB8AAAPAAA"
"B4AAAeAAAHgAAB4AAAeAAAHgBwDwAfB8AH/+AA/+AAB/AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"ADgAAB8AAA/AAAPwAAHcAABnAAA5wAAMcAAHHAADhwAA4cAAcHAAHBwADgcAA4HAAcBwAHAdAD//4A//+AH//AAAHAAABwAAAcAAA/wAAf8AAH/AAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAP/4AD/+AA//gAOAAADgAAA4AAAOAAADgAAA4AAAO/AAD/"
"8AA//gAOB8AAAPAAAB4AAAeAAADgAAA4AAAOAAAHgAAB4AAA8AHgeAD//gAf/gAA/gAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAA/AAA/4AA/8AAfAAAPgAADwAAB4AAA8AAAPAAADgAAA48AAe/wAH/+AB/HgAfA8AHwHgB4B4AeAeAHgDgB4B4AOAeADwHgA8Dw"
"AHh8AA/+AAH/AAAfAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAD//AB//4Af/+AHAHAAgBwAAA"
"cAAAOAAADgAAA4AAAcAAAHAAABwAAA4AAAOAAADgAABwAAAcAAAHAAADwAAA4AAAOAAAHgAABwAAA8AAAPAAADgAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAD8AAD/wAB/+AA8DwAOAcAHgHgB4B4AeAeAHgHgA4BwAPg8AD/+AAf/AAB/gAA/8AAeHgAPA8AHgHg"
"B4B4AcAOAHADgB4B4AOAeADwPAAf/gAD/wAAPwAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAPgAAP+"
"AAH/wAD4eAA4DgAeA8AHgHABwBwAcAeAHgHgB4B4AeA+ADwPgA+P4AH/+AA/3gADxwAAAcAAAPAAADgAAB4AAA8AAAfAAAfgAD/wAB/wAAPwAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAeAAAPwAAH+AAB/gA"
"Af4AAD8AAAeAAAAAAAAAAAAAAAAAAAAB4AAA/AAAf4AAH+AAB/gAAPwAAB4AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAB4AAA/AAAf4AAH+AAB/gAAPwAAB4AAAAAAAAAAAAAAAAAAAAHwAAD8AAA/AAAPgAAD"
"4AAB8AAAfAAAHgAAB4AAA8AAAPAAABgAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAMAAAPgAAfwAAfwA"
"AfwAAfwAAfwAA/wAAfwAAPwAAB/AAAH8AAAfwAAB/AAAH8AAAfwAAB/AAAD4AAAMAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAB///gf//4H//+AAAAAAAAAAAAAB///gf//4H//+AAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAwAAAfAAAD8AAAPwAAA/gAAD+AAAP4AAA/gAAD+AAAPwAAH4AAH8AAP8AAP4AAP4AAP4AAP4AAH4AAAwAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA+AAB/4AA//gAPB4ADgPAA4BwAAAcAAAHAAABwAAA8AAAeAAA/AAAf"
"gAAPgAADgAAA4AAAGAAAAAAAAAAAAPAAAH4AAD+AAA/gAAH4AAA8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAA/gAAf8AAPHAAHA4ABwOAA4DgAOAYADgGAAwfgAMf4AHHuABzhgAcwYAHMGAB3BgAcwYAHOOAAz/wAMf8ADgCAA4AAAOAAABwAAAcAAADgAAAf+A"
"AD/AAAfgAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAB/4AAf/AAD/wAAD8AAB3gAAc4AAGP"
"AADhwAA4cAAcHgAHA4ABwPAA4BwAP/8AH//gB//4AcAPAOABwDgAcA4AHg/wP+f8D/n/A/4AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAf/4AH//gB//+ADgHgA4A8AOAPADgDwA4A8AOAOADgPgA//wAP/+ADg/wA4A+AOAHgDgA4A4AOAOADg"
"DgB4A4A8B///Af//gH//gAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAD+MAD//AB//"
"wA8B8AeAPAPADwDgAcB4AHAeAAwHAAABwAAAcAAAPAAABwAAAcAAAHgAAB4AAAeAAADwAAA8ADAHwD4A/D8AH/+AA//AAD+AAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAH/8AB//wAf//ABwH4AcAfAHADwBwAeAcAHgHAA4BwAOAcADgHAA4BwAOA"
"cADgHAA4BwAeAcAHAHADwBwB4AcB+Af//AH//AB//AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAf//wP//8B///ADgBwA4AcAOAHADgBwA4MMAODgADg4AA/+AAP/gADg4AA4OAAOBAADgAwA4AcAOAHADgBwA4AcB///A///wH//8AAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAB///Af//4H//+APADgDwA4A8AOAPBDgDwYwA"
"8GAAP/gAD/4AA/+AAPBgADwYAA8EAAPAAADwAAA8AAAPAAADwAAH/4AB/+AAf/gAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAP4gAP/8AH//ADwPwB4A8A8APAOABwHgAIBwAAAcAAAPAAADwAAA8AAAPAP+DwH/wcB/8HgAcB4AHAPABwDwAcAeA"
"HAH4DwAf/8AD/+AAP+AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAf4f4H/P+B/h/gH"
"ADgBwA4AcAOAHADgBwA4AcAOAH//gB//4Af/+AHADgBwA4AcAOAHADgBwA4AcAOAHADgBwA4B/h/gf8/4H+H+AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAf/+AH//gB//4AAeAAAHgAAB4AAAeAAAHgAAB4AAAeAAAHgAAB4AAAeAAAHgAAB4"
"AAAeAAAHgAAB4AAAeAAAHgAB//4Af/+AH//gAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAH//AD//wAf/4AADgAAA4AAAOAAADgAAA4AAAOAAADgAAA4AAAOAAADgAgA4AcAOAHADgBwA4AcAOAHAHgB4B4AfA8AH//AAf/gAB/gAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAf8f4P/H+B/x/gDgPAA4HgAODwADh4AA48AAOeAADvA"
"AA/4AAP/AAD74AA8PAAOBwADgeAA4DwAOAcADgHgA4A4B/wPg/8B8H/AfAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAD/+AA//wAH/4AAHAAABwAAAcAAAHAAABwAAAcAAAHAAABwAAAcAAAHAAABwAYAcAOAHADgBwA4AcAOAHADgBwA4H//+D"
"///g///4AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAPwA/D+AfwfgH4D8D8A/A/"
"AOwNwDuHcA7hnAOYZwDnOcA5zHAOMxwDj8cA4+HAOHhwDhwcA4AHAOABwDgAcA4AHA/wH8f8D/j/A/wAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA/Af4P4H/D/B/gHwBwB+AcAfgHAHcBwB3gcAc4HAHHBwBxwcAcOHAHDxwBwccAcDnAHA5wB"
"wHcAcB/AHAPwBwD8B/wfAf8DwH/A4AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAD8A"
"AD/wAD//AB8D4AeAeAPADwDgAcB4AHgeAA4HAAOBwADw8AA8PAAPDwADwcAA8HAAOB4ADgeAB4DgAcA8APAHgHgB8D4AP/8AA/8AAD8AAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAH//AB//8Af//gAcB8AHAPABwB4AcAeAHAHgBwB4AcAeAHAPAB"
"wPwAf/4AH/4AB/gAAcAAAHAAABwAAAcAAAHAAAf/gAH/8AB/+AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAA/AAA/8AAf/gAPA8AHgHgDwA8A4AHAeAB4HgAeBwADgcAA4PAAPDwADw8AA8HAAPBwADgeAA4HgAeA4AHgPADwB4B4AfA+AD//AAP/"
"AAB/AAAYAAAP+EAH//gB4/wAIAwAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAB//gA//+AH//wAOA+ADgHgA4A4AO"
"APADgDgA4A4AOA+AD//AA//gAP/gADh4AA4PAAOB4ADgPAA4DwAOAeADgDwH/A/D/wHwf8A8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAPzAAP/4AP/+ADwPgB4B4AcAOAPADgDwAAAcAAAHgAAB/AAAP/gAA/+AAD/4AAA+AAADwBAA8A4AHAOAB"
"wDwA8A8APAPwPgD//wA//4AOP4AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAf//4H/"
"/+B///gcHg4HB4OBweDgcHg4HB4OBweDgYHgYAB4AAAeAAAHgAAB4AAAeAAAHgAAB4AAAeAAAHgAAB4AAH/4AD//AAf/wAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAB/h/g/4f8H8D+AcAHAHABwBwAcAcAHAHABwBwAcAcAHAHABwBwAcAcAH"
"AHABwBwA8AcAPAHADgBwA4AeAOAHgHgA+DwAH/8AA/8AAD+AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAP8D/H/h/4/wP8DgAcA4AHAPABwBwA4AeAOADgHgA4BwAPAcABwOAAeDgADh4AA4cAAPHAABzgAAe4AADuAAA/AAAPwAAB4AAAeAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAB/wP+f8D/j+A/wcAA4HAAOBwMDgcHg4Dh4M"
"A4eDAOPxwDj8cA4zHAOM5wDnOcAdhnAHYdgB+HYAfg+AHwPgB8D4AfAeADgHgA4BwAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA/h/Af4f4D8D8AeAeADwPAAeDgAHhwAA88AAH+AAA/AAAPgAAB4AAA/AAAf4AAHOAADjwAB4eAA8DwAOAcAH"
"gHgH+H+B/h/gf4f4AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAH+D+D/h/gf4P4"
"B4A4AOAcADwPAAeDgADhwAA8cAAHOAAB7gAAPwAAB4AAAeAAAHgAAB4AAAeAAAHgAAB4AAAeAAB/+AA//wAP/4AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAD//AA//4AP/+AHgPABwDgAcB4AHA8ABweAAMHgAADwAAB4AAAeAAAPAAAHgAAB"
"wMAA8DgAeA4APAeADwHAB4BwAf/8AH//AB//wAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAB/gAAf4AAHgAAB4AAAeAAAHgAAB4AAAeAAAHgAAB4AAAeAAAHgAAB4AAAeAAAHgAAB4AAAeAAAHgAAB4AAAeAAAHgAAB4AAAeAAAHgAAB4AAAeA"
"AAHgAAB4AAAf4AAH+AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAMAAADgAAA4AAAPAAABwAAAcAAADgAAA4AAAHAAABwAAAOAAADgAAAcAAAHAAAA"
"4AAAOAAADwAAAcAAAHgAAA4AAAPAAABwAAAcAAADgAAA4AAAHAAABwAAAOAAADgAAAYAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAf4AAH+AAAHgAAA4AAAOAAADgAAA4AAAOAAADgAAA4AAAOAAADgAAA4AAAOAAADgAAA4AAAOAAADgAAA4AAAOAAADg"
"AAA4AAAOAAADgAAA4AAAOAAADgAAA4AAH+AAB/gAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAwAAAeAAAPwAAH+AABzwAA4cAAcDgAOAcADA"
"DAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAD////////////8AAAAAAAAAAAAAAAAAAAAAAEAAADwAAA+AAAH4"
"AAAfgAAA+AAABgAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAf4AAf/AAP/4ADwfAAQBwAAAcAAAHA"
"AH/wAP/8AH//AD4BwA8AcAOAHADgBwA4A8APAfAD4f+Af//wD/z4AfgAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAHwAAD8AAAfAAABwAAAcAAAHAAABwAAAcAAAHP8AB3/wAf/+AH8HwB8A8AeAHgHgA4BwAOAcADwHAA8BwAPAcADgHgB4B4AeAfAPAf8PwP3/4B8"
"/4AAH4AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAH8IAH//A"
"D//wB+H8A+AfAPADwHgA8B4AHAeAAAHAAABwAAAeAAAHgAAB4AAAPABwD4B8AfA+AD//AAf/gAB/AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAB+AAAfgAAH4AAAOAAADgAAA4AAAOAAADgAH44AH/uAD//gB8H4A8A+AeAHgHgA4B4AOAcADgHAA4BwAOAeADgHg"
"A4B8AeAPAPgB8P+Af//wB/78AP4AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAA/gAB/+AA//wAfA+APgHwDwA8A4AHAeAB4H//+B///gf//wHgAAB4AAAeAAADwAAA8AHgHwH4A//8AH/8AAf4AAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA/gAB/8AA//AAPAAADgAAB4AAAeAAAHgAAf/8AH//gB//4AA4AAAOAAADgAAA4AAAO"
"AAADgAAA4AAAOAAADgAAA4AAAOAAADgAAf/8AH//gB//wAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAH4+AH/vwD//4B8H4AcA+APAHgDgA4A4AOAOADgDgA4A4AOAPAHgD4D4AfB+AD//gAf+4AB+OAAADgAAA4"
"AAAOAAAHgAAB4AAB8AA/+AAP/AAB/AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAHwAAB+AAAPgAAA4AAAOAAADgAAA4AAAOPgADv+AA//gAPw"
"8ADwHAA4B4AOAOADgDgA4A4AOAOADgDgA4A4AOAOADgDgA4A4AOAOAP4P4H+H+B/h/gAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAOAAAHgAAB4AAAeAAAHgAAAAAAAAAAAAAAAAAAAH+AAD/gAAf4AAAOAAADgAAA4AAAOAAADgAAA4AAAOAAADgAAA4AAAOAAADgA"
"AA4AAf//AP//4B//8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAOAAADwAAA8AAAPAAADgAAAAAAAA"
"AAAAAAAAAAA//gAP/4AD/+AAADgAAA4AAAOAAADgAAA4AAAOAAADgAAA4AAAOAAADgAAA4AAAOAAADgAAA4AAAOAAADgAAA4AAAeAAAHgAAHwAD/4AA/8AAH"
"8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAH4AAB/AAAPwAAA8AAAPAAADwAAA8AAAPAAADw/wA8P8APB/ADw8AA8eAAPOAAD/AAA/wAAP+AA"
"D7wAA8cAAPDgADw8AA8HgAPA8APwP4H4D/B+A/wAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAD/g"
"AA/4AAP+AAADgAAA4AAAOAAADgAAA4AAAOAAADgAAA4AAAOAAADgAAA4AAAOAAADgAAA4AAAOAAADgAAA4AAAOAAADgAAA4AAf//AH//wB//8AAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA+Pgf/38H///A/H54Dg8OA"
"4ODgODg4Dg4OA4ODgODg4Dg4OA4ODgODg4Dg4OA4ODgODg4P4+Pn+Pj9/j4eAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAPgAfv+AH//gA/w8ADwHAA4B4AOAOADgDgA4A4AOAOADgDgA4A4AOAOADgDgA4A4AOAOAP4"
"P4H+H+B/h/gAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"H+AAH/4AD//AB8D4A+AfAPADwHgAeB4AHgeAA4HAAOBwADgeAA4HgAeB4AHgPADwD4B8AfA+AD//AAf/gAB/gAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAHx/AD9/8Af//gB/D8AfAPAHgB4B4AOAcADgHAA8BwAPAcA"
"DwHAA4B4AeAfAPgH4HwB//4Ad/8AHH8ABwAAAcAAAHAAABwAAAcAAAf/AAP/wAB/8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAfj4Af+/Af//gPw/gDwD4B4AeAeADgHAA4BwAOAcADgHAA4B4AOAeAHgDwD4A+B+AH//gA/+4AD+OAAADgAAA4AAAOAAADg"
"AAA4AAH/gAD/8AA/+AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAD8A/j/gP5/4B++eAD+AAA+AAAPA"
"AADwAAA4AAAOAAADgAAA4AAAOAAADgAAA4AAAOAAA//wAf/+AH//gAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAfzAAf/wAP/8AHgfABwBwAcAMAHAAAB4AAAf/wAD//AAP/wAAA+AAADgBgA4A8AOAPADgD8B4A//8A"
"P/+ABn+AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAMAAADgAAA4AAAOAAADgAAA4A"
"AAOAAB//8Af//AH//wADgAAA4AAAOAAADgAAA4AAAOAAADgAAA4AAAOAAADgDAA8H4AH/+AB/+AAH8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAB8D8A/A/gHwP4AcAOAHADgBwA4AcAOAHADgBwA4AcAOAHADgBwB4A"
"cAeAHAHgB4D4APB/gD//4Af8+AB8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAP8H/D/h/w/wf8DwA4AcAOAHgHAA4BwAPA8ABwOAAcHgAHhwAA4cAAPOAABzgAAdwAAD8AAA/AAAHgAABwAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAB/gH+f4B/n+Af4cAA4HAAOBwMDgeHhwD"
"h4cA4fHAOPxwBzc4AczOAHc7gA/OwAPh8AD4fAAeHgAHB4ABwOAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAB/h/gf4f4D+D+APAcAB4OAAPHAAB7gAAPwAAB4AAAfAAAP4AAHPAADh4ABwPAA8B4B/g/gf4f8H+D+AAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAH+D+D/g/wf"
"wP4BwA8AeAOADgHgA8BwAHA8AB4OAAOHgADxwAAc8AAHuAAA/AAAPwAAB4AAAeAAAHAAABwAAA4AAAOAAAHAAABwAAf/AAH/4AB/8AAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAD//gB//4Af/+AHAHgBwDwAcB4AAA8AAAeAAAPAAAHgAADwAAB4AAA8BgAeA"
"4APAOAH//gB//4Af/+AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAeAAAfwAA"
"H4AADwAAA8AAAOAAADgAAA4AAAOAAADgAAA4AAAOAAAHgAAPwAAH4AAB+AAAPwAAAeAAAHgAAA4AAAOAAADgAAA4AAAOAAADgAAA8AAAPAAAB+AAAfwAAB4A"
"AAAAAAAAAAAAAAAAAAAAAAAMAAAHgAAB4AAAeAAAHgAAB4AAAeAAAHgAAB4AAAeAAAHgAAB4AAAeAAAHgAAB4AAAeAAAHgAAB4AAAeAAAHgAAB4AAAeAAAHg"
"AAB4AAAeAAAHgAAB4AAAeAAAHgAAB4AAAeAAAHgAAB4AAAeAAAHgAAB4AAAeAAAHgAAB4AAAeAAAHgAAAwAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAeAAAH4AAB/AAADwAAAcAAAHAAABwAAAcAAAHAAABwAAAeAAAHgAAA8AAAPwAAB/AAAPwAAP4AADwAAB4AAAeAAAHAAABwAAAcAAAHAAABwAA"
"AcAAAPAAAfwAAH4AAB8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAADAA"
"AH/BwD//8A8/+AIA/AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAcAAAPgAAD4AAA+AAAHAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAABwAw"
"AeAcADwPAAeHgADzwAAf4AAD8AAAeAAAPwAAH+AADzwAB4eAA8DwAeAeADADAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAD////////////8A"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAP////////////wAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAACAAAA4AAAPAAAD8AAA/wAAP+AAD/4AA//AAP/8AD//wA//+AP//4D//4A/"
"/8AP/8AD/8AA/+AAP+AAD/AAA/AAAPAAADgAAAgAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAD///gf//wH//8A//+AP//gB//wAf/8AD/+AA//gAH/wAB/8AAP+AAD/gAAfwAAH8AAA+AAAPgAABwAAAcAAACAAAAgAAAAAAAAA"
"AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAf//wH//8B///AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
"AAAAAAAA";
static uint8_t fontBits[2][FONT_NG][FONT_CH][FONT_CW]; /* [0]=regular [1]=bold */
static void fontDecode(const char*b64,uint8_t(*dst)[FONT_CH][FONT_CW]){
  static const char*al="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";int map[256];for(int i=0;i<256;i++)map[i]=-1;for(int i=0;i<64;i++)map[(unsigned char)al[i]]=i;
  const size_t n=strlen(b64),total=(size_t)FONT_NG*FONT_CH*FONT_CW;size_t bit=0;
  for(size_t i=0;i<n;i+=4){uint32_t v=0;for(int j=0;j<4;j++){int c=i+j<n?map[(unsigned char)b64[i+j]]:0;if(c<0)c=0;v=v<<6|(uint32_t)c;}
    for(int b=23;b>=0;b--,bit++)if(bit<total){const size_t g=bit/(FONT_CH*FONT_CW),r=(bit/FONT_CW)%FONT_CH,c=bit%FONT_CW;dst[g][r][c]=(v>>b)&1;}}
}
static void fontInit(void){fontDecode(FONT_REG_B64,fontBits[0]);fontDecode(FONT_BOLD_B64,fontBits[1]);}
typedef struct{int key,gw,gh;double sc;uint8_t*a;}GlyphSet; /* key = half-pixel size*2 + weight */
#define NGS 40
static GlyphSet gsets[NGS];static int gsNext=0;
static GlyphSet*glyphSet(double size,int bold){
  const int key=(int)jsround(size*2)*2+(bold?1:0);
  for(int i=0;i<NGS;i++)if(gsets[i].a&&gsets[i].key==key)return &gsets[i];
  GlyphSet*g=&gsets[gsNext];gsNext=(gsNext+1)%NGS;free(g->a);
  const double sz=(key>>1)/2.0,sc=sz/FONT_PX;const int wt=key&1;g->key=key;g->sc=sc;g->gw=(int)ceil(FONT_CW*sc)+1;g->gh=(int)ceil(FONT_CH*sc)+1;
  g->a=calloc((size_t)FONT_NG*g->gw*g->gh,1);
  for(int gi=0;gi<FONT_NG;gi++){uint8_t*o=g->a+(size_t)gi*g->gw*g->gh;
    for(int y=0;y<g->gh;y++)for(int x=0;x<g->gw;x++){int cnt=0;
      for(int sy=0;sy<4;sy++)for(int sx=0;sx<4;sx++){const int fx=(int)floor((x+(sx+0.5)/4)/sc),fy=(int)floor((y+(sy+0.5)/4)/sc);
        if(fx>=0&&fy>=0&&fx<FONT_CW&&fy<FONT_CH)cnt+=fontBits[wt][gi][fy][fx];}
      o[y*g->gw+x]=(uint8_t)(cnt*16>255?255:cnt*16);}}
  return g;
}
static int glyphIndex(uint32_t cp){
  if(cp>=32&&cp<=126)return (int)cp-32;
  switch(cp){case 0xB7:return 95;case 0xD7:return 96;case 0x2014:return 97;case 0x2013:return 98;case 0x25B6:return 99;case 0x25BC:return 100;case 0x2212:return 101;}
  return '?'-32;
}
static int utf8Next(const char**s,uint32_t*cp){const unsigned char*p=(const unsigned char*)*s;if(!*p)return 0;
  if(p[0]<0x80){*cp=p[0];*s+=1;}else if((p[0]&0xE0)==0xC0&&p[1]){*cp=(uint32_t)(p[0]&0x1F)<<6|(p[1]&0x3F);*s+=2;}
  else if((p[0]&0xF0)==0xE0&&p[1]&&p[2]){*cp=(uint32_t)(p[0]&0x0F)<<12|(uint32_t)(p[1]&0x3F)<<6|(p[2]&0x3F);*s+=3;}
  else{*cp='?';*s+=1;}return 1;}
static int u8len(const char*s){int n=0;uint32_t cp;while(utf8Next(&s,&cp))n++;return n;}
#define ADV 0.6 /* Courier advance, in em */
static double textW(const char*s,double size,double ls){return u8len(s)*(size*ADV+ls);}
static int textBold=1; /* canvas HUD text is all bold; the HTML card mixes weights */
static void drawText(const char*s,double x,double y,uint32_t c,double size,double ls){
  GlyphSet*g=glyphSet(size,textBold);const int ca=alphaOf(c);if(ca<=0)return;const double adv=size*ADV+ls;
  const int top=(int)jsround(y-FONT_BASE*g->sc);uint32_t cp;int i=0;
  while(utf8Next(&s,&cp)){const int gi=glyphIndex(cp);const int gx=(int)jsround(x+i*adv-1*g->sc);i++;if(cp==' ')continue;
    const uint8_t*a=g->a+(size_t)gi*g->gw*g->gh;
    for(int yy=0;yy<g->gh;yy++){const int py=top+yy;if(py<0||py>=CH)continue;uint32_t*row=fb+(size_t)py*CW;
      for(int xx=0;xx<g->gw;xx++){const int px=gx+xx;if(px<0||px>=CW)continue;const int av=a[yy*g->gw+xx];if(av)blendPx(row+px,c,(av*ca)>>8);}}}
}
enum{AL_LEFT,AL_CENTER,AL_RIGHT};
static void txt(const char*s,double x,double y,uint32_t col,double size,int align){
  const double w=textW(s,size,0);if(align==AL_CENTER)x-=w/2;else if(align==AL_RIGHT)x-=w;
  const double o=maxd(1,size/12);drawText(s,x+o,y+o,RGBA(0,0,0,.8),size,0);drawText(s,x,y,col,size,0);
}

/* ---------------- HUD ---------------- */
static void bar(double x,double y,double w,double h,double f,uint32_t col){fillRect(x-2,y-2,w+4,h+4,RGBA(0,0,0,.55));fillRect(x,y,w*clampd(f,0,1),h,col);strokeRect(x-2.5,y-2.5,w+5,h+5,1,RGBA(255,255,255,.35));}
static void bracket(double x,double y,double r,uint32_t col){const double l=r*0.5,lw=maxd(1.5,2*UI);
  thickLine(x-r,y-r+l,x-r,y-r,lw,col);thickLine(x-r+lw/2,y-r,x-r+l,y-r,lw,col);thickLine(x+r-l,y-r,x+r-lw/2,y-r,lw,col);thickLine(x+r,y-r,x+r,y-r+l,lw,col);
  thickLine(x+r,y+r-l,x+r,y+r,lw,col);thickLine(x+r-lw/2,y+r,x+r-l,y+r,lw,col);thickLine(x-r+l,y+r,x-r+lw/2,y+r,lw,col);thickLine(x-r,y+r,x-r,y+r-l,lw,col);}
static void tri2(double x,double y,double s,double a,uint32_t col){const double c=cos(a),sn=sin(a),P[3][2]={{0,-s},{s*0.8,s*0.7},{-s*0.8,s*0.7}};double q[6];
  for(int i=0;i<3;i++){q[i*2]=x+P[i][0]*c-P[i][1]*sn;q[i*2+1]=y+P[i][0]*sn+P[i][1]*c;}fillPoly(q,3,col);}
static int projectPt(double x,double y,double z,double*o){const double dx=x-CX,dy=y-CY,dz=z-CZ,px=dx*M00+dz*M02,py=dx*M10+dy*M11+dz*M12,pz=dx*M20+dy*M21+dz*M22;
  if(pz<0.3)return 0;
  o[0]=HW+px*FOC/pz;o[1]=HH-py*FOC/pz;o[2]=pz;return 1;}
/* HUD */
static void chHUD(double c0,double y0,double cw,double span){
  if(chWorld){trHUD(c0,y0,cw,span);return;}
  const double s=UI,w=CW,h=CH;char b[200];
  {const double an=wrapA(atan2(0-PL.x,KGZ-PL.z)-PL.yaw),x=c0+clampd(an/(span/2),-1,1)*cw/2;tri2(x,y0-18*s,7*s,M_PI,HEX(0xc8a0ff));
    snprintf(b,sizeof b,"\xe2\x96\xb6 SLIPGATE HOME  %dm",(int)jsround(hyp2(PL.x,PL.z-KGZ)));txt(b,c0,y0+44*s,HEX(0xc8a0ff),14*s,AL_CENTER);}
  txt("CHATEAU DE CHAMBORD",16*s,30*s,HEX(0xffd78a),20*s,AL_LEFT);
  txt(chWhere,16*s,52*s,HEX(0xf2efe4),14*s,AL_LEFT);
  snprintf(b,sizeof b,"SCORE %d \xc2\xb7 PLACES %d",(int)floor(score),chSeen);txt(b,16*s,72*s,HEX(0xb9b39a),12*s,AL_LEFT);
  bar(16*s,h-38*s,220*s,8*s,PL.stam/100,HEX(0xffd400));
  if(chT<5.5){const double a=clampd(mind(chT/0.8,(5.5-chT)/1.2),0,1);gAlpha=a;
    txt("CHATEAU DE CHAMBORD",w/2,h*0.3,HEX(0xffd78a),44*s,AL_CENTER);txt("1519 \xc2\xb7 enchanted \xc2\xb7 walk anywhere, F to use things, the slipgate behind you goes home",w/2,h*0.3+30*s,HEX(0xe8e4d2),15*s,AL_CENTER);gAlpha=1;}
  if(chFlash>0.01)fillRect(0,0,w,h,RGBA(220,190,255,mind(0.85,chFlash)));
  /* speech */
  if(chSayT>0){gAlpha=mind(1,chSayT/0.5);
    double X=w/2,Y=h*0.78;if(chSayI>=0){double pp[3];const KArm*a=&karm[chSayI];if(projectPt(a->x,a->y+2.3,a->z,pp)&&pp[2]<20){X=pp[0]/W*w;Y=pp[1]/H*h;}}
    const double fs=14*s,tw=textW(chSay,fs,0)+20*s;fillRect(X-tw/2,Y-34*s,tw,30*s,RGBA(20,16,30,.8));strokeRect(X-tw/2,Y-34*s,tw,30*s,1,RGBA(200,160,255,.6));
    txt(chSay,X,Y-13*s,HEX(0xf2efe4),fs,AL_CENTER);gAlpha=1;}
  if(chPrompt[0]){const double fs=17*s,y=h*0.58;const char*p=chPrompt;int key=0;if(!strncmp(p,"*F* ",4)){p+=4;key=1;}
    const double tw=textW(p,fs,0),kw=key?fs*1.4+8*s:0,x0=w/2-(tw+kw)/2;
    fillRect(x0-10*s,y-fs-6*s,tw+kw+20*s,fs+16*s,RGBA(0,0,0,.45));
    if(key){fillRect(x0,y-fs-1*s,fs*1.4,fs+6*s,HEX(0xffd400));txt("F",x0+fs*0.7,y,HEX(0x1a1a12),fs,AL_CENTER);}
    txt(p,x0+kw,y,HEX(0xf2efe4),fs,AL_LEFT);}
}

/* the Tallwood HUD and its synth panel */
static void trPanelDraw(void){
  const double s=UI,w=CW,h=CH;const MSyn*m=&MS[trPanel];char b[120];
  const double PW=mind(w-20*s,720*s),PH=mind(h-20*s,470*s),X=w/2-PW/2,Y=h/2-PH/2;
  fillRect(X,Y,PW,PH,RGBA(14,20,16,.9));strokeRect(X,Y,PW,PH,2*s,RGBA(150,240,160,.7));
  snprintf(b,sizeof b,"%s \xc2\xb7 MODULAR SYNTH",trAreaName(trPanel));txt(b,X+16*s,Y+28*s,HEX(0xa8f0b0),18*s,AL_LEFT);
  /* the modules and their cables */
  static const char*MN[8]={"SEQ","OSC","VCF","VCA","LFO","ECHO","DRONE","KNOCK"};
  const double mx[8]={0,1,2,3,1.55,4,2.75,3.6},my[8]={0,0,0,0,1,0,1,1};double bx[8],by[8];const double mw=70*s,mh=26*s,gx=(PW-32*s-mw)/4.5,gy=34*s;
  for(int i=0;i<8;i++){bx[i]=X+16*s+mx[i]*gx;by[i]=Y+44*s+my[i]*gy;}
  const int dst=(int[]){2,1,5,3,5}[clampi((int)(m->p[MP_LDEST]*ML_N),0,ML_N-1)];
  static const int AP[6][2]={{0,1},{1,2},{2,3},{3,5},{6,5},{7,5}};
  for(int k=0;k<6;k++){const int a=AP[k][0],c=AP[k][1];thickLine(bx[a]+mw,by[a]+mh/2,bx[c],by[c]+mh/2,2*s,RGBA(240,200,80,.8));}
  {const double x0=bx[4]+mw/2,y0=by[4],x1=bx[dst]+mw/2,y1=by[dst]+mh;double px=x0,py=y0;
    for(int i=1;i<=12;i++){const double u=i/12.0,x=lerp(x0,x1,u),y=lerp(y0,y1,u)+14*s*sin(M_PI*u);thickLine(px,py,x,y,3*s,RGBA(200,90,230,.95));px=x;py=y;}}
  for(int i=0;i<8;i++){fillRect(bx[i],by[i],mw,mh,RGBA(40,52,44,1));strokeRect(bx[i],by[i],mw,mh,1*s,RGBA(170,230,180,.6));txt(MN[i],bx[i]+mw/2,by[i]+18*s,HEX(0xe8f4e0),12*s,AL_CENTER);}
  txt("OUT",bx[5]+mw+18*s,by[5]+18*s,HEX(0xffd27a),12*s,AL_LEFT);thickLine(bx[5]+mw,by[5]+mh/2,bx[5]+mw+14*s,by[5]+mh/2,2*s,RGBA(240,200,80,.8));
  /* the knobs */
  const double ly=Y+44*s+2.6*gy,rh=mind(17*s,(Y+PH-34*s-ly)/TPROWS),cw=PW*0.5;
  for(int i=0;i<TPROWS;i++){const double yy=ly+i*rh;const int sel=i==trSel;if(sel)fillRect(X+10*s,yy-rh+3*s,cw,rh,RGBA(80,140,90,.55));
    const char*nm=i<MP_N?MPNAME[i]:i==MP_N?"NEW PATTERN":"RESET PATCH";txt(nm,X+18*s,yy,sel?HEX(0xffffff):HEX(0xc8d8c4),12*s,AL_LEFT);
    if(i<MP_N){msValStr(m,i,b,sizeof b);txt(b,X+18*s+cw*0.42,yy,sel?HEX(0xffd27a):HEX(0xa8c0a4),12*s,AL_LEFT);
      if(!msSteps(i)){fillRect(X+cw*0.78,yy-8*s,cw*0.2,6*s,RGBA(0,0,0,.5));fillRect(X+cw*0.78,yy-8*s,cw*0.2*m->p[i],6*s,RGBA(150,240,160,.9));}}
    else txt(sel?"A / D \xe2\x96\xb6":"",X+18*s+cw*0.42,yy,HEX(0xffd27a),12*s,AL_LEFT);}
  /* the sequencer: notes that play are lit, the step now is bright; knocks underneath */
  {const double sx=X+cw+30*s,sw=PW-cw-46*s,cwid=sw/16,top=ly-8*s,hh=110*s;txt("SEQUENCE",sx,top-6*s,HEX(0xa8f0b0),12*s,AL_LEFT);
    for(int st=0;st<16;st++){const int pl=m->prob[st]<m->p[MP_DENS],on=st==m->shown;const double bh=hh*(0.15+0.85*m->deg[st]/13.0);
      fillRect(sx+st*cwid+1,top+hh-bh,cwid-2,bh,on?RGBA(255,120,90,1):pl?RGBA(150,240,160,.85):RGBA(80,90,84,.5));
      if(m->kprob[st]<m->p[MP_KNOCK]*0.9)fillRect(sx+st*cwid+cwid*0.3,top+hh+6*s,cwid*0.4,6*s,on?RGBA(255,210,120,1):RGBA(220,170,90,.8));}
    const double sy=top+hh+40*s,sh=mind(110*s,Y+PH-40*s-sy);txt("SCOPE",sx,sy-6*s,HEX(0xa8f0b0),12*s,AL_LEFT);fillRect(sx,sy,sw,sh,RGBA(0,0,0,.6));
    double px=sx,py=sy+sh/2;for(int i=0;i<128;i++){const double v=clampd(m->scope[(m->sw+128+i)&255],-1,1),x=sx+sw*i/127.0,y=sy+sh/2-v*sh*0.45;if(i)thickLine(px,py,x,y,1.5*s,RGBA(120,255,150,.95));px=x;py=y;}}
  txt("W / S choose \xc2\xb7 A / D turn \xc2\xb7 F close",X+PW/2,Y+PH-12*s,HEX(0xc8d8c4),12*s,AL_CENTER);
}
static void trHUD(double c0,double y0,double cw,double span){
  const double s=UI,w=CW,h=CH;char b[200];
  {const double an=wrapA(atan2(0-PL.x,TGZ-PL.z)-PL.yaw),x=c0+clampd(an/(span/2),-1,1)*cw/2;tri2(x,y0-18*s,7*s,M_PI,HEX(0xa8f0b0));
    snprintf(b,sizeof b,"\xe2\x96\xb6 SLIPGATE HOME  %dm",(int)jsround(hyp2(PL.x,PL.z-TGZ)));txt(b,c0,y0+44*s,HEX(0xa8f0b0),14*s,AL_CENTER);}
  txt("THE TALLWOOD",16*s,30*s,HEX(0xa8f0b0),20*s,AL_LEFT);
  txt(trWhere,16*s,52*s,HEX(0xf2efe4),14*s,AL_LEFT);
  snprintf(b,sizeof b,"SCORE %d \xc2\xb7 PLACES %d \xc2\xb7 TRADES SEEN %d \xc2\xb7 GIFTS %d \xc2\xb7 HEIGHT %dm",(int)floor(score),trSeenN,tTrades,trGifts,(int)jsround(maxd(0,PL.y)));txt(b,16*s,72*s,HEX(0xb9b39a),12*s,AL_LEFT);
  {int a=TRN;double bw=-1;for(int i=0;i<nMS;i++)if(MS[i].gainT>bw){bw=MS[i].gainT;a=i;}const MSyn*m=&MS[a];
    snprintf(b,sizeof b,"PLAYING: %s SYNTH",a<TRN?TSN[a]:"MOSSY FLOOR");txt(b,16*s,94*s,HEX(0xffd27a),12*s,AL_LEFT);
    const double x0=16*s+textW(b,12*s,0)+10*s;for(int st=0;st<16;st++){const int on=st==m->shown,pl=m->prob[st]<m->p[MP_DENS];fillRect(x0+st*9*s,86*s,7*s,8*s,on?HEX(0xff7a5a):pl?RGBA(150,240,160,.8):RGBA(255,255,255,.18));}}
  bar(16*s,h-38*s,220*s,8*s,PL.stam/100,HEX(0xffd400));
  if(trT<6){const double a=clampd(mind(trT/0.8,(6-trT)/1.2),0,1);gAlpha=a;
    txt("THE TALLWOOD",w/2,h*0.3,HEX(0xa8f0b0),44*s,AL_CENTER);txt("trees 300 m tall \xc2\xb7 treehouse folk trading all day \xc2\xb7 every tree has a synth you can play",w/2,h*0.3+30*s,HEX(0xe8e4d2),15*s,AL_CENTER);gAlpha=1;}
  if(trFlash>0.01)fillRect(0,0,w,h,RGBA(170,255,190,mind(0.85,trFlash)));
  /* the folk chatting near you */
  for(int i=0;i<nTC;i++){const TCrit*c=&tcr[i];if(c->state==0||c->sayT<=0||i==trSayI)continue;double pp[3];if(!projectPt(c->x,c->y+2.6,c->z,pp)||pp[2]>22)continue;
    gAlpha=mind(1,c->sayT/0.5);const double X=pp[0]/W*w,Y=pp[1]/H*h,fs=12*s,tw=textW(c->say,fs,0)+14*s;fillRect(X-tw/2,Y-22*s,tw,20*s,RGBA(20,30,22,.7));txt(c->say,X,Y-7*s,HEX(0xe8f4e0),fs,AL_CENTER);gAlpha=1;}
  if(trSayT>0){gAlpha=mind(1,trSayT/0.5);double X=w/2,Y=h*0.78;
    if(trSayI>=0){double pp[3];const TCrit*c=&tcr[trSayI];if(projectPt(c->x,c->y+2.7,c->z,pp)&&pp[2]<20){X=pp[0]/W*w;Y=pp[1]/H*h;}}
    const double fs=14*s,tw=textW(trSayS,fs,0)+20*s;X=clampd(X,tw/2+4,w-tw/2-4);fillRect(X-tw/2,Y-34*s,tw,30*s,RGBA(16,28,20,.85));strokeRect(X-tw/2,Y-34*s,tw,30*s,1,RGBA(150,240,160,.6));
    txt(trSayS,X,Y-13*s,HEX(0xf2efe4),fs,AL_CENTER);gAlpha=1;}
  if(trPrompt[0]){const double fs=17*s,y=h*0.58;const char*p=trPrompt;int key=0;if(!strncmp(p,"*F* ",4)){p+=4;key=1;}
    const double tw=textW(p,fs,0),kw=key?fs*1.4+8*s:0,x0=w/2-(tw+kw)/2;
    fillRect(x0-10*s,y-fs-6*s,tw+kw+20*s,fs+16*s,RGBA(0,0,0,.45));
    if(key){fillRect(x0,y-fs-1*s,fs*1.4,fs+6*s,HEX(0xffd400));txt("F",x0+fs*0.7,y,HEX(0x1a1a12),fs,AL_CENTER);}
    txt(p,x0+kw,y,HEX(0xf2efe4),fs,AL_LEFT);}
  if(trPanel>=0)trPanelDraw();
}

/* PEACE HUD: harvest stats, basket, prompt, speech bubbles, the nearest dacha on the compass */
static void beachLabel(const char*str,double x,double y,double z,double far,uint32_t col,double fs){
  double pp[3];if(!projectPt(x,y,z,pp)||pp[2]>far)return;const double X=pp[0]/W*CW,Y=pp[1]/H*CH,sz=UI*fs*clampd(36/pp[2],0.55,1.3);
  txt(str,X+1.5*UI,Y+1.5*UI,RGBA(0,0,0,.6),sz,AL_CENTER);txt(str,X,Y,col,sz,AL_CENTER);}
static void beachHUD(double c0,double y0,double cw,double span){
  const double s=UI,w=CW,h=CH;char b[160];
  if(PL.z>WORLD-90){
    beachLabel("COCONUT FUNWORLD",BFX0-0.5,BFLEV+5.6,200,100,HEX(0xff6ad5),22);
    beachLabel("BEACH PARTY \xc2\xb7 DJ KOKOS",96,BPLEV+6.5,196.3,100,HEX(0x2fe6ff),18);
    for(int i=0;i<nDnc;i++){const Dancer*d=&dnc[i];if(d->lineT<=0)continue;double pp[3];if(!projectPt(d->x,d->y+2.1,d->z,pp)||pp[2]>22)continue;
      const double X=pp[0]/W*w,Y=pp[1]/H*h,fs=13*s,tw=textW(d->line,fs,0)+16*s;gAlpha=mind(1,d->lineT/0.5);
      fillRect(X-tw/2,Y-44*s,tw,40*s,RGBA(30,12,28,.8));strokeRect(X-tw/2,Y-44*s,tw,40*s,1,RGBA(255,106,213,.6));tri2(X,Y-2*s,6*s,M_PI,RGBA(30,12,28,.8));
      txt(DNAME[d->name],X-tw/2+8*s,Y-28*s,HEX(0xff6ad5),11*s,AL_LEFT);txt(d->line,X-tw/2+8*s,Y-11*s,HEX(0xf2efe4),fs,AL_LEFT);gAlpha=1;}}
  if(!bSeen&&!bRace&&PL.z<WORLD-25){const double bx=96,bz=WORLD+8,an=wrapA(atan2(bx-PL.x,bz-PL.z)-PL.yaw),x=c0+clampd(an/(span/2),-1,1)*cw/2;
    tri2(x,y0-18*s,6*s,M_PI,HEX(0xff6ad5));snprintf(b,sizeof b,"\xe2\x96\xb6 BEACH PARTY  %dm",(int)jsround(hyp2(bx-PL.x,bz-PL.z)));txt(b,c0,y0+62*s,HEX(0xff6ad5),13*s,AL_CENTER);}
  if(bRace==1){snprintf(b,sizeof b,"%d",(int)ceil(bCount));txt(b,w/2,h*0.42,HEX(0xff6ad5),72*s,AL_CENTER);txt("JET SKI RACE \xc2\xb7 2 LAPS \xc2\xb7 UP THE MAGIC RIVER",w/2,h*0.42+34*s,HEX(0x2fe6ff),16*s,AL_CENTER);}
  if(bRace>=2&&nSki){const Ski*p=&sk[0];char t[16];fmtRace(t,sizeof t,p->fin?p->finT:bRaceT);
    if(!p->fin&&p->gate<NJGT){const int gi=p->gate%NJG;double gx,gy,gz,gyaw,ghw;jgPos(gi,&gx,&gy,&gz,&gyaw,&ghw);const double an=wrapA(atan2(gx-PL.x,gz-PL.z)-PL.yaw),x=c0+clampd(an/(span/2),-1,1)*cw/2;
      tri2(x,y0-18*s,8*s,M_PI,HEX(0xff6ad5));
      snprintf(b,sizeof b,"JET SKI RACE  %s  \xc2\xb7  LAP %d/%d  \xc2\xb7  GATE %d/%d  \xc2\xb7  %s OF %d",t,p->gate/NJG+1,NLAP,gi+1,NJG,ORD[skiRank(0)-1],nSki);txt(b,c0,y0+44*s,HEX(0xff6ad5),15*s,AL_CENTER);
      snprintf(b,sizeof b,p->gate==NJGT-1?"FINISH":gi==NJG-1?"LAP":gi==6?"THE FALLS":"GATE %d",gi+1);beachLabel(b,gx,gy+5.4,gz,120,HEX(0xffffff),18);}
    if(bBest>0){fmtRace(t,sizeof t,bBest);snprintf(b,sizeof b,"BEST %s",t);txt(b,c0,y0+62*s,HEX(0x2fe6ff),12*s,AL_CENTER);}
    for(int i=1;i<nSki;i++){const Ski*k=&sk[i];if(hyp2(k->x-PL.x,k->z-PL.z)<45)beachLabel(DNAME[dnc[k->dn].name],k->x,k->y+2.3,k->z,45,RGBA((int)(SKC[i][0]*255),(int)(SKC[i][1]*255),(int)(SKC[i][2]*255),1),12);}
    snprintf(b,sizeof b,"%d KM/H",(int)jsround(hyp2(p->spd,0)*3.6+(p->riv?RV_FLOW*3.6:0)));txt(b,16*s,h-128*s,p->air?HEX(0x2fe6ff):HEX(0xf2efe4),22*s,AL_LEFT);
    txt("BOOST",16*s,h-100*s,HEX(0xe8e4d2),12*s,AL_LEFT);bar(70*s,h-109*s,166*s,8*s,p->en/100,HEX(0x3aa0ff));
    if(bRace==3){int ord[NSKI];for(int i=0;i<nSki;i++)ord[i]=i;for(int i=0;i<nSki;i++)for(int j=i+1;j<nSki;j++)if(skiProgress(&sk[ord[j]])>skiProgress(&sk[ord[i]])){const int q=ord[i];ord[i]=ord[j];ord[j]=q;}
      const double bw=300*s,bh=(40+nSki*22)*s,bx=w/2-bw/2,by=h*0.2;fillRect(bx,by,bw,bh,RGBA(30,12,28,.82));strokeRect(bx,by,bw,bh,1,RGBA(255,106,213,.6));
      txt("RESULTS",w/2,by+26*s,HEX(0xff6ad5),18*s,AL_CENTER);
      for(int r=0;r<nSki;r++){const Ski*k=&sk[ord[r]];char tt[16];if(k->fin)fmtRace(tt,sizeof tt,k->finT);else snprintf(tt,sizeof tt,"racing");
        snprintf(b,sizeof b,"%s  %s",ORD[r],ord[r]?DNAME[dnc[k->dn].name]:"YOU");txt(b,bx+20*s,by+(52+r*22)*s,ord[r]?HEX(0xf2efe4):HEX(0xffd400),14*s,AL_LEFT);txt(tt,bx+bw-20*s,by+(52+r*22)*s,HEX(0xcfc8a8),14*s,AL_RIGHT);}}}
}
static void drawPeaceHUD(double c0,double y0,double cw,double span){
  const double s=UI,w=CW,h=CH;char b[160];
  beachHUD(c0,y0,cw,span);
  /* nearest dacha you haven't visited (or the nearest one once you've seen them all) */
  if(!bRace){int bi=-1;double bd=1e9;for(int pass=0;pass<2&&bi<0;pass++)for(int i=0;i<nPlots;i++){if(!pass&&plots[i].visited)continue;const double d=hyp2(plots[i].x-PL.x,plots[i].z-PL.z);if(d<bd&&d>9){bd=d;bi=i;}}
    if(bi>=0){const Plot*p=&plots[bi];const double an=wrapA(atan2(p->x-PL.x,p->z-PL.z)-PL.yaw),x=c0+clampd(an/(span/2),-1,1)*cw/2;tri2(x,y0-18*s,7*s,M_PI,HEX(0x7dff8a));
      snprintf(b,sizeof b,"\xe2\x96\xb6 %s  %dm",p->n,(int)jsround(bd));txt(b,c0,y0+44*s,HEX(0x7dff8a),14*s,AL_CENTER);}}
  if(sgPlot>=0){const double an=wrapA(atan2(sgX-PL.x,sgZ-PL.z)-PL.yaw),x=c0+clampd(an/(span/2),-1,1)*cw/2;tri2(x,y0-18*s,6*s,M_PI,HEX(0xc8a0ff));
    const double d=hyp2(sgX-PL.x,sgZ-PL.z);if(d<60){snprintf(b,sizeof b,"SLIPGATE %dm",(int)jsround(d));txt(b,x,y0-28*s,HEX(0xc8a0ff),11*s,AL_CENTER);}}
  /* speech bubbles over the gardeners */
  for(int i=0;i<nGard;i++){const Gard*g=&gard[i];if(g->lineT<=0)continue;double pp[3];if(!projectPt(g->x,terrainH(g->x,g->z)+2.2,g->z,pp)||pp[2]>22)continue;
    const double X=pp[0]/W*w,Y=pp[1]/H*h,fs=13*s,tw=textW(g->line,fs,0)+16*s;gAlpha=mind(1,g->lineT/0.5);
    fillRect(X-tw/2,Y-44*s,tw,40*s,RGBA(16,22,14,.78));strokeRect(X-tw/2,Y-44*s,tw,40*s,1,RGBA(125,255,138,.5));tri2(X,Y-2*s,6*s,M_PI,RGBA(16,22,14,.78));
    snprintf(b,sizeof b,"\"%s\"",GNAME[g->name]);txt(b,X-tw/2+8*s,Y-28*s,HEX(0x7dff8a),11*s,AL_LEFT);txt(g->line,X-tw/2+8*s,Y-11*s,HEX(0xf2efe4),fs,AL_LEFT);
    if(g->want>=0){snprintf(b,sizeof b,"wants %d %s",g->wantN,g->wantN>1?ITM[g->want].many:ITM[g->want].one);txt(b,X+tw/2-8*s,Y-28*s,HEX(0xffd400),11*s,AL_RIGHT);}
    gAlpha=1;}
  /* stats */
  txt("PEACE",16*s,30*s,HEX(0x7dff8a),22*s,AL_LEFT);
  snprintf(b,sizeof b,"SCORE %d",(int)floor(score));txt(b,110*s,30*s,HEX(0xffd400),16*s,AL_LEFT);
  int nv=0;for(int i=0;i<nPlots;i++)nv+=plots[i].visited;
  snprintf(b,sizeof b,"HARVEST %d \xc2\xb7 GIFTS %d \xc2\xb7 DACHAS %d/%d",pHarv,pGifts,nv,nPlots);txt(b,16*s,52*s,HEX(0xe8e4d2),13*s,AL_LEFT);
  txt("P back to war",16*s,70*s,HEX(0xb9b39a),12*s,AL_LEFT);
  /* bars */
  txt(bRace?"JET SKI":bDance?"DANCING":pRide>=0?(crit[pRide].sp==SP_HORSE?"ON A HORSE":"ON A MAMMOTH"):pSit?"RESTING":"PEACEFUL",16*s,h-78*s,HEX(0x7dff8a),16*s,AL_LEFT);
  bar(16*s,h-62*s,220*s,14*s,PL.hp/100,HEX(0x5fd35f));snprintf(b,sizeof b,"%d",(int)ceil(PL.hp));txt(b,246*s,h-50*s,HEX(0xe8e4d2),14*s,AL_LEFT);
  bar(16*s,h-38*s,220*s,8*s,PL.stam/100,HEX(0xffd400));
  /* basket */
  {const double ax=w-20*s;double y=h-24*s;
    snprintf(b,sizeof b,"WATERING CAN %d/8",pWater);txt(b,ax,y,pWater?HEX(0x9fd8ff):HEX(0x8a8f96),13*s,AL_RIGHT);y-=20*s;
    int shown=0;for(int i=IT_COUNT-1;i>=0;i--){if(!basket[i])continue;if(shown==9){txt("\xe2\x80\xa6",ax,y,HEX(0xe8e4d2),13*s,AL_RIGHT);y-=18*s;break;}
      snprintf(b,sizeof b,"%d %s",basket[i],basket[i]>1?ITM[i].many:ITM[i].one);txt(b,ax,y,HEX(0xf2efe4),13*s,AL_RIGHT);
      const double tw=textW(b,13*s,0);fillRect(ax-tw-16*s,y-10*s,10*s,10*s,RGBA((int)(ITM[i].c[0]*255),(int)(ITM[i].c[1]*255),(int)(ITM[i].c[2]*255),1));y-=18*s;shown++;}
    txt(basketTotal()?"BASKET \xc2\xb7 R eat":"BASKET (empty)",ax,y-4*s,HEX(0xffd400),14*s,AL_RIGHT);}
  /* the action prompt: "*F* pick ..." -> a key chip and the text */
  if(pPrompt[0]){const double fs=17*s,y=h*0.58;const char*p=pPrompt;int key=0;if(!strncmp(p,"*F* ",4)){p+=4;key=1;}
    const double tw=textW(p,fs,0),kw=key?fs*1.4+8*s:0,x0=w/2-(tw+kw)/2;
    fillRect(x0-10*s,y-fs-6*s,tw+kw+20*s,fs+16*s,RGBA(0,0,0,.45));
    if(key){fillRect(x0,y-fs-1*s,fs*1.4,fs+6*s,HEX(0xffd400));txt("F",x0+fs*0.7,y,HEX(0x1a1a12),fs,AL_CENTER);}
    txt(p,x0+kw,y,HEX(0xf2efe4),fs,AL_LEFT);}
}
/* the rule's face, drawn at screen resolution: zero end at x0, ppi pixels per inch; only the part between c0 and c1 */
static void ruleInk(const char*s,double x,double y,double size,uint32_t c){drawText(s,x-textW(s,size,0)/2,y,c,size,0);}
static int rIn(double yb,double sz,double yc0,double yc1){return yb-sz*0.8>=yc0&&yb+sz*0.12<=yc1;}
static void ruleFace(double x0,double y0,double ppi,double ht,double c0,double c1,double yc0,double yc1){
  char b[8];const uint32_t ink=RGBA(16,16,18,1);const double lw=maxd(1,0.0062*ppi),mmp=ht/19.05;
  #define RVIS(x) ((x)>=c0+lw&&(x)<=c1-lw)
  #define RRECT(x,y,w,h) do{const double ya_=maxd(y,yc0),yb_=mind((y)+(h),yc1);if(yb_>ya_)fillRect(x,ya_,w,yb_-ya_,ink);}while(0)
  for(int i=1;i<192;i++){const double x=x0+i*ppi/32,l=rLen32(i)*mmp;if(!RVIS(x))continue;RRECT(x-lw/2,y0,lw,l);
    if(i%8==0&&i%32&&rIn(y0+l+1.85*mmp,1.6*mmp,yc0,yc1)){snprintf(b,sizeof b,"%d",i%32);ruleInk(b,x,y0+l+1.85*mmp,1.6*mmp,ink);}}
  for(int j=1;j<384;j++){const double x=x0+j*ppi/64,l=rLen64(j)*mmp;if(!RVIS(x))continue;RRECT(x-lw/2,y0+ht-l,lw,l);
    if(j%16==0&&j%64&&rIn(y0+ht-l-0.35*mmp,1.6*mmp,yc0,yc1)){snprintf(b,sizeof b,"%d",j%64);ruleInk(b,x,y0+ht-l-0.35*mmp,1.6*mmp,ink);}}
  for(int k=1;k<6;k++){const double x=x0+k*ppi+0.07*ppi+1.4*mmp;if(!RVIS(x)||!RVIS(x+2*mmp))continue;snprintf(b,sizeof b,"%d",k);
    if(rIn(y0+ht*0.5+2.2*mmp,6*mmp,yc0,yc1))ruleInk(b,x,y0+ht*0.5+2.2*mmp,6*mmp,ink);}
  if(c0<=x0&&c1>=x0+ppi&&yc0<=y0&&yc1>=y0+ht){ruleInk("THE L.S. STARRETT CO.",x0+0.5*ppi,y0+ht*0.5-0.2*mmp,1.15*mmp,ink);ruleInk("ATHOL, MASS. U.S.A.",x0+0.5*ppi,y0+ht*0.5+1.6*mmp,1.0*mmp,ink);}
  if(c0<=x0+5*ppi&&c1>=x0+6*ppi&&yc0<=y0&&yc1>=y0+ht){ruleInk("No. C604R",x0+5.5*ppi,y0+ht*0.5-0.2*mmp,1.3*mmp,ink);ruleInk("4R",x0+5.5*ppi,y0+ht*0.5+1.8*mmp,1.3*mmp,ink);}
  #undef RVIS
  #undef RRECT
}
static void ruleBlade(double x,double y,double w,double h,double sy0,double sh){
  for(int r=0;r<(int)ceil(h);r++){const double t=(y+r-sy0)/sh,k=0.8+0.1*sin(t*M_PI)+0.09*exp(-(t-0.32)*(t-0.32)/0.006);
    fillRect(x,y+r,w,1,RGBA((int)mind(255,214*k),(int)mind(255,217*k),(int)mind(255,222*k),0.96));}
}
static void drawRuleHUD(void){
  if(!ruleOut||gstate!=GS_PLAY||!PL.alive)return;
  const double s=UI,w=CW,h=CH;char b[160],r[64];
  if(!msState){txt(aimOK?"F or click: zero end here":"aim at something to measure",w/2,h*0.52+26*s,RGBA(232,238,244,.85),13*s,AL_CENTER);
    txt("G: put the rule away",w/2,h*0.52+44*s,RGBA(232,238,244,.6),11*s,AL_CENTER);return;}
  const double len=mind(w*0.62,780*s),ppi=len/6,ht=ppi*0.75,x0=w/2-len/2,y0=h-ht-46*s;
  /* the blade */
  fillRect(x0-3,y0-3,len+6,ht+6,RGBA(0,0,0,.35));ruleBlade(x0,y0,len,ht,y0,ht);strokeRect(x0,y0,len,ht,1,RGBA(110,112,118,.9));
  ruleFace(x0,y0,ppi,ht,x0,x0+len,y0,y0+ht);
  const double d=ruleDist(),q=d/RULE_IN,walk=floor(q/6-1e-9),pos=q-walk*6,hx=x0+pos*ppi;
  fillRect(hx-1,y0-6*s,2,ht+12*s,RGBA(235,40,30,.95));
  /* the loupe: x3 over the 64ths edge around the reading, the reading beside it */
  {const double Z=3,lw=mind(280*s,len*0.4),lh=ht*1.15,lx=clampd(hx-lw/2,x0,x0+len-lw),ly=y0-lh-14*s;
    const double zx0=lx+lw/2-pos*ppi*Z,zy0=ly+lh-3*s-ht*Z;
    fillRect(lx-3,ly-3,lw+6,lh+6,RGBA(0,0,0,.45));ruleBlade(lx,ly,lw,lh,zy0,ht*Z);
    ruleFace(zx0,zy0,ppi*Z,ht*Z,lx,lx+lw,ly,ly+lh);
    fillRect(lx+lw/2-1,ly,2,lh,RGBA(235,40,30,.95));strokeRect(lx,ly,lw,lh,1,RGBA(200,204,210,.8));
    ruleFmt(d,r,sizeof r);const int right=lx+lw/2<w/2;const double tx=right?lx+lw+18*s:lx-18*s;
    snprintf(b,sizeof b,"%s",r);txt(b,tx,ly+lh*0.42,msState==2?HEX(0xffe066):HEX(0xe8eef4),24*s,right?AL_LEFT:AL_RIGHT);
    snprintf(b,sizeof b,"%.1f mm",d*1000);txt(b,tx,ly+lh*0.42+22*s,RGBA(232,238,244,.85),15*s,right?AL_LEFT:AL_RIGHT);
    if(walk>=1){snprintf(b,sizeof b,"laid %d\xc3\x97 end to end + %.3f in",(int)walk,pos);txt(b,tx,ly+lh*0.42+42*s,RGBA(232,238,244,.7),11*s,right?AL_LEFT:AL_RIGHT);}}
  txt(msState==1?"aim at the far end \xc2\xb7 F or click: read it":"F or click: measure again \xc2\xb7 G: put the rule away",w/2,y0+ht+19*s,RGBA(232,238,244,.75),12*s,AL_CENTER);
}
static void drawHUD(void){
  const double s=UI,w=CW,h=CH;char b[160];
  if(gstate==GS_MENU){snprintf(b,sizeof b,"%s \xc2\xb7 %d\xc3\x97%d \xc2\xb7 %d fps \xc2\xb7 %d tris",MODES[MODE],W,H,fps,triCount);txt(b,w/2,h-12*s,RGBA(230,226,200,.6),12*s,AL_CENTER);return;}
  const double hv=PL.hurt+(PL.alive&&PL.hp<30?0.25+0.15*sin(gameT*7):0);
  if(hv>0.02){const int A=(int)(mind(0.75,hv*0.7)*256);
    for(size_t i=0,n=(size_t)CW*CH;i<n;i++){const int t=vigMap[i];if(t)blendPx(fb+i,(uint32_t)(150+t*10/255)<<16,(A*t)/255);}}
  if(flashT>0.01)fillRect(0,0,w,h,RGBA(255,238,205,mind(0.8,flashT)));
  if(gstate==GS_DEAD){fillRect(0,0,w,h,RGBA(0,0,0,PL.deathT<1.5?mind(0.5,PL.deathT*0.4):mind(1,0.5+(PL.deathT-1.5)*0.75)));
    if(PL.deathT>0.5)txt("DRONED.",w/2,h*0.42,HEX(0xff5a3c),40*s,AL_CENTER);
    if(PL.deathT>1.3)txt("signal lost\xe2\x80\xa6",w/2,h*0.42+30*s,HEX(0x9fd8ff),16*s,AL_CENTER);
    return;}
  /* drone detector brackets */
  if(!peace)for(int i=0;i<nDrones;i++){const Drone*d=&drones[i];if(d->dead||d->state==DS_FALL)continue;const double dist=hyp3(d->x-CX,d->y-CY,d->z-CZ);if(dist>80)continue;double pp[3];if(!projectPt(d->x,d->y,d->z,pp))continue;
    const double X=pp[0]/W*w,Y=pp[1]/H*h;if(X<0||X>w||Y<0||Y>h)continue;const double r=maxd(9*s,d->cfg->rad*d->cfg->scale*1.6*FOC/pp[2]*(w/W));
    const uint32_t col=d->type==DT_FPV?HEX(0xff9a1f):d->type==DT_HEAVY?HEX(0xff2d55):HEX(0xff3b30);bracket(X,Y,r,col);snprintf(b,sizeof b,"%s%dm",d->type==DT_FPV?"FPV ":"",(int)jsround(dist));txt(b,X,Y+r+13*s,col,11*s,AL_CENTER);}
  /* crosshair */
  const double cx=w/2,cy=h/2,a=6*s,bb=maxd(1.5,2*s),gp=5*s;const uint32_t wc=RGBA(255,255,255,.85);
  fillRect(cx-gp-a,cy-bb/2,a,bb,wc);fillRect(cx+gp,cy-bb/2,a,bb,wc);fillRect(cx-bb/2,cy-gp-a,bb,a,wc);fillRect(cx-bb/2,cy+gp,bb,a,wc);
  if(PL.hitT>0){const uint32_t hc=RGBA(255,90,60,mind(1,PL.hitT*4));const double q=7*s,o=13*s,lw=2.5*s;
    thickLine(cx-o,cy-o,cx-o+q,cy-o+q,lw,hc);thickLine(cx+o,cy-o,cx+o-q,cy-o+q,lw,hc);thickLine(cx-o,cy+o,cx-o+q,cy+o-q,lw,hc);thickLine(cx+o,cy+o,cx+o-q,cy+o-q,lw,hc);}
  /* compass */
  const int narrow=CW/UI<760;const double cw=mind(w*(narrow?0.9:0.52),560*s),c0=w/2,y0=(narrow?104:28)*s,span=M_PI*0.75;
  fillRect(c0-cw/2,y0-14*s,cw,26*s,RGBA(0,0,0,.38));
  static const char*CP[8]={"N","NE","E","SE","S","SW","W","NW"};
  for(int deg=0;deg<360;deg+=15){const double an=wrapA(deg*M_PI/180-PL.yaw);if(fabs(an)>span/2)continue;const double x=c0+an/(span/2)*cw/2;const int maj=deg%45==0;
    fillRect(x-s,y0-(maj?12:6)*s,2*s,(maj?10:5)*s,maj?HEX(0xffffff):RGBA(255,255,255,.45));if(maj)txt(CP[deg/45],x,y0+10*s,deg==0?HEX(0xffd400):HEX(0xdddddd),11*s,AL_CENTER);}
  if(!peace)for(int i=0;i<nDrones;i++){const Drone*d=&drones[i];if(d->dead)continue;const double dist=hyp2(d->x-PL.x,d->z-PL.z);if(dist>95)continue;
    const double an=wrapA(atan2(d->x-PL.x,d->z-PL.z)-PL.yaw),x=c0+clampd(an/(span/2),-1,1)*cw/2;tri2(x,y0+20*s,5*s,0,d->type==DT_FPV?HEX(0xff9a1f):HEX(0xff3b30));}
  if(OBJ.on){const double an=wrapA(atan2(OBJ.x-PL.x,OBJ.z-PL.z)-PL.yaw),x=c0+clampd(an/(span/2),-1,1)*cw/2;tri2(x,y0-18*s,7*s,M_PI,HEX(0x7dff8a));
    snprintf(b,sizeof b,"\xe2\x96\xb6 %s  %dm",OBJ.n,(int)jsround(hyp2(OBJ.x-PL.x,OBJ.z-PL.z)));txt(b,c0,y0+44*s,HEX(0x7dff8a),14*s,AL_CENTER);}
  if(inCh){chHUD(c0,y0,cw,span);goto toasts;}
  if(peace){drawPeaceHUD(c0,y0,cw,span);goto toasts;}
  /* stats */
  snprintf(b,sizeof b,"SCORE %d",(int)floor(score));txt(b,16*s,30*s,HEX(0xffd400),20*s,AL_LEFT);
  {char t[16];fmtTime(t,sizeof t,gameT);snprintf(b,sizeof b,"WAVE %d   %s",wave,t);txt(b,16*s,52*s,HEX(0xe8e4d2),14*s,AL_LEFT);}
  snprintf(b,sizeof b,"DRONES DOWN %d \xc2\xb7 CHECKPOINTS %d",kills,cps);txt(b,16*s,70*s,HEX(0xb9b39a),12*s,AL_LEFT);
  /* status + bars */
  int tracked=0;for(int i=0;i<nDrones;i++){const Drone*d=&drones[i];if(!d->dead&&d->track&&d->state!=DS_FALL&&d->state!=DS_LEAVE)tracked=1;}
  const char*stt=PL.hidden?"HIDDEN":tracked?"SPOTTED":"UNSEEN";const uint32_t stc=PL.hidden?HEX(0x7dff8a):tracked?HEX(0xff3b30):HEX(0xb9b39a);
  b[0]=0;if(PL.inTrench)strcat(b,"TRENCH");if(PL.crouch){if(b[0])strcat(b," \xc2\xb7 ");strcat(b,"CROUCH");}if(PL.exhausted){if(b[0])strcat(b," \xc2\xb7 ");strcat(b,"WINDED");}
  txt(stt,16*s,h-78*s,stc,16*s,AL_LEFT);txt(b,110*s,h-78*s,HEX(0xcfc8a8),12*s,AL_LEFT);
  bar(16*s,h-62*s,220*s,14*s,PL.hp/100,PL.hp>35?HEX(0x5fd35f):HEX(0xff4433));snprintf(b,sizeof b,"%d",(int)ceil(PL.hp));txt(b,246*s,h-50*s,HEX(0xe8e4d2),14*s,AL_LEFT);
  bar(16*s,h-38*s,220*s,8*s,PL.stam/100,PL.exhausted?HEX(0x9a7d22):HEX(0xffd400));
  /* ammo */
  const double ax=w-20*s,ay=h-24*s;
  for(int i=0;i<6;i++){const double x=ax-(6-i)*16*s;fillRect(x,ay-24*s,11*s,24*s,i<PL.ammo?HEX(0xd8382a):RGBA(255,255,255,.15));if(i<PL.ammo)fillRect(x,ay-6*s,11*s,6*s,HEX(0xd9b45a));}
  snprintf(b,sizeof b,"+%d",PL.reserve);txt(b,ax,ay-32*s,HEX(0xe8e4d2),16*s,AL_RIGHT);if(PL.reload>0)txt("RELOADING",ax,ay-54*s,HEX(0xffd400),14*s,AL_RIGHT);
  /* warnings */
  int over=0,inc=0;const Drone*fpv=NULL;double fd=1e9;
  for(int i=0;i<nDrones;i++){const Drone*d=&drones[i];if(d->dead||d->state==DS_FALL)continue;if(d->type!=DT_FPV&&d->aimT>0.12&&hyp2(d->x-PL.x,d->z-PL.z)<5)over=1;
    if(d->type==DT_FPV&&d->state==DS_ATTACK){const double dd=hyp3(d->x-PL.x,d->y-PL.y,d->z-PL.z);if(dd<fd&&dd<70){fd=dd;fpv=d;}}}
  for(int i=0;i<nMunis;i++){const Muni*m=&munis[i];if(m->hasPred&&hyp2(m->pred[0]-PL.x,m->pred[2]-PL.z)<EXP[m->kind].r)inc=1;}
  const int blink=((int)(gameT*6))%2;
  if(inc)txt("\xe2\x96\xbc INCOMING \xe2\x80\x94 MOVE! \xe2\x96\xbc",w/2,h*0.3,blink?HEX(0xff3b30):HEX(0xffffff),26*s,AL_CENTER);else if(over)txt("DRONE OVERHEAD",w/2,h*0.3,HEX(0xff9a1f),22*s,AL_CENTER);
  if(fpv){snprintf(b,sizeof b,"FPV INBOUND %dm",(int)jsround(fd));txt(b,w/2,h*0.3+30*s,blink?HEX(0xff9a1f):HEX(0xffd400),20*s,AL_CENTER);
    const double an=wrapA(atan2(fpv->x-PL.x,fpv->z-PL.z)-PL.yaw);tri2(cx+sin(an)*80*s,cy-cos(an)*80*s,12*s,an,HEX(0xff9a1f));}
  toasts:
  drawRuleHUD();
  /* toasts */
  for(int i=0;i<nToasts;i++){gAlpha=mind(1,toasts[i].t/0.4);txt(toasts[i].s,w/2,h*0.64+i*24*s,toasts[i].c,17*s,AL_CENTER);gAlpha=1;}
  if(gameT<14&&PL.inTrench)txt("In a trench: SPACE against the wall to climb out",w/2,h*0.78,HEX(0xe8e4d2),14*s,AL_CENTER);
  snprintf(b,sizeof b,"%s %d\xc3\x97%d \xc2\xb7 %dfps \xc2\xb7 %d tris \xc2\xb7 [1-6] renderer  [ ] res  V cam  P peace  M mute",MODES[MODE],W,H,fps,triCount);
  txt(b,w/2,h-8*s,RGBA(230,226,200,.5),11*s,AL_CENTER);
}

/* ---------------- menu / pause / death card (the HTML overlay) ---------------- */
static int ovVisible=1,ovKind=OV_MENU;
enum{B_MODE0,B_MODE1,B_MODE2,B_MODE3,B_MODE4,B_MODE5,B_RESM,B_RESP,B_GO,B_COUNT};
static struct{double x,y,w,h;int on;}btn[B_COUNT];
static int mouseX=-1,mouseY=-1;
static int btnHover(int i){return btn[i].on&&mouseX>=btn[i].x&&mouseX<btn[i].x+btn[i].w&&mouseY>=btn[i].y&&mouseY<btn[i].y+btn[i].h;}
/* rich text: '*' toggles the highlight colour; wraps on spaces at maxW and centres each line */
static double richText(const char*src,double cx,double y,double size,double lh,double maxW,uint32_t col,uint32_t hi,int draw){
  char words[64][48];int wcol[64],nw=0;int on=0;const char*p=src;
  while(*p&&nw<64){while(*p==' ')p++;if(!*p)break;int n=0,c=on;while(*p&&*p!=' '){if(*p=='*'){on=!on;if(!n)c=on;p++;continue;}if(n<47)words[nw][n++]=*p;p++;}
    words[nw][n]=0;wcol[nw]=c;if(n)nw++;}
  const double adv=size*ADV;int i=0;double yy=y;
  while(i<nw){int j=i;double lw=u8len(words[i])*adv;while(j+1<nw&&lw+(1+u8len(words[j+1]))*adv<=maxW){lw+=(1+u8len(words[j+1]))*adv;j++;}
    if(draw){double x=cx-lw/2;for(int k=i;k<=j;k++){textBold=wcol[k];drawText(words[k],x,yy+lh/2+size*0.32,wcol[k]?hi:col,size,0);x+=(u8len(words[k])+1)*adv;}textBold=1;}
    yy+=lh;i=j+1;}
  return yy-y;
}
static double buttonW(const char*s,double fs,double padx,double m){return textW(s,fs,0)+padx*2*m+4*m;}
static void drawButton(int id,double x,double y,double w,double h,const char*label,double fs,int sel,double m){
  btn[id].x=x;btn[id].y=y;btn[id].w=w;btn[id].h=h;btn[id].on=1;const int hv=btnHover(id);
  uint32_t bg=HEX(0x232821),fg=HEX(0xe8e4d2),bd=HEX(0x4a523c);
  if(sel){bg=HEX(0xffd400);fg=HEX(0x111111);bd=HEX(0xffd400);}else if(hv){bd=HEX(0xffd400);fg=HEX(0xffd400);}
  if(id==B_GO){bg=hv?HEX(0xffd400):HEX(0x0057b7);bd=HEX(0xffd400);fg=hv?HEX(0x0b0d0e):HEX(0xffffff);}
  fillRect(x,y,w,h,bg);strokeRect(x+m,y+m,w-2*m,h-2*m,2*m,bd);
  drawText(label,x+(w-textW(label,fs,0))/2,y+h/2+fs*0.32,fg,fs,0);
}
static double menuLayout(double m,int draw){
  const double boxW=mind(660*m,CW-24*m),innerW=boxW-48*m,bx=(CW-boxW)/2;double y=0;char b[160];
  static double boxH=0;const double by=(CH-boxH)/2;const double cx=CW/2.0;
  if(draw){
    /* box-shadow: 0 0 0 2px #000, 8px 8px 0 rgba(0,0,0,.5) -- both only outside the card */
    fillRect(bx+boxW,by+8*m,8*m,boxH,RGBA(0,0,0,.5));fillRect(bx+8*m,by+boxH,boxW-8*m,8*m,RGBA(0,0,0,.5));
    fillRect(bx-2*m,by-2*m,boxW+4*m,2*m,HEX(0x000000));fillRect(bx-2*m,by+boxH,boxW+4*m,2*m,HEX(0x000000));
    fillRect(bx-2*m,by,2*m,boxH,HEX(0x000000));fillRect(bx+boxW,by,2*m,boxH,HEX(0x000000));
    fillRect(bx,by,boxW,boxH,RGBA(12,15,14,.88));strokeRect(bx+m,by+m,boxW-2*m,boxH-2*m,2*m,HEX(0x3a3f2e));
  }
  y+=20*m;
  {const double hs=clampd(CW/m*0.1,40,78)*m,ls=4*m,tw=textW("BADABOOM",hs,ls),x=cx-tw/2+ls/2,base=by+y+hs*0.78;
    if(draw){drawText("BADABOOM",x+8*m,base+8*m,HEX(0x000000),hs,ls);drawText("BADABOOM",x+4*m,base+4*m,HEX(0x0057b7),hs,ls);drawText("BADABOOM",x,base,HEX(0xffd400),hs,ls);}
    y+=hs;}
  y+=12*m;
  {const double fs=14*m,ls=1*m;const char*sub="STEPPE RUN \xc2\xb7 a software-rendered drone dodger";const double tw=textW(sub,fs,ls);
    if(draw){textBold=0;drawText(sub,cx-tw/2+ls/2,by+y+fs*0.95,HEX(0xcfc8a8),fs,ls);textBold=1;}y+=fs*1.15;}
  if(ovKind==OV_MENU)y+=14*m;
  else{
    y+=14*m;const double big=clampd(CW/m*0.07,32,46)*m,lh=big*1.7,ls=3*m;const char*t=ovKind==OV_PAUSE?"PAUSED":"DRONED.";const uint32_t c=ovKind==OV_PAUSE?HEX(0xffd400):HEX(0xff5a3c);
    if(draw){const double tw=textW(t,big,ls),x=cx-tw/2+ls/2,base=by+y+lh/2+big*0.32;drawText(t,x+3*m,base+3*m,HEX(0x000000),big,ls);drawText(t,x,base,c,big,ls);}
    y+=lh;
    if(ovKind==OV_DEAD){const double fs=16*m,lh2=fs*1.7;char t1[16];fmtTime(t1,sizeof t1,gameT);
      snprintf(b,sizeof b,"Survived *%s* \xc2\xb7 Checkpoints *%d* \xc2\xb7 Drones downed *%d*",t1,cps,kills);y+=richText(b,cx,by+y,fs,lh2,innerW,HEX(0xf2efe4),HEX(0xffd400),draw);
      snprintf(b,sizeof b,"Score *%d* \xc2\xb7 Best *%d*",(int)floor(score),best);y+=richText(b,cx,by+y,fs,lh2,innerW,HEX(0xf2efe4),HEX(0xffd400),draw);
}
    y+=8*m;
  }
  /* renderer row */
  {const double fs=13*m,bh=40*m,gap=6*m;const char*lab[NMODES]={"1 VIRTUA","2 QUAKE","3 PSX","4 VECTOR","5 LUSH","6 RAYTRACE"};double tw=textW("Renderer",fs,0)+6*m;
    for(int i=0;i<NMODES;i++)tw+=gap+buttonW(lab[i],fs,11,m);
    double x=cx-tw/2;
    if(draw){textBold=0;drawText("Renderer",x,by+y+bh/2+fs*0.32,HEX(0x8f9a7a),fs,0);textBold=1;}x+=textW("Renderer",fs,0)+6*m;
    for(int i=0;i<NMODES;i++){x+=gap;const double bw=buttonW(lab[i],fs,11,m);if(draw)drawButton(B_MODE0+i,x,by+y,bw,bh,lab[i],fs,MODE==i,m);else{btn[B_MODE0+i].on=0;}x+=bw;}
    y+=bh+8*m;}
  /* resolution row */
  {const double fs=13*m,bh=40*m,gap=6*m,mb=buttonW("\xe2\x88\x92",fs,11,m),spanW=96*m;snprintf(b,sizeof b,"%d\xc3\x97%d",W,H);
    const double tw=textW("Resolution",fs,0)+6*m+gap+mb+gap+maxd(spanW,textW(b,fs,0))+gap+mb;double x=cx-tw/2;
    if(draw){textBold=0;drawText("Resolution",x,by+y+bh/2+fs*0.32,HEX(0x8f9a7a),fs,0);textBold=1;}x+=textW("Resolution",fs,0)+6*m+gap;
    if(draw)drawButton(B_RESM,x,by+y,mb,bh,"\xe2\x88\x92",fs,0,m);
    x+=mb+gap;
    const double sw=maxd(spanW,textW(b,fs,0));if(draw){textBold=0;drawText(b,x+(sw-textW(b,fs,0))/2,by+y+bh/2+fs*0.32,HEX(0xf2efe4),fs,0);textBold=1;}x+=sw+gap;
    if(draw)drawButton(B_RESP,x,by+y,mb,bh,"+",fs,0,m);
    y+=bh;}
  y+=14*m;
  {const double fs=22*m;const char*t=ovKind==OV_MENU?"\xe2\x96\xb6 DEPLOY":ovKind==OV_PAUSE?"\xe2\x96\xb6 RESUME":"\xe2\x96\xb6 REDEPLOY";const double bw=buttonW(t,fs,34,m),bh=fs*1.15+28*m;
    if(draw)drawButton(B_GO,cx-bw/2,by+y,bw,bh,t,fs,0,m);
    y+=bh+6*m;}
  y+=10*m;
  {const double fs=12.5*m,lh=fs*1.75;
    y+=richText("*WASD* move \xc2\xb7 *MOUSE* look \xc2\xb7 *SHIFT* sprint \xc2\xb7 *SPACE* jump / climb out \xc2\xb7 *C* crouch",cx,by+y,fs,lh,innerW,HEX(0xb9b39a),HEX(0xffd400),draw);
    y+=richText("*CLICK* or *F* shotgun \xc2\xb7 *R* reload \xc2\xb7 *V* 1st/3rd person \xc2\xb7 *1\xe2\x80\x93" "6* renderer \xc2\xb7 *[ ]* resolution \xc2\xb7 *M* mute",cx,by+y,fs,lh,innerW,HEX(0xb9b39a),HEX(0xffd400),draw);
    y+=richText("*P* peace mode: the drones leave, the dachas bloom \xc2\xb7 *F* use \xc2\xb7 *R* eat",cx,by+y,fs,lh,innerW,HEX(0xb9b39a),HEX(0xffd400),draw);
    y+=richText("*ESC* pause \xc2\xb7 *F11* fullscreen \xc2\xb7 *CTRL+Q* quit",cx,by+y,fs,lh,innerW,HEX(0xb9b39a),HEX(0xffd400),draw);}
  y+=10*m;
  {const double fs=13*m,lh=fs*1.6;
    y+=richText("Listen for the buzz. When a drone parks overhead and a red ring hits the dirt, *change direction* \xe2\x80\x94 it leads your run.",cx,by+y,fs,lh,innerW,HEX(0x9aa585),HEX(0xffd400),draw);
    y+=richText("Tree lines and dugouts hide you. Trenches stop shrapnel. Reach the green smoke.",cx,by+y,fs,lh,innerW,HEX(0x9aa585),HEX(0xffd400),draw);}
  y+=20*m;
  boxH=y;return y;
}
static void drawOverlay(void){
  /* radial-gradient(ellipse at center, rgba(0,0,0,.1), rgba(0,0,0,.62)) */
  for(size_t i=0,n=(size_t)CW*CH;i<n;i++)blendPx(fb+i,0,ovMap[i]);
  double m=maxd(0.6,UI);
  for(int it=0;it<3;it++){const double hgt_=menuLayout(m,0);if(hgt_<=CH*0.96)break;m*=CH*0.96/hgt_;}
  menuLayout(m,0);menuLayout(m,1);
}

/* =====================================================================
 *  X11 (xcb): window, MIT-SHM / PutImage blit, keyboard, mouse look
 * ===================================================================== */
static xcb_connection_t*xc=NULL;static xcb_screen_t*scr=NULL;static xcb_window_t win;static xcb_gcontext_t gc;
static xcb_atom_t A_PROTOCOLS,A_DELETE,A_STATE,A_FULLSCREEN,A_NETNAME,A_UTF8;
static xcb_cursor_t blankCursor=0,crossCursor=0;
static int useShm=0,shmPending=0,shmOK=0;static uint8_t shmEvBase=0;static xcb_shm_seg_t shmSeg=0;static uint32_t*shmPtr=NULL;
static int swapRB=0,swapBytes=0;static uint32_t maxReqBytes=0;
static xcb_keysym_t*keysyms=NULL;static int kmMin=8,kmPer=1,kmCount=0;
static int grabbed=0,warpPending=0;static uint16_t warpSeq=0;static int lastMX=0,lastMY=0;
static int running=1,wantFullscreen=0,isFullscreen=0;
static double fpsCap=60;
#define SENS 0.0022

static xcb_atom_t atom(const char*n){xcb_intern_atom_reply_t*r=xcb_intern_atom_reply(xc,xcb_intern_atom(xc,0,(uint16_t)strlen(n),n),NULL);xcb_atom_t a=r?r->atom:XCB_ATOM_NONE;free(r);return a;}
static void loadKeymap(void){
  const xcb_setup_t*su=xcb_get_setup(xc);kmMin=su->min_keycode;const int cnt=su->max_keycode-su->min_keycode+1;
  xcb_get_keyboard_mapping_reply_t*r=xcb_get_keyboard_mapping_reply(xc,xcb_get_keyboard_mapping(xc,su->min_keycode,(uint8_t)cnt),NULL);
  if(!r)return;
  free(keysyms);kmPer=r->keysyms_per_keycode;kmCount=cnt;const int n=xcb_get_keyboard_mapping_keysyms_length(r);
  keysyms=malloc(sizeof(xcb_keysym_t)*(n>0?n:1));memcpy(keysyms,xcb_get_keyboard_mapping_keysyms(r),sizeof(xcb_keysym_t)*n);free(r);
}
static xcb_keysym_t keysymOf(xcb_keycode_t kc){if(!keysyms||kc<kmMin||kc-kmMin>=kmCount)return 0;xcb_keysym_t s=keysyms[(kc-kmMin)*kmPer];if(s>='A'&&s<='Z')s+=32;return s;}
#define XK_Return 0xff0d
#define XK_KP_Enter 0xff8d
#define XK_Escape 0xff1b
#define XK_Left 0xff51
#define XK_Up 0xff52
#define XK_Right 0xff53
#define XK_Down 0xff54
#define XK_Shift_L 0xffe1
#define XK_Shift_R 0xffe2
#define XK_Control_L 0xffe3
#define XK_Control_R 0xffe4
#define XK_F11 0xffc8

/* ---- frame buffer ---- */
static void shmFree(void){if(shmOK){xcb_shm_detach(xc,shmSeg);shmdt(shmPtr);shmOK=0;shmPtr=NULL;}}
static int shmAlloc(size_t bytes){
  const int id=shmget(IPC_PRIVATE,bytes,IPC_CREAT|0600);if(id<0)return 0;
  void*p=shmat(id,NULL,0);if(p==(void*)-1){shmctl(id,IPC_RMID,NULL);return 0;}
  shmSeg=xcb_generate_id(xc);xcb_generic_error_t*e=xcb_request_check(xc,xcb_shm_attach_checked(xc,shmSeg,(uint32_t)id,0));
  shmctl(id,IPC_RMID,NULL);
  if(e){free(e);shmdt(p);return 0;}
  shmPtr=p;shmOK=1;return 1;
}
static void waitShm(void);
static void resizeBuffers(int w,int h){
  if(w<2)w=2;
  if(h<2)h=2;
  waitShm();
  CW=w;CH=h;UI=maxd(0.78,mind(CW/1280.0,CH/720.0));
  if(useShm){shmFree();if(!shmAlloc((size_t)CW*CH*4)){useShm=0;fprintf(stderr,"badaboom: MIT-SHM unavailable, using PutImage\n");}}
  if(useShm)fb=shmPtr;else{static uint32_t*heap=NULL;free(heap);heap=malloc((size_t)CW*CH*4);fb=heap;}
  setRes();buildMaps();
  free(upX);free(upY);upX=malloc(sizeof(int)*CW);upY=malloc(sizeof(int)*CH);
  for(int x=0;x<CW;x++)upX[x]=(int)((int64_t)x*W/CW);
  for(int y=0;y<CH;y++)upY[y]=(int)((int64_t)y*H/CH);
}
static void rebuildUpscale(void){free(upX);free(upY);upX=malloc(sizeof(int)*CW);upY=malloc(sizeof(int)*CH);
  for(int x=0;x<CW;x++)upX[x]=(int)((int64_t)x*W/CW);
  for(int y=0;y<CH;y++)upY[y]=(int)((int64_t)y*H/CH);}
static void present(void){
  if(swapRB||swapBytes){for(size_t i=0,n=(size_t)CW*CH;i<n;i++){uint32_t p=fb[i];if(swapRB)p=(p&0xff00)|((p>>16)&0xff)|((p&0xff)<<16);if(swapBytes)p=__builtin_bswap32(p);fb[i]=p;}}
  if(useShm){xcb_shm_put_image(xc,win,gc,(uint16_t)CW,(uint16_t)CH,0,0,(uint16_t)CW,(uint16_t)CH,0,0,scr->root_depth,XCB_IMAGE_FORMAT_Z_PIXMAP,1,shmSeg,0);shmPending=1;}
  else{const uint32_t rowB=(uint32_t)CW*4;int rows=(int)((maxReqBytes-64)/rowB);if(rows<1)rows=1;
    for(int y=0;y<CH;y+=rows){const int n=y+rows>CH?CH-y:rows;xcb_put_image(xc,XCB_IMAGE_FORMAT_Z_PIXMAP,win,gc,(uint16_t)CW,(uint16_t)n,0,(int16_t)y,0,scr->root_depth,rowB*n,(const uint8_t*)(fb+(size_t)y*CW));}}
  xcb_flush(xc);
}

/* ---- mouse grab ("pointer lock") ---- */
static void warpCenter(void){xcb_void_cookie_t c=xcb_warp_pointer(xc,XCB_NONE,win,0,0,0,0,(int16_t)(CW/2),(int16_t)(CH/2));warpSeq=(uint16_t)c.sequence;warpPending=1;}
static void grabMouse(void){
  if(grabbed)return;
  xcb_grab_pointer_reply_t*r=xcb_grab_pointer_reply(xc,xcb_grab_pointer(xc,1,win,XCB_EVENT_MASK_POINTER_MOTION|XCB_EVENT_MASK_BUTTON_PRESS|XCB_EVENT_MASK_BUTTON_RELEASE,
    XCB_GRAB_MODE_ASYNC,XCB_GRAB_MODE_ASYNC,win,blankCursor,XCB_CURRENT_TIME),NULL);
  if(r&&r->status==XCB_GRAB_STATUS_SUCCESS){grabbed=1;lastMX=CW/2;lastMY=CH/2;warpCenter();}
  free(r);xcb_flush(xc);
}
static void releaseMouse(void){if(!grabbed)return;xcb_ungrab_pointer(xc,XCB_CURRENT_TIME);grabbed=0;warpPending=0;xcb_flush(xc);}
static void toggleFullscreen(void){
  xcb_client_message_event_t ev;memset(&ev,0,sizeof ev);ev.response_type=XCB_CLIENT_MESSAGE;ev.format=32;ev.window=win;ev.type=A_STATE;
  ev.data.data32[0]=2;ev.data.data32[1]=A_FULLSCREEN;ev.data.data32[3]=1;
  xcb_send_event(xc,0,scr->root,XCB_EVENT_MASK_SUBSTRUCTURE_REDIRECT|XCB_EVENT_MASK_SUBSTRUCTURE_NOTIFY,(const char*)&ev);xcb_flush(xc);isFullscreen=!isFullscreen;
}

/* ---- game-side UI actions ---- */
static void setMode(int m){MODE=m;rtHistOK=0;char b[48];snprintf(b,sizeof b,"%s RENDERER",MODES[m]);toast(b,0xff9fd8ff,1.4);}
static void changeRes(int d){resIdx=clampi(resIdx+d,0,(int)(sizeof RES/sizeof RES[0])-1);setRes();rebuildUpscale();char b[48];snprintf(b,sizeof b,"RESOLUTION %d\xc3\x97%d",W,H);toast(b,0xff9fd8ff,1.2);}
static void showOverlay(int kind){ovKind=kind;ovVisible=1;}
static void hideOverlay(void){ovVisible=0;for(int i=0;i<B_COUNT;i++)btn[i].on=0;}
static void pauseGame(void){if(gstate!=GS_PLAY)return;gstate=GS_PAUSE;showOverlay(OV_PAUSE);mouseHeld=0;audioSuspend(1);releaseMouse();}
static void goAction(void){
  audioInit();
  if(ovKind==OV_PAUSE){gstate=GS_PLAY;audioSuspend(0);}
  else{resetGame();gstate=GS_PLAY;char b[96];snprintf(b,sizeof b,"OBJECTIVE: %s \xe2\x80\x94 follow the green smoke",OBJ.n);toast(b,0xff7dff8a,4);}
  hideOverlay();grabMouse();
}
static void clickMenu(int x,int y){
  mouseX=x;mouseY=y;
  for(int i=0;i<B_COUNT;i++)if(btnHover(i)){
    if(i<=B_MODE5)setMode(i-B_MODE0);else if(i==B_RESM)changeRes(-1);else if(i==B_RESP)changeRes(1);else if(i==B_GO)goAction();
    return;}
}
static int ctrlDown=0;
static void keyEvent(xcb_keysym_t ks,int down,int rep){
  int k=-1;
  switch(ks){case 'w':k=KC_W;break;case 'a':k=KC_A;break;case 's':k=KC_S;break;case 'd':k=KC_D;break;case 'q':k=KC_Q;break;case 'e':k=KC_E;break;case 'f':k=KC_F;break;
    case XK_Up:k=KC_UP;break;case XK_Down:k=KC_DOWN;break;case XK_Left:k=KC_LEFT;break;case XK_Right:k=KC_RIGHT;break;case XK_Shift_L:k=KC_LSHIFT;break;case XK_Shift_R:k=KC_RSHIFT;break;case ' ':k=KC_SPACE;break;}
  if(ks==XK_Control_L||ks==XK_Control_R)ctrlDown=down;
  if(k>=0)K[k]=down;
  if(!down)return;
  if(ctrlDown&&ks=='q'){running=0;return;}
  switch(ks){
    case '1':case '2':case '3':case '4':case '5':case '6':setMode((int)(ks-'1'));break;
    case '[':changeRes(-1);break;case ']':changeRes(1);break;
    case 'v':if(!rep)thirdPerson=!thirdPerson;break;
    case 'm':if(!rep)toggleMute();break;
    case 'c':if(!rep&&gstate==GS_PLAY)PL.crouch=!PL.crouch;break;
    case 'r':if(gstate==GS_PLAY){if(peace){if(!rep)peaceEat();}else startReload();}break;
    case ' ':if(!rep)PL.jumpBuf=0.18;break;
    case XK_Return:case XK_KP_Enter:if(gstate!=GS_PLAY&&ovVisible)goAction();break;
    case 'p':if(!rep&&gstate==GS_PLAY)togglePeace();break;
    case 'g':if(!rep&&gstate==GS_PLAY&&PL.alive)ruleToggle();break;
    case XK_Escape:if(gstate==GS_PLAY)pauseGame();break;
    case XK_F11:if(!rep)toggleFullscreen();break;
  }
}
static void mouseMotion(int x,int y,uint16_t seq){
  if(gstate!=GS_PLAY||!grabbed){mouseX=x;mouseY=y;return;}
  if(warpPending){/* events generated after the server ran our warp carry its sequence number or later */
    if((int16_t)(uint16_t)(seq-warpSeq)>=0){warpPending=0;lastMX=CW/2;lastMY=CH/2;}}
  const int dx=x-lastMX,dy=y-lastMY;lastMX=x;lastMY=y;
  PL.yaw+=dx*SENS;PL.pitch-=dy*SENS;PL.pitch=clampd(PL.pitch,-1.45,1.45);
  if(!warpPending&&(abs(x-CW/2)>CW/4||abs(y-CH/2)>CH/4))warpCenter();
}

/* ---- event queue (lookahead lets us drop X key auto-repeat release/press pairs) ---- */
#define MAXEV 1024
static xcb_generic_event_t*evq[MAXEV];static int nev=0;
static void queueEvent(xcb_generic_event_t*e){
  if(useShm&&(e->response_type&0x7f)==shmEvBase+XCB_SHM_COMPLETION){shmPending=0;free(e);return;}
  if(nev<MAXEV)evq[nev++]=e;else free(e);
}
static void pollEvents(void){xcb_generic_event_t*e;while((e=xcb_poll_for_event(xc)))queueEvent(e);if(xcb_connection_has_error(xc))running=0;}
static void waitShm(void){while(shmPending){xcb_generic_event_t*e=xcb_wait_for_event(xc);if(!e){shmPending=0;running=0;break;}queueEvent(e);}}
static xcb_generic_event_t*deferredEv=NULL;
static void processEvents(void){
  for(int i=0;i<nev;i++){
    xcb_generic_event_t*e=evq[i];const int type=e->response_type&0x7f;
    switch(type){
      case XCB_KEY_PRESS:{xcb_key_press_event_t*k=(void*)e;keyEvent(keysymOf(k->detail),1,0);break;}
      case XCB_KEY_RELEASE:{xcb_key_release_event_t*k=(void*)e;
        if(i+1<nev){xcb_generic_event_t*n=evq[i+1];if((n->response_type&0x7f)==XCB_KEY_PRESS){xcb_key_press_event_t*p=(void*)n;
          if(p->detail==k->detail&&p->time==k->time){keyEvent(keysymOf(p->detail),1,1);free(e);free(n);i++;continue;}}}
        else if(e!=deferredEv){deferredEv=e;evq[0]=e;nev=1;return;} /* last one: wait a frame for an auto-repeat press */
        keyEvent(keysymOf(k->detail),0,0);break;}
      case XCB_BUTTON_PRESS:{xcb_button_press_event_t*b=(void*)e;
        if(gstate==GS_PLAY){if(!grabbed){grabMouse();break;}if(b->detail==1){fireReq=1;mouseHeld=1;}}
        else if(ovVisible&&b->detail==1)clickMenu(b->event_x,b->event_y);
        break;}
      case XCB_BUTTON_RELEASE:{xcb_button_release_event_t*b=(void*)e;if(b->detail==1)mouseHeld=0;break;}
      case XCB_MOTION_NOTIFY:{xcb_motion_notify_event_t*m=(void*)e;mouseMotion(m->event_x,m->event_y,m->sequence);break;}
      case XCB_CONFIGURE_NOTIFY:{xcb_configure_notify_event_t*c=(void*)e;if(c->window==win&&(c->width!=CW||c->height!=CH))resizeBuffers(c->width,c->height);break;}
      case XCB_FOCUS_OUT:{xcb_focus_out_event_t*f=(void*)e;if(f->mode==XCB_NOTIFY_MODE_GRAB||f->mode==XCB_NOTIFY_MODE_UNGRAB)break;
        memset(K,0,sizeof K);mouseHeld=0;ctrlDown=0;if(gstate==GS_PLAY)pauseGame();break;}
      case XCB_CLIENT_MESSAGE:{xcb_client_message_event_t*c=(void*)e;if(c->type==A_PROTOCOLS&&c->data.data32[0]==A_DELETE)running=0;break;}
      case XCB_MAPPING_NOTIFY:loadKeymap();break;
      case 0:{xcb_generic_error_t*er=(void*)e;fprintf(stderr,"badaboom: X error %d (request %d)\n",er->error_code,er->major_code);break;}
      default:break;
    }
    free(e);
  }
  nev=0;deferredEv=NULL;
}

static int initX(void){
  int sn=0;xc=xcb_connect(NULL,&sn);
  if(!xc||xcb_connection_has_error(xc)){fprintf(stderr,"badaboom: cannot open the X display (is DISPLAY set?)\n");return 0;}
  const xcb_setup_t*su=xcb_get_setup(xc);xcb_screen_iterator_t it=xcb_setup_roots_iterator(su);for(int i=0;i<sn;i++)xcb_screen_next(&it);scr=it.data;
  /* pixel format: we draw 0x00RRGGBB words, so need 32 bits per pixel at the root depth */
  int bpp=0;for(xcb_format_iterator_t f=xcb_setup_pixmap_formats_iterator(su);f.rem;xcb_format_next(&f))if(f.data->depth==scr->root_depth)bpp=f.data->bits_per_pixel;
  if(bpp!=32){fprintf(stderr,"badaboom: needs a 24/32-bit TrueColor X display (root depth %d, %d bpp)\n",scr->root_depth,bpp);return 0;}
  for(xcb_depth_iterator_t d=xcb_screen_allowed_depths_iterator(scr);d.rem;xcb_depth_next(&d))
    for(xcb_visualtype_iterator_t v=xcb_depth_visuals_iterator(d.data);v.rem;xcb_visualtype_next(&v))
      if(v.data->visual_id==scr->root_visual&&v.data->red_mask==0xff)swapRB=1;
  swapBytes=(su->image_byte_order==XCB_IMAGE_ORDER_MSB_FIRST)!=(__BYTE_ORDER__==__ORDER_BIG_ENDIAN__);
  maxReqBytes=xcb_get_maximum_request_length(xc)*4;if(maxReqBytes>16u*1024*1024)maxReqBytes=16u*1024*1024;
  const xcb_query_extension_reply_t*ext=xcb_get_extension_data(xc,&xcb_shm_id);
  if(ext&&ext->present){xcb_shm_query_version_reply_t*r=xcb_shm_query_version_reply(xc,xcb_shm_query_version(xc),NULL);if(r){useShm=1;shmEvBase=ext->first_event;free(r);}}
  win=xcb_generate_id(xc);
  const uint32_t vals[2]={scr->black_pixel,XCB_EVENT_MASK_EXPOSURE|XCB_EVENT_MASK_KEY_PRESS|XCB_EVENT_MASK_KEY_RELEASE|XCB_EVENT_MASK_BUTTON_PRESS|XCB_EVENT_MASK_BUTTON_RELEASE|
    XCB_EVENT_MASK_POINTER_MOTION|XCB_EVENT_MASK_STRUCTURE_NOTIFY|XCB_EVENT_MASK_FOCUS_CHANGE};
  xcb_create_window(xc,XCB_COPY_FROM_PARENT,win,scr->root,0,0,(uint16_t)CW,(uint16_t)CH,0,XCB_WINDOW_CLASS_INPUT_OUTPUT,scr->root_visual,XCB_CW_BACK_PIXEL|XCB_CW_EVENT_MASK,vals);
  A_PROTOCOLS=atom("WM_PROTOCOLS");A_DELETE=atom("WM_DELETE_WINDOW");A_STATE=atom("_NET_WM_STATE");A_FULLSCREEN=atom("_NET_WM_STATE_FULLSCREEN");A_NETNAME=atom("_NET_WM_NAME");A_UTF8=atom("UTF8_STRING");
  const char*title="BADABOOM \xc2\xb7 Steppe Run";
  xcb_change_property(xc,XCB_PROP_MODE_REPLACE,win,XCB_ATOM_WM_NAME,XCB_ATOM_STRING,8,(uint32_t)strlen("BADABOOM - Steppe Run"),"BADABOOM - Steppe Run");
  xcb_change_property(xc,XCB_PROP_MODE_REPLACE,win,A_NETNAME,A_UTF8,8,(uint32_t)strlen(title),title);
  xcb_change_property(xc,XCB_PROP_MODE_REPLACE,win,XCB_ATOM_WM_CLASS,XCB_ATOM_STRING,8,18,"badaboom\0Badaboom\0");
  xcb_change_property(xc,XCB_PROP_MODE_REPLACE,win,A_PROTOCOLS,XCB_ATOM_ATOM,32,1,&A_DELETE);
  if(wantFullscreen){xcb_change_property(xc,XCB_PROP_MODE_REPLACE,win,A_STATE,XCB_ATOM_ATOM,32,1,&A_FULLSCREEN);isFullscreen=1;}
  gc=xcb_generate_id(xc);xcb_create_gc(xc,gc,win,0,NULL);
  { /* invisible cursor while the mouse is grabbed, crosshair otherwise */
    xcb_pixmap_t pm=xcb_generate_id(xc);xcb_create_pixmap(xc,1,pm,win,1,1);blankCursor=xcb_generate_id(xc);xcb_create_cursor(xc,blankCursor,pm,pm,0,0,0,0,0,0,0,0);xcb_free_pixmap(xc,pm);
    xcb_font_t cf=xcb_generate_id(xc);xcb_open_font(xc,cf,6,"cursor");crossCursor=xcb_generate_id(xc);
    xcb_create_glyph_cursor(xc,crossCursor,cf,cf,34,35,0,0,0,65535,65535,65535);xcb_close_font(xc,cf);
    xcb_change_window_attributes(xc,win,XCB_CW_CURSOR,&crossCursor);}
  loadKeymap();
  resizeBuffers(CW,CH);
  xcb_map_window(xc,win);xcb_flush(xc);
  return 1;
}

/* =====================================================================
 *  LOOP
 * ===================================================================== */
static void bestPath(char*o,size_t n,int alt){
  const char*home=getenv("HOME");if(!home)home=".";const char*xdg=getenv("XDG_DATA_HOME");
  if(alt)snprintf(o,n,"%s/.badaboom_best",home);
  else if(xdg&&*xdg)snprintf(o,n,"%s/badaboom_best",xdg);else snprintf(o,n,"%s/.local/share/badaboom_best",home);
}
static void loadBest(void){for(int alt=0;alt<2;alt++){char p[512];bestPath(p,sizeof p,alt);FILE*f=fopen(p,"r");if(f){int v=0;if(fscanf(f,"%d",&v)==1&&v>best)best=v;fclose(f);}}}
static void saveBest(void){for(int alt=0;alt<2;alt++){char p[512];bestPath(p,sizeof p,alt);FILE*f=fopen(p,"w");if(f){fprintf(f,"%d\n",best);fclose(f);return;}}}

static void update(double dt){
  if(gstate==GS_PAUSE)return;
  if(gstate==GS_PLAY){
    gameT+=dt;if(!inCh)updateConceal();updatePlayer(dt);weapon(dt);if(inCh)chUpdate(dt);else if(peace){updatePeace(dt);sgUpdate(dt);tgUpdate(dt);}else director(dt);
    if(PL.alive&&!peace)score+=dt*wave;
    if(PL.alive&&PL.hp<30){hbT-=dt;if(hbT<=0){hbT=0.85;sndTone(0,0.12,OSC_SINE,60,45,0.2,0,0);sndTone(0.18,0.12,OSC_SINE,55,40,0.14,0,0);}}
    ambT-=dt;if(ambT<=0&&!peace){ambT=rnd(5,13);sndExplosion(rnd(300,900),rnd(-1,1),rnd(0.8,1.6));}
  }else if(gstate==GS_DEAD){PL.deathT+=dt;if(PL.deathT>2.2&&!deadShown)droneToPeace();}
  else if(gstate==GS_MENU){menuT+=dt;menuDemo(dt);}
  updateDrones(dt);updateMunis(dt);updateParts(dt);updateObjective(dt);
  shake=maxd(0,shake-dt*2.2);flashT=maxd(0,flashT-dt*2.5);PL.hurt=maxd(0,PL.hurt-dt*0.9);PL.hitT=maxd(0,PL.hitT-dt);PL.landDip=maxd(0,PL.landDip-dt*1.5);
  int j=0;for(int i=0;i<nToasts;i++){toasts[i].t-=dt;if(toasts[i].t>0)toasts[j++]=toasts[i];}nToasts=j;
  updateVoices();
}
static double nowS(void){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec+t.tv_nsec*1e-9;}
static void usage(void){
  puts("usage: badaboom [--fullscreen] [--size WxH] [--res 160|240|320|400|480|640|800] [--renderer 1-6] [--fps N (0 = uncapped)]");
}
int main(int argc,char**argv){
  for(int i=1;i<argc;i++){
    if(!strcmp(argv[i],"--fullscreen")||!strcmp(argv[i],"-f"))wantFullscreen=1;
    else if(!strcmp(argv[i],"--size")&&i+1<argc){int w,h;if(sscanf(argv[++i],"%dx%d",&w,&h)==2&&w>=160&&h>=120){CW=w;CH=h;}}
    else if(!strcmp(argv[i],"--res")&&i+1<argc){const int v=atoi(argv[++i]);for(int k=0;k<(int)(sizeof RES/sizeof RES[0]);k++)if(RES[k]==v)resIdx=k;}
    else if(!strcmp(argv[i],"--renderer")&&i+1<argc){MODE=clampi(atoi(argv[++i])-1,0,NMODES-1);}
    else if(!strcmp(argv[i],"--fps")&&i+1<argc){fpsCap=atof(argv[++i]);}
    else{usage();return strcmp(argv[i],"--help")&&strcmp(argv[i],"-h")?2:0;}
  }
  {struct timespec t;clock_gettime(CLOCK_REALTIME,&t);rndState^=(uint64_t)t.tv_nsec*0x9E3779B97F4A7C15ull^(uint64_t)t.tv_sec;if(!rndState)rndState=1;for(int i=0;i<8;i++)frand();}
  genTextures();fontInit();
  if(!initX())return 1;
  genSky();buildMeshes();genWorld();genLushWater();memcpy(hgt0,hgt,sizeof hgt);memcpy(ctype0,ctype,sizeof ctype);resetGame();gstate=GS_MENU;showOverlay(OV_MENU);
  loadBest();
  double last=nowS(),fpsAcc=0,next=last;int fpsN=0;
  while(running){
    pollEvents();processEvents();if(!running)break;
    const double t=nowS();double dt=t-last;last=t;if(!(dt>0))dt=0.016;if(dt>0.05)dt=0.05;lastDt=dt;
    fpsAcc+=dt;fpsN++;if(fpsAcc>0.5){fps=(int)jsround(fpsN/fpsAcc);fpsAcc=0;fpsN=0;}
    if(gstate!=GS_PAUSE)lushT+=dt;
    update(dt);
    render3D();
    waitShm();
    for(int y=0;y<CH;y++){const uint32_t*src=pix+(size_t)upY[y]*W;uint32_t*dst=fb+(size_t)y*CW;for(int x=0;x<CW;x++)dst[x]=src[upX[x]];}
    drawHUD();
    if(ovVisible)drawOverlay();
    present();
    if(fpsCap>0){next+=1.0/fpsCap;const double now=nowS();if(next<now-0.1)next=now;
      if(next>now){struct timespec ts;double d=next-now;ts.tv_sec=(time_t)d;ts.tv_nsec=(long)((d-ts.tv_sec)*1e9);nanosleep(&ts,NULL);}}
  }
  releaseMouse();waitShm();shmFree();audioShutdown();
  xcb_disconnect(xc);
  return 0;
}
