/*
 * SOLAR SYSTEM · true scale — an offshoot of badaboom.c
 *
 * badaboom.c stripped down to its engine (the software scanline rasterizer,
 * the multithreaded tracer loop, the libxcb/MIT-SHM window, input and the
 * embedded HUD font) and pointed at the real solar system: the Sun, Mercury,
 * Venus, Earth and the Moon, Mars, Ceres, Jupiter with Io, Europa, Ganymede
 * and Callisto, and Saturn with its rings. Everything is at true size and true
 * distance, so most of the time a planet is a dot or nothing at all; fly up to
 * one, or jump, to actually see it.
 *
 * Where things are: NASA/JPL Horizons state vectors for 2026-12-13 00:00 TDB,
 * integrated forward or backward to the clock time with a GNU MP (libgmp)
 * n-body simulation (256-bit positions and velocities, Yoshida 4th order,
 * 10-minute steps, J2 for Earth, Jupiter and Saturn, solar relativity; Titan,
 * Uranus and Neptune pull but are not drawn). Sizes, GM and albedo come from
 * the Horizons physical data, spin axes and rotation from the IAU WGCCRE
 * models, Earth's coastlines and ice from Natural Earth. Other surfaces are
 * procedural.
 *
 * Build:
 *   cc -O2 -o solarsystem solarsystem.c $(pkg-config --cflags --libs xcb xcb-shm libpipewire-0.3) -lgmp -lm -lpthread
 * Packages: Debian/Ubuntu  libxcb1-dev libxcb-shm0-dev libpipewire-0.3-dev libgmp-dev
 *           Fedora         libxcb-devel pipewire-devel gmp-devel
 *           Arch           libxcb pipewire gmp
 * Run:
 *   ./solarsystem [--fullscreen] [--size WxH] [--res 160..1280] [--renderer 1-2]
 *                 [--date "YYYY-MM-DD HH:MM"] [--go BODY|ISS] [--tour [STOP[.VIEW]]] [--fps N, 0 = uncapped]
 *                 [--walk mercury|earth|moon|mars|ceres] [--five] [--mute] [--table]
 *
 * Controls: click to grab the mouse and look around (Esc lets go), W/S forward
 * and back, A/D sideways, R/F up and down, Q/E roll, arrows look too. Speed
 * follows your height above the nearest surface; mouse wheel or +/- scale it,
 * hold Shift for x10, L locks it to exactly the speed of light.
 * 0 Sun, 1 Mercury, 2 Venus, 3 Earth, 4 Moon, 5 Mars, 6 Ceres, 7 Jupiter,
 * 8 Saturn, 9 Jupiter's moons in turn, Tab/Shift+Tab every body: picks a
 * target. G or Enter goes there (with L on, it flies there at light speed and
 * you wait the real light time), C turns to face it, T follows it or the Sun.
 * Z/X zoom (a telescope), , and . slow down and speed up time, / runs it
 * backwards, Space pauses, N is now. O orbits, B labels, H help, F1/F2
 * renderer, [ ] resolution, F11 fullscreen, Ctrl+Q quits.
 *
 * P starts the measurement tour: it runs by itself through stops that lay
 * true-size Earths across the Sun and the giants, Earths between Earth and the
 * Moon, Suns between the Sun and Earth, Jupiters out to its moons, distances
 * in AU and light-minutes, and a to-scale line-up, with a few camera views per
 * stop (above, following; edge on; riding along; face on) that it swaps
 * between. V swaps view, Left/Right change stop, Space holds, P or Esc leaves.
 * The copies laid along each measurement are the real bodies, mapped and lit
 * by the Sun, and every distance is given in the diameters of both ends.
 *
 * The ISS is there too (Horizons, see THE ISS below): a 109 m flat-shaded
 * model with its arrays turned to the Sun, its orbit line, and a tour stop.
 * I rides along with it (or start with --go ISS).
 *
 * J gets out and walks on the target: Mercury, Earth, the Moon, Mars or Ceres
 * (or start with --walk ceres). A man in a spacesuit under that world's real
 * gravity, with the real Sun, Earth and planets overhead. WASD walks, Shift
 * lopes, hold and release Space to jump, C crawls on hand picks, X turns on
 * jets (R/F up and down), U swaps a nice suit for an Apollo one, V is first
 * person, 1 3 4 5 6 change world, J goes back to the ship. K puts five men side
 * by side, one per world's gravity, all on the same keys. --table prints the
 * walking, loping, jumping and stopping numbers. Sound (breathing, boots, wind
 * where there is air) is synthesized and played through PipeWire; without a
 * PipeWire daemon it runs silent. The model is explained at ON FOOT below.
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
#include <strings.h>
#include <unistd.h>
#include <pthread.h>
#include <sys/ipc.h>
#include <sys/shm.h>
#include <xcb/xcb.h>
#include <xcb/shm.h>
#include <pipewire/pipewire.h>
#include <spa/param/audio/format-utils.h>
#include <gmp.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif
#define TAU (M_PI*2)
#define DEG (M_PI/180)

static inline double clampd(double v,double a,double b){return v<a?a:v>b?b:v;}
static inline int clampi(int v,int a,int b){return v<a?a:v>b?b:v;}
static inline double lerp(double a,double b,double t){return a+(b-a)*t;}
static inline double maxd(double a,double b){return a>b?a:b;}
static inline double mind(double a,double b){return a<b?a:b;}
static inline double hyp2(double a,double b){return sqrt(a*a+b*b);}
static inline double hyp3(double a,double b,double c){return sqrt(a*a+b*b+c*c);}
static inline double jsround(double x){return floor(x+0.5);}
static inline double smooth(double a,double b,double x){double t=clampd((x-a)/(b-a),0,1);return t*t*(3-2*t);}

/* vectors */
static inline double dot3(const double*a,const double*b){return a[0]*b[0]+a[1]*b[1]+a[2]*b[2];}
static inline void cross3(const double*a,const double*b,double*o){double x=a[1]*b[2]-a[2]*b[1],y=a[2]*b[0]-a[0]*b[2],z=a[0]*b[1]-a[1]*b[0];o[0]=x;o[1]=y;o[2]=z;}
static inline double len3(const double*a){return sqrt(dot3(a,a));}
static inline void norm3(double*a){double l=len3(a);if(l>0){a[0]/=l;a[1]/=l;a[2]/=l;}}
static inline void set3(double*o,double x,double y,double z){o[0]=x;o[1]=y;o[2]=z;}
static inline void sub3(const double*a,const double*b,double*o){o[0]=a[0]-b[0];o[1]=a[1]-b[1];o[2]=a[2]-b[2];}
static inline void madd3(double*o,const double*a,double k){o[0]+=a[0]*k;o[1]+=a[1]*k;o[2]+=a[2]*k;}
static double angle3(const double*a,const double*b){double c[3];cross3(a,b,c);return atan2(len3(c),dot3(a,b));} /* stable for tiny angles */
static void rot3(double*v,const double*ax,double a){ /* Rodrigues, ax unit */
  double c=cos(a),s=sin(a),k[3],d=dot3(ax,v);cross3(ax,v,k);
  for(int i=0;i<3;i++)v[i]=v[i]*c+k[i]*s+ax[i]*d*(1-c);}

/* gameplay randomness (xorshift, as in badaboom) */
static uint64_t rndState=0x9E3779B97F4A7C15ull;
static double frand(void){rndState^=rndState<<13;rndState^=rndState>>7;rndState^=rndState<<17;return (double)(rndState>>11)*(1.0/9007199254740992.0);}
static double rnd(double a,double b){return a+(b-a)*frand();}
static double gauss(void){double u=maxd(1e-12,frand()),v=frand();return sqrt(-2*log(u))*cos(TAU*v);}

/* hash value noise, badaboom's hash2 grown a third axis so it wraps seamlessly round a sphere */
static double hash3(int x,int y,int z,int s){
  uint32_t h=(uint32_t)x*374761393u+(uint32_t)y*668265263u+(uint32_t)z*2246822519u+(uint32_t)s*1442695041u;
  h=(h^(h>>13))*1274126177u;h^=h>>16;
  return (double)h/4294967296.0;
}
static double vnoise3(double x,double y,double z,int s){
  const int xi=(int)floor(x),yi=(int)floor(y),zi=(int)floor(z);
  const double fx=x-xi,fy=y-yi,fz=z-zi,u=fx*fx*(3-2*fx),v=fy*fy*(3-2*fy),w=fz*fz*(3-2*fz);
  double c[2][2];
  for(int a=0;a<2;a++)for(int b=0;b<2;b++){const double p=hash3(xi,yi+a,zi+b,s),q=hash3(xi+1,yi+a,zi+b,s);c[a][b]=p+(q-p)*u;}
  const double e=c[0][0]+(c[1][0]-c[0][0])*v,f=c[0][1]+(c[1][1]-c[0][1])*v;
  return e+(f-e)*w;
}
static double fbm3(double x,double y,double z,int oct,int s){double a=0,amp=0.5,tot=0;for(int i=0;i<oct;i++){a+=vnoise3(x,y,z,s+i*31)*amp;tot+=amp;amp*=0.5;x*=2.03;y*=2.03;z*=2.03;}return a/tot;}
/* =====================================================================
 *  NASA DATA
 *  State vectors: JPL Horizons, 2026-Dec-13 00:00:00.0000 TDB, geometric,
 *  barycentric (500@0), ecliptic and mean equinox of J2000 (ICRF), km and km/s.
 *  GM and radii: the Horizons physical data headers. Spin axes and prime
 *  meridians: IAU WGCCRE 2015 rotation models.
 * ===================================================================== */
#define EPOCH_JD 2461387.5 /* 2026-12-13 00:00 TDB */
enum{SUN,MERCURY,VENUS,EARTH,MOON,MARS,CERES,JUPITER,IO,EUROPA,GANYMEDE,CALLISTO,SATURN,TITAN,URANUS,NEPTUNE,NB};
typedef struct{
  const char*name;const char*x[3],*v[3];
  double GM;            /* km^3/s^2 */
  double Req,Rpol;      /* km; 0 = not drawn (still pulls on everything) */
  int parent;           /* what it orbits, for orbit lines and labels */
  double ra,dec,W0,Wd;  /* IAU pole (deg, J2000 equatorial) and prime meridian W = W0 + Wd*days since J2000 */
  double J2,RJ2;        /* zonal harmonic and its reference radius, applied to the planet's own moons */
  double albedo;        /* geometric albedo, for how bright it looks as a dot */
  const char*fact;
}BodyDef;
static const BodyDef BD[NB]={
  {"Sun",{"-1.217066234252716e+05","-7.381656322299120e+05","1.275995750907712e+04"},{"9.906800044535180e-03","5.476114748982753e-03","-2.159458192658576e-04"},
    132712440041.93938,695700,695700,-1,286.13,63.87,84.176,14.1844000,0,0,1,"G2V star, 99.86% of the system's mass"},
  {"Mercury",{"-4.723384354300045e+07","-4.860712564649922e+07","4.216455949444510e+05"},{"2.481763801383918e+01","-3.194420833979090e+01","-4.886551268349342e+00"},
    22031.86855,2440.53,2438.26,SUN,281.0103,61.4155,329.5988,6.1385108,0,0,0.106,"one day lasts two of its years"},
  {"Venus",{"-3.797604097223167e+07","9.984258773929973e+07","3.579210898644038e+06"},{"-3.288367912533405e+01","-1.252562669510125e+01","1.725524920704528e+00"},
    324858.592,6051.893,6051.893,SUN,272.76,67.16,160.20,-1.4813688,0,0,0.65,"spins backwards, 243-day sidereal day"},
  {"Earth",{"2.392900245833528e+07","1.445740725371223e+08","3.677392782218754e+03"},{"-2.987296155779044e+01","4.750912589311175e+00","-1.355240453179363e-03"},
    398600.435436,6378.137,6356.752,SUN,0,90,190.147,360.9856235,0.00108262545,6378.137,0.367,"you are here"},
  {"Moon",{"2.415255616522696e+07","1.442363132382196e+08","-7.666056062191725e+03"},{"-2.907541923581465e+01","5.296505556431933e+00","8.063739357394728e-02"},
    4902.800066,1737.4,1737.4,EARTH,269.9949,66.5392,38.3213,13.17635815,0,0,0.12,"about 1.3 light-seconds from Earth"},
  {"Mars",{"-1.220109027105429e+08","2.109412395088914e+08","7.437455484983608e+06"},{"-2.007166819896470e+01","-1.002402993006478e+01","2.819781149018081e-01"},
    42828.375662,3396.19,3376.20,SUN,317.68143,52.88650,176.630,350.89198226,0,0,0.150,"Olympus Mons is 22 km tall"},
  {"Ceres",{"-7.297338537664865e+07","3.836503878692189e+08","2.560106393471000e+07"},{"-1.797642633741530e+01","-4.771550774421640e+00","3.161600513298936e+00"},
    62.6284,482.1,445.9,SUN,291.418,66.764,170.650,952.1532,0,0,0.09,"dwarf planet, a third of the asteroid belt's mass"},
  {"Jupiter",{"-5.825163281902437e+08","5.437614623875755e+08","1.078122937246069e+07"},{"-9.071655516310281e+00","-8.936755655360999e+00","2.401900194408890e-01"},
    126686531.900,71492,66854,SUN,268.056595,64.495303,284.95,870.5360000,0.0146965,71492,0.52,"1,321 Earths would fit inside"},
  {"Io",{"-5.829393377628913e+08","5.437762456573070e+08","1.077568142702800e+07"},{"-9.630539427051184e+00","-2.618986674865830e+01","-3.929658002545828e-01"},
    5959.9155,1821.49,1821.49,JUPITER,268.05,64.50,200.39,203.4889538,0,0,0.63,"the most volcanic world known"},
  {"Europa",{"-5.823146495112504e+08","5.443995219476848e+08","1.080434578335613e+07"},{"-2.223836813519050e+01","-4.900261903830580e+00","9.788803707834748e-02"},
    3202.7121,1560.8,1560.8,JUPITER,268.08,64.51,36.022,101.3747235,0,0,0.67,"a salt-water ocean under the ice"},
  {"Ganymede",{"-5.829052542683961e+08","5.447604042341994e+08","1.081372238353109e+07"},{"-1.919824651713486e+01","-1.284966749764480e+01","-5.773648437311962e-02"},
    9887.8328,2631.2,2631.2,JUPITER,268.20,64.57,44.064,50.3176081,0,0,0.43,"largest moon, bigger than Mercury"},
  {"Callisto",{"-5.806640476888716e+08","5.435074540272861e+08","1.079818315885654e+07"},{"-7.971448700234299e+00","-7.550895438464930e-01","5.112551023812882e-01"},
    7179.2834,2410.3,2410.3,JUPITER,268.72,64.83,259.51,21.5710715,0,0,0.17,"the most heavily cratered surface known"},
  /* Saturn: the Saturn-system barycenter (Horizons 6) and system GM; physInit takes Titan back out */
  {"Saturn",{"1.368932486635573e+09","3.229769402938529e+08","-6.012177546323058e+07"},{"-2.747410807373480e+00","9.380440566042919e+00","-5.375400210525427e-02"},
    37940584.8418,60268,54364,SUN,40.589,83.537,38.90,810.7939024,0.0162907,60330,0.47,"rings 280,000 km across, mostly 10 m thick"},
  /* not asked for, so not drawn, but their pull is in the simulation */
  {"Titan",{"1.368128156274855e+09","3.221753520277814e+08","-5.962846450995585e+07"},{"1.492132475920365e+00","6.117460698072763e+00","1.206975952675284e+00"},
    8978.14,0,0,SATURN,39.4827,83.4279,186.5855,22.5769768,0,0,0.2,""},
  {"Uranus",{"1.297223905879262e+09","2.600020975756101e+09","-7.149649793239355e+06"},{"-6.143851377155761e+00","2.722884557971439e+00","8.970104991716576e-02"},
    5794556.4,0,0,SUN,0,0,0,0,0,0,0,""},
  {"Neptune",{"4.461514613169708e+09","2.401409676092998e+08","-1.077654572132433e+08"},{"-3.278488744536028e-01","5.459651023496979e+00","-1.048772892935879e-01"},
    6836527.1,0,0,SUN,0,0,0,0,0,0,0,""},
};

/* =====================================================================
 *  N-BODY (GNU MP): every position and velocity is a 256-bit mpf, so the
 *  integration keeps sub-millimetre resolution anywhere out to Neptune.
 *  Accelerations are small numbers and are worked out in doubles from the
 *  exact mpf differences. Integrator: 4th-order Yoshida symplectic,
 *  10-minute steps (Io gets 255 per orbit); Earth, Jupiter and Saturn pull
 *  on their moons with their J2 oblateness too, and the Sun bends every orbit
 *  with the first post-Newtonian (general relativity) term. Checked against
 *  Horizons a month and a year past the epoch (see README.txt).
 * ===================================================================== */
#define MPBITS 256
#define STEP 600.0
typedef struct{mpf_t x[NB][3],v[NB][3];}State;
static State S0,S1;               /* integrator state at tN and tN+STEP */
static int64_t stepN=0;           /* S0 is at stepN*STEP seconds from the epoch */
static mpf_t mtA,mtB;             /* scratch */
static double POLE[NB][3];        /* spin axis, ecliptic J2000 */
static double GM[NB];             /* GM as integrated (Saturn without Titan) */
#define CLIGHT 299792.458
static void stInit(State*s){for(int i=0;i<NB;i++)for(int k=0;k<3;k++){mpf_init2(s->x[i][k],MPBITS);mpf_init2(s->v[i][k],MPBITS);}}
static void stCopy(State*d,const State*s){for(int i=0;i<NB;i++)for(int k=0;k<3;k++){mpf_set(d->x[i][k],s->x[i][k]);mpf_set(d->v[i][k],s->v[i][k]);}}
static void stSwap(State*a,State*b){for(int i=0;i<NB;i++)for(int k=0;k<3;k++){mpf_swap(a->x[i][k],b->x[i][k]);mpf_swap(a->v[i][k],b->v[i][k]);}}
static double mpDiff(const mpf_t a,const mpf_t b){mpf_sub(mtA,a,b);return mpf_get_d(mtA);}
static void accel(const State*s,double A[NB][3]){
  memset(A,0,sizeof(double)*NB*3);
  for(int i=0;i<NB;i++)for(int j=i+1;j<NB;j++){
    double r[3];for(int k=0;k<3;k++)r[k]=mpDiff(s->x[j][k],s->x[i][k]);
    const double r2=r[0]*r[0]+r[1]*r[1]+r[2]*r[2],ir=1/sqrt(r2),ir3=ir*ir*ir;
    for(int k=0;k<3;k++){A[i][k]+=GM[j]*r[k]*ir3;A[j][k]-=GM[i]*r[k]*ir3;}
    /* oblate planet j or i pulling on its own moon */
    int p=-1,m=-1;if(BD[i].parent==j&&BD[j].J2>0){p=j;m=i;}else if(BD[j].parent==i&&BD[i].J2>0){p=i;m=j;}
    if(p>=0){const double sg=(m==j)?1:-1,d[3]={r[0]*sg,r[1]*sg,r[2]*sg}; /* planet -> moon */
      const double*kp=POLE[p],z=d[0]*kp[0]+d[1]*kp[1]+d[2]*kp[2],zr2=z*z/r2,R=BD[p].RJ2;
      const double f=-1.5*BD[p].J2*GM[p]*R*R*ir3*ir*ir;
      for(int k=0;k<3;k++){const double a=f*((1-5*zr2)*d[k]+2*z*kp[k]);A[m][k]+=a;A[p][k]-=a*GM[m]/GM[p];}}
  }
  /* 1PN Schwarzschild term around the Sun (Mercury drifts ~50 km a year without it) */
  for(int i=1;i<NB;i++){double r[3],v[3];for(int k=0;k<3;k++){r[k]=mpDiff(s->x[i][k],s->x[SUN][k]);v[k]=mpDiff(s->v[i][k],s->v[SUN][k]);}
    const double r2=r[0]*r[0]+r[1]*r[1]+r[2]*r[2],rn=sqrt(r2),v2=v[0]*v[0]+v[1]*v[1]+v[2]*v[2],rv=r[0]*v[0]+r[1]*v[1]+r[2]*v[2];
    const double k0=GM[SUN]/(CLIGHT*CLIGHT*r2*rn),a=4*GM[SUN]/rn-v2;
    for(int k=0;k<3;k++)A[i][k]+=k0*(a*r[k]+4*rv*v[k]);}
}
static void drift(State*s,double h){for(int i=0;i<NB;i++)for(int k=0;k<3;k++){mpf_set_d(mtB,h);mpf_mul(mtA,s->v[i][k],mtB);mpf_add(s->x[i][k],s->x[i][k],mtA);}}
static void kick(State*s,double A[NB][3],double h){for(int i=0;i<NB;i++)for(int k=0;k<3;k++){mpf_set_d(mtA,A[i][k]*h);mpf_add(s->v[i][k],s->v[i][k],mtA);}}
static void yoshida(State*s,double h){
  static const double w1=1.3512071919596578,w0=-1.7024143839193153; /* 1/(2-2^(1/3)), -2^(1/3)/(2-2^(1/3)) */
  static const double c[4]={w1/2,(w0+w1)/2,(w0+w1)/2,w1/2},d[3]={w1,w0,w1};
  double A[NB][3];
  for(int q=0;q<3;q++){drift(s,c[q]*h);accel(s,A);kick(s,A,d[q]*h);}
  drift(s,c[3]*h);
}
static void eclFromEq(double ra,double dec,double*o){const double e=23.4392911*M_PI/180,x=cos(dec)*cos(ra),y=cos(dec)*sin(ra),z=sin(dec);
  o[0]=x;o[1]=y*cos(e)+z*sin(e);o[2]=-y*sin(e)+z*cos(e);}
static void physInit(void){
  mpf_set_default_prec(MPBITS);mpf_init2(mtA,MPBITS);mpf_init2(mtB,MPBITS);stInit(&S0);stInit(&S1);
  for(int i=0;i<NB;i++){eclFromEq(BD[i].ra*M_PI/180,BD[i].dec*M_PI/180,POLE[i]);
    for(int k=0;k<3;k++){mpf_set_str(S0.x[i][k],BD[i].x[k],10);mpf_set_str(S0.v[i][k],BD[i].v[k],10);}}
  for(int i=0;i<NB;i++)GM[i]=BD[i].GM;
  /* Saturn = (system barycenter*GMsys - Titan*GMtitan)/(GMsys-GMtitan) */
  GM[SATURN]=BD[SATURN].GM-GM[TITAN];
  for(int k=0;k<3;k++)for(int w=0;w<2;w++){mpf_t*s=w?S0.v[SATURN]:S0.x[SATURN],*t=w?S0.v[TITAN]:S0.x[TITAN];
    mpf_set_d(mtB,BD[SATURN].GM);mpf_mul(s[k],s[k],mtB);mpf_set_d(mtB,GM[TITAN]);mpf_mul(mtA,t[k],mtB);mpf_sub(s[k],s[k],mtA);mpf_set_d(mtB,GM[SATURN]);mpf_div(s[k],s[k],mtB);}
  stepN=0;stCopy(&S1,&S0);yoshida(&S1,STEP);
}
/* move the integrator so that t (s from epoch) lies in [stepN*STEP, (stepN+1)*STEP) */
static int physSeek(double t,int maxSteps){
  int n=0;
  while(t>=(stepN+1)*STEP&&n<maxSteps){stSwap(&S0,&S1);stCopy(&S1,&S0);yoshida(&S1,STEP);stepN++;n++;}
  while(t<stepN*STEP&&n<maxSteps){stSwap(&S0,&S1);stCopy(&S0,&S1);yoshida(&S0,-STEP);stepN--;n++;}
  return n;
}
/* Earth land/ice classes, 1024x512 equirectangular (lon -180..180, lat 90..-90), rasterized from Natural Earth 1:50m
 * land and glaciated-area polygons (public domain, naturalearthdata.com). Row-major runs, one byte each:
 * class<<6 | (run length-1), class 0 ocean, 1 land, 2 ice. Base64. */
static const char EARTH_RLE[]=
"Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/"
"Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/"
"Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/"
"Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/DEACQ4JAgECKSIJBPz8/Pz8/Pz8/Cz8/Pz8jSAFOPVaGQIlChEGCRz8/Pz8/Pz8/PwU/Pz8/FUEASYFFg0OHUCxB"
"AUGfRIJAhECBUj8/Pz8/Pz8/PD8/Pz8KQYFBgQFDgkGIQIBBkUCGTA9EAUADQINCAoJEi0CAQIhAg2Q/Pz8/Pz8/Pzw/Pz8/AFCARoBCnVQCQQBWAECASgFE"
"k0GCQ4RJgUcDRgNCPz8/Pz8/Pz80Pz8/OlCTQo5ZBFeEQYRGgEGZQYJCh0GBQIJSAkEAQARAjT8/PwWDBoU/Pz8/Pwk/Pz8yRgNQk0OCXQRAA0GLRoVAt0KA"
"QoNckT8/PIgAgT8WgAxDPz8/LT8/Py9LA1CLTI9JAkGCQIZCv5lQgUWPQIA/Py9CCYQAgASCAYMBgACIJYJAGYUBTD8/Pys/Pz8tSIBJAF6YQQRFhECGRL+Y"
"QYBJg0WARIJEPz8mQIZAgAGHQAaIAIsAhiaDIo1BPz8/KD8/PyxHh0kBSABHkkKFQwRDgUOBSYFBv55Shj8iQYRAAEaGD0IigACHAIBAA4QAgACBAIIAhACF"
"PxRBjj8/Pyo/Pz8iRANHjFeUQYBGCEKBQL+0SYBAAECEPxGAQAFCBECEQYlAjQpDKYIAQACEQAqGAYM/F0OFAYdAg0A/Pz8iPz8/JEEGRIFAjUUCTIFAgUSF"
"QIJBAEQPv7+GPxBAhUOBQYZAAIBBgECPPz8MRCZDAUGBQoBAiABAPz8/IT8/PxJIEk+FVYhIEkO/v4NCPxJAjECLQY4/Pz9Bh0GFAkGBRD8/Pxc/Pz8EQAxP"
"BEMHRYVBgkMCTJBCCki/v4VAPxVCiUGPDUACRT8/N0iGQYFDgkGAQD8/PxM/Pz1KC08CSQJEiEMATpNBA0u/v0SBQANBPxJCAIdCjQGBQApBPz8/DkOLPz8/"
"Ez8/OUABRRJDAUoBSQRCgUYBUJFBBEG/v4lAgEOBBEE/FEIAhEOCQ4FAAkCARj8/PxZEgUkBQAFCPz8/DD8/N1AIQgZKAkMDRA1FAEqOQgi/v4lAgEGASAFB"
"PxdAgkeCQAVAgEKDQT8/PxJCCUE/Pz8WPz8vQABFBEkKQwZBDkkDRANSiQ5DAUKFQoBAv7RAh0YBQD8ZQYNBhQVAg0CDPz8/HUoCQD8/Pw0/PypMB0ASQhVE"
"CkMBR4FAgEGARoJAgEIRQotBv7JHgkk/G0CIDEI/PUA7Qg1EC1M/Pz8MPz8mTwFECUMKQQZCAkEDSgJCAEqJRIlAEkCBQL+7SIFHAUA/H0CEPz8IhkI/CkEB"
"QAlSAEkBQD8lQj8WPz8iWAlGCEMAQABAAkkCUANHgkuHF0K/uEiBQQBAA0E/IkCBPz1AA0GLQT8LQQBAAEACZD8/PwE/PyFOAEAATQRGAUMCRQBMBEIAQQBL"
"FUCARBpBjgC/qEaHQgFBPz8/HZJEPwVGA28/A0YCQhxBPww/PyZcAkwDQABAAkwBQQFABksBQAVEiABCNb+hQYZHPz8/G0CUPwR/QzxCAVI/Jj8/K0MAYgFC"
"AUEDTAFFAlWOOkC/pkcAQz8/PxJCjzJCEH9IPEEBWABHAEE/FT8/MEkAVgFEB0gBSQFSkEE6v6dGAEQ/Pz8OQY0/BkEAf0k/A1QDTj8RPz8kQRJOIEEERQJQ"
"gECCQ4dBPr+iQIBHPz8/E0CJQj8HQAJ/RQBAPwdEAEICQgxHPxM/PxxUCUYlQgNAEkcAQABBAkAAQT8FQb+dQYBIPypBPyRBhkM/BkEBf0UCRT1AC0M/LT8/"
"HVUtQQBDAUAETQlCPxBCv5tCgEY/Pz8SQoZCPwJAAEEFf0sAQB5BHUIJQgBDPyk/Px1ZFkcHRgBFAU8FSQFMgUGAQTpBv4hBg0GAQIJOPz8/EEOGQSJCCkEM"
"f04BXApJAEIiSD8nPz8cWQBDD0MBRAdLAEACTQNKAEsAQIhBOUG/j0GBTj8/PxBChkEiRQZAAUQIf20BQQdQHUs/Jj8/G1QCRwBEAkMCRgFABEQBSABBAUsE"
"SQBRh0E3QAG/jkCCSz8/PxJChEMjQANEAkEBQAdDAX9uAlgfQj8sPz8abwBIBVICRAJABUoAUABAAESBQIBBNEACQb+JQYNLPz8/EkkkSwRCAkMAQgF/f0ob"
"VD8ePz8ZUgBdAEcITwJECUoAV4NAgEIzQ7+KQINDgEc/Pz8PSyRLBEMBQQJ/f1EZXz8UPz8ZTwJfAEcLSwFAA0AIY4hCMUO/hUGAQIJAg0CDRT8/Pw9LI0wB"
"RQBPAX9/RgZBEV4/FEU7QT8aSgJqC0cBSAh1KkmAQL+AQIFAgk0/Pz8OQgFHIE0ARwB/f1gFTQFAAGQ/D0FHN0c/GEMJaAxDA0oIbYNDLkEARL9AhgFKI0I/"
"HUICQj8CTBtRAFoAf39FA3oGSTlDRDNVPx9pB0EJSwdtgkCBRyZHAUC/gEAAgkICRyJCPxVIAko/QABLF0AAUAJ/f39zAUExQzJAAmM3QhpJAV8DQQlNB2eD"
"QoFCgUUkQABEgUK9QQKAAEEDRz86QAFCAFM/BEUBQhJBAE8Df39/czgxeB9EAEUEQhJuC04IQQBXAEmGRINFIku9QIBBjEE/M0EASAFVPwxFEVACf39/dRVA"
"BEYUL38AQAFAC0EBUgJDAUcIbgZDAUAASQBBDkgAQwBBAUyHRIFBAkAhQoFAgEQAQL+GQIRBPzJCAVsBRz8IQwFHCFABf39/eABAAEUIQAFCAVQGLnWCSgFA"
"B20HaQBBBUYAQQBKAEEBQAhLAkEBQAFCAEuBRIJBAUIgQ4FCAkC/hUCAQz8vQAFDAWsBQCNFG00FTwJ/f394AFIAQQJYAUEpeIJSAXYAQgJUAEAASwFAAEwC"
"SgBGBksEQgJeI0AFQrVBgUCKQT8wQABBAEECdB9GBkMJQgNQA00Bf39/eAFVA1lEIX9/UwBOAEkARABBAUIAWQBFBUwEQQVDAFQoQgFBsEGDQYFBhECCQD8w"
"QgBCAHsOQQJAB0QFRQJEAEUAVgFOAH9/f3cAc0ccf39WAEYFShFCBEACUwFOBUEEQwFYI0awQoxAPzRBAEMBfw1GCn9CAEgAf39/f2JIHX9/UgtCAFEKRwBU"
"Ak4HQANjH0evQYIAQYFAPzhAAH9MCUcEf0YCf39/f2tNHn9/XgB4AUABTQpLAE6CQIFEG0qsQYE/PwBABH9KB0cCf0cDf39ygX92Th1/f14Bf0oKRgZMiEYW"
"Sq9APz8FRIF/RgVFBH9GA39/f39tVxV/f10Bf0oWUoREAUEUSq4/PwVHgH9GBn9PAn9/f39vWRBDAX9/f2UWVYFAgUOBQhRKokKGH0APQj8RQYJ/SQJAAEAD"
"f0YCQwB/f39/cl0HQAFEAUABf39/WABBAEIAQBZUAEOAQoJDFUGDQIBAgEChQYBAgECBQR1FA0ABRABHPwt+AU4Bf39/f39/SkEAWgN/f39oAEAAQABCGFQC"
"RIFEF0CAQIBApkSAQB9IAVE/CkAAfQlAA39/f39/f01BAVYFf39/aABCAkIOQgVVA0cZQYFEoEQiXz8GQABcAEADXA1/f39/f39OQQhLDX9/f2MBRw5fBEQd"
"Rp1ALlo/B1sGQQBaAUABQgV/f39/f39OCkoPf39/YgBMCWQDQR5GmUAtSoFAgkGERj8DXgpbAEAASAB/f39/f39OD0UPTAB/f39SAk0IZSNHmUAxRIJDiEI/"
"BV8FYQF/f39/f39QAEICEkEgf39/TwNQBkAAQgdZIkaZMUyGQj8FYARlAn9/f39/f1ADFkEAQRlkhH9/YABAA0sBRgVAAEALVyNCnDFJgUY/BEEBYAN/f39/"
"f398AhZJEGGBRIl/f1kHQQJEBkIEQgBBDEoASSRBlkCCQThCgUI/B0AAYAV/f39/f39+ARpECmSFSoR/f1gMQgRCCUIPVCREkkGAQj8/BmMDf39/f39/f0MA"
"KmGHf39nFEQTQgZAAkkARCZBlkA/PwZjBn9/f39/f39CAChjgECAQIBFgUqBQoB/f08VRAVCAUkAQwVCAEoBQSZAgUCTQD8hQSFjCH9/f39/f1QBZAFDASdg"
"gUyBSoZ/f0kBQBdAAEAGQwFRDEQAQSlCkkA/IEEhRYFbCX9/f39/f1QAYQsmYYBAhEiGRYRBg39/RiJCA1INQABAAUApQ5BAPyNAHkSDWwp/f39/f39GAEsA"
"Xg4mYYBAhUWOQoBAgEGAQIN/f0AsUhBBK0KPQD8jQR5FgFwLf39/f39/QAdFBFsSJ2GFR4tBg0CBQIBBhH9+K1k6QYRChUA/NUAOQABhCn9/f39/f0AIRARa"
"FBJBE2CEAEaCBUCCQIhAhEGAf3wrQABYAkEGQSxDAEAAQ4NBPzNAEWUKf39/f398CkICWhcTQgtFAGCCQQBDhQBFAUCSf3ovVgJCPUOCQD80QhBlAkEDQABM"
"AEABf39/f39nEk8FQxkjRANdggFChkAAQAZAAECBQopAgUKBf3MoQAVWCkQ1RT81QBBoAEAAQANGCH9/f39/aBFLAUEIQRomQApZAkGAQIEYQIBChECBQIFA"
"gH9xLlgJRT8/PwJlEH9/f39/ZABNDkguMlcDQoAfQYhAhH9uLVgAQAhHPz8oQAFAE2ULQAB/f39/f2IAQQNNC0oBQSoyQgBSgSlAjX9xKFkBQQNLPz8oQRVO"
"AFUIf39/f39VF0AARBFKAEMqMUIAQANLg0ACQCeDQ4JAgUCAf28nbT8/HkEBRhZLA1EMQQF/f39/f1AwSgBBLT5GgkAARClAAUABQQCAQYF/bylsPz8bQwBG"
"GkYGTw1DAX9/f39/TC5AAEoyPkcCQABAAEArRABBAIR/bytqPz8ZQABAAEwhQQBPA0EHQABAA39/f39/SixTLjxIAEgvQgBAhn9tIUEGaT8/HE4fQgBAAE8B"
"QgZEAn9/f39/SC9SLhpBHkcDQgFALkQAQAGGf3Mkaz8/GEADShtIAUwAQAFCBX9/f39/TzBSLxxAG0cFQABAM0EAQABAAIVAgH92FkEHaz8/F0ABTBxGBEwC"
"QAZ/f39/f04wVS4cQBlBgEMHQjVDA0GBQIJ/dhRAAEAAQARrPz8aQQBIHUgCSgBACn9/f39/TjBVLjNFgEIGQDlAAEAAQwBAAIR/eBNBAEADawFAPz8aShxF"
"AkIASgt/f39/f0wxVi4xSAlAPEAAQQBAAEAAg398DkIEcD8/F0ADSRpFAUMBQxF/f39/f0syUjIvRQBDPwdAAUICf39IDHU/PxBGAEoaUhB/f39/f0gCQDFS"
"CUEmK0IAQARCPwpAAUEARYB/f0UHeQBBPz8LRwBKGkAAQQRBAEAEQgt/f39/f0oAQQBCL1MJQQFAIilEAkA/EkIDQYF/f0UFfz8/CVcZRQBAAEABQQdGAX9/"
"f39/UDBTCkEAQiAmQABAAEECQT8SQAJAAEeAf39BBn8/PwVNAEEAShdGAEQHf39/f39aAUMFQiNNNiNDAEA/GkQBQABEgX9/QQZ/Pz8DQABLAUACSRd/f39/"
"f3cEQSNMNyBBAEM/HEMCQAFDgX9/QQZ/Qj8/AUsHSQ1CAX9/f39/fQBEIks4HkIAQT8jQAJAAUABQYB/fwBCAUABf0I/PwBLBUwNf39/f39/RyNLNxtBAEE/"
"JUIEQwBAgVGCf2kAQwN/Qj8/AUoCUgh/f39/f39DAEQjSCRDEQ9AA0ADQD8tQQRAAlWBQoF/ZgFABH9BPz8ASwRQBn9/f39/f0UARCNGKUEQCUEAQwBDPzJB"
"BUAARIJTg39mA0AAf0E/P0wCUgV/f39/f39GAEQjRilBCUAFBEAAQABAAkA/PEAHQ4JThH9mAX9DAEA/PkgFUwRAAH9/f39/f0UARCRENUEAQQBBBEABQT8/"
"CEAAQoFAgVKBQIB/ZwB/RT8/RAlSA0ABf39/f39/RAFFI0M6QgA/PxNEgECAQIBAgU6Af39pAUQ/PxB/f39/f39dAkQjQj8/PxFCAUOAQYJ/f3cDQwBAPz8O"
"SAFFAH9/f39/f0sDRCBBPwM/PxJEAkAAQYBAgH9/dAREPz8PRQBCAEAGf39/f39/SwNFHkM/Aj8/E0YAQ4B/f2MCQAFBAUYERz8/C0MBQAx/f39/f39MA0Ue"
"Qj8DPz8XRAF/f2EGRQxGAEM/PxJCAn9/f39/f08DRhxAPwY/PxZAAUMBf39gAkEDRghJAEI/Pw9BAH9/f39/f1QDRhtBPwY/PxlFAX9/WwJIAkMHTj8/EH9/"
"f39/f1YCRABCGUA/CD8/G0MCf39YAEwMUj8/B39/f39/f1wDQgRAGUA/CD8/HEABQABAAH9/ZA9QPz8Hf39/f39/XANCPyk/PxxFAH9/Yw5SPz8Hf39/f39/"
"WwVBPyk/Pxx/f2sGQQRNAUM/PwdAAX9/f39/f1UGQhxAPws/Px1DAX9/YwZBD0MARD8/DH9/WAB/f395BkMYQT8NPz8df39WAVMGQglAAEIARD8/D39/VAd/"
"f39zB0UVQT8OPz8ef39oAEYBQgpABUI/Pw9bgX9QAWALf39/cQhFPyY/Px5/f2kBRABEPz8lWIB/QQBAAUgGXQ1/f39wCUEBQRFBPxI/Px5/f08AXABBAEQ/"
"PyZWgn4HRQZcDn9/f3AKQQFAEEI/Ez8/Hn9/cQFBPz8mf1gGaQFAC0AAf39/bwhDD0AAQQBAPxU/Px5/f2YASz8/KGcBQQFqBmkIQAJCAX9/f20MQgxEPxc/"
"Px5/f2EAQAFKPz8rZwJAAmkJRQNaCUEBf39/cg1DCkI/Gj8/Hn9/XQFAAEABRz8/L2cEQAFmC0IJVw5/f39wDkQEQABDPxw/Px1/f10HRQlCPz8kWwJJBWYb"
"Vwp/W4F/f1IPSABEPx4/Px1/f1wHRAxAPz8RQwFBC1oFSQRlHFYLf1qBQYFGgn9/RA9MAEE/HT8/HX9/WQxBPz8ebQhJBUACYB5GgksKf16Bf39NDUABSz8h"
"Pz8cf39aPz8sZARDBkABSgVAAF8iRIRJDH9GgX9/YBBOPyE/Pxx/f1o/Py1iDk8IQABcI0aBSQ5/RIB/f1kBRA9MPyU/Px1/f1g/Py5jDUMCSglbJVENf0iB"
"QIF/f1AWRQFDPyc/Px1/f1o/PyxjDUMETAdZDEYRUhB+gUCBQYN/f04YQABDA0E/Jz8/HX9/VQBEPz8rYg5CBkwHWQlLDlMPf0GAQIFCgH9/TRtBAEA/LT8/"
"HX9/UwBAAEM/Py1fG0wGXwFQCVYQf4F/f1MbRD8sPz8df39OAUQ/PzJcE0MKSgROAH9DEH6Cf39TG0Q/LD8/HX9/TQBEPz80WxNECkwCTwBAAEUAegpAAn9/"
"fQFUHUQ/LD8/HX9/Tz8/N1sURA1FAEMATwFAAH9BCn9/fwJUHkU/Kz8/Hn9/TT8/OFoFRQlEDkQCQQFAAEcAQgFBAH9BDH9/ewNTH0Y/Kz8/Hn9/TABAPzhA"
"PFoFQwxEEEMFQAFHCH9ADG6DQYJ/f0IDRgJAAEYiRT8rPz8ef39NPzlAPFoCQQJAD0IQQwdIAUADQQB+CkEAboBBgEGCf39BBUIHRyBGPys/Px9/f0s/PwJA"
"AUEwWxVCEkMIRgBBAEEDfgtBAW+FRIB/eAhCCEkeRj8rPz8gf39JPz8BQANAMVoCQSdCCUAARQFAA0AAfw5vhEWBf3cTSh1GPyw/PyF/f0c/PztYI0gAQQlA"
"AEYAQABBAUAAfw5ug0CCf39BD0oaQQBFPy0/PyF/f0c/PwtCLFckSgtMAkEAfQ5ugEGEf39BAkIIRABHGEg/LT8/In9/RT8/PFccQAZIEEUCQABCAX0OdYR/"
"fQBICUgDQA9BAkc/LT8/In9/RT8/DkAsVBVEAUcFRRBEAkQBf0IKcINAgEGEf39ECUkSQQBKPy0/PyR/f0M/Pz8DTApaAEEFQhBEAkAAQgBDAH8JcINAh0KC"
"WYB/YglAAEgSTD8uPz8kf39DPz8/BEQNXR9AB0AAQQNAAEQDRQN/ZYJAgEGARYBAgkKAVIF/Xg9ICEEGTT8uPz8kf39CAEA/Pz8DQgxgCUAWQAtCAkAGQwV/"
"ZYJDiESCXYF/Uw5JCEEFTT8vPz8lf39BPz8/BkIJYwhAGEEHQBJBAX9ngEWBQIVEiH9qEEkIVj8uPz8mf39AAEA/Pz8DSQJkIUgBQA1EBH9sgUKERoV/ahFJ"
"Blc/Lz8/J39+Pz8/BnIjRQ9FBH9sgEWFRYB/bBFEA0AGVABCPy8/Pyd/fABAPz8/BXM6QwV/dIJ/dhBAAEgDRwNLPzI/Pyp/eD8/PwdxPwZ/eYFBgH9yDkAI"
"QAJDAUIARz85Pz8qQAB/dT8/PwdxAEE/BH9xgkGBQIFAgViAf1gXQgBAAEMAST87Pz8tQAB/bz8/PwlzPwV/coNAgmKBf1MOQgVAAEQARgBCPzw/PypBAUAA"
"f20/Pz8Hej8Af3WCZYF/Uw1CB0UAQwBADkA/MT8/LUEBf2w/Py5CFH9CEUUhf3aCf3oUQABLEUA/MT8/MX9qKUE/PwVBE39GDEggf3iAf3wSQQJAAEI/Pwg/"
"PzJ/ZytAPz8cf0YLThp/eYF/fBVAAEM/Pwg/PzJFAH9fPz8/CX9ICk8Zf3mAf3oBQBRFPz8JPz8zf2U/Pz8Jf0kJVQdFBH98gX94FkAAQz8/CT8/NEQCf1o/"
"Pz8Lf00GWAF/f0mEZYFAgH9NFkI/Pwo/PzREA39ZPz8/Cn9QA39/Z4Nkg39NGEA/Pwo/PzREA39EAlI/Pz8Kf39/fYJDgFWCRoF/TRdCPz8KPz81RAN/QQBA"
"B00/Pz8Kf39jAX9YgUCCQYBTgEiAf04AQT8/Ij8/NUcAegFFD0Y/Pz8Jf39kAEADf1eAQ4FjgH9IAEA/PyI/Py5AB0MAQQFwB0AARg9GPz8+QAd/f2YGf1mB"
"ZIJ/Rj8/JD8/LkAIQwBBAG8LQgBBEEU/PzJACUEGf3sAawV/XIBAgWCCf0U/PyQ/PzlEAG8jRj8/MEECQQRABX9/agZ/WoJAgECBf2UVQD8/Dj8/N0ABRAFq"
"JkY/PzJAAEEAQQFBA39/bQV/XYJAhkWBf1UAQBVAPz8OPz82QABGAmkmRj8/MUQAQQBBAn9/bwZ/YYlBgkGCf08VQT8/Dz8/N0gDZShGPz8wQAVABX9/RQBA"
"AWgGf2GHQYBEgX9PFUA/PxA/PzlHAmUoRgBAPz87f39HA2cHf39/Qj8/Jz8/OkcDYgBAKEcCQQBAPz80f39HBGgHRgF/f3UVQSVAPyo/Pz1EA2QpRgFDAEA/"
"PzF/f0kFZwlGAX9/cxRBJkA/Kj8/PkMAQAJiK0UFQT8/MH9/SwRoAEAMQQB/f3IVQD8/Ez8/P0IAQAJjKkUGQD8/MH9/TAVpC0EAf39yPz8qPz8/AEMDYitC"
"CUE/Py1/f00DQQBoCUMCf39vPz8rPz8/QABDBF8tQAZDAUA/Pyx/f04EaQhECUkBQgJ/f1YDQj8/JD8/P0AAQgZeK0AAQQRCAkI/Pyt/f04EaQdFG39/VQND"
"CEA/Pxo/Pz8AQABEBF01QAVBPz8pf39QBGkAQABCAEYcf39PAEEEQwNAAEA/Px0/Pz8DQgdbNkEEQABBPz8lf39SBGsCSBt/f1AFQz8/JT8/PwNEBVs2QQJA"
"AEA/Pyd/f1MGeRh/f04FRD8/JT8/PwVCBlk9Qj8/Jn9/Uwd5GX9/SgdEPz8lPz8/BUIHWChJDEE/PyR/f1QHehl/fgBICEQ/PyU/Pz8RVyVMAEAAQQlAPz8j"
"f39WBXwYfAN8AUUKQz8/JjlAPz8XViREAUkLQQBCPz8df39XBnsYfABBAH0AQQ9BPz8nN0I/PxdXIkMAQQJKDkAAQD8/GX9/WQR7GXwEfBNAPz8nN0ADQj8/"
"D0EBVxZFBUACQgVJCUAAQj8/GX9/WgR6GnkFfD8/PT1EPz8QVxJJCkAKSARCPz8df39aBHkdcAxrBEU/Pz8DPwFCPz8NWBFLFUgEQT8/Hn9/WgR3IEMCaA1o"
"AUAEQQBAHkA/PyQ/AUI/Pw1YEUkAQBdJPz8jf39ZBXcgQQNoDWkHQh9APz8jPwNBPz8MWRBKGUoBQD8/H39/WAZ2JWgPQABlCEABQB1APz8kPwNDPz8KWg9J"
"GUkCQAFFPz8Zf39XCHEoZxNjB0U/Pz8DPwNDPz8MWQ1KD0EUSj8/F39/VwlwKGUUQAFgB0YcQD8/JT8DQj8/DVkMSw9BFUw/PxN/f1kIcCliGWAHRRxCPz8k"
"PwRAPz1AElkFQQFKJEEATj8/E39/WQhvKWEXQABhB0UeQD8CQD8gPz8/GFkAUhlEBVEBRQBCPz8Hf39aB2wsYBthBkQbRT8/Iz8/PxlqG0YDSQBBAkACRABA"
"Pz8Kf39bB2otXh1iB0EcRT8BQD8gPz8/HWYcRQtBEEEGQD8/AH9/WwdoL14dYiZFPz8jPz8/HmUAQD8FQAFAPz8Af39cCGUxXB5jJUY/PyI/Pz8gYz8IQj8l"
"QABAFn9/XgZlMlogZCRGPz8iPz8/I2A/CUA/J0MBQBF/f14FQQBfNlogZiJGPz8iPz8/Jl0DQj8EQD8nQAJBD39/XwhcOVkhQABEAEAAXR9HPwFAPyA/Pz8o"
"RwFUAUY+QT8rQQ9/f18IWzpWI0AAQwNfHkY/PyQ/Pz8rQgVcPkA/PX9/YABABVs7VSVCBV8eRD8/JT8/PzVcPUA/KUAAQBB/f2IGWTxSMV8eRD8DQD8gPz8/"
"N1s8QT8mQABBD39/ZQVVPwFRMWAdRABAPz8jPz8/OFo9QD86f39nA1I/BVEwYB5DAEA/PyM/Pz85WT1APzt/f2YCUj8GUTBgH0IAQgJAOUE/IT8/PztWPkA/"
"PH9/ZgJQPwdRMGAdRQBFPz8dPz8/P1I/Pzx/f2kASz8MUCJADV8fQABBAEU4QT8iPz8/PwJPPUECQD84f39xPxFQIUENRQFYHUs4QD8jPz8/PwVMPz88f39w"
"FUM4UCJADkQAWR5CA0AAQT8/HT8/Pz8GSx9CAUEAQD8/E39/bRhEOE4iQQxBAEMAWRxAAEMAQABAAUM/Pxo/Pz8/B0oeQwFBAEIRQD8/f39qE0A/A04iQA5A"
"AEMEQABSHkAARABHPz8ZPz8/PwlIHUQBQT8/GX9/ZhNCPwNMI0EMQABDBlMdQANIAEA/Pxo/Pz8/CkYZRwJFFUA/PX9/aQxIPEAGTDRCBkEAUBtAAEAERAFD"
"Pz8ZPz8/PwpHFlMGQQBCB0A/PEAAf39pB0w7QQZMMkAAQghQHEEFQQNEPzNAJD8/Pz8KRxVUAkIBQANHPz8Bf39oAVE/BEwhQQ1ECU4eQABAA0EAQQBEPz8a"
"Pz8/PwpHFF0CRQBCPz8Cf398PwRLIkAPQgpBAEYAQB9BAEADRABAAEM/Pxk/Pz8/CkgTSwBZAkA/PwN/f3k/Bkk0QwtAAEYgQgdBAEICQT8/GD8/Pz8MSAZC"
"B0sAXT8/BX9/dz8HRwJAMkIORR9BCUEAQwBCIEE/NT8/Pz8PRAZFBEwAXD8/Bn9/dz8HSABCIEAORA1EH0IJQQBAAUEAQSBAPzY/Pz8/EVADaz8/Bn9/dj8H"
"RgFAAEIfQA9EDEIgQgtCAkQ/Pxc/Pz8/EEwAdj8/A39/dT8JRANELkUMQQJAHEINST8/Fz8/Pz8RSgBAAHY/PwJ/f3Q/QAlEAkUfQABADUQ9Sz8/Fz8/Pz8T"
"QAFEA3g/PwF/f3I/DUAERiBAC0AARC1BDEw/Pxc/Pz8/FkUDeD8/An9/cD8TRiBADkM8QQBKFEEvQD8OPz8/PxZAAEIFdz8/AX9/cD8VRTBELEELQQBAAUQA"
"QhRAL0AuQQRCFj8/Pz8ieD8/An9/bT8VRSBBD0UpQQtABEQAQT8YQSRAFj8/Pz8ieT8/An9/az8WRTNEKEMKQQNHPz8XPz8/PyJ6AkAAQT87ZQV/fj8WRDJA"
"AEYlRQZCBkU/OkAcPz8/PyN/Qj87Xwp/fD8YQChADUcjSARCCEI/O0AcPz8/PyJ/Rj85Ww1/fD8/AkMAQAdAAEchSwBADUA/KUAvPz8/PyJ/SD84WBB/ej8/"
"BEYHRx9QPz8oPz8/PyN/SD86RQpBE395Pz8FRwZIHEw/Py4/Pz8/In9LPzlCI0MAf3M/B0A+RgVIHEkAQhVBPz8VOUA/Pz8nf0s/Pyl/bj8HQT5HBEgLQQ1K"
"AEA/Py85QD8/Pyh/Sj8/KEEAf2s/PwpIAkgLQQxNE0E/Pxk/Pz8/In9LPz8nQgF/aT8JQD8CRwJHBkARTBZAPz8ZPz8/PyF/TD8/LH9nPz8LQAJIA0UAQAJC"
"BUAGUSVAPzVAEj8/Pz8fQAB/TT8/Kn9nPz8MQgFIAUgTUhNAB0E/PxA/Pz8/H39QPz8pf2c/Pw1BAEsBRRRSGkAAQD8/ET5BPz8/HX9QAEA/Pyh/ZD8/E0AC"
"RwBAAEQNQgJTGkI/PEATP0A/Pz8df1M/PyBBBH9jPz8UQQFHAkAAQAFADFoQQgREPzxAEj8/Pz8cQQB/Uj8/Jn9kPz8UQgFIAEMAQQpdA0MFQgVEPzxAEj8/"
"Pz8bf1U/Pyh/YT8/F0EBTAFBCl0BTgVDPz1AEj8/Pz8bf1U/Px9BBX9hPz8YQQFLD1kFTQdDPz8QPz8/OkEef1MAQABAPz8dQQV/YD8/G0ABTQ1YBEEHQghB"
"AEI/Pw8/Pz88QRt/UgNAAEI/PyJ/Xz8/HEEBSgBAAUAKWARBEkMBQQBDAUA/PwY/Pz86QABAAEAAQRd/UQBLPz8df2A/Px1BAkkBQQtYBEEDQAFBDEAGQQBE"
"BEA/F0AUQA4/Pz86RABBFn9TAUw/Pxt/Xz8/HkECSwxAAVUDQwFGCEAAQgNAAUgAQABCPx1ADEAOPz8/PUAZf1IBQABQPz8Xf14/Px9BAkwMQABTBUkAQQlB"
"BkAASABAAUEkQD8FQQ0/Pz8/GX9RAEEAQgBMPz8Yf1w/PyFBAksAQgZAAVMGSABBAUMEQgRAAEkCRx9APxU/Pz8/GX9VAEAATj8/F39ZPz8kQgFPCVMGRwJA"
"AEMAQABACEEDRwJCAEYSQz8bPz8/Pxh/aAFBPz8Uf1g/PyZBAEwBQQlSBUgKQBBGA0wPQgBABEE/ExZAPz8/PwR/YwBHAUA/Pw1/WD8/J0ABUAFBBFIESglA"
"CEAFSAFPF0QAQD8OFkAAQD8/Pz8AQAB/YwBNPz8Mf1U/PylAAUwAQABAAEIDUQVFAEQIQgFAAEYCSAFSF0IAQT8MPz8/Pxp/dj8/C39UPz8pQAFNA0EJSwBA"
"BUoIRAFGBF8VQQBAPww/Pz8/GX94Pz8Kf1M/Py9LD0AFRABABUoIQwBDAkIDYhRAPw0/BkA/Pz8Qf3o/Pwp/Uj8/MEoXQQFACEIBQwBAGUEBXxFBAEM/CRVA"
"AEA/Pz8+f3w/Pwt/TytAPz8FSSVCAUMdQQJdAEAORD8LDkA/Pz8/B39+Pz8Jf1AqQD8/BkgkQwFBAEAAQCNaAEAORD8LPz8/Pxh/f0I/PwV/Tz8/NEYkQwJA"
"AEAAQSRZAkAGQQBEBEE/Bj8DQD8/PxN/f0I/PwV/TABBPz8vQQNEJUMCQAFCGEECQQZZAEAAQABKBUAAQD8FPwNAPz8/E39/Qz8/BH9NPz83RQFADkASQABA"
"BEEBQBdBAUIHXABICEE/BT8/Pz8Yf39DPz8Ef04/PztHIEAIQBdADlsCRQlCPwQ/Pz8/G39/QD8/BX9NPz86SARDF0AlQQlbE0IAQD8BPz8/Pxt/f0A/PwZ/"
"TD8/OVQAQwFBDUAkQABACVoTQABAAEE/AD8/Pz8cf38/PwZ/TD8bQT8eUQBCAEAQQBRBBUAAQBJXFkEBQj4/Pz8/HH9/Pz8Hf0oAQD8bQD8fVSBCAEAJQRBC"
"AFcYQgFBN0ACPz8/Px1/fjhBPwx/SgBAPz8/AEECTQBAHEMGQQFBEUIATgBIGEAAQAFCNEADPz8/Px5/fT8/CH9JPz8/CUoARwBCAEUCQAFAAUMBRAVCEEMA"
"SwZGBkAOQwJAAkE1FEA/GkA/Pyx/fD8/CH9LPz8/EUQASgBHAUEBRiRHCEYFQBJBAUABQTJAAT8wQj8/K0GBf3c/Pwd/TD8/PxVLAEYGRiZHCEcDQAJCC0IA"
"QAFDNBhAPxZAPz8tQoF/dj8/CH9LPz8/IEMJRSpFCUcAQABABEEQQQFANT8zQT8/KkGBf3U/Pwl/TD8/Px9FBkQ9SBpEND8/Pz8gf3g/Pwp/TT8/PyBDBUAA"
"Qj9IAEEYQTU/NEA/Pyp/dz8/DH9NPz83QCdCAUEDQDJAEUYbQzE/Pz8/IX91Pz8Of0w/PzdALEABQjRAE0EAQBxCCEEmPz8/PyJ/cz8/D39MPz8/KEATQAFA"
"AEAAQAlBDUI/KD8PQD8/PxF/cj8/EH9MBkA/Pz83QQBBAEAHQA9CG0MPQBFAJD8/Pz8jf3E/PxB/TAVBPz8/NEEAQQJEA0INQxxBEEEQQCQ/Pz8/I39wPz8Q"
"f00HQgtBPz8/JlEMRD8nPz8/PyR/bz8/D39OB0AAQABACEM/Pz8kUgtFPx5ABz8/Pz8lf2oBQD8/D39PC0AJQj8/PyNSDEY/JglBPz8/Pxl/aj8/En9PFEU/"
"Pz8iUgxGPyYTQj8/Pz8PTYB/Wj8/EX9QE0AARD8/PyFTDEY/AkAiFEAAQT8/Pz8MToJ/WT8/EH9QE0Y/Pz8WRARVC0Y/AkAiBEATQD8/Pz8LToF/WT8/EH9Q"
"Ekc/Pz8VRgNVC0k/QCI/Pz8/Jn9pPz8Qf1IQSD8/PxNAAEcCUQ9KO0EkPz8/Pyd/aT8/D39SEEk/Pz8SXg9LOkIBQCA/Pz8/KH9oPz8Pf1EPSz8/PxJgDUs6"
"RCE/IkA/Pz8Gf2Y/Pw5/UgxOPz8/EGINSztAAUEgQD8fQABABUA/Pz8Af2U/HEAwf1ELUD8/PxBjAEEJSzxBIUBAPx9BPz8/Cn9jPz8Of1ALTz8/Pw5AAGkC"
"QQJMPUAAQB1BAD8nQD8/PwZ/YD8/D39PDFA/Pz8McANNPEAAQRpEQABBPwxAPz8/H39ePz8Pf04NTgBAPz8/C3IBTz8WQQJBAEABQT8QQj8/Pxt/XD8/D39L"
"D08/Pz8NcgFPPUEXQwFAAAFAAEA/EEEWQD8/PwR/Wz8/D39IEVA/Pz8Nf0Q9QRdDAwFCPylACUA/Pzp/WT8/EH9IEk8/Pz8Nf0MAQD8WRgAQQD8cQAlCPz85"
"f1c/PxJ/RhNPPz8/DH9EPwBBHUAOQQlAPz8/Pxl/Vz8/E39EFE4/Pz8Mf0c+QRdBA0ABQRZBPz8/Pxl/Vz8/E39BFk4/Pz8Mf0kiQTFBAz8/Pz83f1Y/PxR/"
"QBhNPz8/Cn9MPEEcPz8/Pzd/Vj8/FX4ZTBdBPz8sf1M/GT8/Pz83f1U/PxZ9GU0XQT8/Kn9XKUIMQRsCQD8/Pz8zf1U/PxZ+GE0XQT8/IkABf1wpQwJCIwxA"
"PyZBPz8/AH9UPz8YfRdNEkE/Pyd/YCpDA0EiDEEpQD8/Pz1/Uz8/GnwWThJBPz8of2AqRAFDIA1APz8/Pyh/Uz8/Gn0VTj8/O39jK0MCQRBADj8/Pz83f1M/"
"Pxt8FU4/Pzl/ZitDJD8/Pz83f1E/Px19FE0/Pzl/Zi5CIz8/Pz82f1E/Px97FU0/Pzl/aS5AIj8/Pz82f0kBRT8/Hn0UTD8/On9pPxI/Pz8/Nn9JPz8nexZL"
"Pz86f2kAQD8QPz8/PzZ/Rj8/KnwVSz8/OX9rPxE/Pz8/Nn9EAUE/Pyh7Fko/Pzp/bj8OPz8RQT8/In9CPz8uexZKPz86f24/Dj8/Pz82f0E/PzB5F0o/Pzt/"
"bgBBPwo/Pz8/Nn9APz8xdhtIPz88f3E/Cj8/Pz82fz8/MnMgQz8/PUEAf28/Cz8/Pz81fz8/M3M/Pz8if3E/DD8/Pz82fQBAPz8ycz8/PyN/cT8LPz8/PzV+"
"Pz80cz8/PyN/cT8LPz8/B0A/LH8/PzRyPz8/JH9xPwo/Pz8HQT8rf0A/PzNyPz8/JX9vPws/Pz8/NH8AQD8/NHE/Pz8lf28/Cz8/Pz80fz8/NnA/Pz8mf3A/"
"Cj8/Pz80f0A/PzZvPz8/J39vPwo/Pz8/M39BPz83bj8/Pyd/bz8KPz8/PzN/Pz86bD8/Pyl/bj8KPz8/PzN+Pz88aT8/Pyt/bj8KPz8/PzR8Pz89aD8/Pyx/"
"bT8LPz8/PzNDgXY/Pz5oPz8/LX9sPws/Pz8/M0SBdT8/P2Y/Pz8uf2w/Cz8/Pz8zRIB2Pz8/AGQ/Pz8vf2w/Cz8/Pz8zQ4F1Pz8/AWQ/Pz8vf2w/Cz8/Pz8z"
"Q4F0Pz8/A2I/Pz8xf2s/Cz8/Pz8zRIBzPz8/BGA/Pz80ZgV8Pww/Pz8/M3c/Pz8HXj8/PzVjCkAAdz8NPz8/PzN3Pz8/Bl0/Pz82XRV1Pw0/Pz8/M3Y/Pz8G"
"Xj8/PzdZGXM/Dj8/Pz8ydz8/PwdcPz8/N1kbcT8PPz8/Px5AE3U/Pz8IWj8/PzhZHW8/ED8/Pz8ydT8/PwpUAUA/Pz86WB9FAGc/ED8/Pz8ydD8/PwtJBkE/"
"Pz8/TCtDAWc8QRI/Pz8/MmgBSD8/Pw5EPz8/Pw1KK0ICZzxBEj8/Pz8xagFEPz8/Pz8/PyVGL0EBQgBjPkMPPz8/PzBsPz8/Pz8/Pz8mQQFjPkQOPz8/PzBr"
"Pz8/Pz8/Pz8mZz8AQw4/Pz8/L20/Pz8/Pz8/PyVEAl8/AUIAQQs/Pz8/L24/Pz8/Pz8/Py1dPwJDDT8/Pz8ubz8/Pz8/Pz8/LV0/BEQKPz8/Py1wPz8/Pz8/"
"Pz8tXT8ERAo/Pz8/LW8/Pz8/Pz8/Py5dPwREBEEDPz8/Py1uPz8/Pz8/Pz8wWz8GRQBDAz8/Pz8ubT8/Pz8/Pz8/MkwART8LSwM/Pz8/LWw/Pz8/Pz8/PzZA"
"AEcARD8NSwM/Pz8/Lmk/Pz8/Pz8/Pz1CA0I/DUsEPz8/Py5fAEA/Pz8/Pz8/Pz8OQD8MTAQ/Pz8/LmA/Pz8/Pz8/Pz8IQAlAPwhJBz8/Pz8tYT8/Pz8/Pz8/"
"PwhBCEE/CUcHPz8/Py1gPz8/Pz8/Pz8/CUALQD8KRQc/Pz8/LUWAWT8/Pz8/Pz8/Pw1ABUI/AkEBQAJECD8/Pz8sRoFYPz8/Pz8/Pz8/C0QARD8CRABAAEQJ"
"Pz8/PyxGgVACQj8/Pz8/Pz8/Pw1KPwJLCj8/Pz8sRYJRPz8/Pz8/Pz8/E0k/AEgBQQs/Pz8/LEWBUgBBPz8/Pz8/Pz8/EUg/AEgPPz8/PytFgVc/Pz8/Pz8/"
"Pz8QSD9IED8/Pz8rQgBXAEI/Pz8/Pz8/Pz8QSD5IET8/Pz8rXT8/Pz8/Pz8/PxJEAUA+QYBFEj8/Pz8qQwBXPz8/Pz8/Pz8/FUMAQD1AgUCARBMHQj8/Pz8f"
"QABZPz8/Pz8/Pz8/GUA9QoFHEghAAEA/Pz8/IFk/Pz8/Pz8/Pz8/FksVCUA/Pz8/H0IAQAFUPz8/Pz8/Pz8/PxVAgUcXPz8/PylAAEECVD8/Pz8/Pz8/Pz8U"
"Sxg/Pz8/LFg/Pz8/Pz8/Pz8/FUoYPz8/PypVPz8/Pz8/Pz8/PxdAAEsYPz8/PylAAVM/Pz8/Pz8/Pz8/GUoZPz8/PyhWPz8/Pz8RQT8/Pz8/BUoaPz8/PydE"
"g08/Pz8/PxFAPz8/Pz8IRRw/Pz8/J0EAQYJUPz8/PyRBPz8/Pz8vQiA/Pz8/K0CCVT8/Pz8/Pz8/Pz8VQSE/Pz8/KESBVD8/Pz8/Pz8/Pz86Pz8/PytYPz8/"
"Pz8/Pz8/Pzo/Pz8/KEABQINSPz8/Pz8/Pz8/Pzs/Pz8/J0ADg1E/Pz8/Pz9BPz8/Pzo/Pz8/J0EAQACDTz8/Pz8/PwFAgABCPz8/PzY/Pz8/KUEAg04/Pz8/"
"Pz8CgECBQT8/Pz82Pz8/PyhCAIJPPz8/Pz8/AoNAPz8/Pzc/Pz8/KEOCTj8/Pz8/Pz8/Pz8/AD8/Pz8qQYJMPz8/Pz8/Pz8/PxpAJj8/Pz8oRIJKPz8/Pz8/"
"Pz8/PxpBJj8/Pz8pQABBgUsXQQFBPz8/Pz8/Pz8/PyU/Pz8/KEACQYBLFkABQABDPz8/Pz8/Pz8/PyM/Pz8/KUEBThRDAEEAQT8/Pz8/Pz8/Pz8jPz8/PylT"
"E0MAQD8/Pz8/Pz8/Pz8nPz8/PypAAEkDQT8/Pz8/Pz8/Pz8iQR0/Pz8/KkIATj8/Pz8/PxFBPz8/Py0/Pz8/LEACTT8/Pz8/PxBCPz8/Pyw/Pz8/LEOAAEIA"
"SD8/Pz8/Pz8/Pz8/Pz8/Py5BgUABSj8RQIM/Pz8/Pz8/Pz8nPz8/PzWAQIFIPxBAg0A/Pz8/Pz8/PylAOj8/Pz8yQACGTj8LgkA/Pz8/Pz8/PydBOj8/Pz8z"
"QwBAAIAHRD8PgD8/Pz8/Pz8/PyU/Pz8/OEQAQQBAPz8/Pz8/Pz8/Pzw/Pz8/PEEAQD8/Pz8/Pz8/Pz8+Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/"
"Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/PzNB"
"Pz8/Pz8/Pz8/CT8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/"
"Pz8/Pz88gj8/Pz8/Pz8/Pz8/Pz8/PyGCAIA/Pz8/Pz8/Pz8/GD8/Pz8/IYEAgT8/Pz8/Pz8/Pz8YPz8/Pz8/Pz8/Pz8/Pz8/Pz8/Pz8/F4Q/Pz8/Pz8/Pz8/"
"Ij8/Pz8/EYIAgACBPz8/Pz8/Pz8/PyU/Pz8/Pw2AAoAAgT8/Pz8/Pz8/Pz8pPz8/Pz8MgQOAB4IBgj8/Pz8/Pz8/Pz8bPz8/Pz8XhwGBPz8/Pz8/Pz8/Pxs/"
"Pz8/Pw+AAIcAgD8/Pz8/Pz8/Pz8jPz8/Pz8KgwKMPz8/Pz8/Pz8/PyA/Pz8/PwiDAogAgQGAPz8/Pz8/Pz8/PyA/Pz8/PwiAAYc/Pz8/Pz8/Pz8/Kz8/Pz8/"
"CIc/Pz8/Pz8/DIAEgT8/Pxk/Pz8/PwOBAYg/Pz8/Pz80gRSDA4E/Pz8YPz8/Pz8BggCNPz8/Pz6LPyaBCYELiBGJNYA/PwM/Pz8/PwCBAI8/Pz8/OpI/LoID"
"gQGSCosdggmMAIg/BIEwPz8/Pz2AAIAAiACCPz8/PzmBApQ/DYAAgwKAAIAClwGaBI4UigagAIA6gi4/Pz8/O4IBiT8/Pz8+ggGWPwmBAIAAv5MAhgCEAL+D"
"M4AuPz8/PzqDAIc/Pz8/OoMCoz6/v643gSk/Pz8/OoMBhD8/Pz84v4ECgR+/v7oygCo/Pz8/P4c/Pz8/ML+NGL+/v4E/HT8/Pz8/AIYBgj8/Pz8nv5IWv7+/"
"jgaBPwg/Pz8/M4QGiwWBPz8/PweFDr+VFb+/v5w/BT8/Pz8xhgaMAIE/Pz8/C4YNv5UTv7+/owCBPT8/Pz8vgQCHAJEAgT8/Pz8Lhgu/lRC/v7+vOD8/Pz8n"
"hAKCAIcAkgCBPz8/GIMsjwC/lgq/v7+3Nz8/Pz8nhAiFAJIAgT8/IoIIggWCC4EGgwGBA4ADggWBCYMHv6sJgQC/v7+7A4AwPz8/PymEA4EAnj8/F4IFggmA"
"AoIAkgOUBIMCggKDBL+yBYEAv7+/vACMJj8/Pz8liAWIAJI/Pw+BBIcDhQm/gwK/uAW/v7+/kiE/Pz8/JYEFjwCUPz8IgQKEAYsBgAOBAr+/v4IGv7+/v5Ue"
"Pz8/PyiUAZI/Pwi/v7+lB7+/v7+bGT8/PxyTN4cBigGSPz8HgAG/v7+iBL+/v7+fGT8/PxuUOoEBjQKSPz8GgQG/v7+gAb+/v7+iGj8/PxmCB4oAggaCA4Iq"
"iwOTPzyBA4EBv7+/pAC/v7+/oxo/Pz8TgQKQCYEEggCGE4MIhwyZPzy/v7+rAb+/v7+iGz8/FIU5gQKgAo8JhwSAAIcApT86v7+/v7+/v7+NAIAAgRs/PxSI"
"AogAgiy5AZMBpj8vgQq/v7+/v7+/v4MAhQWBGz8/F4cAjAODAoQcv7c/LYQKv7+/v7+/v7+GJz8/BYUGgwSDAYUEhACKAoUXv7Q/L4EHv7+/v7+/v7+IKD87"
"iweDAqUChhm/rz86v7+/v7+/v7+EAoIoPzG/mAiKAr+qAIE/Or+/v7+/v7+/gzA/H4EEhAG/v7+ePze/v7+/v7+/v4gAgC8/Ir+/v6Q/Mb+/v7+/v7+/kzE/"
"F7+/v6w/Kr+/v7+/v7+/njA/FYQAgAG/v7+bPy6/v7+/v7+/v6UvPxGABoIBgAC/v7+DB4s/L7+/v7+/v7+/pTA8jgSBAIEAgAGCAIAAv7+/iD82v7+/v7+/"
"v7+wB4IjPJcAgAG/v7+XPyy/v7+/v7+/v7MFiR08v7+/sj8HiRe/v7+/v7+/v7kBgAGDIj6/v7+jBYQRgi+QFb+/v7+/v7+/v4IiLoIPv7+/kQCOFYgskxO/"
"v7+/v7+/v7+DIyuJD7+/v5EBhhOJMJQSgQC/v7+/v7+/v7EAgy0rjRC/v7+OAIwKiACELJYQhgG/v7+/v7+/v6k1LowIgAu/v7+VCoYCgQGEDIIYlhyAAYIA"
"v7+/v7+/v7+eNjWFB4YIv7+/khmECYcPnR6GDr+/v7+/v7+/jTY/Er+/v5UYlQ2eHr+/v7+/v7+/pDY/E7+/v5UBgQKHDI8OjyS/v7+/v7+/v681PwG/v7+8"
"D4UPgCS/v7+/v7+/v741LIoIv7+/v405v7+/v7+/v7+/gDU2gAKCCb+/v7+HJYAOv7+/v7+/v7+/iS88gga/v7+9B4ADgRGXBr+/v7+/v7+/v4wtPwq/v7+/"
"iAu/v7+/v7+/v7+1KQ+JE4QSv7+/v4kAgAi/v7+/v7+/v7+/gCMXkgKGCb+/v7+SB7+/v7+/v7+/v7+FHx2/v7+/v7+/v7+/v7+/v7+LFSC/v7+/v7+/v7+/"
"v7+/v7+TCr+/v7+/v7+/v7+/v7+/v7+/v7+/v7+/v7+/v7+/v7+/v7+/v7+/v7+/v7+/v7+/v7+/v7+/v7+/v7+/v7+/v7+/v7+/v7+/v7+/v7+/v7+/v7+/"
"v7+/v7+/v7+/v7+/v7+/v7+/v7+/v7+/v7+/v7+/v7+/v7+/v7+/v7+/v7+/v7+/v7+/v7+/v7+/v7+/v7+/v7+/v7+/v7+/v7+/v7+/v7+/v7+/v7+/v7+/"
"v7+/v7+/v7+/v7+/v7+/v7+/v7+/v7+/v7+/v7+/v7+/v7+/v7+/v7+/v7+/v7+/v7+/v7+/v7+/v7+/v7+/v7+/v7+/v7+/v7+/v7+/v7+/v7+/v7+/v7+/"
"v7+/v7+/v7+/";

/* =====================================================================
 *  SURFACES: one equirectangular map per body (lon -180..180 left to right,
 *  lat +90..-90 top to bottom), RGB plus a spare byte (Earth: ocean glint).
 * ===================================================================== */
typedef struct{int w,h;uint32_t*px;}Map;
static Map MAP[NB];
#define PACK(r,g,b) ((uint32_t)(((int)(r))<<16|((int)(g))<<8|((int)(b))))
typedef struct{int w,h;float*c;uint8_t*a;}FMap; /* float working copy */
static void fmPut(FMap*m,int x,int y,double r,double g,double b){float*p=m->c+3*((size_t)y*m->w+x);p[0]=(float)r;p[1]=(float)g;p[2]=(float)b;}
static void texDir(const FMap*m,int x,int y,double*p,double*lat,double*lon){
  *lon=((x+0.5)/m->w)*TAU-M_PI;*lat=M_PI/2-((y+0.5)/m->h)*M_PI;
  p[0]=cos(*lat)*cos(*lon);p[1]=cos(*lat)*sin(*lon);p[2]=sin(*lat);}
/* stamp a crater: bowl darkened, rim and ejecta brightened, optional rays */
static void crater(FMap*m,double clat,double clon,double r,double dark,double rays,int seed){
  const double c[3]={cos(clat)*cos(clon),cos(clat)*sin(clon),sin(clat)},ext=r*(rays>0?6:2.3);
  int y0=(int)floor((M_PI/2-(clat+ext))/M_PI*m->h),y1=(int)ceil((M_PI/2-(clat-ext))/M_PI*m->h);y0=clampi(y0,0,m->h-1);y1=clampi(y1,0,m->h-1);
  const double cl=cos(clat),wlon=(fabs(clat)+ext>=M_PI/2-0.02||cl<1e-3)?M_PI:mind(M_PI,ext/maxd(0.05,cos(fabs(clat)+ext)));
  int x0=(int)floor((clon-wlon+M_PI)/TAU*m->w),x1=(int)ceil((clon+wlon+M_PI)/TAU*m->w);if(x1-x0>=m->w){x0=0;x1=m->w-1;}
  for(int y=y0;y<=y1;y++)for(int xx=x0;xx<=x1;xx++){const int x=((xx%m->w)+m->w)%m->w;double p[3],la,lo;texDir(m,x,y,p,&la,&lo);
    const double d=acos(clampd(dot3(p,c),-1,1))/r;if(d>ext/r)continue;
    double k=1;
    if(d<0.9)k=1-dark*(1-0.5*d*d);else if(d<1.15)k=1+0.18*dark*(1-fabs(d-1.02)/0.13);else if(d<2.3)k=1+0.07*dark*(2.3-d)/1.15;
    if(rays>0&&d>1){double q[3];cross3(c,p,q);const double az=atan2(dot3(q,(double[3]){0,0,1}),dot3(q,(double[3]){-sin(clon),cos(clon),0}));
      const double ray=pow(fabs(sin(az*7+seed)*sin(az*11.3+seed*2)),6);k+=rays*ray*clampd(1-(d-1)/5,0,1);}
    float*px=m->c+3*((size_t)y*m->w+x);px[0]*=(float)k;px[1]*=(float)k;px[2]*=(float)k;}
}
static void craters(FMap*m,int n,double rmin,double rmax,double dark,int seed){
  uint64_t keep=rndState;rndState=0x1234567ull*(uint64_t)(seed+1)|1;
  for(int i=0;i<n;i++){const double z=rnd(-1,1),lo=rnd(-M_PI,M_PI),r=rmin*pow(rmax/rmin,pow(frand(),2.2));crater(m,asin(z),lo,r,dark*rnd(0.6,1.1),0,i);}
  rndState=keep;}
static void earthClasses(uint8_t*cls){ /* 1024x512 */
  static const char*al="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";int map[256];for(int i=0;i<256;i++)map[i]=0;for(int i=0;i<64;i++)map[(unsigned char)al[i]]=i;
  const size_t n=strlen(EARTH_RLE);size_t o=0;const size_t total=1024*512;
  for(size_t i=0;i+3<n&&o<total;i+=4){uint32_t v=0;int pad=0;for(int j=0;j<4;j++){char ch=EARTH_RLE[i+j];if(ch=='=')pad++;v=v<<6|(uint32_t)map[(unsigned char)ch];}
    for(int b=0;b<3-pad;b++){const int byte=(v>>(16-8*b))&255,cl=byte>>6,len=(byte&63)+1;for(int k=0;k<len&&o<total;k++)cls[o++]=(uint8_t)cl;}}
}
/* Jupiter and Saturn: colour of a latitude band (planetocentric degrees) */
static void jupBand(double lat,double*c){
  static const double B[][4]={ /* lat from, r,g,b — sorted north to south */
    {90,150,146,140},{58,176,166,152},{48,200,184,160},{40,222,210,188},{31,184,152,120},{24,232,222,202},{18,176,136,104},{7,234,224,206},
    {-7,172,132,100},{-20,232,220,198},{-26,188,156,124},{-33,226,214,192},{-41,198,182,156},{-52,180,168,150},{-62,150,146,140},{-91,150,146,140}};
  for(int i=0;i<15;i++)if(lat<=B[i][0]&&lat>B[i+1][0]){const double t=smooth(B[i][0],B[i][0]-2.5,lat);
    for(int k=0;k<3;k++)c[k]=i>0?lerp(B[i-1][k+1],B[i][k+1],t):B[i][k+1];return;}
  c[0]=150;c[1]=146;c[2]=140;}
static void satBand(double lat,double*c){
  static const double B[][4]={{90,120,140,160},{76,170,170,160},{64,206,190,150},{50,224,206,164},{38,212,186,140},{28,232,212,168},{18,216,190,140},{8,238,220,174},
    {-8,236,214,166},{-18,214,188,138},{-28,230,210,166},{-40,214,190,146},{-55,206,190,154},{-70,178,170,150},{-91,170,160,140}};
  for(int i=0;i<14;i++)if(lat<=B[i][0]&&lat>B[i+1][0]){const double t=smooth(B[i][0],B[i][0]-3,lat);
    for(int k=0;k<3;k++)c[k]=i>0?lerp(B[i-1][k+1],B[i][k+1],t):B[i][k+1];return;}
  c[0]=170;c[1]=160;c[2]=140;}
static void genMap(int b){
  const int big=(b==EARTH||b==JUPITER||b==SATURN||b==MOON||b==MARS);
  FMap m={big?1024:512,big?512:256,NULL,NULL};m.c=malloc(sizeof(float)*3*m.w*m.h);m.a=calloc((size_t)m.w*m.h,1);
  uint8_t*cls=NULL;if(b==EARTH){cls=malloc(1024*512);earthClasses(cls);}
  for(int y=0;y<m.h;y++)for(int x=0;x<m.w;x++){double p[3],lat,lon,c[3]={128,128,128};texDir(&m,x,y,p,&lat,&lon);const double LD=lat/DEG,LO=lon/DEG;
    switch(b){
    case SUN:{const double g=fbm3(p[0]*60,p[1]*60,p[2]*60,3,11),f=fbm3(p[0]*7,p[1]*7,p[2]*7,4,12);double k=0.86+0.16*g+0.1*smooth(0.6,0.75,f);
      const double sp=fbm3(p[0]*9,p[1]*9,p[2]*9,4,13);if(fabs(LD)>6&&fabs(LD)<32&&sp>0.72)k*=sp>0.75?0.3:0.62;
      set3(c,255*k,228*k,172*k);break;}
    case MERCURY:{const double n=fbm3(p[0]*3,p[1]*3,p[2]*3,6,21);const double k=0.7+0.6*n;set3(c,150*k,143*k,135*k);break;}
    case VENUS:{const double n=fbm3(p[0]*2+lat*5,p[1]*2,p[2]*2+lat*9,5,31),v=fbm3(p[0]*1.2,p[1]*1.2,p[2]*1.2,3,32);const double k=0.84+0.22*n;
      set3(c,236*k,(214+12*v)*k,(160+20*v)*k);break;}
    case EARTH:{const int cx=(int)((x+0.5)*1024/m.w),cy=(int)((y+0.5)*512/m.h),cl=cls[cy*1024+cx];
      const double n=fbm3(p[0]*5,p[1]*5,p[2]*5,6,41),al=fabs(LD);
      if(cl==0){const double d=fbm3(p[0]*3,p[1]*3,p[2]*3,4,42);set3(c,10+8*d,32+20*d,82+30*d);m.a[(size_t)y*m.w+x]=255;}
      else if(cl==2){set3(c,236,240,246);}
      else{ /* biomes from latitude plus noise: wet tropics, desert belts near 25 deg, temperate, boreal, tundra */
        const double dry=clampd(1-fabs(al-24)/14,0,1)*1.1+(n-0.5)*1.2,cold=smooth(50,72,al+(n-0.5)*14);
        double g[3]={56,92,38};if(al<14){set3(g,34,78,30);}
        const double dk=smooth(0.45,0.85,dry);for(int k=0;k<3;k++)c[k]=lerp(g[k],(double[]){196,168,118}[k],dk);
        for(int k=0;k<3;k++)c[k]=lerp(c[k],(double[]){92,96,70}[k],cold*0.8);
        if(al>66)for(int k=0;k<3;k++)c[k]=lerp(c[k],(double[]){150,140,128}[k],smooth(66,76,al));
        const double t=0.85+0.3*n;for(int k=0;k<3;k++)c[k]*=t;}
      /* clouds: storm belts, the ITCZ, quieter subtropics */
      const double cn=fbm3(p[0]*3.2+fbm3(p[0]*1.3,p[1]*1.3,p[2]*1.3,2,44)*1.5,p[1]*3.2,p[2]*5,6,43);
      const double cover=0.54-0.07*clampd(1-fabs(al-52)/18,0,1)-0.05*clampd(1-al/8,0,1)+0.05*clampd(1-fabs(al-24)/10,0,1);
      const double ca=smooth(cover,cover+0.16,cn+0.08*(fbm3(p[0]*24,p[1]*24,p[2]*24,3,45)-0.5));for(int k=0;k<3;k++)c[k]=lerp(c[k],248,ca*0.95);
      m.a[(size_t)y*m.w+x]=(uint8_t)(m.a[(size_t)y*m.w+x]*(1-ca));break;}
    case MOON:{const double n=fbm3(p[0]*4,p[1]*4,p[2]*4,6,51),mr=fbm3(p[0]*1.5,p[1]*1.5,p[2]*1.5,5,52)+0.12*p[0]-0.05*fabs(p[2]);
      const double mare=smooth(0.53,0.57,mr);const double k=0.82+0.35*n;set3(c,lerp(168,96,mare)*k,lerp(164,94,mare)*k,lerp(158,92,mare)*k);break;}
    case MARS:{const double n=fbm3(p[0]*3,p[1]*3,p[2]*3,6,61),dk=smooth(0.5,0.62,fbm3(p[0]*1.6,p[1]*1.6,p[2]*1.6,5,62)+0.08*smooth(0.1,-0.3,p[2])-0.06*smooth(0.2,0.5,p[2]));
      const double k=0.85+0.3*n;set3(c,lerp(196,112,dk)*k,lerp(112,72,dk)*k,lerp(70,52,dk)*k);
      if(LD>-15&&LD<-1&&LO>-95&&LO<-40){const double v=fabs(LD+7+2*sin(LO*0.09)+3*(n-0.5)),w=0.9*smooth(-95,-80,LO)*smooth(-40,-50,LO);
        if(v<w)for(int i=0;i<3;i++)c[i]*=0.72+0.28*v/w;} /* Valles Marineris */
      if(LD>12&&LD<26&&LO>-140&&LO<-125){const double r=hyp2(LD-18.6,(LO+133.8)*cos(lat));if(r<4)for(int i=0;i<3;i++)c[i]*=0.8+0.25*fabs(r-2)/2;} /* Olympus Mons */
      if(fabs(LD)>(LD>0?80:83)-12*(n-0.5))set3(c,240,236,230);break;}
    case CERES:{const double n=fbm3(p[0]*4,p[1]*4,p[2]*4,5,71),k=0.8+0.35*n;set3(c,102*k,100*k,96*k);
      const double occ=hyp2(LD-19.8,(LO+120.7)*cos(lat));if(occ<0.9)set3(c,250,248,240);else if(occ<2.2)for(int i=0;i<3;i++)c[i]*=1.15;break;}
    case JUPITER:{const double tw=fbm3(p[0]*5,p[1]*5,p[2]*5,5,81)-0.5,tf=fbm3(p[0]*16,p[1]*16,p[2]*16,4,83)-0.5,
        la=LD+tw*7+tf*2.2,st=fbm3(p[0]*2,p[1]*2,la*0.9,4,82),sub=vnoise3(la*0.8,0.5,0.5,84);
      jupBand(la,c);const double k=(0.9+0.16*st)*(0.93+0.12*sub);for(int i=0;i<3;i++)c[i]*=k;
      if(fabs(la+41)<2.5&&vnoise3(LO*0.15,0.5,0.5,85)>0.62)for(int i=0;i<3;i++)c[i]=lerp(c[i],240,0.7); /* white ovals */
      double dl=LO+65;if(dl>180)dl-=360;if(dl<-180)dl+=360;
      const double e=hyp2(dl/11.0,(LD+22.5)/5.2);if(e<1.15){const double t=smooth(1.15,0.75,e);c[0]=lerp(c[0],206-30*(1-e),t);c[1]=lerp(c[1],110,t);c[2]=lerp(c[2],80,t);}
      break;}
    case IO:{const double n=fbm3(p[0]*4,p[1]*4,p[2]*4,6,91),s=fbm3(p[0]*2,p[1]*2,p[2]*2,4,92);set3(c,228,206,104);
      {const double o=smooth(0.55,0.63,s),w=smooth(0.43,0.37,s);for(int i=0;i<3;i++)c[i]=lerp(lerp(c[i],(double[]){214,150,70}[i],o),(double[]){236,232,196}[i],w);}
      for(int i=0;i<3;i++)c[i]*=0.85+0.3*n;
      if(fabs(LD)>60)for(int i=0;i<3;i++)c[i]=lerp(c[i],(double[]){150,120,90}[i],smooth(60,75,fabs(LD)));break;}
    case EUROPA:{const double n=fbm3(p[0]*3,p[1]*3,p[2]*3,5,101);set3(c,222,208,186);for(int i=0;i<3;i++)c[i]*=0.9+0.15*n;
      for(int q=0;q<3;q++){const double f=3+q*3.7,r=fabs(fbm3(p[0]*f,p[1]*f,p[2]*f,4,102+q)-0.5);if(r<0.012/(1+q*0.3)){c[0]=lerp(c[0],150,0.75);c[1]=lerp(c[1],96,0.75);c[2]=lerp(c[2],64,0.75);}}
      const double ch=fbm3(p[0]*5,p[1]*5,p[2]*5,4,105);if(ch>0.64&&fabs(LD)<40){c[0]*=0.78;c[1]*=0.7;c[2]*=0.64;}break;}
    case GANYMEDE:{const double n=fbm3(p[0]*2.2,p[1]*2.2,p[2]*2.2,5,111),g=fbm3(p[0]*20,p[1]*20,p[2]*20,3,112);
      const double t=smooth(0.48,0.53,n);set3(c,lerp(112,176,t),lerp(102,166,t),lerp(92,150,t));for(int i=0;i<3;i++)c[i]*=0.88+0.22*g;
      if(fabs(LD)>55)for(int i=0;i<3;i++)c[i]=lerp(c[i],210,0.5*smooth(55,70,fabs(LD)));break;}
    case CALLISTO:{const double n=fbm3(p[0]*3,p[1]*3,p[2]*3,5,121);const double k=0.8+0.35*n;set3(c,88*k,78*k,64*k);break;}
    case SATURN:{const double tw=fbm3(p[0]*4,p[1]*4,p[2]*4,4,131),st=fbm3(p[0]*2,p[1]*2,lat*60,4,132);
      satBand(LD+(tw-0.5)*2,c);const double k=0.94+0.1*st;for(int i=0;i<3;i++)c[i]*=k;break;}
    }
    fmPut(&m,x,y,c[0],c[1],c[2]);
  }
  switch(b){ /* impacts */
    case MERCURY:craters(&m,1200,0.003,0.15,0.16,1);crater(&m,30.5*DEG,-170.2*DEG,0.27,0.25,0,0);crater(&m,-11*DEG,-30*DEG,0.012,0.5,0.6,3);break;
    case MOON:craters(&m,1600,0.002,0.12,0.12,2);crater(&m,-43.3*DEG,-11.4*DEG,0.025,0.4,0.9,5);crater(&m,9.6*DEG,-20.1*DEG,0.017,0.4,0.6,7);break; /* Tycho, Copernicus */
    case MARS:craters(&m,500,0.003,0.1,0.12,3);break;
    case CERES:craters(&m,800,0.008,0.2,0.2,4);break;
    case GANYMEDE:craters(&m,400,0.004,0.08,-0.25,5);break; /* bright young craters */
    case CALLISTO:craters(&m,1500,0.003,0.06,-0.45,6);crater(&m,14.7*DEG,-56*DEG,0.18,-0.25,0,0);break;
    case EUROPA:craters(&m,20,0.005,0.02,0.2,7);break;
    case IO:craters(&m,120,0.004,0.02,0.6,8);crater(&m,-18.7*DEG,-104.4*DEG,0.03,0.3,0,0);break; /* paterae, Pele */
  }
  Map*o=&MAP[b];o->w=m.w;o->h=m.h;o->px=malloc(sizeof(uint32_t)*m.w*m.h);
  for(size_t i=0;i<(size_t)m.w*m.h;i++){const float*c=m.c+3*i;o->px[i]=(uint32_t)m.a[i]<<24|PACK(clampd(c[0],0,255),clampd(c[1],0,255),clampd(c[2],0,255));}
  free(m.c);free(m.a);free(cls);
}
static void*genMapThread(void*p){int*q=p;for(int b=q[0];b<NB;b+=q[1])if(BD[b].Req>0)genMap(b);return NULL;}
static void genMaps(void){
  long n=sysconf(_SC_NPROCESSORS_ONLN);int nt=(int)clampd(n>0?(double)n:1,1,16);pthread_t th[16];int arg[16][2];
  for(int i=0;i<nt;i++){arg[i][0]=i;arg[i][1]=nt;pthread_create(&th[i],NULL,genMapThread,arg[i]);}
  for(int i=0;i<nt;i++)pthread_join(th[i],NULL);
}
/* bilinear lookup; spec (0..1) gets the spare byte */
static void mapSample(int b,double lat,double lon,double*c,double*spec){
  const Map*m=&MAP[b];double u=(lon+M_PI)/TAU*m->w-0.5,v=(M_PI/2-lat)/M_PI*m->h-0.5;
  int x0=(int)floor(u),y0=(int)floor(v);const double fx=u-x0,fy=v-y0;
  int y1=y0+1;if(y0<0)y0=0;if(y1>m->h-1)y1=m->h-1;if(y0>m->h-1)y0=m->h-1;
  const int xa=((x0%m->w)+m->w)%m->w,xb=(xa+1)%m->w;
  const uint32_t p00=m->px[y0*m->w+xa],p01=m->px[y0*m->w+xb],p10=m->px[y1*m->w+xa],p11=m->px[y1*m->w+xb];
  for(int k=0;k<4;k++){const int sh=k==3?24:16-8*k;
    const double a=(p00>>sh)&255,bb=(p01>>sh)&255,cc=(p10>>sh)&255,d=(p11>>sh)&255,val=lerp(lerp(a,bb,fx),lerp(cc,d,fx),fy);
    if(k<3)c[k]=val;else if(spec)*spec=val/255;}
}

/* Saturn's rings: optical depth and colour by radius (km from Saturn's centre) */
#define RING_IN 66900.0
#define RING_OUT 140300.0
#define NRING 2048
static float ringA[NRING],ringC[NRING][3];
static void genRings(void){
  for(int i=0;i<NRING;i++){const double r=RING_IN+(i+0.5)/NRING*(RING_OUT-RING_IN),wv=0.8+0.4*vnoise3(r/180,0.5,0.5,141)*0.6+0.25*vnoise3(r/37,1.5,0.5,142);
    double a=0,c[3]={200,186,160};
    if(r<74510)a=0.03;                                   /* D */
    else if(r<74658)a=0;
    else if(r<92000){a=0.12+0.06*(r-74658)/17342;set3(c,150,138,120);} /* C */
    else if(r<117580){a=0.75+0.2*smooth(92000,100000,r);set3(c,218,198,162);} /* B */
    else if(r<122170){a=0.07;set3(c,140,130,118);}       /* Cassini Division */
    else if(r<136775){a=0.55;set3(c,200,186,158);        /* A */
      if(r>133423&&r<133745)a=0.0;                       /* Encke gap */
      if(r>136485&&r<136527)a=0.0;}                      /* Keeler gap */
    else if(r>140130&&r<140230){a=0.35;set3(c,210,200,180);} /* F */
    ringA[i]=(float)clampd(a*wv,0,0.97);for(int k=0;k<3;k++)ringC[i][k]=(float)c[k];}
}
static double ringAt(double r,double*c){
  if(r<RING_IN||r>=RING_OUT)return 0;const int i=(int)((r-RING_IN)/(RING_OUT-RING_IN)*NRING);
  for(int k=0;k<3;k++)c[k]=ringC[i][k];return ringA[i];}

/* =====================================================================
 *  THIS FRAME: where everything is, relative to the camera
 * ===================================================================== */
static double simT=0;                 /* seconds since the epoch, TDB */
static mpf_t BP[NB][3],CP[3];         /* body centres and the camera, barycentric km */
static double REL[NB][3];             /* body centre minus camera, km (exact from the mpf difference) */
static double BVEL[NB][3];            /* body velocity, km/s */
static double BX[NB][3],BY[NB][3],BZ[NB][3]; /* body axes: prime meridian, 90 deg east, spin axis */
static int camFrame=EARTH;            /* the camera rides along with this body */
static double camOff[3]={0,0,0};      /* camera minus camFrame's centre, km */
static double CR[3]={1,0,0},CU[3]={0,0,1},CF[3]={0,1,0}; /* camera right, up, forward (ecliptic J2000) */
static double ATM[NB][4];             /* atmosphere: thickness/R, colour */
static double AVGC[NB][3];            /* mean surface colour, for distant dots */
static int shown(int b){return BD[b].Req>0;}
static int famOf(int b){return b==SUN?-1:BD[b].parent==SUN?b:BD[b].parent;}
static double meanR(int b){return (2*BD[b].Req+BD[b].Rpol)/3;}
static double daysJ2000(double t){return EPOCH_JD-2451545.0+t/86400;}
static void bodyAxes(int b,double days){
  const double e=23.4392911*DEG,a=BD[b].ra*DEG,qe[3]={-sin(a),cos(a),0};
  double q[3]={qe[0],qe[1]*cos(e)+qe[2]*sin(e),-qe[1]*sin(e)+qe[2]*cos(e)},pq[3];
  const double*P=POLE[b],W=fmod(BD[b].W0+BD[b].Wd*days,360)*DEG;cross3(P,q,pq);
  for(int k=0;k<3;k++)BX[b][k]=q[k]*cos(W)+pq[k]*sin(W);
  cross3(P,BX[b],BY[b]);memcpy(BZ[b],P,sizeof(double)*3);
}
static void worldAt(double t){
  /* cubic Hermite between the two integrator states around t: ~cm level for Io */
  const double s=(t-stepN*STEP)/STEP,s2=s*s,s3=s2*s,h10=s3-2*s2+s,h01=-2*s3+3*s2,h11=s3-s2,d10=3*s2-4*s+1,d01=-6*s2+6*s,d11=3*s2-2*s;
  for(int i=0;i<NB;i++)for(int k=0;k<3;k++){
    const double dx=mpDiff(S1.x[i][k],S0.x[i][k]),v0=mpf_get_d(S0.v[i][k]),v1=mpf_get_d(S1.v[i][k]);
    mpf_set_d(mtA,h10*STEP*v0+h01*dx+h11*STEP*v1);mpf_add(BP[i][k],S0.x[i][k],mtA);
    BVEL[i][k]=(d10*STEP*v0+d01*dx+d11*STEP*v1)/STEP;}
  const double d=daysJ2000(t);for(int b=0;b<NB;b++)if(shown(b))bodyAxes(b,d);
}
static void placeCamera(void){
  for(int k=0;k<3;k++){mpf_set_d(mtB,camOff[k]);mpf_add(CP[k],BP[camFrame][k],mtB);}
  for(int i=0;i<NB;i++)for(int k=0;k<3;k++)REL[i][k]=mpDiff(BP[i][k],CP[k]);
}
/* body-frame <-> world */
static void toBody(int b,const double*w,double*o){o[0]=dot3(w,BX[b]);o[1]=dot3(w,BY[b]);o[2]=dot3(w,BZ[b]);}
static void toWorld(int b,const double*p,double*o){for(int k=0;k<3;k++)o[k]=p[0]*BX[b][k]+p[1]*BY[b][k]+p[2]*BZ[b][k];}

/* how much of the Sun's disc a point (camera-relative) sees, with every body of family fam
   (or all of them, fam==-2) able to cover it: soft-edged eclipses and penumbras */
static double sunVisible(const double*P,int self,int fam){
  double s[3];sub3(REL[SUN],P,s);const double ds=len3(s);if(ds<=BD[SUN].Req)return 1;
  const double as=asin(BD[SUN].Req/ds);double vis=1;
  for(int o=1;o<NB;o++){if(!shown(o)||o==self)continue;if(fam!=-2&&famOf(o)!=fam)continue;
    double q[3];sub3(REL[o],P,q);const double dq=len3(q),R=meanR(o);if(dq>ds||dq<=R)continue;
    const double ao=asin(R/dq),sep=angle3(s,q);if(sep>=as+ao)continue;
    const double full=ao>=as?0:1-(ao*ao)/(as*as),lo=fabs(ao-as);
    vis*=sep<=lo?full:full+(1-full)*smooth(0,1,(sep-lo)/(as+ao-lo));}
  return vis;
}

/* =====================================================================
 *  SHADING (shared by both renderers)
 * ===================================================================== */
/* ray from the camera (unit d) against body b's ellipsoid scaled out by grow; returns the distance or -1.
   Also gives the closest approach (in units of the equatorial radius) and where along the ray it is. */
static double hitEllipsoid(int b,const double*d,double grow,double*hc,double*tcOut){
  const double k=BD[b].Req/BD[b].Rpol,R=BD[b].Req*grow;double o[3],db[3],mo[3]={-REL[b][0],-REL[b][1],-REL[b][2]};
  toBody(b,mo,o);toBody(b,d,db);o[2]*=k;db[2]*=k;
  const double a=dot3(db,db),tc=-dot3(o,db)/a;double p[3]={o[0]+tc*db[0],o[1]+tc*db[1],o[2]+tc*db[2]};
  const double h2=dot3(p,p);if(hc)*hc=sqrt(h2)/BD[b].Req;if(tcOut)*tcOut=tc;
  if(h2>=R*R)return -1;const double t=tc-sqrt((R*R-h2)/a);return t>0?t:-1;
}
static void surfacePoint(int b,const double*d,double t,double*pr,double*nb){ /* body-frame point and normal of a hit */
  const double k=BD[b].Req/BD[b].Rpol;double mo[3]={-REL[b][0],-REL[b][1],-REL[b][2]},o[3],db[3];toBody(b,mo,o);toBody(b,d,db);
  for(int i=0;i<3;i++)pr[i]=o[i]+t*db[i];
  set3(nb,pr[0],pr[1],pr[2]*k*k);norm3(nb);
}
/* colour of body b at body-frame point pr (normal nb); vd = unit ray from the camera. 0..255-ish, may exceed */
static void shadeSurface(int b,const double*pr,const double*nb,const double*vd,double*out){
  double n[3],Pw[3],P[3];toWorld(b,nb,n);toWorld(b,pr,Pw);for(int k=0;k<3;k++)P[k]=REL[b][k]+Pw[k];
  const double lat=asin(clampd(pr[2]/len3(pr),-1,1)),lon=atan2(pr[1],pr[0]);double c[3],spec=0;mapSample(b,lat,lon,c,&spec);
  const double mu=clampd(-dot3(n,vd),0,1);
  if(b==SUN){const double l=0.45+0.55*sqrt(mu);for(int k=0;k<3;k++)out[k]=c[k]*l*1.3;return;}
  double L[3];sub3(REL[SUN],P,L);norm3(L);const double ndl=dot3(n,L);
  double vis=ndl>-0.02?sunVisible(P,b,famOf(b)):0;
  if(b==SATURN&&vis>0){double Lb[3];toBody(b,L,Lb);if(fabs(Lb[2])>1e-9){const double t=-pr[2]/Lb[2];
    if(t>0){double rc[3];vis*=1-0.92*ringAt(hyp2(pr[0]+t*Lb[0],pr[1]+t*Lb[1]),rc);}}}
  double dif=maxd(0,ndl)*vis;if(b==JUPITER||b==SATURN)dif*=0.8+0.2*mu; /* gas giants darken a little to the limb */
  for(int k=0;k<3;k++)out[k]=c[k]*(dif+0.012);
  if(spec>0&&dif>0){double h[3]={L[0]-vd[0],L[1]-vd[1],L[2]-vd[2]};norm3(h);const double s=pow(maxd(0,dot3(n,h)),90)*spec*vis;for(int k=0;k<3;k++)out[k]+=(k==2?230:255)*0.55*s;}
  if(ATM[b][0]>0){const double f=pow(1-mu,2.5)*0.9*smooth(-0.25,0.35,ndl);for(int k=0;k<3;k++)out[k]=lerp(out[k],ATM[b][k+1],clampd(f,0,0.85));}
}
/* light on the rings at a camera-relative point P */
static void ringLight(const double*P,const double*rc,double*out){
  double L[3];sub3(REL[SUN],P,L);norm3(L);const double sL=dot3(L,BZ[SATURN]),sC=-dot3(REL[SATURN],BZ[SATURN]);
  const double lit=(sL*sC>0?1:0.3)*(0.35+0.65*sqrt(fabs(sL)))*sunVisible(P,-1,SATURN);
  for(int k=0;k<3;k++)out[k]=rc[k]*(lit+0.01);
}

/* =====================================================================
 *  FRAMEBUFFER & PROJECTION
 * ===================================================================== */
static int CW=1280,CH=720;          /* window size in pixels */
static double UI=1;                 /* HUD scale */
static int W=640,H=360;             /* internal render resolution */
static double HW=320,HH=180,FOC=300,KX=1,KY=1;
static double FOVH=70,zoom=1;       /* horizontal field of view (deg) before zoom */
static uint32_t*pix=NULL;static float*zb=NULL;
static int*gid=NULL,gidOn=0,curTri=0; /* on foot: which triangle each pixel shows, lit afterwards */
static double starK=1,glareK=1;       /* on foot: daylight washes out the stars, hills hide the Sun */
static int hideBody,onFoot;static int footSkyHid(double X,double Y);
static const int RES[]={160,240,320,400,480,640,800,960,1280};static int resIdx=5;
#define NMODES 2
static int MODE=1;static const char*MODES[]={"POLY","RAYTRACE"};
static void setRes(void){
  const int L=RES[resIdx];const double k=(double)L/(CW>CH?CW:CH);
  W=(int)jsround(CW*k);if(W<80)W=80;H=(int)jsround(CH*k);if(H<60)H=60;
  free(pix);free(zb);free(gid);pix=calloc((size_t)W*H,4);zb=calloc((size_t)W*H,sizeof(float));gid=calloc((size_t)W*H,sizeof(int));
  HW=W/2.0;HH=H/2.0;FOC=HW/tan(FOVH/2*DEG)*zoom;KX=HW/FOC*1.03;KY=HH/FOC*1.03;
}
static double fovNow(void){return 2*atan(HW/FOC)/DEG;}
/* camera-relative world point -> screen; returns depth (<=0 behind) */
static double project(const double*p,double*sx,double*sy){
  const double z=dot3(p,CF);if(z<=0)return z;*sx=HW+dot3(p,CR)*FOC/z;*sy=HH-dot3(p,CU)*FOC/z;return z;}
static void rayDir(double x,double y,double*d){for(int k=0;k<3;k++)d[k]=CF[k]+CR[k]*(x-HW)/FOC+CU[k]*(HH-y)/FOC;norm3(d);}
static inline void addPx(int x,int y,double r,double g,double b){if(x<0||y<0||x>=W||y>=H)return;uint32_t*p=pix+(size_t)y*W+x;
  int R=(int)(((*p>>16)&255)+r),G=(int)(((*p>>8)&255)+g),B=(int)((*p&255)+b);*p=PACK(R>255?255:R,G>255?255:G,B>255?255:B);}

/* ---------------- stars and the Milky Way ---------------- */
#define NSTAR 9000
#define NDUST 60000
static float starD[NSTAR+NDUST][3],starC[NSTAR+NDUST][3];
static void genStars(void){
  uint64_t keep=rndState;rndState=0xC0FFEE1234ull;
  double gp[3],gc[3],gy[3];eclFromEq(192.85948*DEG,27.12825*DEG,gp);eclFromEq(266.405*DEG,-28.936*DEG,gc);
  {const double d=dot3(gc,gp);for(int k=0;k<3;k++)gc[k]-=gp[k]*d;norm3(gc);cross3(gp,gc,gy);}
  for(int i=0;i<NSTAR+NDUST;i++){double d[3],k;
    if(i<NSTAR){const double z=rnd(-1,1),a=rnd(0,TAU),r=sqrt(1-z*z);set3(d,r*cos(a),r*sin(a),z);
      k=pow(frand(),7)*1.6+0.05;if(frand()<0.3){double b=dot3(d,gp);k*=1+0.6*exp(-b*b*30);}}
    else{double l=rnd(-M_PI,M_PI);if(frand()<0.5)l*=frand();const double b=gauss()*(0.05+0.07*fabs(l)/M_PI);
      for(int q=0;q<3;q++)d[q]=cos(b)*(cos(l)*gc[q]+sin(l)*gy[q])+sin(b)*gp[q];
      k=0.035*(0.4+fbm3(d[0]*5,d[1]*5,d[2]*5,4,7)*1.4)*(1-0.5*fabs(l)/M_PI);}
    const double t=frand();double c[3];if(t<0.15)set3(c,0.75,0.85,1.0);else if(t<0.7)set3(c,1,0.97,0.92);else if(t<0.9)set3(c,1,0.86,0.66);else set3(c,1,0.72,0.55);
    for(int q=0;q<3;q++){starD[i][q]=(float)d[q];starC[i][q]=(float)(c[q]*k*255);}}
  rndState=keep;
}
static void drawStars(void){
  memset(pix,0,sizeof(uint32_t)*(size_t)W*H);
  const double dim=(zoom>1?mind(4,sqrt(zoom)):1)*starK; /* a telescope gathers more light */
  if(dim<=0.01)return;
  for(int i=0;i<NSTAR+NDUST;i++){const double d[3]={starD[i][0],starD[i][1],starD[i][2]};double x,y;if(project(d,&x,&y)<=0)continue;
    addPx((int)x,(int)y,starC[i][0]*dim,starC[i][1]*dim,starC[i][2]*dim);}
}

/* ---------------- what to draw this frame ---------------- */
typedef struct{int b,x0,y0,x1,y1;double dist,rpx;}Vis;
static Vis vis[NB];static int nVis=0;  /* bodies big enough to draw, far to near */
static double rpxOf[NB];               /* apparent radius in pixels */
static int cmpVis(const void*a,const void*b){const double d=((const Vis*)b)->dist-((const Vis*)a)->dist;return d>0?1:d<0?-1:0;}
static double outerR(int b){return b==SATURN?RING_OUT:BD[b].Req*(1+ATM[b][0]*1.6);}
static void buildVisList(void){
  nVis=0;
  for(int b=0;b<NB;b++){if(!shown(b))continue;const double d=len3(REL[b]),Ro=outerR(b);
    rpxOf[b]=FOC*BD[b].Req/maxd(d,BD[b].Req*1.0001);
    if(b==hideBody)continue;
    if(rpxOf[b]<0.75&&!(b==SATURN&&FOC*RING_OUT/d>=1.5))continue;
    const double cz=dot3(REL[b],CF);if(cz<-Ro)continue;
    Vis v={b,0,0,W-1,H-1,d,rpxOf[b]};
    if(cz>Ro*1.5){const double cx=dot3(REL[b],CR),cy=dot3(REL[b],CU);double mnx=1e30,mny=1e30,mxx=-1e30,mxy=-1e30;
      for(int c=0;c<8;c++){const double x=cx+((c&1)?Ro:-Ro),y=cy+((c&2)?Ro:-Ro),z=cz+((c&4)?Ro:-Ro),sx=HW+x*FOC/z,sy=HH-y*FOC/z;
        mnx=mind(mnx,sx);mxx=maxd(mxx,sx);mny=mind(mny,sy);mxy=maxd(mxy,sy);}
      if(mxx<0||mxy<0||mnx>=W||mny>=H)continue;
      v.x0=(int)clampd(floor(mnx)-1,0,W-1);v.x1=(int)clampd(ceil(mxx)+1,0,W-1);v.y0=(int)clampd(floor(mny)-1,0,H-1);v.y1=(int)clampd(ceil(mxy)+1,0,H-1);}
    vis[nVis++]=v;}
  qsort(vis,nVis,sizeof(Vis),cmpVis);
}

/* ---------------- RAYTRACE: every pixel of every visible body is an exact ray/ellipsoid hit ---------------- */
static void traceBody(int b,const double*d,double*c){
  double hc,tc;const double t=hitEllipsoid(b,d,1,&hc,&tc);
  double ra=0,rc[3],rl[3],tr=-1;
  if(b==SATURN){double db[3],mo[3]={-REL[b][0],-REL[b][1],-REL[b][2]},o[3];toBody(b,mo,o);toBody(b,d,db);
    if(fabs(db[2])>1e-15){tr=-o[2]/db[2];if(tr>0){ra=ringAt(hyp2(o[0]+tr*db[0],o[1]+tr*db[1]),rc);
      if(ra>0){double P[3]={d[0]*tr,d[1]*tr,d[2]*tr};ringLight(P,rc,rl);}}}}
  if(t>0){double pr[3],nb[3],s[3];surfacePoint(b,d,t,pr,nb);shadeSurface(b,pr,nb,d,s);
    if(ra>0&&tr<t)for(int k=0;k<3;k++)s[k]=s[k]*(1-ra)+rl[k]*ra;
    memcpy(c,s,sizeof s);return;}
  if(ra>0)for(int k=0;k<3;k++)c[k]=c[k]*(1-ra)+rl[k]*ra;
  if(ATM[b][0]>0&&tc>0&&hc<1+ATM[b][0]){ /* thin blue (or yellow, or pink) line round the limb */
    const double f=pow(1-(hc-1)/ATM[b][0],1.6);double pc[3];for(int k=0;k<3;k++)pc[k]=d[k]*tc-REL[b][k];norm3(pc);
    double L[3];sub3(REL[SUN],REL[b],L);norm3(L);const double lit=smooth(-0.3,0.35,dot3(pc,L));
    for(int k=0;k<3;k++)c[k]+=ATM[b][k+1]*f*lit*0.9;}
}
static int rtNT=1;
static void*rtWorker(void*p){const int k=*(int*)p;
  for(int y=k;y<H;y+=rtNT){int any=0;for(int v=0;v<nVis;v++)if(y>=vis[v].y0&&y<=vis[v].y1){any=1;break;}if(!any)continue;
    for(int x=0;x<W;x++){double d[3],c[3];int done=0;
      for(int v=0;v<nVis;v++){const Vis*e=&vis[v];if(x<e->x0||x>e->x1||y<e->y0||y>e->y1)continue;
        if(!done){rayDir(x+0.5,y+0.5,d);const uint32_t q=pix[(size_t)y*W+x];set3(c,(q>>16)&255,(q>>8)&255,q&255);done=1;}
        traceBody(e->b,d,c);}
      if(done)pix[(size_t)y*W+x]=PACK(clampd(c[0],0,255),clampd(c[1],0,255),clampd(c[2],0,255));}}
  return NULL;}
static void renderRT(void){
  if(rtNT<=1){const long n=sysconf(_SC_NPROCESSORS_ONLN);rtNT=(int)clampd(n>0?(double)n:1,1,32);}
  pthread_t th[32];int ids[32];
  for(int k=1;k<rtNT;k++){ids[k]=k;if(pthread_create(&th[k],NULL,rtWorker,&ids[k]))ids[k]=-1;}
  ids[0]=0;rtWorker(&ids[0]);
  for(int k=1;k<rtNT;k++){if(ids[k]<0){int q=k;rtWorker(&q);}else pthread_join(th[k],NULL);}
}

/* ---------------- POLY: badaboom's scanline rasterizer, Gouraud colour + alpha per vertex ---------------- */
#define NEAR 0.05
#define VS 7 /* x y z r g b a */
static double PV[4*VS],CV[3*VS];static int MBL=0; /* 0 opaque, 1 alpha blend (no z write) */
static void rasterTri(int a,int b,int c){
  const double x0=PV[a],y0=PV[a+1],x1=PV[b],y1=PV[b+1],x2=PV[c],y2=PV[c+1];
  const double e1x=x1-x0,e1y=y1-y0,e2x=x2-x0,e2y=y2-y0,area=e1x*e2y-e2x*e1y;
  if(fabs(area)<1e-7)return;
  const double ia=1/area;double q0[5],gx[5],gy[5];
  for(int k=0;k<5;k++){const int o=k+2;q0[k]=PV[a+o];const double d1=PV[b+o]-q0[k],d2=PV[c+o]-q0[k];gx[k]=(d1*e2y-d2*e1y)*ia;gy[k]=(d2*e1x-d1*e2x)*ia;}
  double tx=x0,ty=y0,mx=x1,my=y1,bx=x2,by=y2,t;
  if(my<ty){t=mx;mx=tx;tx=t;t=my;my=ty;ty=t;}
  if(by<ty){t=bx;bx=tx;tx=t;t=by;by=ty;ty=t;}
  if(by<my){t=bx;bx=mx;mx=t;t=by;by=my;my=t;}
  int ys=(int)ceil(ty-0.5);if(ys<0)ys=0;
  int ye=(int)ceil(by-0.5);if(ye>H)ye=H;
  if(ys>=ye)return;
  const double sL=(bx-tx)/(by-ty),sA=my>ty?(mx-tx)/(my-ty):0,sB=by>my?(bx-mx)/(by-my):0;
  for(int y=ys;y<ye;y++){
    const double yc=y+0.5,xl=tx+(yc-ty)*sL,xm=yc<my?tx+(yc-ty)*sA:mx+(yc-my)*sB;
    double xa,xb;if(xl<xm){xa=xl;xb=xm;}else{xa=xm;xb=xl;}
    int xs=(int)ceil(xa-0.5);if(xs<0)xs=0;
    int xe=(int)ceil(xb-0.5);if(xe>W)xe=W;
    if(xs>=xe)continue;
    const double ddx=xs+0.5-x0,ddy=yc-y0;double q[5];for(int k=0;k<5;k++)q[k]=q0[k]+ddx*gx[k]+ddy*gy[k];
    for(int i=y*W+xs,end=y*W+xe;i<end;i++){
      if(q[0]>zb[i]){double r=clampd(q[1],0,255),g=clampd(q[2],0,255),bb=clampd(q[3],0,255);
        if(MBL){const double al=clampd(q[4],0,1);const uint32_t p=pix[i];r=lerp((p>>16)&255,r,al);g=lerp((p>>8)&255,g,al);bb=lerp(p&255,bb,al);}
        else{zb[i]=(float)q[0];if(gidOn)gid[i]=curTri;}
        pix[i]=PACK(r,g,bb);}
      for(int k=0;k<5;k++)q[k]+=gx[k];}
  }
}
static void projRaw(int s,const double*v){
  const double q=1/v[2];PV[s]=HW+v[0]*FOC*q;PV[s+1]=HH-v[1]*FOC*q;PV[s+2]=q;for(int k=3;k<VS;k++)PV[s+k]=v[k];}
static void projI(int s,int a,int b){double v[VS];const double t=(NEAR-CV[a+2])/(CV[b+2]-CV[a+2]);for(int k=0;k<VS;k++)v[k]=CV[a+k]+(CV[b+k]-CV[a+k])*t;v[2]=NEAR;projRaw(s,v);}
/* triangle in camera space (CV), frustum reject, near-plane clip, rasterize */
static void tri3(void){
  const double z0=CV[2],z1=CV[VS+2],z2=CV[2*VS+2];
  if(z0<NEAR&&z1<NEAR&&z2<NEAR)return;
  const double x0=CV[0],x1=CV[VS],x2=CV[2*VS],y0=CV[1],y1=CV[VS+1],y2=CV[2*VS+1];
  if(x0>z0*KX&&x1>z1*KX&&x2>z2*KX)return;
  if(-x0>z0*KX&&-x1>z1*KX&&-x2>z2*KX)return;
  if(y0>z0*KY&&y1>z1*KY&&y2>z2*KY)return;
  if(-y0>z0*KY&&-y1>z1*KY&&-y2>z2*KY)return;
  const int i0=z0>=NEAR,i1=z1>=NEAR,i2=z2>=NEAR;
  if(i0&&i1&&i2){projRaw(0,CV);projRaw(VS,CV+VS);projRaw(2*VS,CV+2*VS);rasterTri(0,VS,2*VS);return;}
  const int n=i0+i1+i2;
  const int k=n==1?(i0?0:i1?1:2):(!i0?1:!i1?2:0),k1=(k+1)%3,k2=(k+2)%3,A=k*VS,B=k1*VS,C=k2*VS;
  if(n==1){projRaw(0,CV+A);projI(VS,A,B);projI(2*VS,C,A);rasterTri(0,VS,2*VS);}
  else{projRaw(0,CV+A);projRaw(VS,CV+B);projI(2*VS,B,C);projI(3*VS,C,A);rasterTri(0,VS,2*VS);rasterTri(0,2*VS,3*VS);}
}
typedef struct{double c[VS];int face;}PVtx;
static PVtx*pg=NULL;static int pgCap=0;
static void polyVert(PVtx*v,const double*worldRel,double sc,const double*rgb,double a){
  v->c[0]=dot3(worldRel,CR)*sc;v->c[1]=dot3(worldRel,CU)*sc;v->c[2]=dot3(worldRel,CF)*sc;v->c[3]=rgb[0];v->c[4]=rgb[1];v->c[5]=rgb[2];v->c[6]=a;}
static void polyTri(const PVtx*a,const PVtx*b,const PVtx*c){memcpy(CV,a->c,sizeof a->c);memcpy(CV+VS,b->c,sizeof b->c);memcpy(CV+2*VS,c->c,sizeof c->c);tri3();}
static void polyBody(const Vis*e){
  const int b=e->b;const double d=e->dist,alt=maxd(d-BD[b].Req,BD[b].Req*1e-4),sc=1/alt;
  memset(zb,0,sizeof(float)*(size_t)W*H);
  const int NL=(int)clampd(e->rpx*0.35,24,180)&~1,NT=NL/2;
  if(pgCap<(NL+1)*(NT+1)){pgCap=(NL+1)*(NT+1);pg=realloc(pg,sizeof(PVtx)*pgCap);}
  for(int j=0;j<=NT;j++)for(int i=0;i<=NL;i++){const double la=M_PI/2-M_PI*j/NT,lo=-M_PI+TAU*i/NL;
    double pr[3]={BD[b].Req*cos(la)*cos(lo),BD[b].Req*cos(la)*sin(lo),BD[b].Rpol*sin(la)},nb[3]={cos(la)*cos(lo),cos(la)*sin(lo),sin(la)*BD[b].Req/BD[b].Rpol};norm3(nb);
    double pw[3],P[3],vd[3],n[3],col[3];toWorld(b,pr,pw);toWorld(b,nb,n);for(int k=0;k<3;k++)P[k]=REL[b][k]+pw[k];memcpy(vd,P,sizeof vd);norm3(vd);
    shadeSurface(b,pr,nb,vd,col);PVtx*v=&pg[j*(NL+1)+i];polyVert(v,P,sc,col,1);v->face=dot3(n,vd)<0.02;}
  MBL=0;
  for(int j=0;j<NT;j++)for(int i=0;i<NL;i++){const PVtx*a=&pg[j*(NL+1)+i],*bb=&pg[j*(NL+1)+i+1],*c=&pg[(j+1)*(NL+1)+i+1],*dd=&pg[(j+1)*(NL+1)+i];
    if(!(a->face|bb->face|c->face|dd->face))continue;polyTri(a,bb,c);polyTri(a,c,dd);}
  if(b==SATURN){ /* rings: an annulus of blended quads, z-tested against the planet */
    enum{RR=96,RS=160};static PVtx rv[(RR+1)*(RS+1)];
    for(int j=0;j<=RR;j++)for(int i=0;i<=RS;i++){const double r=RING_IN+(RING_OUT-RING_IN)*j/RR,a=TAU*i/RS;double pr[3]={r*cos(a),r*sin(a),0},pw[3],P[3],rc[3],rl[3];
      toWorld(b,pr,pw);for(int k=0;k<3;k++)P[k]=REL[b][k]+pw[k];const double al=ringAt(r+1,rc);ringLight(P,rc,rl);polyVert(&rv[j*(RS+1)+i],P,sc,rl,al);}
    MBL=1;for(int j=0;j<RR;j++)for(int i=0;i<RS;i++){const PVtx*a=&rv[j*(RS+1)+i],*bb=&rv[j*(RS+1)+i+1],*c=&rv[(j+1)*(RS+1)+i+1],*dd=&rv[(j+1)*(RS+1)+i];polyTri(a,bb,c);polyTri(a,c,dd);}
    MBL=0;}
}

/* ---------------- dots: everything smaller than a pixel, as bright as it really looks ---------------- */
#define AU 149597870.7
static void drawDots(void){
  for(int b=0;b<NB;b++){if(!shown(b)||rpxOf[b]>=0.75)continue;double x,y;if(project(REL[b],&x,&y)<=0)continue;
    const double d=len3(REL[b]);
    /* hidden behind something closer that is drawn as a disc? */
    double dir[3]={REL[b][0]/d,REL[b][1]/d,REL[b][2]/d};int hid=0;for(int v=0;v<nVis;v++)if(vis[v].dist<d&&hitEllipsoid(vis[v].b,dir,1,NULL,NULL)>0)hid=1;if(hid)continue;
    double k,c[3];
    if(b==SUN){k=1;set3(c,255,246,230);}
    else{double sb[3],cb[3];sub3(REL[SUN],REL[b],sb);for(int q=0;q<3;q++)cb[q]=-REL[b][q];const double rs=len3(sb),ph=(1+dot3(sb,cb)/(rs*d))/2;
      const double flux=BD[b].albedo*pow(BD[b].Req/d,2)*pow(AU/rs,2)*ph*sunVisible(REL[b],b,famOf(b));
      k=flux>0?clampd((log10(flux)+13.6)/4.6,0,1):0;if(zoom>1)k=mind(1,k*(1+0.15*log2(zoom)));
      for(int q=0;q<3;q++)c[q]=AVGC[b][q];const double mx=maxd(c[0],maxd(c[1],c[2]));for(int q=0;q<3;q++)c[q]=c[q]/mx*255;}
    const int ix=(int)x,iy=(int)y;addPx(ix,iy,c[0]*k,c[1]*k,c[2]*k);
    if(k>0.6){const double s=(k-0.6)*0.6;addPx(ix+1,iy,c[0]*s,c[1]*s,c[2]*s);addPx(ix-1,iy,c[0]*s,c[1]*s,c[2]*s);addPx(ix,iy+1,c[0]*s,c[1]*s,c[2]*s);addPx(ix,iy-1,c[0]*s,c[1]*s,c[2]*s);}}
}
/* ---------------- the Sun's glare (dimmed by anything in front of it) ---------------- */
static void drawGlare(void){
  const double z=dot3(REL[SUN],CF);if(z<=0)return;double sx,sy;project(REL[SUN],&sx,&sy);
  const double o[3]={0,0,0},v=sunVisible(o,hideBody,-2)*glareK;if(v<=0.001)return;
  const double rs=FOC*BD[SUN].Req/len3(REL[SUN]),r1=mind(rs*0.5,W*0.02)+2.2,r2=W*0.09,r3=W*0.4;
  for(int y=0;y<H;y++)for(int x=0;x<W;x++){const double q=hyp2(x+0.5-sx,y+0.5-sy);if(q<rs*0.98)continue;
    const double g=(1.4*exp(-(q-rs)/r1)+0.2*exp(-q/r2)+0.05*exp(-q/r3))*v;if(g<0.004)continue;
    addPx(x,y,255*g,240*g,210*g);}
}
/* =====================================================================
 *  THE ISS: JPL Horizons -125544 (TLE based), Earth-centred, ecliptic J2000,
 *  one state a day at 00:00 TDB from 2026-11-13 to 2027-01-11 (as far as
 *  Horizons predicts). Too small and fast for the 10-minute n-body steps,
 *  so it gets its own orbit: Earth's GM and J2, RK4 in 10-second steps from
 *  the nearest daily state (a few km at worst). Past either end it keeps
 *  going from the last state with a checkpoint every simulated hour; with
 *  no drag or reboosts that is good for days, not for years.
 * ===================================================================== */
#define ISS_D0 (-30)  /* first daily state, days from the epoch */
static const double ISSD[][6]={
  {-3.693674952416450E+03,-4.238201651196023E+03,-3.829001586483232E+03,2.716942218072768E+00,-5.946289047730010E+00,3.971592102725860E+00},
  {3.824410543167547E+03,4.078539162690875E+03,3.851159910637168E+03,-2.214316210080284E+00,6.032951348155088E+00,-4.175737433774826E+00},
  {-3.977843298099385E+03,-3.891581374263130E+03,-3.911848738476798E+03,1.685468343415433E+00,-6.071436371006103E+00,4.336773566652152E+00},
  {4.098795788409882E+03,3.727366426529228E+03,3.923436705025716E+03,-1.182697391981208E+00,6.075091889466265E+00,-4.520986000736568E+00},
  {-4.239874582373532E+03,-3.532064675608298E+03,-3.977582117470495E+03,6.630358893572548E-01,-6.030382794951898E+00,4.658729767834412E+00},
  {4.355300738918957E+03,3.359340024434994E+03,3.978553055286090E+03,-1.743566522666027E-01,5.955504645313477E+00,-4.822235842619951E+00},
  {-4.486953493798161E+03,-3.154645910888415E+03,-4.023743247270275E+03,-3.193749298863640E-01,-5.832057414393879E+00,4.939047539842036E+00},
  {4.599858451781680E+03,2.974273803532732E+03,4.009331165196259E+03,7.745431221670889E-01,5.681562736482503E+00,-5.087159962626316E+00},
  {-4.724795602507374E+03,-2.757536554103607E+03,-4.043305334702185E+03,-1.226574684677880E+00,-5.487285519431129E+00,5.186230204563681E+00},
  {4.836792877814526E+03,2.561108485493344E+03,4.015550153541556E+03,1.637288488358815E+00,5.272773563741198E+00,-5.318095027221183E+00},
  {-4.954352081924246E+03,-2.324139216906009E+03,-4.040966218219721E+03,-2.038945055821663E+00,-5.021314927620582E+00,5.398610849092472E+00},
  {5.062294541123931E+03,2.102655923004717E+03,4.003869543633109E+03,2.398415903342733E+00,4.756886517303855E+00,-5.512713202431915E+00},
  {-5.167016745902680E+03,-1.837455759513551E+03,-4.025315172862663E+03,-2.745862991901317E+00,-4.463291642924191E+00,5.573188889355607E+00},
  {5.263979417460220E+03,1.584859074943796E+03,3.982341220698454E+03,3.049771118972704E+00,4.163217353983594E+00,-5.669376072194948E+00},
  {-5.352051534316392E+03,-1.292971119414440E+03,-3.995022996140453E+03,-3.331694408687801E+00,-3.839273681179049E+00,5.717360445270425E+00},
  {5.436624000844985E+03,1.013777157653104E+03,3.936749999243337E+03,3.563646981316011E+00,3.515379055395098E+00,-5.807086701321365E+00},
  {-5.500953087802674E+03,-6.926597888205530E+02,-3.941464759566523E+03,-3.778896074392111E+00,-3.177741157967351E+00,5.844650035470091E+00},
  {5.560226757598477E+03,3.804399748437952E+02,3.876334677980934E+03,3.948342295896159E+00,2.848788370176031E+00,-5.922607481629989E+00},
  {-5.590939853170989E+03,-3.035712404960827E+01,-3.874866648345883E+03,-4.101564326120404E+00,-2.513142363923623E+00,5.950574522132269E+00},
  {5.617404956436919E+03,-3.107123646431348E+02,3.800031942152103E+03,4.208975962730286E+00,2.193908420678451E+00,-6.021263906101188E+00},
  {-5.607799959647662E+03,6.846150063760342E+02,-3.788839172030125E+03,-4.303082710757076E+00,-1.874439045353615E+00,6.043951688825401E+00},
  {5.594003591075890E+03,-1.048864054110226E+03,3.701887906083160E+03,4.354121687795717E+00,1.579738375644626E+00,-6.109995828720729E+00},
  {-5.538593471899171E+03,1.439472270763347E+03,-3.676864503531805E+03,-4.395516198239195E+00,-1.289959539680229E+00,6.130936754168900E+00},
  {5.480978977360854E+03,-1.818389398320469E+03,3.571568613805136E+03,4.395673599697925E+00,1.033929860211503E+00,-6.196297599457066E+00},
  {-5.377253506828806E+03,2.216717809164477E+03,-3.526171437082705E+03,-4.391942656072492E+00,-7.869894912398059E-01,6.219156158077410E+00},
  {5.273073311550059E+03,-2.600797033516214E+03,3.397268872947971E+03,4.352191259368624E+00,5.828148707763408E-01,-6.285060605082779E+00},
  {-5.119361697158887E+03,2.996995797863510E+03,-3.326641374012848E+03,-4.316526675691887E+00,-3.895928804241708E-01,6.310059214528912E+00},
  {4.966388765829970E+03,-3.375322398239315E+03,3.171758198733349E+03,4.253818532971176E+00,2.459036416937832E-01,-6.373755163731235E+00},
  {-4.761243802973918E+03,3.758048887910518E+03,-3.075195496892655E+03,-4.205495542079907E+00,-1.109285298282159E-01,6.396639161598352E+00},
  {4.560577743574759E+03,-4.118115712371494E+03,2.892889964888379E+03,4.138604300207978E+00,3.104175152041533E-02,-6.453271036017317E+00},
  {-4.308222243003223E+03,4.474900072108707E+03,-2.766801300780587E+03,-4.093995514943721E+00,4.396320148650235E-02,6.470490294389229E+00},
  {4.064546170510875E+03,-4.804128569025897E+03,2.556241033753312E+03,4.041518684204332E+00,-6.216905369570114E-02,-6.513697938123688E+00},
  {-3.771118712055782E+03,5.123070047941334E+03,-2.401049851094531E+03,-4.018503638420922E+00,8.294236485523232E-02,6.518200739268543E+00},
  {3.493882248097411E+03,-5.409323221940313E+03,2.161968145716295E+03,3.996230925089395E+00,-4.628099290503318E-02,-6.540980780356845E+00},
  {-3.171183790747267E+03,5.679754662887191E+03,-1.976517261844747E+03,-4.007611775145778E+00,2.042501631916105E-02,6.526241171554276E+00},
  {2.873648956379864E+03,-5.913465860544704E+03,1.709484614530857E+03,4.027547924084051E+00,6.081899145277703E-02,-6.520717845032697E+00},
  {-2.536143846767325E+03,6.127506802301350E+03,-1.494545728611807E+03,-4.082926724356135E+00,-1.221485329327106E-01,6.479003732379010E+00},
  {2.234067492606890E+03,-6.302350041447807E+03,1.202186781975566E+03,4.152851424085453E+00,2.344244533554583E-01,-6.436574719461606E+00},
  {-1.898213908197321E+03,6.455574227069787E+03,-9.606698367727436E+02,-4.257423468766973E+00,-3.176120587328963E-01,6.359558568027877E+00},
  {1.608701935218251E+03,-6.569185172048859E+03,6.479255144028950E+02,4.379947762179443E+00,4.452700933890776E-01,-6.271566246443511E+00},
  {-1.291755794975935E+03,6.661189064162360E+03,-3.850988541374977E+02,-4.533796687690017E+00,-5.354310618675502E-01,6.150979980315712E+00},
  {1.031873751713918E+03,-6.715570584939302E+03,5.932305117561782E+01,4.705839752201148E+00,6.621613186972617E-01,-6.009492690667858E+00},
  {-7.504957243754998E+02,6.750215813880772E+03,2.171350149366226E+02,-4.903642437419155E+00,-7.445292913913830E-01,5.837876922495646E+00},
  {5.357467099215434E+02,-6.751753372609177E+03,-5.462792425137600E+02,5.116422225170586E+00,8.549526897928270E-01,-5.636521272180038E+00},
  {-3.045236529124747E+02,6.737021725132001E+03,8.264253860991853E+02,-5.347633571621727E+00,-9.163482771088931E-01,5.408017685252056E+00},
  {1.473313655031283E+02,-6.696065598842773E+03,-1.147283760125531E+03,5.587222505988918E+00,9.976045372022084E-01,-5.142791009177620E+00},
  {2.265200181978273E+01,6.643498364317170E+03,1.419260768666117E+03,-5.836776498975313E+00,-1.027845290608934E+00,4.853914870588848E+00},
  {-1.142977937202648E+02,-6.573513445769327E+03,-1.718716947782984E+03,6.085222312376346E+00,1.071010963484438E+00,-4.523897773780218E+00},
  {2.166853422745288E+02,6.497248642715906E+03,1.969311062808119E+03,-6.334739442346490E+00,-1.064118165180905E+00,4.174217803916566E+00},
  {-2.402612206436800E+02,-6.413579332725913E+03,-2.233510938848432E+03,6.571685826190457E+00,1.065293594206340E+00,-3.782106717961027E+00},
  {2.743015085211474E+02,6.329042897326496E+03,2.448897966539987E+03,-6.801118520961055E+00,-1.020352409757109E+00,3.374760125470081E+00},
  {-2.333202124897484E+02,-6.247386221620318E+03,-2.664127030905083E+03,7.005795519069556E+00,9.812712361605612E-01,-2.927152807746173E+00},
  {2.042633434104715E+02,6.169737470115322E+03,2.830761880020652E+03,-7.195389546896050E+00,-9.028123545284796E-01,2.469131617332694E+00},
  {-1.082745576875471E+02,-6.104461656327587E+03,-2.984408740695700E+03,7.348793107808911E+00,8.308635202213572E-01,-1.976517457515919E+00},
  {2.719432159568930E+01,6.046935272052853E+03,3.089993068652477E+03,-7.481196193388181E+00,-7.286695340950822E-01,1.478674459786718E+00},
  {1.088405937351632E+02,-6.009414979061788E+03,-3.171519117969542E+03,7.568239413026288E+00,6.362797316186974E-01,-9.551056805022439E-01},
  {-2.258446754951086E+02,5.981732793748076E+03,3.205968784591889E+03,-7.630549705582197E+00,-5.245715264344668E-01,4.318477493378057E-01},
  {3.827979547234802E+02,-5.978889773443450E+03,-3.207796609031941E+03,7.641950803014602E+00,4.279635439452948E-01,1.057027247031891E-01},
  {-5.160006196726958E+02,5.985931209774513E+03,3.164121393306609E+03,-7.627475798310841E+00,-3.239852159522632E-01,-6.370403969474001E-01},
  {6.723672927326905E+02,-6.019167079323375E+03,-3.082354354156719E+03,7.561155278606483E+00,2.413991769573923E-01,1.169597531561034E+00}};
#define ISS_ND ((int)(sizeof ISSD/sizeof ISSD[0]))
#define ISS_CK 3600.0
#define ISS_DAYS 400
#define ISS_NCK (ISS_DAYS*24)
static double issCk[2][ISS_NCK+1][6];static int issN[2]={0,0}; /* hourly chains past the last [0] and before the first [1] state */
static double issP[3],issV[3];static int issOK=0; /* ISS minus Earth's centre, km and km/s */
static void issDeriv(const double*s,double*d){
  const double*r=s,*k=POLE[EARTH],mu=GM[EARTH],R=BD[EARTH].RJ2,J2=BD[EARTH].J2;
  const double r2=dot3(r,r),rl=sqrt(r2),ir3=1/(r2*rl),z=dot3(r,k),q=1.5*J2*mu*R*R/(r2*r2*rl),f=5*z*z/r2-1;
  for(int i=0;i<3;i++){d[i]=s[3+i];d[3+i]=-mu*r[i]*ir3+q*(f*r[i]-2*z*k[i]);}}
static void issStep(double*s,double h){
  double k1[6],k2[6],k3[6],k4[6],t[6];
  issDeriv(s,k1);for(int i=0;i<6;i++)t[i]=s[i]+k1[i]*h/2;issDeriv(t,k2);for(int i=0;i<6;i++)t[i]=s[i]+k2[i]*h/2;issDeriv(t,k3);
  for(int i=0;i<6;i++)t[i]=s[i]+k3[i]*h;issDeriv(t,k4);for(int i=0;i<6;i++)s[i]+=(k1[i]+2*k2[i]+2*k3[i]+k4[i])*h/6;}
static void issRun(double*s,double dt){const int n=(int)ceil(fabs(dt)/10);for(int i=0;i<n;i++)issStep(s,dt/n);}
static void issAt(double t){
  const double d=t/86400;double s[6];
  if(d>=ISS_D0-0.5&&d<=ISS_D0+ISS_ND-0.5){const int j=clampi((int)floor(d+0.5)-ISS_D0,0,ISS_ND-1);memcpy(s,ISSD[j],sizeof s);issRun(s,t-(j+ISS_D0)*86400.0);}
  else{const int fw=d>0,c=fw?0:1;const double base=(fw?ISS_D0+ISS_ND-1:ISS_D0)*86400.0,u=fabs(t-base);const int i=(int)floor(u/ISS_CK);
    if(i>=ISS_NCK){issOK=0;return;}
    if(issN[c]==0){memcpy(issCk[c][0],ISSD[fw?ISS_ND-1:0],sizeof s);issN[c]=1;}
    while(issN[c]<=i){memcpy(issCk[c][issN[c]],issCk[c][issN[c]-1],sizeof s);issRun(issCk[c][issN[c]],fw?ISS_CK:-ISS_CK);issN[c]++;}
    memcpy(s,issCk[c][i],sizeof s);issRun(s,(fw?1:-1)*(u-i*ISS_CK));}
  issOK=1;memcpy(issP,s,sizeof issP);memcpy(issV,s+3,sizeof issV);}
static void issRel(double*o){for(int k=0;k<3;k++)o[k]=REL[EARTH][k]+issP[k];} /* ISS minus camera */
/* the station's own axes: x along its velocity, y to starboard, z down to Earth (how it flies) */
static void issAxes(double*X,double*Y,double*Z){
  for(int k=0;k<3;k++)Z[k]=-issP[k];norm3(Z);double h[3];cross3(issP,issV,h);norm3(h);
  for(int k=0;k<3;k++)Y[k]=-h[k];cross3(Y,Z,X);norm3(X);}
static double issAlt(void){ /* above the ellipsoid, near enough */
  const double r=len3(issP),s=dot3(issP,POLE[EARTH])/r,c2=1-s*s,a=BD[EARTH].Req,b=BD[EARTH].Rpol;return r-a*b/sqrt(b*b*c2+a*a*s*s);}

/* ---------------- orbits: osculating ellipses from the live state, faint lines behind the bodies ---------------- */
static void lineAdd(double x0,double y0,double x1,double y1,uint32_t c){
  const double a=((c>>24)&255)/255.0,r=((c>>16)&255)*a,g=((c>>8)&255)*a,b=(c&255)*a;
  const int n=(int)ceil(maxd(fabs(x1-x0),fabs(y1-y0)));if(n>4*W)return;
  for(int i=0;i<n;i++){const double t=(double)i/n;addPx((int)(x0+(x1-x0)*t),(int)(y0+(y1-y0)*t),r,g,b);}}
static int showOrbits=1;
static const uint32_t BCOL[NB]={0xffffd27a,0xffb8aea2,0xffeedcaa,0xff7fb2ff,0xffcfcfcf,0xffff9a6a,0xffb0aca4,0xffe8c49a,0xfff2e070,0xffe6d8c4,0xffbfb3a0,0xff9c8c7a,0xfff0d89a,0,0,0};
static void drawOrbits(void){
  for(int b=1;b<NB;b++){if(!shown(b))continue;const int p=BD[b].parent;
    double r[3],v[3],h[3],e[3],vh[3];sub3(REL[b],REL[p],r);sub3(BVEL[b],BVEL[p],v);const double mu=GM[p]+GM[b],rl=len3(r);
    cross3(r,v,h);cross3(v,h,vh);for(int k=0;k<3;k++)e[k]=vh[k]/mu-r[k]/rl;const double ec=len3(e),a=1/(2/rl-dot3(v,v)/mu);if(!(ec<0.99)||a<=0)continue;
    const double bb=a*sqrt(1-ec*ec);double P[3],Q[3];if(ec>1e-7){for(int k=0;k<3;k++)P[k]=e[k]/ec;}else{for(int k=0;k<3;k++)P[k]=r[k]/rl;}
    norm3(h);cross3(h,P,Q);const double E0=atan2(dot3(r,Q)/bb,dot3(r,P)/a+ec),trim=BD[b].Req*(b==SATURN?4:20);
    const uint32_t col=(BCOL[b]&0xffffff)|(p==SUN?0x50000000u:0x28000000u);
    double px=0,py=0;int have=0;const int N=720;
    for(int i=0;i<=N;i++){const double E=E0+TAU*i/N;double q[3],dq[3];for(int k=0;k<3;k++)q[k]=REL[p][k]+P[k]*a*(cos(E)-ec)+Q[k]*bb*sin(E);
      sub3(q,REL[b],dq);double X,Y;
      if(len3(dq)<trim||project(q,&X,&Y)<len3(q)*0.02){have=0;continue;}
      if(have&&hyp2(X-px,Y-py)<W)lineAdd(px,py,X,Y,col);px=X;py=Y;have=1;}}
}
static int issHidden(const double*P);
/* the ISS orbit: drawn after the planets, so the half in front of Earth shows and the half behind it does not */
static void drawISSOrbit(void){
  if(!issOK)return;const double mu=GM[EARTH];double r[3],v[3],h[3],e[3],vh[3];memcpy(r,issP,sizeof r);memcpy(v,issV,sizeof v);const double rl=len3(r);
  cross3(r,v,h);cross3(v,h,vh);for(int k=0;k<3;k++)e[k]=vh[k]/mu-r[k]/rl;const double ec=len3(e),a=1/(2/rl-dot3(v,v)/mu);if(!(ec<0.9)||a<=0)return;
  const double bb=a*sqrt(1-ec*ec);double P[3],Q[3];if(ec>1e-7){for(int k=0;k<3;k++)P[k]=e[k]/ec;}else{for(int k=0;k<3;k++)P[k]=r[k]/rl;}
  norm3(h);cross3(h,P,Q);double px=0,py=0;int have=0;const int N=720;
  for(int i=0;i<=N;i++){const double E=TAU*i/N;double q[3];for(int k=0;k<3;k++)q[k]=REL[EARTH][k]+P[k]*a*(cos(E)-ec)+Q[k]*bb*sin(E);
    double X,Y;if(issHidden(q)||project(q,&X,&Y)<len3(q)*0.02){have=0;continue;}
    if(have&&hyp2(X-px,Y-py)<W)lineAdd(px,py,X,Y,0x58ffffff);px=X;py=Y;have=1;}
}
static void renderScene(void){
  drawStars();if(showOrbits)drawOrbits();buildVisList();
  if(MODE==1)renderRT();else for(int v=0;v<nVis;v++)polyBody(&vis[v]);
  if(showOrbits)drawISSOrbit();
  drawDots();drawGlare();
}

/* =====================================================================
 *  2D: window framebuffer, blending, text (from badaboom.c)
 * ===================================================================== */
static uint32_t*fb=NULL;            /* CW x CH, what gets sent to X */
static int*upX=NULL,*upY=NULL;      /* nearest-neighbour upscale tables */
static double gAlpha=1;             /* like ctx.globalAlpha */
#define RGBA(r,g,b,a) ((uint32_t)(((uint32_t)(int)((a)*255+0.5))<<24|(uint32_t)(r)<<16|(uint32_t)(g)<<8|(uint32_t)(b)))
#define HEX(h) (0xff000000u|(uint32_t)(h))
static inline void blendPx(uint32_t*d,uint32_t c,int a){ /* a: 0..256 */
  if(a<=0)return;
  if(a>=256){*d=c&0xffffff;return;}
  const uint32_t p=*d;const int ia=256-a;
  const uint32_t rb=((((p&0xff00ff)*ia)+((c&0xff00ff)*a))>>8)&0xff00ff,g=((((p&0x00ff00)*ia)+((c&0x00ff00)*a))>>8)&0x00ff00;*d=rb|g;}
static inline int alphaOf(uint32_t c){return (int)(((c>>24)&255)*gAlpha*256/255.0+0.5);}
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
static void bracket(double x,double y,double r,uint32_t col){const double l=r*0.5,lw=maxd(1.5,2*UI);
  thickLine(x-r,y-r+l,x-r,y-r,lw,col);thickLine(x-r+lw/2,y-r,x-r+l,y-r,lw,col);thickLine(x+r-l,y-r,x+r-lw/2,y-r,lw,col);thickLine(x+r,y-r,x+r,y-r+l,lw,col);
  thickLine(x+r,y+r-l,x+r,y+r,lw,col);thickLine(x+r-lw/2,y+r,x+r-l,y+r,lw,col);thickLine(x-r+l,y+r,x-r+lw/2,y+r,lw,col);thickLine(x-r,y+r,x-r,y+r-l,lw,col);}

/* =====================================================================
 *  TIME, FLIGHT, JUMPS
 * ===================================================================== */
static const double RATES[]={1,10,60,600,3600,21600,86400,604800,2592000,8640000};
static const char*RATEN[]={"real time","10 s/s","1 min/s","10 min/s","1 hour/s","6 hours/s","1 day/s","1 week/s","30 days/s","100 days/s"};
#define NRATES 10
static int rateIdx=0,rateSign=1,paused=0;
static double unixToT(double u){return (u/86400+2440587.5-EPOCH_JD)*86400+69.184;} /* UTC -> TDB seconds from the epoch (TT-UTC 69.184 s) */
static double tToUnix(double t){return t-69.184+(EPOCH_JD-2440587.5)*86400;}
static double realNowT(void){struct timespec t;clock_gettime(CLOCK_REALTIME,&t);return unixToT(t.tv_sec+t.tv_nsec*1e-9);}
static int touring;static double tourRate(void);
static double rateNow(void){return paused?0:touring?tourRate():RATES[rateIdx]*rateSign;}
static int lagging=0;
static void advanceTime(double dt){
  const double want=simT+dt*rateNow();physSeek(want,700);
  const double lo=stepN*STEP,hi=(stepN+1)*STEP;lagging=want<lo||want>=hi;simT=clampd(want,lo,hi-1e-6);
}

enum{KW,KA,KS,KD,KR,KF,KQ,KE,KUP,KDOWN,KLEFT,KRIGHT,KSHIFT,KSPACE,KC,KCOUNT};
static int K[KCOUNT];
static int target=EARTH,showLabels=1,showHelp=1,lightLock=0;
static int issRide=0;
static double speedK=1,vel[3]={0,0,0},curSpeed=0,nearAlt=0;static int nearBody=EARTH;
static int jumping=0,cruising=0,faceTarget=0,goT=EARTH; /* goT: where the current jump or cruise is headed */static double jumpT=0,jumpDur=4,jOff0[3],jOff1[3];
static void orthoCam(void){norm3(CF);cross3(CF,CU,CR);norm3(CR);cross3(CR,CF,CU);norm3(CU);}
static void turnCam(const double*ax,double a){rot3(CF,ax,a);rot3(CU,ax,a);orthoCam();}
static void lookToward(const double*d,double k){double t[3]={d[0],d[1],d[2]};norm3(t);for(int i=0;i<3;i++)CF[i]=lerp(CF[i],t[i],k);
  if(len3(CF)<1e-6)memcpy(CF,t,sizeof t);orthoCam();}
static void setFrame(int f){camOff[0]=-REL[f][0];camOff[1]=-REL[f][1];camOff[2]=-REL[f][2];camFrame=f;}
static double surfAlt(int b,const double*relCamToBody /* body - camera */){
  double mo[3]={-relCamToBody[0],-relCamToBody[1],-relCamToBody[2]},q[3];toBody(b,mo,q);const double k=BD[b].Req/BD[b].Rpol,l=len3(q),ls=hyp3(q[0],q[1],q[2]*k);
  return l*(1-BD[b].Req/ls);}
static void nearestSurface(void){nearAlt=1e30;for(int b=0;b<NB;b++)if(shown(b)){const double a=surfAlt(b,REL[b]);if(a<nearAlt){nearAlt=a;nearBody=b;}}
  if(issOK){double P[3];issRel(P);const double a=len3(P)-0.06;if(a<nearAlt){nearAlt=a;nearBody=-1;}}} /* -1: the ISS */
static double parkDist(int t){return BD[t].Req*(t==SATURN?5.2:t==SUN?7:3.2);}
static void parkOffset(int t,double*o){
  double s[3],cur[3]={-REL[t][0],-REL[t][1],-REL[t][2]};if(len3(cur)<1e-9)sub3(REL[EARTH],REL[t],cur);norm3(cur);
  if(t==SUN){for(int k=0;k<3;k++)o[k]=cur[k]*parkDist(t);return;}
  sub3(REL[SUN],REL[t],s);norm3(s);double p[3];for(int k=0;k<3;k++)p[k]=cur[k]-s[k]*dot3(cur,s);
  if(len3(p)<1e-3){const double z[3]={0,0,1};cross3(s,z,p);}norm3(p);
  const double up=t==SATURN?(dot3(s,BZ[t])<0?-0.42:0.42):0.18; /* Saturn: look at the face of the rings the Sun lights */
  double d[3];for(int k=0;k<3;k++)d[k]=s[k]*cos(55*DEG)+p[k]*sin(55*DEG)+BZ[t][k]*up;norm3(d);
  for(int k=0;k<3;k++)o[k]=d[k]*parkDist(t);
}
static void startGo(void){
  if(target==camFrame&&len3(camOff)<parkDist(target)*1.02&&!lightLock)return;
  goT=target;setFrame(goT);memcpy(jOff0,camOff,sizeof jOff0);parkOffset(goT,jOff1);
  if(lightLock){cruising=1;jumping=0;}else{jumping=1;cruising=0;jumpT=0;}
  set3(vel,0,0,0);
}
static void moveCamera(double dt){
  double sp;
  if(jumping){jumpT+=dt;const double u=clampd(jumpT/jumpDur,0,1),s=u*u*(3-2*u),e=s*s*(3-2*s);
    const double r0=len3(jOff0),r1=len3(jOff1),r=exp(lerp(log(r0),log(r1),s));double d0[3],d1[3],d[3];
    for(int k=0;k<3;k++){d0[k]=jOff0[k]/r0;d1[k]=jOff1[k]/r1;d[k]=lerp(d0[k],d1[k],e);}
    if(len3(d)<1e-6)memcpy(d,d1,sizeof d);norm3(d);
    const double prev[3]={camOff[0],camOff[1],camOff[2]};for(int k=0;k<3;k++)camOff[k]=d[k]*r;
    double dd[3];sub3(camOff,prev,dd);sp=dt>0?len3(dd)/dt:0;
    if(u>=1)jumping=0;
    placeCamera();lookToward(REL[goT],mind(1,dt*(u<0.85?6:3)));curSpeed=sp;return;}
  if(cruising){double to[3];sub3(jOff1,camOff,to);const double d=len3(to),step=CLIGHT*dt;
    if(d<=step){memcpy(camOff,jOff1,sizeof camOff);cruising=0;}else madd3(camOff,to,step/d);
    placeCamera();lookToward(REL[goT],mind(1,dt*3));curSpeed=CLIGHT;return;}
  double in[3]={0,0,0};
  const double fw=K[KW]-K[KS],sd=K[KD]-K[KA],up=K[KR]-K[KF];
  for(int k=0;k<3;k++)in[k]=CF[k]*fw+CR[k]*sd+CU[k]*up;
  const double l=len3(in);
  sp=lightLock?CLIGHT:speedK*maxd(nearAlt,0.05)*(K[KSHIFT]?10:1);
  for(int k=0;k<3;k++){const double tv=l>0?in[k]/l*sp:0;vel[k]=lightLock?tv:lerp(vel[k],tv,mind(1,dt*5));}
  madd3(camOff,vel,dt);placeCamera();curSpeed=len3(vel);
  /* never below 500 m (or a little of the radius for small bodies) above any surface */
  for(int b=0;b<NB;b++){if(!shown(b))continue;const double minAlt=maxd(0.5,BD[b].Req*2e-5);if(surfAlt(b,REL[b])>=minAlt)continue;
    double mo[3]={-REL[b][0],-REL[b][1],-REL[b][2]},q[3],nw[3];toBody(b,mo,q);const double k=BD[b].Req/BD[b].Rpol;double qs[3]={q[0],q[1],q[2]*k};
    const double ls=len3(qs);if(ls<1e-9)continue;const double f=BD[b].Req*(1+minAlt/BD[b].Req)/ls;for(int i=0;i<3;i++)qs[i]*=f;qs[2]/=k;toWorld(b,qs,nw);
    for(int i=0;i<3;i++){camOff[i]+=nw[i]-mo[i];}placeCamera();
    const double vn=dot3(vel,nw)/len3(nw);if(vn<0)madd3(vel,nw,-vn/len3(nw));}
}

/* =====================================================================
 *  HUD
 * ===================================================================== */
static int fps=0;
static void commas(double v,char*o,size_t n){char t[64];snprintf(t,sizeof t,"%.0f",fabs(v));const int L=(int)strlen(t);size_t j=0;if(v<0&&j<n-1)o[j++]='-';
  for(int i=0;i<L&&j<n-1;i++){o[j++]=t[i];if((L-i-1)%3==0&&i<L-1&&j<n-1)o[j++]=',';}o[j]=0;}
static void fmtDist(double km,char*o,size_t n){char a[64];
  if(km<10)snprintf(o,n,"%.2f km",km);
  else if(km<1e9){commas(km,a,sizeof a);if(km>=0.01*AU)snprintf(o,n,"%s km (%.3f AU)",a,km/AU);else snprintf(o,n,"%s km",a);}
  else snprintf(o,n,"%.3f billion km (%.2f AU)",km/1e9,km/AU);}
static void fmtShortDist(double km,char*o,size_t n){
  if(km<1)snprintf(o,n,"%.0f m",km*1e3);else if(km<10)snprintf(o,n,"%.2f km",km);else if(km<1e4)snprintf(o,n,"%.0f km",km);else if(km<1e6)snprintf(o,n,"%.0f thousand km",km/1e3);else if(km<0.05*AU)snprintf(o,n,"%.2f million km",km/1e6);else snprintf(o,n,"%.2f AU",km/AU);}
static void fmtDur(double s,char*o,size_t n){
  if(s<1)snprintf(o,n,"%.3f s",s);else if(s<60)snprintf(o,n,"%.2f s",s);else if(s<3600)snprintf(o,n,"%d min %02d s",(int)(s/60),(int)fmod(s,60));
  else if(s<86400*2)snprintf(o,n,"%d h %02d min %02d s",(int)(s/3600),(int)fmod(s/60,60),(int)fmod(s,60));else snprintf(o,n,"%.1f days",s/86400);}
static void fmtAngle(double rad,char*o,size_t n){const double d=rad/DEG;
  if(d>=1)snprintf(o,n,"%.2f deg",d);else if(d*60>=1)snprintf(o,n,"%.2f arcmin",d*60);else snprintf(o,n,"%.2f arcsec",d*3600);}
static int toScreen(const double*p,double*X,double*Y){double x,y;if(project(p,&x,&y)<=0)return 0;*X=x*CW/W;*Y=y*CH/H;return 1;}
static int tourShowsISS(void);static int tourTagged(int b); /* tour draws its own measurements under this label */
static void drawLabels(void){
  const double sc=(double)CW/W;
  for(int b=0;b<NB;b++){if(!shown(b))continue;double X,Y;if(!toScreen(REL[b],&X,&Y))continue;const double r=rpxOf[b]*sc;
    if(X<-r||Y<-r||X>CW+r||Y>CH+r)continue;
    if(onFoot&&(b==hideBody||footSkyHid(X,Y)||(starK<0.1&&b!=SUN&&r<3)))continue;
    if(BD[b].parent!=SUN&&b!=SUN&&b!=target){double Xp,Yp;if(toScreen(REL[BD[b].parent],&Xp,&Yp)&&hyp2(X-Xp,Y-Yp)<34*UI)continue;}
    if(r>40*UI)continue; /* big enough to see: the panel names it */
    const uint32_t col=(BCOL[b]&0xffffff)|0xd0000000u;
    if(r<5*UI){const double q=5*UI;thickLine(X-q-4*UI,Y,X-q,Y,1.4,col);thickLine(X+q,Y,X+q+4*UI,Y,1.4,col);thickLine(X,Y-q-4*UI,X,Y-q,1.4,col);thickLine(X,Y+q,X,Y+q+4*UI,1.4,col);}
    char d[64];fmtShortDist(len3(REL[b]),d,sizeof d);
    const double lx=X+maxd(r,9*UI)+4*UI,ly=Y-2*UI;
    txt(BD[b].name,lx,ly,col,13*UI,AL_LEFT);if(!tourTagged(b))txt(d,lx,ly+14*UI,(col&0xffffff)|0x90000000u,10*UI,AL_LEFT);}
  if(onFoot)return;
  if(issOK){double P[3],X,Y,Xe,Ye;issRel(P);const double d=len3(P),sz=0.109*FOC/d*sc;
    if(!issHidden(P)&&sz<8*UI&&toScreen(P,&X,&Y)&&X>0&&Y>0&&X<CW&&Y<CH&&!tourShowsISS()&&(issRide||!toScreen(REL[EARTH],&Xe,&Ye)||hyp2(X-Xe,Y-Ye)>=34*UI)){
      char dd[64];fmtShortDist(d,dd,sizeof dd);const uint32_t col=0xd0f4f0e8;const double lx=X+9*UI+4*UI,ly=Y-2*UI;
      txt("ISS",lx,ly,col,13*UI,AL_LEFT);txt(dd,lx,ly+14*UI,0x90f4f0e8,10*UI,AL_LEFT);}}
  /* target: bracket on screen, arrow on the edge when it is not */
  double X,Y;const uint32_t tc=0xffffe14a;
  if(touring){}else if(toScreen(REL[target],&X,&Y)&&X>0&&Y>0&&X<CW&&Y<CH){const double r=rpxOf[target]*sc;if(r<CH*0.3)bracket(X,Y,maxd(r+7*UI,13*UI),tc);}
  else{const double dx=dot3(REL[target],CR),dy=-dot3(REL[target],CU);double l=hyp2(dx,dy);if(l<1e-12)l=1;const double ux=dx/l,uy=dy/l;
    const double R=mind(CW,CH)*0.42,cx=CW/2+ux*R,cy=CH/2+uy*R,s=11*UI;
    const double pts[6]={cx+ux*s,cy+uy*s,cx-uy*s*0.7-ux*s*0.6,cy+ux*s*0.7-uy*s*0.6,cx+uy*s*0.7-ux*s*0.6,cy-ux*s*0.7-uy*s*0.6};fillPoly(pts,3,tc);
    txt(BD[target].name,cx-ux*22*UI,cy-uy*22*UI+4*UI,tc,12*UI,AL_CENTER);}
}
static void drawTourHUD(void);
static void drawHUD(void){
  if(showLabels)drawLabels();
  char s[256],a[96],b2[96];const double fs=14*UI,lh=18*UI;double y=26*UI;const uint32_t hi=0xffffe14a,lo=0xffd8e0ea,dim=0xb0c8d0dc;
  /* target panel */
  if(!touring){
  const int t=target;const double d=len3(REL[t]),alt=surfAlt(t,REL[t]);
  snprintf(s,sizeof s,"TARGET  %s",BD[t].name);txt(s,16*UI,y,hi,18*UI,AL_LEFT);y+=lh*1.3;
  if(BD[t].Rpol<BD[t].Req*0.999){commas(BD[t].Req,a,sizeof a);commas(BD[t].Rpol,b2,sizeof b2);snprintf(s,sizeof s,"radius %s km (equator), %s km (pole)",a,b2);}
  else{commas(BD[t].Req,a,sizeof a);snprintf(s,sizeof s,"radius %s km",a);}
  txt(s,16*UI,y,lo,fs,AL_LEFT);y+=lh;
  fmtDist(d,a,sizeof a);snprintf(s,sizeof s,"centre %s away",a);txt(s,16*UI,y,lo,fs,AL_LEFT);y+=lh;
  fmtDist(maxd(alt,0),a,sizeof a);snprintf(s,sizeof s,"surface %s away",a);txt(s,16*UI,y,lo,fs,AL_LEFT);y+=lh;
  fmtDur(d/CLIGHT,a,sizeof a);snprintf(s,sizeof s,"its light takes %s to reach you",a);txt(s,16*UI,y,lo,fs,AL_LEFT);y+=lh;
  fmtAngle(2*asin(mind(1,BD[t].Req/d)),a,sizeof a);snprintf(s,sizeof s,"looks %s wide = %.1f px on screen",a,2*rpxOf[t]*CW/W);txt(s,16*UI,y,lo,fs,AL_LEFT);y+=lh;
  if(t!=SUN){double rv[3];sub3(BVEL[t],BVEL[BD[t].parent],rv);double rp[3];sub3(REL[t],REL[BD[t].parent],rp);fmtShortDist(len3(rp),a,sizeof a);
    snprintf(s,sizeof s,"orbits %s at %.2f km/s, %s out",BD[BD[t].parent].name,len3(rv),a);txt(s,16*UI,y,lo,fs,AL_LEFT);y+=lh;}
  txt(BD[t].fact,16*UI,y,dim,fs,AL_LEFT);
  }
  /* status panel */
  const double rx=CW-16*UI;y=26*UI;
  {time_t u=(time_t)floor(tToUnix(simT));struct tm g;gmtime_r(&u,&g);strftime(a,sizeof a,"%Y-%m-%d %H:%M:%S UTC",&g);txt(a,rx,y,hi,18*UI,AL_RIGHT);y+=lh*1.3;}
  if(paused)snprintf(s,sizeof s,"TIME PAUSED");else if(touring){const double r=tourRate();char q[32];if(r<3600)snprintf(q,sizeof q,"%g min",r/60);else if(r<86400)snprintf(q,sizeof q,"%g hour%s",r/3600,r>3600?"s":"");
    else if(r==604800)snprintf(q,sizeof q,"1 week");else snprintf(q,sizeof q,"%g day%s",r/86400,r>86400?"s":"");snprintf(s,sizeof s,"TIME %s/s%s",q,lagging?" (catching up)":"");}
  else snprintf(s,sizeof s,"TIME %s%s%s",rateSign<0?"BACKWARDS ":"",RATEN[rateIdx],lagging?" (catching up)":"");
  txt(s,rx,y,lo,fs,AL_RIGHT);y+=lh;
  if(!touring){
  if(curSpeed>=1)commas(curSpeed,a,sizeof a);else snprintf(a,sizeof a,"%.3f",curSpeed);
  snprintf(s,sizeof s,"SPEED %s km/s = %.4g c  %s",a,curSpeed/CLIGHT,lightLock?"[LIGHT SPEED]":"");if(!lightLock&&!jumping&&!cruising){char q[32];snprintf(q,sizeof q,"[auto x%.3g]",speedK);strcat(s,q);}
  txt(s,rx,y,lightLock?hi:lo,fs,AL_RIGHT);y+=lh;
  fmtShortDist(maxd(0,nearAlt),a,sizeof a);snprintf(s,sizeof s,"%s from %s, riding with %s",a,nearBody<0?"the ISS":BD[nearBody].name,issRide?"the ISS":BD[camFrame].name);txt(s,rx,y,lo,fs,AL_RIGHT);y+=lh;
  snprintf(s,sizeof s,"%s %dx%d  fov %.3g deg  %d fps",MODES[MODE],W,H,fovNow(),fps);txt(s,rx,y,dim,fs,AL_RIGHT);y+=lh;
  }
  if(jumping){snprintf(s,sizeof s,"JUMPING TO %s",BD[goT].name);txt(s,CW/2,CH*0.78,hi,22*UI,AL_CENTER);}
  if(cruising){double to[3];sub3(jOff1,camOff,to);fmtDur(len3(to)/CLIGHT,a,sizeof a);snprintf(s,sizeof s,"AT LIGHT SPEED TO %s: %s TO GO",BD[goT].name,a);txt(s,CW/2,CH*0.78,hi,22*UI,AL_CENTER);}
  if(touring)drawTourHUD();
  else if(showHelp){static const char*HL[]={
      "CLICK mouse look (Esc lets go)   W/S A/D R/F fly   Q/E roll   arrows look",
      "WHEEL or +/- speed   SHIFT x10   L light speed   Z/X zoom",
      "0 Sun 1 Mercury 2 Venus 3 Earth 4 Moon 5 Mars 6 Ceres 7 Jupiter 8 Saturn 9 Jupiter's moons   TAB every body",
      "G or ENTER go to target   C face it   T ride with it / the Sun   I ride with the ISS   J get out and WALK on it",
      ", . time slower/faster   / backwards   SPACE pause   N now",
      "P measurement tour   O orbits   B labels   H this help   F1 POLY  F2 RAYTRACE   [ ] resolution   F11 fullscreen   CTRL+Q quit"};
    double yy=CH-12*UI-6*lh*0.95;for(int i=0;i<6;i++){txt(HL[i],16*UI,yy,dim,12*UI,AL_LEFT);yy+=lh*0.95;}}
}

/* =====================================================================
 *  X11 (xcb): window, MIT-SHM / PutImage blit, keyboard, mouse look (from badaboom.c)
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
#define XK_Tab 0xff09
#define XK_ISO_Left_Tab 0xfe20
#define XK_Left 0xff51
#define XK_Up 0xff52
#define XK_Right 0xff53
#define XK_Down 0xff54
#define XK_Shift_L 0xffe1
#define XK_Shift_R 0xffe2
#define XK_Control_L 0xffe3
#define XK_Control_R 0xffe4
#define XK_F1 0xffbe
#define XK_F2 0xffbf
#define XK_F11 0xffc8
#define XK_KP_Add 0xffab
#define XK_KP_Subtract 0xffad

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
static void rebuildUpscale(void){free(upX);free(upY);upX=malloc(sizeof(int)*CW);upY=malloc(sizeof(int)*CH);
  for(int x=0;x<CW;x++)upX[x]=(int)((int64_t)x*W/CW);
  for(int y=0;y<CH;y++)upY[y]=(int)((int64_t)y*H/CH);}
static void resizeBuffers(int w,int h){
  if(w<2)w=2;
  if(h<2)h=2;
  waitShm();
  CW=w;CH=h;UI=maxd(0.78,mind(CW/1280.0,CH/720.0));
  if(useShm){shmFree();if(!shmAlloc((size_t)CW*CH*4)){useShm=0;fprintf(stderr,"solarsystem: MIT-SHM unavailable, using PutImage\n");}}
  if(useShm)fb=shmPtr;else{static uint32_t*heap=NULL;free(heap);heap=malloc((size_t)CW*CH*4);fb=heap;}
  setRes();rebuildUpscale();
}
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

/* ---- controls ---- */
static void changeRes(int d){resIdx=clampi(resIdx+d,0,(int)(sizeof RES/sizeof RES[0])-1);setRes();rebuildUpscale();}
static void setZoom(double z){zoom=clampd(z,1,4096);setRes();}
static void pickTarget(int b){target=b;}
static void cycleTarget(int d){int t=target;do{t=(t+d+NB)%NB;}while(!shown(t));target=t;}

/* =====================================================================
 *  MEASUREMENT TOUR (P): a run of stops that put real sizes and distances
 *  side by side: Earths across the Sun, Earths between Earth and Moon,
 *  Suns between Sun and Earth, Jupiters out to Callisto, and so on. Each
 *  stop has a few camera views (above the orbit, edge-on, riding behind a
 *  body, face-on) that the tour swaps between by itself and follows as
 *  things move. V swaps view, Left/Right change stop, Space holds, P leaves.
 *  Every number is worked out live from the simulation.
 * ===================================================================== */
enum{V_FACE,V_TOPFOLLOW,V_TOP,V_SIDE,V_CHASE,V_ISSNEAR,V_ISSTOP};
enum{O_NONE,O_ACROSS,O_BETWEEN,O_LINES,O_LINEUP,O_ISS};
typedef struct{int kind,anchor,other;double fill;int ov,ovA,ovB,ovS,rings;}TView;
typedef struct{const char*title;double rate;int nv;TView v[3];int lines[5];}TStop;
static const TStop TOUR[]={
  {"THE SUN, MEASURED IN EARTHS",3600,2,{
    {V_FACE,SUN,0,0.78,O_ACROSS,SUN,0,EARTH,0},
    {V_FACE,SUN,0,0.78,O_ACROSS,SUN,0,JUPITER,0}},{-1}},
  {"THE GIANTS, MEASURED IN EARTHS",3600,3,{
    {V_FACE,JUPITER,0,0.72,O_ACROSS,JUPITER,0,EARTH,0},
    {V_FACE,SATURN,0,0.8,O_ACROSS,SATURN,0,EARTH,0},
    {V_FACE,SATURN,0,0.86,O_ACROSS,SATURN,0,EARTH,1}},{-1}},
  {"THE MOON'S ORBIT, MEASURED IN EARTHS",21600,3,{
    {V_TOPFOLLOW,EARTH,MOON,0,O_BETWEEN,EARTH,MOON,EARTH,0},
    {V_SIDE,EARTH,MOON,0,O_BETWEEN,EARTH,MOON,EARTH,0},
    {V_CHASE,MOON,EARTH,0,O_BETWEEN,EARTH,MOON,EARTH,0}},{-1}},
  {"THE SPACE STATION, MEASURED",120,2,{
    {V_ISSNEAR,EARTH,0,0,O_ISS,0,0,0,0},
    {V_ISSTOP,EARTH,0,0,O_ISS,0,0,0,0}},{-1}},
  {"JUPITER'S MOONS, MEASURED IN JUPITERS",10800,3,{
    {V_TOP,JUPITER,CALLISTO,0,O_LINES,JUPITER,0,JUPITER,0},
    {V_TOPFOLLOW,JUPITER,CALLISTO,0,O_BETWEEN,JUPITER,CALLISTO,JUPITER,0},
    {V_CHASE,IO,JUPITER,0,O_BETWEEN,JUPITER,IO,JUPITER,0}},{IO,EUROPA,GANYMEDE,CALLISTO,-1}},
  {"EARTH'S ORBIT, MEASURED IN SUNS",604800,3,{
    {V_TOPFOLLOW,SUN,EARTH,0,O_BETWEEN,SUN,EARTH,SUN,0},
    {V_SIDE,SUN,EARTH,0,O_BETWEEN,SUN,EARTH,SUN,0},
    {V_CHASE,EARTH,SUN,0,O_BETWEEN,SUN,EARTH,SUN,0}},{-1}},
  {"THE INNER PLANETS, IN AU AND LIGHT-MINUTES",604800,2,{
    {V_TOP,SUN,MARS,0,O_LINES,SUN,0,0,0},
    {V_SIDE,SUN,MARS,0,O_LINES,SUN,0,0,0}},{MERCURY,VENUS,EARTH,MARS,-1}},
  {"OUT TO SATURN",2592000,2,{
    {V_TOP,SUN,SATURN,0,O_LINES,SUN,0,0,0},
    {V_CHASE,SATURN,SUN,0,O_LINES,SUN,0,0,0}},{EARTH,CERES,JUPITER,SATURN,-1}},
  {"EVERYTHING, TO SCALE",3600,1,{
    {V_FACE,EARTH,0,0.3,O_LINEUP,0,0,0,0}},{-1}},
};
#define NSTOPS ((int)(sizeof TOUR/sizeof TOUR[0]))
#define VIEW_SECS 10.0
#define BLEND_SECS 3.2
static int touring=0,tStop=0,tView=0,tHold=0;static double tViewT=0,tBlendT=0,tO0[3],tF0[3],tU0[3];
static int saveRateIdx=0,saveSign=1;
static double tourRate(void){return TOUR[tStop].rate;}
static const TView*curView(void){return &TOUR[tStop].v[tView];}
static void tourBeginView(void){ /* re-anchor and remember where the camera is, to blend from */
  setFrame(curView()->anchor);memcpy(tO0,camOff,sizeof tO0);memcpy(tF0,CF,sizeof tF0);memcpy(tU0,CU,sizeof tU0);tBlendT=0;tViewT=0;}
static void tourGoto(int stop,int view){tStop=(stop+NSTOPS)%NSTOPS;tView=(view+TOUR[tStop].nv)%TOUR[tStop].nv;tourBeginView();}
static void tourStart(int stop){if(touring)return;touring=1;saveRateIdx=rateIdx;saveSign=rateSign;jumping=cruising=0;faceTarget=0;set3(vel,0,0,0);setZoom(1);paused=0;tourGoto(stop,0);}
static void tourStop(void){if(!touring)return;touring=0;rateIdx=saveRateIdx;rateSign=saveSign;target=camFrame;}
/* orbit-plane normal of c around a (ecliptic north for the Sun's family when c is absent) */
static void planeNormal(int a,int c,double*n){
  if(c<=0||c==a){set3(n,0,0,1);return;}
  double r[3],v[3];sub3(REL[c],REL[a],r);sub3(BVEL[c],BVEL[a],v);cross3(r,v,n);norm3(n);}
/* where the camera wants to be (offset from the anchor) and how it wants to look */
static void tourCamera(const TView*v,double*off,double*F,double*U){
  const double hh=atan(HH/FOC),hw=atan(HW/FOC),z[3]={0,0,1};const int a=v->anchor;double look[3];
  switch(v->kind){
  case V_FACE:{double s[3],d[3],side[3];
    if(a==SUN)sub3(REL[EARTH],REL[SUN],s);else sub3(REL[SUN],REL[a],s);norm3(s);cross3(s,z,side);norm3(side);
    const double up=a==SATURN?(dot3(s,BZ[SATURN])<0?-0.5:0.5):0;
    for(int k=0;k<3;k++)d[k]=s[k]*cos(32*DEG)+side[k]*sin(32*DEG)+z[k]*0.12+(a==SATURN?BZ[SATURN][k]*up:0);norm3(d);
    const double R=v->rings?RING_OUT:BD[a].Req,ang=atan(tan(hw)*v->fill),dist=R/sin(ang);
    for(int k=0;k<3;k++){off[k]=d[k]*dist;F[k]=-d[k];}memcpy(U,a==SATURN?BZ[SATURN]:z,sizeof(double)*3);break;}
  case V_TOPFOLLOW:case V_TOP:{const int c=v->other;double n[3],r[3],mid[3];
    if(a==JUPITER)memcpy(n,BZ[JUPITER],sizeof n);else if(a==SUN&&v->kind==V_TOP)set3(n,0,0,1);else planeNormal(a,c,n);
    sub3(REL[c],REL[a],r);const double L=len3(r);
    if(v->kind==V_TOPFOLLOW){for(int k=0;k<3;k++)mid[k]=r[k]*0.12;const double h=L*1.18/tan(hh);
      for(int k=0;k<3;k++){off[k]=mid[k]+n[k]*h;F[k]=-n[k];}double rd[3]={r[0]/L,r[1]/L,r[2]/L};double mn[3]={-n[0],-n[1],-n[2]};cross3(rd,mn,U);}
    else{const double ext=(a==SUN?L*(c==SATURN?1.1:1.62):L*1.12),h=ext/tan(hh);
      for(int k=0;k<3;k++){off[k]=n[k]*h;F[k]=-n[k];}double y[3]={0,1,0};const double dd=dot3(y,n);for(int k=0;k<3;k++)U[k]=y[k]-n[k]*dd;norm3(U);}
    return;}
  case V_SIDE:{const int c=v->other;double n[3],r[3],p[3];
    if(a==SUN&&TOUR[tStop].lines[0]>=0)set3(n,0,0,1);else planeNormal(a,c,n);
    sub3(REL[c],REL[a],r);const double L=len3(r);const double ext=(TOUR[tStop].lines[0]>=0?L*1.62:L*0.5*1.25);double rd[3]={r[0]/L,r[1]/L,r[2]/L};cross3(rd,n,p);
    const double dist=ext/tan(hw);const double ctr=TOUR[tStop].lines[0]>=0?0:0.5;
    for(int k=0;k<3;k++){off[k]=r[k]*ctr+p[k]*dist+n[k]*dist*0.16;look[k]=r[k]*ctr-off[k];}
    memcpy(F,look,sizeof look);norm3(F);memcpy(U,n,sizeof(double)*3);return;}
  case V_ISSNEAR:case V_ISSTOP:{double X[3],Y[3],Z[3],L[3];issAxes(X,Y,Z);double P[3];issRel(P);sub3(REL[SUN],P,L);norm3(L);
    if(v->kind==V_ISSNEAR){const double sg=dot3(L,Y)<0?-1:1,dl[3]={-0.62,0.62*sg,-0.48};double dw[3];for(int k=0;k<3;k++)dw[k]=(dl[0]*X[k]+dl[1]*Y[k]+dl[2]*Z[k]);norm3(dw);
      for(int k=0;k<3;k++){off[k]=issP[k]+dw[k]*0.19;F[k]=-dw[k]+Z[k]*0.22;U[k]=-Z[k];}norm3(F);return;}
    double n[3];cross3(issP,issV,n);norm3(n);if(dot3(n,L)<0)for(int k=0;k<3;k++)n[k]=-n[k]; /* look down on the day side */
    const double h=len3(issP)*1.22/tan(hh);
    for(int k=0;k<3;k++){off[k]=n[k]*h;F[k]=-n[k];U[k]=issP[k];}norm3(U);return;}
  case V_CHASE:{const int o=v->other;double b[3],n[3],side[3],u[3];sub3(REL[a],REL[o],b);const double L=len3(b);for(int k=0;k<3;k++)b[k]/=L;
    planeNormal(o==SUN?SUN:o,a,n);if(o==SUN)set3(n,0,0,1);cross3(b,n,side);norm3(side);
    if(o!=SUN){double s[3];sub3(REL[SUN],REL[o],s);norm3(s);if(dot3(side,s)<0)for(int k=0;k<3;k++)side[k]=-side[k];} /* swing round to where the big one is lit */
    for(int k=0;k<3;k++)u[k]=b[k]+side[k]*(o==SUN?0.38:0.9)+n[k]*0.16;norm3(u);
    const double dist=BD[a].Req/tan(hw*0.22);for(int k=0;k<3;k++){off[k]=u[k]*dist;look[k]=REL[o][k]-(REL[a][k]+off[k]);}
    memcpy(F,look,sizeof look);norm3(F);memcpy(U,n,sizeof(double)*3);return;}
  }
}
static void tourUpdate(double dt){
  if(!tHold){tViewT+=dt;if(tViewT>VIEW_SECS){if(tView+1<TOUR[tStop].nv)tourGoto(tStop,tView+1);else tourGoto(tStop+1,0);}}
  tBlendT+=dt;
  double off[3],F[3],U[3];tourCamera(curView(),off,F,U);
  const double u=clampd(tBlendT/BLEND_SECS,0,1),s=u*u*(3-2*u);
  if(u<1){const double r0=maxd(len3(tO0),1),r1=maxd(len3(off),1),r=exp(lerp(log(r0),log(r1),s));double d[3];
    for(int k=0;k<3;k++)d[k]=lerp(tO0[k]/r0,off[k]/r1,s);if(len3(d)<1e-6)for(int k=0;k<3;k++)d[k]=off[k]/r1;norm3(d);
    for(int k=0;k<3;k++){camOff[k]=d[k]*r;CF[k]=lerp(tF0[k],F[k],s);CU[k]=lerp(tU0[k],U[k],s);}
    if(len3(CF)<1e-6)memcpy(CF,F,sizeof CF);if(len3(CU)<1e-6)memcpy(CU,U,sizeof CU);}
  else{memcpy(camOff,off,sizeof camOff);memcpy(CF,F,sizeof CF);memcpy(CU,U,sizeof CU);}
  {double c[3];cross3(CF,CU,c);if(len3(c)<1e-6){double alt[3]={1,0,0};memcpy(CU,alt,sizeof CU);}}
  orthoCam();placeCamera();curSpeed=0;target=curView()->anchor;
}

/* ---- overlays (window resolution) ---- */
static void ring2D(double x,double y,double r,double lw,uint32_t c){
  if(r<1.2){fillPoly((double[]){x-0.8,y-0.8,x+0.8,y-0.8,x+0.8,y+0.8,x-0.8,y+0.8},4,c);return;}
  const int n=(int)clampd(r*0.7,10,64);double px=x+r,py=y;for(int i=1;i<=n;i++){const double a=TAU*i/n,qx=x+r*cos(a),qy=y+r*sin(a);thickLine(px,py,qx,qy,lw,c);px=qx;py=qy;}}
static int scr2(const double*p,double*X,double*Y,double*k){double x,y;const double z=project(p,&x,&y);if(z<=0)return 0;*X=x*CW/W;*Y=y*CH/H;if(k)*k=FOC/z*CW/W;return 1;}
static void label2(const char*s,double x,double y,uint32_t c,double sz){txt(s,x,y,c,sz,AL_CENTER);}
/* beads: copies of body s (true size) laid along the segment p0->p1 (camera-relative), as many as fit */
static void disc2Dl(int b,double cx,double cy,double r,double spin,const double*Lv,int rings);
/* beads: copies of body s (true size, real map, lit by the real Sun) laid along p0->p1 (camera-relative),
   as many as fit; side shifts the row sideways (camera-relative km) */
static int beads(const double*p0,const double*p1,int s,uint32_t col,const double*side){
  double d[3];sub3(p1,p0,d);const double L=len3(d),D=2*BD[s].Req;const int n=(int)floor(L/D+1e-9);if(n<1||n>3000)return n;
  for(int i=0;i<n;i++){double c[3];for(int k=0;k<3;k++)c[k]=p0[k]+d[k]/L*D*(i+0.5)+(L-n*D)/2*d[k]/L+(side?side[k]:0);double X,Y,K;if(!scr2(c,&X,&Y,&K))continue;
    const double r=BD[s].Req*K;if(X+r<0||X-r>CW||Y+r<0||Y-r>CH)continue;
    if(r<1.4){const double q=maxd(0.7,r);fillPoly((double[]){X-q,Y-q,X+q,Y-q,X+q,Y+q,X-q,Y+q},4,(BCOL[s]&0xffffff)|0xff000000u);continue;}
    double ls[3],Lv[3];sub3(REL[SUN],c,ls);norm3(ls);Lv[0]=dot3(ls,CR);Lv[1]=dot3(ls,CU);Lv[2]=-dot3(ls,CF);
    if(Lv[2]<-0.35){Lv[0]=-0.55;Lv[1]=0.45;Lv[2]=0.70;} /* lit from behind: show the face anyway */
    disc2Dl(s,X,Y,r,0.9*i,Lv,0);if(s!=SUN&&r>8)ring2D(X,Y,r,maxd(1,0.8*UI),(col&0xffffff)|0x38000000u);}
  return n;}
static double lineLabelAt=0.5,lineLabelPad=0;static int lineLabelsOnly=0;
static void measureLine(const double*p0,const double*p1,uint32_t col,const char*l1,const char*l2){
  double X0,Y0,X1,Y1;if(!scr2(p0,&X0,&Y0,NULL)||!scr2(p1,&X1,&Y1,NULL))return;
  const double dx=X1-X0,dy=Y1-Y0,l=maxd(1,hyp2(dx,dy)),nx=-dy/l*7*UI,ny=dx/l*7*UI;
  if(!lineLabelsOnly){thickLine(X0,Y0,X1,Y1,maxd(1.2,1.4*UI),col);
    thickLine(X0-nx,Y0-ny,X0+nx,Y0+ny,maxd(1.2,1.4*UI),col);thickLine(X1-nx,Y1-ny,X1+nx,Y1+ny,maxd(1.2,1.4*UI),col);}
  /* labels stack outward on the upper side, clear of the bead rows */
  const double mx=lerp(X0,X1,lineLabelAt),my=lerp(Y0,Y1,lineLabelAt),sg=ny>0?-1:1,ux=nx*sg/(7*UI),uy=ny*sg/(7*UI),o1=(l2?32:20)*UI+lineLabelPad,o2=17*UI+lineLabelPad;
  if(fabs(uy)<0.5){const int al=ux>0?AL_LEFT:AL_RIGHT;const double x=mx+ux*12*UI; /* a steep line: labels beside it, one under the other */
    if(l1)txt(l1,x,my-2*UI,col|0xff000000u,13*UI,al);if(l2)txt(l2,x,my+13*UI,(col&0xffffff)|0xd0000000u,11*UI,al);return;}
  if(l1)label2(l1,mx+ux*o1,my+uy*o1,col|0xff000000u,13*UI);if(l2)label2(l2,mx+ux*o2,my+uy*o2,(col&0xffffff)|0xd0000000u,11*UI);}
/* a body drawn flat on the screen, lit from the upper left, with its real map; Saturn gets its rings */
static void disc2Dl(int b,double cx,double cy,double r,double spin,const double*L,int rings){
  const double tilt=22*DEG;const double ext=rings?r*RING_OUT/BD[b].Req:r;
  const int x0=(int)floor(cx-ext),x1=(int)ceil(cx+ext),y0=(int)floor(cy-ext),y1=(int)ceil(cy+ext);
  for(int y=maxd(0,y0);y<=y1&&y<CH;y++)for(int x=maxd(0,x0);x<=x1&&x<CW;x++){
    const double nx=(x+0.5-cx)/r,ny=-(y+0.5-cy)/r,q=nx*nx+ny*ny;double col[3];int have=0;double zp=-1e9;
    if(q<=1){const double nz=sqrt(1-q);zp=nz;
      /* body frame: spin axis tipped toward the viewer by tilt */
      const double by=ny*cos(tilt)+nz*sin(tilt),bz=-ny*sin(tilt)+nz*cos(tilt);
      const double lat=asin(clampd(by,-1,1)),lon=atan2(nx,bz)+spin;double c[3],sp;mapSample(b,lat,remainder(lon,TAU),c,&sp);
      double k;if(b==SUN)k=0.5+0.6*sqrt(nz);else k=maxd(0,nx*L[0]+ny*L[1]+nz*L[2])*1.12+0.07;
      for(int i=0;i<3;i++)col[i]=c[i]*k;have=1;}
    if(rings){ /* ring plane through the centre, tipped toward us by tilt: ny*cos(t) + z*sin(t) = 0 */
      const double z=-ny*cos(tilt)/sin(tilt),rr=hyp3(nx,ny,z)*BD[b].Req;double rc[3];const double al=ringAt(rr,rc);
      if(al>0&&(!have||z>zp)){double bg[3];if(have)memcpy(bg,col,sizeof bg);else{const uint32_t p=fb[(size_t)y*CW+x];set3(bg,(p>>16)&255,(p>>8)&255,p&255);}
        for(int i=0;i<3;i++)col[i]=bg[i]*(1-al)+rc[i]*0.95*al;have=1;}}
    if(have)fb[(size_t)y*CW+x]=PACK(clampd(col[0],0,255),clampd(col[1],0,255),clampd(col[2],0,255));}
}
static void disc2D(int b,double cx,double cy,double r,double spin){const double L[3]={-0.55,0.45,0.70};disc2Dl(b,cx,cy,r,spin,L,b==SATURN);}
static void drawLineup(void){
  for(size_t i=0,n=(size_t)CW*CH;i<n;i++){const uint32_t p=fb[i];fb[i]=((p>>3)&0x1f1f1f);} /* dim the sky */
  const double k=0.075*CW/BD[JUPITER].Req,cy=CH*0.5,sunR=BD[SUN].Req*k;
  disc2D(SUN,CW*0.13-sunR,cy,sunR,0);
  static const int ORD[]={MERCURY,VENUS,EARTH,MOON,MARS,CERES,IO,EUROPA,GANYMEDE,CALLISTO,JUPITER,SATURN};
  double gap=0;for(int i=0;i<12;i++){const int b=ORD[i];gap+=2*(b==SATURN?RING_OUT:BD[b].Req)*k;}
  const double x0=CW*0.15,space=(CW*0.985-x0-gap)/11;double x=x0;
  for(int i=0;i<12;i++){const int b=ORD[i];const double R=BD[b].Req*k,ext=b==SATURN?RING_OUT*k:R;x+=ext;disc2D(b,x,cy,maxd(R,0.6),0.6*i);
    char s[96],c[64];commas(2*BD[b].Req,c,sizeof c);const uint32_t lc=(BCOL[b]&0xffffff)|0xff000000u;
    const double ly=(i%2)?cy+maxd(ext,R)+40*UI:cy-maxd(R,ext*0.3)-26*UI-(R<20?18*UI:0);
    txt(BD[b].name,x,ly,lc,12*UI,AL_CENTER);snprintf(s,sizeof s,"%s km",c);txt(s,x,ly+13*UI,0xc0d8e0ea,10*UI,AL_CENTER);
    if(R<6*UI)thickLine(x,(i%2)?cy+R+3:cy-R-3,x,(i%2)?ly-12*UI:ly+16*UI,1,0x80ffffff);
    x+=ext+space;}
  txt("Sun",CW*0.06,cy-CH*0.3,0xffffd27a,16*UI,AL_CENTER);{char s[96],c[64];commas(2*BD[SUN].Req,c,sizeof c);snprintf(s,sizeof s,"%s km",c);txt(s,CW*0.06,cy-CH*0.3+15*UI,0xc0d8e0ea,11*UI,AL_CENTER);}
}
static int tourTagged(int b){if(!touring||curView()->ov!=O_LINES)return 0;for(int i=0;i<5&&TOUR[tStop].lines[i]>=0;i++)if(TOUR[tStop].lines[i]==b)return 1;return 0;}
static int tourShowsISS(void){return touring&&curView()->ov==O_ISS;}
static const char*nm(int b){return b==SUN?"The Sun":b==MOON?"The Moon":BD[b].name;}
static void tourOverlay(char lines[][200],int*nl){
  const TStop*S=&TOUR[tStop];const TView*v=curView();char a[96],b[96];*nl=0;
  const uint32_t bc=0xb8ffe14a;
  switch(v->ov){
  case O_ACROSS:{const int A=v->ovA,s=v->ovS;const double R=v->rings?RING_OUT:BD[A].Req;double p0[3],p1[3];
    for(int k=0;k<3;k++){p0[k]=REL[A][k]-CR[k]*R;p1[k]=REL[A][k]+CR[k]*R;}
    measureLine(p0,p1,0xffffe14a,NULL,NULL);beads(p0,p1,s,bc,NULL);const double nAcross=2*R/(2*BD[s].Req),vol=pow(BD[A].Req/BD[s].Req,2)*BD[A].Rpol/BD[s].Rpol;
    if(v->rings){commas(2*RING_OUT,b,sizeof b);snprintf(lines[(*nl)++],200,"Saturn's main rings are %s km across: %.1f Earths side by side.",b,nAcross);
      snprintf(lines[(*nl)++],200,"Yet most of the ring sheet is only about 10 to 100 metres thick.");}
    else{commas(2*BD[A].Req,b,sizeof b);snprintf(lines[(*nl)++],200,"%s is %s km wide at the equator: %.1f %ss side by side.",nm(A),b,nAcross,BD[s].name);
      if(vol>1.5){commas(vol,b,sizeof b);snprintf(lines[(*nl)++],200,"By volume about %s %ss would fit inside.",b,BD[s].name);}
      if(A==SUN&&s==EARTH){fmtAngle(2*asin(BD[SUN].Req/len3((double[]){REL[EARTH][0]-REL[SUN][0],REL[EARTH][1]-REL[SUN][1],REL[EARTH][2]-REL[SUN][2]})),b,sizeof b);
        snprintf(lines[(*nl)++],200,"From Earth it looks %s wide, about the same as the Moon.",b);}
      if(A==SATURN){snprintf(lines[(*nl)++],200,"Saturn spins so fast it is %.0f%% wider at the equator than pole to pole.",(BD[SATURN].Req/BD[SATURN].Rpol-1)*100);}}
    break;}
  case O_BETWEEN:{const int A=v->ovA,B=v->ovB,s=v->ovS;double d[3],p0[3],p1[3];sub3(REL[B],REL[A],d);const double L=len3(d);
    for(int k=0;k<3;k++){p0[k]=REL[A][k]+d[k]/L*BD[A].Req;p1[k]=REL[B][k]-d[k]/L*BD[B].Req;}
    const int o=s==A?B:A;const double gap=hyp3(p1[0]-p0[0],p1[1]-p0[1],p1[2]-p0[2]);
    measureLine(REL[A],REL[B],0xffffe14a,NULL,NULL);
    const int n=v->kind==V_CHASE?(int)floor(gap/(2*BD[s].Req)):beads(p0,p1,s,bc,NULL);
    int no=(int)floor(gap/(2*BD[o].Req));
    if(v->kind!=V_CHASE&&no<=3000){double sd[3];cross3(d,CF,sd);if(len3(sd)<1e-9)memcpy(sd,CU,sizeof sd);norm3(sd);if(dot3(sd,CU)>0)for(int k=0;k<3;k++)sd[k]=-sd[k];
      for(int k=0;k<3;k++)sd[k]*=(BD[s].Req+BD[o].Req)*1.25;no=beads(p0,p1,o,0xb8a0d8ff,sd);}
    const double cc=L/(2*BD[s].Req),co=L/(2*BD[o].Req);
    commas(L,a,sizeof a);char l1[128],l2[128],co_s[64];commas(co,co_s,sizeof co_s);snprintf(l1,sizeof l1,"%s km",a);
    snprintf(l2,sizeof l2,"%.1f %s or %s %s diameters",cc,BD[s].name,co<100?(snprintf(co_s,sizeof co_s,"%.1f",co),co_s):co_s,BD[o].name);
    {double m[3],X,Y,K;for(int k=0;k<3;k++)m[k]=(REL[A][k]+REL[B][k])/2;if(v->kind!=V_CHASE&&scr2(m,&X,&Y,&K))lineLabelPad=mind(BD[s].Req*K,60*UI);}
    lineLabelsOnly=1;measureLine(REL[A],REL[B],0xffffe14a,l1,l2);lineLabelsOnly=0;lineLabelPad=0;
    snprintf(lines[(*nl)++],200,"%s to %s: %s km centre to centre = %.1f %s diameters = %s %s diameters.",nm(A),B==MOON?"the Moon":B==SUN?"the Sun":BD[B].name,a,cc,BD[s].name,co_s,BD[o].name);
    {char nos[64];commas(no,nos,sizeof nos);snprintf(lines[(*nl)++],200,"%d %ss, or %s %ss, would fill the gap between them.",n,BD[s].name,nos,BD[o].name);}
    fmtDur(L/CLIGHT,b,sizeof b);
    if(A==SUN&&B==EARTH){snprintf(lines[(*nl)++],200,"That is %.4f AU, and sunlight takes %s to cross it.",L/AU,b);}
    else{double rv[3];sub3(BVEL[B],BVEL[A],rv);snprintf(lines[(*nl)++],200,"Light crosses it in %s. %s moves along at %.2f km/s.",b,nm(B),len3(rv));}
    break;}
  case O_LINES:{const int A=v->ovA;int any=0;
    for(int i=0;i<5&&S->lines[i]>=0;i++){const int B=S->lines[i];double d[3];sub3(REL[B],REL[A],d);const double L=len3(d);char l1[128],l2[128];
      const uint32_t col=(BCOL[B]&0xffffff)|0xe0000000u;
      char cb[64];commas(L/(2*BD[B].Req),cb,sizeof cb);
      if(A==SUN){fmtDur(L/CLIGHT,b,sizeof b);snprintf(l1,sizeof l1,"%.2f AU, light %s",L/AU,b);snprintf(l2,sizeof l2,"%.0f Sun or %s %s diameters",L/(2*BD[A].Req),cb,BD[B].name);}
      else{fmtShortDist(L,b,sizeof b);snprintf(l1,sizeof l1,"%.1f %s or %s %s diameters",L/(2*BD[A].Req),BD[A].name,cb,BD[B].name);snprintf(l2,sizeof l2,"%s",b);}
      measureLine(REL[A],REL[B],col,NULL,NULL);any=1;
      double X,Y;if(scr2(REL[B],&X,&Y,NULL)){const double r=rpxOf[B]*CW/W;if(r<=40*UI){const double lx=X+maxd(r,9*UI)+4*UI,ly=Y-2*UI;
        txt(l1,lx,ly+14*UI,col|0xff000000u,11*UI,AL_LEFT);txt(l2,lx,ly+27*UI,(col&0xffffff)|0xb0000000u,10*UI,AL_LEFT);}}}
    (void)any;
    if(A==SUN&&S->lines[0]==MERCURY){snprintf(lines[(*nl)++],200,"1 AU is Earth's average distance from the Sun: 149,597,871 km.");
      snprintf(lines[(*nl)++],200,"Sunlight reaches Mercury in about 3 minutes and Mars in about 13.");}
    else if(A==SUN){snprintf(lines[(*nl)++],200,"Jupiter is about 5 AU out and Saturn about 9.5: past Mars the gaps get huge.");
      snprintf(lines[(*nl)++],200,"Light from the Sun needs well over an hour to reach Saturn.");}
    else{snprintf(lines[(*nl)++],200,"Io, Europa and Ganymede are locked in a 1:2:4 rhythm of orbits.");
      double d[3];sub3(REL[CALLISTO],REL[JUPITER],d);snprintf(lines[(*nl)++],200,"Callisto circles %.1f Jupiter diameters out; Ganymede is bigger than Mercury.",len3(d)/(2*BD[JUPITER].Req));}
    break;}
  case O_ISS:{if(!issOK){snprintf(lines[(*nl)++],200,"No ISS orbit for this date.");break;}
    double P[3],X[3],Y[3],Z[3];issRel(P);issAxes(X,Y,Z);const double alt=issAlt(),De=2*BD[EARTH].Req,sp=len3(issV),rl=len3(issP),
      sma=1/(2/rl-sp*sp/GM[EARTH]),per=TAU*sqrt(sma*sma*sma/GM[EARTH]);double em[3];sub3(REL[MOON],REL[EARTH],em);
    if(v->kind==V_ISSNEAR){double p0[3],p1[3];for(int k=0;k<3;k++){p0[k]=P[k]-Y[k]*0.0545+Z[k]*0.012;p1[k]=P[k]+Y[k]*0.0545+Z[k]*0.012;}
      measureLine(p0,p1,0xffffe14a,"109 m","about a football field");
      snprintf(lines[(*nl)++],200,"The ISS is 109 m across, about a football field, and weighs about 420 tonnes.");
      snprintf(lines[(*nl)++],200,"It flies %.0f km up at %.2f km/s, round Earth every %.0f minutes, %.1f times a day.",alt,sp,per/60,86400/per);
      snprintf(lines[(*nl)++],200,"Earth is %s ISS lengths across.",(commas(De/0.109,a,sizeof a),a));}
    else{double s0[3],up[3];memcpy(up,issP,sizeof up);norm3(up);for(int k=0;k<3;k++)s0[k]=P[k]-up[k]*alt;
      snprintf(a,sizeof a,"%.0f km up",alt);snprintf(b,sizeof b,"%.3f Earth diameters",alt/De);
      char rr[64],r2[64];commas(rl-alt,r2,sizeof r2);snprintf(rr,sizeof rr,"%s km to the centre",r2);
      measureLine(REL[EARTH],s0,0x90c8d0dc,rr,NULL);measureLine(s0,P,0xffffe14a,a,b);
      snprintf(r2,sizeof r2,"ISS  %.2f km/s",sp);{double X,Y;if(scr2(P,&X,&Y,NULL))txt(r2,X,Y-14*UI,0xfff4f0e8,12*UI,AL_CENTER);}
      snprintf(lines[(*nl)++],200,"From above, its orbit hugs Earth: %.0f km up is 1/%.0f of Earth's diameter.",alt,De/alt);
      snprintf(lines[(*nl)++],200,"On a 30 cm globe the ISS would fly %.1f cm above the surface.",30*alt/De);
      snprintf(lines[(*nl)++],200,"The Moon is %.0f times farther away than the ISS is high.",(len3(em)-BD[EARTH].Req)/alt);}
    break;}
  case O_LINEUP:drawLineup();
    snprintf(lines[(*nl)++],200,"Sizes to scale. The Sun is 109 Earths wide, 9.7 Jupiters wide.");
    snprintf(lines[(*nl)++],200,"Ceres, the biggest thing in the asteroid belt, is about a quarter of the Moon's width.");break;
  }
}
static void drawTourHUD(void){
  char lines[6][200];int nl=0;tourOverlay(lines,&nl);
  const TStop*S=&TOUR[tStop];const double lh=19*UI,bw=mind(CW*0.9,900*UI),bh=(nl+2)*lh+26*UI,bx=(CW-bw)/2,by=CH-bh-16*UI;
  {const double p[8]={bx,by,bx+bw,by,bx+bw,by+bh,bx,by+bh};fillPoly(p,4,0xa0000000u);}
  double y=by+24*UI;txt(S->title,CW/2,y,0xffffe14a,20*UI,AL_CENTER);y+=lh*1.25;
  for(int i=0;i<nl;i++){txt(lines[i],CW/2,y,0xffd8e0ea,14*UI,AL_CENTER);y+=lh;}
  static const char*VN[]={"face on","from above, following","from above","edge on","riding along","flying alongside","from above"};
  char s[200];snprintf(s,sizeof s,"TOUR %d/%d   view %d/%d: %s   %s   V view   LEFT/RIGHT stop   SPACE %s   P leave",tStop+1,NSTOPS,tView+1,S->nv,VN[curView()->kind],
    tHold?"[HELD]":"",tHold?"go on":"hold");
  txt(s,CW/2,by+bh-8*UI,0xa0c8d0dc,11*UI,AL_CENTER);
}
/* ---- the ISS, drawn as a little flat-shaded model over the frame ---- */
static int issHidden(const double*P){ /* behind Earth, seen from the camera? */
  const double*E=REL[EARTH],dd=dot3(P,P);if(dd<=0)return 0;const double t=clampd(dot3(E,P)/dd,0,1);double c[3];for(int k=0;k<3;k++)c[k]=P[k]*t-E[k];return len3(c)<BD[EARTH].Rpol;}
typedef struct{double p[4][3],n[3],z;double c[3];int two;}IQuad;
static IQuad iq[64];static int niq;
static void iqAdd(const double*P,const double*X,const double*Y,const double*Z,const double q[4][3],const double*nl,double r,double g,double b,int two){
  if(niq>=64)return;IQuad*o=&iq[niq++];double cz[3]={0,0,0};
  for(int i=0;i<4;i++){for(int k=0;k<3;k++){o->p[i][k]=P[k]+(q[i][0]*X[k]+q[i][1]*Y[k]+q[i][2]*Z[k])*1e-3;cz[k]+=o->p[i][k]/4;}}
  for(int k=0;k<3;k++)o->n[k]=nl[0]*X[k]+nl[1]*Y[k]+nl[2]*Z[k];o->z=len3(cz);set3(o->c,r,g,b);o->two=two;
  if(!two&&dot3(o->n,cz)>0)niq--;} /* faces away */
static void iqBox(const double*P,const double*X,const double*Y,const double*Z,double cx,double cy,double cz,double hx,double hy,double hz,double r,double g,double b){
  for(int a=0;a<3;a++)for(int sg=-1;sg<=1;sg+=2){double q[4][3],n[3]={0,0,0};n[a]=sg;const int u=(a+1)%3,v=(a+2)%3;const double h[3]={hx,hy,hz},c[3]={cx,cy,cz};
    static const int UV[4][2]={{-1,-1},{1,-1},{1,1},{-1,1}};
    for(int i=0;i<4;i++){q[i][a]=c[a]+sg*h[a];q[i][u]=c[u]+UV[i][0]*h[u];q[i][v]=c[v]+UV[i][1]*h[v];}
    iqAdd(P,X,Y,Z,q,n,r,g,b,0);}}
static int iqCmp(const void*a,const void*b){const double d=((const IQuad*)b)->z-((const IQuad*)a)->z;return d>0?1:d<0?-1:0;}
static void drawISS(void){
  if(!issOK)return;double P[3];issRel(P);const double d=len3(P);if(issHidden(P))return;
  double X0,Y0,K;if(!scr2(P,&X0,&Y0,&K))return;const double sv=sunVisible(P,-1,-2),size=0.109*K;
  if(X0<-size||Y0<-size||X0>CW+size||Y0>CH+size)return;
  if(size<2.5){ /* a moving star: about magnitude -4 from the ground when it is in sunlight */
    if(sv<0.05||d>60000)return;const double a=clampd(sv*(1.15-d/60000),0,1),q=1.1;
    fillPoly((double[]){X0-q,Y0-q,X0+q,Y0-q,X0+q,Y0+q,X0-q,Y0+q},4,((uint32_t)(a*255)<<24)|0xfff4e8);return;}
  double X[3],Y[3],Z[3],L[3];issAxes(X,Y,Z);sub3(REL[SUN],P,L);norm3(L);
  const double sl[3]={dot3(L,X),dot3(L,Y),dot3(L,Z)};double w[3]={-sl[2],0,sl[0]},wn[3]={sl[0],0,sl[2]};
  if(len3(w)<1e-6)set3(w,1,0,0);norm3(w);if(len3(wn)<1e-6)set3(wn,0,0,1);norm3(wn); /* arrays turn on the truss to face the Sun */
  niq=0;
  iqBox(P,X,Y,Z,0,0,0,1.6,54.5,1.6,170,170,176);                 /* integrated truss */
  iqBox(P,X,Y,Z,3,0,4.6,15,2.2,2.2,226,226,220);                 /* US lab, nodes */
  iqBox(P,X,Y,Z,-25,0,4.6,13,2.0,2.0,214,212,200);               /* Russian segment */
  iqBox(P,X,Y,Z,16,-2,4.6,2.2,11,2.2,222,222,216);               /* Columbus and Kibo */
  for(int sg=-1;sg<=1;sg+=2){ /* radiators */
    const double q[4][3]={{0,sg*13,3},{0,sg*23,3},{0,sg*23,24},{0,sg*13,24}},n[3]={1,0,0};iqAdd(P,X,Y,Z,q,n,232,232,236,1);}
  for(int sg=-1;sg<=1;sg+=2){ /* Zvezda's own small arrays */
    const double q[4][3]={{-36,sg*2,4.6},{-40,sg*2,4.6},{-40,sg*16,4.6},{-36,sg*16,4.6}},n[3]={0,0,1};iqAdd(P,X,Y,Z,q,n,150,110,70,1);}
  static const double YC[4]={-50,-35,35,50};
  for(int i=0;i<4;i++)for(int sg=-1;sg<=1;sg+=2){double q[4][3];const double r0=2.5*sg,r1=37.5*sg,y0=YC[i]-5.8,y1=YC[i]+5.8;
    double a[3]={w[0]*r0,y0,w[2]*r0},b[3]={w[0]*r1,y0,w[2]*r1};
    for(int k=0;k<3;k++){q[0][k]=a[k];q[1][k]=b[k];q[2][k]=b[k];q[3][k]=a[k];}q[2][1]=y1;q[3][1]=y1;
    iqAdd(P,X,Y,Z,q,wn,200,138,66,1);}
  qsort(iq,niq,sizeof iq[0],iqCmp);
  for(int i=0;i<niq;i++){const IQuad*o=&iq[i];double pts[8];int ok=1;
    for(int j=0;j<4&&ok;j++)ok=scr2(o->p[j],&pts[j*2],&pts[j*2+1],NULL);if(!ok)continue;
    const double lam=o->two?fabs(dot3(o->n,L)):maxd(0,dot3(o->n,L)),k=0.12+0.95*lam*sv;
    fillPoly(pts,4,PACK(clampd(o->c[0]*k,0,255),clampd(o->c[1]*k,0,255),clampd(o->c[2]*k,0,255))|0xff000000u);}
}
/* =====================================================================
 *  SOUND (on foot only): badaboom's synth and PipeWire stream, with the
 *  drones swapped for the inside of a spacesuit. In vacuum nothing outside
 *  makes a noise: you hear the backpack fan, your own breathing and whatever
 *  comes up through your boots. Mars adds a thin wind, Earth a proper one.
 * ===================================================================== */
#define SR 48000
#define CTRL 32 /* control-rate block: filter coefficients are refreshed every CTRL samples */
enum{FT_LP,FT_BP,FT_HP};
typedef struct{double b0,b1,b2,a1,a2,z1,z2;}Biquad;
static void bqSet(Biquad*q,int type,double f,double Q){
  f=clampd(f,1,SR*0.499);const double w=2*M_PI*f/SR,cw=cos(w),sw=sin(w);double alpha,b0,b1,b2;
  if(type==FT_BP){alpha=sw/(2*(Q>1e-4?Q:1e-4));b0=alpha;b1=0;b2=-alpha;}
  else{alpha=sw/(2*pow(10,Q/20));if(type==FT_LP){b0=(1-cw)/2;b1=1-cw;b2=(1-cw)/2;}else{b0=(1+cw)/2;b1=-(1+cw);b2=(1+cw)/2;}}
  const double a0=1+alpha;q->b0=b0/a0;q->b1=b1/a0;q->b2=b2/a0;q->a1=-2*cw/a0;q->a2=(1-alpha)/a0;
}
static inline double bqRun(Biquad*q,double x){const double y=q->b0*x+q->z1;q->z1=q->b1*x-q->a1*y+q->z2;q->z2=q->b2*x-q->a2*y;return y;}
typedef struct{uint32_t s;}NRng;
static inline double nrand(NRng*r){r->s^=r->s<<13;r->s^=r->s>>17;r->s^=r->s<<5;return (double)r->s/2147483648.0-1.0;}
typedef struct{
  int on,noise,ftype;int64_t start,attEnd,decEnd,stop;  /* sample clock */
  double peak,g,gmul,f,fmul;int64_t fEnd;double q,pl,pr,ph;Biquad bq;NRng rng;
}OneShot;
#define MAXV 64
static struct{
  pthread_mutex_t mu;int ready,running;int64_t t;OneShot v[MAXV];
  double out,outT,fan,fanT,wind,windT,windF,windFT,jet,jetT,ph1,ph2; /* steady layers and where they are heading */
  Biquad bqFan,bqWind,bqJet;NRng rng;double env;
}SYN;
static int muted=0;
static struct pw_thread_loop*pwLoop=NULL;static struct pw_stream*pwStream=NULL;
static void synthRender(float*out,int n){
  pthread_mutex_lock(&SYN.mu);
  if(!SYN.running){memset(out,0,sizeof(float)*2*(size_t)n);pthread_mutex_unlock(&SYN.mu);return;}
  const double ksm=1-exp(-1.0/(SR*0.08)),rel=1-exp(-1.0/(SR*0.25)),atk=1-exp(-1.0/(SR*0.002));
  for(int i=0;i<n;i++){
    const int64_t t=SYN.t;double L=0,R=0;const int ctrl=(t%CTRL)==0;
    for(int k=0;k<MAXV;k++){OneShot*v=&SYN.v[k];if(!v->on||t<v->start)continue;
      if(t>=v->stop){v->on=0;continue;}
      double s;
      if(v->noise){if(t==v->start||ctrl)bqSet(&v->bq,v->ftype,v->f,v->q);s=bqRun(&v->bq,nrand(&v->rng));}
      else{s=sin(TAU*v->ph);v->ph+=v->f/SR;if(v->ph>=1)v->ph-=1;}
      s*=v->g;L+=s*v->pl;R+=s*v->pr;
      if(t<v->attEnd){v->g*=v->gmul;if(t+1==v->attEnd){v->g=v->peak;const double len=(double)(v->decEnd-v->attEnd);v->gmul=len>0?pow(0.0001/v->peak,1.0/len):1;}}
      else if(t<v->decEnd){v->g*=v->gmul;if(t+1==v->decEnd)v->g=0.0001;}
      if(t<v->fEnd)v->f*=v->fmul;}
    SYN.out+=(SYN.outT-SYN.out)*ksm;SYN.fan+=(SYN.fanT-SYN.fan)*ksm;SYN.wind+=(SYN.windT-SYN.wind)*ksm;SYN.windF+=(SYN.windFT-SYN.windF)*ksm;SYN.jet+=(SYN.jetT-SYN.jet)*ksm;
    if(ctrl){bqSet(&SYN.bqFan,FT_BP,620,0.8);bqSet(&SYN.bqWind,FT_BP,SYN.windF,0.7);bqSet(&SYN.bqJet,FT_BP,1500,0.5);}
    const double nz=nrand(&SYN.rng);SYN.ph1+=118.0/SR;if(SYN.ph1>=1)SYN.ph1-=1;SYN.ph2+=236.7/SR;if(SYN.ph2>=1)SYN.ph2-=1;
    const double bed=SYN.fan*(0.5*sin(TAU*SYN.ph1)+0.22*sin(TAU*SYN.ph2)+bqRun(&SYN.bqFan,nz))+SYN.wind*bqRun(&SYN.bqWind,nz)+SYN.jet*bqRun(&SYN.bqJet,nz);
    L=(L+bed)*SYN.out;R=(R+bed)*SYN.out;
    const double pk=fmax(fabs(L),fabs(R)),want=pk>0.7?0.7/pk:1;SYN.env+=(want-SYN.env)*(want<SYN.env?atk:rel); /* soft limiter */
    L=clampd(L*SYN.env,-1,1);R=clampd(R*SYN.env,-1,1);out[i*2]=(float)L;out[i*2+1]=(float)R;SYN.t++;}
  pthread_mutex_unlock(&SYN.mu);
}
static void onProcess(void*ud){
  (void)ud;struct pw_buffer*b=pw_stream_dequeue_buffer(pwStream);if(!b)return;
  struct spa_buffer*buf=b->buffer;float*dst=buf->datas[0].data;if(!dst){pw_stream_queue_buffer(pwStream,b);return;}
  const uint32_t stride=sizeof(float)*2;uint32_t n=buf->datas[0].maxsize/stride;
#if PW_CHECK_VERSION(0,3,49)
  if(b->requested&&b->requested<n)n=(uint32_t)b->requested;
#endif
  synthRender(dst,(int)n);
  buf->datas[0].chunk->offset=0;buf->datas[0].chunk->stride=(int32_t)stride;buf->datas[0].chunk->size=n*stride;
  pw_stream_queue_buffer(pwStream,b);
}
static void onState(void*ud,enum pw_stream_state old,enum pw_stream_state st,const char*err){
  (void)ud;(void)old;if(st==PW_STREAM_STATE_ERROR)fprintf(stderr,"solarsystem: PipeWire stream error: %s (continuing without sound)\n",err?err:"?");}
static const struct pw_stream_events streamEvents={PW_VERSION_STREAM_EVENTS,.state_changed=onState,.process=onProcess};
static void synthInit(void){pthread_mutex_init(&SYN.mu,NULL);SYN.env=1;SYN.windF=SYN.windFT=300;SYN.rng.s=0x1234567u;SYN.outT=muted?0:0.8;SYN.running=1;}
static void audioInit(void){ /* first time you step out; without a PipeWire daemon it all runs silent */
  if(SYN.ready)return;
  SYN.ready=1;synthInit();pw_init(NULL,NULL);
  pwLoop=pw_thread_loop_new("solarsystem-audio",NULL);
  if(!pwLoop){fprintf(stderr,"solarsystem: no PipeWire loop, sound off\n");SYN.running=0;return;}
  struct pw_properties*props=pw_properties_new(PW_KEY_MEDIA_TYPE,"Audio",PW_KEY_MEDIA_CATEGORY,"Playback",PW_KEY_MEDIA_ROLE,"Game",
    PW_KEY_APP_NAME,"Solar System",PW_KEY_NODE_NAME,"solarsystem",PW_KEY_NODE_LATENCY,"512/48000",NULL);
  pwStream=pw_stream_new_simple(pw_thread_loop_get_loop(pwLoop),"Solar System",props,&streamEvents,NULL);
  if(!pwStream){fprintf(stderr,"solarsystem: cannot reach PipeWire (%s), sound off\n",strerror(errno));SYN.running=0;pw_thread_loop_destroy(pwLoop);pwLoop=NULL;return;}
  uint8_t pod[1024];struct spa_pod_builder bld=SPA_POD_BUILDER_INIT(pod,sizeof pod);const struct spa_pod*params[1];
  struct spa_audio_info_raw info=SPA_AUDIO_INFO_RAW_INIT(.format=SPA_AUDIO_FORMAT_F32,.channels=2,.rate=SR);
  info.position[0]=SPA_AUDIO_CHANNEL_FL;info.position[1]=SPA_AUDIO_CHANNEL_FR;
  params[0]=spa_format_audio_raw_build(&bld,SPA_PARAM_EnumFormat,&info);
  if(pw_stream_connect(pwStream,PW_DIRECTION_OUTPUT,PW_ID_ANY,PW_STREAM_FLAG_AUTOCONNECT|PW_STREAM_FLAG_MAP_BUFFERS|PW_STREAM_FLAG_RT_PROCESS,params,1)<0){
    fprintf(stderr,"solarsystem: PipeWire connect failed, sound off\n");SYN.running=0;pw_stream_destroy(pwStream);pwStream=NULL;pw_thread_loop_destroy(pwLoop);pwLoop=NULL;return;}
  pw_thread_loop_start(pwLoop);
}
static void audioShutdown(void){
  if(!pwLoop)return;
  pw_thread_loop_stop(pwLoop);if(pwStream)pw_stream_destroy(pwStream);
  pw_thread_loop_destroy(pwLoop);pwLoop=NULL;pwStream=NULL;pw_deinit();
}
static int auLive(void){return SYN.ready&&SYN.running&&!muted;}
static OneShot*voiceNew(double delay,double att,double dur,double gain,double f0,double f1,double pan){ /* call with the lock held */
  OneShot*v=NULL;for(int k=0;k<MAXV;k++)if(!SYN.v[k].on){v=&SYN.v[k];break;}
  if(!v)return NULL;
  memset(v,0,sizeof*v);v->on=1;v->start=SYN.t+(int64_t)(delay*SR);int64_t at=(int64_t)(att*SR);if(at<1)at=1;const int64_t len=(int64_t)(dur*SR);
  v->attEnd=v->start+at;v->decEnd=v->start+(len>at?len:at+1);v->stop=v->decEnd+(int64_t)(0.05*SR);
  v->peak=maxd(0.0002,gain);v->g=0.0001;v->gmul=pow(v->peak/0.0001,1.0/(double)at);
  v->f=f0;v->fmul=1;if(f1>0&&f1!=f0){v->fmul=pow(f1/f0,1.0/(double)len);v->fEnd=v->start+len;}
  const double x=(clampd(pan,-1,1)+1)*0.25*M_PI;v->pl=cos(x);v->pr=sin(x);return v;}
static void sndNoise(double delay,double att,double dur,int type,double f0,double f1,double q,double gain,double pan){
  if(!auLive())return;
  pthread_mutex_lock(&SYN.mu);OneShot*v=voiceNew(delay,att,dur,gain,f0,f1,pan);
  if(v){v->noise=1;v->ftype=type;v->q=q;v->rng.s=(uint32_t)(frand()*4294967295.0)|1u;}pthread_mutex_unlock(&SYN.mu);}
static void sndTone(double delay,double att,double dur,double f0,double f1,double gain,double pan){
  if(!auLive())return;
  pthread_mutex_lock(&SYN.mu);voiceNew(delay,att,dur,gain,f0,f1,pan);pthread_mutex_unlock(&SYN.mu);}
/* a boot: the thud comes up through the suit on any world, the crunch only where there is air to carry it */
static void sndBoot(double hit,double air,double pan){const double k=clampd(0.10+hit*0.16,0,0.9);
  sndTone(0,0.004,0.16,88,38,k*0.9,pan*0.4);sndNoise(0,0.003,0.10,FT_LP,260,120,0.7,k*0.8,pan*0.4);
  if(air>0){sndNoise(0.004,0.004,0.13,FT_BP,1500,700,0.9,k*0.55*air,pan);sndNoise(0.03,0.004,0.09,FT_BP,2600,1500,1.2,k*0.3*air,pan);}}
static void sndPush(double v){sndNoise(0,0.05,0.28,FT_LP,320,140,0.7,clampd(0.06+v*0.05,0,0.3),0);}  /* suit fabric and regolith as the legs drive */
static void sndFall(void){sndTone(0,0.004,0.4,70,28,0.8,0);sndNoise(0,0.004,0.5,FT_LP,420,90,0.7,0.7,0);sndNoise(0.12,0.05,0.5,FT_BP,1100,500,1.5,0.35,0);}
static void sndBreath(int in,double effort){const double d=lerp(1.25,0.55,effort),g=lerp(0.10,0.42,effort);
  if(in)sndNoise(0,d*0.55,d,FT_BP,760,1250,1.4,g,0);else sndNoise(0,d*0.25,d*1.15,FT_BP,620,360,1.1,g*1.1,0);}
static void sndQuindar(void){sndTone(0,0.004,0.25,2525,2525,0.05,0);sndTone(0.45,0.004,0.25,2475,2475,0.05,0);} /* Apollo's radio keying tones */
static void sndAlarm(void){sndTone(0,0.004,0.09,980,980,0.07,0);sndTone(0.13,0.004,0.09,980,980,0.07,0);}
static void auLayers(double fan,double wind,double windF,double jet){if(!SYN.ready||!SYN.running)return;
  pthread_mutex_lock(&SYN.mu);SYN.fanT=fan;SYN.windT=wind;SYN.windFT=windF;SYN.jetT=jet;SYN.outT=muted?0:0.8;pthread_mutex_unlock(&SYN.mu);}

/* =====================================================================
 *  ON FOOT (J): get out and walk on Mercury, Earth, the Moon, Mars, Ceres
 *
 *  Gravity is worked out where you stand, from the body's GM, shape, J2 and
 *  spin (Ceres: 0.262 m/s2 at its equator, 0.287 at the poles). Everything
 *  else about getting around follows from that number:
 *   - A walk is an inverted pendulum, so above v = sqrt(g*leg) the ground
 *     cannot hold you down. People change to a run at about Froude number
 *     v2/(g*leg) = 0.5, which is the pace used here.
 *   - A jump is the Samozino squat-jump model: the push fades with speed
 *     (F = F0(1 - v/V0), F0 33 N per kg of body, V0 3 m/s mean).
 *   - Boots grip with friction MU, and friction needs weight. Hops do not
 *     cheat it: a landing grips harder, but averaged over the flight the push
 *     is still m*g, so speeding up, slowing down and turning are all limited
 *     to MU*g. On Ceres that is 0.16 m/s2.
 *   - In the air your spin is what you left the ground with. Swinging the arms
 *     can hold off a slow one; anything faster and you land on your face.
 *  The suit, the friction, the run costs and the tumbling odds are estimates.
 * ===================================================================== */
#define NW 5
#define LEG 0.92   /* hip to sole, m */
#define MU 0.6     /* boot on loose ground */
#define BODYKG 80.0
#define COMH 1.0
typedef struct{int b;const char*name;double air,J2,RJ,relief,crat,rock;float alb[3],alb2[3];}WDef; /* air density kg/m3, J2 and its radius */
static const WDef WD[NW]={
  {MERCURY,"MERCURY",0,5.03e-5,2440,1.15,1.0,0.30,{124,115,105},{94,88,82}},
  {EARTH,"EARTH",1.2,1.08262545e-3,6378.137,0.7,0,0.10,{88,124,52},{136,122,74}},
  {MOON,"THE MOON",0,2.033e-4,1738,1.0,1.0,0.26,{136,133,128},{104,102,99}},
  {MARS,"MARS",0.016,1.96045e-3,3396.19,0.8,0.35,0.55,{186,108,66},{134,82,56}},
  {CERES,"CERES",0,2.6499e-2,470,1.0,0.9,0.32,{86,84,82},{60,59,60}}};
static const uint32_t WCOL[NW]={0xffd9b26a,0xff6fb4ff,0xffe8e8e8,0xffff8a5a,0xff8ff0c0}; /* stripe on each world's suit */
typedef struct{const char*name;double kg,stroke,joint,vmax,auth,crawl;}SuitDef; /* mass, push-off stroke m, joint work J/m, top lope, arm-swing control rad/s, crawl m/s */
static const SuitDef SUIT[2]={{"NICE SUIT",50,0.35,40,4.5,0.26,0.6},{"APOLLO SUIT",80,0.12,250,2.6,0.13,0.25}};
static int suit=0;
static int onFoot=0,here=4,five=0,firstPerson=0,jetsOn=0,lampOn=0,trackOn=1;
static double camD=5.5,camYaw=0,camPitch=-0.12;

/* ---- the numbers ---- */
static void normalPoint(int b,const double*n,double*pr){ /* body-frame surface point (km) where the ellipsoid's normal is n */
  const double a=BD[b].Req,c=BD[b].Rpol,k=sqrt(a*a*(n[0]*n[0]+n[1]*n[1])+c*c*n[2]*n[2]);set3(pr,a*a*n[0]/k,a*a*n[1]/k,c*c*n[2]/k);}
static double gravAt(int w,const double*n){ /* m/s2, spin taken off */
  const WDef*q=&WD[w];double pr[3];normalPoint(q->b,n,pr);const double r=len3(pr),s=pr[2]/r,P2=(3*s*s-1)/2,om=BD[q->b].Wd*DEG/86400,k=q->RJ/r;
  return 1000*(BD[q->b].GM/(r*r)*(1-3*q->J2*k*k*P2)-om*om*r*(1-s*s));}
static double gravMid(int w){const double n[3]={sqrt(0.5),0,sqrt(0.5)};return gravAt(w,n);} /* at 45 degrees */
static double kgAll(void){return BODYKG+SUIT[suit].kg;}
static double jumpV(double g,double effort){ /* take-off speed, m/s */
  const double f=33.0*BODYKG/kgAll(),s=SUIT[suit].stroke*effort;if(f<=g||s<=0)return 0;
  const double b=2*s*f/6,c=2*s*(f-g);return (-b+sqrt(b*b+4*c))/2;}
static double walkV(double g){return mind(suit?1.1:1.5,sqrt(0.5*maxd(g,0)*LEG));}
static double floatV(double g){return sqrt(maxd(g,0)*LEG);}
static double runCost(double g){return 0.39*kgAll()*g+SUIT[suit].joint;} /* J per metre */
static double runV(double g){return mind(SUIT[suit].vmax,1000/runCost(g));}   /* as fast as 1 kW of effort carries you */
static double lopeUp(double g){const double q=1-mind(1,g/9.81),h=0.03+0.12*q*q;return sqrt(2*g*h);} /* take-off speed of an easy lope */
static void walkTable(void){
  for(suit=0;suit<2;suit++){
    printf("%s (%.0f kg man + %.0f kg suit), at 45 degrees latitude\n",SUIT[suit].name,BODYKG,SUIT[suit].kg);
    printf("%-9s %7s %7s | %6s %7s %6s | %7s %7s | %8s %8s | %9s %9s | %8s\n","","g m/s2","weighs","walk","floats","lope","jump","in air","to lope","distance","1km walk","1km lope","escape");
    for(int w=0;w<NW;w++){const double g=gravMid(w),v=jumpV(g,1),vr=runV(g),aa=mind(MU*g,3.2),ta=vr/aa; /* friction or legs, whichever gives out first */
      const double T=1000/vr+ta; /* speeding up and slowing down cost v/2a each */
      printf("%-9s %7.3f %5.0f N | %6.2f %7.2f %6.2f | %5.2f m %5.1f s | %6.1f s %6.1f m | %5.0f min %5.1f min | %5.0f m/s\n",WD[w].name,g,g*kgAll(),walkV(g),floatV(g),vr,
        v*v/2/g,2*v/g,ta,vr*vr/2/aa,1000/walkV(g)/60,T/60,sqrt(2*BD[WD[w].b].GM/BD[WD[w].b].Req)*1000);}
    puts("");}
  suit=0;}

/* ---- where you stand ---- */
static double fE[3],fN[3],fU[3];   /* east, north, up where you are, in the body's own frame; carried along as you walk */
static double wE[3],wN[3],wU[3];   /* the same in the world frame, this frame */
static double siteR=1e6;           /* radius of curvature, m */
static double sunL[3]={0,0,1},sunI=1,sunEl=0.5; /* Sun in local e,n,u; brightness after eclipses; elevation */
static double sunDist=1;           /* AU */
static uint32_t seed=1;static double spawnYaw=0,padH=0;
static int hideBody=-1;            /* renderScene leaves this one out: you are standing on it */

/* ---- ground: rolling noise, craters in four sizes, rocks; metres, flat-earth e,n (the curve is added when drawing) ---- */
static inline float hash2f(int x,int y,uint32_t s){uint32_t h=(uint32_t)x*374761393u+(uint32_t)y*668265263u+s*1442695041u;h=(h^(h>>13))*1274126177u;h^=h>>16;return (float)h*(1.f/4294967296.f);}
static float vn2(double x,double y,uint32_t s){const int xi=(int)floor(x),yi=(int)floor(y);const float fx=(float)(x-xi),fy=(float)(y-yi),u=fx*fx*(3-2*fx),v=fy*fy*(3-2*fy);
  const float a=hash2f(xi,yi,s),b=hash2f(xi+1,yi,s),c=hash2f(xi,yi+1,s),d=hash2f(xi+1,yi+1,s);const float p=a+(b-a)*u,q=c+(d-c)*u;return p+(q-p)*v;}
static inline void vn2d(double x,double y,uint32_t s,double*gx,double*gy){ /* slope of vn2, straight from its four corners */
  const int xi=(int)floor(x),yi=(int)floor(y);const float fx=(float)(x-xi),fy=(float)(y-yi),u=fx*fx*(3-2*fx),v=fy*fy*(3-2*fy),a=hash2f(xi,yi,s),b=hash2f(xi+1,yi,s),c=hash2f(xi,yi+1,s),d=hash2f(xi+1,yi+1,s);
  *gx=((b-a)*(1-v)+(d-c)*v)*6*fx*(1-fx);*gy=((c-a)*(1-u)+(d-b)*u)*6*fy*(1-fy);}
static double craterField(double e,double n,double minL){
  static const double DC[4]={9,42,190,900};double h=0;const double cr=WD[here].crat;if(cr<=0)return 0;
  for(int k=0;k<4;k++){const double D=DC[k],cs=D*2.4;if(D<minL*3)continue;const int ci=(int)floor(e/cs),cj=(int)floor(n/cs);
    for(int j=cj-1;j<=cj+1;j++)for(int i=ci-1;i<=ci+1;i++){const uint32_t s=seed+900u+(uint32_t)k*7u;if(hash2f(i,j,s)>0.55*cr)continue;
      const double r=D*(0.22+0.28*hash2f(i,j,s+1)),x0=(i+0.2+0.6*hash2f(i,j,s+2))*cs,y0=(j+0.2+0.6*hash2f(i,j,s+3))*cs,q=hyp2(e-x0,n-y0)/r;if(q>2.4)continue;
      const double worn=0.25+0.75*hash2f(i,j,s+4),dep=0.36*r*worn,rim=0.08*r*worn; /* fresh ones are a fifth as deep as they are wide */
      h+=q<1?(rim+dep)*q*q-dep:rim*(exp(-(q-1)*3.2)-0.0113*(q-1)/1.4);}}
  return h;}
static double groundRaw(double e,double n,double minL){
  const double rl=WD[here].relief;double big=0,small=0;int k=0;
  for(double L=4096;L>=0.5;L*=0.5,k++){if(L<2*minL)break;const double a=rl*0.034*pow(L,0.97)*(vn2(e/L+k*17.3,n/L-k*9.1,seed+(uint32_t)k)-0.5);if(L>2)big+=a;else small+=a;}
  big+=craterField(e,n,minL);
  if(WD[here].b==MARS&&minL<1.2)small+=0.05*sin(TAU*(e*0.86+n*0.5+5*vn2(e/23,n/23,seed+77))/3.4)*vn2(e/60,n/60,seed+78); /* wind ripples */
  const double w=smooth(13,42,hyp2(e,n));return lerp(padH,big,w)+small;} /* a level pad where you start */
/* nested grids round you: 0.25 m cells out to 8 m, doubling twelve times to 32 km */
#define TN 64
#define TL 13
static float tH[TL][TN+1][TN+1],tO[TL][TN+1][TN+1],tT[TL][TN+1][TN+1],tGx[TL][TN+1][TN+1],tGy[TL][TN+1][TN+1],tB[TL][TN+1][TN+1],tA[TL][TN+1][TN+1]; /* height, with rocks, shadow top, slopes, bent height, tint */
static int tcx[TL],tcy[TL],tValid=0;
static inline double tStep(int k){return 0.25*(double)(1<<k);}
/* rocks (trees on Earth): two hashed scatters, small and big */
typedef struct{double e,n,r;uint32_t h;}Rock;
static const double RCELL[2]={3.0,24.0};
static int rockAt(int big,int i,int j,Rock*o){const uint32_t s=seed+(big?501u:401u);double p=WD[here].rock;if(big)p=WD[here].b==EARTH?0.35:p*0.7;
  if(hash2f(i,j,s)>p)return 0;const double c=RCELL[big],f=hash2f(i,j,s+1);
  o->r=big?(WD[here].b==EARTH?0.2+0.14*f:0.7+1.9*f*f*f):0.07+0.36*f*f*f;o->e=(i+0.15+0.7*hash2f(i,j,s+2))*c;o->n=(j+0.15+0.7*hash2f(i,j,s+3))*c;o->h=(uint32_t)(hash2f(i,j,s+4)*4294967040.0);
  return hyp2(o->e,o->n)>(big?17:3.5);}
#define ROCKH 0.75
static double landerE=0,landerN=0;
static double occluder(double e,double n,double h,double step){ /* ground with the rocks, crowns and lander on it, for shadows */
  double o=h;if(step>2.1)return o;
  for(int big=step>0.6?1:0;big<2;big++){const double c=RCELL[big];const int ci=(int)floor(e/c),cj=(int)floor(n/c);
    for(int j=cj-1;j<=cj+1;j++)for(int i=ci-1;i<=ci+1;i++){Rock r;if(!rockAt(big,i,j,&r))continue;
      if(big&&WD[here].b==EARTH){const double H=r.r*26,q=hyp2(e-r.e,n-r.n)/(r.r*7);if(q<1)o=maxd(o,h+H*(1-0.75*q));continue;}
      const double q=hyp2(e-r.e,n-r.n)/r.r;if(q<1)o=maxd(o,h+r.r*ROCKH*sqrt(1-q*q));}}
  return o;}
static double tintAt(double e,double n){return smooth(0.3,0.72,0.5*vn2(e/37,n/37,seed+30)+0.3*vn2(e/7,n/7,seed+31)+0.2*vn2(e/240,n/240,seed+32));}
static void terrainCenter(double e,double n){
  static float nh[TN+1][TN+1],no[TN+1][TN+1],na[TN+1][TN+1];
  for(int k=0;k<TL;k++){const double s=tStep(k);const int cx=2*(int)floor(e/(2*s)+0.5),cy=2*(int)floor(n/(2*s)+0.5);if(tValid&&cx==tcx[k]&&cy==tcy[k])continue;
    const int dx=cx-tcx[k],dy=cy-tcy[k];
    for(int j=0;j<=TN;j++)for(int i=0;i<=TN;i++){const int oi=i+dx,oj=j+dy;
      if(tValid&&oi>=0&&oj>=0&&oi<=TN&&oj<=TN){nh[j][i]=tH[k][oj][oi];no[j][i]=tO[k][oj][oi];na[j][i]=tA[k][oj][oi];continue;}
      const double x=(cx+i-TN/2)*s,y=(cy+j-TN/2)*s,h=groundRaw(x,y,s);nh[j][i]=(float)h;no[j][i]=(float)occluder(x,y,h,s);na[j][i]=(float)tintAt(x,y);}
    memcpy(tH[k],nh,sizeof nh);memcpy(tO[k],no,sizeof no);memcpy(tA[k],na,sizeof na);tcx[k]=cx;tcy[k]=cy;
    for(int j=0;j<=TN;j++)for(int i=0;i<=TN;i++){const int a=i>0?i-1:0,b=i<TN?i+1:TN,c=j>0?j-1:0,d=j<TN?j+1:TN;
      tGx[k][j][i]=(nh[j][b]-nh[j][a])/(float)((b-a)*s);tGy[k][j][i]=(nh[d][i]-nh[c][i])/(float)((d-c)*s);}}
  tValid=1;}
static inline int tLevel(double e,double n,double*fi,double*fj){ /* finest grid with e,n inside, and where in it */
  for(int k=0;k<TL;k++){const double s=tStep(k),x=e/s-tcx[k]+TN/2,y=n/s-tcy[k]+TN/2;if(x>=0&&y>=0&&x<TN&&y<TN){*fi=x;*fj=y;return k;}}
  return -1;}
static inline double bil(float g[TN+1][TN+1],double x,double y){const int i=(int)x,j=(int)y;const double u=x-i,v=y-j;
  return (g[j][i]*(1-u)+g[j][i+1]*u)*(1-v)+(g[j+1][i]*(1-u)+g[j+1][i+1]*u)*v;}
/* height of the ground as drawn (the same two triangles per cell) */
static double meshH(double e,double n){
  const double s=0.25,x=e/s,y=n/s;const int i=(int)floor(x),j=(int)floor(y);const double u=x-i,v=y-j;double h[4];
  const int a=i-tcx[0]+TN/2,b=j-tcy[0]+TN/2;
  if(tValid&&a>=0&&b>=0&&a<TN&&b<TN){h[0]=tH[0][b][a];h[1]=tH[0][b][a+1];h[2]=tH[0][b+1][a];h[3]=tH[0][b+1][a+1];}
  else for(int q=0;q<4;q++)h[q]=groundRaw((i+(q&1))*s,(j+(q>>1))*s,s);
  return u>v?h[0]+(h[1]-h[0])*u+(h[3]-h[1])*v:h[0]+(h[3]-h[2])*u+(h[2]-h[0])*v;}
static double gkN[2];static int gkRock;   /* what groundH found: the way out of the rock you ran into */
static double groundH(double e,double n){
  double g=meshH(e,n);gkRock=0;
  for(int big=0;big<2;big++){const double c=RCELL[big];const int ci=(int)floor(e/c),cj=(int)floor(n/c);
    for(int j=cj-1;j<=cj+1;j++)for(int i=ci-1;i<=ci+1;i++){Rock r;if(!rockAt(big,i,j,&r))continue;const double dx=e-r.e,dy=n-r.n,d=hyp2(dx,dy);if(d>=r.r)continue;
      const double h=meshH(r.e,r.n)+(big&&WD[here].b==EARTH?9:r.r*ROCKH*sqrt(1-d*d/(r.r*r.r)));if(h>g){g=h;gkRock=1;gkN[0]=d>1e-6?dx/d:1;gkN[1]=d>1e-6?dy/d:0;}}}
  {const double dx=e-landerE,dy=n-landerN,d=hyp2(dx,dy);if(d<2.3){g=maxd(g,padH+4);gkRock=1;gkN[0]=dx/maxd(d,1e-6);gkN[1]=dy/maxd(d,1e-6);}}
  return g;}
static void slopeAt(double e,double n,double*gx,double*gy){const double q=0.45;*gx=(meshH(e+q,n)-meshH(e-q,n))/(2*q);*gy=(meshH(e,n+q)-meshH(e,n-q))/(2*q);}

/* ---- dust: every grain flies the parabola its world gives it ---- */
typedef struct{double p[3],v[3],t,life,sz,g,air;}Dust;
#define MAXDUST 900
static Dust dust[MAXDUST];static int nDust=0;
static void dustAdd(const double*p,const double*v,double g,double air,double sz){if(nDust>=MAXDUST)return;Dust*d=&dust[nDust++];memcpy(d->p,p,sizeof d->p);memcpy(d->v,v,sizeof d->v);d->t=0;d->life=mind(40,2.6*maxd(v[2],0.1)/g+0.3);d->sz=sz;d->g=g;d->air=air;}
static void dustKick(double e,double n,double u,double hit,const double*drift,double g,double air){
  const int c=(int)clampd(4+hit*9,3,26);for(int i=0;i<c;i++){const double a=rnd(0,TAU),s=rnd(0.15,0.75)*(0.35+0.5*hit);const double p[3]={e+cos(a)*0.12,n+sin(a)*0.12,u+0.02},v[3]={cos(a)*s+drift[0]*0.35,sin(a)*s+drift[1]*0.35,rnd(0.2,0.9)*(0.3+0.45*hit)};
    dustAdd(p,v,g,air,rnd(0.012,0.035));}}
static void dustStep(double dt){int j=0;for(int i=0;i<nDust;i++){Dust*d=&dust[i];d->t+=dt;d->v[2]-=d->g*dt;if(d->air>0)for(int k=0;k<3;k++)d->v[k]*=exp(-dt*d->air*7);
    for(int k=0;k<3;k++)d->p[k]+=d->v[k]*dt;if(d->t>d->life||(d->v[2]<0&&d->p[2]<meshH(d->p[0],d->p[1])))continue;if(i!=j)dust[j]=*d;j++;}nDust=j;}
typedef struct{float e,n,c,s,left;}Print;
#define MAXPRINT 1200
static Print prints[MAXPRINT];static int nPrints=0;
static void printAdd(double e,double n,double yaw,int left){Print*p=&prints[nPrints++%MAXPRINT];p->e=(float)e;p->n=(float)n;p->c=(float)cos(yaw);p->s=(float)sin(yaw);p->left=(float)left;}

/* ---- the man ---- */
enum{ST_STAND,ST_PUSH,ST_AIR,ST_DOWN};
static const char*STN[]={"WALKING","PUSHING OFF","IN THE AIR","DOWN"};
typedef struct{
  int w;double g,air;                /* the world whose gravity this one feels */
  double p[3],v[3],yaw;              /* p: where the soles are (e,n,u), m */
  int st;double stT,tc,vIn,vOut,dv[2],dep,dep0;int both,crawling,running;
  double tilt[2],om[2],mill;         /* lean e,n (rad), spin left over from the push (rad/s), how hard the arms are going */
  double squat,charge,held,ru;       /* crouch depth m, jump charge 0..1 */
  double foot[2][3],from[2][3],ph;int lead;
  double airT,u0,apex,x0[2],lastAir,lastApex,lastLen;
  double dist,watts,breath,gas,getup;int steps,falls,breathIn;
}Man;
static Man man[NW];
typedef struct{double wx,wy,jz;int run,jump,crawl;}Ctl;
static char toastS[96];static double toastT=0;
static void toast(const char*s){snprintf(toastS,sizeof toastS,"%s",s);toastT=2.8;}
#define JETN 60.0  /* N; cold nitrogen, Isp 70 s */
static double footT=0;static double nowT(void){return footT;}
static double footH(const Man*m,double e,double n){const double h=groundH(e,n);return h>m->p[2]+0.35?m->p[2]:h;} /* where a sole can rest: ground or rock, not a cliff */
static double mSlope(const Man*m){double a,b;slopeAt(m->p[0],m->p[1],&a,&b);return m->v[0]*a+m->v[1]*b;}
static void manReset(Man*m,int w,double e,double n){memset(m,0,sizeof*m);m->w=w;m->g=gravMid(w);m->air=WD[w].air;m->p[0]=e;m->p[1]=n;m->p[2]=m->ru=meshH(e,n);m->yaw=spawnYaw;m->gas=10;
  for(int i=0;i<2;i++){const double s=i?0.13:-0.13;m->foot[i][0]=e+cos(m->yaw)*s;m->foot[i][1]=n-sin(m->yaw)*s;m->foot[i][2]=meshH(m->foot[i][0],m->foot[i][1]);memcpy(m->from[i],m->foot[i],sizeof m->foot[i]);}}
static void startPush(Man*m,double vIn,double vOut,double tx,double ty,double tc,int both,double ge){
  m->st=ST_PUSH;m->stT=0;m->tc=tc;m->vIn=vIn;m->vOut=vOut;m->both=both;m->dep0=0;
  double dx=tx-m->v[0],dy=ty-m->v[1];const double l=hyp2(dx,dy),grip=MU*(vIn+vOut+ge*tc),legs=3.2*(tc+2*vOut/maxd(ge,0.05)),lim=mind(grip,legs); /* what friction allows, what legs can do */
  if(l>lim){dx*=lim/l;dy*=lim/l;}m->dv[0]=dx;m->dv[1]=dy;
  m->dep=clampd((vIn>0.2?vIn:vOut)*tc*0.34,0.03,0.42);}
static void jumpNow(Man*m,const Ctl*c,double vIn,double ge,int loud){
  const double vj=jumpV(maxd(ge,0),m->charge),wl=mind(1,hyp2(c->wx,c->wy)),th=wl>0.1?30*DEG:0;
  const double up=vj*cos(th),fw=vj*sin(th)/maxd(wl,1e-9);m->squat=maxd(m->squat,0.02);
  startPush(m,vIn,up,0,0,clampd(2*SUIT[suit].stroke*maxd(m->charge,0.2)/maxd(vj,0.4),0.12,0.6),1,ge);
  m->dv[0]=wl>0.1?c->wx*fw:0;m->dv[1]=wl>0.1?c->wy*fw:0;m->dep0=m->squat;m->held=0;m->charge=0;if(loud)sndPush(vj);}
static void fallDown(Man*m,int loud,const char*why){m->st=ST_DOWN;m->stT=0;m->falls++;m->getup=1.2+1.3/sqrt(maxd(m->g,0.12))+2.6*kgAll()*m->g/785;m->held=m->charge=0;
  if(loud){sndFall();if(why)toast(why);}}
static void plant(Man*m,int f,double hit,int loud){double*q=m->foot[f];q[2]=footH(m,q[0],q[1]);m->steps++;if(WD[here].b!=EARTH&&!gkRock)printAdd(q[0],q[1],m->yaw,f);
  if(loud)sndBoot(hit,m->air>1?1:m->air>0?0.12:0,f?0.5:-0.5);if(hit>0.05&&WD[here].b!=EARTH)dustKick(q[0],q[1],q[2],hit,m->v,m->g,m->air);}
static void manStep(Man*m,const Ctl*c,double dt,int loud){
  const SuitDef*S=&SUIT[suit];const double mt=kgAll(),wl=hyp2(c->wx,c->wy);double jx=0,jy=0,jz=0;
  if(jetsOn&&m->gas>0){const double a=JETN/mt;jz=c->jz*a;if(m->st==ST_AIR){jx=c->wx*a;jy=c->wy*a;}const double f=hyp3(jx,jy,jz)*mt;m->gas=maxd(0,m->gas-f*dt/(70*9.81));}
  const double ge=m->g-jz;double vh=hyp2(m->v[0],m->v[1]),want=110;
  m->stT+=dt;m->crawling=0;
  if(m->st!=ST_DOWN){const double ty=wl>0.1?atan2(c->wx,c->wy):(firstPerson?camYaw:m->yaw),d=remainder(ty-m->yaw,TAU),rt=(m->st==ST_AIR?0.9:mind(6,2.5+2.5*sqrt(m->g/3)))*dt;m->yaw+=clampd(d,-rt,rt);}
  if(m->st==ST_STAND&&ge<=0){m->st=ST_AIR;m->airT=0;m->u0=m->apex=m->p[2];m->x0[0]=m->p[0];m->x0[1]=m->p[1];m->both=1;}
  if(m->st==ST_STAND){
    m->running=0;const double vW=walkV(ge),vC=floatV(ge);
    if(c->jump){m->held+=dt;m->charge=mind(1,m->held/maxd(0.45,1.05*sqrt(2*S->stroke/ge)));} /* you cannot squat faster than you fall */
    else if(m->held>0){jumpNow(m,c,0,ge,loud);return;}
    const int crawl=c->crawl&&!c->jump;m->crawling=crawl;
    if(!crawl&&c->run&&wl>0.1&&!c->jump){startPush(m,0,lopeUp(ge),c->wx*runV(m->g),c->wy*runV(m->g),0.42,0,ge);m->running=1;m->ph=0;return;}
    if(!crawl&&vh>vC*1.12+0.05){startPush(m,0,lopeUp(ge)*0.6,0,0,0.35,0,ge);m->running=1;return;} /* too fast to walk it off: keep hopping, shed speed at each touch */
    const double sp=crawl?S->crawl:c->jump?vW*0.25:vW,tx=c->wx*sp,ty=c->wy*sp,am=crawl?1.2:mind(2.6,MU*ge*0.85);
    double dx=tx-m->v[0],dy=ty-m->v[1];const double l=hyp2(dx,dy);if(l>am*dt){dx*=am*dt/l;dy*=am*dt/l;}m->v[0]+=dx;m->v[1]+=dy;
    const double k=mind(1,dt*4);for(int i=0;i<2;i++){m->tilt[i]+=(clampd((i?dy:dx)/dt/maxd(ge,0.1),-0.35,0.35)*(l>1e-9?1:0)-m->tilt[i])*k;m->om[i]=0;}
    m->squat+=((crawl?0.34:m->charge*S->stroke)-m->squat)*mind(1,dt*(crawl?4:14));
    vh=hyp2(m->v[0],m->v[1]);want+=vh*(crawl?500:0.22*mt*ge+S->joint);
  }else if(m->st==ST_PUSH){
    const double f=dt/m->tc,s=clampd(m->stT/m->tc,0,1);m->v[0]+=m->dv[0]*f;m->v[1]+=m->dv[1]*f;vh=hyp2(m->v[0],m->v[1]);
    m->squat=m->dep0>0?m->dep0*(1-s*s):m->dep*sin(M_PI*s);
    const double lx=m->dv[0]/maxd(0.1,m->vIn+m->vOut+ge*m->tc),ly=m->dv[1]/maxd(0.1,m->vIn+m->vOut+ge*m->tc),k=mind(1,dt*7);m->tilt[0]+=(lx*0.8-m->tilt[0])*k;m->tilt[1]+=(ly*0.8-m->tilt[1])*k;
    want+=m->running?runCost(m->g)*vh:400;
    if(m->stT>=m->tc){m->squat=0;
      if(m->vOut>0.02){const double push=hyp3(m->dv[0],m->dv[1],m->vOut);m->st=ST_AIR;m->stT=0;m->airT=0;m->v[2]=m->vOut+mSlope(m);m->u0=m->apex=m->p[2];m->x0[0]=m->p[0];m->x0[1]=m->p[1];
        for(int i=0;i<2;i++)m->om[i]=m->om[i]*0.2+gauss()*0.037*push; /* nobody pushes exactly through their own middle */
        if(!m->both){m->lead=1-m->lead;m->steps++;}}
      else{m->st=ST_STAND;m->stT=0;}}
  }else if(m->st==ST_AIR){
    m->airT+=dt;m->v[0]+=jx*dt;m->v[1]+=jy*dt;m->v[2]-=ge*dt;
    if(m->air>0){const double sp=len3(m->v),k=0.5*m->air*0.8*sp/mt*dt;for(int i=0;i<3;i++)m->v[i]*=1-k;}
    const double au=jetsOn?0.8:S->auth;double mill=0;for(int i=0;i<2;i++){const double co=clampd(-m->om[i]-1.5*m->tilt[i],-au,au);m->tilt[i]+=(m->om[i]+co)*dt;mill+=fabs(co)/au;}
    if(jetsOn)for(int i=0;i<2;i++)m->om[i]*=exp(-dt*1.5);
    m->mill+=(mind(1,mill*0.8)-m->mill)*mind(1,dt*3);if(m->p[2]>m->apex)m->apex=m->p[2];
    if(c->jump){m->held+=dt;m->charge=mind(1,m->held/0.5);}else m->held=m->charge=0;
    m->squat+=((m->both?0.10:0.04)-m->squat)*mind(1,dt*4);want+=200*m->mill;
  }else{ /* DOWN */
    const double l=hyp2(m->v[0],m->v[1]),f=mind(l,MU*m->g*dt);if(l>1e-9){m->v[0]-=m->v[0]/l*f;m->v[1]-=m->v[1]/l*f;}
    const double s=m->stT/m->getup,tl=hyp2(m->tilt[0],m->tilt[1]);double dir[2]={sin(m->yaw),cos(m->yaw)};if(tl>0.05){dir[0]=m->tilt[0]/tl;dir[1]=m->tilt[1]/tl;}
    const double tgt=s<0.6?1.45:1.45*(1-smooth(0.6,1,s)),k=mind(1,dt*(s<0.6?2.2*sqrt(maxd(m->g,0.25)):9));for(int i=0;i<2;i++)m->tilt[i]+=(dir[i]*tgt-m->tilt[i])*k;
    m->squat+=((s<0.6?0.30:0.30*(1-smooth(0.6,1,s)))-m->squat)*mind(1,dt*6);want=450;
    if(s>=1&&hyp2(m->v[0],m->v[1])<maxd(0.1,floatV(m->g))){m->st=ST_STAND;m->stT=0;m->tilt[0]=m->tilt[1]=m->om[0]=m->om[1]=0;}}
  /* sideways: rocks are walls until you are above them, and something to kick off */
  {const double ne=m->p[0]+m->v[0]*dt,nn=m->p[1]+m->v[1]*dt,h=groundH(ne,nn);
    if(gkRock&&h-m->p[2]>(m->st==ST_AIR?0.15:0.38)){const double vn=m->v[0]*gkN[0]+m->v[1]*gkN[1];
      if(vn<0){m->v[0]-=gkN[0]*vn;m->v[1]-=gkN[1]*vn;
        if(c->jump&&(m->st==ST_AIR||m->st==ST_STAND)){const double vj=jumpV(0,0.7);m->v[0]+=gkN[0]*vj;m->v[1]+=gkN[1]*vj;m->v[2]=maxd(m->v[2],vj*0.25);m->held=m->charge=0;
          if(m->st==ST_STAND){m->st=ST_AIR;m->airT=0;m->both=1;m->u0=m->apex=m->p[2];m->x0[0]=m->p[0];m->x0[1]=m->p[1];}if(loud){sndPush(vj);toast("KICKED OFF THE ROCK");}}}
      m->p[0]+=gkN[0]*0.01;m->p[1]+=gkN[1]*0.01;}
    else{m->p[0]=ne;m->p[1]=nn;}}
  m->dist+=hyp2(m->v[0],m->v[1])*dt;
  const double hg=groundH(m->p[0],m->p[1]);
  if(m->st==ST_AIR){m->p[2]+=m->v[2]*dt;m->ru+=(m->p[2]-m->ru)*mind(1,dt*25);
    if(m->p[2]<=hg&&m->v[2]<mSlope(m)+0.02){double gx,gy;slopeAt(m->p[0],m->p[1],&gx,&gy);const double nl=1/hyp3(gx,gy,1),n[3]={-gx*nl,-gy*nl,nl},vn=maxd(0,-dot3(m->v,n));
      m->p[2]=hg;for(int i=0;i<3;i++)m->v[i]+=n[i]*vn;m->lastAir=m->airT;m->lastApex=m->apex-m->u0;m->lastLen=hyp2(m->p[0]-m->x0[0],m->p[1]-m->x0[1]);
      vh=hyp2(m->v[0],m->v[1]);const double tl=hyp2(m->tilt[0],m->tilt[1]);
      for(int f=0;f<2;f++)if(m->both||f==m->lead){m->foot[f][0]=m->p[0]+cos(m->yaw)*(f?0.13:-0.13)+m->v[0]*0.06;m->foot[f][1]=m->p[1]-sin(m->yaw)*(f?0.13:-0.13)+m->v[1]*0.06;plant(m,f,vn,loud);if(m->both)m->steps--;}
      if(m->both)m->steps++;
      if(tl>0.62){fallDown(m,loud,"SPUN TOO FAR: LANDED ON YOUR FACE");return;}
      if(vn>7.5){fallDown(m,loud,"THAT WAS A HARD LANDING");return;}
      for(int i=0;i<2;i++)m->om[i]*=0.2;
      if(c->jump&&m->charge>0.05){jumpNow(m,c,vn,ge,loud);}
      else if(c->run&&wl>0.1){startPush(m,vn,lopeUp(maxd(ge,0.02)),c->wx*runV(m->g),c->wy*runV(m->g),clampd(0.7/maxd(vh,1.2),0.16,0.45),0,ge);m->running=1;}
      else if(vh>floatV(ge)*1.12+0.05){startPush(m,vn,lopeUp(maxd(ge,0.02))*0.6,0,0,clampd(0.7/maxd(vh,1.2),0.16,0.45),0,ge);m->running=1;}
      else{startPush(m,vn,0,c->wx*walkV(ge),c->wy*walkV(ge),clampd(0.55/maxd(vn,0.6),0.14,0.6),m->both,ge);m->running=0;}}
  }else{
    const double ub=m->p[2]+m->v[2]*dt-0.5*ge*dt*dt,vb=m->v[2]-ge*dt;
    if(hg>=ub||m->st==ST_DOWN||m->crawling){m->p[2]=hg;m->v[2]=mSlope(m);}
    else if(ub-hg>0.07){m->st=ST_AIR;m->stT=0;m->airT=0;m->both=0;m->u0=m->apex=m->p[2];m->x0[0]=m->p[0];m->x0[1]=m->p[1];m->p[2]=ub;m->v[2]=vb;} /* the ground dropped away faster than you fall */
    else{m->p[2]=ub;m->v[2]=vb;}
    m->ru+=(m->p[2]-m->ru)*mind(1,dt*16);}
  /* feet */
  const double sy=sin(m->yaw),cy=cos(m->yaw);vh=hyp2(m->v[0],m->v[1]);
  if(m->st==ST_STAND){
    const double Fr=vh*vh/(maxd(ge,0.05)*LEG),sl=m->crawling?0.5:clampd(0.5*LEG*2.3*pow(maxd(Fr,0.01),0.3),0.22,0.85); /* Alexander's stride length rule */
    double off=0;for(int f=0;f<2;f++){const double s=f?0.13:-0.13;off=maxd(off,hyp2(m->foot[f][0]-m->p[0]-cy*s,m->foot[f][1]-m->p[1]+sy*s));}
    const int mv=vh>0.04||off>0.16;if(mv||m->ph>0){const int f=m->lead;const double s=f?0.13:-0.13,pace=vh>0.04?vh/sl:1.1*mind(1,sqrt(m->g/3)+0.3);m->ph+=pace*dt;
      const double q=smooth(0,1,m->ph),ax=m->p[0]+cy*s+m->v[0]/maxd(vh,1e-6)*(vh>0.04?sl*0.5:0),ay=m->p[1]-sy*s+m->v[1]/maxd(vh,1e-6)*(vh>0.04?sl*0.5:0);
      m->foot[f][0]=lerp(m->from[f][0],ax,q);m->foot[f][1]=lerp(m->from[f][1],ay,q);m->foot[f][2]=footH(m,m->foot[f][0],m->foot[f][1])+(0.05+0.05*mind(1,m->g/5))*sin(M_PI*clampd(m->ph,0,1));
      if(m->ph>=1){plant(m,f,m->crawling?0.02:0.05+0.5*vh*mind(1,m->g/4),loud);m->lead=1-f;m->ph=mv?0:-1e-9;memcpy(m->from[m->lead],m->foot[m->lead],sizeof m->foot[0]);}}
  }else if(m->st==ST_AIR||m->st==ST_PUSH){
    const double tl=ge>0.01?(m->v[2]+sqrt(maxd(0,m->v[2]*m->v[2]+2*ge*maxd(0,m->p[2]-hg))))/ge:9,tot=m->airT+tl,s=m->st==ST_AIR?clampd(m->airT/maxd(tot,0.05),0,1):0,tu=m->both?0.22*sin(M_PI*s):0;
    for(int f=0;f<2;f++){if(m->st==ST_PUSH&&(m->both||f==m->lead))continue;const double sd=f?0.13:-0.13;double fw,up;
      if(m->both){fw=0.10*sin(M_PI*s);up=tu;}
      else if(f==m->lead){fw=lerp(-0.42,0.34,smooth(0,0.75,s));up=0.30*sin(M_PI*clampd(s*1.1,0,1));if(m->st==ST_PUSH){fw=-0.4;up=0.2;}}
      else{fw=lerp(-0.1,-0.45,smooth(0,0.5,s))+(m->st==ST_PUSH?0.3:0);up=0.10+0.16*s;}
      const double t[3]={m->p[0]+cy*sd+sy*fw,m->p[1]-sy*sd+cy*fw,m->p[2]+up};for(int k=0;k<3;k++)m->foot[f][k]+=m->v[k]*dt+(t[k]-m->foot[f][k]-m->v[k]*dt)*mind(1,dt*9);}
    for(int f=0;f<2;f++)memcpy(m->from[f],m->foot[f],sizeof m->foot[f]);m->ph=0;
  }else for(int f=0;f<2;f++){const double s=f?0.13:-0.13;m->foot[f][0]+=(m->p[0]+cy*s-m->foot[f][0])*mind(1,dt*5);m->foot[f][1]+=(m->p[1]-sy*s-m->foot[f][1])*mind(1,dt*5);m->foot[f][2]=footH(m,m->foot[f][0],m->foot[f][1]);memcpy(m->from[f],m->foot[f],sizeof m->foot[f]);m->ph=0;}
  if(m->st!=ST_AIR)m->mill*=exp(-dt*3);
  m->watts+=(want-m->watts)*mind(1,dt/4);const double ef=clampd((m->watts-110)/900,0,1);m->breath+=dt*lerp(13,42,ef)/60*2;
  if(m->breath>=1){m->breath-=1;m->breathIn=!m->breathIn;if(loud)sndBreath(m->breathIn,ef);}
}

/* ---- getting out, changing world, getting back in ---- */
static int worldOf(int b){for(int w=0;w<NW;w++)if(WD[w].b==b)return w;return -1;}
static void frameUp(void){toWorld(WD[here].b,fE,wE);toWorld(WD[here].b,fN,wN);toWorld(WD[here].b,fU,wU);}
static void footCamera(void);
static void footLand(int w){ /* pick a spot: morning light, dry land on Earth, Earth in the sky on the Moon; or right under the ship if it is close */
  here=w;const int b=WD[w].b;double s[3],S[3],best[3]={0,0,1},bs=-1e9,cu[3]={-REL[b][0],-REL[b][1],-REL[b][2]};sub3(REL[SUN],REL[b],s);sunDist=len3(s)/AU;norm3(s);toBody(b,s,S);norm3(S);
  static uint8_t*cls=NULL;if(b==EARTH&&!cls){cls=malloc(1024*512);earthClasses(cls);}
  double q[3]={-S[1],S[0],0},r[3];if(len3(q)<1e-6)set3(q,1,0,0);norm3(q);cross3(S,q,r);
  double E[3]={0,0,0};if(b==MOON){double e[3];sub3(REL[EARTH],REL[MOON],e);norm3(e);toBody(b,e,E);norm3(E);}
  for(int el=20;el<=44;el+=4)for(int i=0;i<180;i++){const double a=TAU*i/180,c=cos(el*DEG),z=sin(el*DEG);double n[3];for(int k=0;k<3;k++)n[k]=S[k]*z+(q[k]*cos(a)+r[k]*sin(a))*c;
    double sc=-0.02*abs(el-27)-0.6*fabs(n[2]);if(b==MOON){const double ee=asin(clampd(dot3(n,E),-1,1))/DEG;sc+=ee<8?-3+0.02*ee:-0.05*fabs(ee-10.5);}
    if(b==EARTH){const double la=asin(n[2]),lo=atan2(n[1],n[0]);const int x=clampi((int)((lo+M_PI)/TAU*1024),0,1023),y=clampi((int)((M_PI/2-la)/M_PI*512),0,511);sc+=cls[y*1024+x]==1?0:-5;}
    if(sc>bs){bs=sc;memcpy(best,n,sizeof best);}}
  if(camFrame==b&&!onFoot&&surfAlt(b,REL[b])<BD[b].Req*0.25){double o[3];toBody(b,cu,o);const double k=BD[b].Req/BD[b].Rpol;o[2]*=k*k;norm3(o);if(dot3(o,S)>0.12)memcpy(best,o,sizeof best);}
  memcpy(fU,best,sizeof fU);const double Z[3]={0,0,1};cross3(Z,fU,fE);if(len3(fE)<1e-6)set3(fE,1,0,0);norm3(fE);cross3(fU,fE,fN);norm3(fN);
  siteR=meanR(b)*1000;seed=(uint32_t)(1000+w*131)+(uint32_t)(int)(fU[0]*40)*17u+(uint32_t)(int)(fU[2]*40)*29u;
  double pad=0;padH=0;{double big=0;int k=0;for(double L=4096;L>2;L*=0.5,k++)big+=WD[here].relief*0.034*pow(L,0.97)*(vn2(k*17.3,-k*9.1,seed+(uint32_t)k)-0.5);pad=big;}padH=pad;
  frameUp();const double sa=atan2(dot3(s,wE),dot3(s,wN));spawnYaw=sa+2.35; /* Sun behind one shoulder */
  if(b==MOON){const double ea=atan2(dot3(E,fE),dot3(E,fN))+0.12;if(fabs(remainder(ea-sa,TAU))>1.2)spawnYaw=ea;} /* face the Earth */
  landerE=sin(spawnYaw-0.5)*17;landerN=cos(spawnYaw-0.5)*17;
  tValid=0;nDust=nPrints=0;terrainCenter(0,0);
  for(int i=0;i<NW;i++){const int ww=five?i:w;const double off=five?(i-2)*2.4:0;manReset(&man[i],ww,cos(spawnYaw)*off,-sin(spawnYaw)*off);if(ww==w)man[i].g=gravAt(w,fU);}
  if(!five)man[w]=man[0];
  camYaw=spawnYaw+(five?0.35:-0.08);camPitch=five?-0.16:-0.15;target=b;
  set3(camOff,0,0,0);camFrame=b;footCamera();
  char t[96];snprintf(t,sizeof t,"%s   g = %.*f m/s2",WD[w].name,man[w].g<1?3:2,man[w].g);toast(t);
}
static void footIn(int b){const int w=worldOf(b);if(w<0){snprintf(toastS,sizeof toastS,"NO WALKING ON %s: TRY MERCURY, EARTH, MOON, MARS OR CERES",BD[b].name);toastT=2.8;return;}
  if(touring)tourStop();
  issRide=jumping=cruising=faceTarget=0;set3(vel,0,0,0);setZoom(1);audioInit();footLand(w);onFoot=1;sndQuindar();}
static void footOut(void){if(!onFoot)return;onFoot=0;hideBody=-1;toastT=0;target=WD[here].b;auLayers(0,0,300,0);double o[3];parkOffset(target,o);camFrame=target;memcpy(camOff,o,sizeof o);placeCamera();
  memcpy(CF,REL[target],sizeof CF);norm3(CF);set3(CU,0,0,1);orthoCam();}
static void footFive(void){five=!five;if(five)camD=maxd(camD,11);else camD=mind(camD,5.5);footLand(here);if(five)toast("FIVE WORLDS AT ONCE: ONE SET OF KEYS");}

/* ---- camera ---- */
static double lF[3],lR[3],lU[3],cP[3];  /* camera axes and place in local e,n,u */
static double bendAt(double de,double dn){return (de*de+dn*dn)/(2*siteR);}
static void footCamera(void){
  const Man*m=&man[here];double pv[3]={m->p[0],m->p[1],m->ru+1.25};double D=camD;
  if(five){double lo=1e30,hi=-1e30,mu[3]={0,0,0};for(int i=0;i<NW;i++){for(int k=0;k<3;k++)mu[k]+=(k==2?man[i].ru:man[i].p[k])/NW;lo=mind(lo,man[i].ru);hi=maxd(hi,man[i].ru);}
    pv[0]=mu[0];pv[1]=mu[1];pv[2]=(lo+hi)/2+1.1;}
  set3(lF,sin(camYaw)*cos(camPitch),cos(camYaw)*cos(camPitch),sin(camPitch));set3(lR,cos(camYaw),-sin(camYaw),0);cross3(lR,lF,lU);
  if(five)for(int i=0;i<NW;i++){/* back off until everyone, feet to label, is in the picture */
    const double q[3]={man[i].p[0]-pv[0],man[i].p[1]-pv[1],man[i].ru+1.0-pv[2]},f=dot3(q,lF);D=maxd(D,maxd((fabs(dot3(q,lR))+1.0)*FOC/(HW*0.86),(fabs(dot3(q,lU))+1.5)*FOC/(HH*0.80))-f);}
  if(firstPerson&&!five){const double tx=m->tilt[0],ty=m->tilt[1];cP[0]=pv[0]+sin(m->yaw)*0.1+tx*1.5;cP[1]=pv[1]+cos(m->yaw)*0.1+ty*1.5;cP[2]=m->ru+1.66-m->squat-0.75*(tx*tx+ty*ty);}
  else{for(int k=0;k<3;k++)cP[k]=pv[k]-lF[k]*D;const double h=meshH(cP[0],cP[1])+0.35;if(cP[2]<h)cP[2]=h;}
  /* hand the engine the same camera in world coordinates, so the sky is the real one */
  const int b=WD[here].b;double pr[3],w0[3];normalPoint(b,fU,pr);toWorld(b,pr,w0);const double e=cP[0]-m->p[0],n=cP[1]-m->p[1];
  for(int k=0;k<3;k++){camOff[k]=w0[k]+(wE[k]*e+wN[k]*n+wU[k]*cP[2])*1e-3;CF[k]=wE[k]*lF[0]+wN[k]*lF[1]+wU[k]*lF[2];CR[k]=wE[k]*lR[0]+wN[k]*lR[1]+wU[k]*lR[2];CU[k]=wE[k]*lU[0]+wN[k]*lU[1]+wU[k]*lU[2];}
  placeCamera();}
static Ctl footCtl(void){Ctl c;const double fw=K[KW]-K[KS],sd=K[KD]-K[KA],l=maxd(1,hyp2(fw,sd));c.wx=(sin(camYaw)*fw+cos(camYaw)*sd)/l;c.wy=(cos(camYaw)*fw-sin(camYaw)*sd)/l;c.run=K[KSHIFT];c.jump=K[KSPACE];c.crawl=K[KC];c.jz=K[KR]-K[KF];return c;}
static void footUpdate(double dt){
  footT+=dt;const int b=WD[here].b;hideBody=b;const double a=dt*1.6;camYaw+=(K[KRIGHT]-K[KLEFT])*a;camPitch=clampd(camPitch+(K[KUP]-K[KDOWN])*a,-1.35,1.45);
  const Ctl c=footCtl();const Man*me=&man[here];const double p0=me->p[0],p1=me->p[1];
  int n=(int)ceil(dt*240);if(n<1)n=1;
  for(int i=0;i<n;i++)for(int w=0;w<NW;w++)if(five||w==here)manStep(&man[w],&c,dt/n,w==here);
  dustStep(dt);terrainCenter(me->p[0],me->p[1]);
  {const double de=(me->p[0]-p0)/siteR,dn=(me->p[1]-p1)/siteR;double o[3]={fU[0],fU[1],fU[2]};madd3(fU,fE,de);madd3(fU,fN,dn);madd3(fE,o,-de);madd3(fN,o,-dn);norm3(fU);madd3(fE,fU,-dot3(fE,fU));norm3(fE);cross3(fU,fE,fN);} /* you have walked round the curve a little */
  man[here].g=gravAt(here,fU);
  frameUp();footCamera();double s[3]={REL[SUN][0],REL[SUN][1],REL[SUN][2]};sunDist=len3(s)/AU;norm3(s);set3(sunL,dot3(s,wE),dot3(s,wN),dot3(s,wU));sunEl=asin(clampd(sunL[2],-1,1));
  const double o[3]={0,0,0};sunI=sunVisible(o,b,-2);
  static double alarm=0;alarm-=dt;if(me->st==ST_AIR&&hyp2(me->tilt[0],me->tilt[1])>0.5&&alarm<0){sndAlarm();alarm=1.2;}
  const double gust=0.6+0.4*sin(nowT()*0.5)+0.25*sin(nowT()*1.7);const int jet=jetsOn&&me->gas>0&&(c.jz!=0||(me->st==ST_AIR&&hyp2(c.wx,c.wy)>0.1));
  auLayers(0.020,b==EARTH?0.10*gust:b==MARS?0.022*gust:0,b==EARTH?380:210,jet?0.16:0);
  if(toastT>0)toastT-=dt;curSpeed=len3(me->v)/1000;nearAlt=0;nearBody=b;
}

/* =====================================================================
 *  ON FOOT: drawing. The scanline rasterizer lays down the ground, rocks and
 *  men with a z-buffer and a triangle id per pixel; a threaded pass then
 *  lights every pixel (both renderers; RAYTRACE adds per-pixel ground detail
 *  and softer light). Shadows: one sweep down-sun across the height grids,
 *  plus rays against the men's limbs.
 * ===================================================================== */
typedef struct{float n[3],c[3];uint8_t kind;}TriRec; /* 2 rock, 3 suit, 4 visor, 5 print, 6 glowing */
enum{TK_ROCK=2,TK_SUIT,TK_VISOR,TK_PRINT,TK_GLOW};
static TriRec*tr=NULL;static int nTr=0,capTr=0;
typedef struct{double a[3],b[3],r;}Cap;typedef struct{double c[3],R;int i0,n;}CapG;
static Cap caps[160];static int nCaps=0;static CapG capg[16];static int nCapg=0;
static void camV(const double*p,double*o){ /* local point -> camera space, with the world's curve */
  const double e=p[0]-cP[0],n=p[1]-cP[1],u=p[2]-bendAt(e,n)-cP[2];o[0]=e*lR[0]+n*lR[1]+u*lR[2];o[1]=e*lU[0]+n*lU[1]+u*lU[2];o[2]=e*lF[0]+n*lF[1]+u*lF[2];}
static int recNew(const double*n,const double*c,int kind){if(nTr>=capTr){capTr=capTr?capTr*2:8192;tr=realloc(tr,sizeof(TriRec)*(size_t)capTr);}TriRec*t=&tr[nTr];for(int k=0;k<3;k++){t->n[k]=(float)n[k];t->c[k]=(float)c[k];}t->kind=(uint8_t)kind;return nTr++;}
static void triL(const double*a,const double*b,const double*c,const double*col,int kind,int two){
  double u[3],v[3],n[3],w[3];sub3(b,a,u);sub3(c,a,v);cross3(u,v,n);norm3(n);sub3(a,cP,w);if(dot3(n,w)>0){if(!two)return;for(int k=0;k<3;k++)n[k]=-n[k];}
  double q[3][3];camV(a,q[0]);camV(b,q[1]);camV(c,q[2]);if(q[0][2]<NEAR&&q[1][2]<NEAR&&q[2][2]<NEAR)return;
  curTri=recNew(n,col,kind);for(int i=0;i<3;i++){double*o=CV+i*VS;memcpy(o,q[i],sizeof q[i]);o[3]=o[4]=o[5]=0;o[6]=1;}tri3();}
static void quadL(const double*a,const double*b,const double*c,const double*d,const double*col,int kind,int two){triL(a,b,c,col,kind,two);triL(a,c,d,col,kind,two);}
static void basis(const double*ax,double*u,double*v){double t[3]={0,0,1};if(fabs(ax[2])>0.9)set3(t,1,0,0);cross3(t,ax,u);norm3(u);cross3(ax,u,v);}
static void limb(const double*a,const double*b,double ra,double rb,int seg,const double*col,int capsToo){
  double ax[3],u[3],v[3];sub3(b,a,ax);norm3(ax);basis(ax,u,v);double P[2][9][3];
  for(int i=0;i<=seg;i++){const double t=TAU*i/seg,c=cos(t),s=sin(t);for(int k=0;k<3;k++){P[0][i][k]=a[k]+(u[k]*c+v[k]*s)*ra;P[1][i][k]=b[k]+(u[k]*c+v[k]*s)*rb;}}
  for(int i=0;i<seg;i++){quadL(P[0][i],P[0][i+1],P[1][i+1],P[1][i],col,TK_SUIT,0);triL(a,P[0][i+1],P[0][i],col,TK_SUIT,0);triL(b,P[1][i],P[1][i+1],col,TK_SUIT,0);}
  if(capsToo&&nCaps<160){Cap*q=&caps[nCaps++];memcpy(q->a,a,sizeof q->a);memcpy(q->b,b,sizeof q->b);q->r=(ra+rb)/2;}}
static void boxL(const double*c,const double*x,const double*y,const double*z,double hx,double hy,double hz,const double*col,int kind){
  double P[8][3];for(int i=0;i<8;i++)for(int k=0;k<3;k++)P[i][k]=c[k]+x[k]*(i&1?hx:-hx)+y[k]*(i&2?hy:-hy)+z[k]*(i&4?hz:-hz);
  static const int F[6][4]={{0,2,3,1},{4,5,7,6},{0,1,5,4},{2,6,7,3},{0,4,6,2},{1,3,7,5}};for(int f=0;f<6;f++)quadL(P[F[f][0]],P[F[f][1]],P[F[f][2]],P[F[f][3]],col,kind,0);}
static void capAdd(const double*a,const double*b,double r){if(nCaps>=160)return;Cap*q=&caps[nCaps++];memcpy(q->a,a,sizeof q->a);memcpy(q->b,b,sizeof q->b);q->r=r;}
static void groupBegin(void){if(nCapg<16)capg[nCapg].i0=nCaps;}
static void groupEnd(void){if(nCapg>=16)return;CapG*g=&capg[nCapg];g->n=nCaps-g->i0;if(g->n<=0)return;set3(g->c,0,0,0);for(int i=0;i<g->n;i++)for(int k=0;k<3;k++)g->c[k]+=(caps[g->i0+i].a[k]+caps[g->i0+i].b[k])/(2*g->n);
  g->R=0;for(int i=0;i<g->n;i++){const Cap*q=&caps[g->i0+i];double d[3];sub3(q->a,g->c,d);g->R=maxd(g->R,len3(d)+q->r);sub3(q->b,g->c,d);g->R=maxd(g->R,len3(d)+q->r);}nCapg++;}
static void elbow(const double*a,const double*b,double l1,double l2,const double*hint,double*mid,double*end){ /* two-bone joint, bending toward hint */
  double d[3];sub3(b,a,d);double l=len3(d);const double mx=(l1+l2)*0.999;if(l>mx){for(int k=0;k<3;k++)d[k]*=mx/l;l=mx;}if(l<0.08)l=0.08;for(int k=0;k<3;k++)end[k]=a[k]+d[k];norm3(d);
  const double x=(l1*l1-l2*l2+l*l)/(2*l),h=sqrt(maxd(0,l1*l1-x*x));double p[3];const double q=dot3(hint,d);for(int k=0;k<3;k++)p[k]=hint[k]-d[k]*q;norm3(p);for(int k=0;k<3;k++)mid[k]=a[k]+d[k]*x+p[k]*h;}
static void drawMan(const Man*m,int isMe){
  static const double WHITE[3]={226,226,220},GREY[3]={128,130,134},DARK[3]={62,64,70},GOLD[3]={255,196,84};
  const uint32_t wc=WCOL[m->w];const double ST[3]={(double)((wc>>16)&255),(double)((wc>>8)&255),(double)(wc&255)};
  const double f0[3]={sin(m->yaw),cos(m->yaw),0},r0[3]={cos(m->yaw),-sin(m->yaw),0};
  /* up along the body: the lean turns it */
  double up[3]={0,0,1},tl=hyp2(m->tilt[0],m->tilt[1]);if(tl>1e-4){const double s=sin(tl)/tl;set3(up,m->tilt[0]*s,m->tilt[1]*s,cos(tl));}
  double crawlK=0;if(m->crawling)crawlK=clampd(m->squat/0.34,0,1);if(crawlK>0){double t[3]={up[0]+f0[0]*2.6*crawlK,up[1]+f0[1]*2.6*crawlK,up[2]};norm3(t);memcpy(up,t,sizeof up);}
  double f[3],r[3];{const double q=dot3(f0,up);for(int k=0;k<3;k++)f[k]=f0[k]-up[k]*q;norm3(f);cross3(f,up,r);norm3(r);}
  /* hips: over the feet on the ground, about the middle in the air */
  double hip[3];if(m->st==ST_AIR)for(int k=0;k<3;k++)hip[k]=(k==2?m->ru+COMH:m->p[k])-up[k]*(0.10+m->squat*0.3);
  else{const double h=LEG-0.015-m->squat*(m->st==ST_DOWN?2.0:1.0)*(m->crawling?0.8:1),bob=m->st==ST_STAND?0.03*fabs(sin(M_PI*m->ph))*mind(1,hyp2(m->v[0],m->v[1])*2):0;for(int k=0;k<3;k++)hip[k]=(k==2?m->ru:m->p[k])+up[k]*(m->crawling||m->st==ST_DOWN?0:maxd(h,0.3));
    if(m->crawling||m->st==ST_DOWN)hip[2]=m->ru+maxd(h,0.28);hip[2]+=bob-0.015;}
  double ch[3],hd[3],nk[3];for(int k=0;k<3;k++){ch[k]=hip[k]+up[k]*0.34;nk[k]=hip[k]+up[k]*0.56;hd[k]=hip[k]+up[k]*0.73+f[k]*0.03;}
  groupBegin();const int hideTop=isMe&&firstPerson&&!five;
  if(!hideTop){
    boxL(ch,r,f,up,0.23,0.15,0.25,WHITE,TK_SUIT);double pk[3],ba[3];for(int k=0;k<3;k++){pk[k]=ch[k]-f[k]*0.26+up[k]*0.0;ba[k]=ch[k]+f[k]*0.17+up[k]*0.03;}
    boxL(pk,r,f,up,0.20,0.12,0.28,WHITE,TK_SUIT);boxL(ba,r,f,up,0.11,0.04,0.08,GREY,TK_SUIT);
    double sb[3];for(int k=0;k<3;k++)sb[k]=pk[k]+up[k]*0.285;boxL(sb,r,f,up,0.203,0.123,0.02,ST,TK_SUIT);double hb[3];for(int k=0;k<3;k++)hb[k]=hip[k]+up[k]*0.03;boxL(hb,r,f,up,0.185,0.125,0.085,WHITE,TK_SUIT);
    /* helmet: a faceted ball, gold where the visor is */
    double P[7][11][3];for(int j=0;j<7;j++)for(int i=0;i<=10;i++){const double a=M_PI*j/6,b=TAU*i/10;for(int k=0;k<3;k++)P[j][i][k]=hd[k]+(up[k]*cos(a)+(f[k]*cos(b)+r[k]*sin(b))*sin(a))*0.185;}
    for(int j=0;j<6;j++)for(int i=0;i<10;i++){const double a=M_PI*(j+0.5)/6,b=TAU*(i+0.5)/10;const int vis=cos(b)*sin(a)>0.52&&cos(a)>-0.62&&cos(a)<0.75;quadL(P[j][i],P[j][i+1],P[j+1][i+1],P[j+1][i],vis?GOLD:WHITE,vis?TK_VISOR:TK_SUIT,0);}}
  for(int s=-1;s<=1;s+=2){double b1[3],b2[3],c1[3],c2[3];for(int k=0;k<3;k++){b1[k]=ch[k]-f[k]*0.26+r[k]*s*0.09-up[k]*0.16;b2[k]=b1[k]+up[k]*0.32;c1[k]=hip[k]+r[k]*s*0.09;c2[k]=c1[k]+up[k]*0.46;}capAdd(b1,b2,0.11);capAdd(c1,c2,0.125);}capAdd(hd,hd,0.17);
  /* legs */
  for(int s=0;s<2;s++){double h[3],kn[3],an[3],ft[3],hint[3];const double sd=s?0.11:-0.11;for(int k=0;k<3;k++){h[k]=hip[k]+r[k]*sd;hint[k]=f[k]+up[k]*0.05;}
    memcpy(ft,m->foot[s],sizeof ft);ft[2]+=0.10;if(m->st==ST_AIR)for(int k=0;k<3;k++){/* the legs go round with a tumbling body */
      const double q=smooth(0.15,0.7,tl);double tf=hip[k]+r[k]*sd-up[k]*(LEG-0.16);ft[k]=lerp(ft[k],tf,q);}
    if(m->st==ST_DOWN||m->crawling)for(int k=0;k<3;k++){double tf=hip[k]+r[k]*sd*1.4-up[k]*0.62;ft[k]=k==2?maxd(m->ru+0.1,tf):tf;}
    elbow(h,ft,0.415,0.405,hint,kn,an);limb(h,kn,0.105,0.085,6,WHITE,1);limb(kn,an,0.085,0.075,6,WHITE,1);
    double kb[3]={kn[0],kn[1],kn[2]};boxL(kb,r,f,up,0.075,0.085,0.05,GREY,TK_SUIT);
    const double lift=m->foot[s][2]-meshH(m->foot[s][0],m->foot[s][1]);double bf[3]={f0[0],f0[1],0},bu[3]={0,0,1};if(m->st==ST_AIR||lift>0.03||m->st==ST_DOWN||m->crawling){for(int k=0;k<3;k++){bf[k]=f[k]*0.95-up[k]*0.25;}norm3(bf);double br[3];cross3(bf,up,br);norm3(br);cross3(br,bf,bu);}
    double bc[3],br2[3];cross3(bf,bu,br2);for(int k=0;k<3;k++)bc[k]=an[k]+bf[k]*0.055-bu[k]*0.045;boxL(bc,br2,bf,bu,0.062,0.155,0.052,DARK,TK_SUIT);}
  /* arms: swing against the legs, reach out when landing, windmill against a spin */
  const double vh=hyp2(m->v[0],m->v[1]),sw=m->st==ST_STAND?sin(M_PI*m->ph)*(m->lead?1:-1)*mind(0.5,vh*0.5):m->st==ST_AIR&&!m->both?(m->lead?0.35:-0.35):0;
  const double rise=m->st==ST_AIR&&m->both?0.55:m->st==ST_PUSH&&m->both?0.35:0.06,tm=nowT()*7.5;
  for(int s=0;s<2;s++){double sh[3],el[3],ha[3],hint[3],t[3];const double sg=s?1:-1;for(int k=0;k<3;k++)sh[k]=ch[k]+r[k]*0.275*sg+up[k]*0.17;
    const double wa=tm*sg+(s?0:M_PI),q=m->mill*smooth(0.15,0.7,m->mill);
    for(int k=0;k<3;k++){const double rest=f[k]*(0.24+sw*sg*0.6)+r[k]*sg*(0.14+rise*0.45)-up[k]*(0.40-rise*0.75),wind=(f[k]*cos(wa)+up[k]*sin(wa))*0.5+r[k]*sg*0.18;t[k]=sh[k]+lerp(rest,wind,q);hint[k]=-up[k]*0.7-f[k]*0.5+r[k]*sg*0.5;}
    if(m->crawling||m->st==ST_DOWN){const double ps=m->crawling?0.22*sin(M_PI*(m->ph+(s==m->lead?0:1))):0;for(int k=0;k<2;k++)t[k]=sh[k]+f0[k]*(0.30+ps)+r0[k]*sg*0.06;t[2]=m->ru+0.06;}
    boxL(sh,r,f,up,0.075,0.10,0.095,WHITE,TK_SUIT);elbow(sh,t,0.30,0.30,hint,el,ha);limb(sh,el,0.085,0.07,6,WHITE,1);limb(el,ha,0.07,0.055,6,WHITE,1);double hc[3];for(int k=0;k<3;k++)hc[k]=ha[k];boxL(hc,r,f,up,0.045,0.055,0.055,GREY,TK_SUIT);
    double bd[3],bx[3];for(int k=0;k<3;k++){bd[k]=lerp(sh[k],el[k],0.45);bx[k]=lerp(sh[k],el[k],0.62);}limb(bd,bx,0.088,0.086,6,ST,0);}
  if(m->crawling)for(int s=0;s<2;s++){/* a hand pick in each glove */
    const double ps=0.22*sin(M_PI*(m->ph+(s==m->lead?0:1)));double a[3],b[3];for(int k=0;k<2;k++){a[k]=ch[k]+r0[k]*0.33*(s?1:-1)+f0[k]*(0.42+ps);b[k]=a[k]+f0[k]*0.1;}a[2]=m->ru+0.26;b[2]=m->ru-0.05;limb(a,b,0.014,0.006,4,DARK,0);}
  groupEnd();}
/* icosahedron and octahedron for rocks and crowns */
static void lumpL(const double*c,double rx,double ry,uint32_t h,double yaw,const double*col,int fine,double rough){
  static const double t=1.6180339887498949;static const double IV[12][3]={{-1,t,0},{1,t,0},{-1,-t,0},{1,-t,0},{0,-1,t},{0,1,t},{0,-1,-t},{0,1,-t},{t,0,-1},{t,0,1},{-t,0,-1},{-t,0,1}};
  static const uint8_t IF[20][3]={{0,11,5},{0,5,1},{0,1,7},{0,7,10},{0,10,11},{1,5,9},{5,11,4},{11,10,2},{10,7,6},{7,1,8},{3,9,4},{3,4,2},{3,2,6},{3,6,8},{3,8,9},{4,9,5},{2,4,11},{6,2,10},{8,6,7},{9,8,1}};
  static const double OV[6][3]={{1,0,0},{-1,0,0},{0,1,0},{0,-1,0},{0,0,1},{0,0,-1}};static const uint8_t OF[8][3]={{0,2,4},{2,1,4},{1,3,4},{3,0,4},{2,0,5},{1,2,5},{3,1,5},{0,3,5}};
  double P[12][3];const int nv=fine?12:6,nf=fine?20:8;const double cy=cos(yaw),sy=sin(yaw);
  for(int i=0;i<nv;i++){const double*v=fine?IV[i]:OV[i];const double q=(fine?1/1.902:1)*(1-rough*hash2f(i,(int)(h>>8),h&255)),x=v[0]*q*rx,y=v[1]*q*rx;P[i][0]=c[0]+x*cy-y*sy;P[i][1]=c[1]+x*sy+y*cy;P[i][2]=c[2]+v[2]*q*ry;}
  for(int i=0;i<nf;i++){const uint8_t*q=fine?IF[i]:OF[i];triL(P[q[0]],P[q[1]],P[q[2]],col,TK_ROCK,0);}}
static void drawRocks(void){
  for(int big=0;big<2;big++){const double c=RCELL[big],R=big?520:34;const int ci=(int)floor(cP[0]/c),cj=(int)floor(cP[1]/c),n=(int)(R/c);
    for(int j=cj-n;j<=cj+n;j++)for(int i=ci-n;i<=ci+n;i++){const double ex=(i+0.5)*c-cP[0],ey=(j+0.5)*c-cP[1],d=hyp2(ex,ey);if(d>R)continue;
      if(d>c*2&&(ex*lF[0]+ey*lF[1])<-c)continue;Rock r;if(!rockAt(big,i,j,&r)||r.r*FOC/maxd(d,1)<0.7)continue;
      double fi,fj;const int k=tLevel(r.e,r.n,&fi,&fj);if(k<0)continue;const double h=d<9?meshH(r.e,r.n):bil(tH[k],fi,fj),sh=0.8+0.35*((r.h>>4)&255)/255.0;
      if(big&&WD[here].b==EARTH){const double H=r.r*26;const double B[3]={96,74,52},L[3]={52*sh,96*sh,40*sh};double a[3]={r.e,r.n,h-0.3},b[3]={r.e,r.n,h+H*0.5};limb(a,b,r.r,r.r*0.5,5,B,0);
        double q[3]={r.e,r.n,h+H*0.55};lumpL(q,r.r*7.5,H*0.36,r.h,r.h*1e-6,L,d<220,0.22);q[2]=h+H*0.78;lumpL(q,r.r*5,H*0.26,r.h+9,r.h*2e-6,L,d<120,0.22);continue;}
      double col[3];for(int q=0;q<3;q++)col[q]=WD[here].b==EARTH?118*sh:lerp(WD[here].alb[q],WD[here].alb2[q],0.45)*sh*1.12;
      const double p[3]={r.e,r.n,h+0.02*r.r};lumpL(p,r.r*1.06,r.r*ROCKH*1.04,r.h,r.h*1e-6,col,d<r.r*70,0.24);}}}
static void drawProps(void){
  static const double RED[3]={214,60,44},WHT[3]={232,232,228},FOIL[3]={196,150,70},GR[3]={150,152,158},DK[3]={58,60,66},OR[3]={255,132,40};
  const double X[3]={1,0,0},Y[3]={0,1,0},Z[3]={0,0,1};
  if(hyp3(cP[0]-landerE,cP[1]-landerN,cP[2]-padH)<1500){ /* the ride down */
    groupBegin();const double h=meshH(landerE,landerN);double c[3]={landerE,landerN,h+1.75};boxL(c,X,Y,Z,1.55,1.55,0.55,FOIL,TK_SUIT);c[2]=h+3.15;boxL(c,X,Y,Z,1.05,1.05,0.85,WHT,TK_SUIT);c[2]=h+4.2;boxL(c,X,Y,Z,0.5,0.5,0.2,GR,TK_SUIT);
    const double w[3]={landerE+sin(spawnYaw+2.4)*0.1,landerN+cos(spawnYaw+2.4)*0.1-1.06,h+3.3};boxL(w,X,Y,Z,0.4,0.02,0.28,DK,TK_SUIT);
    for(int i=0;i<4;i++){const double a=M_PI/4+i*M_PI/2,x=cos(a),y=sin(a);const double t[3]={landerE+x*1.7,landerN+y*1.7,h+1.7},b[3]={landerE+x*3.0,landerN+y*3.0,h+0.06},k[3]={landerE+x*1.1,landerN+y*1.1,h+1.2};limb(t,b,0.07,0.06,5,GR,1);limb(k,b,0.04,0.04,4,GR,0);const double q[3]={b[0],b[1],h+0.04};boxL(q,X,Y,Z,0.34,0.34,0.04,FOIL,TK_SUIT);}
    const double a0[3]={landerE,landerN,h+1.8},a1[3]={landerE,landerN,h+3.3};capAdd(a0,a0,1.6);capAdd(a1,a1,1.2);groupEnd();}
  if(!trackOn)return;
  /* a 20 m pole banded every metre, and stakes every 10 m straight ahead */
  const double pe=sin(spawnYaw+0.30)*12,pn=cos(spawnYaw+0.30)*12,ph=meshH(pe,pn);groupBegin();
  if(hyp2(cP[0]-pe,cP[1]-pn)<900)for(int i=0;i<20;i++){const double a[3]={pe,pn,ph+i},b[3]={pe,pn,ph+i+1};const double r=i%5==4?0.085:0.06;limb(a,b,r,r,5,i%5==4?OR:i&1?RED:WHT,0);}
  {const double a[3]={pe,pn,ph},b[3]={pe,pn,ph+20};capAdd(a,b,0.07);}groupEnd();
  groupBegin();for(int i=1;i<=20;i++){const double e=sin(spawnYaw)*i*10+cos(spawnYaw)*4,n=cos(spawnYaw)*i*10-sin(spawnYaw)*4,d=hyp2(cP[0]-e,cP[1]-n);if(d>400)continue;const double h=meshH(e,n);const double a[3]={e,n,h-0.1},b[3]={e,n,h+(i%5?0.8:1.4)},q[3]={e+cos(spawnYaw)*0.17,n-sin(spawnYaw)*0.17,b[2]-0.11};
    limb(a,b,0.02,0.02,4,WHT,d<40);const double F[3]={sin(spawnYaw),cos(spawnYaw),0},Rr[3]={cos(spawnYaw),-sin(spawnYaw),0};boxL(q,Rr,F,Z,0.16,0.008,0.10,i%5?OR:RED,TK_SUIT);}groupEnd();}
static void drawPrints(void){const int n=nPrints<MAXPRINT?nPrints:MAXPRINT;const double C[3]={0,0,0};
  for(int i=0;i<n;i++){const Print*p=&prints[i];const double d=hyp2(p->e-cP[0],p->n-cP[1]);if(d>45)continue;
    for(int q=0;q<2;q++){const double a0=q?-0.12:-0.02,a1=q?-0.045:0.16,w=q?0.045:0.055;double P[4][3];static const int SG[4][2]={{0,-1},{1,-1},{1,1},{0,1}};
      for(int k=0;k<4;k++){const double al=SG[k][0]?a1:a0,s=SG[k][1]*w;P[k][0]=p->e+p->s*al+p->c*s;P[k][1]=p->n+p->c*al-p->s*s;P[k][2]=meshH(P[k][0],P[k][1])+0.006+d*0.0012;}
      quadL(P[0],P[3],P[2],P[1],C,TK_PRINT,1);}}}
static void drawGround(void){
  static double V[(TN+1)*(TN+1)][3];curTri=1;
  for(int k=0;k<TL;k++){const double s=tStep(k);
    for(int j=0;j<=TN;j++)for(int i=0;i<=TN;i++){double h=tH[k][j][i];const double e=(tcx[k]+i-TN/2)*s,n=(tcy[k]+j-TN/2)*s;
      if(k<TL-1&&(i==0||j==0||i==TN||j==TN)){const double s2=s*2,x=e/s2-tcx[k+1]+TN/2,y=n/s2-tcy[k+1]+TN/2;if(x>=0&&y>=0&&x<=TN-1e-9&&y<=TN-1e-9)h=bil(tH[k+1],x,y);} /* stitch to the coarser ring */
      const double de=e-cP[0],dn=n-cP[1],b=h-bendAt(de,dn);tB[k][j][i]=(float)b;const double u=b-cP[2];double*o=V[j*(TN+1)+i];
      o[0]=de*lR[0]+dn*lR[1]+u*lR[2];o[1]=de*lU[0]+dn*lU[1]+u*lU[2];o[2]=de*lF[0]+dn*lF[1]+u*lF[2];}
    int hx0=99,hx1=-1,hy0=99,hy1=-1;if(k>0){hx0=(tcx[k-1]-TN/2)/2-tcx[k]+TN/2;hx1=hx0+TN/2;hy0=(tcy[k-1]-TN/2)/2-tcy[k]+TN/2;hy1=hy0+TN/2;}
    for(int j=0;j<TN;j++)for(int i=0;i<TN;i++){if(i>=hx0&&i<hx1&&j>=hy0&&j<hy1)continue;const double*a=V[j*(TN+1)+i],*b=V[j*(TN+1)+i+1],*c=V[(j+1)*(TN+1)+i+1],*d=V[(j+1)*(TN+1)+i];
      if(a[2]<NEAR&&b[2]<NEAR&&c[2]<NEAR&&d[2]<NEAR)continue;
#define PUT(o,q) do{memcpy(CV+(o)*VS,q,sizeof(double)*3);CV[(o)*VS+3]=CV[(o)*VS+4]=CV[(o)*VS+5]=0;CV[(o)*VS+6]=1;}while(0)
      PUT(0,a);PUT(1,b);PUT(2,c);tri3();PUT(0,a);PUT(1,c);PUT(2,d);tri3();}}}
/* how high the shadow stands over each grid point: sweep away from the Sun, coarse grids first */
static void sweepShadows(void){
  const double h=hyp2(sunL[0],sunL[1]);if(h<1e-6){for(int k=0;k<TL;k++)for(int j=0;j<=TN;j++)for(int i=0;i<=TN;i++)tT[k][j][i]=-1e9f;return;}
  const double dx=sunL[0]/h,dy=sunL[1]/h,tn=sunL[2]/h;const int xm=fabs(dx)>=fabs(dy);const double mj=xm?dx:dy,mn=xm?dy:dx,fr=mn/fabs(mj);const int sg=mj>0?1:-1;
  for(int k=TL-1;k>=0;k--){const double s=tStep(k),drop=s/fabs(mj)*tn;
    for(int q=0;q<=TN;q++){const int a=sg>0?TN-q:q;for(int b=0;b<=TN;b++){const int i=xm?a:b,j=xm?b:a;double t=-1e9;const double nb=b+fr;const int na=a+sg;
        if(na>=0&&na<=TN&&nb>=0&&nb<=TN){const int b0=mind(nb,TN-1),b1=b0+1;const double w=nb-b0;
          const float T0=xm?tT[k][b0][na]:tT[k][na][b0],T1=xm?tT[k][b1][na]:tT[k][na][b1],O0=xm?tO[k][b0][na]:tO[k][na][b0],O1=xm?tO[k][b1][na]:tO[k][na][b1],H0=xm?tB[k][b0][na]-tH[k][b0][na]:tB[k][na][b0]-tH[k][na][b0],H1=xm?tB[k][b1][na]-tH[k][b1][na]:tB[k][na][b1]-tH[k][na][b1];
          t=lerp(maxd(T0,O0+H0),maxd(T1,O1+H1),w)-drop;}
        else if(k<TL-1){const double e=(tcx[k]+i-TN/2)*s,n=(tcy[k]+j-TN/2)*s,x=e/(2*s)-tcx[k+1]+TN/2,y=n/(2*s)-tcy[k+1]+TN/2;if(x>=0&&y>=0&&x<TN&&y<TN)t=bil(tT[k+1],x,y);}
        tT[k][j][i]=(float)maxd(t,-1e9);}}}}
/* soft shadow of the men and the props: how close the ray to the Sun passes to each limb */
static double limbShadow(const double*P){double lit=1;
  for(int g=0;g<nCapg;g++){const CapG*G=&capg[g];double d[3];sub3(G->c,P,d);const double t=dot3(d,sunL);if(t<-G->R)continue;const double q2=dot3(d,d)-t*t;if(q2>(G->R+0.3)*(G->R+0.3))continue;
    for(int i=G->i0;i<G->i0+G->n;i++){const Cap*c=&caps[i];double u[3],w[3];sub3(c->b,c->a,u);sub3(P,c->a,w);const double a=dot3(u,u),b=dot3(u,sunL),dd=dot3(u,w),ee=dot3(sunL,w),den=a-b*b;
      double sc=a>1e-9?(den>1e-9?clampd((dd-b*ee)/den,0,1):0.5):0;double tc=b*sc-ee;if(tc<0.02){if(tc<-0.3)continue;tc=0.02;}
      double q[3];for(int k=0;k<3;k++)q[k]=w[k]+sunL[k]*tc-u[k]*sc;const double m=len3(q),pen=0.012+tc*0.0093/maxd(sunDist,0.3);lit=mind(lit,smooth(-pen,pen,m-c->r));if(lit<=0)return 0;}}
  return lit;}
static double lampP[3],lampD[3],lampK=0;
static void skyColor(const double*d,double*o){ /* what the air adds to the stars, Sun and Moon behind it */
  set3(o,0,0,0);const int b=WD[here].b;if(WD[here].air<=0)return;const double day=smooth(-0.18,0.08,sunEl)*(0.35+0.65*sunI),c=dot3(d,sunL),u=maxd(d[2],0),hz=exp(-u*(b==EARTH?4.5:3.2)),low=smooth(0.35,0.0,sunEl);
  static const double EZ[3]={52,104,196},EH[3]={172,204,232},MZ[3]={146,104,72},MH[3]={214,170,122};
  for(int k=0;k<3;k++){double v=b==EARTH?lerp(EZ[k],EH[k],hz):lerp(MZ[k],MH[k],hz);const double g=pow(maxd(0,c),b==EARTH?24:14)*0.5+pow(maxd(0,c),200)*0.6;
    const double ec[3]={255,238,200},el[3]={255,150,70},mc[3]={214,204,196},ml[3]={150,176,214};v+=(b==EARTH?lerp(ec[k],el[k],low):lerp(mc[k],ml[k],low))*g*0.6;
    if(b==EARTH)v=lerp(v,(double[]){255,138,64}[k],low*hz*smooth(-0.4,1,c)*0.75);o[k]=v*day;}
  if(b==EARTH&&d[2]>0.02){const double q=1.0/(d[2]+0.06),x=d[0]*q*1.4+3.1,y=d[1]*q*1.4;const double n=0.5*vn2(x,y,seed+60)+0.27*vn2(x*2.1,y*2.1,seed+61)+0.15*vn2(x*4.3,y*4.3,seed+62)+0.08*vn2(x*9,y*9,seed+63),a=smooth(0.54,0.74,n)*smooth(0.02,0.12,d[2])*0.85;for(int k=0;k<3;k++)o[k]=lerp(o[k],(244-60*low*k*0.5)*day,a);}}
static void groundAlbedo(double e,double n,double*c){const WDef*q=&WD[here];double fi,fj;const int k=tLevel(e,n,&fi,&fj);const double t=k<0?0.5:bil(tA[k],fi,fj);for(int k=0;k<3;k++)c[k]=lerp(q->alb[k],q->alb2[k],t);}
static int fsNT=1;
static void*footShade(void*arg){const int k0=*(int*)arg;const int b=WD[here].b,rt=MODE==1;const double air=WD[here].air,day=smooth(-0.16,0.1,sunEl)*(0.3+0.7*sunI);
  double amb[3]={0.020,0.021,0.025},sc[3]={1.30,1.28,1.24},bnc=0.14*maxd(0,sunL[2])*sunI;
  if(b==EARTH){const double w=smooth(0,0.3,sunEl);set3(amb,0.26*day+0.01,0.31*day+0.012,0.40*day+0.018);set3(sc,1.06,lerp(0.62,1.0,w),lerp(0.35,0.90,w));bnc=0.10*day;}
  else if(b==MARS){set3(amb,0.30*day+0.01,0.23*day+0.01,0.17*day+0.01);set3(sc,0.96,0.88,0.78);bnc=0.10*day;}
  for(int k=0;k<3;k++)sc[k]*=sunI*(air>0?smooth(-0.02,0.12,sunEl):smooth(-0.006,0.006,sunEl));
  double gA[3];groundAlbedo(cP[0],cP[1],gA);const double fogD=b==EARTH?16000:b==MARS?11000:1e30,iF=1/FOC;
  for(int y=k0;y<H;y+=fsNT)for(int x=0;x<W;x++){const size_t i=(size_t)y*W+x;double d[3];const double sx=(x+0.5-HW)*iF,sy=(HH-y-0.5)*iF;for(int k=0;k<3;k++)d[k]=lF[k]+lR[k]*sx+lU[k]*sy;
    const double dl=len3(d);const int id=gid[i];
    if(id==0){if(air<=0)continue;for(int k=0;k<3;k++)d[k]/=dl;double s[3];skyColor(d,s);const uint32_t q=pix[i];pix[i]=PACK(clampd(((q>>16)&255)+s[0],0,255),clampd(((q>>8)&255)+s[1],0,255),clampd((q&255)+s[2],0,255));continue;}
    const double z=1/(double)zb[i],t=z*dl;double P[3],v[3],n[3],c[3],o[3];for(int k=0;k<3;k++){P[k]=cP[k]+d[k]*z;v[k]=-d[k]/dl;}
    int kind=id==1?1:tr[id].kind;double sh=1,fi=0,fj=0;const int lv=tLevel(P[0],P[1],&fi,&fj);
    if(kind==1||kind==TK_PRINT){const int kk=lv<0?TL-1:lv;if(lv<0){fi=clampd(P[0]/tStep(kk)-tcx[kk]+TN/2,0,TN-0.01);fj=clampd(P[1]/tStep(kk)-tcy[kk]+TN/2,0,TN-0.01);}
      double gx,gy,T;
      if(rt){gx=bil(tGx[kk],fi,fj);gy=bil(tGy[kk],fi,fj);T=bil(tT[kk],fi,fj)-bil(tB[kk],fi,fj);const double ed=mind(mind(fi,fj),mind(TN-fi,TN-fj));
        if(kk<TL-1&&ed<8){const double s2=tStep(kk+1),x2=P[0]/s2-tcx[kk+1]+TN/2,y2=P[1]/s2-tcy[kk+1]+TN/2,w2=smooth(8,0,ed);if(x2>=0&&y2>=0&&x2<TN&&y2<TN){gx=lerp(gx,bil(tGx[kk+1],x2,y2),w2);gy=lerp(gy,bil(tGy[kk+1],x2,y2),w2);}}
        /* the detail below the grid, down to what a pixel can hold */
        const double foot=t*iF*1.6;double L=tStep(kk);for(int q=0;q<4&&L>foot*2;q++,L*=0.45){const double am=WD[here].relief*0.09*mind(1,L/(foot*4)),il=1/L;double ax,ay;vn2d(P[0]*il,P[1]*il,seed+80u+(uint32_t)q,&ax,&ay);gx+=ax*am;gy+=ay*am;}}
      else{const int ii=(int)fi,jj=(int)fj;const double s=tStep(kk);const float h0=tH[kk][jj][ii],h1=tH[kk][jj][ii+1],h2=tH[kk][jj+1][ii],h3=tH[kk][jj+1][ii+1];if(fi-ii>fj-jj){gx=(h1-h0)/s;gy=(h3-h1)/s;}else{gx=(h3-h2)/s;gy=(h2-h0)/s;}T=bil(tT[kk],fi,fj)-bil(tB[kk],fi,fj);}
      const double nl=1/hyp3(gx,gy,1);set3(n,-gx*nl,-gy*nl,nl);const double soft=0.05+0.25*tStep(kk)*(rt?1:0.6);sh=1-smooth(-soft*0.2,soft,T);
      {const double tt=bil(tA[kk],fi,fj);for(int k=0;k<3;k++)c[k]=lerp(WD[here].alb[k],WD[here].alb2[k],tt);}if(rt){const double g=0.86+0.28*vn2(P[0]*9,P[1]*9,seed+50);const double w=mind(1,12/(t+1));for(int k=0;k<3;k++)c[k]*=lerp(1,g,w);}
      if(kind==TK_PRINT)for(int k=0;k<3;k++)c[k]*=0.58;}
    else{for(int k=0;k<3;k++){n[k]=tr[id].n[k];c[k]=tr[id].c[k];}if(lv>=0)sh=1-smooth(0,0.06+0.2*tStep(lv),bil(tT[lv],fi,fj)-P[2]-(kind==TK_ROCK?0.25*tStep(lv)+0.05:0));}
    const double nl=dot3(n,sunL),nv=maxd(0.02,dot3(n,v));
    if(nl>0&&sh>0&&t<260){double Q[3];const double of=kind>=TK_SUIT&&kind<=TK_VISOR?0.05:0.01;for(int k=0;k<3;k++)Q[k]=P[k]+n[k]*of;sh*=limbShadow(Q);}
    double dif=maxd(0,nl);if((kind<=TK_ROCK||kind==TK_PRINT)&&air<=0){ /* regolith: bright when the Sun is behind you, flat toward the limb */
      const double cp=dot3(v,sunL),sg=cp>0.6?0.55*exp(-acos(mind(cp,1))/0.12):0;dif=nl>0?(0.35*nl+0.65*2*nl/(nl+nv)*0.62)*(1+sg):0;}
    const double bb=bnc*clampd(0.5-0.5*n[2],0,1)*2.2,sk=0.6+0.4*n[2];
    double lm=0;if(lampK>0&&!(kind>=TK_SUIT&&hyp3(P[0]-lampP[0],P[1]-lampP[1],P[2]-lampP[2])<0.8)){double q[3];sub3(P,lampP,q);const double r=len3(q);for(int k=0;k<3;k++)q[k]/=maxd(r,1e-6);const double cn=dot3(q,lampD);lm=lampK*(smooth(0.72,0.97,cn)*maxd(0,-dot3(q,n))*16/(4+r*r*0.16)+0.16/(1+r*r*0.25));}
    for(int k=0;k<3;k++)o[k]=c[k]*(dif*sh*sc[k]+amb[k]*sk+bb*gA[k]/255+lm);
    if(kind==TK_VISOR){double r[3];const double q=2*dot3(n,v);for(int k=0;k<3;k++)r[k]=n[k]*q-v[k];const double s=pow(maxd(0,dot3(r,sunL)),60)*sunI;double sk2[3];skyColor(r,sk2);const double gr=smooth(0.04,-0.1,r[2]);for(int k=0;k<3;k++)o[k]=o[k]*0.25+(gA[k]*maxd(0.02,sunL[2])*1.2*gr+sk2[k]*(1-gr))*c[k]/255*0.9+255*s*c[k]/255;}
    if(fogD<1e29){const double f=1-exp(-t/fogD);double q[3]={-v[0],-v[1],maxd(0.0,-v[2])},s[3];norm3(q);skyColor(q,s);for(int k=0;k<3;k++)o[k]=lerp(o[k],s[k],f);}
    for(int k=0;k<3;k++)if(o[k]>165)o[k]=165+90*(1-exp(-(o[k]-165)/95)); /* roll the highlights off instead of clipping them */
    pix[i]=PACK(clampd(o[0],0,255),clampd(o[1],0,255),clampd(o[2],0,255));}
  return NULL;}
static void drawDust(void){const double dk=smooth(-0.02,0.1,sunEl)*sunI;for(int i=0;i<nDust;i++){const Dust*d=&dust[i];double q[3];camV(d->p,q);if(q[2]<0.1)continue;const double x=HW+q[0]*FOC/q[2],y=HH-q[1]*FOC/q[2],r=d->sz*FOC/q[2];if(x<-9||y<-9||x>W+9||y>H+9||r>14)continue;
    double c[3];groundAlbedo(d->p[0],d->p[1],c);const float iz=(float)(1/q[2]);const double a=mind(0.9,maxd(r,0.35))*clampd((d->life-d->t)*3,0,1);const int x0=(int)floor(x-r/2+0.5),x1=(int)maxd(x0,floor(x+r/2-0.5)),y0=(int)floor(y-r/2+0.5),y1=(int)maxd(y0,floor(y+r/2-0.5));
    for(int yy=y0;yy<=y1;yy++)for(int xx=x0;xx<=x1;xx++){if(xx<0||yy<0||xx>=W||yy>=H||zb[(size_t)yy*W+xx]>iz)continue;uint32_t*p=&pix[(size_t)yy*W+xx];const double k=1.15*dk+0.05;*p=PACK(lerp((*p>>16)&255,mind(255,c[0]*k),a),lerp((*p>>8)&255,mind(255,c[1]*k),a),lerp(*p&255,mind(255,c[2]*k),a));}}}
static void renderFoot(void){
  const int b=WD[here].b;starK=WD[here].air>0?1-smooth(-0.22,-0.02,sunEl):lerp(1,0.45,smooth(-0.02,0.05,sunEl)*sunI);
  drawStars();buildVisList();if(MODE==1)renderRT();else for(int v=0;v<nVis;v++)polyBody(&vis[v]);
  drawDots();
  memset(zb,0,sizeof(float)*(size_t)W*H);memset(gid,0,sizeof(int)*(size_t)W*H);nTr=2;if(capTr<2){capTr=8192;tr=realloc(tr,sizeof(TriRec)*(size_t)capTr);}nCaps=nCapg=0;MBL=0;gidOn=1;
  const Man*me=&man[here];
  for(int w=0;w<NW;w++)if(five||w==here)drawMan(&man[w],w==here);
  drawProps();drawRocks();drawGround();if(b!=EARTH)drawPrints();gidOn=0;
  sweepShadows();
  lampK=lampOn||sunL[2]<0.01||sunI<0.1?1:0;{double f[3]={sin(me->yaw),cos(me->yaw),-0.28};if(firstPerson)memcpy(f,lF,sizeof f);norm3(f);memcpy(lampD,f,sizeof f);set3(lampP,me->p[0],me->p[1],me->ru+1.75-me->squat);madd3(lampP,f,0.2);}
  if(fsNT<=1){const long n=sysconf(_SC_NPROCESSORS_ONLN);fsNT=(int)clampd(n>0?(double)n:1,1,32);}
  pthread_t th[32];int ids[32];for(int k=1;k<fsNT;k++){ids[k]=k;if(pthread_create(&th[k],NULL,footShade,&ids[k]))ids[k]=-1;}
  ids[0]=0;footShade(&ids[0]);for(int k=1;k<fsNT;k++){if(ids[k]<0){int q=k;footShade(&q);}else pthread_join(th[k],NULL);}
  drawDust();
  {double fi,fj;const int k=tLevel(cP[0],cP[1],&fi,&fj);glareK=k<0?1:1-smooth(-0.1,0.2,bil(tT[k],fi,fj)-cP[2]);drawGlare();glareK=1;}
}

/* ---- on-foot HUD ---- */
static int onScr(double e,double n,double u,double*X,double*Y){const double p[3]={e,n,u};double q[3];camV(p,q);if(q[2]<0.1)return 0;*X=(HW+q[0]*FOC/q[2])*CW/W;*Y=(HH-q[1]*FOC/q[2])*CH/H;return 1;}
static int footSkyHid(double X,double Y){const int x=clampi((int)(X*W/CW),0,W-1),y=clampi((int)(Y*H/CH),0,H-1);return gid[(size_t)y*W+x]!=0;} /* something stands in front of that bit of sky */
static void fmtSec(double s,char*o,size_t n){if(s<90)snprintf(o,n,"%.1f s",s);else if(s<5400)snprintf(o,n,"%.0f min",s/60);else snprintf(o,n,"%.1f h",s/3600);}
static void arcDots(const Man*m,uint32_t col){ /* the parabola you are on, and where it ends */
  double g=m->g,p[3]={m->p[0],m->p[1],m->p[2]},v[3]={m->v[0],m->v[1],m->v[2]},t=0;const double h=maxd(0.02,m->v[2]>0?m->v[2]/g/60:sqrt(2*maxd(0.1,m->p[2]-groundH(p[0],p[1]))/g)/60);int n=0;
  while(n++<1500){for(int k=0;k<3;k++)p[k]+=v[k]*h;v[2]-=g*h;t+=h;if(p[2]<meshH(p[0],p[1])&&v[2]<0)break;double X,Y;if(n%4==0&&onScr(p[0],p[1],p[2],&X,&Y)){const double q=1.5*UI;fillPoly((double[]){X-q,Y-q,X+q,Y-q,X+q,Y+q,X-q,Y+q},4,(col&0xffffff)|0x90000000u);}}
  if(t>0.8){const double u=meshH(p[0],p[1]);double px=0,py=0;int ok=0;for(int i=0;i<=20;i++){const double a=TAU*i/20;double X,Y;const int o=onScr(p[0]+cos(a)*0.5,p[1]+sin(a)*0.5,u+0.03,&X,&Y);if(o&&ok)thickLine(px,py,X,Y,1.6*UI,(col&0xffffff)|0xc0000000u);px=X;py=Y;ok=o;}
    double X,Y;if(t>1.5&&onScr(p[0],p[1],u,&X,&Y)){char s[48];snprintf(s,sizeof s,"LAND IN %.1f s",t);txt(s,X,Y+18*UI,col,12*UI,AL_CENTER);}}}
static void drawFootHUD(void){
  if(showLabels)drawLabels();
  char s[256],a[64],a2[64];const double fs=14*UI,lh=18*UI,lx=16*UI,rx=CW-16*UI;double y=26*UI;const uint32_t hi=0xffffe14a,lo=0xffd8e0ea,dim=0xb0c8d0dc;
  const Man*m=&man[here];const double g=m->g,mt=kgAll(),vh=hyp2(m->v[0],m->v[1]),vj=jumpV(g,1);
  if(trackOn)for(int i=5;i<=20;i+=5){double X,Y;const double e=sin(spawnYaw)*i*10+cos(spawnYaw)*4,n=cos(spawnYaw)*i*10-sin(spawnYaw)*4;if(hyp2(e-cP[0],n-cP[1])<140&&onScr(e,n,meshH(e,n)+1.75,&X,&Y)){snprintf(s,sizeof s,"%d m",i*10);txt(s,X,Y,0xc0ffb070,11*UI,AL_CENTER);}}
  if(trackOn){const double pe=sin(spawnYaw+0.30)*12,pn=cos(spawnYaw+0.30)*12;for(int i=5;i<=20;i+=5){double X,Y;if(hyp2(pe-cP[0],pn-cP[1])<90&&onScr(pe,pn,meshH(pe,pn)+i,&X,&Y)){snprintf(s,sizeof s,"%d m",i);txt(s,X+9*UI,Y+4*UI,0xc0ffb070,11*UI,AL_LEFT);}}}
  for(int w=0;w<NW;w++)if((five||w==here)&&man[w].st==ST_AIR)arcDots(&man[w],five?WCOL[w]:0xffffe14a);
  if(five)for(int w=0;w<NW;w++){double X,Y;if(onScr(man[w].p[0],man[w].p[1],man[w].ru+2.1,&X,&Y))txt(WD[w].name,X,Y,WCOL[w],13*UI,AL_CENTER);}
  {const double a0=8*UI,b0=6*UI,w0=392*UI,h0=142*UI;fillPoly((double[]){a0,b0,a0+w0,b0,a0+w0,b0+h0,a0,b0+h0},4,0x58000000u);const double w1=(five?470:450)*UI,h1=(five?178:jetsOn?160:142)*UI,c0=CW-a0-w1;fillPoly((double[]){c0,b0,c0+w1,b0,c0+w1,b0+h1,c0,b0+h1},4,0x58000000u);}
  snprintf(s,sizeof s,"ON FOOT  %s",WD[here].name);txt(s,lx,y,hi,18*UI,AL_LEFT);y+=lh*1.3;
  snprintf(s,sizeof s,"gravity %.*f m/s2 = %.3f g",g<1?3:2,g,g/9.80665);txt(s,lx,y,lo,fs,AL_LEFT);y+=lh;
  snprintf(s,sizeof s,"you + %s: %.0f kg, feels like %.*f kg",suit?"Apollo suit":"nice suit",mt,mt*g/9.80665<10?1:0,mt*g/9.80665);txt(s,lx,y,lo,fs,AL_LEFT);y+=lh;
  snprintf(s,sizeof s,"walk %.2f m/s, over %.2f you float off",walkV(g),floatV(g));txt(s,lx,y,lo,fs,AL_LEFT);y+=lh;
  snprintf(s,sizeof s,"lope %.1f m/s, %.0f s to get there or stop",runV(g),maxd(runV(g)/(MU*g),runV(g)/3.2));txt(s,lx,y,lo,fs,AL_LEFT);y+=lh;
  snprintf(s,sizeof s,"best jump %.*f m up, %.1f s in the air",vj*vj/2/g<1?2:1,vj*vj/2/g,2*vj/g);txt(s,lx,y,lo,fs,AL_LEFT);y+=lh;
  fmtShortDist(sqrt(2*siteR*1.66)/1000,a,sizeof a);commas(sqrt(2*BD[WD[here].b].GM/meanR(WD[here].b))*1000,a2,sizeof a2);snprintf(s,sizeof s,"horizon %s off, escape speed %s m/s",a,a2);txt(s,lx,y,dim,fs,AL_LEFT);y+=lh;
  y=26*UI;{time_t u=(time_t)floor(tToUnix(simT));struct tm q;gmtime_r(&u,&q);strftime(a,sizeof a,"%Y-%m-%d %H:%M UTC",&q);txt(a,rx,y,hi,18*UI,AL_RIGHT);y+=lh*1.3;}
  snprintf(s,sizeof s,"SKY %s%s   Sun %.0f deg up, %.2gx Earth's light",paused?"PAUSED ":rateSign<0?"BACKWARDS ":"",paused?"":RATEN[rateIdx],sunEl/DEG,1/(sunDist*sunDist));txt(s,rx,y,dim,fs,AL_RIGHT);y+=lh;
  if(!five){
    const char*st=m->st==ST_AIR?(m->both?"IN THE AIR":"LOPING"):m->st==ST_PUSH?(m->both?"PUSHING OFF":m->running?"LOPING":"LANDING"):m->crawling?"CRAWLING ON HAND PICKS":m->st==ST_STAND?(m->charge>0?"CROUCHING":vh<0.03?"STANDING":"WALKING"):STN[m->st];
    if(m->st==ST_DOWN)snprintf(s,sizeof s,"DOWN, UP AGAIN IN %.0f s",maxd(0,m->getup-m->stT));else snprintf(s,sizeof s,"%s  %.2f m/s",st,vh);txt(s,rx,y,hi,fs,AL_RIGHT);y+=lh;
    const double hg=maxd(0,m->p[2]-meshH(m->p[0],m->p[1]));if(m->st==ST_AIR)snprintf(s,sizeof s,"%.1f m up, %.1f s so far",hg,m->airT);else snprintf(s,sizeof s,"last hop %.1f s, %.1f m up, %.1f m long",m->lastAir,m->lastApex,m->lastLen);txt(s,rx,y,lo,fs,AL_RIGHT);y+=lh;
    if(vh>0.1&&!m->crawling&&m->st!=ST_DOWN){const double br=mind(MU*g,3.2);fmtSec(vh/br,a,sizeof a);snprintf(s,sizeof s,"stopping takes %s and %.1f m",a,vh*vh/(2*br));txt(s,rx,y,lo,fs,AL_RIGHT);}y+=lh;
    snprintf(s,sizeof s,"%.0f m walked, %d steps, %d falls, %.0f W",m->dist,m->steps,m->falls,m->watts);txt(s,rx,y,lo,fs,AL_RIGHT);y+=lh;
    if(jetsOn){snprintf(s,sizeof s,"JETS ON, %.1f kg of gas",m->gas);txt(s,rx,y,m->gas>0?hi:0xffff7a5a,fs,AL_RIGHT);y+=lh;}
  }else{snprintf(s,sizeof s,"%-9s %7s %6s %7s %7s"," ","m/s","up m","hop s","went m");txt(s,rx,y,dim,fs,AL_RIGHT);y+=lh;
    for(int w=0;w<NW;w++){const Man*q=&man[w];snprintf(s,sizeof s,"%-9s %7.2f %6.1f %7.1f %7.1f",WD[w].name,hyp2(q->v[0],q->v[1]),maxd(0,q->p[2]-meshH(q->p[0],q->p[1])),q->st==ST_AIR?q->airT:q->lastAir,hyp2(q->p[0]-cos(spawnYaw)*(w-2)*2.4,q->p[1]+sin(spawnYaw)*(w-2)*2.4));txt(s,rx,y,WCOL[w],fs,AL_RIGHT);y+=lh;}}
  snprintf(s,sizeof s,"%s %dx%d  %d fps%s",MODES[MODE],W,H,fps,muted?"  MUTED":"");txt(s,rx,y,dim,fs,AL_RIGHT);
  if(m->charge>0&&m->st==ST_STAND){const double w=150*UI,x=CW/2-w/2,yy=CH*0.80;fillPoly((double[]){x,yy,x+w,yy,x+w,yy+9*UI,x,yy+9*UI},4,0x80000000u);fillPoly((double[]){x,yy,x+w*m->charge,yy,x+w*m->charge,yy+9*UI,x,yy+9*UI},4,hi);
    const double v=jumpV(g,m->charge);snprintf(s,sizeof s,"%.*f m, %.1f s",v*v/2/g<1?2:1,v*v/2/g,2*v/g);txt(s,CW/2,yy-6*UI,hi,fs,AL_CENTER);}
  if(toastT>0)txt(toastS,CW/2,CH*0.22,hi,20*UI,AL_CENTER);
  if(showHelp){static const char*HL[]={
      "W/S A/D walk   SHIFT lope   SPACE hold and let go to jump (with W: leap; keep holding: bounce on; into a rock: kick off it)   C crawl on hand picks",
      "1 Mercury 3 Earth 4 Moon 5 Mars 6 Ceres   K five worlds at once   U suit: nice / Apollo   V first person   WHEEL camera",
      "X jets   R/F jets up / down (down adds weight), W/S A/D in mid-air   L lamp   Y pole and stakes   M mute   J back to the ship",
      ", . sky slower/faster   / backwards   N now   B labels   H this help   F1 POLY  F2 RAYTRACE   [ ] resolution   CTRL+Q quit"};
    double yy=CH-12*UI-4*lh*0.95;for(int i=0;i<4;i++){txt(HL[i],lx,yy,dim,12*UI,AL_LEFT);yy+=lh*0.95;}}
}
static int footKey(xcb_keysym_t ks,int rep){ /* 1 = used */
  switch(ks){
    case '1':case '3':case '4':case '5':case '6':if(!rep){static const int B[7]={0,MERCURY,0,EARTH,MOON,MARS,CERES};five=0;footLand(worldOf(B[ks-'0']));sndQuindar();}return 1;
    case '0':case '2':case '7':case '8':case '9':if(!rep)toast("TRY 1 MERCURY, 3 EARTH, 4 MOON, 5 MARS, 6 CERES");return 1;
    case 'j':if(!rep)footOut();return 1;
    case 'k':if(!rep)footFive();return 1;
    case 'u':if(!rep){suit=!suit;toast(suit?"APOLLO SUIT: 80 kg AND STIFF KNEES":"NICE SUIT: 50 kg AND IT BENDS");}return 1;
    case 'v':if(!rep)firstPerson=!firstPerson;return 1;
    case 'x':if(!rep){jetsOn=!jetsOn;toast(jetsOn?"JETS ON: R UP, F DOWN":"JETS OFF");}return 1;
    case 'r':case 'f':if(!rep&&!jetsOn)toast("JETS ARE OFF (X)");return 1;
    case 'm':if(!rep){muted=!muted;toast(muted?"SOUND OFF":"SOUND ON");}return 1;
    case 'l':if(!rep)lampOn=!lampOn;return 1;case 'y':if(!rep)trackOn=!trackOn;return 1;
    case ' ':case 'c':case 'g':case 't':case 'i':case 'z':case 'p':case 'o':case XK_Return:case XK_KP_Enter:case XK_Tab:case XK_ISO_Left_Tab:case '=':case '+':case '-':case XK_KP_Add:case XK_KP_Subtract:return 1;}
  return 0;}

static void rideStart(void);
static int ctrlDown=0,shiftDown=0;
static void keyEvent(xcb_keysym_t ks,int down,int rep){
  int k=-1;
  switch(ks){case 'w':k=KW;break;case 'a':k=KA;break;case 's':k=KS;break;case 'd':k=KD;break;case 'r':k=KR;break;case 'f':k=KF;break;case 'q':k=KQ;break;case 'e':k=KE;break;case ' ':k=KSPACE;break;case 'c':k=KC;break;
    case XK_Up:k=KUP;break;case XK_Down:k=KDOWN;break;case XK_Left:k=KLEFT;break;case XK_Right:k=KRIGHT;break;case XK_Shift_L:case XK_Shift_R:k=KSHIFT;shiftDown=down;break;}
  if(ks==XK_Control_L||ks==XK_Control_R)ctrlDown=down;
  if(touring&&(k==KLEFT||k==KRIGHT||k==KUP||k==KDOWN))k=-1; /* arrows drive the tour */
  if(k>=0&&!(ctrlDown&&ks=='q'))K[k]=down;
  if(!down)return;
  if(ctrlDown&&ks=='q'){running=0;return;}
  if(onFoot&&footKey(ks,rep))return;
  if(ks=='p'&&!rep){if(touring)tourStop();else tourStart(0);return;}
  if(touring){switch(ks){
    case XK_Right:tourGoto(tStop+1,0);return;case XK_Left:tourGoto(tStop-1,0);return;
    case 'v':tourGoto(tStop,tView+1);return;case ' ':if(!rep)tHold=!tHold;return;
    case XK_Escape:tourStop();releaseMouse();return;
    case 'g':case XK_Return:case XK_KP_Enter:case 'c':case 't':case 'l':case 'z':case 'x':case ',':case '.':case '/':case 'n':return;}}
  switch(ks){
    case '0':pickTarget(SUN);break;case '1':pickTarget(MERCURY);break;case '2':pickTarget(VENUS);break;case '3':pickTarget(EARTH);break;case '4':pickTarget(MOON);break;
    case '5':pickTarget(MARS);break;case '6':pickTarget(CERES);break;case '7':pickTarget(JUPITER);break;case '8':pickTarget(SATURN);break;
    case '9':pickTarget(target>=IO&&target<CALLISTO?target+1:IO);break;
    case XK_Tab:cycleTarget(shiftDown?-1:1);break;case XK_ISO_Left_Tab:cycleTarget(-1);break;
    case 'g':case XK_Return:case XK_KP_Enter:if(!rep)startGo();break;
    case 'c':if(!rep)faceTarget=1;break;
    case 't':if(!rep){issRide=0;if(camFrame!=SUN)setFrame(SUN);else setFrame(target);}break;
    case 'j':if(!rep)footIn(target);break;
    case 'i':if(!rep){if(issRide)issRide=0;else rideStart();}break;
    case 'l':if(!rep){lightLock=!lightLock;if(!lightLock)cruising=0;}break;
    case 'z':setZoom(zoom*1.5);break;case 'x':setZoom(zoom/1.5);break;
    case '=':case '+':case XK_KP_Add:speedK=mind(speedK*1.5,1e4);break;case '-':case XK_KP_Subtract:speedK=maxd(speedK/1.5,1e-4);break;
    case ',':rateIdx=clampi(rateIdx-1,0,NRATES-1);paused=0;break;case '.':rateIdx=clampi(rateIdx+1,0,NRATES-1);paused=0;break;
    case '/':if(!rep)rateSign=-rateSign;break;case ' ':if(!rep)paused=!paused;break;
    case 'n':if(!rep){simT=realNowT();rateIdx=0;rateSign=1;paused=0;}break;
    case 'o':if(!rep)showOrbits=!showOrbits;break;case 'b':if(!rep)showLabels=!showLabels;break;case 'h':if(!rep)showHelp=!showHelp;break;
    case XK_F1:MODE=0;break;case XK_F2:MODE=1;break;
    case '[':changeRes(-1);break;case ']':changeRes(1);break;
    case XK_Escape:releaseMouse();break;
    case XK_F11:if(!rep)toggleFullscreen();break;
  }
}
static void mouseMotion(int x,int y,uint16_t seq){
  if(!grabbed)return;
  if(warpPending){/* events generated after the server ran our warp carry its sequence number or later */
    if((int16_t)(uint16_t)(seq-warpSeq)>=0){warpPending=0;lastMX=CW/2;lastMY=CH/2;}}
  const int dx=x-lastMX,dy=y-lastMY;lastMX=x;lastMY=y;
  if((dx||dy)&&faceTarget)faceTarget=0;
  if(onFoot){camYaw=remainder(camYaw+dx*SENS,TAU);camPitch=clampd(camPitch-dy*SENS,-1.35,1.45);}else
  if(!jumping&&!cruising&&!touring){const double s=SENS/sqrt(zoom);double u[3],r[3];memcpy(u,CU,sizeof u);memcpy(r,CR,sizeof r);turnCam(u,-dx*s);turnCam(r,-dy*s);}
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
        if(onFoot&&(b->detail==4||b->detail==5))camD=clampd(camD*(b->detail==4?0.87:1.15),1.6,90);
        else if(b->detail==4)speedK=mind(speedK*1.25,1e4);else if(b->detail==5)speedK=maxd(speedK/1.25,1e-4);
        else if(b->detail==1&&!grabbed)grabMouse();
        break;}
      case XCB_MOTION_NOTIFY:{xcb_motion_notify_event_t*m=(void*)e;mouseMotion(m->event_x,m->event_y,m->sequence);break;}
      case XCB_CONFIGURE_NOTIFY:{xcb_configure_notify_event_t*c=(void*)e;if(c->window==win&&(c->width!=CW||c->height!=CH))resizeBuffers(c->width,c->height);break;}
      case XCB_FOCUS_OUT:{xcb_focus_out_event_t*f=(void*)e;if(f->mode==XCB_NOTIFY_MODE_GRAB||f->mode==XCB_NOTIFY_MODE_UNGRAB)break;
        memset(K,0,sizeof K);ctrlDown=shiftDown=0;releaseMouse();break;}
      case XCB_CLIENT_MESSAGE:{xcb_client_message_event_t*c=(void*)e;if(c->type==A_PROTOCOLS&&c->data.data32[0]==A_DELETE)running=0;break;}
      case XCB_MAPPING_NOTIFY:loadKeymap();break;
      case 0:{xcb_generic_error_t*er=(void*)e;fprintf(stderr,"solarsystem: X error %d (request %d)\n",er->error_code,er->major_code);break;}
      default:break;
    }
    free(e);
  }
  nev=0;deferredEv=NULL;
}

static int initX(void){
  int sn=0;xc=xcb_connect(NULL,&sn);
  if(!xc||xcb_connection_has_error(xc)){fprintf(stderr,"solarsystem: cannot open the X display (is DISPLAY set?)\n");return 0;}
  const xcb_setup_t*su=xcb_get_setup(xc);xcb_screen_iterator_t it=xcb_setup_roots_iterator(su);for(int i=0;i<sn;i++)xcb_screen_next(&it);scr=it.data;
  int bpp=0;for(xcb_format_iterator_t f=xcb_setup_pixmap_formats_iterator(su);f.rem;xcb_format_next(&f))if(f.data->depth==scr->root_depth)bpp=f.data->bits_per_pixel;
  if(bpp!=32){fprintf(stderr,"solarsystem: needs a 24/32-bit TrueColor X display (root depth %d, %d bpp)\n",scr->root_depth,bpp);return 0;}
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
  const char*title="SOLAR SYSTEM \xc2\xb7 true scale";
  xcb_change_property(xc,XCB_PROP_MODE_REPLACE,win,XCB_ATOM_WM_NAME,XCB_ATOM_STRING,8,(uint32_t)strlen("SOLAR SYSTEM - true scale"),"SOLAR SYSTEM - true scale");
  xcb_change_property(xc,XCB_PROP_MODE_REPLACE,win,A_NETNAME,A_UTF8,8,(uint32_t)strlen(title),title);
  xcb_change_property(xc,XCB_PROP_MODE_REPLACE,win,XCB_ATOM_WM_CLASS,XCB_ATOM_STRING,8,24,"solarsystem\0Solarsystem\0");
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
static double nowS(void){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec+t.tv_nsec*1e-9;}
/* riding with the ISS: the camera keeps its place and heading in the station's own frame */
static double rideL[3],rideF[3],rideU[3];
static void toISS(const double*w,double*o){double X[3],Y[3],Z[3];issAxes(X,Y,Z);o[0]=dot3(w,X);o[1]=dot3(w,Y);o[2]=dot3(w,Z);}
static void fromISS(const double*l,double*o){double X[3],Y[3],Z[3];issAxes(X,Y,Z);for(int k=0;k<3;k++)o[k]=l[0]*X[k]+l[1]*Y[k]+l[2]*Z[k];}
static void rideSave(void){double r[3];sub3(camOff,issP,r);toISS(r,rideL);toISS(CF,rideF);toISS(CU,rideU);}
static void rideApply(void){double r[3];fromISS(rideL,r);for(int k=0;k<3;k++)camOff[k]=issP[k]+r[k];fromISS(rideF,CF);fromISS(rideU,CU);orthoCam();}
static void rideStart(void){
  if(!issOK)return;setFrame(EARTH);double X[3],Y[3],Z[3],P[3],L[3];issAxes(X,Y,Z);issRel(P);sub3(REL[SUN],P,L);norm3(L);
  const double sg=dot3(L,Y)<0?-1:1;double dw[3];for(int k=0;k<3;k++)dw[k]=-0.62*X[k]+0.62*sg*Y[k]-0.48*Z[k];norm3(dw);
  for(int k=0;k<3;k++){camOff[k]=issP[k]+dw[k]*0.19;CF[k]=-dw[k]+Z[k]*0.22;CU[k]=-Z[k];}orthoCam();set3(vel,0,0,0);
  jumping=cruising=0;faceTarget=0;issRide=1;target=EARTH;placeCamera();rideSave();}
static void update(double dt){
  if(issRide){if(jumping||cruising||camFrame!=EARTH||!issOK||touring)issRide=0;else rideSave();}
  advanceTime(dt);worldAt(simT);issAt(simT);if(issRide)rideApply();placeCamera();
  if(onFoot){footUpdate(dt);return;}
  if(!jumping&&!cruising){const double a=dt*1.3/sqrt(zoom);double u[3],r[3],f[3];memcpy(u,CU,sizeof u);memcpy(r,CR,sizeof r);memcpy(f,CF,sizeof f);
    if(K[KLEFT]||K[KRIGHT])turnCam(u,(K[KLEFT]-K[KRIGHT])*a);
    if(K[KUP]||K[KDOWN])turnCam(r,(K[KUP]-K[KDOWN])*a);
    if(K[KQ]||K[KE])turnCam(f,(K[KE]-K[KQ])*dt*1.5);}
  if(touring){tourUpdate(dt);nearestSurface();return;}
  nearestSurface();moveCamera(dt);nearestSurface();
  if(faceTarget&&!jumping&&!cruising){double t[3]={REL[target][0],REL[target][1],REL[target][2]};norm3(t);lookToward(t,mind(1,dt*5));if(angle3(t,CF)<1e-6||K[KUP]||K[KDOWN]||K[KLEFT]||K[KRIGHT])faceTarget=0;}
}
static void usage(void){
  puts("usage: solarsystem [--fullscreen] [--size WxH] [--res 160|240|320|400|480|640|800|960|1280] [--renderer 1-2]\n"
       "                   [--date \"YYYY-MM-DD HH:MM\" (UTC)] [--go BODY|ISS] [--tour [STOP[.VIEW]]] [--fps N (0 = uncapped)] [--shot FILE.ppm [--wait SECONDS]]\n"
       "                   [--walk MERCURY|EARTH|MOON|MARS|CERES] [--five] [--mute] [--table]");
}
static int bodyByName(const char*n){for(int b=0;b<NB;b++)if(shown(b)&&!strcasecmp(n,BD[b].name))return b;return -1;}
static void savePPM(const char*fn){FILE*f=fopen(fn,"wb");if(!f)return;fprintf(f,"P6\n%d %d\n255\n",CW,CH);
  for(size_t i=0,n=(size_t)CW*CH;i<n;i++){const uint32_t p=fb[i];const unsigned char c[3]={(unsigned char)(p>>16),(unsigned char)(p>>8),(unsigned char)p};fwrite(c,1,3,f);}fclose(f);}
int main(int argc,char**argv){
  const char*shot=NULL;int goISS=0,go=-1,walk=-1,tourAt=-1,tourViewAt=0;double startT=1e300,shotWait=0;
  for(int i=1;i<argc;i++){
    if(!strcmp(argv[i],"--fullscreen")||!strcmp(argv[i],"-f"))wantFullscreen=1;
    else if(!strcmp(argv[i],"--size")&&i+1<argc){int w,h;if(sscanf(argv[++i],"%dx%d",&w,&h)==2&&w>=160&&h>=120){CW=w;CH=h;}}
    else if(!strcmp(argv[i],"--res")&&i+1<argc){const int v=atoi(argv[++i]);for(int k=0;k<(int)(sizeof RES/sizeof RES[0]);k++)if(RES[k]==v)resIdx=k;}
    else if(!strcmp(argv[i],"--renderer")&&i+1<argc){MODE=clampi(atoi(argv[++i])-1,0,NMODES-1);}
    else if(!strcmp(argv[i],"--fps")&&i+1<argc){fpsCap=atof(argv[++i]);}
    else if(!strcmp(argv[i],"--go")&&i+1<argc&&!strcasecmp(argv[i+1],"ISS")){i++;goISS=1;go=EARTH;}
    else if(!strcmp(argv[i],"--go")&&i+1<argc){go=bodyByName(argv[++i]);if(go<0){fprintf(stderr,"solarsystem: no body called %s\n",argv[i]);return 2;}}
    else if(!strcmp(argv[i],"--walk")&&i+1<argc){walk=bodyByName(argv[++i]);if(walk<0||worldOf(walk)<0){fprintf(stderr,"solarsystem: --walk takes mercury, earth, moon, mars or ceres\n");return 2;}}
    else if(!strcmp(argv[i],"--five"))five=1;
    else if(!strcmp(argv[i],"--mute"))muted=1;
    else if(!strcmp(argv[i],"--table")){walkTable();return 0;}
    else if(!strcmp(argv[i],"--shot")&&i+1<argc){shot=argv[++i];}
    else if(!strcmp(argv[i],"--wait")&&i+1<argc){shotWait=atof(argv[++i]);}
    else if(!strcmp(argv[i],"--tour")){tourAt=0;tourViewAt=0;if(i+1<argc&&argv[i+1][0]>='0'&&argv[i+1][0]<='9'){int a=1,b=1;sscanf(argv[++i],"%d.%d",&a,&b);tourAt=a-1;tourViewAt=b-1;}}
    else if(!strcmp(argv[i],"--date")&&i+1<argc){struct tm g;memset(&g,0,sizeof g);const char*s=argv[++i];
      if(sscanf(s,"%d-%d-%d %d:%d",&g.tm_year,&g.tm_mon,&g.tm_mday,&g.tm_hour,&g.tm_min)<3&&sscanf(s,"%d-%d-%dT%d:%d",&g.tm_year,&g.tm_mon,&g.tm_mday,&g.tm_hour,&g.tm_min)<3){usage();return 2;}
      g.tm_year-=1900;g.tm_mon-=1;startT=unixToT((double)timegm(&g));}
    else{usage();return strcmp(argv[i],"--help")&&strcmp(argv[i],"-h")?2:0;}
  }
  {struct timespec t;clock_gettime(CLOCK_REALTIME,&t);rndState^=(uint64_t)t.tv_nsec*0x9E3779B97F4A7C15ull^(uint64_t)t.tv_sec;if(!rndState)rndState=1;for(int i=0;i<8;i++)frand();}
  physInit();
  for(int i=0;i<NB;i++)for(int k=0;k<3;k++){mpf_init2(BP[i][k],MPBITS);if(i==0)mpf_init2(CP[k],MPBITS);}
  simT=startT<1e299?startT:realNowT();
  if(fabs(simT)>86400*30)fprintf(stderr,"solarsystem: integrating %.0f days from the Horizons epoch...\n",simT/86400);
  physSeek(simT,1<<30);
  ATM[EARTH][0]=0.016;ATM[EARTH][1]=100;ATM[EARTH][2]=160;ATM[EARTH][3]=255;
  ATM[VENUS][0]=0.014;ATM[VENUS][1]=250;ATM[VENUS][2]=236;ATM[VENUS][3]=196;
  ATM[MARS][0]=0.007;ATM[MARS][1]=226;ATM[MARS][2]=168;ATM[MARS][3]=128;
  genMaps();genRings();genStars();
  for(int b=0;b<NB;b++)if(shown(b)){double s[3]={0,0,0};const Map*m=&MAP[b];for(int y=0;y<m->h;y+=4)for(int x=0;x<m->w;x+=4){const uint32_t p=m->px[y*m->w+x];s[0]+=(p>>16)&255;s[1]+=(p>>8)&255;s[2]+=p&255;}
    const double n=(double)(m->w/4)*(m->h/4);for(int k=0;k<3;k++)AVGC[b][k]=s[k]/n;}
  fontInit();
  if(!initX())return 1;
  /* start parked at Earth (or --go), sunlit side, looking at it */
  worldAt(simT);issAt(simT);target=go>=0?go:EARTH;camFrame=target;set3(camOff,0,0,0);placeCamera();
  {double o[3];set3(camOff,1,0,0);placeCamera();set3(camOff,0,0,0);placeCamera();
   double s[3];sub3(REL[SUN],REL[target],s);norm3(s);for(int k=0;k<3;k++)camOff[k]=-s[k]*1000; /* seed a direction, then park */
   placeCamera();parkOffset(target,o);memcpy(camOff,o,sizeof o);placeCamera();
   memcpy(CF,REL[target],sizeof CF);norm3(CF);set3(CU,0,0,1);orthoCam();}
  if(goISS)rideStart();
  if(walk<0&&five)walk=CERES;
  if(walk>=0)footIn(walk);
  if(tourAt>=0){tourStart(tourAt);tourGoto(tourAt,tourViewAt);if(shot)tHold=1;}
  double last=nowS(),fpsAcc=0,next=last,t0=last;int fpsN=0,frame=0;
  while(running){
    pollEvents();processEvents();if(!running)break;
    const double t=nowS();double dt=t-last;last=t;if(!(dt>0))dt=0.016;if(dt>0.1)dt=0.1;
    fpsAcc+=dt;fpsN++;if(fpsAcc>0.5){fps=(int)jsround(fpsN/fpsAcc);fpsAcc=0;fpsN=0;}
    update(dt);
    if(onFoot)renderFoot();else renderScene();
    waitShm();
    for(int y=0;y<CH;y++){const uint32_t*src=pix+(size_t)upY[y]*W;uint32_t*dst=fb+(size_t)y*CW;for(int x=0;x<CW;x++)dst[x]=src[upX[x]];}
    if(onFoot)drawFootHUD();else{drawISS();drawHUD();}
    if(shot&&++frame>=3&&nowS()-t0>=shotWait){savePPM(shot);break;}
    present();
    if(fpsCap>0){next+=1.0/fpsCap;const double now=nowS();if(next<now-0.1)next=now;
      if(next>now){struct timespec ts;double d=next-now;ts.tv_sec=(time_t)d;ts.tv_nsec=(long)((d-ts.tv_sec)*1e9);nanosleep(&ts,NULL);}}
  }
  audioShutdown();releaseMouse();waitShm();shmFree();
  xcb_disconnect(xc);
  return 0;
}
