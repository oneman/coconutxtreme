/*
 * BADABOOM · Steppe Run — native Linux port of badaboom.html
 *
 * A pure software 3D renderer (scanline rasterizer, z-buffer, near clipping,
 * 5 render styles, one of them a path tracer) blitted to an X11 window with libxcb (MIT-SHM when the
 * server has it, plain PutImage otherwise), with all sound synthesized and
 * played through PipeWire. One file, no other assets.
 *
 * Build:
 *   cc -O2 -o badaboom badaboom.c $(pkg-config --cflags --libs xcb xcb-shm libpipewire-0.3) -lgmp -lpthread
 * Packages: Debian/Ubuntu  libxcb1-dev libxcb-shm0-dev libpipewire-0.3-dev libgmp-dev
 *           Fedora         libxcb-devel pipewire-devel gmp-devel
 *           Arch           libxcb pipewire gmp
 * Run:
 *   ./badaboom [--fullscreen] [--size WxH] [--res 160..800] [--renderer 1-5] [--fps N, 0 = uncapped]
 *
 * Controls are the browser version's: WASD move, mouse look, Shift sprint,
 * Space jump / climb out, C crouch, click or F shotgun, R reload, V 1st/3rd
 * person, 1-5 renderer (4 = LUSH, 5 = RAYTRACE), [ ] resolution, M mute, Esc pause. Native extras:
 * F11 fullscreen, F12 screenshot (Shift+F12 without the HUD), Ctrl+Q quit. Without a PipeWire daemon the game runs silent.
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
 * Getting droned is not the end: you wake up in PEACE. A slipgate behind one dacha leads to the
 * Chateau de Chambord, a green one behind another to the Tallwood.
 *
 * No floating point: every real number is Q32.32 fixed point in an int64_t (see the
 * "fixed point" section below), sound included; samples go to PipeWire as 16-bit integers.
 * The sin/cos, atan, 2^x and log2 tables are computed at startup with GMP integer series.
 * Text is the 8x12 pixel font from nsachat (gui_font.h), drawn at whole-number scales.
 * The world comes from the same seeded RNG (mulberry32) and hash noise as badaboom.html.
 * Best score is kept in $XDG_DATA_HOME/badaboom_best (or ~/.badaboom_best).
 */
#define _GNU_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <stdarg.h>
#include <string.h>
#include <gmp.h>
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

/* ---------------- fixed point: everything is Q32.32 in an int64_t ----------------
 * There is no float or double anywhere in this file. A number is a q32: 32 integer bits and 32
 * fraction bits, so it spans +-2^31 with steps of 2^-32 (about 2.3e-10). Products go through
 * a 128-bit intermediate. The tables behind sin/cos, atan, 2^x and log2 are computed once at
 * startup with GMP integers (qInit), and pi is checked against the compiled-in constant there.
 *   QI(n)    integer -> q32           QT(x)   q32 -> integer, truncating like a C cast
 *   QL(n,d)  the constant n/d         QM(a,b) a*b            QD(a,b) a/b (saturates, never traps)
 * q32*int and q32/int are plain C (the raw value scales exactly). */
typedef int64_t q32;
#define QONE ((q32)1<<32)
#define QI(x) ((q32)(x)*QONE)
#define QT(x) ((int64_t)((x)/QONE))
#define QL(n,d) ((q32)((((__int128)(n)*((__int128)1<<32))+(d)/2)/(d)))   /* a multiply, not a shift: n is often negative */
#define QM(a,b) ((q32)(((__int128)(a)*(__int128)(b))>>32))
#define QEPS ((q32)1)
#define QHUGE ((q32)1<<61)      /* stands in for 1e9, 1e18, 1e30 ...: about 5.4e8, and three of them still add up */
#define QSAT ((q32)1<<62)       /* where QD saturates */
#define QNAN INT64_MIN          /* "no value" marker (the code only ever tests it with QISNAN) */
#define QISNAN(x) ((x)==QNAN)
#define M_PI QL(314159265358979,100000000000000)
static inline q32 QD(q32 a,q32 b){
  if(b==0)return a>0?QSAT:a<0?-QSAT:0;
  if(a>-((q32)1<<31)&&a<((q32)1<<31))return (q32)((int64_t)((uint64_t)a<<32)/b);
  const int neg=(a<0)!=(b<0);const uint64_t ua=a<0?-(uint64_t)a:(uint64_t)a,ub=b<0?-(uint64_t)b:(uint64_t)b;
  if((ua>>32)>=ub)return neg?-QSAT:QSAT;   /* the quotient would not fit */
  uint64_t q;
#if defined(__x86_64__)
  {uint64_t r;__asm__ volatile("divq %4":"=a"(q),"=d"(r):"a"(ua<<32),"d"(ua>>32),"rm"(ub));(void)r;}   /* one 128/64 divide */
#else
  q=(uint64_t)((((unsigned __int128)ua)<<32)/ub);
#endif
  if(q>(uint64_t)QSAT)q=(uint64_t)QSAT;
  return neg?-(q32)q:(q32)q;}
static inline q32 qabs(q32 a){return a<0?-a:a;}
static inline q32 qmin(q32 a,q32 b){return a<b?a:b;}
static inline q32 qmax(q32 a,q32 b){return a>b?a:b;}
static inline q32 qfloor(q32 a){return a&~(QONE-1);}
static inline q32 qceil(q32 a){return -qfloor(-a);}
static inline q32 qround(q32 a){return a>=0?qfloor(a+QONE/2):-qfloor(-a+QONE/2);}   /* halves away from zero, like round() */
static inline long qlround(q32 a){return (long)(qround(a)>>32);}
static inline q32 qmod(q32 a,q32 b){return b?a%b:0;}   /* fmod: the raw remainder is exact */

/* ---- tables, filled by qInit() with GMP ---- */
#define QSINB 12                         /* 4096 steps per turn */
#define QATB 10                          /* atan on [0,1] in 1024 steps */
#define QE2B 10                          /* 2^f, f in [0,1) */
#define QL2B 10                          /* log2(1+f) */
static q32 qSinT[(1<<QSINB)+1],qAtT[(1<<QATB)+1],qE2T[(1<<QE2B)+1],qL2T[(1<<QL2B)+1];
static q32 qInv2Pi,qLn2,qLog2e,qLog10_2;
static inline q32 qsin(q32 a){const uint32_t ph=(uint32_t)QM(a,qInv2Pi);const int i=ph>>(32-QSINB);const int64_t f=ph&((1u<<(32-QSINB))-1);
  return qSinT[i]+(((qSinT[i+1]-qSinT[i])*f)>>(32-QSINB));}
static inline q32 qcos(q32 a){const uint32_t ph=(uint32_t)QM(a,qInv2Pi)+0x40000000u;const int i=ph>>(32-QSINB);const int64_t f=ph&((1u<<(32-QSINB))-1);
  return qSinT[i]+(((qSinT[i+1]-qSinT[i])*f)>>(32-QSINB));}
static inline q32 qtan(q32 a){return QD(qsin(a),qcos(a));}
static inline q32 qatan01(q32 t){ /* t in [0,1] */
  if(t>=QONE)return qAtT[1<<QATB];
  const int i=(int)(t>>(32-QATB));const int64_t f=t&((1<<(32-QATB))-1);
  return qAtT[i]+(((qAtT[i+1]-qAtT[i])*f)>>(32-QATB));}
static inline q32 qatan2(q32 y,q32 x){
  if(x==0&&y==0)return 0;
  const q32 ax=qabs(x),ay=qabs(y);q32 a=ay<=ax?qatan01(QD(ay,ax)):M_PI/2-qatan01(QD(ax,ay));
  if(x<0)a=M_PI-a;
  return y<0?-a:a;}
static inline q32 qatan(q32 t){return qatan2(t,QONE);}
static inline uint64_t qisqrt64(uint64_t n){ /* floor(sqrt(n)) */
  if(n<2)return n;
  const int b=64-__builtin_clzll(n);uint64_t x=(uint64_t)1<<((b+1)/2),y;
  for(;;){y=(x+n/x)>>1;if(y>=x)break;x=y;}
  while((unsigned __int128)x*x>n)x--;
  while((unsigned __int128)(x+1)*(x+1)<=n)x++;
  return x;}
static inline q32 qsqrt(q32 a){
  if(a<=0)return 0;
  const unsigned __int128 n=(unsigned __int128)a<<32;
  if(!(n>>64))return (q32)qisqrt64((uint64_t)n);
  const int hb=64-__builtin_clzll((uint64_t)(n>>64)),k=(hb+1)/2;   /* shift by 2k so it fits in 64 bits */
  return (q32)(qisqrt64((uint64_t)(n>>(2*k)))<<k);}
static inline q32 qexp2(q32 y){
  if(y<-QI(40))return 0;
  if(y>=QI(30))return QSAT;
  const int k=(int)(y>>32);const uint32_t f=(uint32_t)y;const int i=f>>(32-QE2B);const int64_t r=f&((1u<<(32-QE2B))-1);
  const q32 m=qE2T[i]+(((qE2T[i+1]-qE2T[i])*r)>>(32-QE2B));
  return k>=0?m<<k:m>>-k;}
static inline q32 qexp(q32 x){return qexp2(QM(x,qLog2e));}
static inline q32 qlog2(q32 x){
  if(x<=0)return -QHUGE;
  const int b=63-__builtin_clzll((uint64_t)x);const q32 m=b>=32?x>>(b-32):x<<(32-b);const q32 fr=m-QONE;
  const int i=(int)(fr>>(32-QL2B));const int64_t r=fr&((1<<(32-QL2B))-1);
  return QI(b-32)+qL2T[i]+(((qL2T[i+1]-qL2T[i])*r)>>(32-QL2B));}
static inline q32 qlog(q32 x){return QM(qlog2(x),qLn2);}
static inline q32 qlog10(q32 x){return QM(qlog2(x),qLog10_2);}
static inline q32 qpow(q32 a,q32 b){
  if(b==0)return QONE;
  if(a<=0)return 0;
  if(!(b&(QONE-1))&&b>0&&b<=QI(8)){q32 r=a;for(int i=1;i<QT(b);i++)r=QM(r,a);return r;}
  return qexp2(QM(b,qlog2(a)));}
static inline q32 qtanh(q32 x){if(x>QI(12))return QONE;if(x<-QI(12))return -QONE;const q32 e=qexp(2*x);return QD(e-QONE,e+QONE);}
static inline q32 qasin(q32 x){return qatan2(x,qsqrt(QONE-QM(x,x)));}
static inline q32 qacos(q32 x){return qatan2(qsqrt(QONE-QM(x,x)),x);}
static q32 qatof(const char*s){ /* "12.5" -> q32 */
  int neg=0;q32 v=0;while(*s==' ')s++;
  if(*s=='-'||*s=='+')neg=*s++=='-';
  while(*s>='0'&&*s<='9')v=v*10+QI(*s++-'0');
  if(*s=='.'){s++;q32 d=QONE;while(*s>='0'&&*s<='9'){d/=10;v+=d*(*s++-'0');}}
  return neg?-v:v;}
/* write v with dec decimals (for the few numbers the HUD prints) */
static const char*qstr(q32 v,int dec){
  static char ring[8][32];static int k=0;char*b=ring[k++&7];
  q32 p=1;for(int i=0;i<dec;i++)p*=10;
  const int neg=v<0;const unsigned __int128 a=(unsigned __int128)(neg?-v:v)*p+QONE/2;const uint64_t n=(uint64_t)(a>>32);
  if(dec)snprintf(b,32,"%s%llu.%0*llu",neg?"-":"",(unsigned long long)(n/p),dec,(unsigned long long)(n%p));
  else snprintf(b,32,"%s%llu",neg?"-":"",(unsigned long long)n);
  return b;}

/* ---- GMP: the tables, from integer series at 2^-160 ---- */
#define QGB 160
static void qgSet(q32*dst,const mpz_t v){mpz_t t;mpz_init(t);mpz_tdiv_q_2exp(t,v,QGB-32);*dst=(q32)mpz_get_si(t);mpz_clear(t);}   /* v is at scale 2^QGB */
static void qgAtanInv(mpz_t out,long n){ /* atan(1/n) */
  mpz_t term,s,n2;mpz_inits(term,s,n2,NULL);mpz_set_ui(term,1);mpz_mul_2exp(term,term,QGB);mpz_tdiv_q_ui(term,term,(unsigned long)n);
  mpz_set_ui(n2,(unsigned long)n);mpz_mul(n2,n2,n2);mpz_set_ui(s,0);
  for(long k=0;mpz_sgn(term);k++){mpz_t q;mpz_init(q);mpz_tdiv_q_ui(q,term,(unsigned long)(2*k+1));if(k&1)mpz_sub(s,s,q);else mpz_add(s,s,q);mpz_clear(q);mpz_tdiv_q(term,term,n2);}
  mpz_set(out,s);mpz_clears(term,s,n2,NULL);}
static void qgSeries(mpz_t out,const mpz_t x,int kind){ /* kind 0: sin x, 1: exp x, 2: atan x (|x|<0.2), 3: atanh x */
  mpz_t term,s,x2,q;mpz_inits(term,s,x2,q,NULL);mpz_set(term,x);mpz_set(s,x);
  if(kind==1){mpz_set_ui(term,1);mpz_mul_2exp(term,term,QGB);mpz_set(s,term);
    for(long k=1;mpz_sgn(term);k++){mpz_mul(term,term,x);mpz_tdiv_q_2exp(term,term,QGB);mpz_tdiv_q_ui(term,term,(unsigned long)k);mpz_add(s,s,term);}}
  else{mpz_mul(x2,x,x);mpz_tdiv_q_2exp(x2,x2,QGB);
    for(long k=1;mpz_sgn(term);k++){mpz_mul(term,term,x2);mpz_tdiv_q_2exp(term,term,QGB);
      if(kind==0){mpz_tdiv_q_ui(term,term,(unsigned long)((2*k)*(2*k+1)));if(k&1)mpz_sub(s,s,term);else mpz_add(s,s,term);}
      else{mpz_tdiv_q_ui(q,term,(unsigned long)(2*k+1));if(kind==2&&(k&1))mpz_sub(s,s,q);else mpz_add(s,s,q);}}}
  mpz_set(out,s);mpz_clears(term,s,x2,q,NULL);}
static void qInit(void){
  static int done=0;if(done)return;done=1;
  mpz_t pi,one,x,v,t,ln2;mpz_inits(pi,one,x,v,t,ln2,NULL);mpz_set_ui(one,1);mpz_mul_2exp(one,one,QGB);
  /* Machin: pi = 16 atan(1/5) - 4 atan(1/239) */
  qgAtanInv(v,5);mpz_mul_ui(pi,v,16);qgAtanInv(v,239);mpz_submul_ui(pi,v,4);
  {q32 p;qgSet(&p,pi);if(qabs(p-M_PI)>2){fprintf(stderr,"fixed point: pi table mismatch\n");exit(1);}}
  mpz_mul_2exp(t,one,QGB);mpz_tdiv_q(t,t,pi);mpz_tdiv_q_2exp(t,t,1);qgSet(&qInv2Pi,t);   /* 1/(2 pi) */
  /* sin over one turn, reduced to [-pi/2,pi/2] so the series stays short */
  for(int i=0;i<=(1<<QSINB);i++){int j=i&((1<<QSINB)-1),neg=0;if(j>=(1<<(QSINB-1))){j-=1<<(QSINB-1);neg=1;}if(j>(1<<(QSINB-2)))j=(1<<(QSINB-1))-j;
    mpz_mul_ui(x,pi,(unsigned long)j);mpz_tdiv_q_2exp(x,x,QSINB-1);qgSeries(v,x,0);if(neg)mpz_neg(v,v);qgSet(&qSinT[i],v);}
  /* atan(i/1024): halve the angle twice with atan t = 2 atan(t/(1+sqrt(1+t^2))) */
  for(int i=0;i<=(1<<QATB);i++){mpz_mul_ui(x,one,(unsigned long)i);mpz_tdiv_q_2exp(x,x,QATB);
    for(int h=0;h<2;h++){mpz_mul(t,x,x);mpz_tdiv_q_2exp(t,t,QGB);mpz_add(t,t,one);mpz_mul_2exp(t,t,QGB);mpz_sqrt(t,t);mpz_add(t,t,one);mpz_mul_2exp(x,x,QGB);mpz_tdiv_q(x,x,t);}
    qgSeries(v,x,2);mpz_mul_2exp(v,v,2);qgSet(&qAtT[i],v);}
  /* ln 2 = 2 atanh(1/3) */
  mpz_tdiv_q_ui(x,one,3);qgSeries(ln2,x,3);mpz_mul_2exp(ln2,ln2,1);qgSet(&qLn2,ln2);
  mpz_mul_2exp(t,one,QGB);mpz_tdiv_q(t,t,ln2);qgSet(&qLog2e,t);
  {mpz_t ln10;mpz_init(ln10);mpz_tdiv_q_ui(x,one,9);qgSeries(ln10,x,3);mpz_mul_2exp(ln10,ln10,1);   /* ln(5/4) = 2 atanh(1/9); ln 10 = 3 ln2 + ln(5/4) */
    mpz_addmul_ui(ln10,ln2,3);mpz_mul_2exp(t,ln2,QGB);mpz_tdiv_q(t,t,ln10);qgSet(&qLog10_2,t);mpz_clear(ln10);}
  /* 2^(i/1024) = exp(i ln2/1024); log2(1+i/1024) = 2 atanh(i/(2048+i)) / ln2 */
  for(int i=0;i<=(1<<QE2B);i++){mpz_mul_ui(x,ln2,(unsigned long)i);mpz_tdiv_q_2exp(x,x,QE2B);qgSeries(v,x,1);qgSet(&qE2T[i],v);}
  for(int i=0;i<=(1<<QL2B);i++){mpz_mul_ui(x,one,(unsigned long)i);mpz_tdiv_q_ui(x,x,(unsigned long)((2<<QL2B)+i));qgSeries(v,x,3);mpz_mul_2exp(v,v,1+QGB);mpz_tdiv_q(v,v,ln2);qgSet(&qL2T[i],v);}
  mpz_clears(pi,one,x,v,t,ln2,NULL);
}

#define TAU (M_PI*2)

static inline q32 clampd(q32 v,q32 a,q32 b){return v<a?a:v>b?b:v;}
static inline int clampi(int v,int a,int b){return v<a?a:v>b?b:v;}
static inline q32 lerp(q32 a,q32 b,q32 t){return a+QM((b-a),t);}
static inline q32 maxd(q32 a,q32 b){return a>b?a:b;}
static inline q32 mind(q32 a,q32 b){return a<b?a:b;}
static inline q32 hyp2(q32 a,q32 b){return qsqrt(QM(a,a)+QM(b,b));}
static inline q32 hyp3(q32 a,q32 b,q32 c){return qsqrt(QM(a,a)+QM(b,b)+QM(c,c));}
/* bring a vector's largest component to 1 before hyp3: the cross product of a big triangle's edges is thousands of square metres, its square wraps
   past 2^31, and the "unit" normal came out 65536 long (a white firefly in RAYTRACE, wrong light in LUSH) */
static inline void nrmScale(q32*x,q32*y,q32*z){const q32 m=qmax(qabs(*x),qmax(qabs(*y),qabs(*z)));if(m>0){*x=QD(*x,m);*y=QD(*y,m);*z=QD(*z,m);}}
static inline q32 jsround(q32 x){return qfloor(x+QL(5,10));}
static q32 wrapA(q32 a){a=qmod(a+M_PI,TAU);if(a<0)a+=TAU;return a-M_PI;}

/* a 32-bit (or 24-bit) integer as a fraction of 1 */
static inline q32 u32unit(uint32_t h){return (q32)h;}
static inline q32 u24unit(uint32_t h){return (q32)h<<8;}
/* seeded world RNG: mulberry32, bit-identical to the JS one */
static uint32_t rngState=1;
static void rngSeed(uint32_t a){rngState=a;}
static q32 RNG(void){
  rngState+=0x6D2B79F5u;uint32_t a=rngState;
  uint32_t t=(a^(a>>15))*(1u|a);
  t=(t+((t^(t>>7))*(61u|t)))^t;
  return u32unit(t^(t>>14));
}
static q32 rr(q32 a,q32 b){return a+QM((b-a),RNG());}
/* gameplay randomness (Math.random) */
static uint64_t rndState=0x9E3779B97F4A7C15ull;
static q32 frand(void){rndState^=rndState<<13;rndState^=rndState>>7;rndState^=rndState<<17;return (q32)(rndState>>32);}
static uint32_t frandU32(void){frand();return (uint32_t)(rndState>>32);}
static q32 rnd(q32 a,q32 b){return a+QM((b-a),frand());}

static q32 hash2(int x,int y,int s){
  uint32_t h=(uint32_t)x*374761393u+(uint32_t)y*668265263u+(uint32_t)s*1442695041u;
  h=(h^(h>>13))*1274126177u;h^=h>>16;
  return u32unit(h);
}
static q32 vnoise(q32 x,q32 y,int s,int P){
  int xi=QT(qfloor(x)),yi=QT(qfloor(y));
  q32 fx=x-qfloor(x),fy=y-qfloor(y),u=QM(QM(fx,fx),(QI(3)-2*fx)),v=QM(QM(fy,fy),(QI(3)-2*fy));
  int x1=xi+1,y1=yi+1;
  if(P){xi=((xi%P)+P)%P;yi=((yi%P)+P)%P;x1=((x1%P)+P)%P;y1=((y1%P)+P)%P;}
  q32 a=hash2(xi,yi,s),b=hash2(x1,yi,s),c=hash2(xi,y1,s),d=hash2(x1,y1,s);
  return a+QM((b-a),u)+QM((c-a),v)+QM(QM((a-b-c+d),u),v);
}

/* ---------------- 3x4 affine matrices ---------------- */
typedef struct{q32 m[12];}M34;
static const M34 I3={{QI(1),0,0,0,0,QI(1),0,0,0,0,QI(1),0}};
static M34 mMul(M34 a,M34 b){const q32*A=a.m,*B=b.m;M34 r;q32*R=r.m;
  R[0]=QM(A[0],B[0])+QM(A[1],B[4])+QM(A[2],B[8]);R[1]=QM(A[0],B[1])+QM(A[1],B[5])+QM(A[2],B[9]);R[2]=QM(A[0],B[2])+QM(A[1],B[6])+QM(A[2],B[10]);R[3]=QM(A[0],B[3])+QM(A[1],B[7])+QM(A[2],B[11])+A[3];
  R[4]=QM(A[4],B[0])+QM(A[5],B[4])+QM(A[6],B[8]);R[5]=QM(A[4],B[1])+QM(A[5],B[5])+QM(A[6],B[9]);R[6]=QM(A[4],B[2])+QM(A[5],B[6])+QM(A[6],B[10]);R[7]=QM(A[4],B[3])+QM(A[5],B[7])+QM(A[6],B[11])+A[7];
  R[8]=QM(A[8],B[0])+QM(A[9],B[4])+QM(A[10],B[8]);R[9]=QM(A[8],B[1])+QM(A[9],B[5])+QM(A[10],B[9]);R[10]=QM(A[8],B[2])+QM(A[9],B[6])+QM(A[10],B[10]);R[11]=QM(A[8],B[3])+QM(A[9],B[7])+QM(A[10],B[11])+A[11];
  return r;}
static M34 mT(q32 x,q32 y,q32 z){M34 r={{QI(1),0,0,x,0,QI(1),0,y,0,0,QI(1),z}};return r;}
static M34 mS(q32 x,q32 y,q32 z){M34 r={{x,0,0,0,0,y,0,0,0,0,z,0}};return r;}
static M34 mRX(q32 a){q32 c=qcos(a),s=qsin(a);M34 r={{QI(1),0,0,0,0,c,-s,0,0,s,c,0}};return r;}
static M34 mRY(q32 a){q32 c=qcos(a),s=qsin(a);M34 r={{c,0,s,0,0,QI(1),0,0,-s,0,c,0}};return r;}
static M34 mRZ(q32 a){q32 c=qcos(a),s=qsin(a);M34 r={{c,-s,0,0,s,c,0,0,0,0,QI(1),0}};return r;}
static M34 mRaw(q32 a,q32 b,q32 c,q32 d,q32 e,q32 f,q32 g,q32 h,q32 i,q32 j,q32 k,q32 l){M34 r={{a,b,c,d,e,f,g,h,i,j,k,l}};return r;}
static M34 mC(int n,...){va_list ap;va_start(ap,n);M34 r=va_arg(ap,M34);for(int i=1;i<n;i++)r=mMul(r,va_arg(ap,M34));va_end(ap);return r;}

/* ---------------- pixels: 0x00RRGGBB ---------------- */
#define PACK(r,g,b) ((uint32_t)((QT(((r)+0)))<<16|(QT(((g)+0)))<<8|(QT(((b)+0)))))

/* ---------------- procedural 32x32 textures ---------------- */
#define TS 32
enum{TX_GRASS,TX_WHEAT,TX_SUN,TX_PLOW,TX_ROAD,TX_SCORCH,TX_DUCK,TX_PLANK,TX_SAND,TX_BARK,TX_LEAF,TX_OLIVE,TX_BURNT,TX_PLASTER,TX_ROOF,TX_CONC,TX_DRONE,TX_CRATE,TX_DIRT,TX_HAY,TX_FLAT,TX_FOREST,TX_CAMO,TX_SKIN,TX_BRICK,TX_COUNT};
static uint32_t TEXD[TX_COUNT][TS*TS];
static q32 TEXA[TX_COUNT][3];
static q32 nz(int x,int y,int sc,int s){return vnoise(QI(x)/sc,QI(y)/sc,s,TS/sc);}
#define hh hash2
#define RET(a,b,c) do{o[0]=(a);o[1]=(b);o[2]=(c);return;}while(0)
static int imin3(int a,int b,int c){int m=a<b?a:b;return m<c?m:c;}
static void texel(int id,int x,int y,q32*o){
  q32 k,r,g,b,q,n;
  switch(id){
  case TX_GRASS:
    n=QM(nz(x,y,8,1),QL(6,10))+QM(nz(x,y,4,2),QL(4,10));k=QL(72,100)+QM(QL(55,100),n);r=80*k;g=116*k;b=46*k;q=hh(x,y,3);
    if(q>QL(9,10)){r+=QI(26);g+=QI(32);b+=QI(12);}else if(q<QL(8,100)){r-=QI(16);g-=QI(20);b-=QI(8);}
    if(nz(x,y,16,4)>QL(7,10)){r+=QI(34);g+=QI(16);b+=QI(4);}RET(r,g,b);
  case TX_WHEAT:
    k=QL(86,100)+QM(QL(28,100),nz(x,y,8,5));r=214*k;g=176*k;b=86*k;if((x&3)==0){r=QM(r,QL(76,100));g=QM(g,QL(72,100));b=QM(b,QL(66,100));}
    q=hh(x,y,6);if(q>QL(86,100)){r+=QI(24);g+=QI(22);b+=QI(10);}else if(q<QL(5,100)){r=QM(r,QL(8,10));g=QM(g,QL(78,100));}RET(r,g,b);
  case TX_SUN:{
    k=QL(8,10)+QM(QL(4,10),nz(x,y,4,7));r=60*k;g=94*k;b=34*k;int cx=x>>3,cy=y>>3;q32 jx=QM(hh(cx,cy,8),QL(24,10))-QL(12,10),jy=QM(hh(cx,cy,9),QL(24,10))-QL(12,10),dx=QI(x)-(QI(cx*8)+QL(35,10)+jx),dy=QI(y)-(QI(cy*8)+QL(35,10)+jy),d=qsqrt(QM(dx,dx)+QM(dy,dy));
    if(d<QL(11,10)){r=QI(96);g=QI(58);b=QI(22);}else if(d<QL(26,10)){q=QL(9,10)+QM(QL(2,10),hh(x,y,10));r=238*q;g=192*q;b=36*q;}RET(r,g,b);}
  case TX_PLOW:{k=QL(8,10)+QM(QL(35,100),nz(x,y,8,11));q32 f=(y&3)<2?QI(1):QL(7,10);RET(QM(112*k,f),QM(84*k,f),QM(60*k,f));}
  case TX_ROAD:
    k=QL(84,100)+QM(QL(3,10),nz(x,y,8,12));if(abs(x-8)<2||abs(x-24)<2)k=QM(k,QL(78,100));if(hh(x,y,13)>QL(94,100))k=QM(k,QL(125,100));RET(134*k,118*k,94*k);
  case TX_SCORCH:
    k=QL(65,100)+QM(QL(55,100),nz(x,y,8,14));q=hh(x,y,15);if(q<QL(16,100))RET(QI(28),QI(24),QI(22));if(q>QL(96,100))RET(QI(124),QI(118),QI(108));RET(64*k,56*k,48*k);
  case TX_DUCK:
    if(y%6==5)RET(QI(54),QI(42),QI(30));
    k=QL(82,100)+QM(QL(25,100),nz(x,y,8,16))+QM(QL(12,100),hh(0,y/6,17));RET(126*k,96*k,62*k);
  case TX_PLANK:{int ly=y&7;if(ly==0)RET(QI(50),QI(38),QI(26));if((x&15)==3&&ly==4)RET(QI(70),QI(70),QI(72));k=QL(8,10)+QM(QL(18,100),hh(0,y>>3,18))+QM(QL(14,100),nz(x,y,4,19));RET(128*k,96*k,62*k);}
  case TX_SAND:{int row=y>>3,lx=(x+((row&1)?8:0))&15,ly=y&7,e=imin3(lx,15-lx,ly);if(7-ly<e)e=7-ly;if(e==0)RET(QI(104),QI(90),QI(62));
    k=QM((QL(84,100)+QL(4,100)*(e<3?e:3)),(QL(92,100)+QM(QL(16,100),nz(x,y,4,20))));RET(178*k,158*k,110*k);}
  case TX_BARK:k=QL(68,100)+QM(QL(42,100),hh(x,0,21))+QM(QL(16,100),nz(x,y,8,22));RET(86*k,66*k,48*k);
  case TX_LEAF:{int bx=x>>1,by=y>>1;q=hh(bx,by,23);if(hh(bx,by,24)<QL(12,100))RET(QI(26),QI(42),QI(20));if(q>QL(93,100))RET(QI(92),QI(132),QI(56));k=QL(7,10)+QM(QL(5,10),q);RET(52*k,88*k,36*k);}
  case TX_OLIVE:k=QL(9,10)+QM(QL(14,100),nz(x,y,8,25));if((x&15)==0||(y&15)==0)k=QM(k,QL(72,100));if((x&15)==3&&(y&15)==3)k=QM(k,QL(6,10));RET(92*k,100*k,62*k);
  case TX_BURNT:q=hh(x,y,26);if(q<QL(1,10))RET(QI(28),QI(24),QI(22));if(nz(x,y,8,27)>QL(6,10)){k=QL(8,10)+QM(QL(3,10),q);RET(148*k,78*k,40*k);}k=QL(7,10)+QM(QL(5,10),nz(x,y,4,28));RET(68*k,48*k,38*k);
  case TX_PLASTER:
    if(nz(x,y,16,29)>QL(66,100)){int row=y>>2,lx=(x+((row&1)?4:0))&7;if((y&3)==0||lx==0)RET(QI(150),QI(140),QI(128));k=QL(85,100)+QM(QL(25,100),hh(x>>3,row,30));RET(172*k,88*k,64*k);}
    if(qabs(nz(x,y,4,31)-QL(5,10))<QL(3,100))RET(QI(118),QI(112),QI(104));
    k=QL(92,100)+QM(QL(1,10),nz(x,y,8,32));RET(216*k,210*k,194*k);
  case TX_ROOF:k=QM(((x&3)<2?QL(106,100):QL(82,100)),(QL(9,10)+QM(QL(15,100),nz(x,y,8,33))));if(nz(x,y,16,34)>QL(72,100))RET(96*k,112*k,80*k);RET(128*k,132*k,136*k);
  case TX_CONC:k=QL(85,100)+QM(QL(22,100),nz(x,y,8,35))+QM(QL(8,100),hh(x,y,36));RET(154*k,150*k,142*k);
  case TX_DRONE:k=QL(9,10)+QM(QL(1,10),hh(x,y,37));if((x&15)==0)k=QM(k,QL(75,100));RET(60*k,62*k,66*k);
  case TX_CRATE:
    if(x<2||x>29||y<2||y>29)RET(QI(66),QI(78),QI(44));
    if((x&7)==0)RET(QI(56),QI(66),QI(38));
    if(y>12&&y<19&&x>6&&x<25&&x%3!=0&&y%3!=2)RET(QI(196),QI(192),QI(160));
    k=QL(88,100)+QM(QL(18,100),nz(x,y,4,38));RET(86*k,100*k,60*k);
  case TX_DIRT:if(hh(x,y,41)>QL(95,100))RET(QI(140),QI(128),QI(110));k=QL(74,100)+QM(QL(46,100),nz(x,y,8,39))+QM(QL(1,10),nz(x,y,4,40));RET(110*k,88*k,64*k);
  case TX_HAY:k=QL(82,100)+QM(QL(3,10),nz(x,y,4,42));if(hh(x,y,43)>QL(8,10))RET(QI(226),QI(198),QI(120));RET(198*k,168*k,94*k);
  case TX_FLAT:RET(QI(255),QI(255),QI(255));
  case TX_FOREST:if(hh(x,y,45)>QL(85,100))RET(QI(112),QI(86),QI(46));k=QL(76,100)+QM(QL(45,100),nz(x,y,8,44));RET(60*k,78*k,40*k);
  case TX_CAMO:if(hh(x>>1,y>>1,46)>QL(93,100))RET(QI(58),QI(56),QI(42));if(nz(x,y,8,47)>QL(6,10))RET(QI(76),QI(86),QI(52));if(nz(x,y,4,48)>QL(66,100))RET(QI(142),QI(128),QI(96));RET(QI(110),QI(112),QI(78));
  case TX_SKIN:k=QL(95,100)+QM(QL(8,100),hh(x,y,49));RET(208*k,166*k,134*k);
  case TX_BRICK:{int row=y>>2,ox=(row&1)?4:0,lx=(x+ox)&7;if((y&3)==0||lx==0)RET(QI(146),QI(138),QI(126));k=QL(82,100)+QM(QL(3,10),hh((x+ox)>>3,row,50));RET(168*k,86*k,62*k);}
  }
  RET(QI(255),0,QI(255));
}
static void genTextures(void){
  for(int id=0;id<TX_COUNT;id++){q32 sr=0,sg=0,sb=0;
    for(int y=0;y<TS;y++)for(int x=0;x<TS;x++){q32 c[3];texel(id,x,y,c);
      int r=clampi(QT(c[0]),0,255),g=clampi(QT(c[1]),0,255),b=clampi(QT(c[2]),0,255);
      TEXD[id][y*TS+x]=PACK(QI(r),QI(g),QI(b));sr+=QI(r);sg+=QI(g);sb+=QI(b);}
    TEXA[id][0]=sr/1024;TEXA[id][1]=sg/1024;TEXA[id][2]=sb/1024;}
}

/* ---------------- light & sky panorama ---------------- */
static q32 LX=-QL(42,100),LY=QL(78,100),LZ=-QL(46,100);
#define AMB QL(44,100)
#define DIF QL(6,10)
static const q32 FOGC[3]={QI(196),QI(204),QI(207)};
#define SKW 512
#define SKH 160
#define SKE0 (-QL(12,100))
#define SKE1 QL(155,100)
static uint32_t SKY[SKW*SKH];
#define LSKW 2048
#define LSKH 384
static uint32_t*LSKY=NULL;   /* LUSH sky panorama, made on first use */
static void genSky(void){
  q32 l=hyp3(LX,LY,LZ);LX=QD(LX,l);LY=QD(LY,l);LZ=QD(LZ,l);
  q32 sa=qatan2(LX,LZ),se=qasin(LY),sx=QM(qsin(sa),qcos(se)),sz=QM(qcos(sa),qcos(se)),sy=qsin(se);
  static const q32 plumes[5][2]={{QL(6,10),QL(3,100)},{QL(19,10),QL(45,1000)},{QL(35,10),QL(28,1000)},{QL(47,10),QL(55,1000)},{QL(56,10),QL(26,1000)}};
  for(int r=0;r<SKH;r++){
    q32 e=SKE1-QM((QI(r)+QL(5,10))/SKH,(SKE1-SKE0));
    for(int u=0;u<SKW;u++){
      q32 a=QM(QI(u)/SKW,TAU),cr=FOGC[0],cg=FOGC[1],cb=FOGC[2];
      if(e>0){
        q32 t=qpow(clampd(QD(e,QL(12,10)),0,QI(1)),QL(55,100));cr=lerp(FOGC[0],QI(70),t);cg=lerp(FOGC[1],QI(118),t);cb=lerp(FOGC[2],QI(188),t);
        if(e>QL(3,100)){q32 d=QD(QI(1),qtan(e)),px=qfloor(QM(QM(qsin(a),d),QL(9,10))*6)/6,pz=qfloor(QM(QM(qcos(a),d),QL(9,10))*6)/6;
          q32 n=QM(vnoise(QM(px,QL(13,10)),QM(pz,QL(13,10)),61,0),QL(65,100))+QM(vnoise(QM(px,QL(31,10)),QM(pz,QL(31,10)),62,0),QL(35,100));
          if(n>QL(56,100)){q32 k=clampd(QD((n-QL(56,100)),QL(2,10)),0,QI(1)),fade=QM(clampd(QD((e-QL(3,100)),QL(14,100)),0,QI(1)),(QL(6,10)+QM(QL(4,10),k))),sh=QL(84,100)+QM(QL(16,100),k);cr=lerp(cr,236*sh,fade);cg=lerp(cg,238*sh,fade);cb=lerp(cb,236*sh,fade);}}
        for(int i=0;i<5;i++){q32 da=qabs(wrapA(a-plumes[i][0])),w=QM(plumes[i][1],(QI(1)+e*9));
          if(e<QL(34,100)&&da<w){q32 k=QM(QM((QI(1)-QD(da,w)),clampd(QI(1)-QD(e,QL(34,100)),0,QI(1))),QL(9,10));cr=lerp(cr,QI(92),k);cg=lerp(cg,QI(88),k);cb=lerp(cb,QI(86),k);
            if(e<QL(12,1000)){cr=lerp(cr,QI(235),QL(6,10));cg=lerp(cg,QI(120),QL(6,10));cb=lerp(cb,QI(50),QL(6,10));}}}
        q32 sil=QL(6,1000)+QM(QL(14,1000),vnoise(a*18,QL(5,10),64,0))+QM(QL(6,1000),vnoise(a*60,QL(5,10),65,0));
        if(e<sil){cr=lerp(cr,QI(128),QL(55,100));cg=lerp(cg,QI(140),QL(55,100));cb=lerp(cb,QI(140),QL(55,100));}
        q32 dot=QM(QM(qsin(a),qcos(e)),sx)+QM(QM(qcos(a),qcos(e)),sz)+QM(qsin(e),sy),sd=qacos(clampd(dot,QI(-1),QI(1)));
        if(sd<QL(4,100)){cr=QI(255);cg=QI(250);cb=QI(228);}else if(sd<QL(26,100)){q32 k=QM(QM((QI(1)-QD(sd,QL(26,100))),(QI(1)-QD(sd,QL(26,100)))),QL(5,10));cr=lerp(cr,QI(255),k);cg=lerp(cg,QI(244),k);cb=lerp(cb,QI(210),k);}
      }
      SKY[r*SKW+u]=PACK(QI(QT(cr)),QI(QT(cg)),QI(QT(cb)));
    }
  }
}

/* ---------------- framebuffer & resolution ---------------- */
static int CW=1280,CH=720;          /* window size in pixels */
static q32 UI=QI(1);                 /* HUD scale */
static int W=320,H=180;             /* internal render resolution */
static q32 HW=QI(160),HH=QI(90),FOC=QI(120),KX=QI(1),KY=QI(1),KXN=QI(1),KYN=QI(1);
static uint32_t*pix=NULL;static q32*zb=NULL;static int*skyCol=NULL,*skyColL=NULL;
static const int RES[]={160,240,320,400,480,640,800};static int resIdx=2;
enum{M_VIRTUA,M_QUAKE,M_VECTOR,M_LUSH,M_RT};
static int MODE=0;static const char*MODES[]={"VIRTUA","QUAKE","VECTOR","LUSH","RAYTRACE"};
#define NMODES 5
#define RTM M_RT  /* hybrid path tracer: raster G-buffer + BVH-traced sun shadows and bounce light */
/* RAYTRACE G-buffer: albedo, world normal, flags (1 lit, 2 self-lit, |4 viewmodel), additive emission */
static uint32_t*gAlb=NULL,*gEmi=NULL;static q32*gNrm=NULL;static uint8_t*gFlg=NULL;
static uint8_t*gMat=NULL;static int RT_MID=0;   /* Chambord surface material per pixel (see kDetail) */
/* RAYTRACE water layer: nearest water surface per pixel (1/z, colour, opacity, normal), traced for reflections */
static q32*gWz=NULL,*gWn=NULL;static uint32_t*gWc=NULL;static uint8_t*gWa=NULL;
#define LUSHY (MODE==M_LUSH||MODE==RTM)  /* the LUSH world (flat colours, scenery, water) is also what the path tracer lights */
static void rtResize(void);
static void setRes(void){
  int L=RES[resIdx];q32 k=QI(L)/(CW>CH?CW:CH);
  W=QT(jsround(CW*k));if(W<80)W=80;H=QT(jsround(CH*k));if(H<60)H=60;
  free(pix);free(zb);free(skyCol);free(skyColL);
  pix=calloc((size_t)W*H,4);zb=calloc((size_t)W*H,sizeof(q32));skyCol=calloc(W,sizeof(int));skyColL=calloc(W,sizeof(int));
  HW=QD(QI(W),QI(2));HH=QD(QI(H),QI(2));FOC=mind(QD(HH,qtan(34*M_PI/180)),QD(HW,qtan(31*M_PI/180)));
  KX=QM(QD(HW,FOC),QL(103,100));KY=QM(QD(HH,FOC),QL(103,100));KXN=qsqrt(QI(1)+QM(KX,KX));KYN=qsqrt(QI(1)+QM(KY,KY));
  for(int x=0;x<W;x++)skyCol[x]=QT(jsround(QD(qatan(QD((QI(x)+QL(5,10)-HW),FOC)),TAU)*SKW));
  for(int x=0;x<W;x++)skyColL[x]=QT(jsround(QD(qatan(QD((QI(x)+QL(5,10)-HW),FOC)),TAU)*LSKW));
  rtResize();
}

/* =====================================================================
 *  RASTERIZER
 * ===================================================================== */
static q32 CX=0,CY=0,CZ=0,CYAW=0,CPIT=0,M00=QI(1),M02=0,M10=0,M11=QI(1),M12=0,M20=0,M21=0,M22=QI(1);
static M34 CMAT={{QI(1),0,0,0,0,QI(1),0,0,0,0,QI(1),0}};
#define NEAR QL(6,100)
static q32 FAR=QI(82),FOG0=QI(26),FOGK=QI(1)/(82-26);
static void setCamera(q32 x,q32 y,q32 z,q32 yaw,q32 pit){
  CX=x;CY=y;CZ=z;CYAW=yaw;CPIT=pit;
  q32 cr=qcos(yaw),sr=qsin(yaw),cp=qcos(pit),sp=qsin(pit);
  M00=cr;M02=-sr;M10=QM(-sr,sp);M11=cp;M12=QM(-cr,sp);M20=QM(sr,cp);M21=sp;M22=QM(cr,cp);
  CMAT=mRaw(M00,0,M02,-(QM(M00,x)+QM(M02,z)),M10,M11,M12,-(QM(M10,x)+QM(M11,y)+QM(M12,z)),M20,M21,M22,-(QM(M20,x)+QM(M21,y)+QM(M22,z)));
}
static q32 PV[24],CVv[15];
#define CV CVv
static const uint32_t*MT=TEXD[0];
static q32 MLR=QI(1),MLG=QI(1),MLB=QI(1),MCR=0,MCG=0,MCB=0,MA=QI(1),ZS=QI(1);
static int MBL=0,MTWO=0,NOFOG=0;
static q32 MTR=QI(1),MTG=QI(1),MTB=QI(1),RNX=0,RNY=QI(1),RNZ=0,MLK=QI(1);static int RT_SELF=0,rtAllSelf=0; /* RAYTRACE: unlit tint, world normal, self-lit */
static q32 WR=QI(60),WG=QI(240),WB=QI(90),FR=QI(196),FG=QI(204),FB=QI(207);static int triCount=0;
/* LUSH base colour per texture id (TX order) */
static const q32 LUSHC[TX_COUNT][3]={{QI(92),QI(172),QI(60)},{QI(232),QI(192),QI(84)},{QI(104),QI(152),QI(50)},{QI(140),QI(96),QI(60)},{QI(198),QI(172),QI(126)},{QI(78),QI(66),QI(58)},{QI(156),QI(114),QI(70)},{QI(166),QI(122),QI(76)},{QI(216),QI(192),QI(134)},{QI(124),QI(86),QI(58)},
  {QI(64),QI(152),QI(62)},{QI(104),QI(124),QI(66)},{QI(128),QI(84),QI(60)},{QI(240),QI(232),QI(214)},{QI(204),QI(92),QI(62)},{QI(196),QI(192),QI(182)},{QI(76),QI(80),QI(90)},{QI(104),QI(128),QI(66)},{QI(146),QI(108),QI(72)},{QI(236),QI(204),QI(112)},
  {QI(255),QI(255),QI(255)},{QI(66),QI(126),QI(50)},{QI(108),QI(126),QI(74)},{QI(232),QI(184),QI(150)},{QI(204),QI(100),QI(72)}};
/* ---------------- LUSH surface detail: painterly 128x128 maps, mipmapped down to 1x1 ----------------
 * Each texel is a per-channel multiplier on the flat LUSH colour (128 = 1.0) and the top byte is a
 * stable strand / leaf id that the splat pass uses, so fur and leaves keep their place as things move.
 * Every map is normalised to a mean of exactly 1.0, so far away (deep mips) LUSH keeps its old colours. */
enum{LD_GRASS,LD_WHEAT,LD_SOIL,LD_SAND,LD_LEAF,LD_BARK,LD_FUR,LD_WOOL,LD_WOOD,LD_PLASTER,LD_ROOF,LD_BRICK,LD_STONE,LD_HAY,LD_COUNT};
/* surface classes: what the splat pass does with a pixel */
enum{LC_NONE,LC_GROUND,LC_GRASS,LC_PLANT,LC_VIVID,LC_FRUIT,LC_BARK,LC_FUR,LC_WOOL};
#define LDS 128
#define LDL 8
static uint32_t*LDM[LD_COUNT][LDL];static int ldReady=0;
static const signed char TXLD[TX_COUNT]={LD_GRASS,LD_WHEAT,LD_LEAF,LD_SOIL,LD_SOIL,LD_SOIL,LD_WOOD,LD_WOOD,LD_SAND,LD_BARK,LD_LEAF,-1,LD_SOIL,LD_PLASTER,LD_ROOF,LD_STONE,-1,LD_WOOD,LD_SOIL,LD_HAY,-1,LD_LEAF,-1,-1,LD_BRICK};
/* rough log2 / 2^x (piecewise linear between powers of two, within 6%): plenty for picking mip levels, and no divides */
static inline q32 qlog2F(q32 v){if(v<=0)return -QI(64);const int hb=63-__builtin_clzll((uint64_t)v);const q32 m=hb>=32?v>>(hb-32):v<<(32-hb);return QI(hb-32)+(m-QI(1));}
static inline q32 qpow2F(q32 L){const int ip=(int)(L>>32);const q32 m=QI(1)+(L-QI(ip));return ip>=30?QSAT:ip>=0?m<<ip:ip>-32?m>>(-ip):0;}
static q32 ldz(int x,int y,int sc,int s){return vnoise(QI(x)/sc,QI(y)/sc,s,LDS/sc);}
static int ldw(int v,int n){return ((v%n)+n)%n;}
/* nearest jittered point of a periodic cell grid: returns F1 distance in texels, the cell's hash and the offset to its point */
static q32 ldCell(int x,int y,int cs,int s,q32*hq,q32*ox,q32*oy){
  const int n=LDS/cs,cx=x/cs,cy=y/cs;q32 best=QI(999);
  for(int dy=-1;dy<=1;dy++)for(int dx=-1;dx<=1;dx++){const int gx=cx+dx,gy=cy+dy,wx=ldw(gx,n),wy=ldw(gy,n);
    const q32 px=QI(gx*cs)+QM(QI(cs),QL(15,100)+QM(QL(7,10),hash2(wx,wy,s))),py=QI(gy*cs)+QM(QI(cs),QL(15,100)+QM(QL(7,10),hash2(wx,wy,s+1)));
    const q32 ddx=QI(x)+QL(5,10)-px,ddy=QI(y)+QL(5,10)-py,d=hyp2(ddx,ddy);if(d<best){best=d;*hq=hash2(wx,wy,s+2);*ox=ddx;*oy=ddy;}}
  return best;
}
static void ldTexel(int id,int x,int y,q32*o,int*hv){
  q32 m=QI(1),t0=QI(1),t1=QI(1),t2=QI(1),h,ox,oy;*hv=0;
  switch(id){
  case LD_GRASS:{ /* seen from above: soft clumps, dashes of lit blades, dark gaps between them */
    m=QL(86,100)+QM(QL(22,100),ldz(x,y,32,401))+QM(QL(1,10),ldz(x,y,8,402));
    const int o=QT(hash2(x,0,403)*4);h=hash2(x,((y+o)>>2)&31,404);
    if(h>QL(78,100)){m=QM(m,QL(111,100));t0=QL(105,100);t1=QL(106,100);t2=QL(84,100);}else if(h<QL(14,100)){m=QM(m,QL(84,100));t0=QL(9,10);t1=QL(97,100);t2=QL(106,100);}
    *hv=QT(hash2(x,(y+o)>>2,405)*255);break;}
  case LD_WHEAT:{m=QL(9,10)+QM(QL(2,10),ldz(x,y,16,411))+QM(QL(18,100),hash2(x>>1,0,412)-QL(5,10));if((x&7)==0)m=QM(m,QL(8,10));h=hash2(x>>1,y>>2,413);if(h>QL(9,10)){m=QM(m,QL(118,100));t2=QL(8,10);}*hv=QT(h*255);break;}
  case LD_SOIL:{const q32 d=ldCell(x,y,8,421,&h,&ox,&oy);m=QL(8,10)+QM(QL(3,10),clampd(QI(1)-QD(d,QI(5)),0,QI(1)))-QM(QL(4,100),ox+oy)/4+QM(QL(12,100),ldz(x,y,32,424));if(d>QI(5))m=QM(m,QL(85,100));*hv=QT(h*255);break;}
  case LD_SAND:{m=QL(94,100)+QM(QL(12,100),hash2(x,y,431)-QL(5,10))+QM(QL(7,100),qsin(QM(QI(x)+QM(QI(6),ldz(x,y,32,432)),TAU/16)));break;}
  case LD_LEAF:{ /* overlapping leaves, each lit from above with a lighter midrib, dark depth between them */
    const int cs=16,n=LDS/cs,cx=x/cs,cy=y/cs;q32 bestP=-QI(1),sh=QL(52,100);int lid=0;
    for(int dy=-1;dy<=1;dy++)for(int dx=-1;dx<=1;dx++)for(int k=0;k<2;k++){const int gx=cx+dx,gy=cy+dy,wx=ldw(gx,n),wy=ldw(gy,n),s=441+k*7;
      const q32 px=QI(gx*cs)+QM(QI(cs),hash2(wx,wy,s)),py=QI(gy*cs)+QM(QI(cs),hash2(wx,wy,s+1)),a=QM(TAU,hash2(wx,wy,s+2)),r=QI(6)+QM(QI(4),hash2(wx,wy,s+3)),pr=hash2(wx,wy,s+4);
      const q32 ddx=QI(x)+QL(5,10)-px,ddy=QI(y)+QL(5,10)-py,ca=qcos(a),sa=qsin(a),lx=QM(ddx,ca)+QM(ddy,sa),ly=QM(-ddx,sa)+QM(ddy,ca);
      const q32 u=QD(lx,r),v=QD(ly,QM(r,QL(45,100))),d=QM(u,u)+QM(v,v);
      if(d<QI(1)&&pr>bestP){bestP=pr;lid=(wx*31+wy*7+k*101)&255;
        sh=QL(8,10)+QM(QL(36,100),QI(1)-d)-QM(QL(2,10),QD(ddy,r))/2+(qabs(ly)<QL(6,10)&&qabs(u)<QL(8,10)?QL(1,10):0)+QM(QL(16,100),hash2(lid,1,448)-QL(5,10));}}
    m=QM(sh,QL(84,100)+QM(QL(32,100),ldz(x,y,64,449)));
    if(bestP>=0){const q32 w=hash2(lid,2,447);t0=QL(96,100)+QM(QL(12,100),w);t1=QL(1,1)+QM(QL(5,100),w);t2=QL(1,1)-QM(QL(14,100),w);}else{t0=QL(9,10);t1=QL(96,100);t2=QL(108,100);}
    *hv=lid;break;}
  case LD_BARK:{const q32 w=QD(QI(x*7),QI(LDS))+QM(QL(9,10),ldz(x,y,32,451)-QL(5,10)),rg=qabs(qsin(QM(w,M_PI)));
    m=QL(68,100)+QM(QL(42,100),qsqrt(rg))+QM(QL(1,10),ldz(x,y,8,452)-QL(5,10));if(rg<QL(25,100)){t0=QL(9,10);t1=QL(92,100);t2=QL(1,1);}break;}
  case LD_FUR:{ /* strands hanging down v, in loose clumps, light tips */
    const int seg=y>>4;const q32 f=QD(QI(y&15),QI(16)),sm=QM(QM(f,f),QI(3)-2*f);
    q32 s=0;for(int k=-1;k<=1;k++){const int xx=ldw(x+k,LDS),wk=k?1:2;s+=wk*lerp(hash2(xx,seg&7,461),hash2(xx,(seg+1)&7,461),sm);}s/=4;
    m=QM(QL(74,100)+QM(QL(48,100),s),QL(9,10)+QM(QL(2,10),ldz(x,y,32,462)));if(s>QL(68,100)){t0=QL(104,100);t1=QL(102,100);t2=QL(96,100);}
    *hv=QT(hash2(x,seg&7,463)*255);break;}
  case LD_WOOL:{const q32 d=ldCell(x,y,8,471,&h,&ox,&oy);const q32 b=clampd(QI(1)-QD(d,QL(55,10)),0,QI(1));
    m=QL(74,100)+QM(QL(4,10),qsqrt(b))-QM(QL(5,100),oy)/2+QM(QL(1,10),ldz(x,y,32,472));*hv=QT(h*255);break;}
  case LD_WOOD:{if((y&15)==0){m=QL(6,10);break;}const q32 g=qsin(QM(QI(y)+QM(QI(5),ldz(x,y,32,481)),TAU/5));m=QL(92,100)+QM(QL(7,100),g)+QM(QL(14,100),hash2(0,y>>4,482)-QL(5,10))+QM(QL(5,100),ldz(x,y,8,483)-QL(5,10));break;}
  case LD_PLASTER:m=QL(93,100)+QM(QL(1,10),ldz(x,y,32,491))+QM(QL(4,100),ldz(x,y,8,492));break;
  case LD_ROOF:{const int r=y>>3,lx=(x+((r&1)?8:0))&15,ly=y&7;if(ly==7||lx==0){m=QL(7,10);break;}m=QL(112,100)-QD(QI(ly),QI(30))+QM(QL(14,100),hash2((x+((r&1)?8:0))>>4,r,501)-QL(5,10));break;}
  case LD_BRICK:{const int r=y>>3,lx=(x+((r&1)?8:0))&15;if((y&7)==0||lx==0){m=QL(118,100);t0=QL(92,100);t1=QL(1,1);t2=QL(112,100);break;}m=QL(94,100)+QM(QL(2,10),hash2((x+((r&1)?8:0))>>4,r,511)-QL(5,10))+QM(QL(6,100),ldz(x,y,8,512));break;}
  case LD_STONE:{if((y&31)==0||((x+((y>>5)&1)*16)&31)==0){m=QL(8,10);break;}m=QL(94,100)+QM(QL(12,100),ldz(x,y,16,521))+QM(QL(6,100),hash2(x,y,522)-QL(5,10));break;}
  case LD_HAY:{h=hash2((x+y)>>1,(x-y+256)>>3,531);m=QL(84,100)+QM(QL(3,10),h);*hv=QT(h*255);break;}
  }
  o[0]=QM(m,t0);o[1]=QM(m,t1);o[2]=QM(m,t2);
}
static void lushMaps(void){
  if(ldReady)return;
  ldReady=1;
  static q32 acc[LDS*LDS*3];static int hvs[LDS*LDS];
  for(int d=0;d<LD_COUNT;d++){
    q32 sum[3]={0,0,0};
    for(int y=0;y<LDS;y++)for(int x=0;x<LDS;x++){q32*o=acc+(y*LDS+x)*3;ldTexel(d,x,y,o,&hvs[y*LDS+x]);for(int k=0;k<3;k++)sum[k]+=o[k]/(LDS*LDS);}
    for(int l=0;l<LDL;l++)LDM[d][l]=malloc(sizeof(uint32_t)*(size_t)((LDS>>l)*(LDS>>l)));
    for(int i=0;i<LDS*LDS;i++){int c[3];for(int k=0;k<3;k++)c[k]=clampi(QT(QM(QD(acc[i*3+k],sum[k]),QI(128))+QL(5,10)),0,255);LDM[d][0][i]=(uint32_t)hvs[i]<<24|(uint32_t)c[0]<<16|(uint32_t)c[1]<<8|(uint32_t)c[2];}
    for(int l=1;l<LDL;l++){const int s=LDS>>l;const uint32_t*a=LDM[d][l-1];
      for(int y=0;y<s;y++)for(int x=0;x<s;x++){const uint32_t p0=a[(y*2)*s*2+x*2],p1=a[(y*2)*s*2+x*2+1],p2=a[(y*2+1)*s*2+x*2],p3=a[(y*2+1)*s*2+x*2+1];uint32_t o=p0&0xff000000u;
        for(int sh=0;sh<24;sh+=8)o|=(((p0>>sh&255)+(p1>>sh&255)+(p2>>sh&255)+(p3>>sh&255)+2)>>2)<<sh;LDM[d][l][y*s+x]=o;}}
  }
}
static int lCl=0,lDt=-1,lFc=0,lFd=-1,lTexCur=TX_FLAT;   /* class + detail map of the face being drawn; lFc/lFd forced by the caller */
#define LCW 384   /* light cache: 0.5 m texels over the 192 m steppe */
#define LCTS 16
#define LCT (LCW/LCTS)
static uint8_t*lcMap=NULL;static int lShade=256,lcOn=0;   /* lcOn: this frame's ground reads the cache */static void lcPrepare(void);static int lcAt(q32 x,q32 z);static void lcStale(q32 x,q32 z,q32 r);   /* lShade: light at the feet of what is being drawn (0..256) */
static uint8_t*lCls=NULL,*lHv=NULL,*lLen=NULL;static int lFurL=10;   /* lLen: fur length per pixel in 4 mm steps */
static uint32_t*lSrc=NULL;   /* per pixel: class, strand id; copy for the splat pass */
static const uint32_t*const*LDP=NULL;static q32 lLodT[LDL-1];   /* the face's mip chain and per-level 1/z thresholds */
static q32 lBR=0,lBG=0,lBB=0;   /* graded base colour before the fruit glint */
/* what kind of surface a LUSH colour is: the caller may force it, textured materials map directly, flat colours go by hue */
static void lushPick(q32 r,q32 g,q32 b){
  if(lFc){lCl=lFc;lDt=lFd;return;}
  if(lTexCur!=TX_FLAT){lDt=TXLD[lTexCur];lCl=lTexCur==TX_BARK?LC_BARK:(lTexCur==TX_LEAF||lTexCur==TX_FOREST||lTexCur==TX_GRASS||lTexCur==TX_SUN)?LC_PLANT:LC_NONE;return;}
  const q32 mx=qmax(r,qmax(g,b)),mn=qmin(r,qmin(g,b));lDt=-1;lCl=LC_NONE;
  if(g>r+r/10&&g>b+b/6&&mx-mn>QI(24)){lCl=LC_PLANT;lDt=LD_LEAF;return;}
  if(mx>QI(110)&&mx-mn>QM(mx,QL(5,10)))lCl=LC_VIVID;
}
static void lushFur(int c){lFc=c;lFd=c==LC_FUR?LD_FUR:c==LC_WOOL?LD_WOOL:-1;if(!c)lFurL=10;}
static void lushFurLen(int mm){lFurL=clampi(mm/4,1,255);}
static void lushSat(q32 s){const q32 l=(MCR*3+MCG*6+MCB)/10;MCR=l+QM(MCR-l,s);MCG=l+QM(MCG-l,s);MCB=l+QM(MCB-l,s);}
/* lush shading: sunlit faces warm, shadowed faces cool */
static void setLush(q32 r,q32 g,q32 b,q32 L){
  lushPick(r,g,b);
  if(MODE==RTM){MCR=r>QI(255)?QI(255):r;MCG=g>QI(255)?QI(255):g;MCB=b>QI(255)?QI(255):b;MLK=L;MBL=0;MTWO=0; /* the tracer does the lighting */
    if(lCl==LC_PLANT||lCl==LC_FRUIT)lushSat(QL(12,10));else if(lCl==LC_VIVID)lushSat(QL(11,10));
    MCR=clampd(MCR,0,QI(255));MCG=clampd(MCG,0,QI(255));MCB=clampd(MCB,0,QI(255));lBR=MCR;lBG=MCG;lBB=MCB;return;}
  if(lCl==LC_FUR||lCl==LC_WOOL)L+=QM(QL(84,100)-L,QL(35,100));   /* fur scatters light: softer facets */
  const q32 k=L<AMB?0:L>AMB+DIF?QI(1):QD((L-AMB),DIF);
  MCR=QM(QM(r,L),(QL(88,100)+QM(QL(18,100),k)));MCG=QM(QM(g,L),(QL(95,100)+QM(QL(7,100),k)));MCB=QM(QM(b,L),(QL(112,100)-QM(QL(2,10),k)));
  switch(lCl){ /* juicier plants: warm yellow-green in the sun, deep blue-green in the shade, petals and fruit a little glowing */
    case LC_PLANT:lushSat(QL(116,100));MCR+=QM(QI(14),k)-QM(QI(6),QI(1)-k);MCG+=QM(QI(10),k);MCB+=QM(QI(8),QI(1)-k)-QM(QI(6),k);break;
    case LC_GRASS:MCR+=QM(QI(8),k)-QM(QI(4),QI(1)-k);MCB+=QM(QI(6),QI(1)-k)-QM(QI(4),k);break;
    case LC_VIVID:lushSat(QL(118,100));MCR=QM(MCR,QL(105,100))+QM(QI(8),k);MCG=QM(MCG,QL(105,100))+QM(QI(6),k);MCB=QM(MCB,QL(105,100));break;
    case LC_FRUIT:lushSat(QL(13,10));MCR=QM(MCR,QL(106,100));MCG=QM(MCG,QL(104,100));break;
    default:break;}
  if(lShade<256){const q32 f=QI(lShade)/256,sh=QI(1)-f;MCR=QM(MCR,f-QM(sh,QL(16,100)));MCG=QM(MCG,f);MCB=QM(MCB,f+QM(sh,QL(17,100)));}
  MCR=clampd(MCR,0,QI(255));MCG=clampd(MCG,0,QI(255));MCB=clampd(MCB,0,QI(255));lBR=MCR;lBG=MCG;lBB=MCB;
  MBL=0;MTWO=0;
}
/* blend: 0 opaque, 1 darken (shadows/rotor blur), 2 additive (glow), 3 alpha MA (lush water); j = per-face shade (lush only) */
static void setMatJ(int tex,q32 tr,q32 tg,q32 tb,q32 L,int blend,int two,q32 j){
  if(MODE==M_QUAKE)L=jsround(L*10)/10;
  MTR=tr;MTG=tg;MTB=tb;
  MT=TEXD[tex];MLR=QM(tr,L);MLG=QM(tg,L);MLB=QM(tb,L);
  if(LUSHY){const q32*A=LUSHC[tex];lTexCur=tex;setLush(QM(QM(A[0],tr),j),QM(QM(A[1],tg),j),QM(QM(A[2],tb),j),L);lTexCur=TX_FLAT;}
  else{const q32*A=TEXA[tex];MCR=mind(QI(255),QM(A[0],MLR));MCG=mind(QI(255),QM(A[1],MLG));MCB=mind(QI(255),QM(A[2],MLB));}
  MBL=blend;MTWO=two;
}
static void setMat(int tex,q32 tr,q32 tg,q32 tb,q32 L,int blend,int two){setMatJ(tex,tr,tg,tb,L,blend,two,QI(1));}
static void setWire(q32 r,q32 g,q32 b){WR=r;WG=g;WB=b;}
static inline int tex5(q32 v){return (int)QT(v)&31;}

static void rasterTri(int a,int b,int c,int mask){
  const q32 x0=PV[a],y0=PV[a+1],x1=PV[b],y1=PV[b+1],x2=PV[c],y2=PV[c+1];
  const q32 e1x=x1-x0,e1y=y1-y0,e2x=x2-x0,e2y=y2-y0,area=QM(e1x,e2y)-QM(e2x,e1y);
  if(!(area>QL(1,100000))){if(!MTWO||!(area<-QL(1,100000)))return;}
  triCount++;
  const q32 ia=QD(QI(1),area),z0=PV[a+2],zd1=PV[b+2]-z0,zd2=PV[c+2]-z0,dzx=QM((QM(zd1,e2y)-QM(zd2,e1y)),ia),dzy=QM((QM(zd2,e1x)-QM(zd1,e2x)),ia);
  const q32 f0=PV[a+5],fd1=PV[b+5]-f0,fd2=PV[c+5]-f0,dfx=QM((QM(fd1,e2y)-QM(fd2,e1y)),ia),dfy=QM((QM(fd2,e1x)-QM(fd1,e2x)),ia);
  const int mode=MODE,blend=MBL;
  q32 u0=0,dux=0,duy=0,v0=0,dvx=0,dvy=0;
  const uint32_t*const*ldp=(mode==M_LUSH||mode==RTM)&&blend==0?LDP:NULL;
  if((mode==M_QUAKE||ldp)&&blend==0){u0=PV[a+3];q32 ud1=PV[b+3]-u0,ud2=PV[c+3]-u0;dux=QM((QM(ud1,e2y)-QM(ud2,e1y)),ia);duy=QM((QM(ud2,e1x)-QM(ud1,e2x)),ia);
    v0=PV[a+4];q32 vd1=PV[b+4]-v0,vd2=PV[c+4]-v0;dvx=QM((QM(vd1,e2y)-QM(vd2,e1y)),ia);dvy=QM((QM(vd2,e1x)-QM(vd1,e2x)),ia);}
  q32 tx=x0,ty=y0,mx=x1,my=y1,bx=x2,by=y2,t;
  if(my<ty){t=mx;mx=tx;tx=t;t=my;my=ty;ty=t;}
  if(by<ty){t=bx;bx=tx;tx=t;t=by;by=ty;ty=t;}
  if(by<my){t=bx;bx=mx;mx=t;t=by;by=my;my=t;}
  int ys=QT(qceil(ty-QL(5,10)));if(ys<0)ys=0;
  int ye=QT(qceil(by-QL(5,10)));if(ye>H)ye=H;
  if(ys>=ye)return;
  const q32 sL=QD((bx-tx),(by-ty)),sA=my>ty?QD((mx-tx),(my-ty)):0,sB=by>my?QD((bx-mx),(by-my)):0;
  q32*const zbuf=zb;uint32_t*const px=pix;const int Wd=W;const q32 fr=FR,fg=FG,fb=FB;
  q32 b1x=0,b1y=0,b2x=0,b2y=0,t0=QI(-1),t1=QI(-1),t2=QI(-1);
  if(mode==M_VECTOR&&blend==0){b1x=QM(e2y,ia);b1y=QM(-e2x,ia);b2x=QM(-e1y,ia);b2y=QM(e1x,ia);q32 aa=QD(QL(75,100),qabs(area));
    if(mask&2)t0=QM(hyp2(x2-x1,y2-y1),aa);
    if(mask&4)t1=QM(hyp2(e2x,e2y),aa);
    if(mask&1)t2=QM(hyp2(e1x,e1y),aa);}
  const q32 cr=MCR,cg=MCG,cb=MCB,lr=MLR,lg=MLG,lb=MLB,wr=WR,wg=WG,wb=WB;const uint32_t*tex=MT;
  for(int y=ys;y<ye;y++){
    const q32 yc=QI(y)+QL(5,10),xl=tx+QM((yc-ty),sL),xm=yc<my?tx+QM((yc-ty),sA):mx+QM((yc-my),sB);
    q32 xa,xb;if(xl<xm){xa=xl;xb=xm;}else{xa=xm;xb=xl;}
    int xs=QT(qceil(xa-QL(5,10)));if(xs<0)xs=0;
    int xe=QT(qceil(xb-QL(5,10)));if(xe>Wd)xe=Wd;
    if(xs>=xe)continue;
    const q32 ddx=QI(xs)+QL(5,10)-x0,ddy=yc-y0;
    q32 iz=z0+QM(ddx,dzx)+QM(ddy,dzy);int i=y*Wd+xs;const int end=y*Wd+xe;
    if(mode==RTM&&(blend==1||blend==2)){for(;i<end;i++){if(iz>zbuf[i]){
        if(blend==1){if(gFlg[i])gAlb[i]=(gAlb[i]>>1)&0x7f7f7f;else px[i]=(px[i]>>1)&0x7f7f7f;}
        else{const uint32_t q=gEmi[i];int r=(int)((q>>16)&255)+QT(cr),g=(int)((q>>8)&255)+QT(cg),bb=(int)(q&255)+QT(cb);
          if(r>255)r=255;
          if(g>255)g=255;
          if(bb>255)bb=255;
          gEmi[i]=PACK(QI(r),QI(g),QI(bb));}}iz+=dzx;}continue;}
    if(blend==1){for(;i<end;i++){if(iz>zbuf[i])px[i]=(px[i]>>1)&0x7f7f7f;iz+=dzx;}continue;}
    if(blend==2){for(;i<end;i++){if(iz>zbuf[i]){const uint32_t p=px[i];int r=(int)((p>>16)&255)+QT(cr),g=(int)((p>>8)&255)+QT(cg),bb=(int)(p&255)+QT(cb);
      if(r>255)r=255;
      if(g>255)g=255;
      if(bb>255)bb=255;
      px[i]=PACK(QI(r),QI(g),QI(bb));}iz+=dzx;}continue;}
    if(mode==RTM&&blend==3){const uint32_t wc=PACK(cr,cg,cb);const uint8_t wa=QT((MA*255));const q32 nx=RNX,ny=RNY,nz=RNZ;
      for(;i<end;i++){if(iz>zbuf[i]&&iz>gWz[i]){gWz[i]=iz;gWc[i]=wc;gWa[i]=wa;gWn[i*3]=nx;gWn[i*3+1]=ny;gWn[i*3+2]=nz;}iz+=dzx;}continue;}
    q32 ff=f0+QM(ddx,dfx)+QM(ddy,dfy);
    if(blend==3){const q32 ma=MA,mb=QI(1)-MA;for(;i<end;i++){if(iz>zbuf[i]){if(mode==M_LUSH)lCls[i]=0;const q32 f=ff<0?0:ff>QI(1)?QI(1):ff;const uint32_t p=px[i];
      px[i]=PACK(QM((cr+QM((fr-cr),f)),ma)+((p>>16)&255)*mb,QM((cg+QM((fg-cg),f)),ma)+((p>>8)&255)*mb,QM((cb+QM((fb-cb),f)),ma)+(p&255)*mb);}iz+=dzx;ff+=dfx;}continue;}
    if(mode==M_LUSH){ /* flat colour times the surface detail map (mip picked per pixel from 1/z), plus the class for the splat pass */
      const uint8_t cl=(uint8_t)lCl;uint8_t*const lc=lCls,*const lh=lHv;
      if(ldp){const int ci0=QT(cr),ci1=QT(cg),ci2=QT(cb);const q32*lt=lLodT;const uint8_t*const lcm=(cl==LC_GROUND||cl==LC_GRASS)&&lcOn?lcMap:NULL;q32 uu=u0+QM(ddx,dux)+QM(ddy,duy),vv=v0+QM(ddx,dvx)+QM(ddy,dvy);
        for(;i<end;i++){if(iz>zbuf[i]){zbuf[i]=iz;const q32 w=QD(QI(1),iz);const int tu=(int)(QM(uu,w)>>31),tv=(int)(QM(vv,w)>>31);int l=0;while(l<LDL-1&&iz<lt[l])l++;
          const int sz=LDS>>l,mk=sz-1;const uint32_t m=ldp[l][((tv>>l)&mk)*sz+((tu>>l)&mk)];
          int r=(ci0*(int)((m>>16)&255))>>7,g=(ci1*(int)((m>>8)&255))>>7,bb=(ci2*(int)(m&255))>>7;
          if(lcm){ /* baked sun shadow and sky occlusion, bilinear, shadows a little cool */
            const q32 cu=((QM(uu,w)-QI(8192))>>4)-QL(5,10),cv=((QM(vv,w)-QI(8192))>>4)-QL(5,10);const int ix=(int)(cu>>32),iy=(int)(cv>>32);
            if(ix>=0&&iy>=0&&ix<LCW-1&&iy<LCW-1){const int fx=(int)((cu>>24)&255),fy=(int)((cv>>24)&255);const uint8_t*q=lcm+iy*LCW+ix;
              const int L=((q[0]*(256-fx)+q[1]*fx)*(256-fy)+(q[LCW]*(256-fx)+q[LCW+1]*fx)*fy)>>16,sh=255-L,Lr=L-((sh*40)>>8),Lb=L+((sh*44)>>8);
              r=(r*Lr)>>8;g=(g*L)>>8;bb=(bb*(Lb>255?255:Lb))>>8;}}
          if(r>255)r=255;if(g>255)g=255;if(bb>255)bb=255;
          const q32 f=ff<0?0:ff>QI(1)?QI(1):ff,R=QI(r),G=QI(g),B=QI(bb);px[i]=PACK(R+QM((fr-R),f),G+QM((fg-G),f),B+QM((fb-B),f));lc[i]=cl;lh[i]=(uint8_t)(m>>24);lLen[i]=(uint8_t)lFurL;}
          iz+=dzx;ff+=dfx;uu+=dux;vv+=dvx;}
      }else for(;i<end;i++){if(iz>zbuf[i]){zbuf[i]=iz;const q32 f=ff<0?0:ff>QI(1)?QI(1):ff;px[i]=PACK(cr+QM((fr-cr),f),cg+QM((fg-cg),f),cb+QM((fb-cb),f));lc[i]=cl|0x80;lh[i]=0;}iz+=dzx;ff+=dfx;}
    }else if(mode==M_VIRTUA){
      for(;i<end;i++){if(iz>zbuf[i]){zbuf[i]=iz;const q32 f=ff<0?0:ff>QI(1)?QI(1):ff;px[i]=PACK(cr+QM((fr-cr),f),cg+QM((fg-cg),f),cb+QM((fb-cb),f));}iz+=dzx;ff+=dfx;}
    }else if(mode==M_VECTOR){
      q32 q1=QM(ddx,b1x)+QM(ddy,b1y),q2=QM(ddx,b2x)+QM(ddy,b2y);
      for(;i<end;i++){if(iz>zbuf[i]){zbuf[i]=iz;if((QI(1)-q1-q2)<t0||q1<t1||q2<t2){const q32 f=QI(1)-(ff<0?0:ff>QI(1)?QI(1):ff);px[i]=PACK(QM(wr,f),QM(wg,f),QM(wb,f));}else px[i]=0x070a07;}iz+=dzx;ff+=dfx;q1+=b1x;q2+=b2x;}
    }else if(mode==RTM){ /* flat LUSH albedo, unlit (self-lit things keep their light) */
      const int self=RT_SELF|rtAllSelf;const q32 k=self?MLK:QI(1);q32 r=QM(cr,k),g=QM(cg,k),bb=QM(cb,k);if(r>QI(255))r=QI(255);if(g>QI(255))g=QI(255);if(bb>QI(255))bb=QI(255);
      const uint32_t al=PACK(r,g,bb);const uint8_t fl=(uint8_t)((self?2:1)|(NOFOG?4:0)),mid=(uint8_t)(self?0:RT_MID);const q32 nx=RNX,ny=RNY,nz=RNZ;
      const uint8_t cl=(uint8_t)lCl;
      if(ldp&&!self){const int ci0=QT(r),ci1=QT(g),ci2=QT(bb);const q32*lt=lLodT;q32 uu=u0+QM(ddx,dux)+QM(ddy,duy),vv=v0+QM(ddx,dvx)+QM(ddy,dvy);
        for(;i<end;i++){if(iz>zbuf[i]){zbuf[i]=iz;const q32 w=QD(QI(1),iz);const int tu=(int)(QM(uu,w)>>31),tv=(int)(QM(vv,w)>>31);int l=0;while(l<LDL-1&&iz<lt[l])l++;
          const int sz=LDS>>l,mk=sz-1;const uint32_t m=ldp[l][((tv>>l)&mk)*sz+((tu>>l)&mk)];
          int dr=(ci0*(int)((m>>16)&255))>>7,dg=(ci1*(int)((m>>8)&255))>>7,db=(ci2*(int)(m&255))>>7;if(dr>255)dr=255;if(dg>255)dg=255;if(db>255)db=255;
          gAlb[i]=(uint32_t)dr<<16|(uint32_t)dg<<8|(uint32_t)db;gFlg[i]=fl;gMat[i]=mid;gNrm[i*3]=nx;gNrm[i*3+1]=ny;gNrm[i*3+2]=nz;lCls[i]=cl;lHv[i]=(uint8_t)(m>>24);lLen[i]=(uint8_t)lFurL;}
          iz+=dzx;uu+=dux;vv+=dvx;}
      }else for(;i<end;i++){if(iz>zbuf[i]){zbuf[i]=iz;gAlb[i]=al;gFlg[i]=fl;gMat[i]=mid;gNrm[i*3]=nx;gNrm[i*3+1]=ny;gNrm[i*3+2]=nz;lCls[i]=self?0:cl|0x80;lHv[i]=0;}iz+=dzx;}
    }else{ /* QUAKE: perspective-correct textures */
      q32 uu=u0+QM(ddx,dux)+QM(ddy,duy),vv=v0+QM(ddx,dvx)+QM(ddy,dvy);
      for(;i<end;i++){if(iz>zbuf[i]){zbuf[i]=iz;const q32 w=QD(QI(1),iz);const uint32_t p=tex[(tex5(QM(vv,w))<<5)|tex5(QM(uu,w))];
        q32 r=((p>>16)&255)*lr,g=((p>>8)&255)*lg,bb=(p&255)*lb;if(r>QI(255))r=QI(255);if(g>QI(255))g=QI(255);if(bb>QI(255))bb=QI(255);
        const q32 f=ff<0?0:ff>QI(1)?QI(1):ff;px[i]=PACK(r+QM((fr-r),f),g+QM((fg-g),f),bb+QM((fb-bb),f));}iz+=dzx;uu+=dux;vv+=dvx;ff+=dfx;}
    }
  }
}
static void projRaw(int s,q32 x,q32 y,q32 z,q32 u,q32 v){
  const q32 q=QD(QI(1),z);q32 sx=HW+QM(QM(x,FOC),q),sy=HH-QM(QM(y,FOC),q);
  const q32 iz=QM(q,ZS);PV[s]=sx;PV[s+1]=sy;PV[s+2]=iz;
  PV[s+3]=QM((u+QI(8192)),iz);PV[s+4]=QM((v+QI(8192)),iz);
  const q32 f=NOFOG?0:QM((z-FOG0),FOGK);PV[s+5]=f<0?0:f>QI(1)?QI(1):f;
}
static void proj(int s,int o){projRaw(s,CV[o],CV[o+1],CV[o+2],CV[o+3],CV[o+4]);}
static void projI(int s,int a,int b){const q32 za=CV[a+2],t=QD((NEAR-za),(CV[b+2]-za));
  projRaw(s,CV[a]+QM((CV[b]-CV[a]),t),CV[a+1]+QM((CV[b+1]-CV[a+1]),t),NEAR,CV[a+3]+QM((CV[b+3]-CV[a+3]),t),CV[a+4]+QM((CV[b+4]-CV[a+4]),t));}
/* A triangle that runs from right beside the eye far out to the side (a 64 m field tile, the floor of a hall)
   projects to screen coordinates in the hundreds of thousands once it is clipped at the near plane, and
   rasterTri's edge products then overflow Q32.32: the area's sign comes out wrong and the triangle is
   dropped, which left holes of bare sky in the ground. Such triangles are clipped in camera space instead,
   against the near plane and a guard band eight times wider than the view, and drawn as a fan. */
static int pvBig(int s){return qabs(PV[s])>QI(16000)||qabs(PV[s+1])>QI(16000);}
static q32 clipD(int p,const q32*v){
  const q32 GX=8*KX,GY=8*KY;
  switch(p){case 0:return v[2]-NEAR;case 1:return QM(GX,v[2])-v[0];case 2:return QM(GX,v[2])+v[0];case 3:return QM(GY,v[2])-v[1];default:return QM(GY,v[2])+v[1];}}
static void triClipBig(int mask){
  q32 A[10][5],B[10][5];int fa[10],fb[10],n=3;
  for(int k=0;k<3;k++){for(int c=0;c<5;c++)A[k][c]=CV[k*5+c];fa[k]=(mask>>k)&1;}
  for(int p=0;p<5;p++){int m=0;
    for(int i=0;i<n;i++){const q32*P=A[i],*Q=A[(i+1)%n];const q32 dp=clipD(p,P),dq=clipD(p,Q);
      if(dp>=0){for(int c=0;c<5;c++)B[m][c]=P[c];fb[m++]=fa[i];}
      if((dp>=0)!=(dq>=0)){const q32 t=QD(dp,dp-dq);for(int c=0;c<5;c++)B[m][c]=P[c]+QM(Q[c]-P[c],t);fb[m++]=dp>=0?0:fa[i];}}
    n=m;if(n<3)return;for(int i=0;i<n;i++){for(int c=0;c<5;c++)A[i][c]=B[i][c];fa[i]=fb[i];}}
  for(int i=1;i+1<n;i++){projRaw(0,A[0][0],A[0][1],A[0][2],A[0][3],A[0][4]);projRaw(6,A[i][0],A[i][1],A[i][2],A[i][3],A[i][4]);projRaw(12,A[i+1][0],A[i+1][1],A[i+1][2],A[i+1][3],A[i+1][4]);
    rasterTri(0,6,12,(i==1?fa[0]:0)|(fa[i]<<1)|((i+2==n?fa[n-1]:0)<<2));}
}
/* triangle in camera space (CV), frustum reject, near-plane clip, rasterize */
static void tri3(int mask){
  const q32 z0=CV[2],z1=CV[7],z2=CV[12];
  if(z0<NEAR&&z1<NEAR&&z2<NEAR)return;
  if(z0>FAR&&z1>FAR&&z2>FAR)return;
  const q32 x0=CV[0],x1=CV[5],x2=CV[10];
  if(x0>QM(z0,KX)&&x1>QM(z1,KX)&&x2>QM(z2,KX))return;
  if(-x0>QM(z0,KX)&&-x1>QM(z1,KX)&&-x2>QM(z2,KX))return;
  const q32 y0=CV[1],y1=CV[6],y2=CV[11];
  if(y0>QM(z0,KY)&&y1>QM(z1,KY)&&y2>QM(z2,KY))return;
  if(-y0>QM(z0,KY)&&-y1>QM(z1,KY)&&-y2>QM(z2,KY))return;
  LDP=NULL;
  if((MODE==M_LUSH||MODE==RTM)&&MBL==0){
    if(lDt>=0){ /* texels per metre from the uv and camera-space areas: the 1/z where each mip level takes over */
      const q32 a1=CV[8]-CV[3],b1=CV[9]-CV[4],a2=CV[13]-CV[3],b2=CV[14]-CV[4],uvA=qabs(QM(a1,b2)-QM(a2,b1));
      const q32 ux=x1-x0,uy=y1-y0,uz=z1-z0,vx=x2-x0,vy=y2-y0,vz=z2-z0,cx=QM(uy,vz)-QM(uz,vy),cy=QM(uz,vx)-QM(ux,vz),cz=QM(ux,vy)-QM(uy,vx),cc=QM(cx,cx)+QM(cy,cy)+QM(cz,cz);
      if(uvA>QL(1,100)&&cc>QL(1,1000000)){ /* (16 uvA^2 / |cross|^2)^(1/4) * ZS / (1.5 FOC), in logs */
        const q32 K=qpow2F((QI(4)+2*qlog2F(uvA)-qlog2F(cc))/4+qlog2F(ZS)-qlog2F(QM(FOC,QL(15,10))));LDP=(const uint32_t*const*)LDM[lDt];for(int l=0;l<LDL-1;l++)lLodT[l]=K>>l;}
    }
    if(lCl==LC_FRUIT&&MODE==M_LUSH){ /* a glossy glint: the sun mirrored off the face */
      const q32 ux=x1-x0,uy=y1-y0,uz=z1-z0,vx=x2-x0,vy=y2-y0,vz=z2-z0;q32 nx=QM(uy,vz)-QM(uz,vy),ny=QM(uz,vx)-QM(ux,vz),nzz=QM(ux,vy)-QM(uy,vx);
      if(QM(nx,x0)+QM(ny,y0)+QM(nzz,z0)>0){nx=-nx;ny=-ny;nzz=-nzz;}nrmScale(&nx,&ny,&nzz);q32 l=hyp3(nx,ny,nzz);if(l==0)l=QI(1);nx=QD(nx,l);ny=QD(ny,l);nzz=QD(nzz,l);
      const q32 cx=(x0+x1+x2)/3,cy=(y0+y1+y2)/3,cz=(z0+z1+z2)/3;q32 e=hyp3(cx,cy,cz);if(e==0)e=QI(1);const q32 dx=QD(cx,e),dy=QD(cy,e),dz=QD(cz,e),dn=QM(dx,nx)+QM(dy,ny)+QM(dz,nzz);
      const q32 rx=dx-QM(2*dn,nx),ry=dy-QM(2*dn,ny),rz=dz-QM(2*dn,nzz),sx=QM(M00,LX)+QM(M02,LZ),sy=QM(M10,LX)+QM(M11,LY)+QM(M12,LZ),sz=QM(M20,LX)+QM(M21,LY)+QM(M22,LZ);
      const q32 sp=QM(rx,sx)+QM(ry,sy)+QM(rz,sz),g=sp>QL(5,10)?QM(qpow(sp,QI(12)),QI(150)):0;
      MCR=mind(QI(255),lBR+g);MCG=mind(QI(255),lBG+g);MCB=mind(QI(255),lBB+QM(g,QL(9,10)));}
  }
  if(MODE==RTM){ /* face normal in camera space, facing the eye, rotated back to world */
    const q32 ux=x1-x0,uy=y1-y0,uz=z1-z0,vx=x2-x0,vy=y2-y0,vz=z2-z0;q32 nx=QM(uy,vz)-QM(uz,vy),ny=QM(uz,vx)-QM(ux,vz),nzz=QM(ux,vy)-QM(uy,vx);
    if(QM(nx,x0)+QM(ny,y0)+QM(nzz,z0)>0){nx=-nx;ny=-ny;nzz=-nzz;}nrmScale(&nx,&ny,&nzz);q32 l=hyp3(nx,ny,nzz);if(l==0)l=QI(1);nx=QD(nx,l);ny=QD(ny,l);nzz=QD(nzz,l);
    RNX=QM(M00,nx)+QM(M10,ny)+QM(M20,nzz);RNY=QM(M11,ny)+QM(M21,nzz);RNZ=QM(M02,nx)+QM(M12,ny)+QM(M22,nzz);
    if(MTWO&&MBL==0&&LUSHY){RNY=qabs(RNY)+QL(13,10);l=hyp3(RNX,RNY,RNZ);RNX=QD(RNX,l);RNY=QD(RNY,l);RNZ=QD(RNZ,l);}} /* thin leaves and blades: light them like the ground they grow from */
  const int i0=z0>=NEAR,i1=z1>=NEAR,i2=z2>=NEAR;
  if(i0&&i1&&i2){proj(0,0);proj(6,5);proj(12,10);if(pvBig(0)||pvBig(6)||pvBig(12)){triClipBig(mask);return;}rasterTri(0,6,12,mask);return;}
  const int n=i0+i1+i2;
  const int k=n==1?(i0?0:i1?1:2):(!i0?1:!i1?2:0),k1=(k+1)%3,k2=(k+2)%3,A=k*5,B=k1*5,C=k2*5;
  const int mab=(mask>>k)&1,mbc=(mask>>k1)&1,mca=(mask>>k2)&1;
  if(n==1){proj(0,A);projI(6,A,B);projI(12,C,A);if(pvBig(0)||pvBig(6)||pvBig(12)){triClipBig(mask);return;}rasterTri(0,6,12,mab|(mca<<2));}
  else{proj(0,A);proj(6,B);projI(12,B,C);projI(18,C,A);if(pvBig(0)||pvBig(6)||pvBig(12)||pvBig(18)){triClipBig(mask);return;}rasterTri(0,6,12,mab|(mbc<<1));rasterTri(0,12,18,mca<<2);}
}
static void camXf(q32 x,q32 y,q32 z,int o){const q32 dx=x-CX,dy=y-CY,dz=z-CZ;CV[o]=QM(dx,M00)+QM(dz,M02);CV[o+1]=QM(dx,M10)+QM(dy,M11)+QM(dz,M12);CV[o+2]=QM(dx,M20)+QM(dy,M21)+QM(dz,M22);}
static void cvSet(int o,q32 x,q32 y,q32 z,q32 u,q32 v){CV[o]=x;CV[o+1]=y;CV[o+2]=z;CV[o+3]=u;CV[o+4]=v;}
static void wtri(q32 ax,q32 ay,q32 az,q32 bx,q32 by,q32 bz,q32 cx,q32 cy,q32 cz,q32 ua,q32 va,q32 ub,q32 vb,q32 uc,q32 vc,int mask){
  camXf(ax,ay,az,0);camXf(bx,by,bz,5);camXf(cx,cy,cz,10);CV[3]=ua;CV[4]=va;CV[8]=ub;CV[9]=vb;CV[13]=uc;CV[14]=vc;tri3(mask);}
static q32 triLight(q32 ax,q32 ay,q32 az,q32 bx,q32 by,q32 bz,q32 cx,q32 cy,q32 cz){
  const q32 ux=bx-ax,uy=by-ay,uz=bz-az,vx=cx-ax,vy=cy-ay,vz=cz-az,nx=QM(uy,vz)-QM(uz,vy),ny=QM(uz,vx)-QM(ux,vz),nzz=QM(ux,vy)-QM(uy,vx);
  q32 l=hyp3(nx,ny,nzz);if(l==0)l=QI(1);const q32 d=QD((QM(nx,LX)+QM(ny,LY)+QM(nzz,LZ)),l);return AMB+QM(DIF,(d>0?d:0));}

static void drawSky(void){
  if(MODE==RTM){memset(gFlg,0,(size_t)W*H);memset(gEmi,0,sizeof(uint32_t)*(size_t)W*H);memset(gWz,0,sizeof(q32)*(size_t)W*H);}
  if(LUSHY){
    memset(lCls,0,(size_t)W*H);
    const int base=QT(jsround(QD(CYAW,TAU)*LSKW));
    for(int y=0;y<H;y++){
      const q32 e=CPIT+qatan(QD((HH-(QI(y)+QL(5,10))),FOC));
      int r=QT(qfloor(QD((SKE1-e),(SKE1-SKE0))*LSKH));if(r<0)r=0;else if(r>=LSKH)r=LSKH-1;
      const int ro=r*LSKW,io=y*W;
      for(int x=0;x<W;x++)pix[io+x]=LSKY[ro+((base+skyColL[x])&(LSKW-1))];
    }
    return;
  }
  if(MODE==M_VECTOR){for(int i=0;i<W*H;i++)pix[i]=0x050705;int hy=QT(jsround(HH+QM(qtan(CPIT),FOC)));if(hy>=0&&hy<H){for(int x=0;x<W;x++)pix[hy*W+x]=0x326a2a;}return;}
  const int base=QT(jsround(QD(CYAW,TAU)*SKW));
  for(int y=0;y<H;y++){
    const q32 e=CPIT+qatan(QD((HH-(QI(y)+QL(5,10))),FOC));
    int r=QT(qfloor(QD((SKE1-e),(SKE1-SKE0))*SKH));if(r<0)r=0;else if(r>=SKH)r=SKH-1;
    const int ro=r*SKW,io=y*W;
    for(int x=0;x<W;x++)pix[io+x]=SKY[ro+((base+skyCol[x])&(SKW-1))];
  }
}

/* ---------------- mesh builder ---------------- */
typedef struct{q32 v[3];}V3;
#define V(a,b,c) ((V3){{(a),(b),(c)}})
static V3 v3sub(V3 a,V3 b){return V(a.v[0]-b.v[0],a.v[1]-b.v[1],a.v[2]-b.v[2]);}
static V3 v3cross(V3 a,V3 b){return V(QM(a.v[1],b.v[2])-QM(a.v[2],b.v[1]),QM(a.v[2],b.v[0])-QM(a.v[0],b.v[2]),QM(a.v[0],b.v[1])-QM(a.v[1],b.v[0]));}
static q32 v3dot(V3 a,V3 b){return QM(a.v[0],b.v[0])+QM(a.v[1],b.v[1])+QM(a.v[2],b.v[2]);}
typedef struct{q32 r,g,b;}Col3;
#define CL(a,b,c) ((Col3){(a),(b),(c)})
static const Col3 W1={QI(1),QI(1),QI(1)};
typedef struct{q32*p,*uv,*c;uint8_t*t,*e,*d,*m;int n,cap;q32 S;}MB;
static int mbMat=0;   /* material id stamped on new triangles (Chambord) */
static void mbInit(MB*b,q32 S){memset(b,0,sizeof*b);b->S=S;}
static void mbFree(MB*b){free(b->p);free(b->uv);free(b->c);free(b->t);free(b->e);free(b->d);free(b->m);memset(b,0,sizeof*b);}
static void mbGrow(MB*b){if(b->n<b->cap)return;int nc=b->cap?b->cap*2:64;
  b->p=realloc(b->p,sizeof(q32)*9*nc);b->uv=realloc(b->uv,sizeof(q32)*6*nc);b->c=realloc(b->c,sizeof(q32)*3*nc);
  b->t=realloc(b->t,nc);b->e=realloc(b->e,nc);b->d=realloc(b->d,nc);b->m=realloc(b->m,nc);b->cap=nc;}
static void uvOf(const MB*b,V3 p,V3 n,q32*u,q32*v){const q32 S=b->S,ax=qabs(n.v[0]),ay=qabs(n.v[1]),az=qabs(n.v[2]);
  if(ay>=ax&&ay>=az){*u=QM(p.v[0],S);*v=QM(p.v[2],S);return;}if(ax>=az){*u=QM(p.v[2],S);*v=QM(-p.v[1],S);return;}*u=QM(p.v[0],S);*v=QM(-p.v[1],S);}
static void mbTri(MB*b,V3 a,V3 bb,V3 c,int tex,Col3 col,int mask,int two,const V3*nrm,const V3*uvN){
  V3 n=v3cross(v3sub(bb,a),v3sub(c,a));
  if(nrm&&v3dot(n,*nrm)<0){V3 t=bb;bb=c;c=t;n=V(-n.v[0],-n.v[1],-n.v[2]);mask=((mask>>2)&1)|(mask&2)|((mask&1)<<2);}
  V3 un=uvN?*uvN:n;mbGrow(b);int i=b->n;
  q32*P=b->p+i*9;for(int k=0;k<3;k++){P[k]=a.v[k];P[3+k]=bb.v[k];P[6+k]=c.v[k];}
  q32*U=b->uv+i*6;uvOf(b,a,un,U,U+1);uvOf(b,bb,un,U+2,U+3);uvOf(b,c,un,U+4,U+5);
  b->t[i]=(uint8_t)tex;b->c[i*3]=col.r;b->c[i*3+1]=col.g;b->c[i*3+2]=col.b;b->e[i]=(uint8_t)mask;b->d[i]=two?1:0;b->m[i]=(uint8_t)mbMat;b->n++;
}
static void mbQuad(MB*b,V3 a,V3 bb,V3 c,V3 d,int tex,Col3 col,const V3*nrm,int two){
  if(nrm&&v3dot(v3cross(v3sub(bb,a),v3sub(c,a)),*nrm)<0){V3 t=bb;bb=d;d=t;}
  V3 un=nrm?*nrm:v3cross(v3sub(bb,a),v3sub(c,a));
  mbTri(b,a,bb,c,tex,col,3,two,NULL,&un);mbTri(b,a,c,d,tex,col,6,two,NULL,&un);
}
static void mbQuadN(MB*b,V3 a,V3 bb,V3 c,V3 d,int tex,Col3 col,V3 nrm,int two){mbQuad(b,a,bb,c,d,tex,col,&nrm,two);}
static void mbBox(MB*b,q32 x0,q32 y0,q32 z0,q32 x1,q32 y1,q32 z1,int tex,Col3 col,const char*skip){
  V3 P[8]={V(x0,y0,z0),V(x1,y0,z0),V(x1,y1,z0),V(x0,y1,z0),V(x0,y0,z1),V(x1,y0,z1),V(x1,y1,z1),V(x0,y1,z1)};
  mbQuadN(b,P[0],P[1],P[2],P[3],tex,col,V(0,0,QI(-1)),0);mbQuadN(b,P[4],P[5],P[6],P[7],tex,col,V(0,0,QI(1)),0);
  mbQuadN(b,P[0],P[3],P[7],P[4],tex,col,V(QI(-1),0,0),0);mbQuadN(b,P[1],P[2],P[6],P[5],tex,col,V(QI(1),0,0),0);
  if(!skip||!strchr(skip,'b'))mbQuadN(b,P[0],P[1],P[5],P[4],tex,col,V(0,QI(-1),0),0);
  if(!skip||!strchr(skip,'t'))mbQuadN(b,P[3],P[2],P[6],P[7],tex,col,V(0,QI(1),0),0);
}
static void mbCyl(MB*b,q32 cx,q32 cz,q32 y0,q32 y1,q32 r0,q32 r1,int seg,int tex,Col3 col,int caps){
  q32 hgtd=y1-y0;if(hgtd==0)hgtd=QI(1);const q32 sl=QD((r0-r1),hgtd);
  for(int i=0;i<seg;i++){
    const q32 a0=QM(QI(i)/seg,TAU),a1=QM(QI((i+1))/seg,TAU),am=(a0+a1)/2;
    V3 p0=V(cx+QM(qsin(a0),r0),y0,cz+QM(qcos(a0),r0)),p1=V(cx+QM(qsin(a1),r0),y0,cz+QM(qcos(a1),r0)),p2=V(cx+QM(qsin(a1),r1),y1,cz+QM(qcos(a1),r1)),p3=V(cx+QM(qsin(a0),r1),y1,cz+QM(qcos(a0),r1));
    mbQuadN(b,p0,p1,p2,p3,tex,col,V(qsin(am),sl,qcos(am)),0);
    if(caps){V3 up=V(0,QI(1),0),dn=V(0,QI(-1),0);if(r1>QL(1,1000))mbTri(b,V(cx,y1,cz),p3,p2,tex,col,2,0,&up,NULL);if(r0>QL(1,1000))mbTri(b,V(cx,y0,cz),p0,p1,tex,col,2,0,&dn,NULL);}
  }
}
static void mbPoly(MB*b,const V3*Vs,const int(*F)[3],int nf,int tex,Col3 col){
  for(int i=0;i<nf;i++){V3 a=Vs[F[i][0]],bb=Vs[F[i][1]],c=Vs[F[i][2]];V3 n=V(a.v[0]+bb.v[0]+c.v[0],a.v[1]+bb.v[1]+c.v[1],a.v[2]+bb.v[2]+c.v[2]);mbTri(b,a,bb,c,tex,col,7,0,&n,NULL);}}
static void mbIco(MB*b,q32 r,int tex,Col3 col){const q32 t=(QI(1)+qsqrt(QI(5)))/2;
  q32 raw[12][3]={{QI(-1),t,0},{QI(1),t,0},{QI(-1),-t,0},{QI(1),-t,0},{0,QI(-1),t},{0,QI(1),t},{0,QI(-1),-t},{0,QI(1),-t},{t,0,QI(-1)},{t,0,QI(1)},{-t,0,QI(-1)},{-t,0,QI(1)}};V3 Vs[12];
  for(int i=0;i<12;i++){q32 l=hyp3(raw[i][0],raw[i][1],raw[i][2]);Vs[i]=V(QM(QD(raw[i][0],l),r),QM(QD(raw[i][1],l),r),QM(QD(raw[i][2],l),r));}
  static const int F[20][3]={{0,11,5},{0,5,1},{0,1,7},{0,7,10},{0,10,11},{1,5,9},{5,11,4},{11,10,2},{10,7,6},{7,1,8},{3,9,4},{3,4,2},{3,2,6},{3,6,8},{3,8,9},{4,9,5},{2,4,11},{6,2,10},{8,6,7},{9,8,1}};
  mbPoly(b,Vs,F,20,tex,col);}
static void mbOcta(MB*b,q32 r,int tex,Col3 col){V3 Vs[6]={V(r,0,0),V(-r,0,0),V(0,r,0),V(0,-r,0),V(0,0,r),V(0,0,-r)};
  static const int F[8][3]={{0,2,4},{4,2,1},{1,2,5},{5,2,0},{0,4,3},{4,1,3},{1,5,3},{5,0,3}};mbPoly(b,Vs,F,8,tex,col);}
static void mbXf(MB*b,int start,M34 Mm){const q32*M=Mm.m;for(int i=start*9;i<b->n*9;i+=3){const q32 x=b->p[i],y=b->p[i+1],z=b->p[i+2];
  b->p[i]=QM(M[0],x)+QM(M[1],y)+QM(M[2],z)+M[3];b->p[i+1]=QM(M[4],x)+QM(M[5],y)+QM(M[6],z)+M[7];b->p[i+2]=QM(M[8],x)+QM(M[9],y)+QM(M[10],z)+M[11];}}

typedef struct{q32*P,*UV,*Nr,*C;uint8_t*T,*E,*D;int n;q32 r;}Mesh;
static Mesh mbMesh(MB*b){Mesh m;const int n=b->n;m.n=n;
  m.P=malloc(sizeof(q32)*9*n);m.UV=malloc(sizeof(q32)*6*n);m.Nr=malloc(sizeof(q32)*3*n);m.C=malloc(sizeof(q32)*3*n);
  m.T=malloc(n);m.E=malloc(n);m.D=malloc(n);
  for(int i=0;i<9*n;i++)m.P[i]=b->p[i];
  for(int i=0;i<6*n;i++)m.UV[i]=b->uv[i];
  for(int i=0;i<3*n;i++)m.C[i]=b->c[i];
  memcpy(m.T,b->t,n);memcpy(m.E,b->e,n);memcpy(m.D,b->d,n);
  for(int t=0;t<n;t++){const q32*P=m.P+t*9;q32 ux=P[3]-P[0],uy=P[4]-P[1],uz=P[5]-P[2],vx=P[6]-P[0],vy=P[7]-P[1],vz=P[8]-P[2];
    q32 nx=QM(uy,vz)-QM(uz,vy),ny=QM(uz,vx)-QM(ux,vz),nzz=QM(ux,vy)-QM(uy,vx),l=hyp3(nx,ny,nzz);if(l==0)l=QI(1);m.Nr[t*3]=(QD(nx,l));m.Nr[t*3+1]=(QD(ny,l));m.Nr[t*3+2]=(QD(nzz,l));}
  q32 r=0;for(int i=0;i<9*n;i+=3)r=maxd(r,hyp3(m.P[i],m.P[i+1],m.P[i+2]));m.r=r;
  mbFree(b);return m;}

/* draw a dynamic mesh with model matrix Mw (world space; or camera space if cam) */
typedef struct{int _pad,cam,texp1,lit,blend,two;const q32*tint;}DOpt; /* texp1: texture override + 1, 0 = mesh textures */
#define DO(...) ((DOpt){0,__VA_ARGS__})
static void drawMeshO(const Mesh*m,M34 Mwm,DOpt o){
  const int cam=o.cam;const M34 Cm=cam?Mwm:mMul(CMAT,Mwm);const q32*C=Cm.m,*Mw=Mwm.m;
  const q32 sc=maxd(maxd(hyp3(Mw[0],Mw[4],Mw[8]),hyp3(Mw[1],Mw[5],Mw[9])),hyp3(Mw[2],Mw[6],Mw[10]));
  const q32 r=QM(m->r,sc),ox=C[3],oy=C[7],oz=C[11];
  if(oz<-r||oz-r>FAR)return;
  if(ox-QM(oz,KX)>QM(r,KXN)||-ox-QM(oz,KX)>QM(r,KXN)||oy-QM(oz,KY)>QM(r,KYN)||-oy-QM(oz,KY)>QM(r,KYN))return;
  const q32*P=m->P,*UV=m->UV,*Nn=m->Nr;const int n=m->n;
  const int tex=o.texp1-1,lit=o.lit,blend=o.blend,two=o.two;
  q32 lx=LX,ly=LY,lz=LZ;if(cam){lx=QM(M00,LX)+QM(M02,LZ);ly=QM(M10,LX)+QM(M11,LY)+QM(M12,LZ);lz=QM(M20,LX)+QM(M21,LY)+QM(M22,LZ);}
  const q32 tr=o.tint?o.tint[0]:QI(1),tg=o.tint?o.tint[1]:QI(1),tb=o.tint?o.tint[2]:QI(1);
  for(int t=0;t<n;t++){
    const int p=t*9,u=t*6;
    for(int k=0;k<3;k++){const int q=p+k*3,c=k*5;const q32 x=P[q],y=P[q+1],z=P[q+2];
      CV[c]=QM(C[0],x)+QM(C[1],y)+QM(C[2],z)+C[3];CV[c+1]=QM(C[4],x)+QM(C[5],y)+QM(C[6],z)+C[7];CV[c+2]=QM(C[8],x)+QM(C[9],y)+QM(C[10],z)+C[11];CV[c+3]=UV[u+k*2];CV[c+4]=UV[u+k*2+1];}
    q32 L=QI(1);
    if(!lit){const q32 nx=Nn[t*3],ny=Nn[t*3+1],nzz=Nn[t*3+2],wx=QM(Mw[0],nx)+QM(Mw[1],ny)+QM(Mw[2],nzz),wy=QM(Mw[4],nx)+QM(Mw[5],ny)+QM(Mw[6],nzz),wz=QM(Mw[8],nx)+QM(Mw[9],ny)+QM(Mw[10],nzz);
      q32 l=hyp3(wx,wy,wz);if(l==0)l=QI(1);const q32 d=QD((QM(wx,lx)+QM(wy,ly)+QM(wz,lz)),l);L=AMB+QM(DIF,(d>0?d:0));}
    RT_SELF=lit;
    setMatJ(tex>=0?tex:m->T[t],QM(tr,m->C[t*3]),QM(tg,m->C[t*3+1]),QM(tb,m->C[t*3+2]),L,blend,two||m->D[t],QL(95,100)+QM(QL(1,10),hash2(t,m->n,78)));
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
static q32 hgt[NV*NV],hgt0[NV*NV],ctint[N*N],floorH[N*N],roofH[N*N];
static uint8_t ctype[N*N],ctype0[N*N],covered[N*N];
typedef struct{q32*P,*UV,*C,*Lt,*J;uint8_t*T,*E,*D,*M;int n,tree;q32 cx,cy,cz,r;}Static;
static Static*statics=NULL;static int nStatics=0,capStatics=0;
static Static*PSTv=NULL;static int nPST=0,capPST=0;   /* PEACE mode: dachas and gardens */
static int peace=0,pSit=0,pRide=-1;   /* pRide: the mammoth you're on */
static int muOn=0;static q32 MUX0,MUX1,MUZ0,MUZ1,MUYT;   /* inside the Heaviside and James museum (PEACE): RT fill light */
static int inCh=0;   /* in the Chambord world (through the slipgate, PEACE only) */
static int chWorld=0; /* which slipgate world inCh means: 0 Chambord, 1 the Tallwood */
static q32 trTerr(q32 x,q32 z);static void trUpdate(q32 dt);static void trRender(void);static void trHUD(q32 c0,q32 y0,q32 cw,q32 span);static void trUse(void);static int trHold(void);
static q32 chGround(q32 x,q32 z,q32 feet);static q32 chPush(q32 x,q32 z,q32 feet,q32*ox,q32*oz);
static int bBuild=0;static q32 beachH(q32 x,q32 z);   /* the beach south of the map (PEACE) */
static int mcBuildF=0,mcTgt=-1;static q32 mcH(q32 x,q32 z);   /* the south coast street circuit past z < 0 (PEACE) */
typedef struct{q32 x,z,r,y0,y1;}Canopy;
static Canopy canopies[1024];static int nCanopies=0;
typedef struct{char n[40];q32 x,z;}Poi;
static Poi POIS[24];static int nPois=0;
static int trenchCells[N*N];static int nTrenchCells=0;
/* remembered for the LUSH renderer: canopy shapes and the craters made with the world */
typedef struct{q32 x,z,g,h,tw,w,ch,y0,ox,oz,yaw;}LTree;
static LTree lushTrees[1024];static int nLushTrees=0;
typedef struct{q32 x,z,r,d;}PreCrater;
static PreCrater preCraters[64];static int nPreCraters=0;
static q32 lushT=0;
typedef struct{int x,z;}IP;
static IP trenchMain[400],trenchSouth[400];static int nTrenchMain=0,nTrenchSouth=0;
static int roadX=0,roadZ=0;static q32 spawnX=QI(96),spawnZ=QI(20);
static int cellAt(q32 x,q32 z){const int cx=QT(qfloor(x/CELL)),cz=QT(qfloor(z/CELL));if(cx<0||cz<0||cx>=N||cz>=N)return -1;return cz*N+cx;}
static int afBuilding=0;static q32 afH(q32 x,q32 z);static q32 afXMin(q32 z);static int afHold(void);static int afUse(void);static int afTarget(void);static void afUpdate(q32 dt);static void afDraw(void); /* Raptor Field (PEACE) */
static q32 terrainH(q32 x,q32 z){
  if(z>=QI(WORLD)&&(peace||bBuild))return beachH(x,z);
  if(x<0&&z<QI(WORLD)&&(peace||afBuilding))return afH(x,z);
  if(z<0&&(peace||mcBuildF))return mcH(x,z);
  x=clampd(x,0,QI(WORLD)-QL(1,1000));z=clampd(z,0,QI(WORLD)-QL(1,1000));
  const q32 gx=x/CELL,gz=z/CELL;const int ix=QT(qfloor(gx)),iz=QT(qfloor(gz));const q32 fx=gx-QI(ix),fz=gz-QI(iz);const int i=iz*NV+ix;
  const q32 h00=hgt[i],h10=hgt[i+1],h01=hgt[i+NV],h11=hgt[i+NV+1];
  if(((ix+iz)&1)==0){if(fx>=fz)return h00+QM((h10-h00),fx)+QM((h11-h10),fz);return h00+QM((h11-h01),fx)+QM((h01-h00),fz);}
  if(fx+fz<=QI(1))return h00+QM((h10-h00),fx)+QM((h01-h00),fz);
  return h11+QM((h01-h11),(QI(1)-fx))+QM((h10-h11),(QI(1)-fz));
}
static q32 surfaceH(q32 x,q32 z){const int c=cellAt(x,z);if(c>=0&&ctype[c]==T_TRENCH)return covered[c]?roofH[c]:floorH[c];return terrainH(x,z);}

/* ---- colliders (circles + oriented boxes, extruded from ground to 'top') ---- */
#define CG 8
#define CGN ((WORLD+48)/CG+1)   /* the rows past the south edge hold the beach (PEACE) */
typedef struct{int k,pc;q32 x,z,hx,hz,c,s,r,top;}Coll;   /* pc: only solid in PEACE mode */
static Coll*cols=NULL;static int nCols=0,capCols=0;
typedef struct{int*v;int n,cap;}IList;
static IList cgrid[CGN*CGN];
#define MCGX (WORLD/CG+1)
#define MCGZ (340/CG+1)
static IList mcgrid[MCGX*MCGZ];   /* PEACE colliders past the south edge (z < 0) */
static void addCol(Coll k){
  if(nCols==capCols){capCols=capCols?capCols*2:256;cols=realloc(cols,sizeof(Coll)*capCols);}
  const int id=nCols;cols[nCols++]=k;
  const q32 rad=(k.k?hyp2(k.hx,k.hz):k.r)+QL(12,10);
  const int x0=clampi(QT(qfloor((k.x-rad)/CG)),0,CGN-1),x1=clampi(QT(qfloor((k.x+rad)/CG)),0,CGN-1),z0=clampi(QT(qfloor((k.z-rad)/CG)),0,CGN-1),z1=clampi(QT(qfloor((k.z+rad)/CG)),0,CGN-1);
  for(int z=z0;z<=z1;z++)for(int x=x0;x<=x1;x++){IList*l=&cgrid[z*CGN+x];if(l->n==l->cap){l->cap=l->cap?l->cap*2:8;l->v=realloc(l->v,sizeof(int)*l->cap);}l->v[l->n++]=id;}
}
static const IList EMPTYL={0};
static const IList*colsNear(q32 x,q32 z){const int gx=QT(qfloor(x/CG)),gz=QT(qfloor(z/CG));if(gz<0&&gx>=0&&gx<MCGX&&-1-gz<MCGZ)return &mcgrid[(-1-gz)*MCGX+gx];if(gx<0||gz<0||gx>=CGN||gz>=CGN)return &EMPTYL;return &cgrid[gz*CGN+gx];}
static void addBoxCol(q32 x,q32 z,q32 hx,q32 hz,q32 yaw,q32 top){addCol((Coll){.k=1,.x=x,.z=z,.hx=hx,.hz=hz,.c=qcos(yaw),.s=qsin(yaw),.top=top});}
static void addCircCol(q32 x,q32 z,q32 r,q32 top){addCol((Coll){.k=0,.x=x,.z=z,.r=r,.top=top});}
static int insideCol(const Coll*k,q32 x,q32 z,q32 pad){if(k->pc&&!peace)return 0;const q32 dx=x-k->x,dz=z-k->z;if(k->k==0)return QM(dx,dx)+QM(dz,dz)<QM((k->r+pad),(k->r+pad));
  const q32 lx=QM(k->c,dx)-QM(k->s,dz),lz=QM(k->s,dx)+QM(k->c,dz);return qabs(lx)<k->hx+pad&&qabs(lz)<k->hz+pad;}
static int solidAt(q32 x,q32 y,q32 z){
  const int c=cellAt(x,z);
  if(c>=0&&ctype[c]==T_TRENCH){if(y<floorH[c])return 1;if(covered[c]&&y<roofH[c]&&y>roofH[c]-QL(35,100))return 1;}
  else if(y<terrainH(x,z))return 1;
  const IList*l=colsNear(x,z);for(int i=0;i<l->n;i++){const Coll*k=&cols[l->v[i]];if(y<k->top&&insideCol(k,x,z,0))return 1;}
  return 0;
}
static int inCanopy(q32 x,q32 y,q32 z){for(int i=0;i<nCanopies;i++){const Canopy*p=&canopies[i];const q32 dx=x-p->x,dz=z-p->z;if(QM(dx,dx)+QM(dz,dz)<QM(QM(p->r,p->r),QL(7,10))&&y>p->y0+QL(8,10)&&y<p->y1-QL(8,10))return 1;}return 0;}

static void addStaticTo(MB*mb,M34 Mm,Static**list,int*nList,int*capList){
  const int n=mb->n;if(n<=0){mbFree(mb);return;}
  const q32*M=Mm.m;q32*P=malloc(sizeof(q32)*n*9);const q32*src=mb->p;q32 x0=QHUGE,y0=QHUGE,z0=QHUGE,x1=-QHUGE,y1=-QHUGE,z1=-QHUGE;
  for(int i=0;i<n*9;i+=3){const q32 x=src[i],y=src[i+1],z=src[i+2];const q32 wx=QM(M[0],x)+QM(M[1],y)+QM(M[2],z)+M[3],wy=QM(M[4],x)+QM(M[5],y)+QM(M[6],z)+M[7],wz=QM(M[8],x)+QM(M[9],y)+QM(M[10],z)+M[11];
    P[i]=wx;P[i+1]=wy;P[i+2]=wz;if(wx<x0)x0=wx;if(wx>x1)x1=wx;if(wy<y0)y0=wy;if(wy>y1)y1=wy;if(wz<z0)z0=wz;if(wz>z1)z1=wz;}
  const q32 cx=(x0+x1)/2,cy=(y0+y1)/2,cz=(z0+z1)/2;q32 r=0;for(int i=0;i<n*9;i+=3)r=maxd(r,hyp3(P[i]-cx,P[i+1]-cy,P[i+2]-cz));
  Static s;s.n=n;s.P=P;s.cx=cx;s.cy=cy;s.cz=cz;s.r=r;
  s.Lt=malloc(sizeof(q32)*(size_t)n);s.J=malloc(sizeof(q32)*(size_t)n);s.tree=0;
  for(int t=0;t<n;t++){const q32*q=P+t*9;s.Lt[t]=triLight(q[0],q[1],q[2],q[3],q[4],q[5],q[6],q[7],q[8]);s.J[t]=(QL(94,100)+QM(QL(12,100),hash2(*nList,t,77)));}
  s.UV=malloc(sizeof(q32)*6*(size_t)n);for(int i=0;i<6*n;i++)s.UV[i]=mb->uv[i];
  s.C=malloc(sizeof(q32)*3*(size_t)n);for(int i=0;i<3*n;i++)s.C[i]=mb->c[i];
  s.T=malloc(n);memcpy(s.T,mb->t,n);s.E=malloc(n);memcpy(s.E,mb->e,n);s.D=malloc(n);memcpy(s.D,mb->d,n);
  s.M=NULL;for(int t=0;t<n;t++)if(mb->m[t]){s.M=malloc(n);memcpy(s.M,mb->m,n);break;}
  if(*nList==*capList){*capList=*capList?*capList*2:256;*list=realloc(*list,sizeof(Static)*(*capList));}
  (*list)[(*nList)++]=s;mbFree(mb);
}
static void addStatic(MB*mb,M34 Mm){addStaticTo(mb,Mm,&statics,&nStatics,&capStatics);}

static int rtTerrainDirty=1;
static void craterAt(q32 x,q32 z,q32 r,q32 depth,int pre){
  if(pre&&nPreCraters<64)preCraters[nPreCraters++]=(PreCrater){x,z,r,depth};
  const int vx0=QT(maxd(0,qfloor((x-r)/CELL))),vx1=QT(mind(QI(N),qceil((x+r)/CELL))),vz0=QT(maxd(0,qfloor((z-r)/CELL))),vz1=QT(mind(QI(N),qceil((z+r)/CELL)));
  for(int vz=vz0;vz<=vz1;vz++)for(int vx=vx0;vx<=vx1;vx++){const q32 dx=QI(vx*CELL)-x,dz=QI(vz*CELL)-z,d2=QD((QM(dx,dx)+QM(dz,dz)),(QM(r,r)));
    if(d2<QI(1)){const int i=vz*NV+vx;const q32 k=QI(1)-d2;q32 nh=hgt[i]-QM(QM(depth,k),k);if(!pre&&nh<hgt0[i]-QL(22,10))nh=hgt0[i]-QL(22,10);hgt[i]=nh;}}
  rtTerrainDirty=1;lcStale(x,z,r+QI(3));
  const q32 cr=QM(r,QL(9,10));const int cx0=QT(maxd(0,qfloor((x-cr)/CELL))),cx1=QT(mind(QI(N-1),qfloor((x+cr)/CELL))),cz0=QT(maxd(0,qfloor((z-cr)/CELL))),cz1=QT(mind(QI(N-1),qfloor((z+cr)/CELL)));
  for(int cz=cz0;cz<=cz1;cz++)for(int cx=cx0;cx<=cx1;cx++){const q32 dx=(QI(cx)+QL(5,10))*CELL-x,dz=(QI(cz)+QL(5,10))*CELL-z;
    if(QM(dx,dx)+QM(dz,dz)<QM(cr,cr)){const int c=cz*N+cx,t=ctype[c];if(t==T_TRENCH)continue;if(pre){if(t!=T_ROAD)ctype[c]=T_MUD;}else ctype[c]=T_SCORCH;}}
}

/* ---- static object builders (RNG call order matches the JS exactly) ---- */
static void tree(q32 x,q32 z,int burnt){
  const q32 g=terrainH(x,z);MB mb;mbInit(&mb,QI(32));
  const q32 h=burnt?rr(QL(24,10),QL(46,10)):rr(QL(38,10),QL(64,10));const q32 tw=rr(QL(26,100),QL(4,10));
  mbBox(&mb,-tw/2,-QL(8,10),-tw/2,tw/2,h,tw/2,TX_BARK,burnt?CL(QL(42,100),QL(38,100),QL(36,100)):W1,"b");
  if(!burnt){
    const q32 w=rr(QL(23,10),QL(34,10));const q32 ch=rr(QL(17,10),QL(25,10));const q32 y0=h-QM(ch,QL(5,10));const q32 ox=rr(-QL(3,10),QL(3,10));const q32 oz=rr(-QL(3,10),QL(3,10));
    mbBox(&mb,ox-w/2,y0,oz-w/2,ox+w/2,y0+ch,oz+w/2,TX_LEAF,W1,NULL);
    if(RNG()<QL(75,100)){const q32 w2=QM(w,rr(QL(5,10),QL(72,100)));const q32 px=rr(-QL(4,10),QL(4,10));const q32 pz=rr(-QL(4,10),QL(4,10));const q32 yb=y0+QM(ch,QL(85,100));const q32 top=yb+rr(QL(9,10),QL(15,10));
      mbBox(&mb,px-w2/2,yb,pz-w2/2,px+w2/2,top,pz+w2/2,TX_LEAF,CL(QL(9,10),QI(1),QL(9,10)),NULL);}
    if(RNG()<QL(5,10)){const q32 w3=QM(w,rr(QL(45,100),QL(6,10)));const q32 sx=QM(QM(rr(QI(-1),QI(1)),w),QL(45,100));const q32 sz=QM(QM(rr(QI(-1),QI(1)),w),QL(45,100));const q32 yb=y0-rr(QL(5,10),QL(9,10));const q32 top=yb+rr(QL(9,10),QL(13,10));
      mbBox(&mb,sx-w3/2,yb,sz-w3/2,sx+w3/2,top,sz+w3/2,TX_LEAF,CL(QL(105,100),QL(105,100),QL(95,100)),NULL);}
    canopies[nCanopies++]=(Canopy){x,z,QM(w,QL(5,10))+QL(35,100),g+y0-QI(1),g+y0+ch+QL(16,10)};
    lushTrees[nLushTrees++]=(LTree){x,z,g,h,tw,w,ch,y0,ox,oz,0};
  }else{
    for(int k=0;k<2;k++){const int st=mb.n;const q32 bl=rr(QL(7,10),QL(14,10));mbBox(&mb,-QL(6,100),0,-QL(6,100),QL(6,100),bl,QL(6,100),TX_BARK,CL(QL(38,100),QL(35,100),QL(33,100)),"b");
      const q32 a1=QM(h,rr(QL(55,100),QL(9,10)));const q32 a2=rr(0,TAU);const q32 a3=rr(QL(6,10),QL(11,10));mbXf(&mb,st,mC(3,mT(0,a1,0),mRY(a2),mRZ(a3)));}
  }
  const q32 yaw=rr(0,TAU);addStatic(&mb,mC(2,mT(x,g,z),mRY(yaw)));addCircCol(x,z,QM(tw,QL(5,10))+QL(12,100),g+h);
  if(!burnt){statics[nStatics-1].tree=1;lushTrees[nLushTrees-1].yaw=yaw;}
}
static void turretInto(MB*mb,q32 ox,q32 oy,q32 oz,q32 ty){
  const int st=mb->n;
  mbBox(mb,-QL(115,100),0,-QL(13,10),QL(115,100),QL(72,100),QL(12,10),TX_BURNT,CL(QL(95,100),QL(95,100),QL(95,100)),NULL);
  mbBox(mb,-QL(8,10),QL(72,100),-QL(9,10),QL(8,10),QL(9,10),QL(6,10),TX_BURNT,CL(QL(85,100),QL(85,100),QL(85,100)),"b");
  const int b=mb->n;mbCyl(mb,0,0,0,QL(42,10),QL(9,100),QL(8,100),6,TX_DRONE,CL(QL(5,10),QL(48,100),QL(45,100)),1);mbXf(mb,b,mC(2,mT(0,QL(4,10),QL(11,10)),mRX(M_PI/2-QL(6,100))));
  const q32 zs[2]={-QL(8,10),QL(25,100)};for(int i=0;i<2;i++)mbBox(mb,-QL(13,10),QL(125,100),zs[i],QL(13,10),QL(131,100),zs[i]+QL(6,100),TX_DRONE,CL(QL(4,10),QL(4,10),QL(4,10)),NULL);
  mbBox(mb,-QL(13,10),QL(7,10),-QL(8,10),-QL(124,100),QL(131,100),-QL(74,100),TX_DRONE,CL(QL(4,10),QL(4,10),QL(4,10)),NULL);mbBox(mb,QL(124,100),QL(7,10),QL(25,100),QL(13,10),QL(131,100),QL(31,100),TX_DRONE,CL(QL(4,10),QL(4,10),QL(4,10)),NULL);
  mbXf(mb,st,mC(2,mT(ox,oy,oz),mRY(ty)));
}
static void tank(q32 x,q32 z,q32 yaw,int turretOff){
  const q32 g=terrainH(x,z);MB mb;mbInit(&mb,QI(32));
  mbBox(&mb,-QL(16,10),-QL(5,10),-QL(31,10),QL(16,10),QL(125,100),QL(31,10),TX_BURNT,W1,"b");
  mbBox(&mb,-QL(178,100),-QL(5,10),-QL(335,100),-QL(118,100),QL(8,10),QL(335,100),TX_DRONE,CL(QL(55,100),QL(5,10),QL(46,100)),"b");
  mbBox(&mb,QL(118,100),-QL(5,10),-QL(335,100),QL(178,100),QL(8,10),QL(335,100),TX_DRONE,CL(QL(55,100),QL(5,10),QL(46,100)),"b");
  mbQuadN(&mb,V(-QL(16,10),QL(125,100),QL(31,10)),V(QL(16,10),QL(125,100),QL(31,10)),V(QL(16,10),QL(5,10),QL(36,10)),V(-QL(16,10),QL(5,10),QL(36,10)),TX_BURNT,CL(QL(9,10),QL(9,10),QL(9,10)),V(0,QL(6,10),QL(8,10)),0);
  mbQuadN(&mb,V(-QL(16,10),QL(5,10),QL(36,10)),V(QL(16,10),QL(5,10),QL(36,10)),V(QL(16,10),-QL(3,10),QL(315,100)),V(-QL(16,10),-QL(3,10),QL(315,100)),TX_BURNT,CL(QL(8,10),QL(8,10),QL(8,10)),V(0,-QL(3,10),QI(1)),0);
  {V3 n=V(QI(-1),0,0);mbTri(&mb,V(-QL(16,10),QL(125,100),QL(31,10)),V(-QL(16,10),QL(5,10),QL(36,10)),V(-QL(16,10),-QL(3,10),QL(31,10)),TX_BURNT,CL(QL(8,10),QL(8,10),QL(8,10)),7,0,&n,NULL);}
  {V3 n=V(QI(1),0,0);mbTri(&mb,V(QL(16,10),QL(125,100),QL(31,10)),V(QL(16,10),QL(5,10),QL(36,10)),V(QL(16,10),-QL(3,10),QL(31,10)),TX_BURNT,CL(QL(8,10),QL(8,10),QL(8,10)),7,0,&n,NULL);}
  if(!turretOff)turretInto(&mb,0,QL(125,100),-QL(3,10),rr(-QL(7,10),QL(7,10)));
  addStatic(&mb,mC(2,mT(x,g,z),mRY(yaw)));addBoxCol(x,z,QL(178,100),QL(345,100),yaw,g+QL(125,100));
  if(!turretOff)addCircCol(x-QM(qsin(yaw),QL(3,10)),z-QM(qcos(yaw),QL(3,10)),QL(115,100),g+QL(195,100));
  else{const q32 a=yaw+rr(QL(12,10),QI(2));const q32 d=rr(QL(46,10),QI(6));const q32 tx=x+QM(qsin(a),d),tz=z+QM(qcos(a),d);MB m2;mbInit(&m2,QI(32));turretInto(&m2,0,0,0,0);
    const q32 tg=terrainH(tx,tz);const q32 ry=rr(0,TAU);const q32 rz=rr(QL(26,10),QL(29,10));addStatic(&m2,mC(3,mT(tx,tg+QL(95,100),tz),mRY(ry),mRZ(rz)));addCircCol(tx,tz,QL(13,10),tg+QL(11,10));}
}
static q32 hs_x,hs_z,hs_g,hs_c,hs_s,hs_yaw;static MB*hs_mb;
static void hwall(q32 x0,q32 z0,q32 x1,q32 z1,q32 y0,q32 y1){
  mbBox(hs_mb,x0,y0,z0,x1,y1,z1,TX_PLASTER,W1,NULL);
  if(y0<QL(5,10)&&y1>QL(5,10)){const q32 lx=(x0+x1)/2,lz=(z0+z1)/2;addBoxCol(hs_x+QM(hs_c,lx)+QM(hs_s,lz),hs_z-QM(hs_s,lx)+QM(hs_c,lz),(x1-x0)/2,(z1-z0)/2,hs_yaw,hs_g+y1);}
}
static void house(q32 x,q32 z,q32 yaw){
  const q32 g=terrainH(x,z)-QL(5,100),T=QL(35,100),hl=QI(4),hw=QI(3);MB mb;mbInit(&mb,QI(32));
  hs_x=x;hs_z=z;hs_g=g;hs_c=qcos(yaw);hs_s=qsin(yaw);hs_yaw=yaw;hs_mb=&mb;
  mbBox(&mb,-hl,-QL(7,10),-hw,hl,QL(15,100),hw,TX_CONC,CL(QL(85,100),QL(85,100),QL(82,100)),"b");
  const q32 f0=-hw,f1=-hw+T,b0=hw-T,b1=hw;
  hwall(-hl,f0,-QL(26,10),f1,QL(15,100),QL(27,10));hwall(-QL(26,10),f0,-QL(14,10),f1,QL(15,100),QI(1));hwall(-QL(26,10),f0,-QL(14,10),f1,QI(2),QL(27,10));hwall(-QL(14,10),f0,-QL(2,10),f1,QL(15,100),QL(27,10));
  hwall(-QL(2,10),f0,QL(8,10),f1,QL(215,100),QL(27,10));hwall(QL(8,10),f0,QI(2),f1,QL(15,100),QL(18,10));hwall(QI(2),f0,hl,f1,QL(15,100),QL(75,100));
  hwall(-hl,b0,-QL(12,10),b1,QL(15,100),QL(27,10));hwall(-QL(12,10),b0,0,b1,QL(15,100),QI(1));hwall(-QL(12,10),b0,0,b1,QI(2),QL(27,10));hwall(0,b0,QI(2),b1,QL(15,100),QL(22,10));hwall(QI(2),b0,hl,b1,QL(15,100),QL(11,10));
  hwall(-hl,-hw+T,-hl+T,-QL(6,10),QL(15,100),QL(27,10));hwall(-hl,-QL(6,10),-hl+T,QL(6,10),QL(15,100),QI(1));hwall(-hl,-QL(6,10),-hl+T,QL(6,10),QI(2),QL(27,10));hwall(-hl,QL(6,10),-hl+T,hw-T,QL(15,100),QL(27,10));
  hwall(hl-T,-hw+T,hl,-QI(1),QL(15,100),QL(21,10));hwall(hl-T,-QI(1),hl,hw-T,QL(15,100),QL(6,10));
  const q32 rx0=-hl-QL(3,10),rx1=QL(6,10);
  mbQuadN(&mb,V(rx0,QL(265,100),-hw-QL(3,10)),V(rx1,QL(265,100),-hw-QL(3,10)),V(rx1,QI(4),0),V(rx0,QI(4),0),TX_ROOF,W1,V(0,QL(9,10),-QL(6,10)),1);
  mbQuadN(&mb,V(rx0,QL(265,100),hw+QL(3,10)),V(rx1,QL(265,100),hw+QL(3,10)),V(rx1,QI(4),0),V(rx0,QI(4),0),TX_ROOF,W1,V(0,QL(9,10),QL(6,10)),1);
  {V3 n=V(QI(-1),0,0);mbTri(&mb,V(-hl,QL(27,10),-hw),V(-hl,QL(27,10),hw),V(-hl,QI(4),0),TX_PLASTER,W1,7,1,&n,NULL);}
  mbQuadN(&mb,V(QI(1),QL(3,10),-QL(24,10)),V(QL(36,10),QL(3,10),-QL(24,10)),V(QL(36,10),QL(17,10),QL(16,10)),V(QI(1),QL(17,10),QL(16,10)),TX_ROOF,CL(QL(85,100),QL(85,100),QL(85,100)),V(0,QI(1),-QL(8,10)),1);
  for(int i=0;i<10;i++){const q32 rx=rr(QL(15,10),QL(56,10));const q32 rz=rr(-QL(38,10),QL(38,10));const q32 sz=rr(QL(25,100),QL(6,10));const int st=mb.n;
    const int tx=RNG()<QL(5,10)?TX_BRICK:TX_PLASTER;mbBox(&mb,-sz,-QL(2,10),QM(-sz,QL(8,10)),sz,QM(sz,QL(7,10)),QM(sz,QL(8,10)),tx,CL(QL(9,10),QL(88,100),QL(85,100)),"b");
    const q32 a=rr(0,TAU);const q32 b=rr(-QL(3,10),QL(3,10));mbXf(&mb,st,mC(3,mT(rx,QL(1,10),rz),mRY(a),mRZ(b)));}
  addStatic(&mb,mC(2,mT(x,g,z),mRY(yaw)));
}
static void truck(q32 x,q32 z,q32 yaw){
  const q32 g=terrainH(x,z);MB mb;mbInit(&mb,QI(32));
  mbBox(&mb,-QI(1),QL(25,100),-QI(3),QI(1),QL(75,100),QI(3),TX_BURNT,CL(QL(9,10),QL(9,10),QL(9,10)),NULL);mbBox(&mb,-QL(11,10),QL(75,100),QL(15,10),QL(11,10),QL(23,10),QL(29,10),TX_BURNT,W1,NULL);
  mbBox(&mb,-QL(115,100),QL(75,100),-QL(29,10),-QI(1),QL(15,10),QL(13,10),TX_BURNT,CL(QL(8,10),QL(8,10),QL(8,10)),NULL);mbBox(&mb,QI(1),QL(75,100),-QL(29,10),QL(115,100),QL(15,10),QL(13,10),TX_BURNT,CL(QL(8,10),QL(8,10),QL(8,10)),NULL);mbBox(&mb,-QL(115,100),QL(75,100),-QI(3),QL(115,100),QL(15,10),-QL(285,100),TX_BURNT,CL(QL(8,10),QL(8,10),QL(8,10)),NULL);
  const q32 wzs[3]={-QL(22,10),-QI(1),QL(21,10)};
  for(int i=0;i<3;i++)for(int sx=-1;sx<=1;sx+=2){const int st=mb.n;mbCyl(&mb,0,0,-QL(18,100),QL(18,100),QL(5,10),QL(5,10),8,TX_DRONE,CL(QL(35,100),QL(33,100),QL(3,10)),1);mbXf(&mb,st,mC(2,mT(sx*QI(1),QL(5,10),wzs[i]),mRZ(M_PI/2)));}
  addStatic(&mb,mC(3,mT(x,g-QL(2,10),z),mRY(yaw),mRZ(rr(-QL(6,100),QL(6,100)))));addBoxCol(x,z,QL(12,10),QL(305,100),yaw,g+QL(15,10));
}
static void tower(q32 x,q32 z){const q32 g=terrainH(x,z);MB mb;mbInit(&mb,QI(32));
  mbCyl(&mb,0,0,-QL(6,10),QI(11),QL(135,100),QL(115,100),10,TX_BRICK,W1,0);mbCyl(&mb,0,0,QI(11),QL(1135,100),QL(17,10),QL(17,10),10,TX_CONC,CL(QL(8,10),QL(8,10),QL(8,10)),1);mbCyl(&mb,0,0,QL(1135,100),QL(143,10),QL(25,10),QL(25,10),12,TX_BURNT,W1,1);
  mbCyl(&mb,0,0,QL(143,10),QL(152,10),QL(25,10),QL(25,100),12,TX_ROOF,CL(QL(75,100),QL(75,100),QL(75,100)),0);mbBox(&mb,-QL(6,10),QL(122,10),QL(235,100),QL(4,10),QL(131,10),QL(26,10),TX_SCORCH,CL(QL(3,10),QL(3,10),QL(3,10)),NULL);
  addStatic(&mb,mC(2,mT(x,g,z),mRY(rr(0,TAU))));addCircCol(x,z,QL(145,100),g+QI(11));}
static void hay(q32 x,q32 z,q32 yaw){const q32 g=terrainH(x,z);MB mb;mbInit(&mb,QI(32));mbCyl(&mb,0,0,-QL(65,100),QL(65,100),QL(75,100),QL(75,100),10,TX_HAY,W1,1);
  addStatic(&mb,mC(3,mT(x,g+QL(7,10),z),mRY(yaw),mRX(M_PI/2)));addCircCol(x,z,QL(85,100),g+QL(145,100));}
static void hedgehog(q32 x,q32 z){const q32 g=terrainH(x,z);MB mb;mbInit(&mb,QI(32));const Col3 t=CL(QL(5,10),QL(47,100),QL(44,100));
  mbBox(&mb,-QL(85,100),-QL(7,100),-QL(7,100),QL(85,100),QL(7,100),QL(7,100),TX_BURNT,t,NULL);mbBox(&mb,-QL(7,100),-QL(85,100),-QL(7,100),QL(7,100),QL(85,100),QL(7,100),TX_BURNT,t,NULL);mbBox(&mb,-QL(7,100),-QL(7,100),-QL(85,100),QL(7,100),QL(7,100),QL(85,100),TX_BURNT,t,NULL);
  mbXf(&mb,0,mC(2,mRX(QL(62,100)),mRZ(QL(79,100))));addStatic(&mb,mC(2,mT(x,g+QL(55,100),z),mRY(rr(0,TAU))));addCircCol(x,z,QL(62,100),g+QL(115,100));}
static void tooth(q32 x,q32 z){const q32 g=terrainH(x,z);MB mb;mbInit(&mb,QI(32));const q32 s=QL(48,100);V3 A=V(0,QL(95,100),0),b[4]={V(-s,-QL(3,10),-s),V(s,-QL(3,10),-s),V(s,-QL(3,10),s),V(-s,-QL(3,10),s)};
  for(int i=0;i<4;i++){V3 p=b[i],q=b[(i+1)%4];V3 n=V((p.v[0]+q.v[0])/2,QL(5,10),(p.v[2]+q.v[2])/2);mbTri(&mb,A,p,q,TX_CONC,CL(QL(95,100),QL(95,100),QL(95,100)),7,0,&n,NULL);}
  addStatic(&mb,mC(2,mT(x,g,z),mRY(rr(-QL(3,10),QL(3,10)))));addCircCol(x,z,QL(5,10),g+QL(95,100));}
static void sandbags(q32 x,q32 z,q32 yaw,q32 len,q32 h){const q32 g=terrainH(x,z);MB mb;mbInit(&mb,QI(32));mbBox(&mb,-len/2,-QL(3,10),-QL(32,100),len/2,h,QL(32,100),TX_SAND,W1,"b");
  addStatic(&mb,mC(2,mT(x,g,z),mRY(yaw)));addBoxCol(x,z,len/2,QL(32,100),yaw,g+h);}
static void crate(q32 x,q32 z,q32 yaw){const q32 g=terrainH(x,z);MB mb;mbInit(&mb,QI(32));mbBox(&mb,-QL(45,100),-QL(2,10),-QL(3,10),QL(45,100),QL(5,10),QL(3,10),TX_CRATE,W1,"b");
  addStatic(&mb,mC(2,mT(x,g,z),mRY(yaw)));addBoxCol(x,z,QL(45,100),QL(3,10),yaw,g+QL(5,10));}
static void pole(q32 x,q32 z,q32 lean){const q32 g=terrainH(x,z);MB mb;mbInit(&mb,QI(32));mbCyl(&mb,0,0,-QL(5,10),QL(75,10),QL(13,100),QL(11,100),6,TX_BARK,CL(QL(7,10),QL(65,100),QL(6,10)),1);
  mbBox(&mb,-QL(11,10),QL(68,10),-QL(6,100),QL(11,10),QL(695,100),QL(6,100),TX_BARK,CL(QL(6,10),QL(55,100),QL(5,10)),NULL);addStatic(&mb,mC(3,mT(x,g,z),mRY(rr(-QL(2,10),QL(2,10))),mRX(lean)));addCircCol(x,z,QL(22,100),g+QI(7));}
static int spotOK(q32 x,q32 z,q32 r){for(q32 dz=-r;dz<=r;dz+=QI(1))for(q32 dx=-r;dx<=r;dx+=QI(1)){const int c=cellAt(x+dx,z+dz);if(c<0||ctype[c]==T_TRENCH)return 0;}return 1;}
static void freeSpot(q32 x,q32 z,q32*ox,q32*oz){
  for(q32 r=0;r<QI(10);r+=QL(75,100)){for(q32 a=0;a<TAU;a+=QL(5,10)){const q32 px=x+QM(qsin(a),r),pz=z+QM(qcos(a),r);int ok=1;const IList*l=colsNear(px,pz);
    for(int i=0;i<l->n;i++)if(insideCol(&cols[l->v[i]],px,pz,QL(9,10))){ok=0;break;}
    if(ok){*ox=px;*oz=pz;return;}if(r==0)break;}}
  *ox=x;*oz=z;}

typedef struct{int a,b;}Gap;
typedef struct{Gap g[4];int n;}Gaps;
static Gaps mkGaps(void){Gaps G;G.n=0;const int k=2+QT(qfloor(RNG()*2));for(int i=0;i<k;i++){const int s=QT(qfloor(rr(QI(4),QI(N-10))));G.g[G.n].a=s;G.g[G.n].b=s+3+QT(qfloor(RNG()*4));G.n++;}return G;}
static int inGap(const Gaps*G,int i){for(int k=0;k<G->n;k++)if(i>=G->g[k].a&&i<G->g[k].b)return 1;return 0;}
static void markT(int cx,int cz){if(cx<1||cz<1||cx>=N-1||cz>=N-1)return;const int c=cz*N+cx;if(ctype[c]==T_ROAD)return;if(ctype[c]!=T_TRENCH){ctype[c]=T_TRENCH;trenchCells[nTrenchCells++]=c;}}
static int carve(int cx,int cz,int dx,int dz,int len,IP*path){
  int x=cx,z=cz,off=0,side=1,i=0,np=0;
  while(i<len){
    const int seg=3+QT(qfloor(RNG()*3));for(int s=0;s<seg&&i<len;s++,i++){markT(x,z);if(path)path[np]=(IP){x,z};np++;x+=dx;z+=dz;}
    const int jog=1+QT(qfloor(RNG()*2));if(abs(off+side*jog)>2)side=-side;
    for(int j=0;j<jog;j++){markT(x,z);if(path)path[np]=(IP){x,z};np++;x+=side*dz;z+=side*dx;off+=side;}
    side=-side;
  }
  return np;
}
static void coverPath(const IP*path,int np,int i0,int step){
  for(int i=i0;i<np-2;i+=step)for(int j=0;j<2;j++){const IP p=path[i+j];const int c=p.z*N+p.x;if(ctype[c]!=T_TRENCH)continue;covered[c]=1;const int iv=p.z*NV+p.x;
    roofH[c]=(maxd(maxd(hgt[iv],hgt[iv+1]),maxd(hgt[iv+NV],hgt[iv+NV+1]))+QL(3,10));}
}
static void addPoi(const char*n,q32 x,q32 z){q32 px,pz;freeSpot(x,z,&px,&pz);snprintf(POIS[nPois].n,sizeof POIS[0].n,"%s",n);POIS[nPois].x=px;POIS[nPois].z=pz;nPois++;}

/* wildflowers: poppies, cornflowers, chamomile, thistles, mullein, wild roses and feather grass in
 * clumps across the steppe. Their own seed (and the RNG put back after), the same in badaboom.html. */
/* a stem is one thin two-sided triangle, a flower head two crossed diamonds: five triangles a flower */
static void wfStem(MB*mb,q32 x,q32 y,q32 z,q32 h,q32 lean,q32 ly,Col3 c){
  const int st=mb->n;mbTri(mb,V(-QL(25,1000),0,0),V(QL(25,1000),0,0),V(0,h,0),TX_FLAT,c,0,1,NULL,NULL);mbXf(mb,st,mC(3,mT(x,y,z),mRY(ly),mRZ(lean)));}
static void wfHead(MB*mb,q32 x,q32 y,q32 z,q32 r,q32 sy,Col3 c){
  mbTri(mb,V(x-r,y,z),V(x,y+QM(r,sy),z),V(x+r,y,z),TX_FLAT,c,0,1,NULL,NULL);mbTri(mb,V(x-r,y,z),V(x+r,y,z),V(x,y-QM(r,sy),z),TX_FLAT,c,0,1,NULL,NULL);
  mbTri(mb,V(x,y,z-r),V(x-QM(r,QL(7,10)),y+QM(QM(r,QL(3,10)),sy),z),V(x,y,z+r),TX_FLAT,c,0,1,NULL,NULL);mbTri(mb,V(x,y,z-r),V(x,y,z+r),V(x+QM(r,QL(7,10)),y+QM(QM(r,QL(3,10)),sy),z),TX_FLAT,c,0,1,NULL,NULL);}
static void wildPlant(MB*mb,int sp,q32 x,q32 y,q32 z){
  const Col3 G=CL(QL(32,100),QL(5,10),QL(22,100));
  switch(sp){
    case 0:case 1:case 2:{ /* poppy, cornflower, chamomile */
      static const q32 HH[3][2]={{QL(35,100),QL(6,10)},{QL(4,10),QL(7,10)},{QL(25,100),QL(45,100)}},HR[3]={QL(1,10),QL(8,100),QL(75,1000)},HC[3][3]={{QL(92,100),QL(12,100),QL(8,100)},{QL(25,100),QL(42,100),QL(96,100)},{QL(97,100),QL(97,100),QL(92,100)}};
      const q32 h=rr(HH[sp][0],HH[sp][1]),ln=rr(-QL(15,100),QL(15,100)),ly=rr(0,TAU);wfStem(mb,x,y,z,h,ln,ly,G);
      const q32 tx=x-QM(QM(qsin(ln),h),qcos(ly)),tz=z+QM(QM(qsin(ln),h),qsin(ly));
      wfHead(mb,tx,y+QM(h,qcos(ln)),tz,HR[sp],sp==1?QI(1):QL(7,10),CL(HC[sp][0],HC[sp][1],HC[sp][2]));
      if(sp==2)wfHead(mb,tx,y+QM(h,qcos(ln))+QL(3,100),tz,QL(3,100),QI(1),CL(QI(1),QL(85,100),QL(2,10)));break;}
    case 3:{ /* thistle */
      const q32 h=rr(QL(7,10),QL(11,10)),ly=rr(0,TAU);wfStem(mb,x,y,z,h,0,ly,G);wfHead(mb,x,y+h,z,QL(11,100),QL(11,10),CL(QL(64,100),QL(26,100),QL(72,100)));
      for(int k=0;k<3;k++){const q32 a=ly+k*TAU/3,ca=qsin(a),cz=qcos(a),yy=y+QM(h,rr(QL(25,100),QL(6,10)));
        mbTri(mb,V(x,yy,z),V(x+QM(ca,QL(28,100)),yy+QL(12,100),z+QM(cz,QL(28,100))),V(x+QM(cz,QL(6,100)),yy+QL(2,100),z-QM(ca,QL(6,100))),TX_FLAT,CL(QL(28,100),QL(42,100),QL(22,100)),0,1,NULL,NULL);}break;}
    case 4:{ /* mullein: a tall yellow spike over a grey-green rosette */
      const q32 h=rr(QI(1),QL(16,10));mbBox(mb,x-QL(25,1000),y,z-QL(25,1000),x+QL(25,1000),y+QM(h,QL(6,10)),z+QL(25,1000),TX_FLAT,CL(QL(5,10),QL(58,100),QL(4,10)),"b");
      mbBox(mb,x-QL(5,100),y+QM(h,QL(6,10)),z-QL(5,100),x+QL(5,100),y+h,z+QL(5,100),TX_FLAT,CL(QL(98,100),QL(84,100),QL(22,100)),"b");
      for(int k=0;k<4;k++){const q32 a=k*TAU/4+rr(-QL(3,10),QL(3,10)),ca=qsin(a),cz=qcos(a);
        mbTri(mb,V(x+QM(cz,QL(8,100)),y+QL(3,100),z-QM(ca,QL(8,100))),V(x+QM(ca,QL(35,100)),y+QL(8,100),z+QM(cz,QL(35,100))),V(x-QM(cz,QL(8,100)),y+QL(3,100),z+QM(ca,QL(8,100))),TX_FLAT,CL(QL(55,100),QL(62,100),QL(48,100)),0,1,NULL,NULL);}break;}
    case 5:{ /* wild rose bush */
      const q32 r=rr(QL(45,100),QL(7,10));{const int st=mb->n;mbIco(mb,r,TX_FLAT,CL(QL(3,10),QL(48,100),QL(22,100)));mbXf(mb,st,mC(2,mT(x,y+QM(r,QL(55,100)),z),mS(QI(1),QL(75,100),QI(1))));}
      for(int k=0;k<7;k++){const q32 a=QM(RNG(),TAU),e=rr(QL(1,10),QL(11,10));wfHead(mb,x+QM(QM(qcos(a),qcos(e)),r),y+QM(r,QL(55,100))+QM(QM(qsin(e),r),QL(75,100)),z+QM(QM(qsin(a),qcos(e)),r),QL(8,100),QL(8,10),CL(QI(1),QL(56,100),QL(7,10)));}break;}
    default:{ /* feather grass */
      for(int k=0;k<6;k++){const q32 a=QM(RNG(),TAU),h=rr(QL(6,10),QL(9,10)),l=rr(QL(15,100),QL(4,10)),ca=qsin(a),cz=qcos(a);
        mbTri(mb,V(x-QM(cz,QL(2,100)),y,z+QM(ca,QL(2,100))),V(x+QM(cz,QL(2,100)),y,z-QM(ca,QL(2,100))),V(x+QM(ca,l),y+h,z+QM(cz,l)),TX_FLAT,CL(QL(86,100),QL(86,100),QL(72,100)),0,1,NULL,NULL);}break;}
  }
}
static int muFoot(q32 x,q32 z);
static void wildFlowers(void){
  const uint32_t saved=rngState;rngSeed(777123);
  MB ch[144],nil;mbInit(&nil,QI(32));for(int i=0;i<144;i++)mbInit(&ch[i],QI(32));
  for(int k=0;k<520;k++){
    const q32 cx=rr(QI(4),QI(WORLD-4)),cz=rr(QI(4),QI(WORLD-4));const int sp=QT(qfloor(RNG()*7));
    const int n=sp==5?1:sp==4?2+QT(qfloor(RNG()*3)):5+QT(qfloor(RNG()*8));
    const int c=cellAt(cx,cz);if(c<0||ctype[c]==T_TRENCH||ctype[c]==T_ROAD||!spotOK(cx,cz,QI(1)))continue;
    for(int i=0;i<n;i++){const q32 x=cx+rr(-QL(14,10),QL(14,10)),z=cz+rr(-QL(14,10),QL(14,10));const int c2=cellAt(x,z);if(c2<0||ctype[c2]==T_TRENCH||ctype[c2]==T_ROAD)continue;
      const int q=clampi(QT(qfloor(z/16)),0,11)*12+clampi(QT(qfloor(x/16)),0,11);wildPlant(muFoot(x,z)?&nil:&ch[q],sp,x,terrainH(x,z)-QL(2,100),z);}   /* none where the museum stands (the RNG runs on, so the rest stay put) */
  }
  for(int i=0;i<144;i++)addStatic(&ch[i],I3);mbFree(&nil);
  rngState=saved;
}
static void genWorld(void){
  rngSeed(4242);nPreCraters=0;
  for(int vz=0;vz<NV;vz++)for(int vx=0;vx<NV;vx++){const q32 x=QI(vx*CELL),z=QI(vz*CELL);
    q32 h=QM(QL(34,10),vnoise(x/48,z/48,1,0))+QM(QL(14,10),vnoise(x/17,z/17,2,0))+QM(QL(35,100),vnoise(x/6,z/6,3,0));
    const q32 dz=z-(QI(176)+6*qsin(x/19)+3*qsin(QD(x,QL(73,10))));h-=QM(QL(32,10),qexp(QM(-dz,dz)/50));hgt[vz*NV+vx]=h;}
  int XL[4],ZL[4];const q32 xv[4]={QI(34),QI(76),QI(120),QI(160)},zv[4]={QI(38),QI(84),QI(128),QI(164)};
  for(int i=0;i<4;i++)XL[i]=QT(qfloor((xv[i]+rr(QI(-3),QI(3)))/CELL));
  for(int i=0;i<4;i++)ZL[i]=QT(qfloor((zv[i]+rr(QI(-3),QI(3)))/CELL));
  const int bxs[6]={0,XL[0],XL[1],XL[2],XL[3],N},bzs[6]={0,ZL[0],ZL[1],ZL[2],ZL[3],N};const int crops[7]={T_WHEAT,T_SUN,T_PLOW,T_GRASS,T_WHEAT,T_SUN,T_GRASS};
  for(int i=0;i<5;i++)for(int j=0;j<5;j++){const int ty=crops[QT(qfloor(RNG()*7))];for(int cz=bzs[j];cz<bzs[j+1];cz++)for(int cx=bxs[i];cx<bxs[i+1];cx++)ctype[cz*N+cx]=(uint8_t)ty;}
  for(int c=0;c<N*N;c++)ctint[c]=(QL(93,100)+QM(QL(14,100),RNG()));
  roadZ=ZL[1]-1;roadX=XL[2]+1;
  for(int cx=0;cx<N;cx++)ctype[roadZ*N+cx]=T_ROAD;
  for(int cz=0;cz<N;cz++)ctype[cz*N+roadX]=T_ROAD;
  Gaps gX[4],gZ[4];for(int i=0;i<4;i++)gX[i]=mkGaps();for(int i=0;i<4;i++)gZ[i]=mkGaps();
  for(int li=0;li<4;li++)for(int cz=0;cz<N;cz++){const int c=cz*N+XL[li];if(ctype[c]!=T_ROAD&&!inGap(&gX[li],cz))ctype[c]=T_FOREST;}
  for(int li=0;li<4;li++)for(int cx=0;cx<N;cx++){const int c=ZL[li]*N+cx;if(ctype[c]!=T_ROAD&&!inGap(&gZ[li],cx))ctype[c]=T_FOREST;}
  for(int k=0;k<60;k++){const int big=k<6;const q32 x=rr(QI(6),QI(WORLD-6));const q32 z=rr(QI(6),QI(WORLD-6));const q32 r=big?rr(QL(36,10),QL(46,10)):rr(QL(15,10),QL(27,10));const q32 d=big?rr(QL(11,10),QL(15,10)):rr(QL(35,100),QL(75,100));craterAt(x,z,r,d,1);}
  /* trenches: zigzag paths of grid cells */
  nTrenchCells=0;
  nTrenchMain=carve(XL[1]+2,3,0,1,N-8,trenchMain);
  nTrenchSouth=carve(5,ZL[2]-2,1,0,XL[2]-8,trenchSouth);
  carve(roadX+3,roadZ-4,1,0,9,NULL);
  carve(XL[3]-3,ZL[2]+3,0,1,7,NULL);
  for(int t=0;t<nTrenchCells;t++){const int c=trenchCells[t],cx=c%N,cz=c/N,i=cz*NV+cx;floorH[c]=(mind(mind(hgt[i],hgt[i+1]),mind(hgt[i+NV],hgt[i+NV+1]))-QL(175,100));}
  for(int it=0;it<10;it++)for(int t=0;t<nTrenchCells;t++){const int c=trenchCells[t],cx=c%N,cz=c/N;static const int O[4][2]={{1,0},{-1,0},{0,1},{0,-1}};
    for(int o=0;o<4;o++){const int n=(cz+O[o][1])*N+cx+O[o][0];if(ctype[n]==T_TRENCH&&floorH[c]>floorH[n]+QL(35,100))floorH[c]=(floorH[n]+QL(35,100));}}
  memset(covered,0,sizeof covered);
  coverPath(trenchMain,nTrenchMain,9,14);coverPath(trenchSouth,nTrenchSouth,12,20);
  /* ---- statics ---- */
  nStatics=0;nCols=0;for(int i=0;i<CGN*CGN;i++)cgrid[i].n=0;nCanopies=0;nLushTrees=0;
  for(int li=0;li<4;li++){const int lx=XL[li];for(q32 z=rr(QL(5,10),QL(25,10));z<QI(WORLD)-QL(5,10);z+=rr(QL(25,10),QL(36,10))){if(inGap(&gX[li],QT(qfloor(z/CELL))))continue;
    const q32 x=(QI(lx)+QL(5,10))*CELL+rr(-QL(55,100),QL(55,100));const int c=cellAt(x,z);if(c<0||ctype[c]==T_TRENCH||ctype[c]==T_ROAD)continue;tree(x,z,RNG()<QL(3,10));}}
  for(int li=0;li<4;li++){const int lz=ZL[li];for(q32 x=rr(QL(5,10),QL(25,10));x<QI(WORLD)-QL(5,10);x+=rr(QL(25,10),QL(36,10))){if(inGap(&gZ[li],QT(qfloor(x/CELL))))continue;
    const q32 z=(QI(lz)+QL(5,10))*CELL+rr(-QL(55,100),QL(55,100));const int c=cellAt(x,z);if(c<0||ctype[c]==T_TRENCH||ctype[c]==T_ROAD)continue;tree(x,z,RNG()<QL(3,10));}}
  for(int c=0;c<N*N;c++)if(covered[c]){const q32 X0=QI((c%N)*CELL),Z0=QI((c/N)*CELL),rh=roofH[c];MB mb;mbInit(&mb,QI(32));
    mbBox(&mb,X0-QL(25,100),rh-QL(32,100),Z0-QL(25,100),X0+QI(CELL)+QL(25,100),rh,Z0+QI(CELL)+QL(25,100),TX_BARK,CL(QL(75,100),QL(7,10),QL(62,100)),NULL);mbBox(&mb,X0-QL(1,10),rh,Z0+QL(15,100),X0+QI(CELL)+QL(1,10),rh+QL(26,100),Z0+QL(75,100),TX_SAND,W1,"b");addStatic(&mb,I3);}
  for(int i=4;i<nTrenchMain;i+=7){const IP p=trenchMain[i];const q32 x=QI((p.x+1)*CELL)+QL(5,10),z=(QI(p.z)+QL(5,10))*CELL;if(spotOK(x,z,QL(6,10)))sandbags(x,z,M_PI/2,QL(22,10),QL(78,100));}
  house(QI(150),QI(104),QL(1,10));house(QI(46),QI(58),-QL(3,10));
  {const q32 sb[3][3]={{QI(143),QI(99),QL(2,10)},{QI(155),QI(111),QL(15,10)},{QI(52),QI(52),QL(5,10)}};for(int i=0;i<3;i++)if(spotOK(sb[i][0],sb[i][1],QL(15,10)))sandbags(sb[i][0],sb[i][1],sb[i][2],QL(24,10),QL(78,100));}
  tank(QI(136),QI(140),QL(6,10),0);tank(QI(143),QI(151),QL(22,10),1);tank(QI(129),QI(153),-QL(9,10),0);tank(QI(57),QI(108),QL(13,10),1);
  truck(QI(64),(QI(roadZ)+QL(5,10))*CELL+QL(24,10),M_PI/2+QL(25,100));truck(QI(172),(QI(roadZ)+QL(5,10))*CELL-QL(26,10),M_PI/2-QL(4,10));
  tower(QI(100),QI(150));
  for(int k=0;k<10;k++){const q32 x=rr(QI(158),QI(176));const q32 z=rr(QI(36),QI(54));if(spotOK(x,z,QI(1)))hay(x,z,rr(0,TAU));}
  for(int k=0;k<9;k++){const q32 x=QI(roadX*CELL-4)-k*QL(27,10),z=(QI(roadZ)+QL(5,10))*CELL+QI(3)+rr(-QL(5,10),QL(5,10));if(spotOK(x,z,QI(1)))hedgehog(x,z);}
  for(int i=0;i<11;i++){tooth(QI(94)+i*QL(22,10),QI(62));tooth(QL(951,10)+i*QL(22,10),QL(637,10));}
  for(int x=10;x<WORLD;x+=22){const q32 z=QI(roadZ*CELL)-QL(12,10);if(spotOK(QI(x),z,QL(5,10))){const q32 lean=RNG()<QL(3,10)?rr(-QL(25,100),QL(25,100)):0;pole(QI(x),z,lean);}}
  for(int k=0;k<14;k++){const IP p=trenchMain[QT(qfloor(RNG()*nTrenchMain))];const q32 x=(QI(p.x)+rr(QL(16,10),QL(26,10)))*CELL;const q32 z=(QI(p.z)+rr(0,QI(1)))*CELL;if(spotOK(x,z,QI(1)))crate(x,z,rr(0,TAU));}
  wildFlowers();
  /* ---- points of interest ---- */
  nPois=0;
  {const IP tm=trenchMain[QT(qfloor(nTrenchMain*QL(5,10)))];addPoi("TRENCH LINE \"BEREZA\"",(QI(tm.x)+QL(5,10))*CELL,(QI(tm.z)+QL(5,10))*CELL);}
  for(int c=N*60;c<N*N;c++)if(covered[c]){addPoi("DUGOUT \"VOVK\"",(QI(c%N)+QL(5,10))*CELL,(QI(c/N)+QL(5,10))*CELL);break;}
  addPoi("KHUTIR FARM RUINS",QI(150),QI(95));addPoi("OLD FARMSTEAD",QI(46),QI(49));addPoi("CROSSROADS",(QI(roadX)+QL(5,10))*CELL+QI(4),(QI(roadZ)+QL(5,10))*CELL+QI(4));
  addPoi("WATER TOWER",QL(1045,10),QI(146));addPoi("TANK GRAVEYARD",QI(134),QI(146));addPoi("HAY FIELD",QI(166),QI(60));
  addPoi("BALKA RAVINE",QI(60),QI(176)+6*qsin(QI(60)/19)+3*qsin(QD(QI(60),QL(73,10))));
  {const IP ts=trenchSouth[QT(qfloor(nTrenchSouth*QL(3,10)))];addPoi("SOUTH TRENCH",(QI(ts.x)+QL(5,10))*CELL,(QI(ts.z)+QL(5,10))*CELL);}
  addPoi("DRAGON'S TEETH",QI(105),QI(58));
  {int have=0;q32 bx=0,bz=0,bd=QHUGE;for(int c=0;c<N*N;c++)if(ctype[c]==T_SUN){const q32 x=(QI(c%N)+QL(5,10))*CELL,z=(QI(c/N)+QL(5,10))*CELL,d=hyp2(x-QI(140),z-QI(30));if(d<bd){bd=d;bx=x;bz=z;have=1;}}
   if(have)addPoi("SUNFLOWER FIELD",bx,bz);}
  /* spawn at the start of a straight north-running trench segment, facing along it */
  int si=4;for(int i=2;i<nTrenchMain-4;i++){const IP a=trenchMain[i];int ok=1;for(int j=1;j<=3;j++){const IP b=trenchMain[i+j];if(b.x!=a.x||b.z!=a.z+j){ok=0;break;}}if(ok){si=i;break;}}
  const IP sp=trenchMain[si];spawnX=(QI(sp.x)+QL(5,10))*CELL;spawnZ=(QI(sp.z)+QL(5,10))*CELL;
}

/* ---------------- world drawing ---------------- */
static q32 TVX[NV*NV],TVY[NV*NV],TVZ[NV*NV];
static void trWall(int nx,int nzc,q32 ax,q32 az,q32 bx,q32 bz,q32 ta,q32 tb,q32 f,int ix,int iz){
  if(nx>=0&&nzc>=0&&nx<N&&nzc<N){const int n=nzc*N+nx;if(ctype[n]==T_TRENCH){ta=tb=floorH[n];}}
  if(ta<f)ta=f;
  if(tb<f)tb=f;
  if(ta<=f+QL(2,100)&&tb<=f+QL(2,100))return;
  if((bz-az)*ix-(bx-ax)*iz<0){q32 t=ax;ax=bx;bx=t;t=az;az=bz;bz=t;t=ta;ta=tb;tb=t;}
  const q32 L=QM((AMB+QM(DIF,maxd(0,ix*LX+iz*LZ))),QL(86,100));
  if(LUSHY){for(int k=0;k<4;k++){const q32 a0=f+(ta-f)*k/4,a1=f+(ta-f)*(k+1)/4,b0=f+(tb-f)*k/4,b1=f+(tb-f)*(k+1)/4;setMatJ(TX_PLANK,QI(1),QI(1),QI(1),L,0,0,(k&1)?QL(86,100):QL(104,100));
    wtri(ax,a0,az,ax,a1,az,bx,b0,bz,0,0,0,0,0,0,0);wtri(ax,a1,az,bx,b1,bz,bx,b0,bz,0,0,0,0,0,0,0);}return;}
  setMat(TX_PLANK,QI(1),QI(1),QI(1),L,0,0);
  wtri(ax,f,az,ax,ta,az,bx,f,bz,0,-f*32,0,-ta*32,QI(64),-f*32,5);
  wtri(ax,ta,az,bx,tb,bz,bx,f,bz,0,-ta*32,QI(64),-tb*32,QI(64),-f*32,3);
}
static void drawTrenchCell(int cx,int cz){
  const int c=cz*N+cx,i=cz*NV+cx;const q32 f=floorH[c],X0=QI(cx*CELL),X1=X0+QI(CELL),Z0=QI(cz*CELL),Z1=Z0+QI(CELL);
  if(LUSHY){for(int k=0;k<4;k++){const q32 xa=X0+k*QL(5,10),xb=xa+QL(5,10);setMatJ(TX_DUCK,QI(1),QI(1),QI(1),QM((AMB+QM(DIF,LY)),QL(78,100)),0,0,(k&1)?QL(84,100):QL(104,100));wtri(xa,f,Z0,xa,f,Z1,xb,f,Z1,0,0,0,0,0,0,0);wtri(xa,f,Z0,xb,f,Z1,xb,f,Z0,0,0,0,0,0,0,0);}}
  else{setMat(TX_DUCK,QI(1),QI(1),QI(1),QM((AMB+QM(DIF,LY)),QL(78,100)),0,0);
  wtri(X0,f,Z0,X0,f,Z1,X1,f,Z1,0,0,0,QI(64),QI(64),QI(64),3);wtri(X0,f,Z0,X1,f,Z1,X1,f,Z0,0,0,QI(64),QI(64),QI(64),0,6);}
  trWall(cx-1,cz,X0,Z0,X0,Z1,hgt[i],hgt[i+NV],f,1,0);
  trWall(cx+1,cz,X1,Z0,X1,Z1,hgt[i+1],hgt[i+NV+1],f,-1,0);
  trWall(cx,cz-1,X0,Z0,X1,Z0,hgt[i],hgt[i+1],f,0,1);
  trWall(cx,cz+1,X0,Z1,X1,Z1,hgt[i+NV],hgt[i+NV+1],f,0,-1);
}
static void drawTerrain(void){
  const int RC=QT(qceil(FAR/CELL))+1,pcx=QT(qfloor(CX/CELL)),pcz=QT(qfloor(CZ/CELL));
  const int cx0=pcx-RC<0?0:pcx-RC,cx1=pcx+RC>N-1?N-1:pcx+RC,cz0=pcz-RC<0?0:pcz-RC,cz1=pcz+RC>N-1?N-1:pcz+RC;
  if(cx0>cx1||cz0>cz1)return;
  for(int vz=cz0;vz<=cz1+1;vz++)for(int vx=cx0;vx<=cx1+1;vx++){const int i=vz*NV+vx;const q32 dx=QI(vx*CELL)-CX,dy=hgt[i]-CY,dz=QI(vz*CELL)-CZ;TVX[i]=QM(dx,M00)+QM(dz,M02);TVY[i]=QM(dx,M10)+QM(dy,M11)+QM(dz,M12);TVZ[i]=QM(dx,M20)+QM(dy,M21)+QM(dz,M22);}
  const q32 far2=QM((FAR+CELL*QL(15,10)),(FAR+CELL*QL(15,10)));
  for(int cz=cz0;cz<=cz1;cz++){
    const q32 ddz=(QI(cz)+QL(5,10))*CELL-CZ;
    for(int cx=cx0;cx<=cx1;cx++){
      const q32 ddx=(QI(cx)+QL(5,10))*CELL-CX;if(QM(ddx,ddx)+QM(ddz,ddz)>far2)continue;
      const int i00=cz*NV+cx,i10=i00+1,i01=i00+NV,i11=i01+1;
      const q32 x00=TVX[i00],x10=TVX[i10],x01=TVX[i01],x11=TVX[i11],z00=TVZ[i00],z10=TVZ[i10],z01=TVZ[i01],z11=TVZ[i11];
      if(x00>QM(z00,KX)&&x10>QM(z10,KX)&&x01>QM(z01,KX)&&x11>QM(z11,KX))continue;
      if(-x00>QM(z00,KX)&&-x10>QM(z10,KX)&&-x01>QM(z01,KX)&&-x11>QM(z11,KX))continue;
      const int c=cz*N+cx,ty=ctype[c];
      if(ty==T_TRENCH){drawTrenchCell(cx,cz);continue;}
      if(z00<NEAR&&z10<NEAR&&z01<NEAR&&z11<NEAR)continue;
      const q32 h00=hgt[i00],h10=hgt[i10],h01=hgt[i01],h11=hgt[i11],X0=QI(cx*CELL),X1=X0+QI(CELL),Z0=QI(cz*CELL),Z1=Z0+QI(CELL);
      const int tex=CTEX[ty];const q32 tn=ctint[c],y00=TVY[i00],y10=TVY[i10],y01=TVY[i01],y11=TVY[i11];
      if(((cx+cz)&1)==0){
        setMat(tex,tn,tn,tn,triLight(X0,h00,Z0,X1,h11,Z1,X1,h10,Z0),0,0);cvSet(0,x00,y00,z00,0,0);cvSet(5,x11,y11,z11,QI(32),QI(32));cvSet(10,x10,y10,z10,QI(32),0);tri3(6);
        setMat(tex,tn,tn,tn,triLight(X0,h00,Z0,X0,h01,Z1,X1,h11,Z1),0,0);cvSet(0,x00,y00,z00,0,0);cvSet(5,x01,y01,z01,0,QI(32));cvSet(10,x11,y11,z11,QI(32),QI(32));tri3(3);
      }else{
        setMat(tex,tn,tn,tn,triLight(X0,h00,Z0,X0,h01,Z1,X1,h10,Z0),0,0);cvSet(0,x00,y00,z00,0,0);cvSet(5,x01,y01,z01,0,QI(32));cvSet(10,x10,y10,z10,QI(32),0);tri3(5);
        setMat(tex,tn,tn,tn,triLight(X1,h10,Z0,X0,h01,Z1,X1,h11,Z1),0,0);cvSet(0,x10,y10,z10,QI(32),0);cvSet(5,x01,y01,z01,0,QI(32));cvSet(10,x11,y11,z11,QI(32),QI(32));tri3(6);
      }
    }
  }
}
static q32 stLod=0;   /* flying: skip statics smaller than a pixel or so (radius * stLod < depth) */
static void drawStatics(const Static*list,int nList){
  const int lush=LUSHY;
  for(int s=0;s<nList;s++){
    const Static*o=&list[s];if(lush&&o->tree)continue;
    const q32 dx=o->cx-CX,dy=o->cy-CY,dz=o->cz-CZ,x=QM(dx,M00)+QM(dz,M02),y=QM(dx,M10)+QM(dy,M11)+QM(dz,M12),z=QM(dx,M20)+QM(dy,M21)+QM(dz,M22),r=o->r;
    if(z<-r||z-r>FAR)continue;
    if(stLod&&QM(r,stLod)<z)continue;
    if(x-QM(z,KX)>QM(r,KXN)||-x-QM(z,KX)>QM(r,KXN)||y-QM(z,KY)>QM(r,KYN)||-y-QM(z,KY)>QM(r,KYN))continue;
    const q32*P=o->P,*UV=o->UV,*C=o->C,*Lt=o->Lt,*J=o->J;const uint8_t*T=o->T,*E=o->E,*D=o->D;const int n=o->n;
    for(int t=0;t<n;t++){
      const int p=t*9,u=t*6;
      for(int k=0;k<3;k++){const int q=p+k*3,c=k*5;const q32 ex=P[q]-CX,ey=P[q+1]-CY,ez=P[q+2]-CZ;CV[c]=QM(ex,M00)+QM(ez,M02);CV[c+1]=QM(ex,M10)+QM(ey,M11)+QM(ez,M12);CV[c+2]=QM(ex,M20)+QM(ey,M21)+QM(ez,M22);CV[c+3]=UV[u+k*2];CV[c+4]=UV[u+k*2+1];}
      if(o->M)RT_MID=o->M[t];
      setMatJ(T[t],C[t*3],C[t*3+1],C[t*3+2],Lt[t],0,D[t],J[t]);tri3(E[t]);
    }
    RT_MID=0;
  }
}
static void gtri(q32 ax,q32 ay,q32 az,q32 bx,q32 by,q32 bz,q32 cx,q32 cy,q32 cz){camXf(ax,ay,az,0);camXf(bx,by,bz,5);camXf(cx,cy,cz,10);CV[3]=CV[4]=CV[8]=CV[9]=CV[13]=CV[14]=0;tri3(0);}
static void groundDisc(q32 x,q32 z,q32 r,int seg,q32 lift){const q32 y0=surfaceH(x,z)+lift;q32 px=x+r,pz=z,py=surfaceH(px,pz)+lift;
  for(int i=1;i<=seg;i++){const q32 a=QM(QI(i)/seg,TAU),nx=x+QM(qcos(a),r),nzz=z+QM(qsin(a),r),ny=surfaceH(nx,nzz)+lift;gtri(x,y0,z,px,py,pz,nx,ny,nzz);px=nx;py=ny;pz=nzz;}}
static void groundRing(q32 x,q32 z,q32 r0,q32 r1,int seg,q32 lift){
  for(int i=0;i<seg;i++){const q32 a0=QM(QI(i)/seg,TAU),a1=QM(QI((i+1))/seg,TAU),c0=qcos(a0),s0=qsin(a0),c1=qcos(a1),s1=qsin(a1);
    const q32 ax=x+QM(c0,r0),az=z+QM(s0,r0),bx=x+QM(c0,r1),bz=z+QM(s0,r1),cx=x+QM(c1,r1),cz=z+QM(s1,r1),dx=x+QM(c1,r0),dz=z+QM(s1,r0);
    const q32 ay=surfaceH(ax,az)+lift,by=surfaceH(bx,bz)+lift,cy=surfaceH(cx,cz)+lift,dy=surfaceH(dx,dz)+lift;
    gtri(ax,ay,az,bx,by,bz,cx,cy,cz);gtri(ax,ay,az,cx,cy,cz,dx,dy,dz);}}

/* ---------------- dynamic meshes ---------------- */
static void peaceMeshes(void);
static Mesh M_UNIT,M_ICO,M_OCTA,M_DISC,M_DROP,M_HEAVY,M_FPV,M_VOG,M_BOMB,M_GUN,M_PUMP,M_FLASH,M_GUN3,M_CRATE;
static q32 ROT[3][6][4];static int nROT[3];
static void buildMeshes(void){
  MB b;
  mbInit(&b,QI(32));mbBox(&b,-QL(5,10),-QL(5,10),-QL(5,10),QL(5,10),QL(5,10),QL(5,10),TX_FLAT,W1,NULL);M_UNIT=mbMesh(&b);
  mbInit(&b,QI(32));mbIco(&b,QI(1),TX_FLAT,W1);M_ICO=mbMesh(&b);
  mbInit(&b,QI(32));mbOcta(&b,QI(1),TX_FLAT,W1);M_OCTA=mbMesh(&b);
  mbInit(&b,QI(32));for(int i=0;i<6;i++){const q32 a0=QM(QD(QI(i),QI(6)),TAU),a1=QM(QD(QI((i+1)),QI(6)),TAU);mbTri(&b,V(0,0,0),V(qsin(a0),0,qcos(a0)),V(qsin(a1),0,qcos(a1)),TX_FLAT,W1,2,1,NULL,NULL);}M_DISC=mbMesh(&b);
  static const int SQ[4][2]={{1,1},{1,-1},{-1,1},{-1,-1}};
  /* dropper (Mavic-style quad) */
  mbInit(&b,QI(64));
  mbBox(&b,-QL(8,100),-QL(45,1000),-QL(13,100),QL(8,100),QL(5,100),QL(13,100),TX_DRONE,W1,NULL);mbBox(&b,-QL(45,1000),-QL(7,100),QL(1,10),QL(45,1000),-QL(2,100),QL(16,100),TX_DRONE,CL(QL(55,100),QL(55,100),QL(6,10)),NULL);mbBox(&b,-QL(5,100),QL(5,100),-QL(8,100),QL(5,100),QL(75,1000),QL(6,100),TX_DRONE,CL(QL(8,10),QL(8,10),QL(85,100)),NULL);
  for(int q=0;q<4;q++){const int sx=SQ[q][0],sz=SQ[q][1];int s=b.n;mbBox(&b,-QL(12,1000),-QL(12,1000),0,QL(12,1000),QL(12,1000),QL(2,10),TX_DRONE,CL(QL(85,100),QL(85,100),QL(85,100)),NULL);mbXf(&b,s,mC(2,mT(0,QL(2,100),0),mRY(qatan2(QI(sx),QI(sz)))));
    s=b.n;mbCyl(&b,0,0,0,QL(4,100),QL(24,1000),QL(2,100),6,TX_DRONE,CL(QL(45,100),QL(45,100),QL(45,100)),1);mbXf(&b,s,mT(sx*QL(1414,10000),QL(2,100),sz*QL(1414,10000)));
    q32*r=ROT[0][nROT[0]++];r[0]=sx*QL(1414,10000);r[1]=QL(65,1000);r[2]=sz*QL(1414,10000);r[3]=QL(12,100);}
  mbBox(&b,QL(7,100),-QL(2,100),QL(12,100),QL(85,1000),0,QL(135,1000),TX_FLAT,CL(QI(1),QL(15,100),QL(1,10)),NULL);mbBox(&b,-QL(85,1000),-QL(2,100),QL(12,100),-QL(7,100),0,QL(135,1000),TX_FLAT,CL(QL(15,100),QI(1),QL(2,10)),NULL);
  M_DROP=mbMesh(&b);
  /* heavy hexacopter */
  mbInit(&b,QI(48));
  mbBox(&b,-QL(16,100),-QL(7,100),-QL(16,100),QL(16,100),QL(7,100),QL(16,100),TX_DRONE,CL(QL(9,10),QL(9,10),QL(95,100)),NULL);mbBox(&b,-QL(1,10),QL(7,100),-QL(12,100),QL(1,10),QL(13,100),QL(12,100),TX_OLIVE,CL(QL(7,10),QL(7,10),QL(6,10)),NULL);
  for(int i=0;i<6;i++){const q32 a=QM(QD(QI(i),QI(6)),TAU)+M_PI/6;int s=b.n;mbBox(&b,-QL(2,100),-QL(2,100),0,QL(2,100),QL(2,100),QL(58,100),TX_DRONE,CL(QL(8,10),QL(8,10),QL(8,10)),NULL);mbXf(&b,s,mC(2,mT(0,QL(2,100),0),mRY(a)));
    const q32 px=QM(qsin(a),QL(58,100)),pz=QM(qcos(a),QL(58,100));s=b.n;mbCyl(&b,0,0,0,QL(7,100),QL(5,100),QL(4,100),6,TX_DRONE,CL(QL(4,10),QL(4,10),QL(4,10)),1);mbXf(&b,s,mT(px,QL(2,100),pz));
    q32*r=ROT[1][nROT[1]++];r[0]=px;r[1]=QL(1,10);r[2]=pz;r[3]=QL(26,100);}
  for(int sx=-1;sx<=1;sx+=2){mbBox(&b,sx*QL(14,100)-QL(12,1000),-QL(4,10),-QL(15,100),sx*QL(14,100)+QL(12,1000),-QL(7,100),-QL(13,100),TX_DRONE,CL(QL(5,10),QL(5,10),QL(5,10)),NULL);mbBox(&b,sx*QL(14,100)-QL(12,1000),-QL(4,10),QL(13,100),sx*QL(14,100)+QL(12,1000),-QL(7,100),QL(15,100),TX_DRONE,CL(QL(5,10),QL(5,10),QL(5,10)),NULL);
    mbBox(&b,sx*QL(14,100)-QL(15,1000),-QL(42,100),-QL(25,100),sx*QL(14,100)+QL(15,1000),-QL(39,100),QL(25,100),TX_DRONE,CL(QL(5,10),QL(5,10),QL(5,10)),NULL);}
  M_HEAVY=mbMesh(&b);
  /* FPV with RPG warhead */
  mbInit(&b,QI(64));
  mbBox(&b,-QL(5,100),-QL(1,100),-QL(8,100),QL(5,100),QL(12,1000),QL(8,100),TX_DRONE,CL(QL(7,10),QL(7,10),QL(7,10)),NULL);mbBox(&b,-QL(35,1000),QL(12,1000),-QL(6,100),QL(35,1000),QL(5,100),QL(3,100),TX_FLAT,CL(QL(85,100),QL(2,10),QL(15,100)),NULL);mbBox(&b,-QL(2,100),-QL(5,1000),QL(6,100),QL(2,100),QL(3,100),QL(9,100),TX_DRONE,CL(QL(4,10),QL(4,10),QL(4,10)),NULL);
  for(int q=0;q<4;q++){const int sx=SQ[q][0],sz=SQ[q][1];const int s=b.n;mbBox(&b,-QL(1,100),-QL(8,1000),0,QL(1,100),QL(6,1000),QL(13,100),TX_DRONE,CL(QL(8,10),QL(8,10),QL(8,10)),NULL);mbXf(&b,s,mRY(qatan2(QI(sx),QI(sz))));
    q32*r=ROT[2][nROT[2]++];r[0]=sx*QL(92,1000);r[1]=QL(2,100);r[2]=sz*QL(92,1000);r[3]=QL(75,1000);}
  {int s=b.n;mbCyl(&b,0,0,0,QL(2,10),QL(34,1000),QL(34,1000),6,TX_OLIVE,W1,1);mbXf(&b,s,mC(2,mT(0,-QL(4,100),-QL(2,100)),mRX(M_PI/2)));
   s=b.n;mbCyl(&b,0,0,0,QL(9,100),QL(34,1000),QL(8,1000),6,TX_OLIVE,CL(QL(8,10),QL(8,10),QL(8,10)),0);mbXf(&b,s,mC(2,mT(0,-QL(4,100),QL(18,100)),mRX(M_PI/2)));}
  mbBox(&b,-QL(4,1000),QL(12,1000),-QL(9,100),QL(4,1000),QL(9,100),-QL(82,1000),TX_DRONE,CL(QL(3,10),QL(3,10),QL(3,10)),NULL);
  M_FPV=mbMesh(&b);
  /* munitions */
  mbInit(&b,QI(64));mbCyl(&b,0,0,-QL(6,100),QL(5,100),QL(24,1000),QL(24,1000),6,TX_OLIVE,W1,1);mbCyl(&b,0,0,-QL(1,10),-QL(6,100),QL(6,1000),QL(24,1000),6,TX_OLIVE,CL(QL(85,100),QL(85,100),QL(85,100)),0);
  for(int i=0;i<3;i++){const int st=b.n;mbBox(&b,-QL(2,1000),QL(4,100),0,QL(2,1000),QL(1,10),QL(3,100),TX_FLAT,CL(QL(9,10),QL(9,10),QL(85,100)),NULL);mbXf(&b,st,mRY(QM(QD(QI(i),QI(3)),TAU)));}M_VOG=mbMesh(&b);
  mbInit(&b,QI(48));mbCyl(&b,0,0,-QL(2,10),QL(25,100),QL(7,100),QL(7,100),8,TX_OLIVE,CL(QL(9,10),QL(9,10),QL(9,10)),1);mbCyl(&b,0,0,-QL(34,100),-QL(2,10),QL(1,100),QL(7,100),8,TX_OLIVE,CL(QL(8,10),QL(8,10),QL(8,10)),0);
  for(int i=0;i<4;i++){const int st=b.n;mbBox(&b,-QL(4,1000),QL(18,100),0,QL(4,1000),QL(36,100),QL(9,100),TX_FLAT,CL(QL(85,100),QL(85,100),QL(8,10)),NULL);mbXf(&b,st,mRY(QM(QD(QI(i),QI(4)),TAU)));}M_BOMB=mbMesh(&b);
  /* objective ammo crate */
  mbInit(&b,QI(32));mbBox(&b,-QL(45,100),0,-QL(3,10),QL(45,100),QL(5,10),QL(3,10),TX_CRATE,W1,"b");mbBox(&b,-QL(48,100),QL(5,10),-QL(33,100),QL(48,100),QL(58,100),QL(33,100),TX_CRATE,CL(QL(85,100),QL(9,10),QL(8,10)),"b");mbBox(&b,-QL(4,100),QL(5,10),-QL(34,100),QL(4,100),QL(72,100),-QL(3,10),TX_FLAT,CL(QI(1),QL(82,100),QL(1,10)),NULL);M_CRATE=mbMesh(&b);
  /* first-person shotgun (camera space, +Z forward) */
  mbInit(&b,QI(64));
  mbBox(&b,-QL(24,1000),-QL(4,100),-QL(14,100),QL(24,1000),QL(22,1000),QL(9,100),TX_DRONE,CL(QL(75,100),QL(75,100),QL(78,100)),NULL);mbBox(&b,-QL(13,1000),0,QL(9,100),QL(13,1000),QL(24,1000),QL(56,100),TX_DRONE,CL(QL(55,100),QL(55,100),QL(6,10)),NULL);mbBox(&b,-QL(12,1000),-QL(24,1000),QL(9,100),QL(12,1000),-QL(2,1000),QL(47,100),TX_DRONE,CL(QL(45,100),QL(45,100),QL(5,10)),NULL);
  mbBox(&b,-QL(4,1000),QL(22,1000),QL(53,100),QL(4,1000),QL(34,1000),QL(55,100),TX_FLAT,CL(QL(9,10),QL(9,10),QL(9,10)),NULL);mbBox(&b,-QL(22,1000),-QL(11,100),-QL(12,100),QL(22,1000),-QL(35,1000),-QL(6,100),TX_OLIVE,CL(QL(6,10),QL(62,100),QL(5,10)),NULL);mbBox(&b,-QL(24,1000),-QL(5,100),-QL(42,100),QL(24,1000),QL(2,100),-QL(12,100),TX_OLIVE,CL(QL(6,10),QL(62,100),QL(5,10)),NULL);
  mbBox(&b,-QL(6,1000),-QL(6,100),-QL(5,100),QL(6,1000),-QL(4,100),QL(2,100),TX_DRONE,CL(QL(4,10),QL(4,10),QL(4,10)),NULL);mbBox(&b,-QL(35,1000),-QL(12,100),-QL(14,100),QL(4,100),-QL(5,100),-QL(4,100),TX_DRONE,CL(QL(35,100),QL(38,100),QL(3,10)),NULL);
  mbBox(&b,-QL(5,100),-QL(17,100),-QL(5,10),QL(6,100),-QL(7,100),-QL(13,100),TX_CAMO,W1,NULL);mbBox(&b,-QL(52,1000),-QL(172,1000),-QL(36,100),QL(62,1000),-QL(68,1000),-QL(33,100),TX_FLAT,CL(QI(1),QL(82,100),QL(1,10)),NULL);
  M_GUN=mbMesh(&b);
  mbInit(&b,QI(64));mbBox(&b,-QL(3,100),-QL(4,100),QL(17,100),QL(3,100),QL(4,1000),QL(33,100),TX_OLIVE,CL(QL(55,100),QL(56,100),QL(45,100)),NULL);mbBox(&b,-QL(45,1000),-QL(9,100),QL(2,10),QL(45,1000),-QL(2,100),QL(3,10),TX_DRONE,CL(QL(35,100),QL(38,100),QL(3,10)),NULL);
  {const int s=b.n;mbBox(&b,-QL(45,1000),-QL(45,1000),-QL(34,100),QL(45,1000),QL(45,1000),0,TX_CAMO,W1,NULL);mbXf(&b,s,mC(3,mT(-QL(1,100),-QL(7,100),QL(24,100)),mRY(QL(55,100)),mRX(-QL(35,100))));}M_PUMP=mbMesh(&b);
  mbInit(&b,QI(32));mbQuad(&b,V(-QL(7,100),-QL(7,100),0),V(QL(7,100),-QL(7,100),0),V(QL(7,100),QL(7,100),0),V(-QL(7,100),QL(7,100),0),TX_FLAT,W1,NULL,1);mbQuad(&b,V(0,-QL(6,100),-QL(2,100)),V(0,-QL(6,100),QL(16,100)),V(0,QL(6,100),QL(16,100)),V(0,QL(6,100),-QL(2,100)),TX_FLAT,W1,NULL,1);
  mbQuad(&b,V(-QL(6,100),0,-QL(2,100)),V(QL(6,100),0,-QL(2,100)),V(QL(6,100),0,QL(16,100)),V(-QL(6,100),0,QL(16,100)),TX_FLAT,W1,NULL,1);M_FLASH=mbMesh(&b);
  mbInit(&b,QI(64));mbBox(&b,-QL(24,1000),-QL(4,100),-QL(14,100),QL(24,1000),QL(22,1000),QL(9,100),TX_DRONE,CL(QL(75,100),QL(75,100),QL(78,100)),NULL);mbBox(&b,-QL(13,1000),0,QL(9,100),QL(13,1000),QL(24,1000),QL(56,100),TX_DRONE,CL(QL(55,100),QL(55,100),QL(6,10)),NULL);
  mbBox(&b,-QL(3,100),-QL(4,100),QL(17,100),QL(3,100),QL(4,1000),QL(33,100),TX_OLIVE,CL(QL(55,100),QL(56,100),QL(45,100)),NULL);mbBox(&b,-QL(24,1000),-QL(5,100),-QL(42,100),QL(24,1000),QL(2,100),-QL(12,100),TX_OLIVE,CL(QL(6,10),QL(62,100),QL(5,10)),NULL);M_GUN3=mbMesh(&b);peaceMeshes();
}

/* =====================================================================
 *  GAME STATE
 * ===================================================================== */
#undef hh
enum{FT_LP,FT_BP,FT_HP};
enum{OSC_SINE,OSC_SQUARE,OSC_SAW};
static void sndNoise(q32 delay,q32 dur,int type,q32 freq,q32 q,q32 gain,q32 pan,q32 f2);
static void sndTone(q32 delay,q32 dur,int wave,q32 f0,q32 f1,q32 gain,q32 pan,int slowAttack);
static int64_t sndAt=-1;
static int ruleWeapon(void);   /* the steel rule in hand takes the trigger and F */   /* when set, delays count from this sample instead of now (the beach sequencer) */
static void sndExplosion(q32 dist,q32 pan,q32 s);
static void sndShot(void);
static void sndStep(void);
static void sndWhistle(q32 dur,q32 pan,q32 hd);
static void sndTinnitus(q32 a);
static void sndCheckpoint(void);
static void stopVoice(int v);
static void saveBest(void);
static void releaseMouse(void);
static void peaceUse(void);
static int peaceCanRepeat(void);
static void peaceEat(void);
static void togglePeace(void);
static void updatePeace(q32 dt);
static void drawPeace(void);
static void peaceReset(void);
static void sgDraw(void);static void chUse(void);static void tgDraw(void);
static void rideUpdate(q32 dt);
static int bRace,nSki; /* jet ski race state (beach section) */
static int pTgtB=-1;static int beachTarget(q32 best);static void beachUse(int k);static void beachUpdate(q32 dt);static void drawBeach(void);
static void beachBuild(void);static void beachOff(void);static void beachReset(void);
static void mcBuild(void);static void mcOff(void);static void mcReset(void);static void mcUpdate(q32 dt);static void mcDraw(void);static int mcTarget(q32 best);static void mcUse(void);static int mcIn;

enum{KC_W,KC_A,KC_S,KC_D,KC_Q,KC_E,KC_F,KC_UP,KC_DOWN,KC_LEFT,KC_RIGHT,KC_LSHIFT,KC_RSHIFT,KC_SPACE,KC_COUNT};
static int K[KC_COUNT];
enum{GS_MENU,GS_PLAY,GS_PAUSE,GS_DEAD};
static int gstate=GS_MENU;

static struct{
  q32 x,y,z,vx,vz,vy,yaw,pitch,hp,stam,stamCD;int exhausted,crouch;q32 ch;int grounded,alive;
  int ammo,reserve;q32 reload,fireCD,kick,flash,shotT,hurt,hitT,bob,bobAmt,ecam,landDip;
  int mantleOn;q32 mTop,mDx,mDz;q32 ledgeTop,ledgeT,ledgeDir[2];
  int inTrench,underRoof,hidden;q32 detect;int surface;q32 deathT,jumpBuf,ccT;
}PL;
#define STEP QL(55,100)
#define PR QL(3,10)
#define GRAV QI(18)

enum{DT_DROP,DT_HEAVY,DT_FPV};
enum{DS_HUNT,DS_APPROACH,DS_ATTACK,DS_LEAVE,DS_FALL};
typedef struct{q32 spd,acc,alt0,alt1;int ammo;q32 rad;int hp;q32 scale;}DCfg;
static const DCfg DTC[3]={{QI(11),QI(9),QI(18),QI(24),2,QL(42,100),1,QL(15,10)},{QI(7),QI(5),QI(26),QI(32),2,QL(9,10),3,QI(1)},{QI(24),QI(30),QI(9),QI(13),0,QL(35,100),1,QL(15,10)}};
typedef struct{int id,type;const DCfg*cfg;q32 x,y,z,vx,vy,vz,alt;int ammo,hp,state;q32 aimT,cool;int track;q32 lastSeen,lx,lz,lvx,lvz,yaw,tilt,roll,searchA;
  int voice,dead;q32 life,battery,errX,errZ;M34 M;}Drone;
#define MAXD 48
static Drone drones[MAXD];static int nDrones=0;
enum{EK_VOG,EK_BOMB,EK_FPV,EK_DRONE,EK_DEMO};
typedef struct{q32 x,y,z,vx,vy,vz;int kind;q32 spin,pred[4];int hasPred,dead;}Muni;
#define MAXM 64
static Muni munis[MAXM];static int nMunis=0;
typedef struct{int k;q32 x,y,z,vx,vy,vz,life,max,size,rot,rv,grow;q32 col[3];int hasCol;}Part;
#define MAXP 420
static Part parts[MAXP];static int nParts=0;
typedef struct{char s[96];uint32_t c;q32 t,max;}Toast;
static Toast toasts[5];static int nToasts=0;

static q32 gameT=0,score=0,shake=0,flashT=0,menuT=0,demoT=QI(2),spawnT=QI(5),fpvT=QI(16),hbT=0,ambT=QI(4),lastDt=QL(16,1000);
static int wave=1,kills=0,cps=0,fps=60,thirdPerson=0,muted=0,deadShown=0,droneId=0;
static struct{int on;q32 x,z,emit;char n[40];}OBJ;
static int lastPoi=-1,best=0,fireReq=0,mouseHeld=0;

static void fmtTime(char*o,size_t n,q32 t){const int m=(int)QT(qfloor(t/60)),s=(int)QT(qfloor(qmod(t,QI(60))));snprintf(o,n,"%d:%s%d",m,s<10?"0":"",s);}
/* drop the toasts that start with pre (or end with suf): a newer one of the same kind replaces them */
static void toastDrop(const char*pre,const char*suf){int m=0;
  for(int i=0;i<nToasts;i++){const char*x=toasts[i].s;const size_t lx=strlen(x),ls=suf?strlen(suf):0;
    if(!((pre&&!strncmp(x,pre,strlen(pre)))||(suf&&lx>=ls&&!strcmp(x+lx-ls,suf))))toasts[m++]=toasts[i];}
  nToasts=m;}
static void toast(const char*s,uint32_t c,q32 t){
  /* the same line again (a splash every frame you stand in the sea, an emu stared at twice) refreshes the one on
     screen instead of stacking up five copies of it */
  for(int i=0;i<nToasts;i++)if(!strncmp(toasts[i].s,s,sizeof toasts[i].s-1)){toasts[i].c=c;toasts[i].t=maxd(toasts[i].t,t);toasts[i].max=maxd(toasts[i].max,t);return;}
  if(nToasts==5){memmove(toasts,toasts+1,sizeof(Toast)*4);nToasts=4;}
  Toast*o=&toasts[nToasts++];snprintf(o->s,sizeof o->s,"%s",s);o->c=c;o->t=t;o->max=t;
}

static q32 groundAt(q32 x,q32 z,q32 feet){
  if(inCh)return chGround(x,z,feet);
  const int c=cellAt(x,z);q32 g;
  if(c>=0&&ctype[c]==T_TRENCH){g=floorH[c];if(covered[c]&&feet>=roofH[c]-STEP)g=roofH[c];}
  else g=terrainH(x,z);
  const IList*l=colsNear(x,z);for(int i=0;i<l->n;i++){const Coll*k=&cols[l->v[i]];if(k->top<=g||feet<k->top-STEP)continue;if(insideCol(k,x,z,0))g=k->top;}
  return g;
}
static q32 footTop(q32 x,q32 z){const q32 f=PL.y;q32 m=groundAt(x,z,f);
  m=maxd(m,groundAt(x+PR,z,f));m=maxd(m,groundAt(x-PR,z,f));m=maxd(m,groundAt(x,z+PR,f));m=maxd(m,groundAt(x,z-PR,f));return m;}
static q32 pushOut(q32 x,q32 z,q32 feet,q32*ox,q32*oz){
  if(inCh)return chPush(x,z,feet,ox,oz);
  q32 bx=x,bz=z,top=-QHUGE;const IList*l=colsNear(x,z);
  for(int i=0;i<l->n;i++){const Coll*k=&cols[l->v[i]];if(k->top<=feet+STEP)continue;
    if(k->k==0){const q32 dx=bx-k->x,dz=bz-k->z,R2=k->r+PR,d2=QM(dx,dx)+QM(dz,dz);if(d2<QM(R2,R2)){q32 d=qsqrt(d2);if(d==0)d=QL(1,10000);bx=k->x+QM(QD(dx,d),R2);bz=k->z+QM(QD(dz,d),R2);if(k->top>top)top=k->top;}}
    else{const q32 dx=bx-k->x,dz=bz-k->z,lx=QM(k->c,dx)-QM(k->s,dz),lz=QM(k->s,dx)+QM(k->c,dz),ex=k->hx+PR,ez=k->hz+PR;
      if(qabs(lx)<ex&&qabs(lz)<ez){q32 nlx=lx,nlz=lz;if(ex-qabs(lx)<ez-qabs(lz))nlx=(lx<0?-1:1)*ex;else nlz=(lz<0?-1:1)*ez;
        bx=k->x+QM(k->c,nlx)+QM(k->s,nlz);bz=k->z-QM(k->s,nlx)+QM(k->c,nlz);if(k->top>top)top=k->top;}}
  }
  *ox=bx;*oz=bz;return top;
}
static void moveH(q32 dx,q32 dz){
  q32 nx=clampd(PL.x+dx,afXMin(PL.z),QI(WORLD-1)),nzz=clampd(PL.z+dz,QI(peace?-326:1),QI(peace?WORLD+36:WORLD-1));
  if(nx<QI(1))nzz=clampd(nzz,QI(4),QI(WORLD-4));   /* out on Raptor Field */
  if(inCh){nx=PL.x+dx;nzz=PL.z+dz;const q32 r=hyp2(nx,nzz);if(r>QI(300)){nx=QM(nx,QD(QI(300),r));nzz=QM(nzz,QD(QI(300),r));}}
  q32 l=hyp2(dx,dz);if(l==0)l=QI(1);
  const q32 top=pushOut(nx,nzz,PL.y,&nx,&nzz);
  if(top>-QI(100000000)){PL.ledgeTop=top;PL.ledgeT=gameT;PL.ledgeDir[0]=QD(dx,l);PL.ledgeDir[1]=QD(dz,l);}
  const q32 lim=PL.y+STEP,bt=footTop(nx,nzz);
  if(bt<=lim){PL.x=nx;PL.z=nzz;return;}
  PL.ledgeTop=bt;PL.ledgeT=gameT;PL.ledgeDir[0]=QD(dx,l);PL.ledgeDir[1]=QD(dz,l);
  if(footTop(nx,PL.z)<=lim)PL.x=nx;else if(footTop(PL.x,nzz)<=lim)PL.z=nzz;
}
static void updateConceal(void){
  const int c=cellAt(PL.x,PL.z),t=c>=0?ctype[c]:0;
  PL.inTrench=t==T_TRENCH&&PL.y<floorH[c]+QL(9,10);PL.underRoof=PL.inTrench&&covered[c]==1;
  int can=0;const q32 hy=PL.y+QL(15,10);
  for(int i=0;i<nCanopies;i++){const Canopy*p=&canopies[i];const q32 dx=p->x-PL.x,dz=p->z-PL.z;if(QM(dx,dx)+QM(dz,dz)<QM(p->r,p->r)&&hy<p->y1){can=1;break;}}
  PL.hidden=can||PL.underRoof;
  q32 r=QI(64);if(PL.crouch)r=QM(r,QL(62,100));if(PL.crouch&&(t==T_WHEAT||t==T_SUN))r=QM(r,QL(5,10));if(PL.inTrench)r=QM(r,QL(7,10));if(PL.hidden)r=0;
  PL.detect=r;PL.surface=t;
}
static void updatePlayer(q32 dt){
  if(!PL.alive)return;
  if(pRide>=0){rideUpdate(dt);return;}
  if(afHold())return;   /* flying the Raptor: afUpdate drives you */
  if(trHold())return;   /* on a vine, a zip line or the slide, or at a synth rack */
  if(peace&&bRace&&nSki){PL.vx=PL.vz=PL.vy=0;PL.jumpBuf=0;return;} /* on a jet ski: raceUpdate drives you */
  if(peace&&mcIn){PL.vx=PL.vz=PL.vy=0;PL.jumpBuf=0;return;} /* in the F1 car: mcUpdate drives you */
  if(pSit){if(K[KC_W]||K[KC_A]||K[KC_S]||K[KC_D]||K[KC_UP]||K[KC_DOWN]||PL.jumpBuf>0){pSit=0;PL.crouch=0;PL.jumpBuf=0;}
    else{PL.vx=PL.vz=0;PL.ch+=QM((QI(1)-PL.ch),mind(QI(1),dt*10));PL.bobAmt=0;return;}}
  PL.yaw+=QM((((K[KC_RIGHT]||K[KC_E])?1:0)-((K[KC_LEFT]||K[KC_Q])?1:0))*QL(22,10),dt);
  q32 fw=QI(((K[KC_W]||K[KC_UP])?1:0)-((K[KC_S]||K[KC_DOWN])?1:0)),st=QI((K[KC_D]?1:0)-(K[KC_A]?1:0));
  q32 il=hyp2(fw,st);if(il>QI(1)){fw=QD(fw,il);st=QD(st,il);il=QI(1);}
  const q32 sy=qsin(PL.yaw),cy=qcos(PL.yaw),wx=QM(sy,fw)+QM(cy,st),wz=QM(cy,fw)-QM(sy,st);
  const int wantSprint=(K[KC_LSHIFT]||K[KC_RSHIFT])&&fw>QL(3,10);
  if(PL.crouch&&wantSprint)PL.crouch=0;
  const int sprint=wantSprint&&PL.stam>QI(1)&&!PL.exhausted;
  q32 spd=PL.crouch?QL(23,10):sprint?QL(73,10):QL(45,10);
  const int t=PL.surface;if(t==T_WHEAT||t==T_SUN)spd=QM(spd,QL(88,100));else if(t==T_PLOW||t==T_MUD||t==T_SCORCH)spd=QM(spd,QL(85,100));else if(t==T_ROAD)spd=QM(spd,QL(106,100));
  if(inCh){if(PL.y<-QL(6,10))spd=QM(spd,QL(6,10));} /* wading in the moat */
  else if(peace&&PL.z>QI(WORLD)){const q32 dp=-beachH(PL.x,PL.z);if(dp>QL(12,100))spd=QM(spd,dp>QL(6,10)?QL(55,100):QL(72,100));} /* wading */
  if(sprint&&il>QL(1,10)){PL.stam-=24*dt;PL.stamCD=QL(9,10);if(PL.stam<=0){PL.stam=0;PL.exhausted=1;}}
  else{PL.stamCD-=dt;if(PL.stamCD<=0)PL.stam=mind(QI(100),PL.stam+16*dt);if(PL.stam>QI(30))PL.exhausted=0;}
  const q32 acc=(PL.grounded?32:7)*dt;q32 ddx=QM(wx,spd)-PL.vx,ddz=QM(wz,spd)-PL.vz;const q32 dl=hyp2(ddx,ddz);if(dl>acc){ddx=QM(ddx,QD(acc,dl));ddz=QM(ddz,QD(acc,dl));}PL.vx+=ddx;PL.vz+=ddz;
  PL.ch+=QM((QI((PL.crouch?1:0))-PL.ch),mind(QI(1),dt*10));
  PL.jumpBuf-=dt;
  if(!PL.mantleOn&&PL.jumpBuf>0){
    const q32 up=PL.ledgeTop-PL.y;
    if(gameT-PL.ledgeT<QL(25,100)&&up>STEP&&up<QL(225,100)){PL.mantleOn=1;PL.mTop=PL.ledgeTop;PL.mDx=PL.ledgeDir[0];PL.mDz=PL.ledgeDir[1];PL.jumpBuf=0;PL.vy=0;sndNoise(0,QL(12,100),FT_BP,QI(900),QI(1),QL(8,100),0,0);}
    else if(PL.grounded){PL.vy=QL(63,10);PL.grounded=0;PL.jumpBuf=0;PL.crouch=0;}
  }
  if(PL.mantleOn){
    PL.y=mind(PL.mTop+QL(2,100),PL.y+QM(QL(55,10),dt));PL.vy=0;
    if(PL.y>=PL.mTop+QL(1,100)){for(int k=0;k<6;k++)moveH(QM(PL.mDx,QL(1,10)),QM(PL.mDz,QL(1,10)));PL.mantleOn=0;PL.grounded=0;PL.vx=PL.mDx*3;PL.vz=PL.mDz*3;}
  }else{
    const q32 hs=hyp2(PL.vx,PL.vz);int steps=QT(qceil(QD(QM(hs,dt),QL(25,100))));if(steps<1)steps=1;
    for(int i=0;i<steps;i++)moveH(QM(PL.vx,dt)/steps,QM(PL.vz,dt)/steps);
    const q32 g=groundAt(PL.x,PL.z,PL.y);
    if(PL.grounded){if(PL.y-g>QL(6,10)||PL.vy>0)PL.grounded=0;else{PL.y=g;PL.vy=0;}}
    if(!PL.grounded){PL.vy-=QM(GRAV,dt);PL.y+=QM(PL.vy,dt);const q32 g2=groundAt(PL.x,PL.z,PL.y);
      if(PL.y<=g2){if(PL.vy<-QL(85,10)){PL.landDip=QL(22,100);sndNoise(0,QL(16,100),FT_LP,QI(500),QL(7,10),QL(14,100),0,0);}PL.y=g2;PL.vy=0;PL.grounded=1;}}
    const int c=inCh?-1:cellAt(PL.x,PL.z);if(c>=0&&covered[c]&&ctype[c]==T_TRENCH&&PL.y<roofH[c]-QI(1)&&PL.y>roofH[c]-QI(2)){PL.y=roofH[c]-QI(2);if(PL.vy>0)PL.vy=0;}
  }
  const q32 hs=hyp2(PL.vx,PL.vz);PL.bobAmt=lerp(PL.bobAmt,PL.grounded?mind(QI(1),hs/7):0,mind(QI(1),dt*8));
  if(PL.grounded){const q32 pv=qfloor(QD(PL.bob,M_PI));PL.bob+=QM(QM(hs,dt),QL(19,10));if(qfloor(QD(PL.bob,M_PI))!=pv&&hs>QI(1))sndStep();}
}
static void addPart(Part p){if(nParts<MAXP)parts[nParts++]=p;}
static void startReload(void){if(PL.ammo<6&&PL.reserve>0&&PL.reload<=0)PL.reload=QL(5,10);}
static void tryFire(void){
  if(PL.reload>0){if(PL.ammo>0)PL.reload=0;else return;}
  if(PL.fireCD>0)return;
  if(PL.ammo<=0){PL.fireCD=QL(3,10);sndNoise(0,QL(4,100),FT_BP,QI(3000),QI(5),QL(1,10),0,0);startReload();return;}
  PL.ammo--;PL.fireCD=QL(78,100);PL.kick=QI(1);PL.flash=QL(6,100);PL.shotT=0;sndShot();
  const q32 dx=QM(qsin(CYAW),qcos(CPIT)),dy=qsin(CPIT),dz=QM(qcos(CYAW),qcos(CPIT));
  Drone*hit=NULL;q32 bt=QHUGE;
  for(int i=0;i<nDrones;i++){Drone*d=&drones[i];if(d->dead||d->state==DS_FALL)continue;const q32 vx=d->x-CX,vy=d->y-CY,vz=d->z-CZ,t=QM(vx,dx)+QM(vy,dy)+QM(vz,dz);if(t<QI(1)||t>QI(50))continue;
    const q32 perp=hyp3(vx-QM(dx,t),vy-QM(dy,t),vz-QM(dz,t)),eff=QM(QM(d->cfg->rad,d->cfg->scale),QL(9,10))+QM(QL(3,100),t)+QL(15,100);if(perp<eff&&t<bt){bt=t;hit=d;}}
  q32 ht=QI(50);for(q32 t=QI(1);t<QI(50);t+=QL(5,10)){const q32 x=CX+QM(dx,t),y=CY+QM(dy,t),z=CZ+QM(dz,t);if(solidAt(x,y,z)){ht=t;
    if(!hit||bt>t)for(int i=0;i<3;i++)addPart((Part){.k=6,.x=x,.y=y+QL(1,10),.z=z,.vx=rnd(-QL(5,10),QL(5,10)),.vy=rnd(QL(6,10),QL(14,10)),.vz=rnd(-QL(5,10),QL(5,10)),.life=QL(8,10),.max=QL(8,10),.size=rnd(QL(12,100),QL(22,100)),.rot=rnd(0,TAU),.rv=QI(1),.grow=QI(1)});
    break;}}
  if(hit&&bt<ht){
    if(frand()<clampd(QL(135,100)-bt/38,QL(35,100),QI(1))){
      hit->hp--;PL.hitT=QL(3,10);for(int i=0;i<6;i++)addPart((Part){.k=3,.x=hit->x,.y=hit->y,.z=hit->z,.vx=rnd(QI(-4),QI(4)),.vy=rnd(0,QI(4)),.vz=rnd(QI(-4),QI(4)),.life=QL(5,10),.max=QL(5,10),.size=QL(6,100)});
      if(hit->hp<=0){hit->state=DS_FALL;kills++;const int pts=hit->type==DT_FPV?150:hit->type==DT_HEAVY?300:100;score+=QI(pts);char b[64];
        snprintf(b,sizeof b,"%s +%d",hit->type==DT_FPV?"FPV DOWN":hit->type==DT_HEAVY?"HEXACOPTER DOWN":"DRONE DOWN",pts);toast(b,0xff7dff8a,QL(22,10));}
      else toast("HIT",0xffff9a1f,QL(8,10));
    }
  }
  const q32 sy=qsin(CYAW),cy=qcos(CYAW);
  addPart((Part){.k=7,.x=CX+QM(cy,QL(25,100))+QM(sy,QL(3,10)),.y=CY-QL(2,10),.z=CZ-QM(sy,QL(25,100))+QM(cy,QL(3,10)),.vx=QM(cy,QL(25,10))+rnd(-QL(4,10),QL(4,10)),.vy=rnd(QI(2),QI(3)),.vz=QM(-sy,QL(25,10))+rnd(-QL(4,10),QL(4,10)),.life=QL(16,10),.max=QL(16,10),.size=QL(7,100),.rv=QI(12)});
}
static void weapon(q32 dt){
  PL.fireCD=maxd(0,PL.fireCD-dt);PL.kick=maxd(0,PL.kick-dt*5);PL.flash=maxd(0,PL.flash-dt);PL.shotT+=dt;
  if(PL.reload>0){PL.reload-=dt;if(PL.reload<=0){if(PL.reserve>0&&PL.ammo<6){PL.ammo++;PL.reserve--;sndNoise(0,QL(5,100),FT_BP,QI(2300),QI(4),QL(12,100),QL(2,10),0);}PL.reload=(PL.ammo<6&&PL.reserve>0)?QL(5,10):0;}}
  if(ruleWeapon())return;
  const int want=fireReq||mouseHeld||K[KC_F];fireReq=0;
  if(peace){static int held=0;static q32 again=0;again-=dt;  /* holding F keeps picking */
    if(want&&PL.alive&&(!held||(again<=0&&!inCh&&peaceCanRepeat()))){if(inCh)chUse();else peaceUse();again=QL(28,100);}held=want;return;}
  if(want&&PL.alive)tryFire();
  if(PL.ammo==0&&PL.reserve>0&&PL.reload<=0&&PL.fireCD<=0)startReload();
}
static void die(void){
  PL.alive=0;gstate=GS_DEAD;PL.deathT=0;deadShown=0;if(QT(qfloor(score))>best)best=QT(qfloor(score));
  saveBest();
}
static void hurt(q32 dmg){
  PL.hp-=dmg;PL.hurt=mind(QI(1),PL.hurt+dmg/40);shake+=dmg/60;
  if(dmg>QI(18))sndTinnitus(mind(QI(1),dmg/70));
  if(PL.hp<=0){PL.hp=0;die();}
}
static void closeCall(void){if(gameT-PL.ccT<QL(15,10))return;PL.ccT=gameT;score+=QI(25);toast("CLOSE CALL +25",0xffff9a1f,QL(16,10));}

/* ---------------- drones ---------------- */
static void newErr(Drone*d){const q32 m=maxd(QL(3,10),QL(15,10)-QL(13,100)*wave),a=QM(frand(),TAU),r=QM(frand(),m);d->errX=QM(qsin(a),r);d->errZ=QM(qcos(a),r);}
static Drone*spawnDrone(int type,int given,q32 x,q32 z){
  if(nDrones>=MAXD)return NULL;
  const DCfg*cfg=&DTC[type];
  if(!given){const q32 a=rnd(0,TAU),d=rnd(QI(85),QI(105));x=PL.x+QM(qsin(a),d);z=PL.z+QM(qcos(a),d);}
  const q32 alt=rnd(cfg->alt0,cfg->alt1);
  Drone*d=&drones[nDrones++];memset(d,0,sizeof*d);
  d->id=droneId++;d->type=type;d->cfg=cfg;d->x=x;d->y=terrainH(x,z)+alt;d->z=z;d->alt=alt;d->ammo=cfg->ammo;d->hp=cfg->hp;
  d->state=type==DT_FPV?DS_APPROACH:DS_HUNT;d->cool=QI(2);d->lastSeen=QI(-99);d->lx=given?x:PL.x;d->lz=given?z:PL.z;
  d->yaw=rnd(0,TAU);d->searchA=rnd(0,TAU);d->voice=-1;d->battery=QI(28);d->M=I3;
  newErr(d);return d;
}
static int canSee(const Drone*d){if(peace||gstate!=GS_PLAY||!PL.alive||PL.hidden)return 0;const q32 dx=d->x-PL.x,dz=d->z-PL.z;return QM(dx,dx)+QM(dz,dz)<QM(PL.detect,PL.detect);}
static void steer(Drone*d,q32 tx,q32 ty,q32 tz,q32 max,q32 acc,q32 dt){
  const q32 dx=tx-d->x,dy=ty-d->y,dz=tz-d->z,dist=hyp3(dx,dy,dz);q32 vx=0,vy=0,vz=0;
  if(dist>QL(1,100)){const q32 s=QD(mind(max,QM(dist,QL(12,10))),dist);vx=QM(dx,s);vy=QM(dy,s);vz=QM(dz,s);}
  q32 ex=vx-d->vx,ey=vy-d->vy,ez=vz-d->vz;const q32 el=hyp3(ex,ey,ez),a=QM(acc,dt);if(el>a){ex=QM(ex,QD(a,el));ey=QM(ey,QD(a,el));ez=QM(ez,QD(a,el));}
  d->vx+=ex;d->vy+=ey;d->vz+=ez;
}
static void predictImpact(const Muni*m,q32*o){q32 t=0,gy=surfaceH(m->x,m->z);
  for(int k=0;k<3;k++){const q32 disc=QM(m->vy,m->vy)+QM(QL(196,10),(m->y-gy));t=disc>0?QD((m->vy+qsqrt(disc)),QL(98,10)):0;gy=surfaceH(m->x+QM(m->vx,t),m->z+QM(m->vz,t));}
  o[0]=m->x+QM(m->vx,t);o[1]=gy;o[2]=m->z+QM(m->vz,t);o[3]=t;}
static q32 panOf(q32 x,q32 z){return QM(clampd(qsin(qatan2(x-CX,z-CZ)-CYAW),QI(-1),QI(1)),QL(85,100));}
static void dropMuni(Drone*d){
  if(nMunis>=MAXM)return;
  Muni*m=&munis[nMunis++];memset(m,0,sizeof*m);
  m->kind=d->type==DT_HEAVY?EK_BOMB:EK_VOG;m->x=d->x;m->y=d->y-QL(3,10);m->z=d->z;m->vx=QM(d->vx,QL(3,10));m->vy=mind(0,d->vy);m->vz=QM(d->vz,QL(3,10));
  predictImpact(m,m->pred);m->hasPred=1;d->ammo--;d->aimT=0;d->cool=QL(26,10);newErr(d);if(d->ammo<=0)d->state=DS_LEAVE;
  const q32 hd=hyp2(m->pred[0]-PL.x,m->pred[2]-PL.z);if(hd<QI(35))sndWhistle(m->pred[3],panOf(m->x,m->z),hd);
}
static void updDropper(Drone*d,q32 dt){
  const DCfg*c=d->cfg;d->cool-=dt;d->life+=dt;
  const int sees=canSee(d);
  if(sees){d->track=1;d->lastSeen=gameT;d->lx=PL.x;d->lz=PL.z;d->lvx=PL.vx;d->lvz=PL.vz;}else if(gameT-d->lastSeen>QL(35,10))d->track=0;
  q32 tx,ty,tz;
  if(d->state==DS_LEAVE){const q32 ax=d->x-PL.x,az=d->z-PL.z;q32 l=hyp2(ax,az);if(l==0)l=QI(1);tx=d->x+QD(ax,l)*40;tz=d->z+QD(az,l)*40;ty=terrainH(d->x,d->z)+d->alt+QI(10);if(l>QI(130))d->dead=1;}
  else if(d->track){
    const q32 tf=qsqrt(QD(2*maxd(QI(4),d->y-PL.y),QL(98,10))),acc=mind(QI(1),QL(55,100)+QL(9,100)*wave);
    tx=d->lx+QM(QM(d->lvx,tf),acc)+d->errX;tz=d->lz+QM(QM(d->lvz,tf),acc)+d->errZ;ty=terrainH(tx,tz)+d->alt;
    const q32 err=hyp2(tx-d->x,tz-d->z),hs=hyp2(d->vx,d->vz);
    if(d->ammo>0&&d->cool<=0&&err<QL(16,10)&&hs<QI(4)&&sees){d->aimT+=dt;if(d->aimT>maxd(QL(35,100),QI(1)-wave*QL(8,100)))dropMuni(d);}
    else d->aimT=maxd(0,d->aimT-dt*2);
  }else{d->searchA+=QM(dt,QL(35,100));tx=d->lx+qsin(d->searchA)*14;tz=d->lz+qcos(d->searchA)*14;ty=terrainH(tx,tz)+d->alt;d->aimT=0;}
  steer(d,tx,ty,tz,c->spd,c->acc,dt);
  if(d->life>QI(150)&&d->state!=DS_LEAVE)d->state=DS_LEAVE;
}
static void explodeAt(q32 x,q32 y,q32 z,int kind);
static void updFPV(Drone*d,q32 dt){
  d->battery-=dt;if(d->battery<=0){d->state=DS_FALL;return;}
  if(solidAt(d->x,d->y,d->z)||inCanopy(d->x,d->y,d->z)){d->dead=1;explodeAt(d->x,maxd(d->y,surfaceH(d->x,d->z)),d->z,EK_FPV);return;}
  if(gstate==GS_PLAY&&PL.alive&&hyp3(PL.x-d->x,PL.y+QI(1)-d->y,PL.z-d->z)<QL(15,10)){d->dead=1;explodeAt(d->x,d->y,d->z,EK_FPV);return;}
  const int sees=canSee(d);if(sees){d->track=1;d->lastSeen=gameT;d->lx=PL.x;d->lz=PL.z;}
  if(d->state==DS_APPROACH){
    steer(d,d->lx,terrainH(d->x,d->z)+d->alt,d->lz,QI(21),QI(16),dt);
    if(sees&&hyp2(PL.x-d->x,PL.z-d->z)<QI(55))d->state=DS_ATTACK;
    if(!sees&&hyp2(d->lx-d->x,d->lz-d->z)<QI(8)){d->lx+=rnd(QI(-20),QI(20));d->lz+=rnd(QI(-20),QI(20));}
  }else{
    if(!sees&&gameT-d->lastSeen>QL(12,10)){d->state=DS_APPROACH;return;}
    q32 spd=hyp3(d->vx,d->vy,d->vz);const q32 py=PL.y+QI(1),dist=hyp3(PL.x-d->x,py-d->y,PL.z-d->z),tt=QD(dist,maxd(spd,QI(10)));
    q32 wx=PL.x+QM(QM(PL.vx,tt),QL(85,100))-d->x,wy=py-d->y,wz=PL.z+QM(QM(PL.vz,tt),QL(85,100))-d->z;q32 wl=hyp3(wx,wy,wz);if(wl==0)wl=QI(1);wx=QD(wx,wl);wy=QD(wy,wl);wz=QD(wz,wl);
    if(spd<QI(1)){d->vx=wx*12;d->vy=wy*12;d->vz=wz*12;spd=QI(12);}
    const q32 cx=QD(d->vx,spd),cy=QD(d->vy,spd),cz=QD(d->vz,spd),ang=qacos(clampd(QM(cx,wx)+QM(cy,wy)+QM(cz,wz),QI(-1),QI(1))),maxA=QM(QL(19,10),dt);
    q32 nx=wx,ny=wy,nzz=wz;if(ang>maxA){const q32 k=QD(maxA,ang);nx=cx+QM((wx-cx),k);ny=cy+QM((wy-cy),k);nzz=cz+QM((wz-cz),k);q32 l=hyp3(nx,ny,nzz);if(l==0)l=QI(1);nx=QD(nx,l);ny=QD(ny,l);nzz=QD(nzz,l);}
    spd=mind(QI(27),spd+10*dt);d->vx=QM(nx,spd);d->vy=QM(ny,spd);d->vz=QM(nzz,spd);
  }
}
static void fallUpdate(Drone*d,q32 dt){
  d->vy-=QM(QL(98,10),dt);d->vx=QM(d->vx,QI(1)-QM(QL(5,10),dt));d->vz=QM(d->vz,QI(1)-QM(QL(5,10),dt));
  if(solidAt(d->x,d->y,d->z)||d->y<QI(-20)){const int kind=d->type==DT_FPV?EK_FPV:(d->ammo>0?(d->type==DT_HEAVY?EK_BOMB:EK_VOG):EK_DRONE);d->dead=1;explodeAt(d->x,maxd(d->y,surfaceH(d->x,d->z)),d->z,kind);}
}
static void updateDrones(q32 dt){
  for(int i=0;i<nDrones;i++){
    Drone*d=&drones[i];if(d->dead)continue;
    if(d->state==DS_FALL)fallUpdate(d,dt);
    else if(peace){const q32 ax=d->x-PL.x,az=d->z-PL.z;q32 l=hyp2(ax,az);if(l<QL(1,100))l=QI(1);d->state=d->type==DT_FPV?DS_APPROACH:DS_LEAVE;d->aimT=0;
      steer(d,d->x+QD(ax,l)*40,terrainH(d->x,d->z)+d->alt+QI(18),d->z+QD(az,l)*40,QI(d->type==DT_FPV?20:14),QI(12),dt);if(l>QI(140))d->dead=1;}
    else if(d->type==DT_FPV)updFPV(d,dt);else updDropper(d,dt);
    if(d->dead)continue;
    d->x+=QM(d->vx,dt);d->y+=QM(d->vy,dt);d->z+=QM(d->vz,dt);
    const q32 hs=hyp2(d->vx,d->vz);
    if(d->state==DS_FALL){d->yaw+=dt*9;d->tilt+=dt*2;}
    else if(d->type==DT_FPV){d->yaw=qatan2(d->vx,d->vz);d->tilt=QM(qatan2(-d->vy,maxd(hs,QL(1,10))),QL(9,10))+QL(35,100);d->roll=0;}
    else{if(hs>QL(4,10))d->yaw+=QM(wrapA(qatan2(d->vx,d->vz)-d->yaw),mind(QI(1),QM(dt,QL(25,10))));d->tilt=clampd(QM(hs,QL(3,100)),0,QL(4,10))+QM(qsin(QM(gameT,QL(23,10))+QI(d->id)),QL(3,100));d->roll=QM(qsin(QM(gameT,QL(17,10))+QI(d->id*2)),QL(4,100));
      const q32 g=terrainH(d->x,d->z)+QI(5);if(d->y<g){d->y=g;if(d->vy<0)d->vy=0;}}
  }
  int j=0;for(int i=0;i<nDrones;i++){if(drones[i].dead){if(drones[i].voice>=0)stopVoice(drones[i].voice);continue;}if(j!=i)drones[j]=drones[i];j++;}nDrones=j;
}
static void updateMunis(q32 dt){
  for(int i=0;i<nMunis;i++){Muni*m=&munis[i];if(m->dead)continue;m->vy-=QM(QL(98,10),dt);m->x+=QM(m->vx,dt);m->y+=QM(m->vy,dt);m->z+=QM(m->vz,dt);m->spin+=dt*4;
    if(solidAt(m->x,m->y,m->z)||inCanopy(m->x,m->y,m->z)||m->y<QI(-30)){m->dead=1;explodeAt(m->x,maxd(m->y,surfaceH(m->x,m->z)),m->z,m->kind);continue;}
    predictImpact(m,m->pred);}
  int j=0;for(int i=0;i<nMunis;i++){if(munis[i].dead)continue;if(j!=i)munis[j]=munis[i];j++;}nMunis=j;
}
static void director(q32 dt){
  int nD=0,nH=0,nF=0;for(int i=0;i<nDrones;i++){const Drone*d=&drones[i];if(d->dead)continue;if(d->type==DT_FPV)nF++;else{nD++;if(d->type==DT_HEAVY)nH++;}}
  const int maxD=QT(mind(QI(5),QI(1)+qfloor((wave-1)*QL(8,10))+QI((gameT>QI(60)?1:0))));
  spawnT-=dt;if(spawnT<=0){if(nD<maxD)spawnDrone(wave>=4&&nH==0&&frand()<QL(35,100)?DT_HEAVY:DT_DROP,0,0,0);spawnT=maxd(QL(35,10),rnd(QI(7),QI(11))-wave*QL(6,10));}
  if(wave>=2){fpvT-=dt;if(fpvT<=0){if(QI(nF)<mind(QI(3),qfloor(QD(QI(wave),QI(2)))))spawnDrone(DT_FPV,0,0,0);fpvT=maxd(QI(6),rnd(QI(14),QI(22))-wave*QL(15,10));}}
}

/* ---------------- explosions & particles ---------------- */
static const struct{q32 r,d,fx;}EXP[5]={{QL(55,10),QI(110),QI(1)},{QI(9),QI(170),QL(18,10)},{QL(48,10),QI(130),QL(11,10)},{QI(3),QI(45),QL(6,10)},{QI(4),0,QI(1)}};
static int losBlocked(q32 x0,q32 y0,q32 z0,q32 x1,q32 y1,q32 z1){const q32 d=hyp3(x1-x0,y1-y0,z1-z0);const int n=QT(qceil(QD(d,QL(45,100))));
  for(int i=1;i<n;i++){const q32 t=QI(i)/n;if(QM(d,(QI(1)-t))<QL(5,10))break;if(solidAt(x0+QM((x1-x0),t),y0+QM((y1-y0),t),z0+QM((z1-z0),t)))return 1;}return 0;}
static void explodeAt(q32 x,q32 y,q32 z,int kind){
  const q32 s=EXP[kind].fx;const int c=cellAt(x,z),ct=c>=0?ctype[c]:0;
  q32 dc[3]={QI(1),QI(1),QI(1)};if(ct==T_WHEAT){dc[0]=QL(15,10);dc[1]=QL(125,100);dc[2]=QL(8,10);}else if(ct==T_SUN){dc[0]=QL(8,10);dc[1]=QI(1);dc[2]=QL(5,10);}
  addPart((Part){.k=2,.x=x,.y=y+QL(3,10),.z=z,.vy=QL(6,10),.life=QM(QL(55,100),s)+QL(2,10),.max=QM(QL(55,100),s)+QL(2,10),.size=QM(QL(18,10),s),.rot=rnd(0,TAU),.rv=rnd(QI(-1),QI(1))});
  for(int i=0;i<QT(jsround(14*s));i++){const q32 a=rnd(0,TAU),sp=QM(rnd(QI(2),QI(7)),s);Part p={.k=0,.x=x,.y=y+QL(2,10),.z=z,.vx=QM(qsin(a),sp),.vy=QM(rnd(QI(5),QI(12)),qsqrt(s)),.vz=QM(qcos(a),sp),.life=rnd(QL(12,10),QL(24,10)),.max=QL(24,10),.size=QM(rnd(QL(12,100),QL(3,10)),s),.rot=rnd(0,TAU),.rv=rnd(QI(-8),QI(8)),.hasCol=1};
    memcpy(p.col,dc,sizeof dc);addPart(p);}
  for(int i=0;i<QT(jsround(6*s));i++)addPart((Part){.k=1,.x=x+QM(rnd(QI(-1),QI(1)),s),.y=y+QM(rnd(QL(3,10),QL(15,10)),s),.z=z+QM(rnd(QI(-1),QI(1)),s),.vx=rnd(-QL(4,10),QL(4,10)),.vy=rnd(QL(8,10),QL(18,10)),.vz=rnd(-QL(4,10),QL(4,10)),.life=rnd(QI(3),QL(55,10)),.max=QL(55,10),.size=QM(rnd(QL(9,10),QL(16,10)),s),.rot=rnd(0,TAU),.rv=rnd(-QL(3,10),QL(3,10)),.grow=rnd(QL(5,10),QL(9,10))});
  for(int i=0;i<QT(jsround(8*s));i++)addPart((Part){.k=3,.x=x,.y=y+QL(4,10),.z=z,.vx=rnd(QI(-9),QI(9)),.vy=rnd(QI(2),QI(10)),.vz=rnd(QI(-9),QI(9)),.life=rnd(QL(3,10),QL(7,10)),.max=QL(7,10),.size=QL(7,100)});
  addPart((Part){.k=5,.x=x,.y=y,.z=z,.life=QL(35,100),.max=QL(35,100),.size=maxd(QL(25,10),QM(EXP[kind].r,QL(9,10)))});
  const q32 g=surfaceH(x,z);
  if(y-g<QL(12,10)&&c>=0){if(ct!=T_TRENCH)craterAt(x,z,QL(13,10)+QM(EXP[kind].r,QL(22,100)),QL(3,10)+QM(QM(QL(12,100),s),s),0);}
  if(gstate==GS_PLAY&&PL.alive&&EXP[kind].d>0){
    const q32 px=PL.x,py=PL.y+(PL.crouch?QL(6,10):QL(95,100)),pz=PL.z,d=hyp3(px-x,QM((py-y),QL(85,100)),pz-z),er=EXP[kind].r;
    if(d<er){q32 f=qpow(QI(1)-QD(d,er),QL(16,10));if(losBlocked(x,y+QL(4,10),z,px,py+QL(3,10),pz))f=QM(f,QL(3,10));if(PL.crouch)f=QM(f,QL(85,100));const q32 dmg=QM(EXP[kind].d,f);if(dmg>QI(1))hurt(dmg);if(PL.alive&&d>QM(er,QL(45,100))&&dmg<QI(35))closeCall();}
    else if(d<QM(er,QL(16,10)))closeCall();
  }
  for(int i=0;i<nDrones;i++){Drone*d=&drones[i];if(!d->dead&&d->state!=DS_FALL&&hyp3(d->x-x,d->y-y,d->z-z)<maxd(QI(2),QM(EXP[kind].r,QL(6,10))))d->state=DS_FALL;}
  const q32 cd=hyp3(CX-x,CY-y,CZ-z);
  shake=maxd(shake,clampd(QD(QM(QL(16,10),s),(QI(1)+QM(cd,QL(12,100)))),0,QL(15,10)));
  if(cd<QI(25))flashT=maxd(flashT,clampd(QD(QM(QL(5,10),s),(QI(1)+QM(cd,QL(3,10)))),0,QL(6,10)));
  sndExplosion(cd,panOf(x,z),s);
}
static void updateParts(q32 dt){
  for(int i=nParts-1;i>=0;i--){
    Part*p=&parts[i];p->life-=dt;if(p->life<=0){parts[i]=parts[nParts-1];nParts--;continue;}
    p->rot+=QM(p->rv,dt);
    if(p->k==0||p->k==3||p->k==7){p->vy-=(p->k==3?14:18)*dt;p->x+=QM(p->vx,dt);p->y+=QM(p->vy,dt);p->z+=QM(p->vz,dt);const q32 g=surfaceH(p->x,p->z);
      if(p->y<g+QM(p->size,QL(5,10))){p->y=g+QM(p->size,QL(5,10));p->vy=QM(p->vy,-QL(3,10));p->vx=QM(p->vx,QL(6,10));p->vz=QM(p->vz,QL(6,10));p->rv=QM(p->rv,QL(6,10));if(p->k==3)p->life=0;}}
    else if(p->k==1||p->k==4||p->k==6){p->vx+=QM(QL(25,100),dt);p->x+=QM(p->vx,dt);p->y+=QM(p->vy,dt);p->z+=QM(p->vz,dt);p->vy=QM(p->vy,QI(1)-QM(QL(25,100),dt));}
    else if(p->k==2)p->y+=QM(p->vy,dt);
  }
}
/* ---------------- objective ---------------- */
static void nextObjective(void){
  int cand[24],nc=0;
  for(int i=0;i<nPois;i++){const q32 d=hyp2(POIS[i].x-PL.x,POIS[i].z-PL.z);if(i!=lastPoi&&d>QI(45)&&d<QI(120))cand[nc++]=i;}
  if(!nc)for(int i=0;i<nPois;i++)if(i!=lastPoi)cand[nc++]=i;
  const int o=cand[(int)QT(qfloor(frand()*nc))];lastPoi=o;OBJ.on=1;OBJ.x=POIS[o].x;OBJ.z=POIS[o].z;OBJ.emit=0;snprintf(OBJ.n,sizeof OBJ.n,"%s",POIS[o].n);
}
static void updateObjective(q32 dt){
  if(!OBJ.on)return;
  OBJ.emit-=dt;if(OBJ.emit<=0){OBJ.emit=QL(22,100);addPart((Part){.k=4,.x=OBJ.x+rnd(-QL(3,10),QL(3,10)),.y=surfaceH(OBJ.x,OBJ.z)+QL(7,10),.z=OBJ.z+rnd(-QL(3,10),QL(3,10)),.vx=rnd(-QL(2,10),QL(2,10))+QL(2,10),.vy=rnd(QL(16,10),QL(22,10)),.vz=rnd(-QL(2,10),QL(2,10)),.life=QI(6),.max=QI(6),.size=rnd(QL(5,10),QL(8,10)),.rot=rnd(0,TAU),.rv=rnd(-QL(5,10),QL(5,10)),.grow=QL(5,10)});}
  if(gstate==GS_PLAY&&PL.alive&&hyp2(PL.x-OBJ.x,PL.z-OBJ.z)<QL(32,10)&&qabs(PL.y-surfaceH(OBJ.x,OBJ.z))<QL(24,10)){
    cps++;wave++;score+=QI(250);PL.hp=mind(QI(100),PL.hp+QI(30));PL.reserve=PL.reserve+12>36?36:PL.reserve+12;PL.stam=QI(100);
    toast("CHECKPOINT +250 \xc2\xb7 RESUPPLIED",0xff7dff8a,QL(28,10));
    char b[64];snprintf(b,sizeof b,"WAVE %d%s",wave,wave==2?" \xc2\xb7 FPV DRONES INBOUND":"");toast(b,0xffffd400,QL(28,10));sndCheckpoint();nextObjective();
  }
}
static void menuDemo(q32 dt){
  demoT-=dt;
  if(demoT<=0){demoT=rnd(QL(22,10),QL(45,10));const q32 a=QM(menuT,QL(45,1000))+M_PI+rnd(-QL(6,10),QL(6,10)),cx=QI(96)+qsin(QM(menuT,QL(45,1000)))*46,cz=QI(96)+qcos(QM(menuT,QL(45,1000)))*46,d=rnd(QI(22),QI(48));
    const q32 x=clampd(cx+QM(qsin(a),d),QI(4),QI(WORLD-4)),z=clampd(cz+QM(qcos(a),d),QI(4),QI(WORLD-4));explodeAt(x,surfaceH(x,z),z,EK_DEMO);}
  if(nDrones<3)spawnDrone(DT_DROP,1,rnd(QI(50),QI(140)),rnd(QI(50),QI(140)));
}
static void resetGame(void){
  memcpy(hgt,hgt0,sizeof hgt);memcpy(ctype,ctype0,sizeof ctype);rtTerrainDirty=1;
  for(int i=0;i<nDrones;i++)if(drones[i].voice>=0)stopVoice(drones[i].voice);
  nDrones=0;nMunis=0;nParts=0;nToasts=0;
  memset(&PL,0,sizeof PL);
  PL.x=spawnX;PL.z=spawnZ;PL.hp=QI(100);PL.stam=QI(100);PL.grounded=1;PL.alive=1;PL.ammo=6;PL.reserve=24;PL.shotT=QI(9);PL.ledgeTop=-QHUGE;PL.ledgeT=QI(-9);PL.ledgeDir[1]=QI(1);PL.ccT=QI(-9);PL.detect=QI(64);
  PL.y=groundAt(PL.x,PL.z,-QHUGE);PL.ecam=PL.y+QL(162,100);
  gameT=0;score=0;wave=1;kills=0;cps=0;spawnT=QI(5);fpvT=QI(16);lastPoi=-1;shake=0;flashT=0;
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
typedef struct{q32 b0,b1,b2,a1,a2,z1,z2;}Biquad;
static void bqSet(Biquad*q,int type,q32 f,q32 Q){
  if(f<QI(1))f=QI(1);
  if(f>SR*QL(499,1000))f=SR*QL(499,1000);
  const q32 w=QM(2*M_PI,f)/SR,cw=qcos(w),sw=qsin(w);q32 alpha,b0,b1,b2;
  if(type==FT_BP){alpha=QD(sw,(2*(Q>QL(1,10000)?Q:QL(1,10000))));b0=alpha;b1=0;b2=-alpha;}
  else{alpha=QD(sw,(2*qpow(QI(10),Q/20))); /* WebAudio: lowpass/highpass Q is in dB */
    if(type==FT_LP){b0=(QI(1)-cw)/2;b1=QI(1)-cw;b2=(QI(1)-cw)/2;}else{b0=(QI(1)+cw)/2;b1=-(QI(1)+cw);b2=(QI(1)+cw)/2;}}
  const q32 a0=QI(1)+alpha;q->b0=QD(b0,a0);q->b1=QD(b1,a0);q->b2=QD(b2,a0);q->a1=QD(-2*cw,a0);q->a2=QD((QI(1)-alpha),a0);
}
static inline q32 bqRun(Biquad*q,q32 x){const q32 y=QM(q->b0,x)+q->z1;q->z1=QM(q->b1,x)-QM(q->a1,y)+q->z2;q->z2=QM(q->b2,x)-QM(q->a2,y);return y;}
static inline q32 polyblep(q32 t,q32 dt){if(t<dt){t=QD(t,dt);return t+t-QM(t,t)-QI(1);}if(t>QI(1)-dt){t=QD((t-QI(1)),dt);return QM(t,t)+t+t+QI(1);}return 0;}
static inline q32 oscRun(int wave,q32 ph,q32 dt){
  if(wave==OSC_SINE)return qsin(QM(2*M_PI,ph));
  if(wave==OSC_SAW)return 2*ph-QI(1)-polyblep(ph,dt);
  q32 v=QI(ph<QL(5,10)?1:-1);v+=polyblep(ph,dt);q32 p2=ph+QL(5,10);if(p2>=QI(1))p2-=QI(1);v-=polyblep(p2,dt);return v;
}
typedef struct{uint32_t s;}NRng;
static inline q32 nrand(NRng*r){r->s^=r->s<<13;r->s^=r->s>>17;r->s^=r->s<<5;return ((q32)r->s<<1)-QONE;}

typedef struct{
  int on,noise,wave,ftype;
  int64_t start,attEnd,decEnd,stop;  /* sample clock */
  q32 peak,g,gmul,f,fmul;int64_t fEnd;
  q32 q,pl,pr,ph;Biquad bq;NRng rng;
  int filt;q32 fc,fcmul,fq;int64_t fcEnd;   /* filt: oscillator through a resonant lowpass whose cutoff falls (sndAcid) */
}OneShot;
#define MAXV 96
typedef struct{int on,stopping;uint32_t gen;int64_t stopAt;q32 base,ph1,ph2,g,gt,f,ft,lf,lft,pan,pant,pl,pr;Biquad bq;}DVoice;
#define MAXDV 24
static struct{
  pthread_mutex_t mu;int ready,running,suspended;int64_t t;
  OneShot v[MAXV];DVoice dv[MAXDV];
  q32 outGain;
  Biquad lp,lpR;q32 lpF,lpMul;int64_t lpEnd;
  Biquad wind;NRng wrng;
  q32 env,makeup;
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
  q32 p[MP_N];                      /* the knobs, 0..1 */
  q32 gain,gainT;                  /* how much of this area you hear: the game sets gainT, the audio glides to it */
  q32 stepPh,o1,o2,od,ol,env,kenv,kph,kf,lp,bp,klp,kbp,freq,dt,fcut,dly;
  int step;int8_t deg[16];q32 prob[16],kprob[16];
  int dw;NRng nr;
  q32 scope[256];int sw,sdec;       /* the last few milliseconds, for the rack's screen */
  volatile int shown;                 /* the step the LEDs show */
}MSyn;
static MSyn MS[MS_MAX];static int nMS=0;
static q32 msDL[MS_MAX][2][MS_DL];
static int msNote(const MSyn*m,int deg){const int sc=clampi(QT((m->p[MP_SCALE]*MS_NSC)),0,MS_NSC-1),n=MSCN[sc];const int o=deg/n;
  return 45+QT((QM(m->p[MP_ROOT],QL(1199,100))))+12*(QT((QM(m->p[MP_OCT],QL(399,100))))-1)+MSC[sc][deg%n]+12*o;}
/* a new melody: a random walk over the scale, with the chance each step plays and each knock lands */
static void msMutate(MSyn*m,uint32_t seed){
  uint32_t s=seed*2654435761u+12345u;
  #define MR() (s^=s<<13,s^=s>>17,s^=s<<5,u32unit(s))
  int d=4+QT((MR()*4));
  for(int i=0;i<16;i++){d+=QT((MR()*5))-2;if(MR()<QL(15,100))d+=MR()<QL(5,10)?4:-4;d=clampi(d,0,13);m->deg[i]=(int8_t)d;
    m->prob[i]=(i%4==0?QM(MR(),QL(45,100)):MR());m->kprob[i]=(i%4==0?QM(MR(),QL(2,10)):i%2==0?QL(25,100)+QM(MR(),QL(5,10)):QL(5,10)+QM(MR(),QL(5,10)));}
  #undef MR
}
static void msInit(MSyn*m,const q32*preset,uint32_t seed){
  memset(m,0,sizeof*m);memcpy(m->p,preset,sizeof m->p);m->nr.s=seed*747796405u+1u;m->freq=QI(220);m->fcut=QI(800);
  msMutate(m,seed);
}
static q32 msOsc(int w,q32 ph,q32 dt,q32 env){
  switch(w){
  case MW_SINE:return qsin(QM(TAU,ph));
  case MW_TRI:return QI(1)-4*qabs(ph-QL(5,10));
  case MW_SAW:return 2*ph-QI(1)-polyblep(ph,dt);
  case MW_SQR:{q32 v=QI(ph<QL(5,10)?1:-1);v+=polyblep(ph,dt);q32 p2=ph+QL(5,10);if(p2>=QI(1))p2-=QI(1);return v-polyblep(p2,dt);}
  default:return qsin(QM(TAU,ph)+QM(QM(QL(24,10),env),qsin(QM(QM(TAU,ph),QL(35,10)))));   /* FM bell: the brightness falls with the envelope */
  }
}
static void msRun1(MSyn*m,q32*L,q32*R){
  m->gain+=QM((m->gainT-m->gain),QL(4,100000));
  if(m->gain<QL(1,100000)&&m->gainT<QL(1,100000)){m->gain=0;return;}
  const q32*p=m->p;const q32 bpm=QI(50)+130*p[MP_TEMPO],spb=QD(SR*QI(60),(bpm*4));
  m->stepPh+=QD(QI(1),spb);
  if(m->stepPh>=QI(1)){m->stepPh-=QI(1);m->step=(m->step+1)&15;const int s=m->step;m->shown=s;
    if(m->prob[s]<p[MP_DENS]){m->freq=440*qpow(QI(2),QD(QI((msNote(m,m->deg[s])-69)),QI(12)));m->env=QI(1);}
    if(m->kprob[s]<QM(p[MP_KNOCK],QL(9,10))){m->kenv=QI(1);m->kph=0;m->kf=QI(s%4==0?140:s%2==0?420+60*(s&4):900+90*(s&6));}}
  const q32 lfo=QM(qsin(QM(TAU,m->ol)),p[MP_LDEPTH]);m->ol+=(QL(4,100)+QM(8*p[MP_LRATE],p[MP_LRATE]))/SR;if(m->ol>=QI(1))m->ol-=QI(1);
  const int dst=clampi(QT((p[MP_LDEST]*ML_N)),0,ML_N-1),w=clampi(QT((p[MP_WAVE]*MW_N)),0,MW_N-1);
  /* oscillators: the second a hair sharp, an octave up for the bell */
  const q32 f=QM(m->freq,(dst==ML_PITCH?qpow(QI(2),QM(lfo,QL(25,100))):QI(1))),d1=f/SR,d2=QM(f,(w==MW_BELL?QI(2):QL(1006,1000)))/SR;
  q32 s=msOsc(w,m->o1,d1,m->env)+QM(QL(55,100),msOsc(w,m->o2,d2,m->env));m->o1+=d1;if(m->o1>=QI(1))m->o1-=QI(1);m->o2+=d2;if(m->o2>=QI(1))m->o2-=QI(1);
  /* filter: cutoff from the knob, opened by the envelope, swept by the LFO when patched there */
  q32 fc=QM(60*qpow(QI(120),p[MP_CUT]),(QI(1)+QM(3*m->env,m->env)));if(dst==ML_CUT)fc=QM(fc,qpow(QI(4),lfo));fc=clampd(fc,QI(30),QI(7000));
  m->fcut+=QM((fc-m->fcut),QL(1,100));const q32 F=2*qsin(QM(M_PI,m->fcut)/SR),Q=QI(2)-QM(QL(19,10),p[MP_RES]);
  m->lp+=QM(F,m->bp);const q32 hp=s-m->lp-QM(Q,m->bp);m->bp+=QM(F,hp);s=m->lp;
  m->env=QM(m->env,QI(1)-QD(QI(1),(SR*(QL(3,100)+QM(QM(QL(22,10),p[MP_DEC]),p[MP_DEC])))));
  q32 v=QM(QM(s,m->env),QL(22,100));if(dst==ML_AMP)v=QM(v,QI(1)-QM(QL(5,10),(lfo+qabs(p[MP_LDEPTH]))));
  /* knock: a resonant noise tick and a falling sine, like a mallet on a hollow branch */
  if(m->kenv>QL(1,10000)){const q32 kd=m->kf/SR;m->kph+=QM(kd,(QL(6,10)+m->kenv));if(m->kph>=QI(1))m->kph-=QI(1);
    const q32 KF=2*qsin(QM(M_PI,clampd(QM(m->kf,QL(22,10)),QI(40),QI(6000)))/SR);m->klp+=QM(KF,m->kbp);const q32 kh=QM(nrand(&m->nr),QL(6,10))-m->klp-QM(QL(12,100),m->kbp);m->kbp+=QM(KF,kh);
    v+=QM(QM((QM(qsin(QM(TAU,m->kph)),QL(5,10))+QM(m->kbp,QL(35,100))),m->kenv),QL(3,10));m->kenv=QM(m->kenv,QI(1)-QD(QI(1),(SR*(m->kf<QI(200)?QL(12,100):QL(5,100)))));}
  /* drone: root and fifth an octave down, breathing slowly */
  if(p[MP_DRONE]>QL(1,100)){const q32 rf=440*qpow(QI(2),QD(QI((msNote(m,0)-12-69)),QI(12)));m->od+=rf/SR;if(m->od>=QI(1))m->od-=QI(1);
    v+=QM(QM(QM((qsin(QM(TAU,m->od))+QM(QL(5,10),qsin(QM(QM(TAU,m->od),QL(15,10))))+QM(QL(25,100),qsin(QM(TAU,m->od)*2))),p[MP_DRONE]),QL(5,100)),(QL(75,100)+QM(QL(25,100),qsin(QM(QM(TAU,m->ol),QL(5,10))+QI(1)))));}
  /* pan, then a ping-pong echo three steps long */
  const q32 pan=dst==ML_PAN?QM(clampd(lfo,QI(-1),QI(1)),QL(8,10)):0,pl=qcos(QM(QM((pan+QI(1)),QL(25,100)),M_PI)),pr=qsin(QM(QM((pan+QI(1)),QL(25,100)),M_PI));
  q32 dlt=3*spb;if(dst==ML_ECHO)dlt=QM(dlt,QI(1)+QM(QL(25,100),lfo));dlt=clampd(dlt,QI(200),QI(MS_DL-2));m->dly+=QM((dlt-m->dly),QL(2,10000));if(m->dly<QI(100))m->dly=dlt;
  q32*b0=msDL[m-MS][0],*b1=msDL[m-MS][1];q32 rp=QI(m->dw)-m->dly;if(rp<0)rp+=QI(MS_DL);const int i0=QT(rp),i1=(i0+1)%MS_DL;const q32 fr=rp-QI(i0);
  const q32 eL=b0[i0]+QM((b0[i1]-b0[i0]),fr),eR=b1[i0]+QM((b1[i1]-b1[i0]),fr),fb=QM(p[MP_FB],QL(85,100));
  b0[m->dw]=(v+QM(eR,fb));b1[m->dw]=(QM(eL,fb));m->dw=(m->dw+1)%MS_DL;
  const q32 mx=p[MP_ECHO],g=QM(QM(m->gain,p[MP_VOL]),QL(115,100)),oL=QM((QM(v,pl)+QM(eL,mx)),g),oR=QM((QM(v,pr)+QM(eR,mx)),g);
  *L+=oL;*R+=oR;
  if(++m->sdec>=4){m->sdec=0;m->scope[m->sw]=(QM((oL+oR),QL(25,10)));m->sw=(m->sw+1)&255;}
}
static void msRunAll(q32*L,q32*R){for(int i=0;i<nMS;i++)msRun1(&MS[i],L,R);}
static q32 compCurve(q32 x){const q32 T=QI(-24),Kn=QI(30),R=QI(12);const q32 d=x-T;
  if(2*d<-Kn)return x;
  if(2*qabs(d)<=Kn){const q32 e=d+Kn/2;return x+QD(QM(QM((QD(QI(1),R)-QI(1)),e),e),(2*Kn));}return T+QD(d,R);}
static void synthRender(q32*out,int n){
  pthread_mutex_lock(&AU.mu);
  if(AU.suspended||!AU.running){memset(out,0,sizeof(q32)*2*n);pthread_mutex_unlock(&AU.mu);return;}
  const q32 atk=QI(1)-qexp(QD(-QI(1),(SR*QL(3,1000)))),rel=QI(1)-qexp(QD(-QI(1),(SR*QL(25,100))));
  const q32 ksm=QI(1)-qexp(QD(-QI(1),(SR*QL(6,100)))),kfl=QI(1)-qexp(QD(-QI(1),(SR*QL(1,10)))),kst=QI(1)-qexp(QD(-QI(1),(SR*QL(5,100))));
  for(int i=0;i<n;i++){
    const int64_t t=AU.t;q32 L=0,R=0;
    const int ctrl=(t%CTRL)==0;
    for(int k=0;k<MAXV;k++){OneShot*v=&AU.v[k];if(!v->on||t<v->start)continue;
      if(t>=v->stop){v->on=0;continue;}
      if(t==v->start||ctrl){bqSet(&v->bq,v->ftype,v->filt?v->fc:v->f,v->filt?v->fq:v->q);}
      q32 s;
      if(v->noise){s=bqRun(&v->bq,nrand(&v->rng));}
      else{const q32 dt=v->f/SR;s=oscRun(v->wave,v->ph,dt);v->ph+=dt;if(v->ph>=QI(1))v->ph-=qfloor(v->ph);if(v->filt)s=QM(qtanh(QM(bqRun(&v->bq,s),QL(18,10))),QL(6,10));}
      s=QM(s,v->g);L+=QM(s,v->pl);R+=QM(s,v->pr);
      /* envelopes: exponential ramps, like AudioParam.exponentialRampToValueAtTime */
      if(t<v->attEnd){v->g=QM(v->g,v->gmul);if(t+1==v->attEnd){v->g=v->peak;const q32 len=QI((v->decEnd-v->attEnd));v->gmul=len>0?qpow(QD(QL(1,10000),v->peak),QD(QI(1),len)):QI(1);}}
      else if(t<v->decEnd){v->g=QM(v->g,v->gmul);if(t+1==v->decEnd)v->g=QL(1,10000);}
      if(t<v->fEnd)v->f=QM(v->f,v->fmul);
      if(v->filt&&t<v->fcEnd)v->fc=QM(v->fc,v->fcmul);
    }
    for(int k=0;k<MAXDV;k++){DVoice*v=&AU.dv[k];if(!v->on)continue;
      if(v->stopping&&t>=v->stopAt){v->on=0;continue;}
      v->g+=QM((v->gt-v->g),(v->stopping?kst:ksm));v->f+=QM((v->ft-v->f),ksm);v->lf+=QM((v->lft-v->lf),kfl);v->pan+=QM((v->pant-v->pan),ksm);
      if(ctrl||v->pl==0){bqSet(&v->bq,FT_LP,v->lf,QI(1));const q32 x=QM(QM((clampd(v->pan,QI(-1),QI(1))+QI(1)),QL(25,100)),M_PI);v->pl=qcos(x);v->pr=qsin(x);}
      const q32 d1=v->f/SR,d2=QM(v->f,QL(1013,1000))/SR;
      q32 s=oscRun(OSC_SAW,v->ph1,d1)+oscRun(OSC_SAW,v->ph2,d2);v->ph1+=d1;if(v->ph1>=QI(1))v->ph1-=QI(1);v->ph2+=d2;if(v->ph2>=QI(1))v->ph2-=QI(1);
      s=QM(bqRun(&v->bq,s),v->g);L+=QM(s,v->pl);R+=QM(s,v->pr);
    }
    msRunAll(&L,&R);   /* the Tallwood's synth racks */
    { /* ambient wind: looped noise -> bandpass 380 Hz -> gain 0.045 */
      const q32 w=QM(bqRun(&AU.wind,nrand(&AU.wrng)),QL(45,1000));L+=w;R+=w;}
    L=QM(L,AU.outGain);R=QM(R,AU.outGain);
    if(ctrl){bqSet(&AU.lp,FT_LP,AU.lpF,QI(1));AU.lpR.b0=AU.lp.b0;AU.lpR.b1=AU.lp.b1;AU.lpR.b2=AU.lp.b2;AU.lpR.a1=AU.lp.a1;AU.lpR.a2=AU.lp.a2;}
    if(t<AU.lpEnd)AU.lpF=QM(AU.lpF,AU.lpMul);
    L=bqRun(&AU.lp,L);R=bqRun(&AU.lpR,R);
    /* DynamicsCompressor defaults: threshold -24 dB, knee 30, ratio 12, attack 3 ms, release 250 ms, auto makeup */
    const q32 pk=qmax(qabs(L),qabs(R));const q32 lv=pk>QL(1,1000000)?20*qlog10(pk):QI(-120);const q32 red=compCurve(lv)-lv;
    AU.env+=QM((red-AU.env),(red<AU.env?atk:rel));
    const q32 gain=QM(qpow(QI(10),AU.env/20),AU.makeup);
    L=QM(L,gain);R=QM(R,gain);
    if(L>QI(1))L=QI(1);else if(L<QI(-1))L=QI(-1);if(R>QI(1))R=QI(1);else if(R<QI(-1))R=QI(-1);
    out[i*2]=L;out[i*2+1]=R;
    AU.t++;
  }
  pthread_mutex_unlock(&AU.mu);
}
static void onProcess(void*ud){
  (void)ud;struct pw_buffer*b=pw_stream_dequeue_buffer(pwStream);if(!b)return;
  struct spa_buffer*buf=b->buffer;int16_t*dst=buf->datas[0].data;if(!dst){pw_stream_queue_buffer(pwStream,b);return;}
  const uint32_t stride=sizeof(int16_t)*2;uint32_t n=buf->datas[0].maxsize/stride;
#if PW_CHECK_VERSION(0,3,49)
  if(b->requested&&b->requested<n)n=(uint32_t)b->requested;
#endif
  static q32 mix[4096*2];if(n>4096)n=4096;
  synthRender(mix,(int)n);
  for(uint32_t i=0;i<n*2;i++)dst[i]=(int16_t)QT(mix[i]*32767);   /* the mix is clipped to +-1 */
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
  AU.outGain=muted?0:QL(7,10);AU.lpF=QI(18000);AU.lpEnd=0;bqSet(&AU.lp,FT_LP,QI(18000),QI(1));bqSet(&AU.wind,FT_BP,QI(380),QL(6,10));AU.wrng.s=0x1234567u;
  AU.makeup=qpow(QD(QI(1),qpow(QI(10),compCurve(0)/20)),QL(6,10));
  pw_init(NULL,NULL);
  pwLoop=pw_thread_loop_new("badaboom-audio",NULL);
  if(!pwLoop){fprintf(stderr,"badaboom: no PipeWire loop, sound off\n");return;}
  struct pw_properties*props=pw_properties_new(PW_KEY_MEDIA_TYPE,"Audio",PW_KEY_MEDIA_CATEGORY,"Playback",PW_KEY_MEDIA_ROLE,"Game",
    PW_KEY_APP_NAME,"Badaboom",PW_KEY_NODE_NAME,"badaboom",PW_KEY_NODE_LATENCY,"512/48000",NULL);
  pwStream=pw_stream_new_simple(pw_thread_loop_get_loop(pwLoop),"Badaboom",props,&streamEvents,NULL);
  if(!pwStream){fprintf(stderr,"badaboom: cannot reach PipeWire (%s), sound off\n",strerror(errno));pw_thread_loop_destroy(pwLoop);pwLoop=NULL;return;}
  uint8_t pod[1024];struct spa_pod_builder bld=SPA_POD_BUILDER_INIT(pod,sizeof pod);const struct spa_pod*params[1];
  struct spa_audio_info_raw info=SPA_AUDIO_INFO_RAW_INIT(.format=SPA_AUDIO_FORMAT_S16,.channels=2,.rate=SR);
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
static void panGains(q32 p,q32*l,q32*r){const q32 x=QM(QM((clampd(p,QI(-1),QI(1))+QI(1)),QL(25,100)),M_PI);*l=qcos(x);*r=qsin(x);}
static OneShot*voiceSlot(void){for(int k=0;k<MAXV;k++)if(!AU.v[k].on)return &AU.v[k];return NULL;}
static void sndNoise(q32 delay,q32 dur,int type,q32 freq,q32 q,q32 gain,q32 pan,q32 f2){
  if(!auLive()||muted)return;
  pthread_mutex_lock(&AU.mu);OneShot*v=voiceSlot();
  if(v){memset(v,0,sizeof*v);v->on=1;v->noise=1;v->ftype=type;v->start=(sndAt>=0?sndAt:AU.t)+QT((delay*SR));
    const int64_t att=QT((QL(5,1000)*SR)),len=QT((dur*SR));
    v->attEnd=v->start+att;v->decEnd=v->start+(len>att?len:att+1);v->stop=v->start+len+QT((QL(5,100)*SR));
    v->peak=maxd(QL(2,10000),gain);v->g=QL(1,10000);v->gmul=qpow(QD(v->peak,QL(1,10000)),QD(QI(1),QI(att)));
    v->f=freq;v->fmul=QI(1);v->fEnd=0;if(f2>0){v->fmul=qpow(QD(f2,freq),QD(QI(1),QI(len)));v->fEnd=v->start+len;}
    v->q=q;panGains(pan,&v->pl,&v->pr);v->rng.s=frandU32()|1u;}
  pthread_mutex_unlock(&AU.mu);
}
static void sndTone(q32 delay,q32 dur,int wave,q32 f0,q32 f1,q32 gain,q32 pan,int slowAttack){
  if(!auLive()||muted)return;
  pthread_mutex_lock(&AU.mu);OneShot*v=voiceSlot();
  if(v){memset(v,0,sizeof*v);v->on=1;v->noise=0;v->wave=wave;v->ftype=FT_LP;v->start=(sndAt>=0?sndAt:AU.t)+QT((delay*SR));
    int64_t att=QT(((slowAttack?QM(dur,QL(9,10)):QL(1,100))*SR));if(att<1)att=1;const int64_t len=QT((dur*SR));
    v->attEnd=v->start+att;v->decEnd=v->start+(len>att?len:att+1);v->stop=v->start+len+QT((QL(5,100)*SR));
    v->peak=maxd(QL(2,10000),gain);v->g=QL(1,10000);v->gmul=qpow(QD(v->peak,QL(1,10000)),QD(QI(1),QI(att)));
    v->f=f0;v->fmul=QI(1);v->fEnd=0;if(f1!=f0){v->fmul=qpow(QD(f1,f0),QD(QI(1),QI(len)));v->fEnd=v->start+len;}
    v->q=QI(1);panGains(pan,&v->pl,&v->pr);}
  pthread_mutex_unlock(&AU.mu);
}
/* a resonant, overdriven lowpass voice: the acid line. f0 glides to f1 (a slide), the cutoff falls from fc0 to fc1 */
static void sndAcid(q32 delay,q32 dur,int wave,q32 f0,q32 f1,q32 fc0,q32 fc1,q32 q,q32 gain,q32 pan){
  if(!auLive()||muted)return;
  pthread_mutex_lock(&AU.mu);OneShot*v=voiceSlot();
  if(v){memset(v,0,sizeof*v);v->on=1;v->noise=0;v->wave=wave;v->ftype=FT_LP;v->filt=1;v->start=(sndAt>=0?sndAt:AU.t)+QT((delay*SR));
    const int64_t att=QT((QL(3,1000)*SR)),len=QT((dur*SR));
    v->attEnd=v->start+att;v->decEnd=v->start+(len>att?len:att+1);v->stop=v->start+len+QT((QL(3,100)*SR));
    v->peak=maxd(QL(2,10000),gain);v->g=QL(1,10000);v->gmul=qpow(QD(v->peak,QL(1,10000)),QD(QI(1),QI(att)));
    v->f=f0;v->fmul=QI(1);v->fEnd=0;if(f1!=f0){const int64_t gl=QT((mind(dur,QL(6,100))*SR))+1;v->fmul=qpow(QD(f1,f0),QD(QI(1),QI(gl)));v->fEnd=v->start+gl;}
    v->fc=fc0;v->fq=q;v->fcmul=qpow(QD(fc1,fc0),QD(QI(1),QI((len>0?len:1))));v->fcEnd=v->start+len;
    v->q=QI(1);panGains(pan,&v->pl,&v->pr);}
  pthread_mutex_unlock(&AU.mu);
}
static void sndExplosion(q32 dist,q32 pan,q32 s){const q32 delay=dist/340,v=QM(mind(QL(13,10),QD(QI(14),(dist+QI(6)))),(QL(8,10)+QM(QL(3,10),s)));
  sndNoise(delay,QL(16,10)+QM(QL(4,10),s),FT_LP,QI(dist<QI(30)?2600:800),QL(7,10),v,pan,QI(90));sndTone(delay,QL(7,10),OSC_SINE,QI(85),QI(28),QM(v,QL(9,10)),pan,0);if(dist<QI(30))sndNoise(delay,QL(15,100),FT_HP,QI(1400),QL(5,10),QM(v,QL(5,10)),pan,0);}
static void sndShot(void){sndNoise(0,QL(32,100),FT_LP,QI(3600),QL(6,10),QL(55,100),0,QI(300));sndTone(0,QL(16,100),OSC_SINE,QI(150),QI(50),QL(45,100),0,0);sndNoise(QL(24,100),QL(5,100),FT_BP,QI(1800),QI(4),QL(16,100),QL(15,100),0);sndNoise(QL(42,100),QL(5,100),FT_BP,QI(1400),QI(4),QL(18,100),QL(15,100),0);}
static void sndStep(void){const int t=PL.surface,crop=t==T_WHEAT||t==T_SUN;sndNoise(0,crop?QL(14,100):QL(8,100),FT_BP,QI(crop?2800:t==T_TRENCH?500:750),QL(12,10),crop?QL(6,100):QL(7,100),0,0);}
static void sndWhistle(q32 dur,q32 pan,q32 hd){sndTone(0,maxd(QL(4,10),dur),OSC_SINE,QI(1500),QI(720),QM(QL(9,100),clampd(QI(1)-hd/35,QL(2,10),QI(1))),pan,1);}
static void sndTinnitus(q32 a){if(!auLive()||muted)return;sndTone(0,QL(26,10),OSC_SINE,QI(3900),QI(3850),QM(QL(5,100),a),0,0);
  pthread_mutex_lock(&AU.mu);AU.lpF=QI(450);const int64_t len=QT(((QL(22,10)+a)*SR));AU.lpMul=qpow(QI(18000)/450,QD(QI(1),QI(len)));AU.lpEnd=AU.t+len;pthread_mutex_unlock(&AU.mu);}
static void sndCheckpoint(void){sndTone(0,QL(9,100),OSC_SQUARE,QI(880),QI(880),QL(6,100),0,0);sndTone(QL(11,100),QL(16,100),OSC_SQUARE,QI(1320),QI(1320),QL(6,100),0,0);}
static int makeVoice(int type){
  int id=-1;pthread_mutex_lock(&AU.mu);
  for(int k=0;k<MAXDV;k++)if(!AU.dv[k].on){DVoice*v=&AU.dv[k];uint32_t gen=v->gen+1;memset(v,0,sizeof*v);v->gen=gen;v->on=1;
    v->base=QI(type==DT_FPV?310:type==DT_HEAVY?95:170);v->f=v->ft=v->base;v->lf=v->lft=QI(1200);v->ph2=QL(37,100);id=k|(int)((gen&0xffff)<<8);break;}
  pthread_mutex_unlock(&AU.mu);return id;
}
static DVoice*dvOf(int id){if(id<0)return NULL;DVoice*v=&AU.dv[id&0xff];if(!v->on||(v->gen&0xffff)!=(uint32_t)((id>>8)&0xffff))return NULL;return v;}
static void stopVoice(int id){if(!auLive())return;pthread_mutex_lock(&AU.mu);DVoice*v=dvOf(id);if(v&&!v->stopping){v->stopping=1;v->gt=0;v->stopAt=AU.t+QT((QL(3,10)*SR));}pthread_mutex_unlock(&AU.mu);}
static void updateVoices(void){
  if(!auLive())return;
  for(int i=0;i<nDrones;i++){
    Drone*d=&drones[i];if(d->dead)continue;const q32 dx=d->x-CX,dy=d->y-CY,dz=d->z-CZ,dist=hyp3(dx,dy,dz);
    if(dist<QI(140)&&!muted){
      if(d->voice<0)d->voice=makeVoice(d->type);
      pthread_mutex_lock(&AU.mu);DVoice*v=dvOf(d->voice);
      if(v){const q32 rel=QD(-(QM(d->vx,dx)+QM(d->vy,dy)+QM(d->vz,dz)),(dist>0?dist:QI(1))),fq=QM(QM(QM(v->base,(QI(1)+rel/340)),(QI(1)+QM(QL(25,1000),qsin(gameT*7+QI(d->id))))),(d->state==DS_FALL?QL(7,10):QI(1)));
        v->gt=QD((d->type==DT_FPV?QL(32,100):QL(25,100)),(QI(1)+dist/8));v->ft=fq;v->lft=QI(300)+QD(QI(4200),(QI(1)+QM(dist,QL(8,100))));v->pant=panOf(d->x,d->z);}
      pthread_mutex_unlock(&AU.mu);
    }else if(d->voice>=0){stopVoice(d->voice);d->voice=-1;}
  }
}
static void toggleMute(void){
  muted=!muted;if(AU.ready){pthread_mutex_lock(&AU.mu);AU.outGain=muted?0:QL(7,10);pthread_mutex_unlock(&AU.mu);}
  if(muted)for(int i=0;i<nDrones;i++)if(drones[i].voice>=0){stopVoice(drones[i].voice);drones[i].voice=-1;}
  toast(muted?"SOUND OFF":"SOUND ON",0xff9fd8ff,QL(12,10));
}

/* =====================================================================
 *  RENDER
 * ===================================================================== */
static void part3(M34 M,q32 ox,q32 oy,q32 oz,q32 sx,q32 sy,q32 sz,int tex,const q32*tint){
  drawMeshO(&M_UNIT,mMul(M,mRaw(sx,0,0,ox,0,sy,0,oy,0,0,sz,oz)),DO(.texp1=tex+1,.tint=tint));}
static void drawSoldier(void){
  lShade=lcAt(PL.x,PL.z);
  const q32 sp=hyp2(PL.vx,PL.vz),ph=PL.bob,amp=mind(QI(1),sp/6),cr=PL.ch;static const q32 Wt[3]={QI(1),QI(1),QI(1)};
  const q32 fallA=PL.alive?0:QM(mind(QI(1),QM(PL.deathT,QL(22,10))),QL(145,100));
  const M34 root=mC(3,mT(PL.x,PL.y,PL.z),mRY(PL.yaw),mRX(-fallA));
  const M34 hips=mMul(root,mT(0,QL(95,100)-QM(cr,QL(38,100))+QM(QM(qabs(qsin(ph)),QL(4,100)),amp),0));
  const M34 torso=mMul(hips,mRX(QM((sp>QI(6)?QL(25,100):QL(8,100)),amp)+QM(cr,QL(3,10))));
  setWire(QI(80),QI(220),QI(255));
  static const q32 T1[3]={QL(75,100),QL(8,10),QL(7,10)},T2[3]={QL(85,100),QL(85,100),QL(8,10)},T3[3]={QL(8,10),QL(85,100),QL(7,10)},T4[3]={QL(7,10),QL(65,100),QL(6,10)},T5[3]={QI(1),QL(82,100),QL(1,10)};
  part3(torso,0,QL(3,10),0,QL(42,100),QL(6,10),QL(24,100),TX_CAMO,Wt);part3(torso,0,QL(34,100),0,QL(46,100),QL(42,100),QL(3,10),TX_OLIVE,T1);part3(torso,0,QL(36,100),-QL(22,100),QL(36,100),QL(46,100),QL(16,100),TX_OLIVE,T2);
  const M34 head=mMul(torso,mC(2,mT(0,QL(72,100),QL(2,100)),mRX(QM(-PL.pitch,QL(4,10)))));
  part3(head,0,0,0,QL(2,10),QL(22,100),QL(22,100),TX_SKIN,Wt);part3(head,0,QL(1,10),0,QL(27,100),QL(13,100),QL(29,100),TX_OLIVE,T3);
  for(int side=-1;side<=1;side+=2){
    const q32 q=ph+(side>0?0:M_PI),a=QM(QM(qsin(q),QL(75,100)),amp);
    const M34 hip=mMul(hips,mC(2,mT(side*QL(12,100),0,0),mRX(-a-QM(cr,QL(125,100)))));part3(hip,0,-QL(22,100),0,QL(17,100),QL(46,100),QL(18,100),TX_CAMO,Wt);
    const M34 knee=mMul(hip,mC(2,mT(0,-QL(45,100),0),mRX(QM(QM(maxd(0,qsin(q-QL(13,10))),QL(11,10)),amp)+QM(cr,QL(21,10)))));part3(knee,0,-QL(21,100),0,QL(15,100),QL(44,100),QL(16,100),TX_CAMO,Wt);part3(knee,0,-QL(45,100),QL(5,100),QL(16,100),QL(1,10),QL(28,100),TX_DRONE,T4);
    const M34 sh=mMul(torso,mC(3,mT(side*QL(27,100),QL(55,100),0),mRX(-QL(115,100)-QM(PL.pitch,QL(5,10))),mRZ(side*-QL(25,100))));part3(sh,0,-QL(15,100),0,QL(12,100),QL(3,10),QL(12,100),TX_CAMO,Wt);
    if(side<0)part3(sh,0,-QL(8,100),0,QL(13,100),QL(6,100),QL(13,100),TX_FLAT,T5);
    const M34 el=mMul(sh,mC(2,mT(0,-QL(3,10),0),mRX(-QL(5,10))));part3(el,0,-QL(13,100),0,QL(1,10),QL(27,100),QL(1,10),TX_CAMO,Wt);
  }
  if(!peace)drawMesh(&M_GUN3,mMul(torso,mC(2,mT(QL(8,100),QL(42,100),QL(32,100)),mRX(QM(-PL.pitch,QL(7,10))))));
  lShade=256;
}
static void drawViewModel(void){
  const q32 bx=QM(QM(qsin(PL.bob),QL(12,1000)),PL.bobAmt),by=QM(QM(-qabs(qcos(PL.bob)),QL(12,1000)),PL.bobAmt),rl=QI(PL.reload>0?1:0);
  const q32 pump=PL.shotT>QL(18,100)&&PL.shotT<QL(55,100)?QM(qsin(QM(QD((PL.shotT-QL(18,100)),QL(37,100)),M_PI)),QL(9,100)):0;
  const M34 M=mC(4,mT(QL(17,100)+bx,-QL(17,100)+by-QM(rl,QL(5,100))-QM(PL.landDip,QL(2,10)),QL(24,100)-QM(PL.kick,QL(7,100))),mRY(-QL(4,100)),mRX(QM(-PL.kick,QL(25,100))-QM(rl,QL(25,100))),mRZ(QM(rl,QL(35,100))));
  ZS=QI(60);NOFOG=1;setWire(QI(255),QI(220),QI(80));
  drawMeshO(&M_GUN,M,DO(.cam=1));drawMeshO(&M_PUMP,mMul(M,mT(0,0,-pump)),DO(.cam=1));
  static const q32 FT[3]={QI(1),QL(75,100),QL(3,10)};
  if(PL.flash>0)drawMeshO(&M_FLASH,mMul(M,mT(0,QL(13,1000),QL(58,100))),DO(.cam=1,.lit=1,.blend=2,.two=1,.tint=FT));
  ZS=QI(1);NOFOG=0;
}
static const Mesh*droneMesh(int t){return t==DT_FPV?&M_FPV:t==DT_HEAVY?&M_HEAVY:&M_DROP;}
static void drawDynamic(void){
  for(int i=0;i<nDrones;i++){
    Drone*d=&drones[i];const q32 s=d->cfg->scale;d->M=mC(5,mT(d->x,d->y,d->z),mRY(d->yaw),mRX(d->tilt),mRZ(d->roll),mS(s,s,s));
    setWire(QI(255),QI(70),QI(60));drawMesh(droneMesh(d->type),d->M);
    if(d->ammo>0&&d->type!=DT_FPV)drawMesh(d->type==DT_HEAVY?&M_BOMB:&M_VOG,mMul(d->M,mT(0,d->type==DT_HEAVY?-QL(15,100):-QL(7,100),0)));
  }
  setWire(QI(255),QI(120),QI(60));
  for(int i=0;i<nMunis;i++){const Muni*m=&munis[i];const q32 s=m->kind==EK_BOMB?QL(14,10):QL(22,10);drawMesh(m->kind==EK_BOMB?&M_BOMB:&M_VOG,mC(3,mT(m->x,m->y,m->z),mRY(m->spin),mS(s,s,s)));}
  if(OBJ.on&&gstate!=GS_MENU){setWire(QI(255),QI(230),QI(80));drawMesh(&M_CRATE,mC(2,mT(OBJ.x,surfaceH(OBJ.x,OBJ.z),OBJ.z),mRY(QM(gameT,QL(5,10)))));}
  setWire(QI(200),QI(200),QI(200));
  for(int i=0;i<nParts;i++){
    const Part*p=&parts[i];const q32 age=QI(1)-QD(p->life,p->max);
    if(p->k==1||p->k==4||p->k==6){const q32 sz=QM(p->size,(QI(1)+QM(QM(age,(p->grow?p->grow:QI(1))),QL(25,10))));if(hyp3(p->x-CX,p->y-CY,p->z-CZ)<QM(sz,QL(125,100))+QL(8,10))continue;}
    switch(p->k){
      case 0:drawMeshO(&M_UNIT,mC(4,mT(p->x,p->y,p->z),mRY(p->rot),mRX(QM(p->rot,QL(7,10))),mS(p->size,p->size,p->size)),DO(.texp1=TX_DIRT+1,.tint=p->hasCol?p->col:NULL));break;
      case 1:{const q32 sz=QM(p->size,(QI(1)+QM(age,p->grow)*2)),g=QL(62,100)-QM(QL(25,100),age);const q32 t[3]={g,QM(g,QL(97,100)),QM(g,QL(94,100))};drawMeshO(&M_OCTA,mC(3,mT(p->x,p->y,p->z),mRY(p->rot),mS(sz,QM(sz,QL(8,10)),sz)),DO(.tint=t));break;}
      case 2:{const q32 sz=QM(p->size,(QL(4,10)+QM(age,QL(13,10))));static const q32 c1[3]={QI(1),QL(95,100),QL(7,10)},c2[3]={QI(1),QL(6,10),QL(2,10)},c3[3]={QL(36,100),QL(3,10),QL(27,100)};
        drawMeshO(&M_ICO,mC(3,mT(p->x,p->y,p->z),mRY(p->rot),mS(sz,QM(sz,QL(85,100)),sz)),DO(.lit=1,.tint=age<QL(3,10)?c1:age<QL(6,10)?c2:c3));break;}
      case 3:{static const q32 t[3]={QI(1),QL(85,100),QL(3,10)};drawMeshO(&M_UNIT,mC(2,mT(p->x,p->y,p->z),mS(p->size,p->size,p->size)),DO(.lit=1,.tint=t));break;}
      case 4:{const q32 sz=QM(p->size,(QI(1)+QM(QM(age,p->grow),QL(25,10))));static const q32 t[3]={QL(38,100),QL(9,10),QL(42,100)};drawMeshO(&M_OCTA,mC(3,mT(p->x,p->y,p->z),mRY(p->rot),mS(sz,QM(sz,QL(8,10)),sz)),DO(.tint=t));break;}
      case 6:{const q32 sz=QM(p->size,(QI(1)+age*2));static const q32 t[3]={QL(62,100),QL(52,100),QL(4,10)};drawMeshO(&M_OCTA,mC(2,mT(p->x,p->y,p->z),mS(sz,sz,sz)),DO(.tint=t));break;}
      case 7:{static const q32 t[3]={QL(85,100),QL(12,100),QL(8,100)};drawMeshO(&M_UNIT,mC(4,mT(p->x,p->y,p->z),mRY(p->rot),mRX(QM(p->rot,QL(6,10))),mS(QL(35,1000),QL(35,1000),QL(7,100))),DO(.tint=t));break;}
    }
  }
  if(peace)drawPeace();
  if(thirdPerson&&gstate!=GS_MENU&&!(peace&&mcIn))drawSoldier();
}
static void drawBlended(void){
  /* rotor blur discs + ground shadows (darken), impact rings (additive) */
  for(int i=0;i<nDrones;i++){
    const Drone*d=&drones[i];
    for(int k=0;k<nROT[d->type];k++){const q32*r=ROT[d->type][k];drawMeshO(&M_DISC,mMul(d->M,mRaw(r[3],0,0,r[0],0,QI(1),0,r[1],0,0,r[3],r[2])),DO(.blend=1,.two=1,.lit=1));}
    if(MODE!=RTM){setMat(TX_FLAT,QI(1),QI(1),QI(1),QI(1),1,1);groundDisc(d->x,d->z,QM(QL(35,100),d->cfg->scale)+(d->type==DT_HEAVY?QL(5,10):QL(2,10)),8,QL(8,100));}
  }
  for(int i=0;i<nMunis;i++){const Muni*m=&munis[i];if(!m->hasPred)continue;const q32*p=m->pred;setMat(TX_FLAT,QI(1),QI(1),QI(1),QI(1),1,1);groundDisc(p[0],p[2],QL(45,100)+QM(QL(6,10),(QI(1)-clampd(QD(p[3],QL(25,10)),0,QI(1)))),8,QL(1,10));
    const q32 er=EXP[m->kind].r,pulse=QL(55,100)+QM(QL(45,100),qsin(gameT*18));setMat(TX_FLAT,QM(QL(9,10),pulse),QM(QL(1,10),pulse),QL(6,100),QI(1),2,1);groundRing(p[0],p[2],er-QL(22,100),er,24,QL(12,100));}
  for(int i=0;i<nParts;i++){const Part*p=&parts[i];if(p->k==5){const q32 age=QI(1)-QD(p->life,p->max);setMat(TX_FLAT,QI(1),QI(1),QI(1),QI(1),1,1);const q32 r=QM(p->size,(QL(3,10)+QM(age,QL(9,10))));groundRing(p->x,p->z,QM(r,QL(7,10)),r,16,QL(1,10));}}
  if(thirdPerson&&gstate!=GS_MENU&&MODE!=RTM){setMat(TX_FLAT,QI(1),QI(1),QI(1),QI(1),1,1);groundDisc(PL.x,PL.z,QL(45,100),8,QL(6,100));}
}
/* =====================================================================
 *  LUSH renderer: untextured flat-shaded polygons at full frame rate,
 *  4x terrain detail near the camera, living water in the balka and the
 *  old craters, grass / wheat / sunflowers / ferns / reeds, round trees,
 *  a big cumulus sky and a lens flare. Same world, same rules.
 * ===================================================================== */
/* ground colour per cell type: two shades, mixed by a slow noise field */
static const q32 LTER[9][6]={{QI(84),QI(160),QI(56),QI(124),QI(180),QI(64)},{QI(224),QI(180),QI(76),QI(240),QI(208),QI(108)},{QI(92),QI(146),QI(48),QI(122),QI(164),QI(56)},{QI(124),QI(84),QI(54),QI(152),QI(106),QI(66)},{QI(192),QI(166),QI(122),QI(206),QI(180),QI(136)},
  {QI(70),QI(62),QI(56),QI(88),QI(76),QI(64)},{QI(58),QI(116),QI(46),QI(80),QI(134),QI(54)},{QI(156),QI(114),QI(70),QI(156),QI(114),QI(70)},{QI(116),QI(90),QI(64),QI(134),QI(102),QI(70)}};
static const q32 LFOG[3]={QI(198),QI(224),QI(232)},LZEN[3]={QI(40),QI(108),QI(204)};
#define RDET QI(34)
#define RWAT QI(34)
#define RSC QI(24)
static int lushReady=0;
static Static*LSTv=NULL;static int nLST=0,capLST=0;   /* lush trees, built on first use */
typedef struct{q32 x,z,r,lev;}Pond;
static Pond ponds[64];static int nPonds=0;
static int wcells[N*N];static int nWcells=0;
static q32 wv[NV*NV],wcl[N*N],lnz[N*N];
static q32 LW[27],LC[27];
static q32 ravineZ(q32 x){return QI(176)+6*qsin(x/19)+3*qsin(QD(x,QL(73,10)));}

/* water: a creek along the balka (dry where the trench crosses it) and ponds in the old craters */
static void genLushWater(void){
  nPonds=0;for(int i=0;i<NV*NV;i++)wv[i]=-QHUGE;
  q32 bot[NV],td[NV];for(int i=0;i<NV;i++)td[i]=QHUGE;
  for(int vx=0;vx<NV;vx++){const q32 z0=ravineZ(QI(vx*CELL));q32 mn=QHUGE;const int a=QT(maxd(0,qfloor((z0-QI(10))/CELL))),b=QT(mind(QI(N),qceil((z0+QI(10))/CELL)));
    for(int vz=a;vz<=b;vz++)mn=mind(mn,hgt[vz*NV+vx]);
    bot[vx]=mn;}
  for(int t=0;t<nTrenchCells;t++){const int c=trenchCells[t];const q32 x=(QI(c%N)+QL(5,10))*CELL,z=(QI(c/N)+QL(5,10))*CELL;if(qabs(z-ravineZ(x))<QI(14))for(int vx=0;vx<NV;vx++)td[vx]=mind(td[vx],qabs(QI(vx*CELL)-x));}
  for(int vx=0;vx<NV;vx++){
    q32 s=0;int k=0;for(int j=-3;j<=3;j++){const int q=vx+j;if(q>=0&&q<NV){s+=bot[q];k++;}}
    const q32 lev=s/k+QL(8,10)-QM(QL(16,10),clampd(QI(1)-(td[vx]-QI(4))/10,0,QI(1))),z0=ravineZ(QI(vx*CELL));
    for(int vz=0;vz<NV;vz++)if(qabs(QI(vz*CELL)-z0)<QI(12))wv[vz*NV+vx]=lev;
  }
  for(int i=0;i<nPreCraters;i++){
    const PreCrater*k=&preCraters[i];
    if(k->r<QL(22,10)||qabs(k->z-ravineZ(k->x))<QI(18))continue;
    int near=0;for(int t=0;t<nTrenchCells;t++){const int c=trenchCells[t];const q32 x=(QI(c%N)+QL(5,10))*CELL,z=(QI(c/N)+QL(5,10))*CELL;if(hyp2(x-k->x,z-k->z)<k->r+QI(4)){near=1;break;}}
    if(near)continue;
    const q32 rp=QM(k->r,QL(92,100));q32 rim=QHUGE,low=QHUGE;
    for(int q=0;q<24;q++){const q32 a=QM(QI(q)/24,TAU);rim=mind(rim,terrainH(k->x+QM(qcos(a),rp),k->z+QM(qsin(a),rp)));}
    for(int a=0;a<5;a++)for(int b=0;b<5;b++)low=mind(low,terrainH(k->x+QM((a-2)*rp,QL(3,10)),k->z+QM((b-2)*rp,QL(3,10))));
    const q32 lev=rim-QL(3,100);if(lev-low<QL(12,100))continue;
    if(nPonds<64)ponds[nPonds++]=(Pond){k->x,k->z,rp,lev};
  }
  for(int c=0;c<N*N;c++){
    const int cx=c%N,cz=c/N,i=cz*NV+cx;lnz[c]=vnoise(QD(QI(cx),QI(6)),QD(QI(cz),QI(6)),93,0);wcl[c]=-QHUGE;
    if(wv[i]>-QI(100000000)&&wv[i+1]>-QI(100000000)&&wv[i+NV]>-QI(100000000)&&wv[i+NV+1]>-QI(100000000))wcl[c]=((wv[i]+wv[i+1]+wv[i+NV]+wv[i+NV+1])/4);
    for(int p=0;p<nPonds;p++)if(hyp2((QI(cx)+QL(5,10))*CELL-ponds[p].x,(QI(cz)+QL(5,10))*CELL-ponds[p].z)<ponds[p].r+QL(15,10))wcl[c]=ponds[p].lev;
  }
}
/* a lumpy icosahedron: one canopy puff */
static const int ICOF[20][3]={{0,11,5},{0,5,1},{0,1,7},{0,7,10},{0,10,11},{1,5,9},{5,11,4},{11,10,2},{10,7,6},{7,1,8},{3,9,4},{3,4,2},{3,2,6},{3,6,8},{3,8,9},{4,9,5},{2,4,11},{6,2,10},{8,6,7},{9,8,1}};
static void lushBlob(MB*mb,q32 cx,q32 cy,q32 cz,q32 rx,q32 ry,q32 rz,Col3 col,int seed){
  const q32 t=(QI(1)+qsqrt(QI(5)))/2;const q32 raw[12][3]={{QI(-1),t,0},{QI(1),t,0},{QI(-1),-t,0},{QI(1),-t,0},{0,QI(-1),t},{0,QI(1),t},{0,QI(-1),-t},{0,QI(1),-t},{t,0,QI(-1)},{t,0,QI(1)},{-t,0,QI(-1)},{-t,0,QI(1)}};V3 Vs[12];
  for(int i=0;i<12;i++){const q32 l=hyp3(raw[i][0],raw[i][1],raw[i][2]),k=QL(86,100)+QM(QL(28,100),hash2(seed,i,97));Vs[i]=V(cx+QM(QM(QD(raw[i][0],l),rx),k),cy+QM(QM(QD(raw[i][1],l),ry),k),cz+QM(QM(QD(raw[i][2],l),rz),k));}
  for(int f=0;f<20;f++){const V3 a=Vs[ICOF[f][0]],b=Vs[ICOF[f][1]],c=Vs[ICOF[f][2]];const V3 n=V(a.v[0]+b.v[0]+c.v[0]-3*cx,a.v[1]+b.v[1]+c.v[1]-3*cy,a.v[2]+b.v[2]+c.v[2]-3*cz);mbTri(mb,a,b,c,TX_FLAT,col,7,0,&n,NULL);}
}
static q32 cloudN(q32 x,q32 z){return QM(vnoise(QM(x,QL(9,10)),QM(z,QL(9,10)),71,0),QL(6,10))+QM(vnoise(QM(x,QL(21,10)),QM(z,QL(21,10)),72,0),QL(28,100))+QM(vnoise(x*5,z*5,73,0),QL(12,100));}
static void genSkyLush(void){
  if(!LSKY)LSKY=malloc(sizeof(uint32_t)*LSKW*LSKH);
  const q32 sa=qatan2(LX,LZ),se=qasin(LY),sx=QM(qsin(sa),qcos(se)),sz=QM(qcos(sa),qcos(se)),sy=qsin(se),ox=QM(qsin(sa),QL(35,100)),oz=QM(qcos(sa),QL(35,100));
  static q32 R1[LSKW],R2[LSKW];
  for(int u=0;u<LSKW;u++){const q32 q=QI(u)/LSKW;R1[u]=QL(8,1000)+QM(QL(85,1000),qpow(clampd((vnoise(q*13,QL(5,10),74,13)-QL(25,100))*2,0,QI(1)),QL(15,10)))+QM(QL(15,1000),vnoise(q*47,QL(5,10),75,47));R2[u]=QL(3,1000)+QM(QL(4,100),clampd((vnoise(q*29,QL(25,10),76,29)-QL(25,100))*2,0,QI(1)))+QM(QL(7,1000),vnoise(q*89,QL(25,10),77,89));}
  for(int r=0;r<LSKH;r++){
    const q32 e=SKE1-QM((QI(r)+QL(5,10))/LSKH,(SKE1-SKE0)),t=e>0?qsqrt(mind(QI(1),QD(e,QL(125,100)))):0;
    const q32 br=lerp(LFOG[0],LZEN[0],t),bg=lerp(LFOG[1],LZEN[1],t),bb=lerp(LFOG[2],LZEN[2],t),d=e>QL(2,100)?QD(QI(1),qtan(e)):0,fd=clampd(QD((e-QL(2,100)),QL(2,10)),0,QI(1));
    for(int u=0;u<LSKW;u++){
      const q32 a=QM(QI(u)/LSKW,TAU),sn=qsin(a),cs=qcos(a);q32 cr=br,cg=bg,cb=bb;
      if(e>QL(2,100)){
        const q32 px=QM(sn,d),pz=QM(cs,d),n=cloudN(px,pz);
        if(n>QL(5,10)){
          const q32 sh=clampd(QL(6,10)+(n-cloudN(px+ox,pz+oz))*5,QL(3,10),QI(1)),k=QM(clampd(QD((n-QL(5,10)),QL(45,1000)),0,QI(1)),fd);
          cr=lerp(cr,lerp(QI(172),QI(255),sh),k);cg=lerp(cg,lerp(QI(188),QI(255),sh),k);cb=lerp(cb,lerp(QI(214),QI(252),sh),k);
        }
      }
      if(e<R1[u]&&e>-QL(1,100)){const q32 k=QL(5,10)+QM(QL(2,10),clampd(QD((R1[u]-e),QL(6,100)),0,QI(1)));cr=lerp(LFOG[0],QI(124),k);cg=lerp(LFOG[1],QI(150),k);cb=lerp(LFOG[2],QI(190),k);}
      if(e<R2[u]&&e>-QL(1,100)){cr=lerp(LFOG[0],QI(92),QL(6,10));cg=lerp(LFOG[1],QI(148),QL(6,10));cb=lerp(LFOG[2],QI(128),QL(6,10));}
      if(e>0){const q32 dot=QM(QM(sn,qcos(e)),sx)+QM(QM(cs,qcos(e)),sz)+QM(qsin(e),sy),sd=qacos(clampd(dot,QI(-1),QI(1)));
        if(sd<QL(35,1000)){cr=QI(255);cg=QI(252);cb=QI(236);}else if(sd<QL(4,10)){const q32 k=QM(QM((QI(1)-QD(sd,QL(4,10))),(QI(1)-QD(sd,QL(4,10)))),QL(6,10));cr=lerp(cr,QI(255),k);cg=lerp(cg,QI(246),k);cb=lerp(cb,QI(214),k);}}
      LSKY[r*LSKW+u]=PACK(QI(QT(cr)),QI(QT(cg)),QI(QT(cb)));
    }
  }
}
static void lushInit(void){
  if(lushReady)return;
  lushReady=1;
  lushMaps();genSkyLush();
  nLST=0;
  for(int i=0;i<nLushTrees;i++){
    const LTree*t=&lushTrees[i];MB mb;mbInit(&mb,QI(32));
#define S_(k) hash2(i,(k),98)
    mbCyl(&mb,0,0,-QL(6,10),t->y0+QM(t->ch,QL(4,10)),QM(t->tw,QL(62,100)),QM(t->tw,QL(38,100)),6,TX_BARK,W1,0);
    const Col3 base=CL(QL(19,100)+QM(QL(1,10),S_(0)),QL(5,10)+QM(QL(14,100),S_(1)),QL(18,100)+QM(QL(6,100),S_(2)));
    lushBlob(&mb,t->ox,t->y0+QM(t->ch,QL(55,100)),t->oz,QM(t->w,QL(62,100)),QM(t->ch,QL(66,100)),QM(t->w,QL(62,100)),base,i*8);
    const int nb=2+(S_(3)<QL(6,10)?1:0);
    for(int k=0;k<nb;k++){
      const q32 a=QM(S_(4+k),TAU),dd=QM(t->w,(QL(28,100)+QM(QL(12,100),S_(8+k)))),sc=QL(48,100)+QM(QL(2,10),S_(12+k)),yy=t->y0+QM(t->ch,(QL(25,100)+QM(QL(65,100),S_(16+k))));
      lushBlob(&mb,t->ox+QM(qsin(a),dd),yy,t->oz+QM(qcos(a),dd),QM(QM(t->w,QL(68,100)),sc),QM(QM(t->ch,QL(66,100)),sc),QM(QM(t->w,QL(68,100)),sc),CL(QM(base.r,(QL(9,10)+QM(QL(25,100),S_(20+k)))),QM(base.g,(QL(92,100)+QM(QL(2,10),S_(24+k)))),base.b),i*8+1+k);
    }
#undef S_
    addStaticTo(&mb,mC(2,mT(t->x,t->g,t->z),mRY(t->yaw)),&LSTv,&nLST,&capLST);
  }
}
/* small bumps that only exist inside cells, faded out before the coarse ring */
static q32 lushBump(q32 x,q32 z){return QM((vnoise(QM(x,QL(83,100)),QM(z,QL(83,100)),94,0)-QL(5,10)),QL(26,100))+QM((hash2(QT(jsround(x*2)),QT(jsround(z*2)),95)-QL(5,10)),QL(8,100));}
/* ground face colour: riverbed under water, darker wet band at the waterline */
static q32 WL=-QHUGE;
static void groundCol(q32 r,q32 g,q32 b,q32 k,q32 y,q32 L){
  if(WL>-QI(100000000)){const q32 dy=WL-y;if(dy>QL(2,100)){const q32 m=clampd(QD(dy,QL(3,10)),0,QI(1)),dk=QI(1)-QM(QL(3,10),clampd(QD(dy,QL(12,10)),0,QI(1)));r=QM(lerp(r,QI(128),m),dk);g=QM(lerp(g,QI(112),m),dk);b=QM(lerp(b,QI(78),m),dk);}else if(dy>-QL(25,100)){r=QM(r,QL(84,100));g=QM(g,QL(86,100));b=QM(b,QL(84,100));}}
  setLush(QM(r,k),QM(g,k),QM(b,k),L);
}
static void lushTri(int a,int b,int c,q32 r,q32 g,q32 bl,q32 k){
  groundCol(r,g,bl,k,(LW[a+1]+LW[b+1]+LW[c+1])/3,triLight(LW[a],LW[a+1],LW[a+2],LW[b],LW[b+1],LW[b+2],LW[c],LW[c+1],LW[c+2]));
  cvSet(0,LC[a],LC[a+1],LC[a+2],LW[a]*32,LW[a+2]*32);cvSet(5,LC[b],LC[b+1],LC[b+2],LW[b]*32,LW[b+2]*32);cvSet(10,LC[c],LC[c+1],LC[c+2],LW[c]*32,LW[c+2]*32);tri3(0);
}
/* one ground cell as 2x2 sub-quads (8 faces instead of 2) */
static void terrCellDet(int cx,int cz,int ty,q32 r,q32 g,q32 b){
  const q32 X0=QI(cx*CELL),Z0=QI(cz*CELL);
  for(int j=0;j<3;j++)for(int i=0;i<3;i++){
    const q32 x=X0+QI(i),z=Z0+QI(j);const int o=(j*3+i)*3;q32 y;
    if(!(i&1)&&!(j&1))y=hgt[(cz+(j>>1))*NV+cx+(i>>1)];
    else{
      q32 f=0;
      const int nx=i==1?cx:i==0?cx-1:cx+1,nzc=j==1?cz:j==0?cz-1:cz+1;
      if(!(i==1&&j==1)&&nx>=0&&nzc>=0&&nx<N&&nzc<N&&ctype[nzc*N+nx]==T_TRENCH)f=0;
      else{const q32 dx=x-CX,dz=z-CZ;f=clampd((RDET-QI(3)-qsqrt(QM(dx,dx)+QM(dz,dz)))/5,0,QI(1));}
      y=terrainH(x,z)+(f>0?QM(lushBump(x,z),f):0);
    }
    LW[o]=x;LW[o+1]=y;LW[o+2]=z;
    const q32 dx=x-CX,dy=y-CY,dz=z-CZ;LC[o]=QM(dx,M00)+QM(dz,M02);LC[o+1]=QM(dx,M10)+QM(dy,M11)+QM(dz,M12);LC[o+2]=QM(dx,M20)+QM(dy,M21)+QM(dz,M22);
  }
  for(int j=0;j<2;j++)for(int i=0;i<2;i++){
    const int a=(j*3+i)*3,bq=a+3,c=a+9,d=a+12,sx=cx*2+i,sz=cz*2+j;
    q32 k=QI(1);if(ty==T_PLOW&&(sz&1))k=QL(86,100);else if(ty==T_WHEAT&&(sx&1))k=QL(93,100);
    if(((sx+sz)&1)==0){lushTri(a,d,bq,r,g,b,QM(k,(QL(95,100)+QM(QL(1,10),hash2(sx,sz,97)))));lushTri(a,c,d,r,g,b,QM(k,(QL(95,100)+QM(QL(1,10),hash2(sx,sz,98)))));}
    else{lushTri(a,c,bq,r,g,b,QM(k,(QL(95,100)+QM(QL(1,10),hash2(sx,sz,97)))));lushTri(bq,c,d,r,g,b,QM(k,(QL(95,100)+QM(QL(1,10),hash2(sx,sz,98)))));}
  }
}
/* ground faces: their own class and map per cell type (grassy kinds get fuzzy horizons in the splat pass) */
static void lushGround(int ty){
  lFc=(ty==T_GRASS||ty==T_WHEAT||ty==T_SUN||ty==T_FOREST)?LC_GRASS:LC_GROUND;
  lFd=ty==T_WHEAT?LD_WHEAT:(ty==T_GRASS||ty==T_SUN||ty==T_FOREST)?LD_GRASS:LD_SOIL;
}
static void drawTerrainLush(void){
  nWcells=0;
  const int RC=QT(qceil(FAR/CELL))+1,pcx=QT(qfloor(CX/CELL)),pcz=QT(qfloor(CZ/CELL));
  const int cx0=pcx-RC<0?0:pcx-RC,cx1=pcx+RC>N-1?N-1:pcx+RC,cz0=pcz-RC<0?0:pcz-RC,cz1=pcz+RC>N-1?N-1:pcz+RC;
  if(cx0>cx1||cz0>cz1)return;
  for(int vz=cz0;vz<=cz1+1;vz++)for(int vx=cx0;vx<=cx1+1;vx++){const int i=vz*NV+vx;const q32 dx=QI(vx*CELL)-CX,dy=hgt[i]-CY,dz=QI(vz*CELL)-CZ;TVX[i]=QM(dx,M00)+QM(dz,M02);TVY[i]=QM(dx,M10)+QM(dy,M11)+QM(dz,M12);TVZ[i]=QM(dx,M20)+QM(dy,M21)+QM(dz,M22);}
  const q32 far2=QM((FAR+CELL*QL(15,10)),(FAR+CELL*QL(15,10))),det2=QM(RDET,RDET);
  for(int cz=cz0;cz<=cz1;cz++){
    const q32 ddz=(QI(cz)+QL(5,10))*CELL-CZ;
    for(int cx=cx0;cx<=cx1;cx++){
      const q32 ddx=(QI(cx)+QL(5,10))*CELL-CX,d2=QM(ddx,ddx)+QM(ddz,ddz);if(d2>far2)continue;
      const int i00=cz*NV+cx,i10=i00+1,i01=i00+NV,i11=i01+1;
      const q32 x00=TVX[i00],x10=TVX[i10],x01=TVX[i01],x11=TVX[i11],z00=TVZ[i00],z10=TVZ[i10],z01=TVZ[i01],z11=TVZ[i11];
      if(x00>QM(z00,KX)&&x10>QM(z10,KX)&&x01>QM(z01,KX)&&x11>QM(z11,KX))continue;
      if(-x00>QM(z00,KX)&&-x10>QM(z10,KX)&&-x01>QM(z01,KX)&&-x11>QM(z11,KX))continue;
      const int c=cz*N+cx,ty=ctype[c];
      if(ty==T_TRENCH){lFc=0;drawTrenchCell(cx,cz);continue;}
      if(wv[i00]>-QI(100000000)&&wv[i10]>-QI(100000000)&&wv[i01]>-QI(100000000)&&wv[i11]>-QI(100000000)&&mind(mind(hgt[i00],hgt[i10]),mind(hgt[i01],hgt[i11]))<maxd(maxd(wv[i00],wv[i10]),maxd(wv[i01],wv[i11])))wcells[nWcells++]=c;
      if(z00<NEAR&&z10<NEAR&&z01<NEAR&&z11<NEAR)continue;
      const q32*L=LTER[ty],q=lnz[c],tn=ctint[c];q32 r=QM((L[0]+QM((L[3]-L[0]),q)),tn),g=QM((L[1]+QM((L[4]-L[1]),q)),tn),b=QM((L[2]+QM((L[5]-L[2]),q)),tn);
      if(ty==T_SUN){const q32 k=QM(QL(6,10),clampd((qsqrt(d2)-RSC+QI(4))/12,0,QI(1)));r=lerp(r,QI(214),k);g=lerp(g,QI(182),k);b=lerp(b,QI(52),k);}
      WL=wcl[c];lushGround(ty);
      if(d2<det2){terrCellDet(cx,cz,ty,r,g,b);continue;}
      const q32 h00=hgt[i00],h10=hgt[i10],h01=hgt[i01],h11=hgt[i11],X0=QI(cx*CELL),X1=X0+QI(CELL),Z0=QI(cz*CELL),Z1=Z0+QI(CELL);
      const q32 y00=TVY[i00],y10=TVY[i10],y01=TVY[i01],y11=TVY[i11],j=QL(96,100)+QM(QL(8,100),hash2(cx,cz,96));
      const q32 U0=X0*32,U1=X1*32,V0=Z0*32,V1=Z1*32;
      if(((cx+cz)&1)==0){
        groundCol(r,g,b,j,(h00+h11+h10)/3,triLight(X0,h00,Z0,X1,h11,Z1,X1,h10,Z0));cvSet(0,x00,y00,z00,U0,V0);cvSet(5,x11,y11,z11,U1,V1);cvSet(10,x10,y10,z10,U1,V0);tri3(0);
        groundCol(r,g,b,j,(h00+h01+h11)/3,triLight(X0,h00,Z0,X0,h01,Z1,X1,h11,Z1));cvSet(0,x00,y00,z00,U0,V0);cvSet(5,x01,y01,z01,U0,V1);cvSet(10,x11,y11,z11,U1,V1);tri3(0);
      }else{
        groundCol(r,g,b,j,(h00+h01+h10)/3,triLight(X0,h00,Z0,X0,h01,Z1,X1,h10,Z0));cvSet(0,x00,y00,z00,U0,V0);cvSet(5,x01,y01,z01,U0,V1);cvSet(10,x10,y10,z10,U1,V0);tri3(0);
        groundCol(r,g,b,j,(h10+h01+h11)/3,triLight(X1,h10,Z0,X0,h01,Z1,X1,h11,Z1));cvSet(0,x10,y10,z10,U1,V0);cvSet(5,x01,y01,z01,U0,V1);cvSet(10,x11,y11,z11,U1,V1);tri3(0);
      }
    }
  }
  lFc=0;
}
/* ---- scenery ---- */
static void vtri(q32 ax,q32 ay,q32 az,q32 bx,q32 by,q32 bz,q32 cx,q32 cy,q32 cz){MTWO=1;gtri(ax,ay,az,bx,by,bz,cx,cy,cz);}
static void hexFan(q32 x,q32 y,q32 z,q32 ux,q32 uy,q32 uz,q32 vx,q32 vy,q32 vz,q32 R){
  q32 px=x+QM(ux,R),py=y+QM(uy,R),pz=z+QM(uz,R);
  for(int k=1;k<=6;k++){const q32 a=k*TAU/6,c=QM(qcos(a),R),s=QM(qsin(a),R),nx=x+QM(ux,c)+QM(vx,s),ny=y+QM(uy,c)+QM(vy,s),nzz=z+QM(uz,c)+QM(vz,s);vtri(x,y,z,px,py,pz,nx,ny,nzz);px=nx;py=ny;pz=nzz;}
}
static const q32 FLOWERS[5][3]={{QI(236),QI(62),QI(52)},{QI(246),QI(244),QI(232)},{QI(96),QI(124),QI(236)},{QI(250),QI(212),QI(62)},{QI(176),QI(96),QI(206)}};
static void reed(q32 x,q32 y,q32 z,q32 h,q32 q,q32 rx,q32 rz){
  const q32 a=QM(q,TAU),sa=QM(qsin(a),QL(5,100)),ca=QM(qcos(a),QL(5,100)),lx=QM(qsin(a*3),QL(12,100)),lz=QM(qcos(a*3),QL(12,100));
  setLush(QI(92),QI(144),QI(58),QL(95,100));vtri(x-ca,y-QL(1,10),z+sa,x+ca,y-QL(1,10),z-sa,x+lx,y+h,z+lz);vtri(x-sa,y-QL(1,10),z-ca,x+sa,y-QL(1,10),z+ca,x-QM(lx,QL(6,10)),y+QM(h,QL(8,10)),z-QM(lz,QL(6,10)));
  if(q<QL(6,10)){const q32 tx=x+QM(lx,QL(8,10)),tz=z+QM(lz,QL(8,10)),ty=y+QM(h,QL(8,10));setLush(QI(112),QI(72),QI(42),QL(95,100));
    vtri(tx-QM(rx,QL(4,100)),ty,tz-QM(rz,QL(4,100)),tx+QM(rx,QL(4,100)),ty,tz+QM(rz,QL(4,100)),tx+QM(rx,QL(4,100)),ty+QL(2,10),tz+QM(rz,QL(4,100)));vtri(tx-QM(rx,QL(4,100)),ty,tz-QM(rz,QL(4,100)),tx+QM(rx,QL(4,100)),ty+QL(2,10),tz+QM(rz,QL(4,100)),tx-QM(rx,QL(4,100)),ty+QL(2,10),tz-QM(rz,QL(4,100)));}
}
static void drawScenery(void){
  const int R=QT(qceil(RSC/CELL)),pcx=QT(qfloor(CX/CELL)),pcz=QT(qfloor(CZ/CELL));const q32 rx=M00,rz=M02;
  const q32 sfl=hyp2(LX,LZ),sfx=QD(LX,sfl),sfz=QD(LZ,sfl);
  for(int cz=pcz-R<0?0:pcz-R;cz<=(pcz+R>N-1?N-1:pcz+R);cz++)for(int cx=pcx-R<0?0:pcx-R;cx<=(pcx+R>N-1?N-1:pcx+R);cx++){
    const q32 X0=QI(cx*CELL),Z0=QI(cz*CELL),ddx=X0+QI(1)-CX,ddz=Z0+QI(1)-CZ,d=qsqrt(QM(ddx,ddx)+QM(ddz,ddz));if(d>RSC)continue;
    const int c=cz*N+cx,ty=ctype[c],i00=cz*NV+cx;const q32 wl=wcl[c],dry=wl+QL(2,10);
    if(wl<-QI(100000000)&&ty!=T_GRASS&&ty!=T_WHEAT&&ty!=T_SUN&&ty!=T_FOREST)continue;
    if(ty==T_TRENCH)continue;
    if(peace&&muOn&&X0+QI(CELL)>MUX0-QL(6,10)&&X0<MUX1+QL(6,10)&&Z0+QI(CELL)>MUZ0-QL(6,10)&&Z0<MUZ1+QL(6,10))continue;   /* under the museum floor */
    /* cull against the view frustum */
    const q32 cyy=hgt[i00]+QL(8,10)-CY,vx=QM(ddx,M00)+QM(ddz,M02),vy=QM(ddx,M10)+QM(cyy,M11)+QM(ddz,M12),vz=QM(ddx,M20)+QM(cyy,M21)+QM(ddz,M22),rad=QL(26,10);
    if(vz<-rad||vx-QM(vz,KX)>QM(rad,KXN)||-vx-QM(vz,KX)>QM(rad,KXN)||vy-QM(vz,KY)>QM(rad,KYN)||-vy-QM(vz,KY)>QM(rad,KYN))continue;
    const q32 fade=clampd((RSC-d)/5,0,QI(1));lShade=lcAt(X0+QI(1),Z0+QI(1));
#define HS(k) hash2(cx,cz,200+(k))
    if(wl>-QI(100000000))for(int k=0;k<6;k++){const q32 x=X0+QL(2,10)+QM(QL(16,10),HS(k+60)),z=Z0+QL(2,10)+QM(QL(16,10),HS(k+70)),y=terrainH(x,z);if(y<wl-QL(12,100)||y>wl+QL(3,10))continue;reed(x,y,z,QM((QI(1)+QM(QL(5,10),HS(k+80))),fade),HS(k+90),rx,rz);}
    if(ty==T_GRASS){
      for(int k=0;k<4;k++){
        const q32 x=X0+QL(2,10)+QM(QL(16,10),HS(k)),z=Z0+QL(2,10)+QM(QL(16,10),HS(k+10)),y=terrainH(x,z)-QL(4,100);if(y<dry)continue;const q32 h=QM((QL(26,100)+QM(QL(24,100),HS(k+20))),fade),a0=QM(HS(k+30),TAU),j=QL(88,100)+QM(QL(24,100),HS(k+40));
        setLush(104*j,184*j,62*j,QL(98,100));
        for(int b=0;b<3;b++){const q32 a=a0+b*QL(209,100),sa=qsin(a),ca=qcos(a);vtri(x-QM(ca,QL(7,100)),y,z+QM(sa,QL(7,100)),x+QM(ca,QL(7,100)),y,z-QM(sa,QL(7,100)),x+QM(sa,QL(2,10)),y+h,z+QM(ca,QL(2,10)));}
      }
      for(int k=0;k<2;k++){
        if(HS(k+50)>QL(42,100))continue;
        const q32 x=X0+QL(2,10)+QM(QL(16,10),HS(k+52)),z=Z0+QL(2,10)+QM(QL(16,10),HS(k+54)),y=terrainH(x,z)-QL(3,100);if(y<dry)continue;const q32 h=QM((QL(3,10)+QM(QL(12,100),HS(k+56))),fade),s=QM(QL(75,1000),fade);const q32*F=FLOWERS[QT(qfloor(HS(k+58)*5))];
        setLush(QI(70),QI(140),QI(50),QL(95,100));vtri(x-QM(rx,QL(15,1000)),y,z-QM(rz,QL(15,1000)),x+QM(rx,QL(15,1000)),y,z+QM(rz,QL(15,1000)),x,y+h,z);
        setLush(F[0],F[1],F[2],QI(1));vtri(x-QM(rx,s),y+h,z-QM(rz,s),x,y+h-s,z,x+QM(rx,s),y+h,z+QM(rz,s));vtri(x-QM(rx,s),y+h,z-QM(rz,s),x+QM(rx,s),y+h,z+QM(rz,s),x,y+h+s,z);
      }
    }else if(ty==T_WHEAT){
      for(int k=0;k<8;k++){
        const q32 x=X0+QL(15,100)+QM(QL(17,10),HS(k)),z=Z0+QL(15,100)+QM(QL(17,10),HS(k+10)),y=terrainH(x,z)-QL(5,100);if(y<dry)continue;const q32 h=QM((QL(68,100)+QM(QL(3,10),HS(k+20))),fade),a0=QM(HS(k+30),TAU),j=QL(88,100)+QM(QL(22,100),HS(k+40));
        setLush(238*j,194*j,84*j,QI(1));
        for(int b=0;b<3;b++){const q32 a=a0+b*QL(209,100),sa=qsin(a),ca=qcos(a);vtri(x-QM(ca,QL(5,100)),y,z+QM(sa,QL(5,100)),x+QM(ca,QL(5,100)),y,z-QM(sa,QL(5,100)),x+QM(sa,QL(13,100)),y+h,z+QM(ca,QL(13,100)));}
      }
    }else if(ty==T_SUN){
      for(int k=0;k<2;k++){
        const q32 x=X0+QL(4,10)+QM(QL(12,10),HS(k)),z=Z0+QL(4,10)+QM(QL(12,10),HS(k+10)),y=terrainH(x,z)-QL(5,100);if(y<dry)continue;const q32 h=QM((QL(145,100)+QM(QL(35,100),HS(k+20))),fade),R0=QM((QL(14,100)+QM(QL(5,100),HS(k+30))),fade);
        setLush(QI(70),QI(132),QI(44),QL(95,100));vtri(x-QM(rx,QL(35,1000)),y,z-QM(rz,QL(35,1000)),x+QM(rx,QL(35,1000)),y,z+QM(rz,QL(35,1000)),x,y+h,z);
        const q32 lh=y+QM(h,QL(45,100));vtri(x,lh,z,x+QM(rz,QL(28,100)),lh+QL(12,100),z-QM(rx,QL(28,100)),x+QM(rx,QL(1,10)),lh+QL(18,100),z+QM(rz,QL(1,10)));vtri(x,lh+QL(2,10),z,x-QM(rz,QL(26,100)),lh+QL(34,100),z+QM(rx,QL(26,100)),x-QM(rx,QL(1,10)),lh+QL(36,100),z-QM(rz,QL(1,10)));
        const q32 hx=x+QM(sfx,QL(6,100)),hy=y+h,hz=z+QM(sfz,QL(6,100));const int front=QM((hx-CX),sfx)+QM((hz-CZ),sfz)<0;
        /* head faces the sun, tipped down a little */
        const q32 ux=-sfz,uz=sfx,vx2=QM(-sfx,QL(25,100)),vy2=QL(97,100),vz2=QM(-sfz,QL(25,100));
        if(front){setLush(QI(250),QI(198),QI(40),QL(102,100));hexFan(hx,hy,hz,ux,0,uz,vx2,vy2,vz2,R0);setLush(QI(108),QI(64),QI(30),QL(95,100));hexFan(hx+QM(sfx,QL(3,100)),hy+QL(8,1000),hz+QM(sfz,QL(3,100)),ux,0,uz,vx2,vy2,vz2,QM(R0,QL(48,100)));}
        else{setLush(QI(84),QI(128),QI(46),QL(85,100));hexFan(hx,hy,hz,ux,0,uz,vx2,vy2,vz2,QM(R0,QL(85,100)));}
      }
    }else if(ty==T_FOREST){
      for(int k=0;k<2;k++){
        const q32 x=X0+QL(3,10)+QM(QL(14,10),HS(k)),z=Z0+QL(3,10)+QM(QL(14,10),HS(k+10)),y=terrainH(x,z)-QL(2,100);if(y<dry)continue;const q32 s=QM((QL(55,100)+QM(QL(3,10),HS(k+20))),fade),a0=QM(HS(k+30),TAU),j=QL(85,100)+QM(QL(3,10),HS(k+40));
        setLush(56*j,134*j,50*j,QL(9,10));
        for(int f=0;f<5;f++){const q32 a=a0+f*QL(12566,10000),sa=qsin(a),ca=qcos(a);vtri(x,y+QL(4,100),z,x+QM(sa,s)+QM(QM(ca,QL(14,100)),s),y+QM(QL(36,100),s),z+QM(ca,s)-QM(QM(sa,QL(14,100)),s),x+QM(QM(sa,s),QL(115,100)),y+QM(QL(12,100),s),z+QM(QM(ca,s),QL(115,100)));}
      }
    }
#undef HS
  }
  lShade=256;
}
/* ---- water ---- */
static q32 waveY(q32 x,q32 z){return QM(qsin(QM(x,QL(17,10))+QM(lushT,QL(19,10))),QL(5,10))+QM(qsin(QM(z,QL(23,10))-QM(lushT,QL(15,10))+QM(x,QL(6,10))),QL(35,100))+QM(qsin(QM((x-z),QL(31,10))+QM(lushT,QL(27,10))),QL(15,100));}
static q32 waveAmp(q32 x,q32 z){const q32 dx=x-CX,dz=z-CZ;return QM(QL(1,10),clampd((RWAT-QI(3)-qsqrt(QM(dx,dx)+QM(dz,dz)))/5,0,QI(1)));}
static void waterTri(q32 ax,q32 ay,q32 az,q32 bx,q32 by,q32 bz,q32 cx,q32 cy,q32 cz,q32 lev){
  const q32 ux=bx-ax,uy=by-ay,uz=bz-az,vx=cx-ax,vy=cy-ay,vz=cz-az;
  q32 nx=QM(uy,vz)-QM(uz,vy),ny=QM(uz,vx)-QM(ux,vz),nzz=QM(ux,vy)-QM(uy,vx);q32 nl=hyp3(nx,ny,nzz);if(nl==0)nl=QI(1);nx=QD(nx,nl);ny=QD(ny,nl);nzz=QD(nzz,nl);
  const q32 mx=(ax+bx+cx)/3,my=(ay+by+cy)/3,mz=(az+bz+cz)/3;
  q32 ex=mx-CX,ey=my-CY,ez=mz-CZ;q32 el=hyp3(ex,ey,ez);if(el==0)el=QI(1);ex=QD(ex,el);ey=QD(ey,el);ez=QD(ez,el);
  const q32 dn=QM(ex,nx)+QM(ey,ny)+QM(ez,nzz);if(dn>=0)return;
  if(MODE==RTM){const q32 mx2=(ax+bx+cx)/3,mz2=(az+bz+cz)/3,dep=lev-terrainH(mx2,mz2),dk=clampd(QD(dep,QL(11,10)),0,QI(1));
    q32 r=lerp(QI(44),QI(16),dk),g=lerp(QI(150),QI(80),dk),b=lerp(QI(156),QI(120),dk),a=clampd(QL(5,10)+QM(dep,QL(4,10)),QL(5,10),QL(86,100));
    if(dep<QL(12,100)){const q32 k=QM((QI(1)-QD(maxd(0,dep),QL(12,100))),(QL(65,100)+QM(QL(35,100),qsin(lushT*3+QM(mx2,QL(23,10))+QM(mz2,QL(17,10))))));r=lerp(r,QI(240),QM(k,QL(8,10)));g=lerp(g,QI(250),QM(k,QL(8,10)));b=lerp(b,QI(250),QM(k,QL(8,10)));a=maxd(a,QM(QL(85,100),k));}
    MCR=r;MCG=g;MCB=b;MA=a;MBL=3;MTWO=0;camXf(ax,ay,az,0);camXf(bx,by,bz,5);camXf(cx,cy,cz,10);CV[3]=CV[4]=CV[8]=CV[9]=CV[13]=CV[14]=0;tri3(0);return;}
  const q32 ry=ey-QM(2*dn,ny),sp=QM((ex-QM(2*dn,nx)),LX)+QM(ry,LY)+QM((ez-QM(2*dn,nzz)),LZ),fr=QL(1,10)+QM(QL(9,10),qpow(QI(1)+dn,QI(4)));
  const q32 t=ry>0?qsqrt(mind(QI(1),QD(qasin(mind(QI(1),ry)),QL(125,100)))):0;
  const q32 sr=lerp(LFOG[0],LZEN[0],t),sg=lerp(LFOG[1],LZEN[1],t),sb=lerp(LFOG[2],LZEN[2],t);
  const q32 dep=lev-terrainH(mx,mz),dk=clampd(QD(dep,QL(11,10)),0,QI(1));
  q32 r=lerp(QI(44),QI(16),dk),g=lerp(QI(162),QI(86),dk),b=lerp(QI(164),QI(126),dk);
  r=lerp(r,sr,fr);g=lerp(g,sg,fr);b=lerp(b,sb,fr);
  const q32 dif=QL(84,100)+QM(QL(3,10),maxd(0,QM(nx,LX)+QM(ny,LY)+QM(nzz,LZ)));r=QM(r,dif);g=QM(g,dif);b=QM(b,dif);
  q32 a=clampd(QL(48,100)+QM(dep,QL(45,100)),QL(48,100),QL(88,100));
  const q32 spec=sp>0?QM(qpow(sp,QI(10)),QL(5,10))+QM(qpow(sp,QI(60)),QL(14,10)):0;
  if(spec>QL(1,100)){r+=spec*255;g+=spec*250;b+=spec*230;a=maxd(a,mind(QI(1),spec));}
  if(dep<QL(12,100)){const q32 k=QM((QI(1)-QD(maxd(0,dep),QL(12,100))),(QL(65,100)+QM(QL(35,100),qsin(lushT*3+QM(mx,QL(23,10))+QM(mz,QL(17,10))))));r=lerp(r,QI(240),QM(k,QL(8,10)));g=lerp(g,QI(250),QM(k,QL(8,10)));b=lerp(b,QI(250),QM(k,QL(8,10)));a=maxd(a,QM(QL(85,100),k));}
  MCR=r>QI(255)?QI(255):r;MCG=g>QI(255)?QI(255):g;MCB=b>QI(255)?QI(255):b;MA=a;MBL=3;MTWO=0;
  camXf(ax,ay,az,0);camXf(bx,by,bz,5);camXf(cx,cy,cz,10);CV[3]=CV[4]=CV[8]=CV[9]=CV[13]=CV[14]=0;tri3(0);
}
static void lilyPad(q32 x,q32 lev,q32 z,q32 R,q32 q){
  const q32 am=waveAmp(x,z),y=lev+(am>0?QM(waveY(x,z),am):0)+QL(2,100),a0=QM(q,TAU);
  setLush(QI(66),QI(150),QI(58),QL(102,100));MTWO=1;
  q32 px=x+QM(qcos(a0+QL(5,10)),R),pz=z+QM(qsin(a0+QL(5,10)),R);
  for(int k=1;k<=6;k++){const q32 a=a0+QL(5,10)+k*(TAU-QL(5,10))/6,nx=x+QM(qcos(a),R),nzz=z+QM(qsin(a),R);gtri(x,y,z,px,y,pz,nx,y,nzz);px=nx;pz=nzz;}
  if(q<QL(35,100)){setLush(QI(250),QI(190),QI(214),QL(105,100));const q32 s=QL(7,100),ty=y+QL(7,100);vtri(x-QM(M00,s),y,z-QM(M02,s),x+QM(M00,s),y,z+QM(M02,s),x,ty,z);}
}
static void pondPt(const Pond*p,q32 r,q32 a,q32*o){const q32 x=p->x+QM(qcos(a),r),z=p->z+QM(qsin(a),r),am=waveAmp(x,z);o[0]=x;o[1]=p->lev+(am>0?QM(waveY(x,z),am):0);o[2]=z;}
static void drawWater(void){
  q32 WX[9],WY[9],WZ[9];
  for(int w=0;w<nWcells;w++){
    const int c=wcells[w],cx=c%N,cz=c/N,i00=cz*NV+cx;const q32 X0=QI(cx*CELL),Z0=QI(cz*CELL),l00=wv[i00],l10=wv[i00+1],l01=wv[i00+NV],l11=wv[i00+NV+1],lev=(l00+l10+l01+l11)/4;
    const q32 dx=X0+QI(1)-CX,dz=Z0+QI(1)-CZ;
    if(QM(dx,dx)+QM(dz,dz)<QM(RWAT,RWAT)){
      for(int j=0;j<3;j++)for(int i=0;i<3;i++){const int o=j*3+i;const q32 x=X0+QI(i),z=Z0+QI(j),fx=QD(QI(i),QI(2)),fz=QD(QI(j),QI(2)),l=lerp(lerp(l00,l10,fx),lerp(l01,l11,fx),fz),am=waveAmp(x,z);WX[o]=x;WZ[o]=z;WY[o]=l+(am>0?QM(waveY(x,z),am):0);}
      for(int j=0;j<2;j++)for(int i=0;i<2;i++){const int a=j*3+i,b=a+1,cc=a+3,d=a+4;
        if(((cx*2+i+cz*2+j)&1)==0){waterTri(WX[a],WY[a],WZ[a],WX[d],WY[d],WZ[d],WX[b],WY[b],WZ[b],lev);waterTri(WX[a],WY[a],WZ[a],WX[cc],WY[cc],WZ[cc],WX[d],WY[d],WZ[d],lev);}
        else{waterTri(WX[a],WY[a],WZ[a],WX[cc],WY[cc],WZ[cc],WX[b],WY[b],WZ[b],lev);waterTri(WX[b],WY[b],WZ[b],WX[cc],WY[cc],WZ[cc],WX[d],WY[d],WZ[d],lev);}}
    }else{
      const q32 X1=X0+QI(CELL),Z1=Z0+QI(CELL);
      waterTri(X0,l00,Z0,X1,l11,Z1,X1,l10,Z0,lev);waterTri(X0,l00,Z0,X0,l01,Z1,X1,l11,Z1,lev);
    }
    if(QM(dx,dx)+QM(dz,dz)<QM(RSC,RSC)&&hash2(cx,cz,220)<QL(3,10)){const q32 x=X0+QL(4,10)+QM(QL(12,10),hash2(cx,cz,221)),z=Z0+QL(4,10)+QM(QL(12,10),hash2(cx,cz,222));if(lev-terrainH(x,z)>QL(25,100))lilyPad(x,lev,z,QL(2,10)+QM(QL(12,100),hash2(cx,cz,223)),hash2(cx,cz,224));}
  }
  for(int pi=0;pi<nPonds;pi++){
    const Pond*p=&ponds[pi];const q32 dx=p->x-CX,dz=p->z-CZ,d=qsqrt(QM(dx,dx)+QM(dz,dz));if(d>FAR+p->r)continue;
    const q32 vx=QM(dx,M00)+QM(dz,M02),vy=QM(dx,M10)+QM((p->lev-CY),M11)+QM(dz,M12),vz=QM(dx,M20)+QM((p->lev-CY),M21)+QM(dz,M22),rad=p->r+QL(5,10);
    if(vz<-rad||vx-QM(vz,KX)>QM(rad,KXN)||-vx-QM(vz,KX)>QM(rad,KXN)||vy-QM(vz,KY)>QM(rad,KYN)||-vy-QM(vz,KY)>QM(rad,KYN))continue;
    const int S=d<RWAT?14:8,ring=d<RWAT?3:1;
    for(int q=0;q<ring;q++){
      const q32 r0=p->r*q/ring,r1=p->r*(q+1)/ring;
      for(int s=0;s<S;s++){
        const q32 a0=QM(QI(s)/S,TAU),a1=QM(QI((s+1))/S,TAU);q32 A[3],B[3],C[3],D[3];
        pondPt(p,r0,a0,A);pondPt(p,r1,a0,B);pondPt(p,r1,a1,C);pondPt(p,r0,a1,D);
        if(q==0)waterTri(A[0],A[1],A[2],C[0],C[1],C[2],B[0],B[1],B[2],p->lev);
        else{waterTri(A[0],A[1],A[2],C[0],C[1],C[2],B[0],B[1],B[2],p->lev);waterTri(A[0],A[1],A[2],D[0],D[1],D[2],C[0],C[1],C[2],p->lev);}
      }
    }
    if(d<RSC+p->r)for(int k=0;k<5;k++){const q32 a=QM(hash2(QT((p->x*8)),k,230),TAU),rr2=QM(QM(p->r,QL(6,10)),hash2(QT((p->z*8)),k,231)),x=p->x+QM(qcos(a),rr2),z=p->z+QM(qsin(a),rr2);
      if(p->lev-terrainH(x,z)>QL(25,100))lilyPad(x,p->lev,z,QL(2,10)+QM(QL(12,100),hash2(k,QT((p->x*8)),232)),hash2(k,QT((p->z*8)),233));}
  }
}
static q32 waterLevelAt(q32 x,q32 z){
  for(int i=0;i<nPonds;i++)if(hyp2(x-ponds[i].x,z-ponds[i].z)<ponds[i].r)return ponds[i].lev;
  const int cx=QT(qfloor(x/CELL)),cz=QT(qfloor(z/CELL));if(cx<0||cz<0||cx>=N||cz>=N)return -QHUGE;
  const int i=cz*NV+cx;if(wv[i]<-QI(100000000)||wv[i+1]<-QI(100000000)||wv[i+NV]<-QI(100000000)||wv[i+NV+1]<-QI(100000000)||ctype[cz*N+cx]==T_TRENCH)return -QHUGE;
  const q32 fx=x/CELL-QI(cx),fz=z/CELL-QI(cz);return lerp(lerp(wv[i],wv[i+1],fx),lerp(wv[i+NV],wv[i+NV+1],fx),fz);
}
static void lushUnderwater(void){
  if(CY>=waterLevelAt(CX,CZ)+QL(6,100))return;
  for(int i=0;i<W*H;i++){const uint32_t p=pix[i];pix[i]=PACK(((p>>16)&255)*QL(35,100)+QI(10),((p>>8)&255)*QL(45,100)+QI(58),(p&255)*QL(5,10)+QI(70));}
}
/* ---- LUSH splat pass: soft gaussian dabs that break up polygon outlines ----
 * Fur, wool, leaves and grassy horizons are found by their class; where such a pixel sits on an
 * outline (a neighbour much farther away), it throws a short strand of 2x2-weighted dabs outward over
 * the background, length set in metres so it scales with distance, wobble from the surface's strand id.
 * Fur and wool are also softened across their facets and get a sky-lit rim. Reads a copy of the frame. */
static inline uint32_t lBlend(uint32_t p,uint32_t c,int a){
  const int r=(int)((p>>16)&255),g=(int)((p>>8)&255),b=(int)(p&255);
  return (uint32_t)(r+((((int)((c>>16)&255)-r)*a)>>8))<<16|(uint32_t)(g+((((int)((c>>8)&255)-g)*a)>>8))<<8|(uint32_t)(b+((((int)(c&255)-b)*a)>>8));
}
static inline uint32_t lScale(uint32_t c,int k){int r=(int)((c>>16)&255)*k>>8,g=(int)((c>>8)&255)*k>>8,b=(int)(c&255)*k>>8;if(r>255)r=255;if(g>255)g=255;if(b>255)b=255;return (uint32_t)r<<16|(uint32_t)g<<8|(uint32_t)b;}
static void lushDab(q32 fx,q32 fy,uint32_t c,int a,q32 zf){
  fx-=QL(5,10);fy-=QL(5,10);const int ix=QT(qfloor(fx)),iy=QT(qfloor(fy));const int ux=(int)((fx-qfloor(fx))>>24),uy=(int)((fy-qfloor(fy))>>24);
  int wt[4]={(256-ux)*(256-uy)>>8,ux*(256-uy)>>8,(256-ux)*uy>>8,ux*uy>>8};
  int mw=wt[0];for(int k=1;k<4;k++)if(wt[k]>mw)mw=wt[k];for(int k=0;k<4;k++)wt[k]=wt[k]*256/(mw+1);   /* the nearest pixel takes the dab whole, the others a soft share */
  for(int k=0;k<4;k++){const int px=ix+(k&1),py=iy+(k>>1);if(px<0||py<0||px>=W||py>=H)continue;const int j=py*W+px;if(zb[j]>=zf)continue;
    pix[j]=lBlend(pix[j],c,(a*wt[k])>>8);}
}
static void lushSplat(void){
  if(!lCls)return;
  const int n=W*H;memcpy(lSrc,pix,4*(size_t)n);
  static const int DX[8]={-1,0,1,-1,1,-1,0,1},DY[8]={-1,-1,-1,0,0,1,1,1};
  for(int y=1;y<H-1;y++)for(int x=1;x<W-1;x++){
    const int i=y*W+x,cl=lCls[i];
    if(cl!=LC_FUR&&cl!=LC_WOOL&&cl!=LC_PLANT&&cl!=LC_GRASS)continue;
    const q32 z0=zb[i],thr=z0-z0/6;
    int ox=0,oy=0,nb=0;
    for(int k=0;k<8;k++){const int j=i+DY[k]*W+DX[k];if(zb[j]<thr){ox+=DX[k];oy+=DY[k];nb++;}}
    uint32_t c=lSrc[i];const int fur=cl==LC_FUR||cl==LC_WOOL;
    if(fur){ /* plush: blend with the 4 neighbours on the same surface, then a sky-lit rim on the outline */
      int sr=2*(int)((c>>16)&255),sg=2*(int)((c>>8)&255),sb=2*(int)(c&255),w=2;
      for(int k=1;k<8;k+=2){const int j=i+DY[k]*W+DX[k];if(lCls[j]==cl&&qabs(zb[j]-z0)<z0/16){const uint32_t q=lSrc[j];sr+=(int)((q>>16)&255);sg+=(int)((q>>8)&255);sb+=(int)(q&255);w++;}}
      c=(uint32_t)(sr/w)<<16|(uint32_t)(sg/w)<<8|(uint32_t)(sb/w);if(nb)c=lScale(c,cl==LC_WOOL?266:262);pix[i]=c;
    }
    if(!nb)continue;
    if(cl==LC_GRASS&&oy>=0)continue;                 /* grass only bristles up against the sky or far hills */
    const int h=(int)lHv[i]^(int)((x*13+y*7)&(fur?0:15)),hb=(int)(hash2(h,cl,77)>>24);
    if(!fur&&(hb&3)==0)continue;                     /* leaves: not every outline pixel, so it reads ragged */
    if(cl==LC_PLANT){const int bx=x-ox*3/(nb>2?2:1),by=y-oy*3/(nb>2?2:1);if(bx<0||by<0||bx>=W||by>=H||lCls[by*W+bx]!=cl)continue;} /* thin stems and blades stay crisp */
    const q32 lm=fur?QI(lLen[i]*4)/1000:cl==LC_PLANT?QL(9,100):QL(1,10);
    q32 Lp=clampd(QM(QM(lm,FOC),z0),fur?QL(6,10):QL(8,10),QI(fur?3:5));Lp=fur?QM(Lp,QL(7,10)+QI(hb)/850):QM(Lp,QL(55,100)+QI(hb)/280);
    q32 dx,dy;
    if(cl==LC_GRASS){dx=QI((hb&7)-3)/8;dy=-QI(1);}
    else{const q32 l=hyp2(QI(ox),QI(oy));dx=QD(QI(ox),l);dy=QD(QI(oy),l);const q32 j=QI((hb>>4)-8)/20;const q32 tx=dx;dx-=QM(dy,j);dy+=QM(tx,j);if(fur)dy+=QL(15,100);}
    if(cl==LC_PLANT)c=lScale(c,200+((hb>>2)&63)*2);else if(cl==LC_GRASS)c=lScale(c,236+((hb>>3)&31));
    const int a0=fur?120:200;
    for(q32 s=QL(6,10);s<=Lp;s+=QL(6,10)){const q32 u=QD(s,Lp+QL(5,10));const int a=a0-QT(u*a0);if(a<=0)break;
      lushDab(QI(x)+QL(5,10)+QM(dx,s),QI(y)+QL(5,10)+QM(dy,s),fur?lScale(c,256+QT(u*20)):c,a,thr);}   /* fur tips catch a little light */
  }
}
/* polygon lens flare when the sun is on screen and not blocked */
static const q32 FLARE[5][5]={{QL(32,100),QL(5,100),QI(58),QI(48),QI(26)},{QL(62,100),QL(9,100),QI(22),QI(36),QI(48)},{QI(1),QL(35,1000),QI(48),QI(30),QI(56)},{QL(138,100),QL(13,100),QI(16),QI(32),QI(22)},{QL(18,10),QL(6,100),QI(40),QI(40),QI(20)}};
static void drawFlare(void){
  const q32 sx=QM(LX,M00)+QM(LZ,M02),sy=QM(LX,M10)+QM(LY,M11)+QM(LZ,M12),sz=QM(LX,M20)+QM(LY,M21)+QM(LZ,M22);if(sz<QL(2,10))return;
  const q32 px=HW+QM(QD(sx,sz),FOC),py=HH-QM(QD(sy,sz),FOC);const int ix=QT(qfloor(px)),iy=QT(qfloor(py));
  if(ix<0||iy<0||ix>=W||iy>=H)return;
  /* how much of the sun's disc is open sky: a 5x5 grid of depth samples, so the flare fades out behind
     an edge instead of switching on through a one-pixel gap (a palm frond, the seam where two walls meet) */
  int open=0;const int rr=H/64>1?H/64:1;
  for(int j=-2;j<=2;j++)for(int i=-2;i<=2;i++){const int sx2=ix+i*rr,sy2=iy+j*rr;if(sx2<0||sy2<0||sx2>=W||sy2>=H||zb[sy2*W+sx2]==0)open++;}
  if(zb[iy*W+ix]!=0)open=open<20?0:open;   /* the centre itself covered: only a nearly open disc keeps a little flare */
  if(open<=4)return;
  const q32 vis=QD(QI(open-4),QI(21));
  const q32 vx=HW-px,vy=HH-py,k=QM(QM(QL(6,10),clampd(QL(13,10)-QD(hyp2(vx,vy),hyp2(HW,HH)),0,QI(1))),vis);
  for(int fi=0;fi<5;fi++){
    const q32*f=FLARE[fi];const q32 cx=px+QM(vx,f[0]),cy=py+QM(vy,f[0]),R=f[1]*H,ar=QM(f[2],k),ag=QM(f[3],k),ab=QM(f[4],k);
    const int y0=QT(maxd(0,qfloor(cy-R))),y1=QT(mind(QI(H-1),qceil(cy+R))),x0=QT(maxd(0,qfloor(cx-R))),x1=QT(mind(QI(W-1),qceil(cx+R)));
    for(int y=y0;y<=y1;y++){const q32 dy=qabs(QI(y)+QL(5,10)-cy);for(int x=x0;x<=x1;x++){const q32 dx=qabs(QI(x)+QL(5,10)-cx);if(maxd(QM(dx,QL(866,1000))+QM(dy,QL(5,10)),dy)>R)continue;
      const int i=y*W+x;const uint32_t p=pix[i];int r=QT((QI(((p>>16)&255))+ar)),g=QT((QI(((p>>8)&255))+ag)),b=QT((QI((p&255))+ab));if(r>255)r=255;if(g>255)g=255;if(b>255)b=255;pix[i]=PACK(QI(r),QI(g),QI(b));}}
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
typedef struct{q32 a[3],e1[3],e2[3],n[3],c[3],sv,em;}RTri;   /* vertex a, edges, unit normal, albedo 0..1, cached sun light (-1 = not yet) */
typedef struct{q32 lo[3],hi[3];int l,cnt;}BNode;      /* cnt>0: leaf of tris l..l+cnt-1; else children l,l+1 */
typedef struct{RTri*t;int nt,cap;BNode*nd;int nn;int*idx;q32*cen;}BVH;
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
static const q32 KMG[KM_COUNT]={0,0,QL(1,10),QL(3,100),QL(3,10),QL(12,100),0,0,QL(9,10),0,QL(55,100),0,0,QL(16,100),0,0,QL(55,100),QL(3,10),QL(5,10),QL(2,10),QL(22,100)};
static const q32 KMM[KM_COUNT]={0,0,0,0,0,0,0,0,QI(1),0,0,0,0,0,0,0,QI(1),QI(1),0,0,0};
static const q32 KMS[KM_COUNT]={0,QL(12,1000),QL(8,1000),QL(8,1000),QL(3,1000),QL(5,1000),QL(6,100),QL(14,1000),QL(2,1000),QL(14,1000),QL(2,1000),QL(4,1000),QL(12,1000),QL(12,1000),QL(2,1000),QL(2,100),QL(1,1000),QL(2,1000),QL(1,1000),QL(3,1000),QL(1,1000)};
static const q32 KMF[KM_COUNT]={0,QL(8,100),QL(5,100),QL(12,100),QL(3,100),QL(4,100),QL(15,100),QL(6,100),QL(3,100),QL(1,10),QL(4,100),QL(3,100),QL(5,100),QL(8,100),QL(2,100),QL(16,100),QL(4,1000),QL(14,1000),QL(4,1000),QL(3,100),QL(5,1000)};
static const q32 KMA[KM_COUNT]={0,QI(11),QI(26),QI(16),QI(40),QI(30),QL(24,10),QI(8),0,QI(8),QI(30),QI(40),QI(9),QI(11),QI(60),QI(5),QI(5),QI(200),0,QI(40),QI(10)};
static q32*rtDn=NULL,*rtDa=NULL,*rtDc=NULL,*rtDm=NULL,*rtSv=NULL,*rtSvp=NULL,*rtSpec=NULL,*rtRf=NULL;  /* rtSpec: sun glint, rtRf: traced mirror (-1: take the neighbours') */
static inline q32 kss(q32 a,q32 b,q32 x){q32 t=QD((x-a),(b-a));t=t<0?0:t>QI(1)?QI(1):t;return QM(QM(t,t),(QI(3)-2*t));}
/* features smaller than about two pixels fade out instead of shimmering */
static inline q32 kfade(q32 size,q32 fp){return clampd(QL(16,10)-QD(QM(fp,QL(22,10)),size),0,QI(1));}
typedef struct{q32 h,a[3];}KS;  /* height along the normal (m, the top face is ~0) and albedo multiplier */
static void kTint(KS*s,q32 k,q32 w){s->a[0]=QM(k,(QI(1)+w));s->a[1]=QM(k,(QI(1)+QM(w,QL(2,10))));s->a[2]=QM(k,(QI(1)-QM(w,QL(14,10))));}
static void kMix(KS*s,q32 r,q32 g,q32 b,q32 t){s->a[0]+=QM((r-s->a[0]),t);s->a[1]+=QM((g-s->a[1]),t);s->a[2]+=QM((b-s->a[2]),t);}
/* tuffeau ashlar: staggered courses, sunk mortar joints, a little cushion and pitting on every block */
static void kAshlar(KS*s,q32 u,q32 v,q32 fp,q32 ch,q32 bl,q32 dep,int ho){
  const q32 rw=qfloor(QD(v,ch));const int row=QT(rw);const q32 uu=u+QM(hash2(row,7,901),bl),cf=qfloor(QD(uu,bl));const int col=QT(cf);
  const q32 fu=QD(uu,bl)-cf,fv=QD(v,ch)-rw,e=qmin(QM(qmin(fu,QI(1)-fu),bl),QM(qmin(fv,QI(1)-fv),ch)),f=kfade(QL(4,100),fp),g=kss(QL(4,1000),QL(24,1000),e);
  const q32 t=hash2(col,row,902),t2=hash2(col,row,903);
  s->h=QM(QM(-dep,(QI(1)-g)),f)+QM(QM(QL(4,1000),(QM(qsin(QM(fu,M_PI)),qsin(QM(fv,M_PI)))-QI(1))),f)+QM(QM(QL(3,1000),(vnoise(u*13,v*13,904,0)-QL(5,10))),kfade(QL(8,100),fp));
  if(ho)return;
  kTint(s,QI(1)+QM((QM(QL(16,100),(t-QL(5,10)))+QM(QL(8,100),(vnoise(QM(u,QL(27,10)),QM(v,QL(27,10)),905,0)-QL(5,10)))),kfade(QL(4,10),fp)),QM(QM((t2-QL(5,10)),QL(7,100)),kfade(QL(4,10),fp)));
  kMix(s,QL(105,100),QL(103,100),QL(97,100),QM(QM((QI(1)-g),f),QL(8,10)));
}
static KS kSample(int m,q32 u,q32 v,q32 fp,int ho){ /* ho: height only, skip the albedo */
  KS s={0,{QI(1),QI(1),QI(1)}};
  switch(m){
  case KM_TUF:kAshlar(&s,u,v,fp,QL(52,100),QL(106,100),QL(18,1000),ho);break;
  case KM_WSTONE:kAshlar(&s,u,v,fp,QL(46,100),QL(9,10),QL(2,100),ho);{const q32 wet=kss(QL(6,10),-QL(9,10),v);if(!ho)kMix(&s,QL(62,100),QL(7,10),QL(6,10),QM(wet,QL(8,10)));}break;
  case KM_INLAY:{ /* chimney and lantern faces: smooth stone with lozenges and roundels of slate let into it */
    kAshlar(&s,u,v,fp,QL(7,10),QL(14,10),QL(1,100),ho);
    const q32 cs=QL(9,10),fu=QD(u,cs),fv=QD(v,cs);const int cu=QT(qfloor(fu)),cv=QT(qfloor(fv));const q32 du=QM((fu-QI(cu)-QL(5,10)),cs),dv=QM((fv-QI(cv)-QL(5,10)),cs);
    const q32 d=((cu+cv)&1)?qabs(du)+qabs(dv)-QL(27,100):hyp2(du,dv)-QL(16,100),in=QM(kss(QL(9,1000),-QL(9,1000),d),kfade(QL(12,100),fp));
    s.h-=QM(QL(8,1000),in);if(!ho)kMix(&s,QL(3,10),QL(34,100),QL(44,100),in);}break;
  case KM_SLATE:{ /* overlapping courses: each slate stands proud at its lower edge, with gaps between neighbours */
    const q32 rh=QL(17,100),tw=QL(25,100),rw=qfloor(QD(v,rh));const int row=QT(rw);const q32 uu=u+((row&1)?QM(tw,QL(5,10)):0)+QM(hash2(row,3,911),QL(5,100)),cf=qfloor(QD(uu,tw));const int col=QT(cf);
    const q32 fu=QD(uu,tw)-cf,fv=QD(v,rh)-rw,f=kfade(QL(5,100),fp),gap=kss(0,QL(6,100),qmin(fu,QI(1)-fu));
    s.h=QM((QM(QL(1,100),(QI(1)-fv))-QL(1,100)-QM(QL(4,1000),(QI(1)-gap))),f);
    const q32 t=hash2(col,row,912),t2=hash2(col,row,913),k=kfade(QL(25,100),fp);if(!ho)kTint(&s,QI(1)+QM(QM(QL(36,100),(t-QL(5,10))),k),QM(QM((t2-QL(5,10)),QL(16,100)),k));}break;
  case KM_PARQ:{ /* oak boards, staggered, with grain and growth rings */
    const q32 pw=QL(13,100),pl=QL(12,10),rw=qfloor(QD(v,pw));const int row=QT(rw);const q32 uu=u+QM(hash2(row,1,921),pl),cf=qfloor(QD(uu,pl));const int col=QT(cf);
    const q32 fu=QD(uu,pl)-cf,fv=QD(v,pw)-rw,f=kfade(QL(3,100),fp),e=qmin(QM(qmin(fu,QI(1)-fu),pl),QM(qmin(fv,QI(1)-fv),pw)),g=kss(0,QL(6,1000),e);
    const q32 t=hash2(col,row,922),gr=vnoise(QM(uu,QL(22,10))+t*9,v*60,923,0),ring=QL(5,10)+QM(QL(5,10),qsin(QM((QM(uu,QL(26,10))+gr*3+t*20),QL(32,10))));
    s.h=QM((QM(-QL(3,1000),(QI(1)-g))+QM(QL(8,10000),(gr-QL(5,10)))),f);
    if(!ho)kTint(&s,QM((QL(8,10)+QM(QL(4,10),t)),(QL(9,10)+QM(QM(QL(16,100),ring),kfade(QL(2,100),fp)))),QL(3,100));if(!ho)kMix(&s,QL(5,10),QL(42,100),QL(36,100),QM((QI(1)-g),f));}break;
  case KM_TILE:{ /* hexagonal terracotta tomettes */
    const q32 R=QL(12,100),w=QM(QL(17320508,10000000),R),hh=3*R;
    const q32 ia=qfloor(QD(u,w)+QL(5,10)),ja=qfloor(QD(v,hh)+QL(5,10)),ib=qfloor(QD((u-w/2),w)+QL(5,10)),jb=qfloor(QD((v-QM(QL(15,10),R)),hh)+QL(5,10));
    const q32 ax=u-QM(ia,w),ay=v-QM(ja,hh),bx=u-w/2-QM(ib,w),by=v-QM(QL(15,10),R)-QM(jb,hh);q32 x,y;int id;
    if(QM(ax,ax)+QM(ay,ay)<QM(bx,bx)+QM(by,by)){x=ax;y=ay;id=QT(ia)*7919+QT(ja);}else{x=bx;y=by;id=QT(ib)*7919+QT(jb)+104729;}
    const q32 e=QM(R,QL(866,1000))-qmax(qabs(x),QM(QL(5,10),qabs(x))+QM(QL(866,1000),qabs(y))),f=kfade(QL(4,100),fp),g=kss(0,QL(1,100),e);
    const q32 t=hash2(id,1,931),t2=hash2(id,2,931);
    s.h=QM((QM(-QL(5,1000),(QI(1)-g))+QM(QL(2,1000),(vnoise(u*9,v*9,932,0)-QL(5,10)))-QM(QL(2,1000),kss(QL(3,100),0,e))),f);
    if(!ho)kTint(&s,QI(1)+QM(QM(QL(3,10),(t-QL(5,10))),kfade(QL(2,10),fp)),QM((t2-QL(5,10)),QL(12,100)));if(!ho)kMix(&s,QL(92,100),QL(88,100),QL(8,10),QM((QI(1)-g),f));}break;
  case KM_COFFER:{ /* coffered vault: stepped mouldings down into each coffer, a gilt F, salamander or rosette in it */
    const q32 cs=QL(145,100),fu=QD(u,cs),fv=QD(v,cs);const int cu=QT(qfloor(fu)),cv=QT(qfloor(fv));const q32 du=QM((fu-QI(cu)-QL(5,10)),cs),dv=QM((fv-QI(cv)-QL(5,10)),cs);
    const q32 e=QM(cs,QL(5,10))-qmax(qabs(du),qabs(dv)),f=kfade(QL(15,100),fp);
    q32 h=QM(-QL(6,100),kss(QL(7,100),QL(1,10),e))-QM(QL(6,100),kss(QL(16,100),QL(19,100),e))-QM(QL(7,100),kss(QL(25,100),QL(28,100),e));
    const q32 rr=hyp2(du,dv);q32 mo=0;const int k=((cu*3+cv)%3+3)%3;
    if(k==0)mo=QM(QM(kss(QL(27,100),QL(23,100),rr),(QL(6,10)+QM(QL(4,10),qcos(qatan2(dv,du)*8)))),kss(0,QL(5,100),rr));             /* rosette */
    else if(k==1)mo=QM(kss(QL(5,100),QL(25,1000),qabs(dv-QM(QL(1,10),qsin(du*11)))),kss(QL(33,100),QL(28,100),qabs(du)));       /* the salamander */
    else{const q32 b1=qmax(qabs(du+QL(8,100))-QL(35,1000),qabs(dv)-QL(2,10)),b2=qmax(qabs(du-QL(2,100))-QL(1,10),qabs(dv-QL(17,100))-QL(35,1000)),b3=qmax(qabs(du-0)-QL(8,100),qabs(dv-QL(2,100))-QL(3,100));
      mo=kss(QL(12,1000),-QL(6,1000),qmin(b1,qmin(b2,b3)));}                                          /* the king's F */
    h+=QM(QL(7,100),mo);s.h=QM(h,f);
    const q32 rib=QM(kss(QL(5,100),QL(2,100),e),f);if(!ho)kTint(&s,QI(1)+QM(QL(6,100),(vnoise(u*3,v*3,941,0)-QL(5,10))),0);if(!ho)kMix(&s,QL(135,100),QL(108,100),QL(5,10),QM(QM(mo,f),QL(9,10)));if(!ho)kMix(&s,QL(112,100),QL(106,100),QL(9,10),QM(rib,QL(5,10)));}break;
  case KM_CARVE:{ /* carved pilasters and bands: lozenge frames with studs */
    const q32 cs=QL(5,10),fu=QD(u,cs),fv=QD(v,cs);const int cu=QT(qfloor(fu)),cv=QT(qfloor(fv));const q32 du=QM((fu-QI(cu)-QL(5,10)),cs),dv=QM((fv-QI(cv)-QL(5,10)),cs),d=qabs(du)+qabs(dv);
    const q32 f=kfade(QL(6,100),fp),ring=QM(kss(QL(22,100),QL(195,1000),d),kss(QL(13,100),QL(155,1000),d)),stud=kss(QL(7,100),QL(45,1000),hyp2(du,dv));
    s.h=QM((QM(QL(2,100),ring)+QM(QL(25,1000),stud)-QL(2,100)),f)+QM(QM(QL(2,1000),(vnoise(u*15,v*15,951,0)-QL(5,10))),kfade(QL(6,100),fp));if(!ho)kTint(&s,QI(1)+QM(QL(5,100),(hash2(cu,cv,952)-QL(5,10))),QL(2,100));}break;
  case KM_GILT:s.h=QM(QM(QL(18,10000),(vnoise(u*38,v*38,961,0)-QL(5,10))),kfade(QL(3,100),fp));break;
  case KM_COBBLE:{ /* rounded setts: nearest of a jittered grid, sand in the gaps */
    const q32 cs=QL(26,100);const int ix=QT(qfloor(QD(u,cs))),iy=QT(qfloor(QD(v,cs)));q32 f1=QI(9),f2=QI(9);int id=0;
    for(int dy=-1;dy<=1;dy++)for(int dx=-1;dx<=1;dx++){const int gx=ix+dx,gy=iy+dy;const q32 cx=QM((QI(gx)+QL(2,10)+QM(QL(6,10),hash2(gx,gy,971))),cs),cy=QM((QI(gy)+QL(2,10)+QM(QL(6,10),hash2(gx,gy,972))),cs),d=hyp2(u-cx,v-cy);
      if(d<f1){f2=f1;f1=d;id=gx*7919+gy;}else if(d<f2)f2=d;}
    const q32 f=kfade(QL(1,10),fp),g=kss(0,QL(4,100),f2-f1);
    s.h=QM((QM(QM(QL(3,100),qsqrt(qmax(0,QI(1)-QM((QD(f1,(QM(cs,QL(8,10))))),(QD(f1,(QM(cs,QL(8,10))))))))),g)-QL(3,100)),f);
    const q32 t=hash2(id,5,973),t2=hash2(id,6,973);if(!ho)kTint(&s,QI(1)+QM(QM(QL(36,100),(t-QL(5,10))),kfade(QL(25,100),fp)),QM((t2-QL(5,10)),QL(12,100)));if(!ho)kMix(&s,QL(86,100),QL(8,10),QL(66,100),QM((QI(1)-g),f));}break;
  case KM_MARBLE:{
    const q32 n=QM(vnoise(QM(u,QL(8,10)),QM(v,QL(8,10)),981,0),QL(32,10))+QM(u,QL(6,10))+QM(v,QL(35,100)),vein=qpow(QI(1)-qabs(qsin(QM(n,QL(31,10)))),QI(12)),f=kfade(QL(4,100),fp);
    const q32 e=QM(qmin(qabs(QD(u,QL(15,10))-qfloor(QD(u,QL(15,10))+QL(5,10))),qabs(QD(v,QL(15,10))-qfloor(QD(v,QL(15,10))+QL(5,10)))),QL(15,10));
    s.h=QM(QM(-QL(3,1000),kss(QL(6,1000),0,e)),f);if(!ho)kTint(&s,QI(1)-QM(QM(QL(3,10),vein),f)+QM(QL(5,100),(vnoise(u*2,v*2,982,0)-QL(5,10))),QL(2,100));}break;
  case KM_GRAVEL:{const q32 f=kfade(QL(3,100),fp);s.h=QM((QM(QL(5,1000),(vnoise(u*28,v*28,991,0)-QI(1)))+QM(QL(3,1000),(hash2(QT(qfloor(QD(u,QL(3,100)))),QT(qfloor(QD(v,QL(3,100)))),992)-QI(1)))),f);
    if(!ho)kTint(&s,QI(1)+QM(QM(QL(32,100),(hash2(QT(qfloor(QD(u,QL(35,1000)))),QT(qfloor(QD(v,QL(35,1000)))),993)-QL(5,10))),f),QM(QL(4,100),(vnoise(u*3,v*3,994,0)-QL(5,10))));}break;
  case KM_LAWN:{const q32 f=kfade(QL(5,100),fp);s.h=QM((QM(QL(2,100),(vnoise(u*9,v*9,1001,0)-QI(1)))+QM(QL(12,1000),(vnoise(u*31,v*27,1002,0)-QL(5,10)))),f);
    if(!ho)kTint(&s,QI(1)+QM(QL(3,10),(vnoise(QM(u,QL(17,10)),QM(v,QL(17,10)),1003,0)-QL(5,10)))+QM(QM(QL(22,100),(vnoise(u*24,v*24,1004,0)-QL(5,10))),f),QM(QL(1,10),(vnoise(QM(u,QL(6,10)),QM(v,QL(6,10)),1005,0)-QL(5,10))));}break;
  case KM_BARK:{ /* giant-tree bark (the Tallwood): deep wandering furrows between corky plates */
    const q32 f=kfade(QL(8,100),fp),w=QM(u,QL(17,10))+QM(QL(13,10),(vnoise(QM(u,QL(6,10)),QM(v,QL(12,100)),1021,0)-QL(5,10))),ridge=qabs(qsin(QM(w,M_PI))),pl=vnoise(QM(u,QL(25,10)),QM(v,QL(7,10)),1022,0);
    s.h=QM((QM(-QL(7,100),(QI(1)-qpow(ridge,QL(5,10))))+QM(QL(18,1000),(pl-QL(5,10)))+QM(QL(6,1000),(vnoise(u*9,v*4,1023,0)-QL(5,10)))),f);
    if(!ho){kTint(&s,QL(92,100)+QM(QL(22,100),(pl-QL(5,10)))+QM(QM(QL(1,10),ridge),f),QL(4,100));kMix(&s,QL(5,10),QL(4,10),QL(34,100),QM(QM(QM((QI(1)-ridge),(QI(1)-ridge)),f),QL(8,10)));}}break;
  case KM_WEAVE:{ /* tapestry: millefleur ground of tiny flowers, wool weave */
    const q32 f=kfade(QL(2,100),fp),cs=QL(22,100),fu=QD(u,cs),fv=QD(v,cs);const int cu=QT(qfloor(fu)),cv=QT(qfloor(fv));
    const q32 du=QM((fu-QI(cu)-QL(5,10)-QM(QL(3,10),(hash2(cu,cv,1011)-QL(5,10)))),cs),dv=QM((fv-QI(cv)-QL(5,10)-QM(QL(3,10),(hash2(cu,cv,1012)-QL(5,10)))),cs),fl=QM(kss(QL(45,1000),QL(3,100),hyp2(du,dv)),kfade(QL(8,100),fp));
    s.h=QM(QM(QL(15,10000),(QM(qsin(u*180),qsin(v*180))-QI(1))),f)-QL(3,1000);if(!ho)kTint(&s,QI(1)+QM(QL(18,100),(vnoise(u*4,v*4,1013,0)-QL(5,10))),QL(5,100));
    const int c=QT((hash2(cu,cv,1014)*4));static const q32 FC[4][3]={{QL(19,10),QL(15,10),QL(7,10)},{QL(18,10),QL(8,10),QL(7,10)},{QL(16,10),QL(16,10),QL(17,10)},{QL(9,10),QL(12,10),QL(19,10)}};if(!ho)kMix(&s,FC[c][0],FC[c][1],FC[c][2],fl);}break;
  case KM_STEEL:{const q32 f=kfade(QL(3,1000),fp);s.h=QM(QM(QL(3,100000),(vnoise(u*600,v*40,1021,0)-QL(5,10))),f);if(!ho)kTint(&s,QI(1)+QM(QM(QL(6,100),(vnoise(u*400,v*30,1022,0)-QL(5,10))),f),0);}break;
  case KM_IRON:{ /* hand-scraped cast iron: flakes in a basket weave, the bearing spots between them stand proud */
    const q32 cs=QL(14,1000),fu=QD(u,cs),fv=QD(v,cs);const int cu=QT(qfloor(fu)),cv=QT(qfloor(fv));const q32 du=fu-QI(cu)-QL(5,10),dv=fv-QI(cv)-QL(5,10),f=kfade(QL(12,1000),fp);
    const q32 a=((cu+cv)&1)?du:dv,b2=((cu+cv)&1)?dv:du,fl=QM(kss(QL(45,100),QL(25,100),qabs(a)),kss(QL(5,10),QL(1,10),qabs(b2)+QM(QL(15,100),qsin(a*9))));
    s.h=QM(QM(-QL(4,100000),fl),f)+QM(QM(QL(2,100000),(vnoise(u*90,v*90,1031,0)-QL(5,10))),kfade(QL(2,100),fp));
    if(!ho)kTint(&s,QI(1)+QM((QM(QL(2,10),fl)-QL(6,100)),f)+QM(QL(6,100),(vnoise(u*6,v*6,1032,0)-QL(5,10))),-QL(3,100));}break;
  case KM_GRANITE:{ /* black granite, lapped flat: grains of feldspar and mica in a dark ground */
    const q32 f=kfade(QL(4,1000),fp),g=vnoise(u*260,v*260,1041,0),g2=vnoise(u*70,v*70,1042,0);
    if(!ho)kTint(&s,QI(1)+QM((QM(kss(QL(62,100),QL(75,100),g),QL(16,10))-QM(kss(QL(4,10),QL(2,10),g2),QL(3,10))),f)+QM(QL(8,100),(vnoise(u*3,v*3,1043,0)-QL(5,10))),QL(2,100));}break;
  case KM_PAINT:{ /* hammertone machine paint */
    const q32 cs=QL(3,100);const int ix=QT(qfloor(QD(u,cs))),iy=QT(qfloor(QD(v,cs)));q32 f1=QI(9);
    for(int dy=-1;dy<=1;dy++)for(int dx=-1;dx<=1;dx++){const int gx=ix+dx,gy=iy+dy;const q32 cx=QM((QI(gx)+hash2(gx,gy,1051)),cs),cy=QM((QI(gy)+hash2(gx,gy,1052)),cs),d=hyp2(u-cx,v-cy);if(d<f1)f1=d;}
    const q32 f=kfade(QL(2,100),fp);s.h=QM(QM(-QL(6,10000),kss(QM(cs,QL(75,100)),0,f1)),f);if(!ho)kTint(&s,QI(1)+QM(QM(QL(12,100),(kss(0,QM(cs,QL(6,10)),f1)-QL(5,10))),f),0);}break;
  case KM_PANEL:{ /* brushed aluminium front panels, a joint every 8 HP */
    const q32 f=kfade(QL(3,1000),fp),e=QM(qabs(QD(u,QL(4064,100000))-qfloor(QD(u,QL(4064,100000))+QL(5,10))),QL(4064,100000));
    s.h=QM(QM(QL(2,100000),(vnoise(u*30,v*900,1061,0)-QL(5,10))),f)-QM(QM(QL(4,10000),kss(QL(6,10000),0,e)),kfade(QL(4,1000),fp));if(!ho)kTint(&s,QI(1)+QM(QM(QL(7,100),(vnoise(u*20,v*700,1062,0)-QL(5,10))),f),0);}break;
  }
  return s;
}
/* the tangent frame on a face (u along it, v up it), detail normal, albedo, hollow occlusion and relief shadow toward the sun */
static void kDetail(int m,const q32*p,const q32*n,q32 fp,q32*dn,q32*da,q32*cav,q32*ms){
  q32 t[3],b[3];
  if(qabs(n[1])>QL(95,100)){t[0]=QI(1);t[1]=0;t[2]=0;b[0]=0;b[1]=0;b[2]=QI(1);}
  else{const q32 l=hyp2(n[0],n[2]);t[0]=QD(n[2],l);t[1]=0;t[2]=QD(-n[0],l);b[0]=QM(n[1],t[2])-QM(n[2],t[1]);b[1]=QM(n[2],t[0])-QM(n[0],t[2]);b[2]=QM(n[0],t[1])-QM(n[1],t[0]);if(b[1]<0){b[0]=-b[0];b[1]=-b[1];b[2]=-b[2];}}
  q32 u=QM(p[0],t[0])+QM(p[2],t[2]),v=QM(p[0],b[0])+QM(p[1],b[1])+QM(p[2],b[2]);
  if(m==KM_COFFER&&qabs(n[1])<QL(95,100)){const int az=qabs(t[2])>qabs(t[0]);u=az?p[2]:p[0];v=QM(qatan2(az?p[0]:p[2],p[1]-QL(155,10)),QL(46,10));} /* barrel vaults: unroll the arc */
  const KS c=kSample(m,u,v,fp,0);
  da[0]=c.a[0];da[1]=c.a[1];da[2]=c.a[2];
  *cav=clampd(QI(1)+QM(c.h,KMA[m]),QL(3,10),QI(1));
  *ms=QI(1);
  if(QM(fp,QL(22,10))>=QM(QL(16,10),KMF[m])){dn[0]=n[0];dn[1]=n[1];dn[2]=n[2];return;} /* far away every relief has faded: flat */
  const q32 e=qmax(QL(3,1000),QM(fp,QL(6,10)));
  const KS su=kSample(m,u+e,v,fp,1),sv=kSample(m,u,v+e,fp,1);
  const q32 gu=QD((su.h-c.h),e),gv=QD((sv.h-c.h),e);
  q32 q[3]={n[0]-QM(gu,t[0])-QM(gv,b[0]),n[1]-QM(gu,t[1])-QM(gv,b[1]),n[2]-QM(gu,t[2])-QM(gv,b[2])};const q32 ql=QD(QI(1),hyp3(q[0],q[1],q[2]));
  dn[0]=(QM(q[0],ql));dn[1]=(QM(q[1],ql));dn[2]=(QM(q[2],ql));
  const q32 ln=QM(LX,n[0])+QM(LY,n[1])+QM(LZ,n[2]);if(ln<=QL(3,100)||KMA[m]==0)return;
  const q32 lu=QM(LX,t[0])+QM(LZ,t[2]),lv=QM(LX,b[0])+QM(LY,b[1])+QM(LZ,b[2]),hs=qmax(QL(2,10),hyp2(lu,lv)),st=QD(KMS[m],hs);q32 occ=0;
  for(int k=1;k<=5;k++){const q32 s=st*k;const KS o=kSample(m,u+QM(lu,s),v+QM(lv,s),fp,1);occ=qmax(occ,o.h-(c.h+QM(ln,s)));}
  *ms=(QI(1)-kss(0,QL(2,1000)+QM(KMS[m],QL(15,100)),occ));
}
static void bvClear(BVH*b){b->nt=0;}
static RTri*bvAdd(BVH*b){if(b->nt==b->cap){b->cap=b->cap?b->cap*2:4096;b->t=realloc(b->t,sizeof(RTri)*b->cap);}return &b->t[b->nt++];}
static void rtTriSet(RTri*r,q32 ax,q32 ay,q32 az,q32 bx,q32 by,q32 bz,q32 cx,q32 cy,q32 cz,q32 cr,q32 cg,q32 cb){
  r->a[0]=ax;r->a[1]=ay;r->a[2]=az;r->e1[0]=(bx-ax);r->e1[1]=(by-ay);r->e1[2]=(bz-az);r->e2[0]=(cx-ax);r->e2[1]=(cy-ay);r->e2[2]=(cz-az);
  const q32 nx=QM(r->e1[1],r->e2[2])-QM(r->e1[2],r->e2[1]),ny=QM(r->e1[2],r->e2[0])-QM(r->e1[0],r->e2[2]),nz=QM(r->e1[0],r->e2[1])-QM(r->e1[1],r->e2[0]);
  q32 l=hyp3(nx,ny,nz);if(l==0)l=QI(1);r->n[0]=(QD(nx,l));r->n[1]=(QD(ny,l));r->n[2]=(QD(nz,l));r->c[0]=cr;r->c[1]=cg;r->c[2]=cb;r->sv=QI(-1);r->em=0;}
static void triBox(const RTri*t,q32*lo,q32*hi){for(int k=0;k<3;k++){const q32 a=t->a[k],b=a+t->e1[k],c=a+t->e2[k];lo[k]=qmin(a,qmin(b,c));hi[k]=qmax(a,qmax(b,c));}}
static void nodeBounds(BVH*b,BNode*n,int s,int e){for(int k=0;k<3;k++){n->lo[k]=QHUGE;n->hi[k]=-QHUGE;}
  for(int i=s;i<e;i++){q32 lo[3],hi[3];triBox(&b->t[b->idx[i]],lo,hi);for(int k=0;k<3;k++){if(lo[k]<n->lo[k])n->lo[k]=lo[k];if(hi[k]>n->hi[k])n->hi[k]=hi[k];}}}
static const q32*sortCen;static int sortAx;
static int cenCmp(const void*A,const void*B){const q32 a=sortCen[*(const int*)A*3+sortAx],b=sortCen[*(const int*)B*3+sortAx];return a<b?-1:a>b;}
static q32 boxArea(const q32*lo,const q32*hi){const q32 x=hi[0]-lo[0],y=hi[1]-lo[1],z=hi[2]-lo[2];return QM(x,y)+QM(y,z)+QM(z,x);}
/* binned surface-area-heuristic split: far fewer box and triangle tests per ray than a median split */
#define BV_BINS 16
static void bvSplit(BVH*b,int ni,int s,int e){
  BNode*n=&b->nd[ni];nodeBounds(b,n,s,e);
  const int cnt=e-s;if(cnt<=2){n->l=s;n->cnt=cnt;return;}
  q32 clo[3]={QHUGE,QHUGE,QHUGE},chi[3]={-QHUGE,-QHUGE,-QHUGE};
  for(int i=s;i<e;i++)for(int k=0;k<3;k++){const q32 c=b->cen[b->idx[i]*3+k];if(c<clo[k])clo[k]=c;if(c>chi[k])chi[k]=c;}
  __int128 best=(__int128)1<<120;int bax=-1,bk=0;   /* SAH costs are area x count: a world-sized box times 300k triangles is past 64 bits */
  for(int ax=0;ax<3;ax++){
    const q32 ext=chi[ax]-clo[ax];if(ext<QL(1,1000000))continue;
    int bc[BV_BINS]={0};q32 blo[BV_BINS][3],bhi[BV_BINS][3];
    for(int q=0;q<BV_BINS;q++)for(int k=0;k<3;k++){blo[q][k]=QHUGE;bhi[q][k]=-QHUGE;}
    const q32 sc=QM(QD(QI(BV_BINS),ext),QL(9999,10000));
    for(int i=s;i<e;i++){const int t=b->idx[i];int q=QT((QM((b->cen[t*3+ax]-clo[ax]),sc)));if(q<0)q=0;if(q>=BV_BINS)q=BV_BINS-1;bc[q]++;
      q32 lo[3],hi[3];triBox(&b->t[t],lo,hi);for(int k=0;k<3;k++){if(lo[k]<blo[q][k])blo[q][k]=lo[k];if(hi[k]>bhi[q][k])bhi[q][k]=hi[k];}}
    q32 ra[BV_BINS];int rn[BV_BINS];q32 lo[3]={QHUGE,QHUGE,QHUGE},hi[3]={-QHUGE,-QHUGE,-QHUGE};int m=0;
    for(int q=BV_BINS-1;q>0;q--){m+=bc[q];for(int k=0;k<3;k++){if(blo[q][k]<lo[k])lo[k]=blo[q][k];if(bhi[q][k]>hi[k])hi[k]=bhi[q][k];}rn[q]=m;ra[q]=m?boxArea(lo,hi):0;}
    for(int k=0;k<3;k++){lo[k]=QHUGE;hi[k]=-QHUGE;}m=0;
    for(int q=0;q<BV_BINS-1;q++){m+=bc[q];for(int k=0;k<3;k++){if(blo[q][k]<lo[k])lo[k]=blo[q][k];if(bhi[q][k]>hi[k])hi[k]=bhi[q][k];}
      if(m&&rn[q+1]){const __int128 c=(__int128)boxArea(lo,hi)*m+(__int128)ra[q+1]*rn[q+1];if(c<best){best=c;bax=ax;bk=q+1;}}}
  }
  if(bax<0||(cnt<=6&&best>=(__int128)boxArea(n->lo,n->hi)*cnt)){
    if(cnt<=6){n->l=s;n->cnt=cnt;return;}
    bax=0;for(int k=1;k<3;k++)if(chi[k]-clo[k]>chi[bax]-clo[bax])bax=k;
    sortCen=b->cen;sortAx=bax;qsort(b->idx+s,(size_t)cnt,sizeof(int),cenCmp);bk=-1;
  }
  int m=(s+e)/2;
  if(bk>=0){const q32 sc=QM(QD(QI(BV_BINS),(chi[bax]-clo[bax])),QL(9999,10000));int i=s,j=e-1;
    while(i<=j){const int t=b->idx[i];int q=QT((QM((b->cen[t*3+bax]-clo[bax]),sc)));if(q>=BV_BINS)q=BV_BINS-1;if(q<bk)i++;else{b->idx[i]=b->idx[j];b->idx[j]=t;j--;}}
    m=i;if(m<=s||m>=e)m=(s+e)/2;}
  const int c=b->nn;b->nn+=2;n->l=c;n->cnt=0;
  bvSplit(b,c,s,m);bvSplit(b,c+1,m,e);
}
static void bvBuild(BVH*b){
  const int n=b->nt;free(b->nd);free(b->idx);free(b->cen);
  b->nd=malloc(sizeof(BNode)*(size_t)(2*n+2));b->idx=malloc(sizeof(int)*(size_t)(n+1));b->cen=malloc(sizeof(q32)*3*(size_t)(n+1));
  for(int i=0;i<n;i++){const RTri*t=&b->t[i];b->idx[i]=i;for(int k=0;k<3;k++)b->cen[i*3+k]=t->a[k]+(t->e1[k]+t->e2[k])/3;}
  b->nn=1;if(n<=0){b->nd[0]=(BNode){{0,0,0},{0,0,0},0,0};return;}
  bvSplit(b,0,0,n);
  RTri*o=malloc(sizeof(RTri)*(size_t)n);for(int i=0;i<n;i++)o[i]=b->t[b->idx[i]];free(b->t);b->t=o;b->cap=n; /* leaves now index tris directly */
}
static void bvRefit(BVH*b){ /* children always sit after their parent: walk backwards */
  for(int i=b->nn-1;i>=0;i--){BNode*n=&b->nd[i];
    if(n->cnt){for(int k=0;k<3;k++){n->lo[k]=QHUGE;n->hi[k]=-QHUGE;}for(int j=n->l;j<n->l+n->cnt;j++){q32 lo[3],hi[3];triBox(&b->t[j],lo,hi);for(int k=0;k<3;k++){if(lo[k]<n->lo[k])n->lo[k]=lo[k];if(hi[k]>n->hi[k])n->hi[k]=hi[k];}}}
    else{const BNode*a=&b->nd[n->l],*c=&b->nd[n->l+1];for(int k=0;k<3;k++){n->lo[k]=qmin(a->lo[k],c->lo[k]);n->hi[k]=qmax(a->hi[k],c->hi[k]);}}}
}
/* terrain + trench triangles, always the same count and order so craters only refit */
static void rtWallTris(BVH*b,int nx,int nzc,q32 ax,q32 az,q32 bx,q32 bz,q32 ta,q32 tb,q32 f,const q32*col){
  if(nx>=0&&nzc>=0&&nx<N&&nzc<N){const int n=nzc*N+nx;if(ctype[n]==T_TRENCH){ta=tb=floorH[n];}}
  if(ta<f)ta=f;
  if(tb<f)tb=f;
  rtTriSet(bvAdd(b),ax,f,az,ax,ta,az,bx,f,bz,col[0],col[1],col[2]);rtTriSet(bvAdd(b),ax,ta,az,bx,tb,bz,bx,f,bz,col[0],col[1],col[2]);
}
static void rtTerrainTris(BVH*b){
  bvClear(b);q32 pl[3],du[3];for(int k=0;k<3;k++){pl[k]=LUSHC[TX_PLANK][k]/255;du[k]=LUSHC[TX_DUCK][k]/255;}
  for(int cz=0;cz<N;cz++)for(int cx=0;cx<N;cx++){
    const int c=cz*N+cx,i=cz*NV+cx;const q32 X0=QI(cx*CELL),X1=X0+QI(CELL),Z0=QI(cz*CELL),Z1=Z0+QI(CELL);
    if(ctype[c]==T_TRENCH){const q32 f=floorH[c];
      rtTriSet(bvAdd(b),X0,f,Z0,X0,f,Z1,X1,f,Z1,du[0],du[1],du[2]);rtTriSet(bvAdd(b),X0,f,Z0,X1,f,Z1,X1,f,Z0,du[0],du[1],du[2]);
      rtWallTris(b,cx-1,cz,X0,Z0,X0,Z1,hgt[i],hgt[i+NV],f,pl);rtWallTris(b,cx+1,cz,X1,Z0,X1,Z1,hgt[i+1],hgt[i+NV+1],f,pl);
      rtWallTris(b,cx,cz-1,X0,Z0,X1,Z0,hgt[i],hgt[i+1],f,pl);rtWallTris(b,cx,cz+1,X0,Z1,X1,Z1,hgt[i+NV],hgt[i+NV+1],f,pl);continue;}
    const q32 h00=hgt[i],h10=hgt[i+1],h01=hgt[i+NV],h11=hgt[i+NV+1];const q32*L=LTER[ctype[c]],q=lnz[c],tn=QD(ctint[c],QI(255));
    const q32 r=QM((L[0]+QM((L[3]-L[0]),q)),tn),g=QM((L[1]+QM((L[4]-L[1]),q)),tn),bl=QM((L[2]+QM((L[5]-L[2]),q)),tn);
    if(((cx+cz)&1)==0){rtTriSet(bvAdd(b),X0,h00,Z0,X1,h11,Z1,X1,h10,Z0,r,g,bl);rtTriSet(bvAdd(b),X0,h00,Z0,X0,h01,Z1,X1,h11,Z1,r,g,bl);}
    else{rtTriSet(bvAdd(b),X0,h00,Z0,X0,h01,Z1,X1,h10,Z0,r,g,bl);rtTriSet(bvAdd(b),X1,h10,Z0,X0,h01,Z1,X1,h11,Z1,r,g,bl);}
  }
}
static void rtStaticList(BVH*b,const Static*list,int nList){
  for(int s=0;s<nList;s++){const Static*o=&list[s];if(o->tree)continue; /* the round LUSH trees stand in for them */
    for(int t=0;t<o->n;t++){const q32*P=o->P+t*9;const q32*A=LUSHC[o->T[t]],j=QD(o->J[t],QI(255));
    rtTriSet(bvAdd(b),P[0],P[1],P[2],P[3],P[4],P[5],P[6],P[7],P[8],QM(QM(A[0],o->C[t*3]),j),QM(QM(A[1],o->C[t*3+1]),j),QM(QM(A[2],o->C[t*3+2]),j));}}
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
typedef struct{q32 o[3],d[3],id[3],oid[3];q32 t;int hit;const BVH*hb;}Ray;
/* slab test: entry distance, or -1 on a miss (oid = origin * inverse direction, saves a subtract per slab) */
static inline q32 boxT(const BNode*n,const Ray*r,q32 tmax){
  q32 t0=0,t1=tmax;
  for(int k=0;k<3;k++){q32 a=QM(n->lo[k],r->id[k])-r->oid[k],b=QM(n->hi[k],r->id[k])-r->oid[k];if(a>b){const q32 t=a;a=b;b=t;}if(a>t0)t0=a;if(b<t1)t1=b;}
  return t0<=t1?t0:QI(-1);
}
static inline q32 triHit(const RTri*t,const Ray*r){ /* Moller-Trumbore, two-sided */
  const q32*d=r->d,*e1=t->e1,*e2=t->e2;
  const q32 px=QM(d[1],e2[2])-QM(d[2],e2[1]),py=QM(d[2],e2[0])-QM(d[0],e2[2]),pz=QM(d[0],e2[1])-QM(d[1],e2[0]),det=QM(e1[0],px)+QM(e1[1],py)+QM(e1[2],pz);
  if(det>-QL(1,1000000000)&&det<QL(1,1000000000))return QI(-1);
  const q32 inv=QD(QI(1),det),sx=r->o[0]-t->a[0],sy=r->o[1]-t->a[1],sz=r->o[2]-t->a[2],u=QM((QM(sx,px)+QM(sy,py)+QM(sz,pz)),inv);if(u<0||u>QI(1))return QI(-1);
  const q32 qx=QM(sy,e1[2])-QM(sz,e1[1]),qy=QM(sz,e1[0])-QM(sx,e1[2]),qz=QM(sx,e1[1])-QM(sy,e1[0]),v=QM((QM(d[0],qx)+QM(d[1],qy)+QM(d[2],qz)),inv);if(v<0||u+v>QI(1))return QI(-1);
  return QM((QM(e2[0],qx)+QM(e2[1],qy)+QM(e2[2],qz)),inv);
}
static int bvTrace(const BVH*b,Ray*r,int any){
  if(!b->nd||b->nt==0)return 0;
  const BNode*nd=b->nd;if(boxT(&nd[0],r,r->t)<0)return 0;
  int st[96],sp=0,found=0,ni=0;q32 sd[96];
  for(;;){
    const BNode*n=&nd[ni];
    if(n->cnt){for(int j=n->l;j<n->l+n->cnt;j++){const q32 t=triHit(&b->t[j],r);if(t>QL(1,10000)&&t<r->t){r->t=t;r->hit=j;r->hb=b;found=1;if(any)return 1;}}}
    else{ /* test both children, descend into the nearer, stack the other with its entry distance */
      int a=n->l,c=a+1;q32 ta=boxT(&nd[a],r,r->t),tc=boxT(&nd[c],r,r->t);
      if(ta>=0&&tc>=0){if(tc<ta){const int q=a;a=c;c=q;const q32 t=ta;ta=tc;tc=t;}if(sp<96){st[sp]=c;sd[sp++]=tc;}ni=a;continue;}
      if(ta>=0){ni=a;continue;}
      if(tc>=0){ni=c;continue;}
    }
    for(;;){if(!sp)return found;--sp;if(sd[sp]<=r->t){ni=st[sp];break;}} /* skip stacked nodes now behind the nearest hit */
  }
}
/* |1/d| is capped so o*id and box*id stay inside 64 bits for any point within 8 km: an axis-aligned ray (d = 0)
   gave id = 2^30 and wrapped in boxT, so the slab test missed or hit at random down that row or column */
#define RT_IDMAX QI(1<<16)
static void rayInit(Ray*r,const q32*o,const q32*d,q32 tmax){for(int k=0;k<3;k++){r->o[k]=o[k];r->d[k]=d[k];r->id[k]=clampd(QD(QI(1),(qabs(d[k])>QEPS?d[k]:QEPS)),-RT_IDMAX,RT_IDMAX);r->oid[k]=QM(o[k],r->id[k]);}r->t=tmax;r->hit=-1;r->hb=NULL;}
/* dynamic occluders (drones, player), refreshed every frame, shadow rays only */
#define RT_MAXOCC 96
static q32 occ[RT_MAXOCC][4];static int nOcc=0;
static int occHit(const q32*o,const q32*d,q32 tmax){
  for(int i=0;i<nOcc;i++){const q32 lx=occ[i][0]-o[0],ly=occ[i][1]-o[1],lz=occ[i][2]-o[2],tc=QM(lx,d[0])+QM(ly,d[1])+QM(lz,d[2]);if(tc<0||tc>tmax+occ[i][3])continue;
    const q32 d2=QM(lx,lx)+QM(ly,ly)+QM(lz,lz)-QM(tc,tc);if(d2<QM(occ[i][3],occ[i][3]))return 1;}
  return 0;
}
static int shadowed(const q32*o,const q32*d,q32 tmax,int dyn){
  if(dyn&&occHit(o,d,tmax))return 1;
  if(inCh){Ray r;rayInit(&r,o,d,tmax);return bvTrace(&bvK,&r,1);}
  Ray r;rayInit(&r,o,d,tmax);if(bvTrace(&bvT,&r,1))return 1;rayInit(&r,o,d,tmax);return bvTrace(&bvS,&r,1);
}
static int closest(const q32*o,const q32*d,q32 tmax,Ray*r){rayInit(r,o,d,tmax);if(inCh){bvTrace(&bvK,r,0);return r->hit>=0;}bvTrace(&bvT,r,0);bvTrace(&bvS,r,0);return r->hit>=0;}
static void skyRad(const q32*d,q32*o){
  const q32 e=qasin(clampd(d[1],QI(-1),QI(1))),a=qatan2(d[0],d[2]);
  const int u=QT(qfloor(QD(a,TAU)*LSKW))&(LSKW-1),r=clampi(QT(qfloor(QD((SKE1-e),(SKE1-SKE0))*LSKH)),0,LSKH-1);const uint32_t p=LSKY[r*LSKW+u];
  q32 k=QI(1)/255;if(QM(d[0],LX)+QM(d[1],LY)+QM(d[2],LZ)>QL(92,100))k=QM(k,QL(5,10)); /* the sun disc is lit explicitly: keep it out of the bounce */
  o[0]=(((p>>16)&255)*k);o[1]=(((p>>8)&255)*k);o[2]=((p&255)*k);
}
static inline uint32_t rtRand(uint32_t*s){uint32_t x=*s;x^=x<<13;x^=x>>17;x^=x<<5;*s=x;return x;}
static inline q32 rtF(uint32_t*s){return (q32)(rtRand(s)>>8)<<8;}
static void onb(const q32*n,q32*t,q32*b){ /* branchless orthonormal basis (Duff et al.) */
  const q32 s=n[2]>=0?QI(1):-QI(1),a=QD(QI(-1),(s+n[2])),bb=QM(QM(n[0],n[1]),a);
  t[0]=QI(1)+QM(QM(QM(s,n[0]),n[0]),a);t[1]=QM(s,bb);t[2]=QM(-s,n[0]);b[0]=bb;b[1]=s+QM(QM(n[1],n[1]),a);b[2]=-n[1];}
/* lighting model, in units where 1.0 shows the texture at full brightness */
static const q32 SUNC[3]={QL(116,100),QL(102,100),QL(84,100)};  /* warm late-morning sun */
#define RT_SKYK QL(62,100)
#define RT_SUNR QL(35,1000)   /* sun disc radius for soft shadow jitter */
#define RT_AMBQ QL(26,100)    /* stands in for light beyond the first bounce */
#define RT_HIST 20       /* longest temporal history, in traced frames */
static q32 rtSkyAmb[3]={QL(6,10),QL(75,100),QL(95,100)};static int rtSkyAmbOK=0;
static const q32 RT_SKYC[3]={QL(86,100),QL(96,100),QL(114,100)};  /* blue-ish skylight tint for the ambient term */
static const q32 CH_GLOW[3]={QL(3,10),QL(22,100),QL(12,100)};   /* Chambord: candle and hearth light filling the halls, beyond the first bounce */
static const q32 MU_GLOW[3]={QL(34,100),QL(28,100),QL(2,10)};   /* the museum's lamps */
/* per-pixel buffers */
static q32*rtL=NULL,*rtLp=NULL,*rtZ=NULL,*rtZp=NULL,*rtNp=NULL,*rtOut=NULL,*rtW=NULL;static uint8_t*rtCnt=NULL,*rtCntp=NULL,*rtFp=NULL;
static int rtHistOK=0;static uint32_t rtFrame=0;
static q32 PCX,PCY,PCZ,PM[9],PHW,PHH,PFOC;
static void rtResize(void){
  const size_t n=(size_t)W*H;
  gAlb=realloc(gAlb,4*n);gEmi=realloc(gEmi,4*n);gNrm=realloc(gNrm,sizeof(q32)*3*n);gFlg=realloc(gFlg,n);
  rtL=realloc(rtL,sizeof(q32)*3*n);rtLp=realloc(rtLp,sizeof(q32)*3*n);rtOut=realloc(rtOut,sizeof(q32)*3*n);rtZ=realloc(rtZ,sizeof(q32)*n);rtZp=realloc(rtZp,sizeof(q32)*n);
  rtNp=realloc(rtNp,sizeof(q32)*3*n);rtCnt=realloc(rtCnt,n);rtCntp=realloc(rtCntp,n);rtFp=realloc(rtFp,n);
  gWz=realloc(gWz,sizeof(q32)*n);gWn=realloc(gWn,sizeof(q32)*3*n);gWc=realloc(gWc,4*n);gWa=realloc(gWa,n);rtW=realloc(rtW,sizeof(q32)*4*n);
  gMat=realloc(gMat,n);lCls=realloc(lCls,n);lHv=realloc(lHv,n);lLen=realloc(lLen,n);lSrc=realloc(lSrc,4*n);memset(lCls,0,n);rtDn=realloc(rtDn,sizeof(q32)*3*n);rtDa=realloc(rtDa,sizeof(q32)*3*n);rtDc=realloc(rtDc,sizeof(q32)*n);rtDm=realloc(rtDm,sizeof(q32)*n);
  rtSv=realloc(rtSv,sizeof(q32)*n);rtSvp=realloc(rtSvp,sizeof(q32)*n);rtSpec=realloc(rtSpec,sizeof(q32)*3*n);rtRf=realloc(rtRf,sizeof(q32)*3*n);memset(gMat,0,n);
  memset(gFlg,0,n);memset(gEmi,0,4*n);memset(gWz,0,sizeof(q32)*n);rtHistOK=0;
}
/* sunlight on the sunny side of a triangle, traced once at its centre and cached: bounce light is blurry, so that is plenty */
static q32 rtSunVis(RTri*h){
  q32 v=h->sv;if(v>=0)return v;
  const q32 ld[3]={LX,LY,LZ};q32 n[3]={h->n[0],h->n[1],h->n[2]};q32 ndl=QM(n[0],ld[0])+QM(n[1],ld[1])+QM(n[2],ld[2]);
  if(ndl<0){ndl=-ndl;n[0]=-n[0];n[1]=-n[1];n[2]=-n[2];}
  const q32 q[3]={h->a[0]+(h->e1[0]+h->e2[0])/3+QM(n[0],QL(5,100)),h->a[1]+(h->e1[1]+h->e2[1])/3+QM(n[1],QL(5,100)),h->a[2]+(h->e1[2]+h->e2[2])/3+QM(n[2],QL(5,100))};
  v=shadowed(q,ld,QI(60),0)?0:ndl;h->sv=v;return v;
}
static void rtTracePixel(int x,int y){
  const int i=y*W+x;const uint8_t fl=gFlg[i];
  q32*Lo=rtL+i*3;
  if(!(fl&1)){Lo[0]=Lo[1]=Lo[2]=QI(1);rtZ[i]=0;rtCnt[i]=0;return;}
  const q32 z=QD((fl&4?QI(60):QI(1)),zb[i]);rtZ[i]=z;
  const q32 xc=QD(QM((QI(x)+QL(5,10)-HW),z),FOC),yc=QD(QM((HH-(QI(y)+QL(5,10))),z),FOC);
  const q32 px=QM(M00,xc)+QM(M10,yc)+QM(M20,z)+CX,py=QM(M11,yc)+QM(M21,z)+CY,pz=QM(M02,xc)+QM(M12,yc)+QM(M22,z)+CZ;
  const q32*nr=gNrm+i*3;
  /* reproject into last frame first: a pixel with good history is only re-traced every 4th frame (2x2 rotating pattern) */
  int cnt=0,hj=-1;const q32*hist=NULL;const int det=gMat[i]!=0;
  if(rtHistOK){int j=-1;q32 pzc=z;
    if(fl&4)j=i; /* the viewmodel rides with the camera */
    else{const q32 dx=px-PCX,dy=py-PCY,dz=pz-PCZ,qx=QM(PM[0],dx)+QM(PM[2],dz),qy=QM(PM[3],dx)+QM(PM[4],dy)+QM(PM[5],dz),qz=QM(PM[6],dx)+QM(PM[7],dy)+QM(PM[8],dz);
      if(qz>NEAR){const int sx=QT(qfloor(PHW+QD(QM(qx,PFOC),qz))),sy=QT(qfloor(PHH-QD(QM(qy,PFOC),qz)));if(sx>=0&&sy>=0&&sx<W&&sy<H){j=sy*W+sx;pzc=qz;}}}
    if(j>=0&&(rtFp[j]&5)==(fl&5)&&qabs(rtZp[j]-pzc)<QM(QL(4,100),pzc)+QL(5,100)&&QM(rtNp[j*3],nr[0])+QM(rtNp[j*3+1],nr[1])+QM(rtNp[j*3+2],nr[2])>QL(85,100)){cnt=rtCntp[j];hist=rtLp+j*3;hj=j;}}
  if(hist&&cnt>=3&&(int)((x&1)|((y&1)<<1))!=(int)(rtFrame&3)){Lo[0]=hist[0];Lo[1]=hist[1];Lo[2]=hist[2];rtCnt[i]=(uint8_t)cnt;rtSv[i]=rtSvp[hj];return;}
  const q32 eps=(QL(3,100)+QM(z,QL(15,10000)));
  q32 o[3]={px+QM(nr[0],eps),py+QM(nr[1],eps),pz+QM(nr[2],eps)};
  if(!(fl&4)&&!inCh){const int c=cellAt(px,pz);if(c>=0&&ctype[c]!=T_TRENCH){const q32 h=terrainH(px,pz)+QL(4,100);if(o[1]<h)o[1]=h;}} /* LUSH bumps dip under the traced ground */
  uint32_t rs=(uint32_t)i*2654435761u^(rtFrame*0x9E3779B9u)^0x68bc21ebu;if(!rs)rs=1;rtRand(&rs);
  q32 t1[3],b1[3];
  q32 L[3]={0,0,0};
  q32 sv=0;
  {
  /* direct sun, jittered over the disc */
  {q32 st[3],sb[3];const q32 ld[3]={LX,LY,LZ};onb(ld,st,sb);
    const q32 r=QM(RT_SUNR,qsqrt(rtF(&rs))),a=QM(TAU,rtF(&rs)),cu=QM(r,qcos(a)),cv=QM(r,qsin(a));
    q32 d[3]={ld[0]+QM(st[0],cu)+QM(sb[0],cv),ld[1]+QM(st[1],cu)+QM(sb[1],cv),ld[2]+QM(st[2],cu)+QM(sb[2],cv)};const q32 dl=QD(QI(1),qsqrt(QM(d[0],d[0])+QM(d[1],d[1])+QM(d[2],d[2])));d[0]=QM(d[0],dl);d[1]=QM(d[1],dl);d[2]=QM(d[2],dl);
    const q32 ndl=QM(nr[0],d[0])+QM(nr[1],d[1])+QM(nr[2],d[2]);
    if(det){if(QM(nr[0],ld[0])+QM(nr[1],ld[1])+QM(nr[2],ld[2])>0&&!shadowed(o,d,QI(90),!(fl&4)))sv=QI(1);}  /* detail pixels: the sun is applied per pixel with the bumped normal */
    else if(ndl>0&&!shadowed(o,d,QI(90),!(fl&4)))for(int k=0;k<3;k++)L[k]+=QM(SUNC[k],ndl);}
  /* one diffuse bounce: cosine-weighted, so the estimator is just the incoming radiance */
  {onb(nr,t1,b1);const q32 r1=rtF(&rs),r2=rtF(&rs),rr_=qsqrt(r1),a=QM(TAU,r2),u=QM(rr_,qcos(a)),v=QM(rr_,qsin(a)),w=qsqrt(qmax(0,QI(1)-r1));
    const q32 d[3]={QM(t1[0],u)+QM(b1[0],v)+QM(nr[0],w),QM(t1[1],u)+QM(b1[1],v)+QM(nr[1],w),QM(t1[2],u)+QM(b1[2],v)+QM(nr[2],w)};
    Ray r;
    if(!closest(o,d,QI(30),&r)){for(int k=0;k<3;k++)L[k]+=QM(rtSkyAmb[k],RT_SKYK);} /* open sky: its average, so misses add no noise */
    else{const RTri*h=&r.hb->t[r.hit];q32 hn[3]={h->n[0],h->n[1],h->n[2]};if(QM(hn[0],d[0])+QM(hn[1],d[1])+QM(hn[2],d[2])>0){hn[0]=-hn[0];hn[1]=-hn[1];hn[2]=-hn[2];}
      const q32 vis=QM(hn[0],LX)+QM(hn[1],LY)+QM(hn[2],LZ)>0?rtSunVis((RTri*)h):0;
      for(int k=0;k<3;k++)L[k]+=QM(h->c[k],(QM(SUNC[k],vis)+QM(RT_AMBQ,RT_SKYC[k])+(inCh?CH_GLOW[k]:peace&&muOn&&px>MUX0&&px<MUX1&&pz>MUZ0&&pz<MUZ1&&py<MUYT?MU_GLOW[k]:0)));}
  }
  }
  /* temporal accumulation with the reprojected history */
  if(hist){const q32 a=QI(1)/(cnt+1);for(int k=0;k<3;k++)L[k]=hist[k]+QM((L[k]-hist[k]),a);if(det)sv=rtSvp[hj]+QM((sv-rtSvp[hj]),a);}
  else cnt=0;
  rtSv[i]=sv;
  rtCnt[i]=(uint8_t)(cnt<RT_HIST?cnt+1:RT_HIST);
  Lo[0]=L[0];Lo[1]=L[1];Lo[2]=L[2];
}
/* water: traced every frame, one mirror ray (deterministic, so no noise) plus the sun glint */
static void rtWaterPixel(int x,int y){
  const int i=y*W+x;if(gWz[i]<=0)return;
  const q32 z=QD(QI(1),gWz[i]),xc=QD(QM((QI(x)+QL(5,10)-HW),z),FOC),yc=QD(QM((HH-(QI(y)+QL(5,10))),z),FOC);
  const q32 px=QM(M00,xc)+QM(M10,yc)+QM(M20,z)+CX,py=QM(M11,yc)+QM(M21,z)+CY,pz=QM(M02,xc)+QM(M12,yc)+QM(M22,z)+CZ;
  q32 n[3]={gWn[i*3],gWn[i*3+1]+QL(6,10),gWn[i*3+2]};{const q32 l=QD(QI(1),qsqrt(QM(n[0],n[0])+QM(n[1],n[1])+QM(n[2],n[2])));n[0]=QM(n[0],l);n[1]=QM(n[1],l);n[2]=QM(n[2],l);} /* calm the facets a little */
  q32 d[3]={(px-CX),(py-CY),(pz-CZ)};{const q32 l=QD(QI(1),qsqrt(QM(d[0],d[0])+QM(d[1],d[1])+QM(d[2],d[2])));d[0]=QM(d[0],l);d[1]=QM(d[1],l);d[2]=QM(d[2],l);}
  q32 dn=QM(d[0],n[0])+QM(d[1],n[1])+QM(d[2],n[2]);if(dn>-QL(2,100))dn=-QL(2,100);
  q32 r[3]={d[0]-QM(2*dn,n[0]),d[1]-QM(2*dn,n[1]),d[2]-QM(2*dn,n[2])};if(r[1]<QL(3,100)){r[1]=QL(3,100);const q32 l=QD(QI(1),qsqrt(QM(r[0],r[0])+QM(r[1],r[1])+QM(r[2],r[2])));r[0]=QM(r[0],l);r[1]=QM(r[1],l);r[2]=QM(r[2],l);}
  const q32 o[3]={px+QM(n[0],QL(4,100)),py+QM(n[1],QL(4,100)),pz+QM(n[2],QL(4,100))},ld[3]={LX,LY,LZ};
  q32 rc[3];Ray ray;
  if(closest(o,r,QI(80),&ray)){const RTri*h=&ray.hb->t[ray.hit];q32 hn[3]={h->n[0],h->n[1],h->n[2]};if(QM(hn[0],r[0])+QM(hn[1],r[1])+QM(hn[2],r[2])>0){hn[0]=-hn[0];hn[1]=-hn[1];hn[2]=-hn[2];}
    const q32 vis=QM(hn[0],ld[0])+QM(hn[1],ld[1])+QM(hn[2],ld[2])>0?rtSunVis((RTri*)h):0;
    for(int k=0;k<3;k++)rc[k]=QM(h->c[k],(QM(SUNC[k],vis)+QM(QL(42,100),RT_SKYC[k])));
    const q32 f=clampd(QM((ray.t-FOG0),FOGK),0,QI(1));rc[0]+=QM((FR/255-rc[0]),f);rc[1]+=QM((FG/255-rc[1]),f);rc[2]+=QM((FB/255-rc[2]),f);}
  else{const q32 e=qasin(clampd(r[1],QI(-1),QI(1))),a=qatan2(r[0],r[2]);const int u=QT(qfloor(QD(a,TAU)*LSKW))&(LSKW-1),rw=clampi(QT(qfloor(QD((SKE1-e),(SKE1-SKE0))*LSKH)),0,LSKH-1);
    const uint32_t p=LSKY[rw*LSKW+u];rc[0]=QD(QI(((p>>16)&255)),QI(255));rc[1]=QD(QI(((p>>8)&255)),QI(255));rc[2]=QD(QI((p&255)),QI(255));}
  const int sun=!shadowed(o,ld,QI(90),1);const q32 ndl=qmax(0,QM(n[0],ld[0])+QM(n[1],ld[1])+QM(n[2],ld[2]));
  const uint32_t wc=gWc[i];const q32 lit=QL(5,10)+(sun?QM(QL(62,100),ndl):0);
  const q32 c=QI(1)+dn,fr=QL(8,100)+QM(QM(QM(QM(QL(92,100),c),c),c),c);
  const q32 sp=QM(r[0],ld[0])+QM(r[1],ld[1])+QM(r[2],ld[2]),spec=(sun&&sp>0)?qpow(sp,QI(400))*5+QM(qpow(sp,QI(40)),QL(5,10)):0;
  q32*W4=rtW+i*4;
  W4[0]=QM((QM(QD(QI(((wc>>16)&255)),QI(255)),lit)),(QI(1)-fr))+QM(rc[0],fr)+QM(spec,SUNC[0]);
  W4[1]=QM((QM(QD(QI(((wc>>8)&255)),QI(255)),lit)),(QI(1)-fr))+QM(rc[1],fr)+QM(spec,SUNC[1]);
  W4[2]=QM((QM(QD(QI((wc&255)),QI(255)),lit)),(QI(1)-fr))+QM(rc[2],fr)+QM(spec,SUNC[2]);
  W4[3]=qmin(QI(1),QD(QI(gWa[i]),QI(255))+QM(fr,QL(5,10))+spec);
}
/* Chambord detail pixels: rebuild the relief, and trace a mirror ray off the bumped normal for polished materials */
static void rtDetailPixel(int x,int y){
  const int i=y*W+x;const int m=gMat[i];if(!(gFlg[i]&1)||!m)return;
  const q32 z=rtZ[i],xc=QD(QM((QI(x)+QL(5,10)-HW),z),FOC),yc=QD(QM((HH-(QI(y)+QL(5,10))),z),FOC);
  const q32 p[3]={QM(M00,xc)+QM(M10,yc)+QM(M20,z)+CX,QM(M11,yc)+QM(M21,z)+CY,QM(M02,xc)+QM(M12,yc)+QM(M22,z)+CZ};
  const q32*n=gNrm+i*3;q32*dn=rtDn+i*3;
  kDetail(m,p,n,QD(z,FOC),dn,rtDa+i*3,rtDc+i,rtDm+i);
  q32*sp=rtSpec+i*3,*rf=rtRf+i*3;sp[0]=sp[1]=sp[2]=0;rf[0]=rf[1]=rf[2]=0;
  const q32 gl=KMG[m];if(gl<=0)return;
  q32 d[3]={(p[0]-CX),(p[1]-CY),(p[2]-CZ)};{const q32 l=QD(QI(1),qsqrt(QM(d[0],d[0])+QM(d[1],d[1])+QM(d[2],d[2])));d[0]=QM(d[0],l);d[1]=QM(d[1],l);d[2]=QM(d[2],l);}
  q32 dd=QM(d[0],dn[0])+QM(d[1],dn[1])+QM(d[2],dn[2]);if(dd>-QL(2,100))dd=-QL(2,100);
  q32 r[3]={d[0]-QM(2*dd,dn[0]),d[1]-QM(2*dd,dn[1]),d[2]-QM(2*dd,dn[2])};
  {const q32 rn=QM(r[0],n[0])+QM(r[1],n[1])+QM(r[2],n[2]);if(rn<QL(3,100)){for(int k=0;k<3;k++)r[k]+=QM(n[k],(QL(3,100)-rn));const q32 l=QD(QI(1),qsqrt(QM(r[0],r[0])+QM(r[1],r[1])+QM(r[2],r[2])));r[0]=QM(r[0],l);r[1]=QM(r[1],l);r[2]=QM(r[2],l);}}
  const q32 ld[3]={LX,LY,LZ};
  const q32 c=QI(1)+dd,c5=QM(QM(QM(QM(c,c),c),c),c),met=KMM[m],f0=met>0?QL(65,100):QL(4,100),w=QM(gl,(f0+QM((QI(1)-f0),c5)));
  const q32 rl=QM(r[0],ld[0])+QM(r[1],ld[1])+QM(r[2],ld[2]),hl=rl>0?QM(rtSv[i],(QM(qpow(rl,QI(60)+gl*500),(QI(3)+gl*14)))):0;
  const uint32_t a=gAlb[i];const q32 tn[3]={met>0?QD(QI(((a>>16)&255)),QI(255)):QI(1),met>0?QD(QI(((a>>8)&255)),QI(255)):QI(1),met>0?QD(QI((a&255)),QI(255)):QI(1)};
  for(int k=0;k<3;k++)sp[k]=QM(QM(QM(hl,SUNC[k]),gl),tn[k]);
  if(w<QL(12,1000)){for(int k=0;k<3;k++)rf[k]=QM(QM(QM(w,QL(35,100)),RT_SKYC[k]),tn[k]);return;}   /* too faint to be worth a ray */
  if((x+y+rtFrame)&1){rf[0]=QI(-1);return;}                                     /* checkerboard: the shade pass borrows the neighbours' */
  const q32 eps=(QL(2,100)+QM(z,QL(12,10000))),o[3]={p[0]+QM(n[0],eps),p[1]+QM(n[1],eps),p[2]+QM(n[2],eps)};
  q32 rc[3];Ray ray;
  if(closest(o,r,QI(70),&ray)){const RTri*h=&ray.hb->t[ray.hit];q32 hn[3]={h->n[0],h->n[1],h->n[2]};if(QM(hn[0],r[0])+QM(hn[1],r[1])+QM(hn[2],r[2])>0){hn[0]=-hn[0];hn[1]=-hn[1];hn[2]=-hn[2];}
    const q32 vis=QM(hn[0],ld[0])+QM(hn[1],ld[1])+QM(hn[2],ld[2])>0?rtSunVis((RTri*)h):0;
    for(int k=0;k<3;k++)rc[k]=QM(h->c[k],(QM(SUNC[k],vis)+QM(QL(4,10),RT_SKYC[k])));
    const q32 f=clampd(QM((ray.t-FOG0),FOGK),0,QI(1));rc[0]+=QM((FR/255-rc[0]),f);rc[1]+=QM((FG/255-rc[1]),f);rc[2]+=QM((FB/255-rc[2]),f);}
  else skyRad(r,rc);
  for(int k=0;k<3;k++)rf[k]=QM(QM(rc[k],w),tn[k]);
}
#define RT_EXPO QL(142,100)  /* exposure: the LUSH palette wants to come out bright */
#define RT_SAT QL(122,100)   /* a little extra saturation after tone mapping */
static inline int tone(q32 x){ /* extended Reinhard, white at 2.2 */
  x=QM(x,RT_EXPO);x=QD(QM(x,(QI(1)+QD(x,QL(484,100)))),(QI(1)+x));return x>=QI(1)?255:x<=0?0:QT((x*255+QL(5,10)));}
static void rtShadePixel(int x,int y){
  const int i=y*W+x;const uint8_t fl=gFlg[i];uint32_t c;
  if(!fl)c=pix[i];
  else{const uint32_t a=gAlb[i];q32 r=QI((a>>16)&255),g=QI((a>>8)&255),b=QI(a&255);
    if(fl&1){ /* edge-aware 5x5 over the accumulated light (3x3 once the history is long) */
      const q32*n0=gNrm+i*3;const q32 z0=rtZ[i];const int cn=rtCnt[i],R=cn>=8?1:2,det=gMat[i]!=0;q32 sw=QI(1)+cn*QL(4,10),s[3],svf=det?QM(rtSv[i],sw):0;for(int k=0;k<3;k++)s[k]=QM(rtL[i*3+k],sw);
      for(int oy=-R;oy<=R;oy++)for(int ox=-R;ox<=R;ox++){if(!ox&&!oy)continue;const int X=x+ox,Y=y+oy;if(X<0||Y<0||X>=W||Y>=H)continue;const int j=Y*W+X;
        if((gFlg[j]&5)!=(fl&5)||qabs(rtZ[j]-z0)>QM(QL(25,1000),z0)*(abs(ox)+abs(oy))+QL(3,100))continue;
        if((gMat[j]!=0)!=det)continue;
        const q32*nj=gNrm+j*3;const q32 nd=QM(n0[0],nj[0])+QM(n0[1],nj[1])+QM(n0[2],nj[2]);if(nd<QL(8,10))continue;
        const q32 w=QD((nd-QL(8,10))*5,QI((abs(ox)+abs(oy))));for(int k=0;k<3;k++)s[k]+=QM(rtL[j*3+k],w);if(det)svf+=QM(rtSv[j],w);sw+=w;}
      if(det){ /* the filtered bounce light, darkened in the hollows, plus the sun on the bumped normal, plus the mirror */
        const int m=gMat[i];const q32*dn=rtDn+i*3,*da=rtDa+i*3,*sp=rtSpec+i*3;const q32 ndl=qmax(0,QM(dn[0],LX)+QM(dn[1],LY)+QM(dn[2],LZ)),sun=QM(QM(QD(svf,sw),ndl),rtDm[i]),cv=rtDc[i],kd=QI(1)-QM(KMM[m],QL(75,100));
        q32 mr[3]={0,0,0};const q32*rf=rtRf+i*3;
        if(rf[0]>=0){mr[0]=rf[0];mr[1]=rf[1];mr[2]=rf[2];}
        else{int nn=0;static const int NB[4][2]={{-1,0},{1,0},{0,-1},{0,1}};
          for(int q=0;q<4;q++){const int X=x+NB[q][0],Y=y+NB[q][1];if(X<0||Y<0||X>=W||Y>=H)continue;const int j=Y*W+X;if(gMat[j]!=m||rtRf[j*3]<0||qabs(rtZ[j]-z0)>QM(QL(5,100),z0)+QL(5,100))continue;
            for(int k=0;k<3;k++)mr[k]+=rtRf[j*3+k];nn++;}
          if(nn>1)for(int k=0;k<3;k++)mr[k]/=nn;}
        const q32 cl[3]={r,g,b};q32 o3[3];for(int k=0;k<3;k++)o3[k]=QM(QM(QM((cl[k]/255),da[k]),kd),(QM(QD(s[k],sw),cv)+QM(SUNC[k],sun)))+QM((sp[k]+mr[k]),cv);
        r=QI(tone(o3[0]));g=QI(tone(o3[1]));b=QI(tone(o3[2]));}
      else{r=QI(tone((QD(QM(r/255,s[0]),sw))));g=QI(tone((QD(QM(g/255,s[1]),sw))));b=QI(tone((QD(QM(b/255,s[2]),sw))));}
      const q32 l=QM(QL(3,10),r)+QM(QL(59,100),g)+QM(QL(11,100),b);r=clampd(l+QM((r-l),RT_SAT),0,QI(255));g=clampd(l+QM((g-l),RT_SAT),0,QI(255));b=clampd(l+QM((b-l),RT_SAT),0,QI(255));}
    if(!(fl&4)){const q32 z=(fl&1)?rtZ[i]:QD(QI(1),zb[i]),f=clampd(QM((z-FOG0),FOGK),0,QI(1));r+=QM((FR-r),f);g+=QM((FG-g),f);b+=QM((FB-b),f);}
    c=PACK(r,g,b);}
  if(gWz[i]>0){const q32*W4=rtW+i*4;const q32 f=clampd(QM((QD(QI(1),gWz[i])-FOG0),FOGK),0,QI(1)),a=W4[3];
    q32 r=QI(tone(W4[0])),g=QI(tone(W4[1])),b=QI(tone(W4[2]));r+=QM((FR-r),f);g+=QM((FG-g),f);b+=QM((FB-b),f);
    c=PACK(((c>>16)&255)*(QI(1)-a)+QM(r,a),((c>>8)&255)*(QI(1)-a)+QM(g,a),(c&255)*(QI(1)-a)+QM(b,a));}
  const uint32_t e=gEmi[i];
  if(e){int r=(int)((c>>16)&255)+(int)((e>>16)&255),g=(int)((c>>8)&255)+(int)((e>>8)&255),b=(int)(c&255)+(int)(e&255);
    if(r>255)r=255;
    if(g>255)g=255;
    if(b>255)b=255;
    c=PACK(QI(r),QI(g),QI(b));}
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
  q32 acc[3]={0,0,0},wsum=0;uint32_t rs=12345;
  for(int i=0;i<4096;i++){const q32 r1=rtF(&rs),r2=rtF(&rs),rr_=qsqrt(r1),a=QM(TAU,r2),d[3]={QM(rr_,qcos(a)),qsqrt(QI(1)-r1),QM(rr_,qsin(a))};q32 sk[3];skyRad(d,sk);for(int k=0;k<3;k++)acc[k]+=sk[k];wsum+=QI(1);}
  for(int k=0;k<3;k++)rtSkyAmb[k]=(QD(acc[k],wsum));
  rtSkyAmbOK=1;
}
static void chBuildBVH(void);
static void rtResolve(void){
  if(!rtSkyAmbOK&&LSKY)rtSkyAverage();
  if(rtNT<=1){const long n=sysconf(_SC_NPROCESSORS_ONLN);rtNT=QT(clampd(n>0?QI(n):QI(1),QI(1),QI(32)));}
  if(inCh!=rtWasCh){rtHistOK=0;rtWasCh=inCh;}
  nOcc=0;
  if(inCh){if(!bvK.nd)chBuildBVH();
    {const q32 bh[3]={QL(45,100),QL(95,100),QL(138,100)},br[3]={QL(2,10),QL(24,100),QL(17,100)},k=QI(1)-QM(PL.ch,QL(35,100));for(int s=0;s<3;s++){occ[nOcc][0]=PL.x;occ[nOcc][1]=(PL.y+QM(bh[s],k));occ[nOcc][2]=PL.z;occ[nOcc][3]=br[s];nOcc++;}}}
  else{
  rtPrepareScene();
  for(int i=0;i<nDrones&&nOcc<RT_MAXOCC;i++){const Drone*d=&drones[i];occ[nOcc][0]=d->x;occ[nOcc][1]=d->y;occ[nOcc][2]=d->z;occ[nOcc][3]=(QM(QM(d->cfg->rad,d->cfg->scale),QL(55,100)));nOcc++;}
  if(gstate!=GS_MENU){const q32 bh[3]={QL(45,100),QL(95,100),QL(138,100)},br[3]={QL(2,10),QL(24,100),QL(17,100)},k=PL.alive?QI(1)-QM(PL.ch,QL(35,100)):QL(3,10);
    for(int s=0;s<3&&nOcc<RT_MAXOCC;s++){occ[nOcc][0]=PL.x;occ[nOcc][1]=(PL.y+QM(bh[s],k));occ[nOcc][2]=PL.z;occ[nOcc][3]=br[s];nOcc++;}}
  }
  rtFrame++;
  rtRun(0);rtRun(1);
  /* this frame becomes the history */
  q32*t=rtLp;rtLp=rtL;rtL=t;t=rtZp;rtZp=rtZ;rtZ=t;t=rtSvp;rtSvp=rtSv;rtSv=t;uint8_t*u=rtCntp;rtCntp=rtCnt;rtCnt=u;
  memcpy(rtFp,gFlg,(size_t)W*H);memcpy(rtNp,gNrm,sizeof(q32)*3*(size_t)W*H);
  PCX=CX;PCY=CY;PCZ=CZ;PM[0]=M00;PM[1]=0;PM[2]=M02;PM[3]=M10;PM[4]=M11;PM[5]=M12;PM[6]=M20;PM[7]=M21;PM[8]=M22;PHW=HW;PHH=HH;PFOC=FOC;rtHistOK=1;
}
/* ---- LUSH light cache: the path tracer's BVH, used as a baker ----
 * Sun shadows (trees, houses, hills) and short-range sky occlusion on the ground, baked once per 0.5 m texel
 * into a 384x384 byte map in 8 m tiles and kept. LUSH reads it per ground pixel (bilinear, cool-tinted
 * shadows) and per plant, animal and person at their feet. Tiles near the eye are baked before the frame,
 * farther ones a few per frame, on all cores; craters and new statics only mark tiles stale (they keep
 * their old light until rebaked), so nothing pops. */
static uint8_t lcTile[LCT*LCT];static int lcKey=-1;
static void lcBakeTile(int t){
  const int tx=t%LCT,tz=t/LCT;const q32 ld[3]={LX,LY,LZ};
  /* three sky probes 120 degrees apart at 35 degrees up, turned per texel */
  for(int jz=0;jz<LCTS;jz++)for(int jx=0;jx<LCTS;jx++){
    const int gx=tx*LCTS+jx,gz=tz*LCTS+jz;const q32 x=QI(gx)/2+QL(25,100),z=QI(gz)/2+QL(25,100);
    const q32 o[3]={x,terrainH(x,z)+QL(15,100),z};
    const q32 sun=shadowed(o,ld,QI(70),0)?0:QI(1);
    int occ=0;const q32 a0=QM(hash2(gx,gz,601),TAU);
    for(int k=0;k<3;k++){const q32 a=a0+k*QL(20944,10000),d[3]={QM(qsin(a),QL(82,100)),QL(57,100),QM(qcos(a),QL(82,100))};if(shadowed(o,d,QI(3),0))occ++;}
    const q32 ao=QI(1)-QM(QL(16,100),QI(occ)),f=QM(QL(6,10)+QM(QL(4,10),sun),ao);
    lcMap[gz*LCW+gx]=(uint8_t)clampi(QT(f*255),0,255);
  }
  lcTile[t]=1;
}
typedef struct{const int*list;int n,k,nt;}LcJob;
static void*lcWorker(void*p){const LcJob*j=p;for(int i=j->k;i<j->n;i+=j->nt)lcBakeTile(j->list[i]);return NULL;}
static void lcBakeList(const int*list,int n){
  if(n<=0)return;
  if(rtNT<=1){const long c=sysconf(_SC_NPROCESSORS_ONLN);rtNT=QT(clampd(c>0?QI(c):QI(1),QI(1),QI(32)));}
  const int nt=rtNT<n?rtNT:n;pthread_t th[32];LcJob jb[32];
  for(int k=1;k<nt;k++){jb[k]=(LcJob){list,n,k,nt};if(pthread_create(&th[k],NULL,lcWorker,&jb[k]))jb[k].k=-1;}
  jb[0]=(LcJob){list,n,0,nt};lcWorker(&jb[0]);
  for(int k=1;k<nt;k++){if(jb[k].k<0){LcJob q={list,n,k,nt};lcWorker(&q);}else pthread_join(th[k],NULL);}
}
static void lcStale(q32 x,q32 z,q32 r){ /* the ground changed here: rebake when there is time */
  const int x0=clampi(QT(qfloor(QD(x-r,QI(8)))),0,LCT-1),x1=clampi(QT(qfloor(QD(x+r,QI(8)))),0,LCT-1),z0=clampi(QT(qfloor(QD(z-r,QI(8)))),0,LCT-1),z1=clampi(QT(qfloor(QD(z+r,QI(8)))),0,LCT-1);
  for(int tz=z0;tz<=z1;tz++)for(int tx=x0;tx<=x1;tx++)if(lcTile[tz*LCT+tx]==1)lcTile[tz*LCT+tx]=2;
}
/* before a LUSH frame on the steppe: all unbaked tiles within 28 m now, then the nearest others, a few per frame */
static void lcPrepare(void){
  if(!lcMap){lcMap=malloc((size_t)LCW*LCW);memset(lcMap,255,(size_t)LCW*LCW);memset(lcTile,0,sizeof lcTile);}
  rtPrepareScene();
  const int key=rtStaticsBuilt;if(key!=lcKey){for(int t=0;t<LCT*LCT;t++)if(lcTile[t]==1)lcTile[t]=2;lcKey=key;}
  static int now[LCT*LCT],later[LCT*LCT];static q32 dl[LCT*LCT];int nn=0,nl=0;
  for(int t=0;t<LCT*LCT;t++){if(lcTile[t]==1)continue;
    const q32 d=hyp2(QI((t%LCT)*8+4)-CX,QI((t/LCT)*8+4)-CZ);if(d>FAR+QI(12))continue;
    if(lcTile[t]==0&&d<QI(28))now[nn++]=t;else{int i=nl++;while(i>0&&dl[i-1]>d){later[i]=later[i-1];dl[i]=dl[i-1];i--;}later[i]=t;dl[i]=d;}}
  lcBakeList(now,nn);lcBakeList(later,nl<3?nl:3);
}
/* light at a point on the ground, 0..256 (256 = full sun, open sky) */
static int lcAt(q32 x,q32 z){
  if(!lcMap||!lcOn)return 256;
  const q32 u=x*2-QL(5,10),v=z*2-QL(5,10);const int ix=QT(qfloor(u)),iz=QT(qfloor(v));if(ix<0||iz<0||ix>=LCW-1||iz>=LCW-1)return 256;
  const int fx=(int)((u-qfloor(u))>>24),fz=(int)((v-qfloor(v))>>24);const uint8_t*m=lcMap+iz*LCW+ix;
  const int a=m[0]*(256-fx)+m[1]*fx,b=m[LCW]*(256-fx)+m[LCW+1]*fx;return ((a*(256-fz)+b*fz)>>16)*256/255;
}


enum{OV_MENU,OV_PAUSE,OV_DEAD};
static void showOverlay(int kind);
static int projectPt(q32 x,q32 y,q32 z,q32*o);
static void setFar(q32 far,q32 fog0){FAR=far;FOG0=fog0;FOGK=QD(QI(1),(far-fog0));}
static void grabMouse(void);
/* flat-colour material in any renderer (the colour is what LUSH shows; the textured modes divide the texture back out) */
static void cMat(int tex,q32 r,q32 g,q32 b,q32 L,int blend,int two){
  const q32*A=LUSHY?LUSHC[tex]:TEXA[tex];
  setMat(tex,QD(r,maxd(QI(8),A[0])),QD(g,maxd(QI(8),A[1])),QD(b,maxd(QI(8),A[2])),L,blend,two);
  if(MODE==M_VECTOR){const q32 k=blend==2?QI(1):QM(L,QL(8,10));setWire(mind(QI(255),QM(r,k)),mind(QI(255),QM(g,k)),mind(QI(255),QM(b,k)));}
}
/* world triangle with wire edges (mask bits ab, bc, ca) */
static void ctri(q32 ax,q32 ay,q32 az,q32 bx,q32 by,q32 bz,q32 cx,q32 cy,q32 cz,int mask){
  camXf(ax,ay,az,0);camXf(bx,by,bz,5);camXf(cx,cy,cz,10);CV[3]=CV[4]=CV[8]=CV[9]=CV[13]=CV[14]=0;tri3(mask);
}
/* ---- the Starrett C604R-6 steel rule with No. 4 (4R) graduations: a measuring tool you can take out anywhere (G) ----
   6 in x 3/4 in x 3/64 in, spring-tempered steel, satin chrome, end graduated. Front: quick-reading 32nds along the
   top edge (figured 8 16 24), 64ths along the bottom edge (figured 16 32 48), one row of inch figures. Back: 8ths and
   16ths. Take it out, F or click sets the zero end on the surface under the crosshair, the rule lies along the line to
   where you aim and reads to the nearest 1/64 in; F again leaves it lying there, once more starts a new measurement. */
#define RULE_L QL(1524,10000)
#define RULE_W QL(1905,100000)
#define RULE_T QL(11906,10000000)
#define RULE_IN QL(254,10000)
static Mesh M_RULE,M_RULEMID,M_RULELO;static int ruleBuilt=0,ruleOut=0,msState=0,aimOK=0;
static q32 msA[3],msB[3],msN[3],aimP[3],aimN[3];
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
static void rText(MB*mb,const char*s,q32 x,q32 z,q32 h,int back,Col3 ink){
  const q32 p=h/5,adv=p*4;const int n=(int)strlen(s);const q32 x0=x-(n*adv-p)/2;
  const q32 y=back?-QL(4,100000):RULE_T+QL(4,100000);const V3 nr=back?V(0,QI(-1),0):V(0,QI(1),0);
  for(int i=0;i<n;i++){const int g=rGlyph(s[i]);
    for(int r=0;r<5;r++)for(int c=0;c<3;c++){if(!(g>>(14-r*3-c)&1))continue;
      const q32 gx=back?x0+(n-1-i)*adv+(2-c)*p:x0+i*adv+c*p,gz=z+h/2-(r+1)*p;
      mbQuadN(mb,V(gx,y,gz),V(gx+p,y,gz),V(gx+p,y,gz+p),V(gx,y,gz+p),TX_FLAT,ink,nr,0);}}
}
static void rLine(MB*mb,q32 x,q32 z0,q32 z1,int back,Col3 ink){
  const q32 w=QL(6,100000),y=back?-QL(4,100000):RULE_T+QL(4,100000);const V3 nr=back?V(0,QI(-1),0):V(0,QI(1),0);
  mbQuadN(mb,V(x-w,y,z0),V(x+w,y,z0),V(x+w,y,z1),V(x-w,y,z1),TX_FLAT,ink,nr,0);}
/* line lengths in mm, from the edge */
static q32 rLen32(int i){return i%32==0?QL(55,10):i%16==0?QL(44,10):i%8==0?QL(36,10):i%4==0?QI(3):i%2==0?QL(24,10):QL(17,10);}
static q32 rLen64(int j){return j%64==0?QL(55,10):j%32==0?QL(46,10):j%16==0?QL(39,10):j%8==0?QL(33,10):j%4==0?QL(27,10):j%2==0?QL(21,10):QL(15,10);}
static void ruleFront(MB*mb,int full,Col3 ink){
  const q32 mm=QL(1,1000);
  for(int i=1;i<192;i++){if(!full&&i%4)continue;const q32 x=i*RULE_IN/32,l=QM(rLen32(i),mm);rLine(mb,x,RULE_W-l,RULE_W,0,ink);
    if(full&&i%8==0&&i%32){char b[4];snprintf(b,sizeof b,"%d",i%32);rText(mb,b,x,RULE_W-l-QM(QL(95,100),mm),QM(QL(13,10),mm),0,ink);}}
  for(int j=1;j<384;j++){if(!full&&j%8)continue;const q32 x=j*RULE_IN/64,l=QM(rLen64(j),mm);rLine(mb,x,0,l,0,ink);
    if(full&&j%16==0&&j%64){char b[4];snprintf(b,sizeof b,"%d",j%64);rText(mb,b,x,l+QM(QL(95,100),mm),QM(QL(13,10),mm),0,ink);}}
  for(int k=1;k<6;k++){char b[2]={(char)('0'+k),0};rText(mb,b,k*RULE_IN+QM(QL(18,10),mm),QM(RULE_W,QL(5,10)),QM(QL(32,10),mm),0,ink);}
  if(!full)return;
  rText(mb,"STARRETT",QM(QL(5,10),RULE_IN),QM(RULE_W,QL(5,10))+QM(QI(1),mm),QM(QL(12,10),mm),0,ink);rText(mb,"USA",QM(QL(5,10),RULE_IN),QM(RULE_W,QL(5,10))-QM(QI(1),mm),QM(QI(1),mm),0,ink);
  rText(mb,"No.4R",QM(QL(55,10),RULE_IN),QM(RULE_W,QL(5,10)),QM(QL(13,10),mm),0,ink);
}
static void ruleBuild(void){
  if(ruleBuilt)return;
  ruleBuilt=1;
  const Col3 CH=CL(QD(QI(200),QI(255)),QD(QI(203),QI(255)),QD(QI(207),QI(255))),INK=CL(QD(QI(20),QI(255)),QD(QI(20),QI(255)),QD(QI(22),QI(255)));MB mb;const q32 mm=QL(1,1000);
  mbInit(&mb,QI(32));mbBox(&mb,0,0,0,RULE_L,RULE_T,RULE_W,TX_FLAT,CH,NULL);M_RULELO=mbMesh(&mb);
  mbInit(&mb,QI(32));mbBox(&mb,0,0,0,RULE_L,RULE_T,RULE_W,TX_FLAT,CH,NULL);ruleFront(&mb,0,INK);M_RULEMID=mbMesh(&mb);
  mbInit(&mb,QI(32));mbBox(&mb,0,0,0,RULE_L,RULE_T,RULE_W,TX_FLAT,CH,NULL);ruleFront(&mb,1,INK);
  /* back: 8ths along one edge, 16ths along the other, inch figures, the catalogue number */
  for(int i=1;i<48;i++){const q32 x=i*RULE_IN/8,l=QM((i%8==0?QL(55,10):i%4==0?QI(4):i%2==0?QL(32,10):QL(25,10)),mm);rLine(&mb,x,0,l,1,INK);}
  for(int i=1;i<96;i++){const q32 x=i*RULE_IN/16,l=QM((i%16==0?QL(55,10):i%8==0?QL(42,10):i%4==0?QL(34,10):i%2==0?QL(28,10):QL(21,10)),mm);rLine(&mb,x,RULE_W-l,RULE_W,1,INK);}
  for(int k=1;k<6;k++){char b[2]={(char)('0'+k),0};rText(&mb,b,k*RULE_IN-QM(QL(18,10),mm),QM(RULE_W,QL(5,10)),QM(QL(32,10),mm),1,INK);}
  rText(&mb,"C604R",RULE_L-QM(QL(55,100),RULE_IN),QM(RULE_W,QL(5,10)),QM(QL(13,10),mm),1,INK);
  M_RULE=mbMesh(&mb);
}
/* a rule frame: zero end at o, length along u, face normal n, width toward w = u x n */
static M34 ruleFrame(const q32*o,const q32*u,const q32*n){
  const q32 w[3]={QM(u[1],n[2])-QM(u[2],n[1]),QM(u[2],n[0])-QM(u[0],n[2]),QM(u[0],n[1])-QM(u[1],n[0])};
  return mRaw(u[0],n[0],w[0],o[0],u[1],n[1],w[1],o[1],u[2],n[2],w[2],o[2]);}
static void ruleDraw(M34 M,q32 dist,int cam){
  const Mesh*m=dist<QL(9,10)?&M_RULE:dist<QI(5)?&M_RULEMID:&M_RULELO;
  RT_MID=KM_STEEL;drawMeshO(m,M,DO(.cam=cam));RT_MID=0;}
/* the surface under the crosshair, read back from the depth buffer before anything else goes on top */
static int rulePoint(int x,int y,q32*P){const q32 zv=zb[y*W+x];if(zv<=QI(1)/90)return 0;const q32 z=QD(QI(1),zv),xc=QD(QM((QI(x)+QL(5,10)-HW),z),FOC),yc=QD(QM((HH-(QI(y)+QL(5,10))),z),FOC);
  P[0]=QM(M00,xc)+QM(M10,yc)+QM(M20,z)+CX;P[1]=QM(M11,yc)+QM(M21,z)+CY;P[2]=QM(M02,xc)+QM(M12,yc)+QM(M22,z)+CZ;return 1;}
/* plane through P, A, B; true when A2 and B2 (two pixels out) lie on it as well */
static int rulePlane(const q32*P,const q32*A,const q32*B,const q32*A2,const q32*B2,q32 tol,q32*n){
  const q32 a[3]={A[0]-P[0],A[1]-P[1],A[2]-P[2]},b[3]={B[0]-P[0],B[1]-P[1],B[2]-P[2]};
  n[0]=QM(a[1],b[2])-QM(a[2],b[1]);n[1]=QM(a[2],b[0])-QM(a[0],b[2]);n[2]=QM(a[0],b[1])-QM(a[1],b[0]);const q32 l=hyp3(n[0],n[1],n[2]);if(l<QEPS)return 0;
  for(int i=0;i<3;i++)n[i]=QD(n[i],l);
  return qabs(QM((A2[0]-P[0]),n[0])+QM((A2[1]-P[1]),n[1])+QM((A2[2]-P[2]),n[2]))<tol&&qabs(QM((B2[0]-P[0]),n[0])+QM((B2[1]-P[1]),n[1])+QM((B2[2]-P[2]),n[2]))<tol;}
static void ruleAim(void){
  aimOK=0;if(!ruleOut||gstate!=GS_PLAY)return;
  const int cx=W/2,cy=H/2;if(cx<3||cy<3)return;
  q32 P[3],S[8][3];  /* L R U D, then L2 R2 U2 D2 */
  if(!rulePoint(cx,cy,P))return;
  int ok[8];for(int q=0;q<8;q++){const int k=q<4?1:2,dx=(q&3)==0?-k:(q&3)==1?k:0,dy=(q&3)==2?-k:(q&3)==3?k:0;ok[q]=rulePoint(cx+dx,cy+dy,S[q]);}
  const q32 f[3]={M20,M21,M22};  /* the exact view ray through the crosshair */
  const q32 v[3]={P[0]-CX,P[1]-CY,P[2]-CZ},dist=hyp3(v[0],v[1],v[2]),tol=QL(1,10000)+QM(dist,QL(3,10000));
  /* find the face under the crosshair: the four quadrants round the centre sample, each checked two pixels out,
     so an edge right next to the crosshair still gives the face it belongs to */
  q32 n[3];int flat=0;
  for(int qd=0;qd<4&&!flat;qd++){const int h=qd&1,vv=2+(qd>>1);if(!ok[h]||!ok[vv]||!ok[h+4]||!ok[vv+4])continue;
    flat=rulePlane(P,S[h],S[vv],S[h+4],S[vv+4],tol,n);}
  if(!flat){n[0]=-f[0];n[1]=-f[1];n[2]=-f[2];}
  if(QM(n[0],f[0])+QM(n[1],f[1])+QM(n[2],f[2])>0)for(int i=0;i<3;i++)n[i]=-n[i];
  /* on a face, slide the point onto the true centre ray (the sample sits half a pixel off it) */
  const q32 fn=QM(f[0],n[0])+QM(f[1],n[1])+QM(f[2],n[2]);
  if(flat&&fn<-QL(5,100)){const q32 t=QD((QM(v[0],n[0])+QM(v[1],n[1])+QM(v[2],n[2])),fn);P[0]=CX+QM(f[0],t);P[1]=CY+QM(f[1],t);P[2]=CZ+QM(f[2],t);}
  for(int i=0;i<3;i++){aimP[i]=P[i];aimN[i]=n[i];}aimOK=1;
  if(msState==1)for(int i=0;i<3;i++)msB[i]=aimP[i];
}
static void rDot(q32 x,q32 y,q32 z,q32 s){camXf(x,y,z,0);const q32 a=CV[0],b=CV[1],c=CV[2];cvSet(0,a-s,b-QM(s,QL(6,10)),c,0,0);cvSet(5,a+s,b-QM(s,QL(6,10)),c,0,0);cvSet(10,a,b+s,c,0,0);tri3(0);}
static q32 ruleDist(void){return hyp3(msB[0]-msA[0],msB[1]-msA[1],msB[2]-msA[2]);}
/* the measurement: the rule laid from A toward B, flat on the face at A when it can be, walked end to end past 6 in */
static void ruleDrawWorld(void){
  if(!ruleOut||!msState||gstate==GS_MENU)return;
  ruleBuild();
  q32 u[3]={msB[0]-msA[0],msB[1]-msA[1],msB[2]-msA[2]};q32 l=hyp3(u[0],u[1],u[2]);
  if(l<QL(1,100000)){u[0]=M00;u[1]=0;u[2]=M02;const q32 d=QM(u[0],msN[0])+QM(u[2],msN[2]);for(int i=0;i<3;i++)u[i]-=QM(msN[i],d);l=hyp3(u[0],u[1],u[2]);if(l<QL(1,1000000))return;}
  for(int i=0;i<3;i++)u[i]=QD(u[i],l);
  q32 n[3];{const q32 d=QM(msN[0],u[0])+QM(msN[1],u[1])+QM(msN[2],u[2]);for(int i=0;i<3;i++)n[i]=msN[i]-QM(u[i],d);}
  q32 nl=hyp3(n[0],n[1],n[2]);
  if(nl<QL(2,10)){const q32 c[3]={CX-msA[0],CY-msA[1],CZ-msA[2]},d=QM(c[0],u[0])+QM(c[1],u[1])+QM(c[2],u[2]);for(int i=0;i<3;i++)n[i]=c[i]-QM(u[i],d);nl=hyp3(n[0],n[1],n[2]);if(nl<QL(1,1000000))return;}
  for(int i=0;i<3;i++)n[i]=QD(n[i],nl);
  const q32 w[3]={QM(u[1],n[2])-QM(u[2],n[1]),QM(u[2],n[0])-QM(u[0],n[2]),QM(u[0],n[1])-QM(u[1],n[0])};
  const q32 sh=QM(-RULE_W,QL(5,10));  /* the line A-B runs down the middle of the blade */
  const q32 d=ruleDist();const int walks=QT(qfloor(QD(d,RULE_L)-QL(1,1000000000)));
  for(int k=0;k<=walks&&k<40;k++){const q32 o[3]={msA[0]+QM(u[0],RULE_L)*k+QM(n[0],QL(2,10000))+QM(w[0],sh),msA[1]+QM(u[1],RULE_L)*k+QM(n[1],QL(2,10000))+QM(w[1],sh),msA[2]+QM(u[2],RULE_L)*k+QM(n[2],QL(2,10000))+QM(w[2],sh)};
    const q32 cd=hyp3(o[0]+QM(QM(u[0],RULE_L),QL(5,10))-CX,o[1]+QM(QM(u[1],RULE_L),QL(5,10))-CY,o[2]+QM(QM(u[2],RULE_L),QL(5,10))-CZ);
    ruleDraw(ruleFrame(o,u,n),cd,0);}
  /* the reading: a red hairline across the rule at B */
  const q32 h=QL(25,100000),lift=RULE_T+QL(4,10000),e0=sh-QL(4,1000),e1=sh+RULE_W+QL(4,1000);
  q32 q[4][3];for(int c=0;c<4;c++){const q32 a=(c==1||c==2)?h:-h,e=c>=2?e1:e0;for(int i=0;i<3;i++)q[c][i]=msA[i]+QM(u[i],(d+a))+QM(n[i],lift)+QM(w[i],e);}
  RT_SELF=1;cMat(TX_FLAT,QI(235),QI(40),QI(30),QI(1),0,1);
  ctri(q[0][0],q[0][1],q[0][2],q[1][0],q[1][1],q[1][2],q[2][0],q[2][1],q[2][2],0);ctri(q[0][0],q[0][1],q[0][2],q[2][0],q[2][1],q[2][2],q[3][0],q[3][1],q[3][2],0);
  /* and a small bead at A, so you can find the zero end again */
  cMat(TX_FLAT,QI(255),QI(210),QI(80),QI(1),0,1);rDot(msA[0]+QM(n[0],QL(3,1000)),msA[1]+QM(n[1],QL(3,1000)),msA[2]+QM(n[2],QL(3,1000)),QL(4,1000));
  RT_SELF=0;
}
/* in hand: face tilted up toward you, zero end on the left */
static void drawRuleVM(void){
  if(msState)return;
  ruleBuild();
  const q32 bx=QM(QM(qsin(PL.bob),QL(6,1000)),PL.bobAmt),by=QM(QM(-qabs(qcos(PL.bob)),QL(6,1000)),PL.bobAmt),t=QL(95,100);
  const q32 o[3]={-QL(76,1000)+bx,-QL(92,1000)+by-QM(PL.landDip,QL(2,10)),QL(2,10)},u[3]={QI(1),0,0},n[3]={0,qcos(t),-qsin(t)};
  ZS=QI(60);NOFOG=1;setWire(QI(230),QI(230),QI(240));ruleDraw(ruleFrame(o,u,n),0,1);ZS=QI(1);NOFOG=0;
}
static void ruleToggle(void){
  ruleOut=!ruleOut;msState=0;
  if(ruleOut){ruleBuild();toast("STARRETT No. 4 STEEL RULE \xc2\xb7 F or click: zero end here \xc2\xb7 again: read it \xc2\xb7 G: put it away",0xffe8eef4,QL(36,10));}
  sndNoise(0,QL(5,100),FT_BP,QI(5200),QI(3),QL(5,100),QL(2,10),0);sndTone(0,QL(8,100),OSC_SINE,QI(2600),QI(2500),QL(15,1000),QL(2,10),0);
}
static void ruleClick(void){
  if(msState==1){if(!aimOK)return;for(int i=0;i<3;i++)msB[i]=aimP[i];msState=2;sndNoise(0,QL(4,100),FT_BP,QI(3800),QI(4),QL(6,100),0,0);sndTone(0,QL(6,100),OSC_SINE,QI(2200),QI(2200),QL(12,1000),0,0);return;}
  if(!aimOK){toast("Aim the crosshair at something to measure",0xffe8eef4,QL(16,10));return;}
  for(int i=0;i<3;i++){msA[i]=aimP[i];msB[i]=aimP[i];msN[i]=aimN[i];}msState=1;
  sndNoise(0,QL(3,100),FT_BP,QI(4600),QI(4),QL(6,100),0,0);sndTone(0,QL(5,100),OSC_SINE,QI(3000),QI(3000),QL(1,100),0,0);
}
/* inches to the nearest 64th, the way a machinist says it */
static void ruleFmt(q32 m,char*o,size_t n){
  long q=qlround(QD(m,RULE_IN)*64);const long ft=q/(64*12);q-=ft*64*12;const long in=q/64;long num=q%64,den=64;while(num&&!(num&1)){num>>=1;den>>=1;}
  char fr[48]="";if(num)snprintf(fr,sizeof fr,"%s%ld/%ld",in?" ":"",num,den);
  if(ft)snprintf(o,n,"%ld ft %ld%s in",ft,in,fr);else if(in||!num)snprintf(o,n,"%ld%s in",in,fr);else snprintf(o,n,"%s in",fr);
}
/* droned: the signal comes back in PEACE. Same spot, full health, the drones fly home */
static void droneToPeace(void){
  PL.alive=1;PL.hp=QI(100);PL.hurt=0;PL.stam=QI(100);PL.exhausted=0;PL.deathT=0;PL.vx=PL.vz=PL.vy=0;PL.grounded=1;PL.mantleOn=0;PL.crouch=0;
  PL.y=groundAt(PL.x,PL.z,PL.y+QI(1));PL.ecam=PL.y+QL(4,10);nMunis=0;shake=0;flashT=QL(6,10);
  gstate=GS_PLAY;deadShown=1;grabMouse();
  toast("DRONED. YOU WAKE UP IN PEACE.",0xff9fd8ff,QL(34,10));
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
typedef struct{const char*one,*many,*dish;q32 c[3],g[3],sz,ay;int food;}ItemDef;
static const ItemDef ITM[IT_COUNT]={
  {"APPLE","APPLES","a charlotka",{QL(86,100),QL(16,100),QL(1,10)},{QL(55,100),QL(75,100),QL(25,100)},QL(85,1000),QI(1),8},
  {"PEAR","PEARS","compote",{QL(88,100),QL(82,100),QL(3,10)},{QL(5,10),QL(7,10),QL(25,100)},QL(8,100),QL(13,10),8},
  {"CHERRY","CHERRIES","varenyky",{QL(62,100),QL(4,100),QL(8,100)},{QL(6,10),QL(75,100),QL(3,10)},QL(4,100),QI(1),3},
  {"PLUM","PLUMS","povydlo",{QL(38,100),QL(14,100),QL(48,100)},{QL(5,10),QL(65,100),QL(3,10)},QL(6,100),QL(115,100),5},
  {"APRICOT","APRICOTS","apricot jam",{QL(98,100),QL(58,100),QL(16,100)},{QL(6,10),QL(75,100),QL(3,10)},QL(6,100),QI(1),5},
  {"RASPBERRY","RASPBERRIES","raspberry jam",{QL(88,100),QL(16,100),QL(3,10)},{QL(7,10),QL(8,10),QL(5,10)},QL(4,100),QL(12,10),2},
  {"CURRANT","CURRANTS","kysil",{QL(16,100),QL(8,100),QL(22,100)},{QL(5,10),QL(7,10),QL(3,10)},QL(35,1000),QI(1),2},
  {"GOOSEBERRY","GOOSEBERRIES","gooseberry jam",{QL(66,100),QL(82,100),QL(32,100)},{QL(5,10),QL(7,10),QL(3,10)},QL(4,100),QL(11,10),2},
  {"STRAWBERRY","STRAWBERRIES","varenyky",{QL(95,100),QL(12,100),QL(14,100)},{QL(85,100),QL(9,10),QL(7,10)},QL(5,100),QL(12,10),3},
  {"TOMATO","TOMATOES","a summer salad",{QL(92,100),QL(18,100),QL(1,10)},{QL(4,10),QL(7,10),QL(25,100)},QL(8,100),QL(9,10),6},
  {"CUCUMBER","CUCUMBERS","pickles",{QL(22,100),QL(52,100),QL(16,100)},{QL(5,10),QL(8,10),QL(3,10)},QL(5,100),QL(26,10),5},
  {"CABBAGE","CABBAGES","holubtsi",{QL(72,100),QL(9,10),QL(54,100)},{QL(45,100),QL(7,10),QL(35,100)},QL(22,100),QL(9,10),10},
  {"CARROT","CARROTS","borshch",{QL(98,100),QL(48,100),QL(8,100)},{QL(55,100),QL(6,10),QL(2,10)},QL(5,100),QI(1),5},
  {"BEET","BEETS","borshch",{QL(52,100),QL(6,100),QL(2,10)},{QL(5,10),QL(3,10),QL(3,10)},QL(7,100),QI(1),6},
  {"POTATO","POTATOES","deruny",{QL(8,10),QL(64,100),QL(42,100)},{QL(6,10),QL(55,100),QL(4,10)},QL(7,100),QL(8,10),8},
  {"PUMPKIN","PUMPKINS","pumpkin porridge",{QL(98,100),QL(52,100),QL(8,100)},{QL(35,100),QL(6,10),QL(2,10)},QL(3,10),QL(72,100),14},
  {"PEPPER","PEPPERS","stuffed peppers",{QL(96,100),QL(8,10),QL(1,10)},{QL(3,10),QL(6,10),QL(2,10)},QL(6,100),QL(14,10),5},
  {"CORN COB","CORN COBS","grilled corn",{QL(98,100),QL(86,100),QL(32,100)},{QL(55,100),QL(75,100),QL(35,100)},QL(5,100),QI(3),8},
  {"WATERMELON","WATERMELONS","a picnic",{QL(18,100),QL(5,10),QL(16,100)},{QL(3,10),QL(6,10),QL(2,10)},QL(26,100),QL(85,100),14},
  {"SUNFLOWER","SUNFLOWERS","seeds for the winter",{QL(98,100),QL(78,100),QL(1,10)},{QL(5,10),QL(7,10),QL(2,10)},QL(3,10),QI(1),4},
  {"HONEY JAR","HONEY JARS","medivnyk",{QL(95,100),QL(66,100),QL(12,100)},{QL(95,100),QL(66,100),QL(12,100)},QL(8,100),QI(1),12},
  {"EGG","EGGS","syrnyky",{QL(96,100),QL(92,100),QL(82,100)},{QL(96,100),QL(92,100),QL(82,100)},QL(4,100),QL(13,10),6},
  {"JUG OF MILK","JUGS OF MILK","syrnyky",{QL(97,100),QL(97,100),QL(95,100)},{QL(97,100),QL(97,100),QL(95,100)},QL(8,100),QL(14,10),10},
  {"BAG OF WOOL","BAGS OF WOOL","warm socks",{QL(92,100),QL(9,10),QL(82,100)},{QL(92,100),QL(9,10),QL(82,100)},QL(1,10),QI(1),0},
  {"COCONUT","COCONUTS","pina coladas",{QL(46,100),QL(3,10),QL(16,100)},{QL(42,100),QL(58,100),QL(22,100)},QL(13,100),QL(108,100),9},
};
enum{PK_TREE,PK_BUSH,PK_BED,PK_HIVE,PK_COOP,PK_WELL,PK_TABLE,PK_BENCH,PK_CAT,PK_SWING};
#define PSLOT 18
typedef struct{int k,it,plot,ns;q32 x,y,z,r,wet,cd,aux,ph;q32 sp[PSLOT][3];q32 gr[PSLOT];}PThing;
#define PMAXT 640
static PThing pth[PMAXT];static int nPth=0;
typedef struct{q32 x,z,yaw,tx,tz,t,lineT,walk,talkYaw;int st,plot,target,shirt,hat,tool,want,wantN,gifts,name,met;char line[168];}Gard;
#define PMAXG 24
static Gard gard[PMAXG];static int nGard=0;
typedef struct{q32 x,z,yaw,tx,tz,t,peck,walk,flee;int plot,col;}Hen;
static Hen hens[80];static int nHens=0;
typedef struct{q32 x,z,yaw,hx,hz;char n[40];int visited;}Plot;
#define PMAXP 12
static Plot plots[PMAXP];static int nPlots=0;
static int peaceBuilt=0,pWater=0,pHarv=0,pGifts=0,basket[IT_COUNT],pTgt=-1,pTgtG=-1;
static q32 birdT=QI(1),peaceT=0,swingT=0;
static char pPrompt[120];
static Mesh M_PSUN,M_PCONE,M_PJAR,M_PCAN,M_PHOE;
static const char*PLOTN[PMAXP]={"VYSHNYA","YABLUNKA","SONIASHNYK","KALYNA","BARVINOK","MALVA","CHORNOBRYVTSI","LYPA","HRUSHKA","VERBA","MAK","RUTA"};
static const char*GNAME[16]={"KAVUN","SHAMAN","BORSCH","DIDO","TOPOL","VARENYK","OSA","HRIB","BOTSMAN","KUM","LIS","BAMBUK","DOC","ZHUK","FERMER","SOVA"};
static const q32 SHIRTS[8][3]={{QL(3,10),QL(36,100),QL(22,100)},{QL(86,100),QL(86,100),QL(82,100)},{QL(2,10),QL(34,100),QL(62,100)},{QL(62,100),QL(18,100),QL(16,100)},{QL(92,100),QL(8,10),QL(3,10)},{QL(26,100),QL(26,100),QL(28,100)},{QL(4,10),QL(52,100),QL(3,10)},{QL(6,10),QL(66,100),QL(72,100)}};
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
static void pSay(Gard*g,const char*s){snprintf(g->line,sizeof g->line,"%s",s);g->lineT=QL(45,10);}

/* ---- building helpers: a plot frame (origin + yaw) maps local metres to the world ---- */
static q32 pcX,pcZ,pcC,pcS,pcYaw;static int pcPlot;
static void plotFrame(int i){const Plot*p=&plots[i];pcX=p->x;pcZ=p->z;pcC=qcos(p->yaw);pcS=qsin(p->yaw);pcYaw=p->yaw;pcPlot=i;}
static void lw(q32 lx,q32 lz,q32*wx,q32*wz){*wx=pcX+QM(pcC,lx)+QM(pcS,lz);*wz=pcZ-QM(pcS,lx)+QM(pcC,lz);}
static void pStaticW(MB*mb,q32 wx,q32 wz,q32 yaw,q32 dy){const q32 g=terrainH(wx,wz);addStaticTo(mb,mC(2,mT(wx,g+dy,wz),mRY(yaw)),&PSTv,&nPST,&capPST);}
static void pStatic(MB*mb,q32 lx,q32 lz,q32 yaw,q32 dy){q32 wx,wz;lw(lx,lz,&wx,&wz);pStaticW(mb,wx,wz,pcYaw+yaw,dy);}
static void pBox(q32 lx,q32 lz,q32 hx,q32 hz,q32 yaw,q32 h){q32 wx,wz;lw(lx,lz,&wx,&wz);
  addCol((Coll){.k=1,.pc=1,.x=wx,.z=wz,.hx=hx,.hz=hz,.c=qcos(pcYaw+yaw),.s=qsin(pcYaw+yaw),.top=terrainH(wx,wz)+h});}
static void pCirc(q32 wx,q32 wz,q32 r,q32 h){addCol((Coll){.k=0,.pc=1,.x=wx,.z=wz,.r=r,.top=terrainH(wx,wz)+h});}
static PThing*pThing(int k,int it,q32 wx,q32 wz,q32 r){if(nPth>=PMAXT)return NULL;PThing*t=&pth[nPth++];memset(t,0,sizeof*t);
  t->k=k;t->it=it;t->plot=pcPlot;t->x=wx;t->z=wz;t->y=terrainH(wx,wz);t->r=r;t->ph=QM(RNG(),TAU);return t;}
static void pSlot(PThing*t,q32 x,q32 y,q32 z){if(t->ns>=PSLOT)return;t->sp[t->ns][0]=x;t->sp[t->ns][1]=y;t->sp[t->ns][2]=z;
  t->gr[t->ns]=clampd(rr(QL(55,100),QL(16,10)),0,QL(12,10));t->ns++;}
static Col3 cjit(q32 r,q32 g,q32 b,q32 j){const q32 k=QI(1)+rr(-j,j);return CL(QM(r,k),QM(g,k),QM(b,k));}
/* a clump of weeds / tall grass: thin two-sided blades */
static void weeds(MB*mb,q32 x,q32 z,q32 h,int n,Col3 c){
  for(int i=0;i<n;i++){const q32 a=QM(RNG(),TAU),l=QM(h,rr(QL(6,10),QL(12,10))),bx=x+rr(-QL(15,100),QL(15,100)),bz=z+rr(-QL(15,100),QL(15,100)),lean=rr(QL(1,10),QL(45,100));
    const q32 tx=bx+QM(QM(qsin(a),lean),l),tz=bz+QM(QM(qcos(a),lean),l),wx=QM(qcos(a),QL(5,100)),wz=QM(-qsin(a),QL(5,100));
    mbTri(mb,V(bx-wx,0,bz-wz),V(bx+wx,0,bz+wz),V(tx,l,tz),TX_FLAT,cjit(c.r,c.g,c.b,QL(15,100)),7,1,NULL,NULL);}}
static void flowerDots(MB*mb,q32 x,q32 y,q32 z,q32 r,int n,Col3 c){for(int i=0;i<n;i++){const int st=mb->n;mbOcta(mb,r,TX_FLAT,c);
  mbXf(mb,st,mT(x+rr(-QL(2,10),QL(2,10)),y+rr(-QL(15,100),QL(2,10)),z+rr(-QL(2,10),QL(2,10))));}}

/* ---- the buildings and plants ---- */
static void pHouse(q32 lx,q32 lz,const q32*paint,int roofKind){
  MB mb;mbInit(&mb,QI(32));const q32 hl=QL(24,10),hw=QL(19,10),wh=QL(25,10);const Col3 pc=CL(paint[0],paint[1],paint[2]),wc=CL(QL(95,100),QL(95,100),QL(92,100)),gl=CL(QL(16,100),QL(2,10),QL(24,100));
  const Col3 rc=roofKind==0?CL(QL(42,100),QL(62,100),QL(48,100)):roofKind==1?W1:CL(QL(62,100),QL(66,100),QL(7,10));const int rt=roofKind==1?TX_ROOF:TX_FLAT;
  mbBox(&mb,-hl-QL(1,10),-QL(7,10),-hw-QL(1,10),hl+QL(1,10),QL(4,10),hw+QL(1,10),TX_CONC,CL(QL(8,10),QL(78,100),QL(74,100)),"b");
  mbBox(&mb,-hl,QL(4,10),-hw,hl,wh,hw,TX_PLANK,pc,"b");
  /* front: door in the middle, a window each side; windows on the gables and the back */
  mbBox(&mb,-QL(45,100),QL(4,10),-hw-QL(6,100),QL(45,100),QL(215,100),-hw+QL(2,100),TX_PLANK,CL(QL(5,10),QL(36,100),QL(26,100)),"b");
  for(int s=-1;s<=1;s+=2){const q32 x=s*QL(145,100);
    mbBox(&mb,x-QL(55,100),QL(105,100),-hw-QL(8,100),x+QL(55,100),QI(2),-hw+QL(2,100),TX_FLAT,wc,"b");mbBox(&mb,x-QL(45,100),QL(115,100),-hw-QL(1,10),x+QL(45,100),QL(19,10),-hw,TX_FLAT,gl,NULL);
    mbBox(&mb,x-QL(3,100),QL(115,100),-hw-QL(12,100),x+QL(3,100),QL(19,10),-hw-QL(8,100),TX_FLAT,wc,NULL);
    mbBox(&mb,x-QL(9,10),QI(1),-hw-QL(1,10),x-QL(56,100),QL(205,100),-hw-QL(4,100),TX_FLAT,CL(QL(18,100),QL(36,100),QL(66,100)),NULL);mbBox(&mb,x+QL(56,100),QI(1),-hw-QL(1,10),x+QL(9,10),QL(205,100),-hw-QL(4,100),TX_FLAT,CL(QL(18,100),QL(36,100),QL(66,100)),NULL);
    mbBox(&mb,s*hl-QL(5,100),QL(105,100),-QL(5,10),s*hl+QL(5,100),QL(195,100),QL(5,10),TX_FLAT,wc,NULL);mbBox(&mb,qmin(s*hl+s*QL(4,100),s*hl+s*QL(7,100)),QL(115,100),-QL(4,10),qmax(s*hl+s*QL(4,100),s*hl+s*QL(7,100)),QL(185,100),QL(4,10),TX_FLAT,gl,NULL);}
  mbBox(&mb,-QI(1),QL(11,10),hw-QL(2,100),0,QL(19,10),hw+QL(8,100),TX_FLAT,wc,NULL);mbBox(&mb,-QL(92,100),QL(118,100),hw+QL(2,100),-QL(8,100),QL(182,100),hw+QL(1,10),TX_FLAT,gl,NULL);
  /* gable roof */
  const q32 ry=wh+QL(14,10),ex=hl+QL(4,10),ez=hw+QL(55,100);
  mbQuadN(&mb,V(-ex,wh-QL(15,100),-ez),V(ex,wh-QL(15,100),-ez),V(ex,ry,0),V(-ex,ry,0),rt,rc,V(0,QL(8,10),-QL(6,10)),1);
  mbQuadN(&mb,V(-ex,wh-QL(15,100),ez),V(ex,wh-QL(15,100),ez),V(ex,ry,0),V(-ex,ry,0),rt,rc,V(0,QL(8,10),QL(6,10)),1);
  for(int s=-1;s<=1;s+=2){V3 n=V(QI(s),0,0);mbTri(&mb,V(s*hl,wh,-hw),V(s*hl,wh,hw),V(s*hl,ry-QL(5,100),0),TX_PLANK,pc,7,0,&n,NULL);
    mbBox(&mb,s*hl-QL(6,100),ry-QL(9,10),-QL(18,100),s*hl+QL(6,100),ry-QL(45,100),QL(18,100),TX_FLAT,wc,NULL);}
  mbBox(&mb,QL(11,10),wh,QL(5,10),QL(155,100),ry+QL(6,10),QL(95,100),TX_BRICK,W1,"b");
  /* porch: deck, posts, little roof, steps */
  mbBox(&mb,-QL(16,10),0,-hw-QL(15,10),QL(16,10),QL(38,100),-hw,TX_PLANK,CL(QL(86,100),QL(78,100),QL(66,100)),"b");
  mbBox(&mb,-QL(6,10),0,-hw-QL(19,10),QL(6,10),QL(19,100),-hw-QL(15,10),TX_PLANK,CL(QL(8,10),QL(72,100),QL(6,10)),"b");
  for(int s=-1;s<=1;s+=2)mbBox(&mb,s*QL(15,10)-QL(7,100),QL(38,100),-hw-QL(145,100),s*QL(15,10)+QL(7,100),QL(23,10),-hw-QL(131,100),TX_PLANK,wc,NULL);
  mbQuadN(&mb,V(-QL(18,10),QL(23,10),-hw-QL(17,10)),V(QL(18,10),QL(23,10),-hw-QL(17,10)),V(QL(18,10),QL(255,100),-hw),V(-QL(18,10),QL(255,100),-hw),rt,rc,V(0,QI(1),-QL(3,10)),1);
  mbBox(&mb,-QL(155,100),QL(38,100),-hw-QL(148,100),-QL(145,100),QI(1),-hw-QL(1,10),TX_PLANK,wc,NULL);mbBox(&mb,-QL(155,100),QL(95,100),-hw-QL(148,100),-QL(7,10),QL(102,100),-hw-QL(138,100),TX_PLANK,wc,NULL);
  /* overgrowth: ivy and hops up the walls, a wild grape over the porch roof, nettles and lopukh at the base */
  const Col3 iv=CL(QL(24,100),QL(52,100),QL(2,10));
  for(int i=0;i<7;i++){const int side=QT(qfloor(RNG()*4));q32 x,z;if(side<2){x=rr(-hl,hl);z=side?hw+QL(1,10):-hw-QL(1,10);}else{x=side==2?hl+QL(1,10):-hl-QL(1,10);z=rr(-hw,hw);}
    const q32 y=rr(QL(3,10),QL(21,10)),s=rr(QL(35,100),QL(7,10));lushBlob(&mb,x,y,z,QM(s,QL(8,10)),QM(s,QL(12,10)),QM(s,QL(8,10)),cjit(iv.r,iv.g,iv.b,QL(2,10)),QT((RNG()*999)));}
  for(int i=0;i<3;i++)lushBlob(&mb,rr(-QL(16,10),QL(16,10)),QL(255,100),-hw-rr(QL(3,10),QL(14,10)),rr(QL(4,10),QL(7,10)),QL(25,100),rr(QL(4,10),QL(7,10)),cjit(QL(3,10),QL(58,100),QL(22,100),QL(15,100)),QT((RNG()*999)));
  lushBlob(&mb,-ex+QL(3,10),wh+QL(3,10),-hw+QL(4,10),QL(7,10),QL(5,10),QL(9,10),cjit(QL(26,100),QL(5,10),QL(2,10),QL(1,10)),QT((RNG()*999)));
  for(int i=0;i<14;i++){const q32 x=rr(-hl-QL(4,10),hl+QL(4,10)),z=RNG()<QL(5,10)?rr(-hw-QL(4,10),-hw-QL(1,10)):rr(hw+QL(1,10),hw+QL(5,10));if(qabs(x)<QL(17,10)&&z<0)continue;weeds(&mb,x,z,rr(QL(5,10),QL(12,10)),5,CL(QL(3,10),QL(55,100),QL(22,100)));}
  pStatic(&mb,lx,lz,0,-QL(5,100));
  pBox(lx,lz,hl+QL(1,10),hw+QL(1,10),0,wh+QL(12,10));
  {q32 px=0,pz=-hw-QL(75,100);q32 wx,wz;lw(lx+px,lz+pz,&wx,&wz);addCol((Coll){.k=1,.pc=1,.x=wx,.z=wz,.hx=QL(16,10),.hz=QL(75,100),.c=qcos(pcYaw),.s=qsin(pcYaw),.top=terrainH(wx,wz)+QL(33,100)});}
  /* the cat on the porch */
  {q32 wx,wz;lw(lx+QL(9,10),lz-hw-QL(9,10),&wx,&wz);PThing*t=pThing(PK_CAT,QT(qfloor(RNG()*3)),wx,wz,QL(3,10));if(t){t->y=terrainH(wx,wz)+QL(33,100);t->aux=0;}}
}
static void pFence(q32 hx,q32 hz,q32 gate){
  const Col3 wood=CL(QL(66,100),QL(6,10),QL(5,10)),paintc=RNG()<QL(5,10)?CL(QL(48,100),QL(62,100),QL(4,10)):CL(QL(88,100),QL(86,100),QL(8,10));
  for(int side=0;side<4;side++){const int alongX=side<2;const q32 half=alongX?hx:hz,fix=side==0?-hz:side==1?hz:side==2?-hx:hx;
    for(q32 t=-half;t<half-QL(1,100);t+=QI(2)){const q32 t1=mind(half,t+QI(2));if(side==0&&t1>-gate&&t<gate)continue;
      if(RNG()<QL(8,100))continue; /* a gap where the fence fell */
      const q32 mid=(t+t1)/2,len=t1-t;MB mb;mbInit(&mb,QI(32));const q32 lean=RNG()<QL(15,100)?rr(-QL(25,100),QL(25,100)):0;
      mbBox(&mb,-len/2,0,-QL(5,100),-len/2+QL(1,10),QL(115,100),QL(5,100),TX_PLANK,wood,"b");
      mbBox(&mb,-len/2,QL(35,100),-QL(2,100),len/2,QL(43,100),QL(3,100),TX_PLANK,wood,NULL);mbBox(&mb,-len/2,QL(85,100),-QL(2,100),len/2,QL(93,100),QL(3,100),TX_PLANK,wood,NULL);
      for(q32 p=-len/2+QL(25,100);p<len/2-QL(5,100);p+=QL(3,10))if(RNG()<QL(9,10)){const q32 ph=rr(QL(95,100),QL(11,10));mbBox(&mb,p-QL(5,100),QL(5,100),QL(3,100),p+QL(5,100),ph,QL(6,100),TX_PLANK,paintc,"b");
        mbQuadN(&mb,V(p-QL(5,100),ph,QL(3,100)),V(p+QL(5,100),ph,QL(3,100)),V(p,ph+QL(1,10),QL(3,100)),V(p,ph+QL(1,10),QL(3,100)),TX_PLANK,paintc,V(0,0,QI(1)),1);}
      if(RNG()<QL(45,100))lushBlob(&mb,rr(-len/2,len/2),rr(QL(5,10),QI(1)),QL(1,10),rr(QL(4,10),QL(8,10)),rr(QL(4,10),QL(7,10)),QL(35,100),cjit(QL(28,100),QL(55,100),QL(22,100),QL(2,10)),QT((RNG()*999)));
      for(int k=0;k<3;k++)weeds(&mb,rr(-len/2,len/2),rr(-QL(3,10),QL(3,10)),rr(QL(5,10),QL(11,10)),4,CL(QL(32,100),QL(56,100),QL(22,100)));
      if(lean!=0)mbXf(&mb,0,mRX(lean));
      q32 lx,lz,yaw;if(alongX){lx=mid;lz=fix;yaw=0;}else{lx=fix;lz=mid;yaw=M_PI/2;}
      pStatic(&mb,lx,lz,yaw,0);pBox(lx,lz,alongX?len/2:QL(8,100),alongX?QL(8,100):len/2,0,QI(1));}}
  /* the gate, left swung open */
  MB mb;mbInit(&mb,QI(32));const q32 gw=QM(gate,QL(95,100));mbBox(&mb,0,QL(1,10),-QL(3,100),gw,QL(18,100),QL(3,100),TX_PLANK,wood,NULL);mbBox(&mb,0,QL(95,100),-QL(3,100),gw,QL(103,100),QL(3,100),TX_PLANK,wood,NULL);
  for(q32 p=QL(8,100);p<gw;p+=QL(28,100))mbBox(&mb,p-QL(5,100),QL(5,100),QL(3,100),p+QL(5,100),QL(112,100),QL(6,100),TX_PLANK,paintc,NULL);
  mbXf(&mb,0,mRY(-QL(19,10)));pStatic(&mb,-gate,-hz,0,0);
}
static void pFruitTree(q32 lx,q32 lz,int it){
  q32 wx,wz;lw(lx,lz,&wx,&wz);MB mb;mbInit(&mb,QI(32));const q32 h=rr(QL(15,10),QL(21,10)),cr=it==IT_CHERRY?rr(QL(13,10),QL(17,10)):rr(QL(15,10),QI(2));
  mbCyl(&mb,0,0,-QL(3,10),h+QL(4,10),QL(16,100),QL(11,100),6,TX_BARK,W1,0);
  for(int k=0;k<3;k++){const int st=mb.n;mbCyl(&mb,0,0,0,QL(11,10),QL(7,100),QL(4,100),5,TX_BARK,W1,0);const q32 a=k*QL(21,10)+rr(-QL(4,10),QL(4,10));mbXf(&mb,st,mC(3,mT(0,QM(h,QL(8,10)),0),mRY(a),mRZ(QL(8,10))));}
  const q32 lc=it==IT_PEAR?QL(9,10):it==IT_CHERRY?QL(105,100):QI(1);const Col3 leaf=CL(QM(QL(26,100),lc),QM(QL(54,100),lc),QL(2,10));
  q32 bx[4],by[4],bz[4],br[4];int nb=it==IT_PEAR?3:4;
  for(int k=0;k<nb;k++){const q32 a=k*TAU/nb+rr(-QL(5,10),QL(5,10)),d=k?QM(cr,QL(55,100)):0;bx[k]=QM(qsin(a),d);bz[k]=QM(qcos(a),d);by[k]=h+QM(QM(cr,(k?rr(QL(5,10),QL(8,10)):QL(9,10))),(it==IT_PEAR?QL(125,100):QI(1)));br[k]=QM(cr,(k?rr(QL(6,10),QL(75,100)):QL(85,100)));
    lushBlob(&mb,bx[k],by[k],bz[k],br[k],QM(br[k],(it==IT_PEAR?QL(115,100):QL(8,10))),br[k],cjit(leaf.r,leaf.g,leaf.b,QL(12,100)),QT((RNG()*999)));}
  if(it==IT_CHERRY||it==IT_APPLE)for(int k=0;k<5;k++){const q32 a=QM(RNG(),TAU);lushBlob(&mb,QM(QM(qsin(a),cr),QL(9,10)),h+QM(cr,rr(QL(6,10),QL(11,10))),QM(QM(qcos(a),cr),QL(9,10)),QL(4,10),QL(3,10),QL(4,10),cjit(QM(leaf.r,QL(11,10)),QM(leaf.g,QL(11,10)),leaf.b,QL(1,10)),QT((RNG()*999)));}
  for(int k=0;k<4;k++)weeds(&mb,rr(-QL(8,10),QL(8,10)),rr(-QL(8,10),QL(8,10)),rr(QL(3,10),QL(8,10)),4,CL(QL(34,100),QL(58,100),QL(24,100)));
  pStaticW(&mb,wx,wz,0,0);pCirc(wx,wz,QL(25,100),h+QI(1));
  PThing*t=pThing(PK_TREE,it,wx,wz,QM(cr,QL(8,10)));if(!t)return;
  const int n=it==IT_CHERRY||it==IT_PLUM?PSLOT:14;
  for(int i=0;i<n;i++){const int k=QT(qfloor(RNG()*nb));q32 dx=rr(QI(-1),QI(1)),dy=rr(-QL(9,10),QL(3,10)),dz=rr(QI(-1),QI(1));const q32 l=hyp3(dx,dy,dz);dx=QD(dx,l);dy=QD(dy,l);dz=QD(dz,l);
    const q32 ry=it==IT_PEAR?QL(115,100):QL(8,10);pSlot(t,bx[k]+QM(QM(dx,br[k]),QL(95,100)),by[k]+QM(QM(QM(dy,br[k]),ry),QL(95,100))-QL(5,100),bz[k]+QM(QM(dz,br[k]),QL(95,100)));}
}
static void pBush(q32 lx,q32 lz,int it){
  q32 wx,wz;lw(lx,lz,&wx,&wz);MB mb;mbInit(&mb,QI(32));const q32 r=it==IT_RASPB?QL(55,100):QL(6,10);
  const Col3 c=it==IT_CURRANT?CL(QL(22,100),QL(46,100),QL(2,10)):it==IT_GOOSEB?CL(QL(3,10),QL(5,10),QL(24,100)):CL(QL(3,10),QL(56,100),QL(24,100));
  q32 bx[3],by[3],bz[3];
  for(int k=0;k<3;k++){bx[k]=rr(-QL(35,100),QL(35,100));bz[k]=rr(-QL(35,100),QL(35,100));by[k]=it==IT_RASPB?rr(QL(6,10),QL(11,10)):rr(QL(4,10),QL(65,100));
    lushBlob(&mb,bx[k],by[k],bz[k],r,it==IT_RASPB?QM(r,QL(13,10)):QM(r,QL(85,100)),r,cjit(c.r,c.g,c.b,QL(12,100)),QT((RNG()*999)));}
  if(it==IT_RASPB)for(int k=0;k<6;k++){const int st=mb.n;mbCyl(&mb,0,0,0,QL(15,10),QL(2,100),QL(15,1000),4,TX_BARK,CL(QL(7,10),QL(5,10),QL(45,100)),0);mbXf(&mb,st,mC(2,mRY(QM(RNG(),TAU)),mRZ(rr(QL(1,10),QL(4,10)))));}
  pStaticW(&mb,wx,wz,0,0);
  PThing*t=pThing(PK_BUSH,it,wx,wz,QL(7,10));if(!t)return;
  for(int i=0;i<14;i++){const int k=QT(qfloor(RNG()*3));q32 dx=rr(QI(-1),QI(1)),dy=rr(-QL(7,10),QL(6,10)),dz=rr(QI(-1),QI(1));const q32 l=hyp3(dx,dy,dz);dx=QD(dx,l);dy=QD(dy,l);dz=QD(dz,l);
    const q32 ry=it==IT_RASPB?QL(13,10):QL(85,100);pSlot(t,bx[k]+QM(QM(dx,r),QL(95,100)),by[k]+QM(QM(QM(dy,r),ry),QL(95,100)),bz[k]+QM(QM(dz,r),QL(95,100)));}
}
/* a raised bed of one crop, 3.2 x 1 m, along the local x axis */
static void pBed(q32 lx,q32 lz,q32 yaw,int it){
  MB mb;mbInit(&mb,QI(32));const q32 L=QL(16,10),Wd=QL(5,10);const Col3 wood=CL(QL(62,100),QL(52,100),QL(4,10));
  mbBox(&mb,-L,-QL(3,10),-Wd,L,QL(18,100),Wd,TX_PLOW,CL(QL(8,10),QL(72,100),QL(66,100)),"b");
  mbBox(&mb,-L-QL(5,100),-QL(3,10),-Wd-QL(5,100),L+QL(5,100),QL(24,100),-Wd,TX_PLANK,wood,"b");mbBox(&mb,-L-QL(5,100),-QL(3,10),Wd,L+QL(5,100),QL(24,100),Wd+QL(5,100),TX_PLANK,wood,"b");
  mbBox(&mb,-L-QL(5,100),-QL(3,10),-Wd,-L,QL(24,100),Wd,TX_PLANK,wood,"b");mbBox(&mb,L,-QL(3,10),-Wd,L+QL(5,100),QL(24,100),Wd,TX_PLANK,wood,"b");
  q32 sl[PSLOT][3];int ns=0;const Col3 lf=CL(QL(3,10),QL(58,100),QL(24,100));
  const int rows=(it==IT_PUMPKIN||it==IT_MELON||it==IT_CORN||it==IT_SEEDS)?1:2,per=it==IT_PUMPKIN||it==IT_MELON?3:it==IT_CABBAGE?4:it==IT_SEEDS?5:6;
  for(int r=0;r<rows;r++)for(int i=0;i<per;i++){const q32 x=-L+QM((QI(i)+QL(5,10)),(2*L/per))+rr(-QL(6,100),QL(6,100)),z=rows==1?rr(-QL(5,100),QL(5,100)):(r?QL(24,100):-QL(24,100))+rr(-QL(4,100),QL(4,100)),y=QL(18,100);
    switch(it){
      case IT_STRAWB:lushBlob(&mb,x,y+QL(8,100),z,QL(16,100),QL(8,100),QL(16,100),cjit(QL(26,100),QL(56,100),QL(22,100),QL(1,10)),i*7+r);sl[ns][0]=x+QL(8,100);sl[ns][1]=y+QL(5,100);sl[ns][2]=z-QL(1,10);break;
      case IT_TOMATO:mbBox(&mb,x-QL(15,1000),y,z-QL(15,1000),x+QL(15,1000),y+QL(12,10),z+QL(15,1000),TX_PLANK,wood,NULL);lushBlob(&mb,x,y+QL(45,100),z,QL(22,100),QL(3,10),QL(22,100),cjit(lf.r,lf.g,lf.b,QL(1,10)),i*7+r);
        lushBlob(&mb,x,y+QL(9,10),z,QL(18,100),QL(26,100),QL(18,100),cjit(lf.r,lf.g,lf.b,QL(1,10)),i*7+r+3);sl[ns][0]=x+rr(-QL(12,100),QL(12,100));sl[ns][1]=y+rr(QL(35,100),QL(85,100));sl[ns][2]=z-QL(2,10);break;
      case IT_CUKE:lushBlob(&mb,x,y+QL(5,10),z,QL(2,10),QL(45,100),QL(14,100),cjit(QL(28,100),QL(56,100),QL(22,100),QL(1,10)),i*7+r);sl[ns][0]=x+rr(-QL(1,10),QL(1,10));sl[ns][1]=y+rr(QL(3,10),QL(7,10));sl[ns][2]=z+(z<0?-QL(16,100):QL(16,100));break;
      case IT_CABBAGE:lushBlob(&mb,x,y+QL(7,100),z,QL(34,100),QL(1,10),QL(34,100),cjit(QL(4,10),QL(64,100),QL(42,100),QL(1,10)),i*7+r);sl[ns][0]=x;sl[ns][1]=y+QL(17,100);sl[ns][2]=z;break;
      case IT_CARROT:case IT_BEET:weeds(&mb,x,z,it==IT_CARROT?QL(4,10):QL(3,10),5,it==IT_CARROT?CL(QL(34,100),QL(66,100),QL(24,100)):CL(QL(3,10),QL(42,100),QL(22,100)));sl[ns][0]=x;sl[ns][1]=y+QL(1,100);sl[ns][2]=z;break;
      case IT_POTATO:lushBlob(&mb,x,y+QL(25,100),z,QL(25,100),QL(25,100),QL(22,100),cjit(QL(3,10),QL(52,100),QL(24,100),QL(1,10)),i*7+r);flowerDots(&mb,x,y+QL(48,100),z,QL(3,100),3,CL(QL(9,10),QL(88,100),QL(95,100)));
        sl[ns][0]=x+QL(15,100);sl[ns][1]=y+QL(2,100);sl[ns][2]=z-QL(12,100);break;
      case IT_PUMPKIN:case IT_MELON:for(int k=0;k<4;k++)lushBlob(&mb,x+rr(-QL(4,10),QL(4,10)),y+QL(6,100),z+rr(-QL(4,10),QL(4,10)),QL(28,100),QL(1,10),QL(28,100),cjit(QL(28,100),QL(54,100),QL(22,100),QL(12,100)),i*9+k);
        sl[ns][0]=x;sl[ns][1]=y+QL(8,100);sl[ns][2]=z;break;
      case IT_PEPPER:lushBlob(&mb,x,y+QL(25,100),z,QL(18,100),QL(24,100),QL(18,100),cjit(QL(24,100),QL(5,10),QL(2,10),QL(1,10)),i*7+r);sl[ns][0]=x+rr(-QL(1,10),QL(1,10));sl[ns][1]=y+QL(22,100);sl[ns][2]=z-QL(16,100);break;
      case IT_CORN:mbBox(&mb,x-QL(25,1000),y,z-QL(25,1000),x+QL(25,1000),y+QL(19,10),z+QL(25,1000),TX_FLAT,CL(QL(5,10),QL(68,100),QL(3,10)),NULL);
        for(int k=0;k<5;k++){const q32 a=QM(RNG(),TAU),hy=y+QL(4,10)+k*QL(3,10);mbTri(&mb,V(x,hy,z),V(x,hy+QL(8,100),z),V(x+QM(qsin(a),QL(55,100)),hy+QL(25,100),z+QM(qcos(a),QL(55,100))),TX_FLAT,CL(QL(4,10),QL(64,100),QL(26,100)),7,1,NULL,NULL);}
        mbTri(&mb,V(x,y+QL(19,10),z),V(x+QL(8,100),y+QL(215,100),z),V(x-QL(8,100),y+QL(215,100),z),TX_FLAT,CL(QL(85,100),QL(75,100),QL(45,100)),7,1,NULL,NULL);
        sl[ns][0]=x+QL(6,100);sl[ns][1]=y+QI(1);sl[ns][2]=z;break;
      default: /* sunflowers */
        mbCyl(&mb,x,z,y,y+QL(21,10),QL(4,100),QL(3,100),5,TX_FLAT,CL(QL(42,100),QL(6,10),QL(26,100)),0);
        for(int k=0;k<4;k++){const q32 a=k*QL(16,10)+RNG(),hy=y+QL(5,10)+k*QL(35,100);mbTri(&mb,V(x,hy,z),V(x+QM(qsin(a),QL(35,100)),hy+QL(1,10),z+QM(qcos(a),QL(35,100))),V(x+QM(qsin(a+QL(6,10)),QL(3,10)),hy-QL(1,10),z+QM(qcos(a+QL(6,10)),QL(3,10))),TX_FLAT,CL(QL(34,100),QL(58,100),QL(22,100)),7,1,NULL,NULL);}
        sl[ns][0]=x;sl[ns][1]=y+QL(215,100);sl[ns][2]=z-QL(6,100);break;}
    ns++;}
  if(it!=IT_SEEDS)for(int k=0;k<4;k++)weeds(&mb,rr(-L,L),rr(-Wd,Wd),rr(QL(2,10),QL(5,10)),3,CL(QL(36,100),QL(6,10),QL(26,100)));
  q32 wx,wz;lw(lx,lz,&wx,&wz);const q32 gy=pcYaw+yaw,c=qcos(gy),s=qsin(gy);pStaticW(&mb,wx,wz,gy,0);
  PThing*t=pThing(PK_BED,it,wx,wz,QM(L,QL(9,10)));if(!t)return;t->aux=gy;
  for(int i=0;i<ns;i++)pSlot(t,QM(c,sl[i][0])+QM(s,sl[i][2]),sl[i][1],QM(-s,sl[i][0])+QM(c,sl[i][2]));
  addCol((Coll){.k=1,.pc=1,.x=wx,.z=wz,.hx=L+QL(5,100),.hz=Wd+QL(5,100),.c=c,.s=s,.top=terrainH(wx,wz)+QL(22,100)});
}
static void pFlowerBed(q32 lx,q32 lz){
  MB mb;mbInit(&mb,QI(32));static const q32 FC[6][3]={{QL(95,100),QL(5,10),QL(7,10)},{QL(98,100),QL(6,10),QL(1,10)},{QL(92,100),QL(2,10),QL(2,10)},{QL(98,100),QL(9,10),QL(95,100)},{QL(6,10),QL(4,10),QL(9,10)},{QL(98,100),QL(85,100),QL(2,10)}};
  for(int i=0;i<9;i++){const q32 x=rr(-QL(12,10),QL(12,10)),z=rr(-QL(4,10),QL(4,10));const q32*f=FC[QT(qfloor(RNG()*6))];
    if(RNG()<QL(35,100)){mbCyl(&mb,x,z,0,rr(QL(13,10),QL(19,10)),QL(25,1000),QL(2,100),4,TX_FLAT,CL(QL(36,100),QL(58,100),QL(24,100)),0);for(int k=0;k<5;k++){const int st=mb.n;mbOcta(&mb,QL(7,100),TX_FLAT,CL(f[0],f[1],f[2]));mbXf(&mb,st,mT(x+rr(-QL(6,100),QL(6,100)),rr(QL(6,10),QL(17,10)),z+rr(-QL(6,100),QL(6,100))));}}
    else{lushBlob(&mb,x,QL(18,100),z,QL(2,10),QL(18,100),QL(2,10),cjit(QL(28,100),QL(56,100),QL(22,100),QL(1,10)),i*13);flowerDots(&mb,x,QL(32,100),z,QL(5,100),5,CL(f[0],f[1],f[2]));}}
  pStatic(&mb,lx,lz,0,0);
}
static void pWell(q32 lx,q32 lz){
  /* a crane well (zhuravel): log box, a forked post, a long sweep with a bucket on one end and a stone on the other */
  q32 wx,wz;lw(lx,lz,&wx,&wz);MB mb;mbInit(&mb,QI(32));const Col3 lg=CL(QL(8,10),QL(72,100),QL(62,100));
  for(int k=0;k<4;k++){const q32 y=k*QL(22,100);mbBox(&mb,-QL(6,10),y,-QL(6,10),QL(6,10),y+QL(2,10),-QL(45,100),TX_BARK,lg,NULL);mbBox(&mb,-QL(6,10),y,QL(45,100),QL(6,10),y+QL(2,10),QL(6,10),TX_BARK,lg,NULL);
    mbBox(&mb,-QL(6,10),y+QL(1,10),-QL(45,100),-QL(45,100),y+QL(3,10),QL(45,100),TX_BARK,lg,NULL);mbBox(&mb,QL(45,100),y+QL(1,10),-QL(45,100),QL(6,10),y+QL(3,10),QL(45,100),TX_BARK,lg,NULL);}
  mbBox(&mb,-QL(45,100),QL(4,10),-QL(45,100),QL(45,100),QL(45,100),QL(45,100),TX_FLAT,CL(QL(12,100),QL(16,100),QL(2,10)),NULL);
  mbCyl(&mb,QL(36,10),0,-QL(3,10),QL(36,10),QL(14,100),QL(11,100),6,TX_BARK,W1,0);
  {const int st=mb.n;mbCyl(&mb,0,0,-QL(22,10),QL(42,10),QL(7,100),QL(5,100),5,TX_BARK,W1,1);mbXf(&mb,st,mC(2,mT(QL(36,10),QL(35,10),0),mRZ(M_PI/2-QL(5,10))));}
  {const q32 ex=QL(36,10)-QM(QL(42,10),qcos(QL(5,10))),ey=QL(35,10)+QM(QL(42,10),qsin(QL(5,10)));mbBox(&mb,ex-QL(1,100),QL(95,100),-QL(1,100),ex+QL(1,100),ey,QL(1,100),TX_FLAT,CL(QL(5,10),QL(45,100),QL(35,100)),NULL);
    mbCyl(&mb,ex,0,QL(7,10),QL(98,100),QL(16,100),QL(19,100),7,TX_FLAT,CL(QL(5,10),QL(55,100),QL(6,10)),1);
    const q32 sx=QL(36,10)+QM(QL(22,10),qcos(QL(5,10))),sy=QL(35,10)-QM(QL(22,10),qsin(QL(5,10)));const int st=mb.n;mbIco(&mb,QL(3,10),TX_CONC,W1);mbXf(&mb,st,mT(sx,sy-QL(2,10),0));}
  for(int k=0;k<6;k++)weeds(&mb,rr(QI(-1),QI(1)),rr(QI(-1),QI(1)),rr(QL(4,10),QL(9,10)),4,CL(QL(32,100),QL(56,100),QL(22,100)));
  pStaticW(&mb,wx,wz,pcYaw+M_PI,0);pCirc(wx,wz,QL(75,100),QL(9,10));{q32 px,pz;lw(lx-QL(36,10),lz,&px,&pz);pCirc(px,pz,QL(18,100),QL(36,10));}
  pThing(PK_WELL,0,wx,wz,QL(8,10));
}
static void pTable(q32 lx,q32 lz){
  q32 wx,wz;lw(lx,lz,&wx,&wz);MB mb;mbInit(&mb,QI(32));const Col3 wd=CL(QL(72,100),QL(6,10),QL(46,100));
  mbBox(&mb,-QL(8,10),QL(72,100),-QL(45,100),QL(8,10),QL(78,100),QL(45,100),TX_PLANK,wd,NULL);mbBox(&mb,-QL(82,100),QL(78,100),-QL(47,100),QL(82,100),QL(79,100),QL(47,100),TX_FLAT,CL(QL(95,100),QL(93,100),QL(88,100)),NULL);
  for(q32 x=-QL(7,10);x<QL(75,100);x+=QL(35,100))mbBox(&mb,x-QL(4,100),QL(785,1000),-QL(48,100),x+QL(4,100),QL(795,1000),QL(48,100),TX_FLAT,CL(QL(82,100),QL(14,100),QL(12,100)),NULL);
  for(int sx=-1;sx<=1;sx+=2)for(int sz=-1;sz<=1;sz+=2)mbBox(&mb,sx*QL(7,10)-QL(4,100),0,sz*QL(35,100)-QL(4,100),sx*QL(7,10)+QL(4,100),QL(72,100),sz*QL(35,100)+QL(4,100),TX_PLANK,wd,"b");
  for(int sz=-1;sz<=1;sz+=2){mbBox(&mb,-QL(8,10),QL(42,100),sz*QL(75,100)-QL(14,100),QL(8,10),QL(47,100),sz*QL(75,100)+QL(14,100),TX_PLANK,wd,NULL);mbBox(&mb,-QL(7,10),0,sz*QL(75,100)-QL(4,100),-QL(62,100),QL(42,100),sz*QL(75,100)+QL(4,100),TX_PLANK,wd,"b");mbBox(&mb,QL(62,100),0,sz*QL(75,100)-QL(4,100),QL(7,10),QL(42,100),sz*QL(75,100)+QL(4,100),TX_PLANK,wd,"b");}
  /* samovar, cups, a bowl of apples */
  const Col3 br=CL(QL(86,100),QL(62,100),QL(26,100));mbCyl(&mb,QL(2,10),0,QL(79,100),QL(86,100),QL(1,10),QL(13,100),8,TX_FLAT,br,1);mbCyl(&mb,QL(2,10),0,QL(86,100),QL(112,100),QL(15,100),QL(17,100),8,TX_FLAT,br,1);mbCyl(&mb,QL(2,10),0,QL(112,100),QL(12,10),QL(12,100),QL(6,100),8,TX_FLAT,br,1);
  mbBox(&mb,QL(3,100),QL(95,100),-QL(15,1000),QL(8,100),QL(98,100),QL(15,1000),TX_FLAT,br,NULL);mbCyl(&mb,QL(2,10),0,QL(12,10),QL(128,100),QL(5,100),QL(6,100),6,TX_FLAT,CL(QL(95,100),QL(95,100),QL(95,100)),1);
  for(int k=0;k<3;k++)mbCyl(&mb,-QL(2,10)-k*QL(2,10),(k-1)*QL(22,100),QL(79,100),QL(86,100),QL(4,100),QL(45,1000),6,TX_FLAT,CL(QL(95,100),QL(95,100),QL(98,100)),1);
  mbCyl(&mb,-QL(45,100),QL(25,100),QL(79,100),QL(86,100),QL(12,100),QL(16,100),8,TX_FLAT,CL(QL(4,10),QL(6,10),QL(85,100)),1);flowerDots(&mb,-QL(45,100),QL(88,100),QL(25,100),QL(45,1000),5,CL(QL(85,100),QL(2,10),QL(12,100)));
  pStaticW(&mb,wx,wz,pcYaw,0);pBox(lx,lz,QL(82,100),QL(47,100),0,QL(79,100));
  PThing*t=pThing(PK_TABLE,0,wx,wz,QI(1));if(t){t->sp[0][0]=(QM(qcos(pcYaw),QL(2,10)));t->sp[0][2]=(QM(-qsin(pcYaw),QL(2,10)));}
}
static void pBench(q32 lx,q32 lz,q32 yaw,int swing){
  q32 wx,wz;lw(lx,lz,&wx,&wz);MB mb;mbInit(&mb,QI(32));const Col3 wd=CL(QL(7,10),QL(58,100),QL(44,100));
  if(swing){ /* a swing bench under a frame */
    for(int s=-1;s<=1;s+=2){const int st=mb.n;mbBox(&mb,-QL(5,100),0,-QL(5,100),QL(5,100),QL(23,10),QL(5,100),TX_PLANK,wd,"b");mbXf(&mb,st,mC(2,mT(s*QI(1),0,-QL(5,10)),mRX(-QL(22,100))));
      const int s2=mb.n;mbBox(&mb,-QL(5,100),0,-QL(5,100),QL(5,100),QL(23,10),QL(5,100),TX_PLANK,wd,"b");mbXf(&mb,s2,mC(2,mT(s*QI(1),0,QL(5,10)),mRX(QL(22,100))));}
    mbBox(&mb,-QL(11,10),QL(222,100),-QL(6,100),QL(11,10),QL(232,100),QL(6,100),TX_PLANK,wd,NULL);
    mbQuadN(&mb,V(-QL(12,10),QL(25,10),-QL(7,10)),V(QL(12,10),QL(25,10),-QL(7,10)),V(QL(12,10),QL(235,100),QL(7,10)),V(-QL(12,10),QL(235,100),QL(7,10)),TX_FLAT,CL(QL(86,100),QL(3,10),QL(24,100)),V(0,QI(1),QL(1,10)),1);
  }else{
    mbBox(&mb,-QL(9,10),QL(42,100),-QL(2,10),QL(9,10),QL(47,100),QL(2,10),TX_PLANK,wd,NULL);mbBox(&mb,-QL(9,10),QL(5,10),QL(17,100),QL(9,10),QL(85,100),QL(22,100),TX_PLANK,wd,NULL);
    for(int s=-1;s<=1;s+=2)mbBox(&mb,s*QL(75,100)-QL(5,100),0,-QL(18,100),s*QL(75,100)+QL(5,100),QL(42,100),QL(18,100),TX_PLANK,wd,"b");}
  pStaticW(&mb,wx,wz,pcYaw+yaw,0);
  PThing*t=pThing(swing?PK_SWING:PK_BENCH,0,wx,wz,QL(8,10));if(t)t->aux=pcYaw+yaw;
  if(!swing)pBox(lx,lz,QL(9,10),QL(2,10),yaw,QL(47,100));
}
static void pHives(q32 lx,q32 lz){
  static const q32 HC[4][3]={{QL(95,100),QL(82,100),QL(3,10)},{QL(4,10),QL(62,100),QL(86,100)},{QL(9,10),QL(9,10),QL(86,100)},{QL(5,10),QL(74,100),QL(4,10)}};
  for(int i=0;i<3;i++){q32 wx,wz;lw(lx+i*QL(11,10),lz+rr(-QL(2,10),QL(2,10)),&wx,&wz);MB mb;mbInit(&mb,QI(32));const q32*c=HC[QT(qfloor(RNG()*4))];
    mbBox(&mb,-QL(3,10),0,-QL(25,100),QL(3,10),QL(25,100),QL(25,100),TX_PLANK,CL(QL(6,10),QL(5,10),QL(4,10)),"b");mbBox(&mb,-QL(28,100),QL(25,100),-QL(24,100),QL(28,100),QL(85,100),QL(24,100),TX_FLAT,CL(c[0],c[1],c[2]),NULL);
    mbBox(&mb,-QL(34,100),QL(85,100),-QL(3,10),QL(34,100),QL(92,100),QL(3,10),TX_FLAT,CL(QL(6,10),QL(62,100),QL(66,100)),NULL);mbBox(&mb,-QL(12,100),QL(3,10),-QL(26,100),QL(12,100),QL(33,100),-QL(24,100),TX_FLAT,CL(QL(1,10),QL(8,100),QL(6,100)),NULL);
    pStaticW(&mb,wx,wz,pcYaw+rr(-QL(2,10),QL(2,10)),0);pCirc(wx,wz,QL(35,100),QL(92,100));PThing*t=pThing(PK_HIVE,IT_HONEY,wx,wz,QL(45,100));if(t)t->cd=rr(0,QI(10));}
}
static void pCoop(q32 lx,q32 lz){
  q32 wx,wz;lw(lx,lz,&wx,&wz);MB mb;mbInit(&mb,QI(32));const Col3 wd=CL(QL(7,10),QL(6,10),QL(48,100));
  mbBox(&mb,-QL(8,10),QL(3,10),-QL(6,10),QL(8,10),QL(14,10),QL(6,10),TX_PLANK,wd,NULL);for(int s=-1;s<=1;s+=2)for(int t=-1;t<=1;t+=2)mbBox(&mb,s*QL(75,100)-QL(5,100),0,t*QL(55,100)-QL(5,100),s*QL(75,100)+QL(5,100),QL(3,10),t*QL(55,100)+QL(5,100),TX_PLANK,wd,"b");
  mbQuadN(&mb,V(-QL(95,100),QL(13,10),-QL(75,100)),V(QL(95,100),QL(13,10),-QL(75,100)),V(QL(95,100),QL(18,10),0),V(-QL(95,100),QL(18,10),0),TX_ROOF,W1,V(0,QI(1),-QL(6,10)),1);mbQuadN(&mb,V(-QL(95,100),QL(13,10),QL(75,100)),V(QL(95,100),QL(13,10),QL(75,100)),V(QL(95,100),QL(18,10),0),V(-QL(95,100),QL(18,10),0),TX_ROOF,W1,V(0,QI(1),QL(6,10)),1);
  for(int s=-1;s<=1;s+=2){V3 n=V(QI(s),0,0);mbTri(&mb,V(s*QL(8,10),QL(14,10),-QL(6,10)),V(s*QL(8,10),QL(14,10),QL(6,10)),V(s*QL(8,10),QL(18,10),0),TX_PLANK,wd,7,0,&n,NULL);}
  mbBox(&mb,-QL(2,10),QL(6,10),-QL(62,100),QL(2,10),QI(1),-QL(6,10),TX_FLAT,CL(QL(1,10),QL(8,100),QL(6,100)),NULL);
  {const int st=mb.n;mbBox(&mb,-QL(15,100),0,-QL(2,100),QL(15,100),QL(9,10),QL(2,100),TX_PLANK,wd,NULL);mbXf(&mb,st,mC(2,mT(0,0,-QL(62,100)),mRX(-QL(11,10))));}
  mbBox(&mb,-QL(8,10),0,-QL(6,10),QL(8,10),QL(2,100),QL(6,10),TX_HAY,W1,NULL);
  pStaticW(&mb,wx,wz,pcYaw,0);pBox(lx,lz,QL(8,10),QL(6,10),0,QL(16,10));
  PThing*t=pThing(PK_COOP,IT_EGG,wx,wz,QL(9,10));if(t)t->aux=QI(2);
  const int nh=3+QT(qfloor(RNG()*3));for(int i=0;i<nh&&nHens<80;i++){Hen*h=&hens[nHens++];memset(h,0,sizeof*h);q32 hx,hz;lw(lx+rr(QI(-2),QI(2)),lz-rr(QL(12,10),QI(3)),&hx,&hz);
    h->x=h->tx=hx;h->z=h->tz=hz;h->yaw=QM(RNG(),TAU);h->plot=pcPlot;h->col=QT(qfloor(RNG()*3));h->t=RNG()*3;}
}
static void pGreenhouse(q32 lx,q32 lz,int it){
  /* a film tunnel, ends open, a few panels torn */
  MB mb;mbInit(&mb,QI(32));const q32 L=QL(18,10),R=QL(13,10);const Col3 fc=CL(QL(86,100),QL(92,100),QL(94,100)),fr=CL(QL(75,100),QL(78,100),QL(8,10));
  for(int i=0;i<8;i++){const q32 a0=i*M_PI/8,a1=(i+1)*M_PI/8;
    for(int s=0;s<2;s++){const q32 z0=-L+s*L,z1=z0+L;if(RNG()<QL(12,100))continue;
      mbQuadN(&mb,V(QM(qcos(a0),R),QM(QM(qsin(a0),R),QL(14,10)),z0),V(QM(qcos(a1),R),QM(QM(qsin(a1),R),QL(14,10)),z0),V(QM(qcos(a1),R),QM(QM(qsin(a1),R),QL(14,10)),z1),V(QM(qcos(a0),R),QM(QM(qsin(a0),R),QL(14,10)),z1),TX_FLAT,fc,V(qcos((a0+a1)/2),qsin((a0+a1)/2),0),1);}}
  for(int k=0;k<3;k++){const q32 z=-L+k*L;for(int i=0;i<8;i++){const q32 a0=i*M_PI/8,a1=(i+1)*M_PI/8;mbBox(&mb,QM(qmin(qcos(a0),qcos(a1)),R)-QL(3,100),QM(QM(qmin(qsin(a0),qsin(a1)),R),QL(14,10))-QL(3,100),z-QL(3,100),QM(qmax(qcos(a0),qcos(a1)),R)+QL(3,100),QM(QM(qmax(qsin(a0),qsin(a1)),R),QL(14,10))+QL(3,100),z+QL(3,100),TX_FLAT,fr,NULL);}}
  lushBlob(&mb,QM(R,QL(8,10)),QM(R,QL(6,10)),QM(-L,QL(5,10)),QL(5,10),QL(7,10),QL(6,10),cjit(QL(28,100),QL(54,100),QL(22,100),QL(1,10)),QT((RNG()*99)));
  pStatic(&mb,lx,lz,0,0);
  for(int s=-1;s<=1;s+=2){q32 wx,wz;lw(lx+s*R,lz,&wx,&wz);addCol((Coll){.k=1,.pc=1,.x=wx,.z=wz,.hx=QL(6,100),.hz=L,.c=qcos(pcYaw),.s=qsin(pcYaw),.top=terrainH(wx,wz)+QL(12,10)});}
  pBed(lx,lz,M_PI/2,it);
}
static void pDecor(q32 lx,q32 lz,int kind){
  MB mb;mbInit(&mb,QI(32));const Col3 wd=CL(QL(66,100),QL(56,100),QL(44,100));q32 r=QL(5,10),h=QI(1);
  switch(kind){
    case 0: /* outhouse */
      mbBox(&mb,-QL(5,10),0,-QL(5,10),QL(5,10),QI(2),QL(5,10),TX_PLANK,wd,"b");mbQuadN(&mb,V(-QL(6,10),QL(215,100),-QL(65,100)),V(QL(6,10),QL(215,100),-QL(65,100)),V(QL(6,10),QL(195,100),QL(65,100)),V(-QL(6,10),QL(195,100),QL(65,100)),TX_ROOF,CL(QL(7,10),QL(7,10),QL(7,10)),V(0,QI(1),-QL(1,10)),1);
      mbBox(&mb,-QL(8,100),QL(155,100),-QL(52,100),QL(8,100),QL(17,10),-QL(5,10),TX_FLAT,CL(QL(1,10),QL(8,100),QL(6,100)),NULL);r=QL(55,100);h=QI(2);break;
    case 1: /* woodpile */
      for(int k=0;k<14;k++){const int st=mb.n;mbCyl(&mb,0,0,-QL(5,10),QL(5,10),QL(1,10),QL(1,10),6,TX_BARK,CL(QL(85,100),QL(75,100),QL(62,100)),1);mbXf(&mb,st,mC(2,mT(-QL(6,10)+(k%5)*QL(24,100)+(k/5)*QL(12,100),QL(1,10)+(k/5)*QL(19,100),0),mRX(M_PI/2)));}
      mbQuadN(&mb,V(-QL(8,10),QI(1),-QL(6,10)),V(QL(8,10),QI(1),-QL(6,10)),V(QL(8,10),QL(85,100),QL(6,10)),V(-QL(8,10),QL(85,100),QL(6,10)),TX_ROOF,CL(QL(6,10),QL(6,10),QL(6,10)),V(0,QI(1),-QL(1,10)),1);
      for(int s=-1;s<=1;s+=2){mbBox(&mb,s*QL(78,100)-QL(4,100),0,QL(55,100),s*QL(78,100)+QL(4,100),QL(95,100),QL(62,100),TX_PLANK,wd,"b");}r=QL(7,10);h=QL(7,10);break;
    case 2:{ /* clothesline with washing */
      for(int s=-1;s<=1;s+=2){mbBox(&mb,s*QL(18,10)-QL(4,100),0,-QL(4,100),s*QL(18,10)+QL(4,100),QL(19,10),QL(4,100),TX_PLANK,wd,"b");}mbBox(&mb,-QL(18,10),QL(18,10),-QL(5,1000),QL(18,10),QL(181,100),QL(5,1000),TX_FLAT,CL(QL(9,10),QL(9,10),QL(9,10)),NULL);
      static const q32 CC[5][3]={{QL(95,100),QL(95,100),QL(95,100)},{QL(3,10),QL(45,100),QL(75,100)},{QL(85,100),QL(25,100),QL(22,100)},{QL(95,100),QL(85,100),QL(3,10)},{QL(4,10),QL(45,100),QL(3,10)}};
      for(q32 x=-QL(15,10);x<QL(15,10);x+=rr(QL(6,10),QL(9,10))){const q32*c=CC[QT(qfloor(RNG()*5))],w=rr(QL(3,10),QL(5,10)),hh2=rr(QL(4,10),QL(8,10));mbQuadN(&mb,V(x,QL(18,10),0),V(x+w,QL(18,10),0),V(x+w,QL(18,10)-hh2,QL(2,100)),V(x,QL(18,10)-hh2,QL(2,100)),TX_FLAT,CL(c[0],c[1],c[2]),V(0,0,QI(1)),1);}
      r=0;break;}
    case 3: /* scarecrow */
      mbBox(&mb,-QL(4,100),0,-QL(4,100),QL(4,100),QI(2),QL(4,100),TX_PLANK,wd,"b");mbBox(&mb,-QL(7,10),QL(145,100),-QL(3,100),QL(7,10),QL(152,100),QL(3,100),TX_PLANK,wd,NULL);
      mbBox(&mb,-QL(28,100),QL(9,10),-QL(12,100),QL(28,100),QL(155,100),QL(12,100),TX_FLAT,CL(QL(3,10),QL(42,100),QL(72,100)),NULL);mbBox(&mb,-QL(6,10),QL(138,100),-QL(8,100),QL(6,10),QL(155,100),QL(8,100),TX_FLAT,CL(QL(3,10),QL(42,100),QL(72,100)),NULL);
      {const int st=mb.n;mbIco(&mb,QL(17,100),TX_HAY,W1);mbXf(&mb,st,mT(0,QL(175,100),0));}mbCyl(&mb,0,0,QL(186,100),QL(188,100),QL(32,100),QL(32,100),8,TX_HAY,W1,1);mbCyl(&mb,0,0,QL(188,100),QL(202,100),QL(15,100),QL(13,100),8,TX_HAY,W1,1);
      r=0;break;
    case 4: /* rain barrel and a wheelbarrow */
      mbCyl(&mb,0,0,0,QL(9,10),QL(32,100),QL(3,10),8,TX_FLAT,CL(QL(3,10),QL(45,100),QL(72,100)),1);mbCyl(&mb,0,0,QL(88,100),QL(9,10),QL(28,100),QL(28,100),8,TX_FLAT,CL(QL(2,10),QL(3,10),QL(4,10)),1);
      {const int st=mb.n;mbBox(&mb,-QL(3,10),QL(3,10),-QL(4,10),QL(3,10),QL(6,10),QL(4,10),TX_FLAT,CL(QL(4,10),QL(5,10),QL(45,100)),NULL);mbCyl(&mb,0,QL(55,100),QL(5,100),QL(25,100),QL(2,10),QL(2,10),6,TX_DRONE,W1,1);
        for(int s=-1;s<=1;s+=2){mbBox(&mb,s*QL(25,100)-QL(2,100),QL(45,100),QL(4,10),s*QL(25,100)+QL(2,100),QL(5,10),QL(11,10),TX_PLANK,wd,NULL);}mbXf(&mb,st,mC(2,mT(QI(1),0,QL(3,10)),mRY(QL(7,10))));}
      r=QL(4,10);h=QL(9,10);break;
    default: /* banya: a little log sauna with a stovepipe */
      for(int k=0;k<9;k++){mbBox(&mb,-QL(12,10),k*QL(24,100),-QI(1),QL(12,10),k*QL(24,100)+QL(24,100),-QL(85,100),TX_BARK,CL(QL(85,100),QL(72,100),QL(58,100)),NULL);mbBox(&mb,-QL(12,10),k*QL(24,100),QL(85,100),QL(12,10),k*QL(24,100)+QL(24,100),QI(1),TX_BARK,CL(QL(85,100),QL(72,100),QL(58,100)),NULL);
        mbBox(&mb,-QL(12,10),k*QL(24,100)+QL(12,100),-QL(85,100),-QL(105,100),k*QL(24,100)+QL(36,100),QL(85,100),TX_BARK,CL(QL(85,100),QL(72,100),QL(58,100)),NULL);mbBox(&mb,QL(105,100),k*QL(24,100)+QL(12,100),-QL(85,100),QL(12,10),k*QL(24,100)+QL(36,100),QL(85,100),TX_BARK,CL(QL(85,100),QL(72,100),QL(58,100)),NULL);}
      mbQuadN(&mb,V(-QL(14,10),QL(21,10),-QL(12,10)),V(QL(14,10),QL(21,10),-QL(12,10)),V(QL(14,10),QL(29,10),0),V(-QL(14,10),QL(29,10),0),TX_ROOF,W1,V(0,QI(1),-QL(6,10)),1);mbQuadN(&mb,V(-QL(14,10),QL(21,10),QL(12,10)),V(QL(14,10),QL(21,10),QL(12,10)),V(QL(14,10),QL(29,10),0),V(-QL(14,10),QL(29,10),0),TX_ROOF,W1,V(0,QI(1),QL(6,10)),1);
      for(int s=-1;s<=1;s+=2){V3 n=V(QI(s),0,0);mbTri(&mb,V(s*QL(12,10),QL(215,100),QI(-1)),V(s*QL(12,10),QL(215,100),QI(1)),V(s*QL(12,10),QL(285,100),0),TX_BARK,CL(QL(85,100),QL(72,100),QL(58,100)),7,0,&n,NULL);}
      mbBox(&mb,-QL(35,100),0,-QL(102,100),QL(35,100),QL(17,10),-QL(98,100),TX_PLANK,CL(QL(5,10),QL(38,100),QL(28,100)),NULL);mbCyl(&mb,QL(7,10),QL(4,10),QL(24,10),QL(33,10),QL(8,100),QL(8,100),6,TX_DRONE,W1,1);
      r=QL(125,100);h=QL(22,10);
      pStatic(&mb,lx,lz,0,0);pBox(lx,lz,QL(12,10),QI(1),0,h);return;}
  for(int k=0;k<5;k++)weeds(&mb,rr(-QL(8,10),QL(8,10)),rr(-QL(8,10),QL(8,10)),rr(QL(4,10),QI(1)),4,CL(QL(32,100),QL(56,100),QL(22,100)));
  pStatic(&mb,lx,lz,0,0);if(r>0){q32 wx,wz;lw(lx,lz,&wx,&wz);pCirc(wx,wz,r,h);}
}
static void pGardener(q32 lx,q32 lz){
  if(nGard>=PMAXG){return;}Gard*g=&gard[nGard];memset(g,0,sizeof*g);lw(lx,lz,&g->x,&g->z);g->tx=g->x;g->tz=g->z;g->yaw=QM(RNG(),TAU);g->plot=pcPlot;
  g->shirt=QT(qfloor(RNG()*8));g->hat=QT(qfloor(RNG()*4));g->tool=QT(qfloor(RNG()*3));g->target=-1;g->name=(nGard*7+3)%16;g->want=-1;g->t=RNG()*3;nGard++;}

static int plotOK(q32 x,q32 z,q32 hx,q32 hz){
  for(q32 dz=-hz-QI(1);dz<=hz+QI(1);dz+=QI(1))for(q32 dx=-hx-QI(1);dx<=hx+QI(1);dx+=QI(1)){const q32 px=x+dx,pz=z+dz;const int c=cellAt(px,pz);
    if(c<0||ctype[c]==T_TRENCH||ctype[c]==T_ROAD||ctype[c]==T_FOREST)return 0;
    const IList*l=colsNear(px,pz);for(int i=0;i<l->n;i++)if(insideCol(&cols[l->v[i]],px,pz,QL(12,10)))return 0;
    if(waterLevelAt(px,pz)>terrainH(px,pz)-QL(6,10))return 0;}
  q32 lo=QHUGE,hi=-QHUGE;for(q32 dz=-hz;dz<=hz;dz+=QI(2))for(q32 dx=-hx;dx<=hx;dx+=QI(2)){const q32 h=terrainH(x+dx,z+dz);lo=mind(lo,h);hi=maxd(hi,h);}
  return hi-lo<QL(18,10);
}
static void critterSpawn(void);
static int muTgt;static int muCovers(q32 x,q32 z);static int muTarget(q32 best);static void muUse(int i);static void muUpdate(q32 dt);static void muDraw(void);
static void peaceBuild(void){
  if(peaceBuilt){return;}peaceBuilt=1;
  const uint32_t saved=rngState;rngSeed(19910824);
  /* pick dacha plots: open land, no trenches, roads, tree lines, wrecks or water */
  nPlots=0;
  for(int tries=0;tries<4000&&nPlots<PMAXP;tries++){
    const q32 x=rr(QI(14),QI(WORLD-14)),z=rr(QI(14),QI(WORLD-14)),hx=QI(8),hz=QI(7);int ok=1;
    for(int i=0;i<nPlots;i++)if(hyp2(x-plots[i].x,z-plots[i].z)<QI(26)){ok=0;break;}
    if(!ok||hyp2(x-spawnX,z-spawnZ)<QI(14))continue;
    if(!plotOK(x,z,maxd(hx,hz),maxd(hx,hz)))continue;
    Plot*p=&plots[nPlots];p->x=x;p->z=z;p->hx=hx;p->hz=hz;p->yaw=QM(qfloor(RNG()*4),M_PI)/2+rr(-QL(12,100),QL(12,100));snprintf(p->n,sizeof p->n,"DACHA \"%s\"",PLOTN[nPlots]);nPlots++;}
  static const q32 PAINT[6][3]={{QL(46,100),QL(64,100),QL(86,100)},{QL(5,10),QL(74,100),QL(5,10)},{QL(95,100),QL(85,100),QL(5,10)},{QL(9,10),QL(66,100),QL(6,10)},{QL(9,10),QL(9,10),QL(86,100)},{QL(62,100),QL(5,10),QL(4,10)}};
  static const int TREES[5]={IT_APPLE,IT_PEAR,IT_CHERRY,IT_PLUM,IT_APRICOT},BUSHES[3]={IT_RASPB,IT_CURRANT,IT_GOOSEB};
  static const int CROPS[11]={IT_STRAWB,IT_TOMATO,IT_CUKE,IT_CABBAGE,IT_CARROT,IT_BEET,IT_POTATO,IT_PUMPKIN,IT_PEPPER,IT_CORN,IT_MELON};
  for(int pi=0;pi<nPlots;pi++){
    plotFrame(pi);const Plot*p=&plots[pi];const q32 hx=p->hx,hz=p->hz;
    pFence(hx,hz,QL(11,10));
    pHouse(-hx+QL(32,10),hz-QL(26,10),PAINT[QT(qfloor(RNG()*6))],QT(qfloor(RNG()*3)));
    pFlowerBed(-hx+QL(16,10),-QL(3,10));
    /* beds in rows on the sunny half */
    const int nb=3+QT(qfloor(RNG()*3));for(int i=0;i<nb;i++){const int it=CROPS[QT(qfloor(RNG()*11))];pBed(QL(18,10)+(i%2)*QL(39,10),-hz+QL(16,10)+(i/2)*QL(19,10),0,it);}
    /* fruit trees at the back and along the side */
    const int nt=3+QT(qfloor(RNG()*2));for(int i=0;i<nt;i++)pFruitTree(-QI(1)+QM((QI(i)+QL(5,10)),(QL(74,10)/nt))+rr(-QL(4,10),QL(4,10)),rr(QI(4),QL(56,10)),TREES[QT(qfloor(RNG()*5))]);
    /* berry bushes along the left fence */
    for(int i=0;i<2;i++)pBush(-hx+QL(9,10),-hz+QL(13,10)+i*QL(15,10),BUSHES[QT(qfloor(RNG()*3))]);
    pBush(QL(12,10),-hz+QL(8,10),BUSHES[QT(qfloor(RNG()*3))]);
    /* sunflowers along the front fence */
    pBed(-hx+QL(46,10),-hz+QL(9,10),0,IT_SEEDS);
    pTable(-QI(1),QL(8,10));
    pBench(QL(24,10),QL(12,10),0,(int)(RNG()<QL(4,10)));
    if(pi%2==0)pWell(-QI(3),-QI(3));else pDecor(-QL(16,10),-QL(24,10),4);
    if(pi%4==3)pDecor(hx-QL(22,10),QL(8,10),5);else if(pi%3!=1)pHives(hx-QL(32,10),QL(2,10));else pGreenhouse(hx-QI(2),QL(9,10),RNG()<QL(5,10)?IT_TOMATO:IT_CUKE);
    if(pi%2==1)pCoop(-hx+QL(22,10),-QL(19,10));else pDecor(-hx+QL(22,10),-QL(19,10),1);
    pDecor(hx-QL(9,10),hz-QL(9,10),0);
    if(RNG()<QL(6,10))pDecor(QL(375,100),-hz+QL(53,10),3);
    if(RNG()<QL(5,10))pDecor(-QL(5,10),QL(27,10),2);
    /* tall grass and nettles everywhere the gardeners lost the fight */
    {MB mb;mbInit(&mb,QI(32));for(int k=0;k<40;k++){const q32 x=rr(-hx,hx),z=rr(-hz,hz);weeds(&mb,x,z,rr(QL(3,10),QL(11,10)),4,cjit(QL(34,100),QL(58,100),QL(24,100),QL(1,10)));}
      for(int k=0;k<12;k++){const q32 x=rr(-hx,hx),z=rr(-hz,hz);lushBlob(&mb,x,QL(15,100),z,QL(3,10),QL(25,100),QL(3,10),cjit(QL(3,10),QL(54,100),QL(22,100),QL(12,100)),k);
        if(RNG()<QL(5,10))flowerDots(&mb,x,QL(4,10),z,QL(4,100),4,RNG()<QL(5,10)?CL(QL(98,100),QL(98,100),QL(95,100)):CL(QL(98,100),QL(85,100),QL(2,10)));}
      pStatic(&mb,0,0,0,0);} /* peaceSettle() seats these on the ground */
    const int ng=1+(int)(RNG()<QL(6,10));for(int i=0;i<ng;i++)pGardener(rr(QI(-2),QI(3)),rr(QI(-3),QI(2)));
  }
  critterSpawn();
  rngState=saved;
}
/* the plot-wide weed batch is placed at the plot centre's height: re-seat each triangle on the terrain */
static void peaceSettle(void){
  for(int s=0;s<nPST;s++){Static*o=&PSTv[s];if(o->r<QI(6))continue;
    for(int t=0;t<o->n;t++){q32*q=o->P+t*9;const q32 cx=(q[0]+q[3]+q[6])/3,cz=(q[2]+q[5]+q[8])/3,lo=qmin(q[1],qmin(q[4],q[7]));const q32 d=terrainH(cx,cz)-lo;
      if(qabs(d)<QI(4))for(int k=0;k<3;k++)q[k*3+1]+=d;}}
}
static void peaceMeshes(void){
  MB b;
  /* sunflower head: brown disc ringed with petals */
  mbInit(&b,QI(32));mbCyl(&b,0,0,-QL(4,100),QL(4,100),QL(55,100),QL(55,100),10,TX_FLAT,CL(QL(36,100),QL(22,100),QL(12,100)),1);
  for(int i=0;i<14;i++){const q32 a=i*TAU/14,a1=a+QL(22,100),a2=a-QL(22,100);mbTri(&b,V(QM(qcos(a1),QL(5,10)),0,QM(qsin(a1),QL(5,10))),V(QM(qcos(a),QI(1)),0,QM(qsin(a),QI(1))),V(QM(qcos(a2),QL(5,10)),0,QM(qsin(a2),QL(5,10))),TX_FLAT,CL(QI(1),QL(82,100),QL(12,100)),7,1,NULL,NULL);}
  mbXf(&b,0,mRX(M_PI/2-QL(35,100)));M_PSUN=mbMesh(&b);
  mbInit(&b,QI(32));mbCyl(&b,0,0,QI(-1),QL(25,100),QL(15,100),QI(1),6,TX_FLAT,W1,1);M_PCONE=mbMesh(&b);
  mbInit(&b,QI(32));mbCyl(&b,0,0,0,QL(12,100),QL(6,100),QL(6,100),7,TX_FLAT,CL(QL(95,100),QL(66,100),QL(12,100)),1);mbCyl(&b,0,0,QL(12,100),QL(15,100),QL(65,1000),QL(65,1000),7,TX_FLAT,CL(QL(95,100),QL(95,100),QL(9,10)),1);M_PJAR=mbMesh(&b);
  mbInit(&b,QI(32));mbCyl(&b,0,0,0,QL(26,100),QL(12,100),QL(11,100),7,TX_FLAT,CL(QL(3,10),QL(6,10),QL(36,100)),1);{const int st=b.n;mbCyl(&b,0,0,0,QL(32,100),QL(2,100),QL(3,100),4,TX_FLAT,CL(QL(3,10),QL(6,10),QL(36,100)),1);mbXf(&b,st,mC(2,mT(0,QL(8,100),QL(1,10)),mRX(QI(1))));}
  mbBox(&b,-QL(1,100),QL(26,100),-QL(1,10),QL(1,100),QL(34,100),QL(1,10),TX_FLAT,CL(QL(25,100),QL(5,10),QL(3,10)),NULL);M_PCAN=mbMesh(&b);
  mbInit(&b,QI(32));mbBox(&b,-QL(18,1000),0,-QL(18,1000),QL(18,1000),QL(14,10),QL(18,1000),TX_PLANK,W1,NULL);mbBox(&b,-QL(9,100),QL(138,100),-QL(2,100),QL(9,100),QL(142,100),QL(14,100),TX_DRONE,W1,NULL);M_PHOE=mbMesh(&b);
}

/* ---- simulation ---- */
static int ripeSlot(const PThing*t){int best=-1;q32 bg=QL(999,1000);for(int i=0;i<t->ns;i++)if(t->gr[i]>bg){bg=t->gr[i];best=i;}return best;}
static int ripeCount(const PThing*t){int n=0;for(int i=0;i<t->ns;i++)if(t->gr[i]>=QI(1))n++;return n;}
static int basketTotal(void){int n=0;for(int i=0;i<IT_COUNT;i++)n+=basket[i];return n;}
static void sndPluck(void){sndNoise(0,QL(5,100),FT_BP,QI(1900),QI(3),QL(12,100),0,0);sndTone(0,QL(7,100),OSC_SINE,QI(820),QI(520),QL(7,100),0,0);}
static void sndChirp(q32 pan){const q32 f=rnd(QI(2600),QI(4200));const int n=2+QT((frand()*3));for(int i=0;i<n;i++)sndTone(i*QL(11,100),QL(7,100),OSC_SINE,f,QM(f,rnd(QL(11,10),QL(14,10))),QL(25,1000),pan,0);}
static void sndPour(void){sndNoise(0,QL(7,10),FT_BP,QI(2200),QL(8,10),QL(8,100),0,QI(3200));}
/* ---- animals (PEACE): mammoths, cows, sheep, llamas, emus, dogs, cats and songbirds ----
 * Each one has a home and a roam radius, wanders between open spots (no
 * trenches, wrecks, houses, tree lines or water), grazes or pecks when it
 * stops, makes its noise now and then, and reacts to you. */
enum{SP_MAMMOTH,SP_COW,SP_SHEEP,SP_LLAMA,SP_EMU,SP_DOG,SP_CAT,SP_BIRD,SP_HORSE,SP_GOAT,SP_HARE,SP_COUNT};
typedef struct{const char*n;q32 walk,run,fleeD,roam,rad,s0,s1;}SpDef;
static const SpDef SPD[SP_COUNT]={
  {"MAMMOTH",QI(1),QL(24,10),0,QI(26),QL(16,10),QI(10),QI(22)},{"COW",QL(7,10),QL(22,10),0,QI(14),QL(7,10),QI(8),QI(18)},{"SHEEP",QL(8,10),QL(32,10),QL(26,10),QI(12),QL(45,100),QI(4),QI(11)},{"LLAMA",QI(1),QI(3),0,QI(14),QL(5,10),QI(10),QI(22)},
  {"EMU",QL(16,10),QL(75,10),0,QI(22),QL(4,10),QI(8),QI(16)},{"DOG",QL(17,10),QL(55,10),0,QI(10),QL(35,100),QI(7),QI(15)},{"CAT",QL(6,10),QL(35,10),0,QI(7),QL(25,100),QI(14),QI(30)},{"SONGBIRD",QL(6,10),QL(65,10),QL(45,10),QI(20),QL(8,100),QI(2),QI(6)},
  {"HORSE",QL(13,10),QI(6),0,QI(22),QL(55,100),QI(9),QI(20)},{"GOAT",QL(8,10),QL(36,10),0,QI(12),QL(32,100),QI(6),QI(14)},{"HARE",QI(1),QI(9),QI(6),QI(18),QL(14,100),QI(40),QI(80)}};
typedef struct{int sp,col,st;q32 x,y,z,yaw,tx,tz,ty,t,walk,flee,head,hx,hz,cd,follow,snd,sc,shorn,wag,ph;}Critter;
#define MAXC 300
static Critter crit[MAXC];static int nCrit=0,pTgtC=-1;
static int critOpen(q32 x,q32 z,q32 pad,int big){
  if(x<QI(2)||z<QI(2)||x>QI(WORLD-2)||z>QI(WORLD-2)){return 0;}const int c=cellAt(x,z);if(c<0||ctype[c]==T_TRENCH||(big&&ctype[c]==T_FOREST))return 0;
  if(waterLevelAt(x,z)>terrainH(x,z)-QL(3,10))return 0;
  const IList*l=colsNear(x,z);for(int i=0;i<l->n;i++)if(insideCol(&cols[l->v[i]],x,z,pad))return 0;return 1;}
static int critPath(q32 x0,q32 z0,q32 x1,q32 z1,q32 pad,int big){for(int k=1;k<=4;k++){const q32 f=QD(QI(k),QI(4));if(!critOpen(lerp(x0,x1,f),lerp(z0,z1,f),pad,big))return 0;}return 1;}
static int critBig(const Critter*c){return c->sp<=SP_EMU||c->sp==SP_HORSE;}
static Critter*addCrit(int sp,q32 x,q32 z,int col){if(nCrit>=MAXC)return NULL;Critter*c=&crit[nCrit++];memset(c,0,sizeof*c);
  c->sp=sp;c->col=col;c->x=c->tx=c->hx=x;c->z=c->tz=c->hz=z;c->y=terrainH(x,z);c->yaw=QM(RNG(),TAU);c->sc=rr(QL(92,100),QL(108,100));c->t=RNG()*5;c->snd=rr(SPD[sp].s0,SPD[sp].s1);c->ph=QM(RNG(),TAU);return c;}
static int farFromPlots(q32 x,q32 z,q32 m){for(int i=0;i<nPlots;i++)if(hyp2(x-plots[i].x,z-plots[i].z)<QI(11)+m)return 0;return 1;}
static int findOpen(q32*x,q32*z,q32 pad,q32 m){
  for(int k=0;k<600;k++){const q32 px=rr(QI(12),QI(WORLD-12)),pz=rr(QI(12),QI(WORLD-12));if(!farFromPlots(px,pz,m))continue;int ok=1;
    for(int j=0;j<9&&ok;j++){const q32 a=j*TAU/8,r=QI(j?6:0);ok=critOpen(px+QM(qsin(a),r),pz+QM(qcos(a),r),pad,1);}
    if(ok){*x=px;*z=pz;return 1;}}
  return 0;}
static void herd(int sp,int groups,int n0,int n1,q32 pad,q32 m,int ncol){
  for(int g=0;g<groups;g++){q32 x,z;if(!findOpen(&x,&z,pad,m))continue;const int n=n0+QT(qfloor(RNG()*(n1-n0+1)));
    for(int i=0;i<n;i++){q32 px=x+rr(QI(-4),QI(4)),pz=z+rr(QI(-4),QI(4));if(!critOpen(px,pz,pad,1)){px=x;pz=z;}
      Critter*c=addCrit(sp,px,pz,QT(qfloor(RNG()*ncol)));if(!c)continue;c->hx=x;c->hz=z;if(i==n-1&&n>2&&sp!=SP_EMU)c->sc=QM(c->sc,QL(58,100)); /* a calf / lamb / cria */}}}
static void critterSpawn(void){
  nCrit=0;
  herd(SP_MAMMOTH,2,3,4,QL(22,10),QI(14),3);herd(SP_COW,4,2,3,QI(1),QI(3),3);herd(SP_SHEEP,3,5,8,QL(6,10),QI(3),1);herd(SP_LLAMA,2,2,3,QL(7,10),QI(4),3);herd(SP_EMU,2,3,4,QL(6,10),QI(6),1);
  for(int i=0;i<nCrit;i++)if(crit[i].sp==SP_SHEEP&&RNG()<QL(12,100))crit[i].col=1; /* the black sheep */
  for(int pi=0;pi<nPlots;pi++){plotFrame(pi);
    for(int k=0;k<20;k++){q32 x,z;lw(rr(QI(-6),QI(6)),rr(QI(-5),QI(5)),&x,&z);if(critOpen(x,z,QL(4,10),0)){Critter*c=addCrit(SP_DOG,x,z,QT(qfloor(RNG()*4)));if(c){c->hx=plots[pi].x;c->hz=plots[pi].z;}break;}}
    if(pi%2)for(int k=0;k<20;k++){q32 x,z;lw(rr(QI(-6),QI(6)),rr(QI(-5),QI(5)),&x,&z);if(critOpen(x,z,QL(3,10),0)){Critter*c=addCrit(SP_CAT,x,z,QT(qfloor(RNG()*4)));if(c){c->hx=plots[pi].x;c->hz=plots[pi].z;}break;}}
    /* a flock of songbirds around every dacha */
    const int nb=4+QT(qfloor(RNG()*4)),kind=QT(qfloor(RNG()*5));
    for(int i=0;i<nb;i++){q32 x,z;lw(rr(QI(-9),QI(9)),rr(QI(-12),QI(-7)),&x,&z);Critter*c=addCrit(SP_BIRD,x,z,RNG()<QL(75,100)?kind:QT(qfloor(RNG()*5)));if(c){c->hx=plots[pi].x;c->hz=plots[pi].z;}}}
  for(int g=0;g<6;g++){q32 x,z;if(!findOpen(&x,&z,QL(3,10),0))continue;const int nb=3+QT(qfloor(RNG()*4)),kind=QT(qfloor(RNG()*5));for(int i=0;i<nb;i++)addCrit(SP_BIRD,x+rr(QI(-3),QI(3)),z+rr(QI(-3),QI(3)),kind);}
  /* horses (ride them, they're quicker than mammoths), goats, and hares that bolt when you come near */
  herd(SP_HORSE,3,3,5,QI(1),QI(8),4);herd(SP_GOAT,3,3,6,QL(5,10),QI(3),3);
  for(int g=0;g<14;g++){q32 x,z;if(!findOpen(&x,&z,QL(2,10),QI(2)))continue;addCrit(SP_HARE,x,z,QT(qfloor(RNG()*2)));}
}
/* ---- behaviour ---- */
static void critTarget(Critter*c){const SpDef*s=&SPD[c->sp];const int big=critBig(c);
  for(int k=0;k<8;k++){const q32 a=QM(frand(),TAU),r=QM(qsqrt(frand()),s->roam),tx=c->hx+QM(qsin(a),r),tz=c->hz+QM(qcos(a),r);
    if(critOpen(tx,tz,QM(s->rad,c->sc),big)&&critPath(c->x,c->z,tx,tz,QM(QM(s->rad,c->sc),QL(6,10)),big)){c->tx=tx;c->tz=tz;return;}}
  c->tx=c->x;c->tz=c->z;}
static void critFlee(Critter*c,q32 fx,q32 fz,q32 dist){const q32 ax=c->x-fx,az=c->z-fz;q32 l=hyp2(ax,az);if(l<QL(1,100)){l=QI(1);}
  const q32 tx=c->x+QM(QD(ax,l),dist),tz=c->z+QM(QD(az,l),dist);if(critOpen(tx,tz,SPD[c->sp].rad,critBig(c))){c->tx=tx;c->tz=tz;}c->flee=QL(16,10);}
static void critSound(const Critter*c,q32 d){
  const q32 g=clampd(QI(1)-d/55,0,QI(1)),pan=panOf(c->x,c->z),k=c->sc<QL(8,10)?QL(135,100):QI(1);if(g<=0)return;
  switch(c->sp){
    case SP_MAMMOTH:sndTone(0,QL(11,10),OSC_SAW,250*k,430*k,QM(QL(6,100),g),pan,1);sndTone(QL(5,100),QI(1),OSC_SAW,320*k,540*k,QM(QL(45,1000),g),pan,1);sndNoise(0,QI(1),FT_BP,QI(700),QI(2),QM(QL(5,100),g),pan,QI(1300));break;
    case SP_COW:sndTone(0,QL(13,10),OSC_SAW,140*k,104*k,QM(QL(7,100),g),pan,1);break;
    case SP_SHEEP:sndTone(0,QL(5,10),OSC_SAW,380*k,330*k,QM(QL(4,100),g),pan,1);sndTone(QL(12,100),QL(4,10),OSC_SAW,384*k,336*k,QM(QL(3,100),g),pan,0);break;
    case SP_LLAMA:sndTone(0,QL(8,10),OSC_SINE,320*k,290*k,QM(QL(5,100),g),pan,1);break;
    case SP_EMU:for(int i=0;i<4;i++)sndTone(i*QL(18,100),QL(15,100),OSC_SINE,QI(78),QI(62),QM(QL(12,100),g),pan,0);break;
    case SP_DOG:for(int i=0;i<2;i++){sndNoise(i*QL(22,100),QL(1,10),FT_BP,QI(950),QI(2),QM(QL(7,100),g),pan,0);sndTone(i*QL(22,100),QL(12,100),OSC_SAW,QI(540),QI(360),QM(QL(5,100),g),pan,0);}break;
    case SP_CAT:sndTone(0,QL(25,100),OSC_SINE,QI(650),QI(900),QM(QL(3,100),g),pan,1);sndTone(QL(25,100),QL(35,100),OSC_SINE,QI(900),QI(600),QM(QL(3,100),g),pan,0);break;
    case SP_HORSE:sndTone(0,QL(35,100),OSC_SAW,520*k,900*k,QM(QL(4,100),g),pan,0);sndTone(QL(3,10),QL(7,10),OSC_SAW,900*k,420*k,QM(QL(4,100),g),pan,0);for(int i=0;i<4;i++)sndTone(QL(3,10)+i*QL(12,100),QL(1,10),OSC_SAW,700*k,640*k,QM(QL(2,100),g),pan,0);break;
    case SP_GOAT:for(int i=0;i<3;i++)sndTone(i*QL(11,100),QL(12,100),OSC_SAW,460*k,420*k,QM(QL(4,100),g),pan,0);break;
    case SP_HARE:break;
    default:if(d<QI(25))sndChirp(pan);break;}}
static void birdTakeOff(Critter*c,q32 fx,q32 fz){
  c->st=1;q32 l=hyp2(c->x-fx,c->z-fz);if(l<QL(1,100))l=QI(1);
  /* land somewhere else near home: the ground, or the top of a fruit tree */
  const q32 a=QM(frand(),TAU),r=rnd(QI(4),SPD[SP_BIRD].roam);c->tx=c->hx+QM(qsin(a),r);c->tz=c->hz+QM(qcos(a),r);c->ty=0;
  if(frand()<QL(5,10))for(int i=0;i<nPth;i++){const PThing*t=&pth[(i*7+QT((frand()*nPth)))%nPth];if(t->k==PK_TREE&&hyp2(t->x-c->hx,t->z-c->hz)<QI(25)){c->tx=t->x;c->tz=t->z;
      q32 top=0;for(int s=0;s<t->ns;s++)top=maxd(top,t->sp[s][1]);c->ty=top+QL(25,100);break;}}
  c->tx=clampd(c->tx,QI(3),QI(WORLD-3));c->tz=clampd(c->tz,QI(3),QI(WORLD-3));c->flee=QL(5,10);}
static void birdUpdate(Critter*c,q32 dt,q32 pd){
  if(c->st==0){
    c->y=terrainH(c->x,c->z)+c->ty;c->head=maxd(0,qsin(peaceT*9+c->ph))*(c->ty>0?0:1);
    if(c->t<=0){if(c->ty==0){const q32 a=QM(frand(),TAU);c->x+=QM(qsin(a),QL(25,100));c->z+=QM(qcos(a),QL(25,100));c->yaw=a;}c->t=rnd(QL(3,10),QL(18,10));}
    int scare=pd<SPD[SP_BIRD].fleeD+QI((hyp2(PL.vx,PL.vz)>QI(5)?3:0));
    for(int i=0;i<nCrit&&!scare;i++){const Critter*o=&crit[i];if((o->sp==SP_DOG||o->sp==SP_CAT)&&hyp2(o->x-c->x,o->z-c->z)<QI(2))scare=1;}
    if(scare)birdTakeOff(c,PL.x,PL.z);else if(frand()<QM(dt,QL(3,100)))birdTakeOff(c,c->x,c->z);
    return;}
  /* flying: cruise high, glide down to the landing spot */
  const q32 dx=c->tx-c->x,dz=c->tz-c->z,d=hyp2(dx,dz),gy=terrainH(c->tx,c->tz)+c->ty,cruise=maxd(terrainH(c->x,c->z)+QI(5),gy+QI(2));
  const q32 wantY=d<QI(4)?gy:cruise;c->yaw=qatan2(dx,dz);
  if(d>QL(8,100)){const q32 v=mind(d,QM(QM(QL(65,10),dt),(d<QI(4)?QL(6,10):QI(1))));c->x+=QM(QD(dx,d),v);c->z+=QM(QD(dz,d),v);}
  c->y+=clampd(wantY-c->y,-4*dt,QM(QL(35,10),dt));c->walk+=dt*(d<QI(4)?14:26);
  if(d<QL(1,10)&&qabs(c->y-gy)<QL(8,100)){c->st=0;c->t=rnd(QL(5,10),QI(2));c->y=gy;}}
static void critUpdate(q32 dt){
  for(int i=0;i<nCrit;i++){Critter*c=&crit[i];const SpDef*s=&SPD[c->sp];
    c->t-=dt;c->flee=maxd(0,c->flee-dt);c->cd=maxd(0,c->cd-dt);c->wag=maxd(0,c->wag-dt);c->follow=maxd(0,c->follow-dt);c->shorn=maxd(0,c->shorn-dt);
    const q32 pd=hyp2(PL.x-c->x,PL.z-c->z);
    c->snd-=dt;if(c->snd<=0){c->snd=rnd(s->s0,s->s1);if(pd<QI(55)&&(c->sp!=SP_BIRD||c->st==0))critSound(c,pd);}
    if(c->sp==SP_BIRD){birdUpdate(c,dt,pd);continue;}
    if(i==pRide){c->y=terrainH(c->x,c->z);continue;}
    q32 spd=s->walk;int loose=0;
    if(s->fleeD>0&&pd<s->fleeD&&c->flee<=0)critFlee(c,PL.x,PL.z,QI(6));
    if(c->sp==SP_EMU&&c->follow<=0){if(hyp2(PL.vx,PL.vz)>QI(6)&&pd<QI(6)&&c->flee<=0)critFlee(c,PL.x,PL.z,QI(12));
      else if(pd<QI(12)&&pd>QI(3)&&c->flee<=0&&frand()<QM(dt,QL(4,10))){const q32 a=qatan2(c->x-PL.x,c->z-PL.z);c->tx=PL.x+QM(qsin(a),QL(22,10));c->tz=PL.z+QM(qcos(a),QL(22,10));c->t=QI(4);}}
    if((c->sp==SP_DOG||c->sp==SP_EMU)&&c->follow>0){const q32 bx=PL.x-QM(qsin(PL.yaw+QL(7,10)),QL(16,10)),bz=PL.z-QM(qcos(PL.yaw+QL(7,10)),QL(16,10));
      if(hyp2(bx-c->x,bz-c->z)>QL(12,10)){c->tx=bx;c->tz=bz;}spd=pd>QI(4)?s->run:QM(s->walk,QL(16,10));loose=1;}
    else if(c->sp==SP_DOG&&pd<QI(7)&&pd>QL(16,10)&&c->cd<=0&&frand()<QM(dt,QL(5,10))){const q32 a=qatan2(c->x-PL.x,c->z-PL.z);c->tx=PL.x+QM(qsin(a),QL(13,10));c->tz=PL.z+QM(qcos(a),QL(13,10));c->wag=QI(4);c->cd=QI(12);spd=s->run;}
    if(c->flee>0)spd=s->run;
    const q32 dx=c->tx-c->x,dz=c->tz-c->z,d=hyp2(dx,dz);
    if(d>QL(15,100)){const q32 want=qatan2(dx,dz),turn=wrapA(want-c->yaw);c->yaw+=QM(turn,mind(QI(1),QM(dt,(c->sp==SP_MAMMOTH?QL(14,10):QL(45,10)))));
      const q32 v=QM(QM(spd,clampd(qcos(turn),QL(15,100),QI(1))),(c->sc<QL(8,10)&&c->sp!=SP_DOG?QL(115,100):QI(1))),nx=c->x+QM(QM(qsin(c->yaw),v),dt),nz=c->z+QM(QM(qcos(c->yaw),v),dt);
      if(loose||critOpen(nx,nz,QM(QM(s->rad,c->sc),QL(5,10)),critBig(c))){c->x=nx;c->z=nz;}else critTarget(c);
      c->walk+=QD(QM(QM(dt,v),(c->sp==SP_MAMMOTH?QL(13,10):c->sp==SP_EMU?QL(26,10):QL(34,10))),maxd(QL(45,100),c->sc));c->head=maxd(0,c->head-dt*2);}
    else{c->head=mind(QI(1),c->head+QM(dt,QL(12,10)));if(c->t<=0){critTarget(c);c->t=rnd(QI(3),QI(11));}}
    c->y=terrainH(c->x,c->z);
    if(s->rad>=QL(45,100)){const q32 rr2=QM(s->rad,c->sc)+QL(32,100);if(pd<rr2&&pd>QL(1,1000)&&pRide<0){PL.x=c->x+QM(QD((PL.x-c->x),pd),rr2);PL.z=c->z+QM(QD((PL.z-c->z),pd),rr2);}}
  }
}
/* ---- riding a mammoth ---- */
static void rideUpdate(q32 dt){
  Critter*c=&crit[pRide];const int hs=c->sp==SP_HORSE;
  const q32 turn=QI(((K[KC_D]||K[KC_RIGHT])?1:0)-((K[KC_A]||K[KC_LEFT])?1:0)),go=QI(((K[KC_W]||K[KC_UP])?1:0))-((K[KC_S]||K[KC_DOWN])?QL(5,10):0);
  c->yaw+=QM(QM(turn,(hs?QL(18,10):QL(8,10))),dt);PL.yaw+=QM(QM(turn,(hs?QL(18,10):QL(8,10))),dt);
  const q32 sp=QM(go,((K[KC_LSHIFT]||K[KC_RSHIFT])?(hs?QL(85,10):QL(26,10)):(hs?QL(28,10):QL(12,10)))),nx=c->x+QM(QM(qsin(c->yaw),sp),dt),nz=c->z+QM(QM(qcos(c->yaw),sp),dt);
  if(critOpen(nx,nz,QI(1),0)){c->x=nx;c->z=nz;}
  c->walk+=QM(QM(dt,qabs(sp)),(hs?QL(22,10):QL(13,10)));c->tx=c->x;c->tz=c->z;c->hx=c->x;c->hz=c->z;c->t=QI(6);c->head=0;
  const q32 bob=QM(QM(qabs(qsin(c->walk)),(hs?QL(12,100):QL(8,100))),mind(QI(1),qabs(sp)));
  PL.x=c->x-QM(QM(qsin(c->yaw),(hs?QL(1,10):QL(3,10))),c->sc);PL.z=c->z-QM(QM(qcos(c->yaw),(hs?QL(1,10):QL(3,10))),c->sc);PL.y=terrainH(c->x,c->z)+QM((hs?QL(102,100):QL(345,100)),c->sc)+bob;PL.vx=PL.vz=PL.vy=0;PL.grounded=1;PL.crouch=1;PL.ch=QI(1);
}
static void critDismount(void){Critter*c=&crit[pRide];pRide=-1;PL.crouch=0;
  for(int k=0;k<8;k++){const q32 a=c->yaw+M_PI/2+k*M_PI/4,x=c->x+QM(QM(qsin(a),QL(26,10)),c->sc),z=c->z+QM(QM(qcos(a),QL(26,10)),c->sc);if(critOpen(x,z,QL(4,10),0)||k==7){PL.x=x;PL.z=z;break;}}
  PL.y=groundAt(PL.x,PL.z,QHUGE);PL.grounded=1;toast(c->sp==SP_HORSE?"YOU HOP OFF THE HORSE":"YOU SLIDE DOWN THE MAMMOTH",0xffe8e4d2,QL(14,10));}
static void critUse(int i){
  Critter*c=&crit[i];const q32 pan=panOf(c->x,c->z);
  switch(c->sp){
    case SP_MAMMOTH:if(c->sc>QL(8,10)){pRide=i;pSit=0;score+=QI(10);critSound(c,0);toast("YOU CLIMB ONTO THE MAMMOTH",0xff7dff8a,QL(24,10));toast("W/S walk \xc2\xb7 A/D turn \xc2\xb7 SHIFT hurry \xc2\xb7 F get off",0xffe8e4d2,QL(35,10));}
      else{score+=QI(5);critSound(c,0);toast("THE MAMMOTH CALF WRAPS ITS TRUNK AROUND YOUR ARM",0xffffd27a,QI(2));}break;
    case SP_COW:if(c->cd<=0&&c->sc>QL(8,10)){c->cd=QI(60);basket[IT_MILK]++;pHarv++;score+=QI(10);sndPour();toast("+1 JUG OF MILK",0xfff4f4ee,QL(16,10));}
      else{score+=QI(3);critSound(c,0);toast("THE COW CHEWS AND CONSIDERS YOU",0xffe8e4d2,QL(16,10));}break;
    case SP_SHEEP:if(c->shorn<=0&&c->sc>QL(8,10)){c->shorn=QI(150);basket[IT_WOOL]++;pHarv++;score+=QI(10);sndNoise(0,QL(6,10),FT_HP,QI(3000),QI(1),QL(8,100),pan,0);critSound(c,0);toast("+1 BAG OF WOOL \xc2\xb7 THE SHEEP LOOKS SURPRISED",0xfff4ecd2,QI(2));}
      else{score+=QI(3);critSound(c,0);toast("THE SHEEP LEANS INTO YOU",0xffe8e4d2,QL(14,10));}break;
    case SP_LLAMA:score+=QI(5);if(frand()<QL(25,100)){PL.hurt=mind(QI(1),PL.hurt+QL(25,100));sndNoise(0,QL(15,100),FT_BP,QI(1800),QI(1),QL(12,100),pan,0);toast("THE LLAMA SPAT ON YOU",0xffffc040,QL(18,10));}
      else{critSound(c,0);toast("THE LLAMA HUMS AT YOU",0xffffd27a,QL(16,10));}break;
    case SP_EMU:if(basket[IT_SEEDS]>0){basket[IT_SEEDS]--;c->follow=QI(45);score+=QI(10);critSound(c,0);toast("THE EMU LOVES SUNFLOWER SEEDS. IT FOLLOWS YOU NOW.",0xff7dff8a,QL(24,10));}
      else{score+=QI(3);toast("THE EMU STARES INTO YOUR SOUL \xc2\xb7 (IT WANTS SUNFLOWER SEEDS)",0xffe8e4d2,QL(22,10));}break;
    case SP_DOG:c->follow=QI(120);c->wag=QI(5);score+=QI(5);critSound(c,0);toast(c->col==1?"GOOD BOY. HE FOLLOWS YOU NOW.":"GOOD DOG. IT FOLLOWS YOU NOW.",0xff7dff8a,QI(2));break;
    case SP_CAT:score+=QI(5);c->wag=QI(3);sndNoise(0,QL(14,10),FT_LP,QI(110),QI(3),QL(22,100),0,0);c->tx=c->x;c->tz=c->z;c->t=QI(6);toast(c->col==2?"THE CAT ALLOWS IT":"THE CAT PURRS",0xffffd27a,QL(14,10));break;
    case SP_HORSE:if(c->sc>QL(8,10)){pRide=i;pSit=0;score+=QI(10);critSound(c,0);toast("YOU SWING UP ONTO THE HORSE",0xff7dff8a,QL(24,10));toast("W/S walk \xc2\xb7 A/D turn \xc2\xb7 SHIFT gallop \xc2\xb7 F get off",0xffe8e4d2,QL(35,10));}
      else{score+=QI(5);critSound(c,0);toast("THE FOAL NUZZLES YOUR POCKETS",0xffffd27a,QI(2));}break;
    case SP_GOAT:score+=QI(5);if(frand()<QL(3,10)){PL.hurt=mind(QI(1),PL.hurt+QL(15,100));shake+=QL(3,10);sndNoise(0,QL(1,10),FT_LP,QI(300),QI(1),QL(3,10),pan,0);toast("THE GOAT HEADBUTTS YOU",0xffffc040,QL(16,10));}
      else{critSound(c,0);c->cd=QI(8);toast("THE GOAT TRIES TO EAT YOUR SLEEVE",0xffffd27a,QL(16,10));}break;
    case SP_HARE:score+=QI(20);toast("YOU CAUGHT UP WITH A HARE. IT IS NOT IMPRESSED.",0xffffd27a,QI(2));critFlee(c,PL.x,PL.z,QI(14));break;
    default:break;}
}
static void critPrompt(const Critter*c){
  switch(c->sp){
    case SP_MAMMOTH:snprintf(pPrompt,sizeof pPrompt,c->sc>QL(8,10)?"*F* ride the mammoth":"*F* pat the mammoth calf");break;
    case SP_COW:snprintf(pPrompt,sizeof pPrompt,c->cd<=0&&c->sc>QL(8,10)?"*F* milk the cow":"*F* pat the cow");break;
    case SP_SHEEP:snprintf(pPrompt,sizeof pPrompt,c->shorn<=0&&c->sc>QL(8,10)?"*F* shear the sheep":"*F* pat the sheep");break;
    case SP_LLAMA:snprintf(pPrompt,sizeof pPrompt,"*F* pet the llama");break;
    case SP_EMU:snprintf(pPrompt,sizeof pPrompt,basket[IT_SEEDS]>0?"*F* feed the emu a sunflower":"*F* pat the emu");break;
    case SP_DOG:snprintf(pPrompt,sizeof pPrompt,c->follow>0?"*F* pet the dog \xc2\xb7 it's with you":"*F* pet the dog");break;
    case SP_CAT:snprintf(pPrompt,sizeof pPrompt,"*F* pet the cat");break;
    case SP_HORSE:snprintf(pPrompt,sizeof pPrompt,c->sc>QL(8,10)?"*F* ride the horse":"*F* pat the foal");break;
    case SP_GOAT:snprintf(pPrompt,sizeof pPrompt,"*F* scratch the goat");break;
    case SP_HARE:snprintf(pPrompt,sizeof pPrompt,"*F* pat the hare (if you can)");break;
    default:break;}}
/* ---- drawing: blocky bodies like the gardeners, legs swinging in diagonal pairs ---- */
static void legs4(M34 b,q32 hx,q32 hy,q32 fz,q32 bz,q32 len,q32 w,q32 ph,q32 amp,int tex,const q32*col){
  for(int k=0;k<4;k++){const q32 x=(k&1)?hx:-hx,z=k<2?fz:bz,a=QM(qsin(ph+((k==0||k==3)?0:M_PI)),amp);
    const M34 l=mMul(b,mC(2,mT(x,hy,z),mRX(a)));part3(l,0,-len/2,0,w,len,w,tex,col);}}
static void drawMammoth(const Critter*c){
  static const q32 FUR[3][3]={{QL(46,100),QL(3,10),QL(18,100)},{QL(54,100),QL(38,100),QL(22,100)},{QL(34,100),QL(24,100),QL(17,100)}},IV[3]={QL(96,100),QL(92,100),QL(8,10)};
  const q32*f=FUR[c->col%3];const q32 dk[3]={QM(f[0],QL(72,100)),QM(f[1],QL(72,100)),QM(f[2],QL(72,100))},sw=QM(qsin(QM(peaceT,QL(12,10))+c->ph),QL(22,100)),mv=QI(c->head<QL(5,10)?1:0);
  const M34 root=mC(3,mT(c->x,c->y,c->z),mRY(c->yaw),mS(c->sc,c->sc,c->sc));
  legs4(root,QL(62,100),QL(195,100),QI(1),-QI(1),QL(195,100),QL(6,10),c->walk,QM(QL(32,100),mv),TX_FLAT,dk);
  part3(root,0,QL(245,100),0,QL(19,10),QL(16,10),QI(3),TX_FLAT,f);part3(root,0,QL(32,10),QL(5,10),QL(145,100),QL(55,100),QL(15,10),TX_FLAT,f);part3(root,0,QL(295,100),-QL(9,10),QL(16,10),QL(75,100),QL(13,10),TX_FLAT,f);
  part3(root,0,QL(155,100),0,QI(2),QL(35,100),QL(29,10),TX_FLAT,dk);part3(root,0,QL(185,100),QL(12,10),QL(16,10),QL(6,10),QL(5,10),TX_FLAT,dk);
  const M34 tail=mMul(root,mC(2,mT(0,QL(26,10),-QL(15,10)),mRX(QL(3,10)+QM(qsin(peaceT*2+c->ph),QL(2,10)))));part3(tail,0,-QL(35,100),-QL(5,100),QL(12,100),QL(7,10),QL(12,100),TX_FLAT,dk);
  const M34 head=mMul(root,mC(2,mT(0,QL(295,100),QL(16,10)),mRX(QM(c->head,QL(35,100)))));
  part3(head,0,0,QL(25,100),QL(11,10),QL(125,100),QL(8,10),TX_FLAT,f);part3(head,0,QL(7,10),QL(1,10),QL(8,10),QL(4,10),QL(6,10),TX_FLAT,f);
  for(int s=-1;s<=1;s+=2)part3(head,s*QL(6,10),QL(1,10),QL(5,100),QL(12,100),QL(5,10),QL(4,10),TX_FLAT,dk);
  const M34 t1=mMul(head,mC(2,mT(0,-QL(35,100),QL(62,100)),mRX(-QL(25,100)-QM(sw,QL(4,10)))));part3(t1,0,-QL(42,100),0,QL(34,100),QL(85,100),QL(34,100),TX_FLAT,f);
  const M34 t2=mMul(t1,mC(2,mT(0,-QL(82,100),0),mRX(QL(15,100)+QM(sw,QL(6,10))+QM(c->head,QL(3,10)))));part3(t2,0,-QL(36,100),0,QL(27,100),QL(72,100),QL(27,100),TX_FLAT,f);
  const M34 t3=mMul(t2,mC(2,mT(0,-QL(7,10),0),mRX(QL(55,100)+sw)));part3(t3,0,-QL(22,100),0,QL(2,10),QL(45,100),QL(2,10),TX_FLAT,dk);
  lushFur(0);
  for(int s=-1;s<=1;s+=2){const M34 s1=mMul(head,mC(3,mT(s*QL(33,100),-QL(45,100),QL(55,100)),mRY(s*QL(3,10)),mRX(-QI(1))));part3(s1,0,-QL(45,100),0,QL(13,100),QL(9,10),QL(13,100),TX_FLAT,IV);
    const M34 s2=mMul(s1,mC(2,mT(0,-QL(88,100),0),mRX(-QL(8,10))));part3(s2,0,-QL(4,10),0,QL(11,100),QL(8,10),QL(11,100),TX_FLAT,IV);
    const M34 s3=mMul(s2,mC(2,mT(0,-QL(78,100),0),mRX(-QL(9,10))));part3(s3,0,-QL(25,100),0,QL(9,100),QL(5,10),QL(9,100),TX_FLAT,IV);}
  lushFur(LC_FUR);
}
static void drawCow(const Critter*c){
  static const q32 BASE[3][3]={{QL(95,100),QL(94,100),QL(9,10)},{QL(55,100),QL(36,100),QL(2,10)},{QL(95,100),QL(92,100),QL(88,100)}},PATCH[3][3]={{QL(12,100),QL(11,100),QL(11,100)},{QL(48,100),QL(3,10),QL(17,100)},{QL(62,100),QL(26,100),QL(16,100)}},PK[3]={QL(92,100),QL(62,100),QL(62,100)},HN[3]={QL(92,100),QL(88,100),QL(76,100)};
  const q32*b=BASE[c->col%3],*p=PATCH[c->col%3];const q32 mv=QI(c->head<QL(5,10)?1:0);
  const M34 root=mC(3,mT(c->x,c->y,c->z),mRY(c->yaw),mS(c->sc,c->sc,c->sc));
  legs4(root,QL(26,100),QL(86,100),QL(62,100),-QL(62,100),QL(86,100),QL(17,100),c->walk,QM(QL(42,100),mv),TX_FLAT,b);
  part3(root,0,QL(112,100),0,QL(76,100),QL(66,100),QL(162,100),TX_FLAT,b);part3(root,QL(2,100),QL(118,100),QL(3,10),QL(79,100),QL(42,100),QL(48,100),TX_FLAT,p);part3(root,-QL(2,100),QL(106,100),-QL(42,100),QL(79,100),QL(38,100),QL(42,100),TX_FLAT,p);
  part3(root,0,QL(74,100),-QL(42,100),QL(3,10),QL(14,100),QL(3,10),TX_FLAT,PK);
  const M34 tail=mMul(root,mC(2,mT(0,QL(138,100),-QL(8,10)),mRZ(QM(qsin(QM(peaceT,QL(24,10))+c->ph),QL(35,100)))));part3(tail,0,-QL(4,10),-QL(2,100),QL(5,100),QL(8,10),QL(5,100),TX_FLAT,b);
  const M34 head=mMul(root,mC(2,mT(0,QL(128,100),QL(8,10)),mRX(QM(c->head,QL(105,100)))));
  part3(head,0,-QL(5,100),QL(28,100),QL(36,100),QL(42,100),QL(55,100),TX_FLAT,b);part3(head,0,-QL(2,10),QL(58,100),QL(32,100),QL(2,10),QL(12,100),TX_FLAT,PK);
  for(int s=-1;s<=1;s+=2){part3(head,s*QL(2,10),QL(2,10),QL(18,100),QL(6,100),QL(16,100),QL(6,100),TX_FLAT,HN);part3(head,s*QL(26,100),QL(6,100),QL(18,100),QL(18,100),QL(6,100),QL(1,10),TX_FLAT,p);}
}
static void drawSheep(const Critter*c){
  static const q32 WOOL[2][3]={{QL(95,100),QL(93,100),QL(86,100)},{QL(22,100),QL(2,10),QL(2,10)}},SKIN[3]={QL(78,100),QL(7,10),QL(68,100)},FACE[2][3]={{QL(2,10),QL(18,100),QL(17,100)},{QL(12,100),QL(11,100),QL(11,100)}};
  const q32*w=WOOL[c->col&1],*fc=FACE[c->col&1];const q32 mv=QI(c->head<QL(5,10)?1:0),sh=c->shorn>0?QL(62,100):QI(1);
  const M34 root=mC(3,mT(c->x,c->y,c->z),mRY(c->yaw),mS(c->sc,c->sc,c->sc));
  legs4(root,QL(14,100),QL(52,100),QL(28,100),-QL(28,100),QL(52,100),QL(8,100),c->walk,QM(QL(5,10),mv),TX_FLAT,fc);
  if(c->shorn<=0)lushFur(LC_WOOL);
  drawMeshO(&M_ICO,mMul(root,mC(2,mT(0,QL(78,100),0),mS(QM(QL(42,100),sh),QM(QL(36,100),sh),QM(QL(58,100),sh)))),DO(.tint=c->shorn>0?SKIN:w));
  if(c->shorn<=0)drawMeshO(&M_ICO,mMul(root,mC(2,mT(0,QL(98,100),QL(5,100)),mS(QL(3,10),QL(2,10),QL(4,10)))),DO(.tint=w));
  lushFur(LC_FUR);
  const M34 head=mMul(root,mC(2,mT(0,QL(92,100),QL(5,10)),mRX(QM(c->head,QI(1)))));part3(head,0,-QL(5,100),QL(12,100),QL(18,100),QL(22,100),QL(3,10),TX_FLAT,fc);
  if(c->shorn<=0)part3(head,0,QL(8,100),QL(2,100),QL(22,100),QL(1,10),QL(2,10),TX_FLAT,w);
  for(int s=-1;s<=1;s+=2)part3(head,s*QL(13,100),QL(2,100),QL(4,100),QL(14,100),QL(5,100),QL(7,100),TX_FLAT,fc);
}
static void drawLlama(const Critter*c){
  static const q32 FUR[3][3]={{QL(95,100),QL(93,100),QL(88,100)},{QL(55,100),QL(38,100),QL(24,100)},{QL(84,100),QL(68,100),QL(46,100)}},BL[3][3]={{QL(85,100),QL(18,100),QL(22,100)},{QL(2,10),QL(5,10),QL(8,10)},{QL(95,100),QL(7,10),QL(1,10)}};
  const q32*f=FUR[c->col%3];const q32 mv=QI(c->head<QL(5,10)?1:0);
  const M34 root=mC(3,mT(c->x,c->y,c->z),mRY(c->yaw),mS(c->sc,c->sc,c->sc));
  legs4(root,QL(17,100),QL(98,100),QL(4,10),-QL(4,10),QL(98,100),QL(12,100),c->walk,QM(QL(38,100),mv),TX_FLAT,f);
  part3(root,0,QL(118,100),0,QL(46,100),QL(46,100),QL(102,100),TX_FLAT,f);if(c->sc>QL(8,10))part3(root,0,QL(142,100),-QL(5,100),QL(48,100),QL(5,100),QL(55,100),TX_FLAT,BL[(c->col+QT((c->ph*3)))%3]);
  part3(root,0,QL(132,100),-QL(52,100),QL(12,100),QL(2,10),QL(12,100),TX_FLAT,f);
  const M34 neck=mMul(root,mC(2,mT(0,QL(13,10),QL(45,100)),mRX(-QL(12,100)+QM(c->head,QL(125,100)))));part3(neck,0,QL(38,100),0,QL(2,10),QL(76,100),QL(22,100),TX_FLAT,f);
  part3(neck,0,QL(82,100),QL(12,100),QL(22,100),QL(22,100),QL(4,10),TX_FLAT,f);for(int s=-1;s<=1;s+=2)part3(neck,s*QL(7,100),QL(102,100),QL(4,100),QL(5,100),QL(22,100),QL(5,100),TX_FLAT,f);
}
static void drawEmu(const Critter*c){
  static const q32 BODY[3]={QL(38,100),QL(32,100),QL(27,100)},NECK[3]={QL(4,10),QL(46,100),QL(56,100)},LEG[3]={QL(45,100),QL(42,100),QL(38,100)},BK[3]={QL(2,10),QL(18,100),QL(16,100)};
  const M34 root=mC(3,mT(c->x,c->y,c->z),mRY(c->yaw),mS(c->sc,c->sc,c->sc));const q32 mv=QI(c->head<QL(5,10)?1:0);
  for(int s=-1;s<=1;s+=2){const q32 a=QM(QM(qsin(c->walk+(s>0?0:M_PI)),QL(7,10)),mv);const M34 hip=mMul(root,mC(2,mT(s*QL(1,10),QL(98,100),0),mRX(a)));part3(hip,0,-QL(48,100),0,QL(7,100),QL(96,100),QL(7,100),TX_FLAT,LEG);part3(hip,0,-QL(96,100),QL(6,100),QL(12,100),QL(4,100),QL(18,100),TX_FLAT,LEG);}
  drawMeshO(&M_ICO,mMul(root,mC(2,mT(0,QL(115,100),0),mS(QL(33,100),QL(3,10),QL(46,100)))),DO(.tint=BODY));
  const M34 neck=mMul(root,mC(2,mT(0,QL(13,10),QL(32,100)),mRX(-QL(25,100)+QM(c->head,QL(17,10)))));part3(neck,0,QL(32,100),0,QL(8,100),QL(66,100),QL(8,100),TX_FLAT,NECK);
  part3(neck,0,QL(68,100),QL(4,100),QL(11,100),QL(1,10),QL(15,100),TX_FLAT,NECK);part3(neck,0,QL(66,100),QL(15,100),QL(5,100),QL(4,100),QL(8,100),TX_FLAT,BK);
}
static void drawDog(const Critter*c){
  static const q32 FUR[4][3]={{QL(86,100),QL(64,100),QL(32,100)},{QL(15,100),QL(13,100),QL(12,100)},{QL(9,10),QL(88,100),QL(84,100)},{QL(45,100),QL(3,10),QL(18,100)}},NOSE[3]={QL(6,100),QL(5,100),QL(5,100)};
  const q32*f=FUR[c->col&3];const q32 dk[3]={QM(f[0],QL(7,10)),QM(f[1],QL(7,10)),QM(f[2],QL(7,10))};const int moving=hyp2(c->tx-c->x,c->tz-c->z)>QL(15,100);
  const M34 root=mC(3,mT(c->x,c->y,c->z),mRY(c->yaw),mS(c->sc,c->sc,c->sc));
  legs4(root,QL(1,10),QL(33,100),QL(22,100),-QL(22,100),QL(33,100),QL(8,100),c->walk,moving?QL(6,10):0,TX_FLAT,f);
  part3(root,0,QL(46,100),0,QL(26,100),QL(26,100),QL(62,100),TX_FLAT,f);
  const M34 head=mMul(root,mC(2,mT(0,QL(6,10),QL(36,100)),mRX(moving?0:-QL(15,100))));part3(head,0,QL(3,100),QL(2,100),QL(22,100),QL(22,100),QL(22,100),TX_FLAT,f);part3(head,0,-QL(2,100),QL(17,100),QL(12,100),QL(1,10),QL(14,100),TX_FLAT,f);
  part3(head,0,0,QL(25,100),QL(5,100),QL(4,100),QL(3,100),TX_FLAT,NOSE);for(int s=-1;s<=1;s+=2)part3(head,s*QL(12,100),QL(6,100),-QL(2,100),QL(4,100),QL(15,100),QL(8,100),TX_FLAT,dk);
  const M34 tail=mMul(root,mC(3,mT(0,QL(55,100),-QL(3,10)),mRY(QM(qsin(peaceT*(c->wag>0||c->follow>0?20:4)+c->ph),QL(6,10))),mRX(-QL(7,10))));part3(tail,0,QL(12,100),0,QL(5,100),QL(25,100),QL(5,100),TX_FLAT,f);
}
static void drawWalkCat(const Critter*c){
  static const q32 FUR[4][3]={{QL(95,100),QL(6,10),QL(25,100)},{QL(45,100),QL(45,100),QL(48,100)},{QL(12,100),QL(1,10),QL(1,10)},{QL(95,100),QL(94,100),QL(9,10)}};const q32*f=FUR[c->col&3];
  const int moving=hyp2(c->tx-c->x,c->tz-c->z)>QL(15,100);const M34 root=mC(3,mT(c->x,c->y,c->z),mRY(c->yaw),mS(c->sc,c->sc,c->sc));
  legs4(root,QL(6,100),QL(16,100),QL(13,100),-QL(13,100),QL(16,100),QL(5,100),c->walk,moving?QL(6,10):0,TX_FLAT,f);
  part3(root,0,QL(23,100),0,QL(17,100),QL(17,100),QL(38,100),TX_FLAT,f);const M34 hd=mMul(root,mT(0,QL(33,100),QL(22,100)));part3(hd,0,0,0,QL(16,100),QL(14,100),QL(13,100),TX_FLAT,f);
  part3(hd,-QL(5,100),QL(9,100),0,QL(4,100),QL(6,100),QL(3,100),TX_FLAT,f);part3(hd,QL(5,100),QL(9,100),0,QL(4,100),QL(6,100),QL(3,100),TX_FLAT,f);
  const M34 tl=mMul(root,mC(2,mT(0,QL(28,100),-QL(18,100)),mRX(-QL(9,10)+QM(qsin(peaceT*2+c->ph),QL(2,10)))));part3(tl,0,QL(17,100),0,QL(4,100),QL(34,100),QL(4,100),TX_FLAT,f);
}
static void drawBird(const Critter*c){
  static const q32 BODY[5][3]={{QL(98,100),QL(84,100),QL(12,100)},{QL(5,10),QL(38,100),QL(26,100)},{QL(25,100),QL(5,10),QL(86,100)},{QI(1),QL(72,100),QL(8,100)},{QL(56,100),QL(46,100),QL(36,100)}},
    WING[5][3]={{QL(12,100),QL(12,100),QL(12,100)},{QL(42,100),QL(32,100),QL(22,100)},{QL(2,10),QL(32,100),QL(6,10)},{QL(1,10),QL(1,10),QL(1,10)},{QL(42,100),QL(34,100),QL(26,100)}},
    BREAST[5][3]={{QL(98,100),QL(88,100),QL(3,10)},{QL(95,100),QL(42,100),QL(12,100)},{QL(98,100),QL(88,100),QL(25,100)},{QI(1),QL(76,100),QL(12,100)},{QL(76,100),QL(7,10),QL(6,10)}},BEAK[3]={QL(95,100),QL(6,10),QL(2,10)};
  const int k=c->col%5;const M34 root=mC(2,mT(c->x,c->y,c->z),mRY(c->yaw));
  drawMeshO(&M_ICO,mMul(root,mC(2,mT(0,QL(6,100),0),mS(QL(45,1000),QL(42,1000),QL(7,100)))),DO(.tint=BODY[k]));
  drawMeshO(&M_OCTA,mMul(root,mC(2,mT(0,QL(5,100),QL(3,100)),mS(QL(38,1000),QL(35,1000),QL(4,100)))),DO(.tint=BREAST[k]));
  const M34 hd=mMul(root,mC(2,mT(0,QL(1,10),QL(55,1000)),mRX(QM(c->head,QL(8,10)))));drawMeshO(&M_ICO,mMul(hd,mS(QL(3,100),QL(3,100),QL(3,100))),DO(.tint=BODY[k]));
  drawMeshO(&M_OCTA,mMul(hd,mC(2,mT(0,-QL(5,1000),QL(35,1000)),mS(QL(1,100),QL(1,100),QL(2,100)))),DO(.tint=BEAK));
  part3(root,0,QL(7,100),-QL(8,100),QL(2,100),QL(1,100),QL(6,100),TX_FLAT,WING[k]);
  const q32 fl=c->st?QL(25,100)+QM(qsin(c->walk),QL(9,10)):QL(5,100);
  for(int s=-1;s<=1;s+=2){const M34 w=mMul(root,mC(2,mT(s*QL(3,100),QL(75,1000),-QL(5,1000)),mRZ(s*fl)));part3(w,s*QL(45,1000),0,0,QL(9,100),QL(8,1000),QL(55,1000),TX_FLAT,WING[k]);}
}
static void drawHorse(const Critter*c){
  static const q32 COAT[4][3]={{QL(5,10),QL(3,10),QL(16,100)},{QL(16,100),QL(13,100),QL(12,100)},{QL(88,100),QL(86,100),QL(82,100)},{QL(62,100),QL(55,100),QL(48,100)}},MANE[4][3]={{QL(18,100),QL(1,10),QL(6,100)},{QL(8,100),QL(7,100),QL(7,100)},{QL(7,10),QL(68,100),QL(64,100)},{QL(25,100),QL(22,100),QL(2,10)}},HOOF[3]={QL(12,100),QL(1,10),QL(9,100)};
  const q32*f=COAT[c->col&3],*m=MANE[c->col&3];const int moving=hyp2(c->tx-c->x,c->tz-c->z)>QL(15,100);const q32 mv=QI(c->head<QL(5,10)?1:0);
  const M34 root=mC(3,mT(c->x,c->y,c->z),mRY(c->yaw),mS(c->sc,c->sc,c->sc));
  legs4(root,QL(17,100),QI(1),QL(55,100),-QL(55,100),QI(1),QL(12,100),c->walk,QM((moving?QL(5,10):0),mv)+(moving?QL(2,10):0),TX_FLAT,f);
  for(int k=0;k<4;k++)part3(root,(k&1)?QL(17,100):-QL(17,100),QL(4,100),k<2?QL(55,100):-QL(55,100),QL(13,100),QL(8,100),QL(13,100),TX_FLAT,HOOF);
  part3(root,0,QL(125,100),0,QL(5,10),QL(55,100),QL(145,100),TX_FLAT,f);
  const M34 tail=mMul(root,mC(2,mT(0,QL(14,10),-QL(72,100)),mRX(QL(35,100)+QM(qsin(peaceT*2+c->ph),QL(15,100)))));part3(tail,0,-QL(35,100),-QL(5,100),QL(1,10),QL(75,100),QL(1,10),TX_FLAT,m);
  const M34 neck=mMul(root,mC(2,mT(0,QL(138,100),QL(62,100)),mRX(-QL(55,100)+QM(c->head,QL(135,100)))));part3(neck,0,QL(38,100),QL(5,100),QL(26,100),QL(8,10),QL(32,100),TX_FLAT,f);part3(neck,0,QL(42,100),-QL(13,100),QL(8,100),QL(82,100),QL(1,10),TX_FLAT,m);
  const M34 head=mMul(neck,mC(2,mT(0,QL(78,100),QL(12,100)),mRX(QL(125,100))));part3(head,0,0,QL(22,100),QL(22,100),QL(24,100),QL(58,100),TX_FLAT,f);
  for(int s=-1;s<=1;s+=2)part3(head,s*QL(7,100),QL(15,100),-QL(2,100),QL(5,100),QL(14,100),QL(5,100),TX_FLAT,f);
  if(pRide>=0&&&crit[pRide]==c){static const q32 SAD[3]={QL(35,100),QL(18,100),QL(8,100)};part3(root,0,QL(155,100),QL(5,100),QL(54,100),QL(8,100),QL(6,10),TX_FLAT,SAD);}
}
static void drawGoat(const Critter*c){
  static const q32 COAT[3][3]={{QL(95,100),QL(94,100),QL(9,10)},{QL(55,100),QL(38,100),QL(24,100)},{QL(2,10),QL(18,100),QL(17,100)}},HN[3]={QL(55,100),QL(5,10),QL(42,100)};
  const q32*f=COAT[c->col%3];const q32 mv=QI(c->head<QL(5,10)?1:0);
  const M34 root=mC(3,mT(c->x,c->y,c->z),mRY(c->yaw),mS(c->sc,c->sc,c->sc));
  legs4(root,QL(12,100),QL(5,10),QL(25,100),-QL(25,100),QL(5,10),QL(7,100),c->walk,QM(QL(5,10),mv),TX_FLAT,f);
  part3(root,0,QL(68,100),0,QL(32,100),QL(34,100),QL(72,100),TX_FLAT,f);
  const M34 tl=mMul(root,mC(2,mT(0,QL(84,100),-QL(36,100)),mRX(-QL(8,10))));part3(tl,0,QL(6,100),0,QL(6,100),QL(14,100),QL(5,100),TX_FLAT,f);
  const M34 head=mMul(root,mC(2,mT(0,QL(88,100),QL(38,100)),mRX(-QL(3,10)+QM(c->head,QL(11,10)))));part3(head,0,QL(8,100),QL(12,100),QL(18,100),QL(2,10),QL(32,100),TX_FLAT,f);part3(head,0,-QL(8,100),QL(2,10),QL(5,100),QL(14,100),QL(5,100),TX_FLAT,f);
  for(int s=-1;s<=1;s+=2){const M34 h=mMul(head,mC(3,mT(s*QL(6,100),QL(18,100),QL(2,100)),mRZ(s*QL(2,10)),mRX(-QL(9,10))));part3(h,0,QL(1,10),0,QL(4,100),QL(22,100),QL(4,100),TX_FLAT,HN);part3(head,s*QL(12,100),QL(1,10),QL(5,100),QL(12,100),QL(4,100),QL(6,100),TX_FLAT,f);}
}
static void drawHare(const Critter*c){
  static const q32 FUR[2][3]={{QL(6,10),QL(48,100),QL(34,100)},{QL(7,10),QL(62,100),QL(52,100)}},TL[3]={QL(95,100),QL(95,100),QL(92,100)};const q32*f=FUR[c->col&1];
  const int moving=hyp2(c->tx-c->x,c->tz-c->z)>QL(15,100);const q32 hop=moving?QM(qabs(qsin(QM(c->walk,QL(8,10)))),QL(22,100)):0;
  const M34 root=mC(3,mT(c->x,c->y+hop,c->z),mRY(c->yaw),mS(c->sc,c->sc,c->sc));
  drawMeshO(&M_ICO,mMul(root,mC(2,mT(0,QL(16,100),0),mS(QL(12,100),QL(12,100),QL(2,10)))),DO(.tint=f));drawMeshO(&M_ICO,mMul(root,mC(2,mT(0,QL(25,100),QL(17,100)),mS(QL(8,100),QL(8,100),QL(1,10)))),DO(.tint=f));
  for(int s=-1;s<=1;s+=2){const M34 e=mMul(root,mC(3,mT(s*QL(35,1000),QL(3,10),QL(14,100)),mRZ(s*QL(15,100)),mRX(moving?-QL(6,10):-QL(15,100))));part3(e,0,QL(1,10),0,QL(3,100),QL(2,10),QL(5,100),TX_FLAT,f);}
  drawMeshO(&M_ICO,mMul(root,mC(2,mT(0,QL(17,100),-QL(2,10)),mS(QL(5,100),QL(5,100),QL(5,100)))),DO(.tint=TL));
  part3(root,0,QL(5,100),-QL(5,100),QL(18,100),QL(8,100),QL(22,100),TX_FLAT,f);
}
static void drawCritters(void){
  static const int FURMM[SP_COUNT]={90,20,45,45,30,25,22,10,18,30,22};   /* fur length in mm at full size */
  for(int i=0;i<nCrit;i++){const Critter*c=&crit[i];const q32 d=hyp2(c->x-CX,c->z-CZ);lushFurLen(QT(QM(QI(FURMM[c->sp]),c->sc)));lShade=lcAt(c->x,c->z);
    switch(c->sp){
      case SP_MAMMOTH:if(d<QI(80)){setWire(QI(220),QI(170),QI(110));drawMammoth(c);}break;
      case SP_COW:if(d<QI(60)){setWire(QI(255),QI(255),QI(255));drawCow(c);}break;
      case SP_SHEEP:if(d<QI(55)){setWire(QI(240),QI(240),QI(220));drawSheep(c);}break;
      case SP_LLAMA:if(d<QI(55)){setWire(QI(255),QI(220),QI(170));drawLlama(c);}break;
      case SP_EMU:if(d<QI(55)){setWire(QI(170),QI(190),QI(220));drawEmu(c);}break;
      case SP_DOG:if(d<QI(45)){setWire(QI(255),QI(200),QI(120));drawDog(c);}break;
      case SP_CAT:if(d<QI(35)){setWire(QI(255),QI(200),QI(120));drawWalkCat(c);}break;
      case SP_HORSE:if(d<QI(65)){setWire(QI(240),QI(200),QI(150));drawHorse(c);}break;
      case SP_GOAT:if(d<QI(50)){setWire(QI(240),QI(240),QI(220));drawGoat(c);}break;
      case SP_HARE:if(d<QI(40)){setWire(QI(220),QI(200),QI(160));drawHare(c);}break;
      default:if(d<QI((c->st?45:28))){setWire(QI(255),QI(255),QI(120));drawBird(c);}break;}}
  lShade=256;
}
static void gWant(Gard*g){
  /* ask for something this plot or a neighbour grows */
  int cand[32],nc=0;for(int i=0;i<nPth&&nc<32;i++){const PThing*t=&pth[i];if((t->k==PK_TREE||t->k==PK_BUSH||t->k==PK_BED||t->k==PK_HIVE||t->k==PK_COOP)&&hyp2(t->x-g->x,t->z-g->z)<QI(45))cand[nc++]=t->k==PK_HIVE?IT_HONEY:t->k==PK_COOP?IT_EGG:t->it;}
  if(!nc){g->want=-1;return;}
  g->want=cand[QT(qfloor(frand()*nc))];const int big=ITM[g->want].sz>QL(2,10)||g->want==IT_HONEY;g->wantN=big?1+QT(qfloor(frand()*2)):g->want==IT_EGG?2+QT(qfloor(frand()*3)):3+QT(qfloor(frand()*5));
}
static void peaceUse(void){
  if(afUse())return;
  if(pRide>=0){critDismount();return;}
  if(pSit){pSit=0;PL.crouch=0;return;}
  if(mcIn||mcTgt>=0){mcUse();return;}
  if(pTgtB>=0){beachUse(pTgtB);return;}
  if(muTgt>=0){muUse(muTgt);return;}
  if(pTgtC>=0){critUse(pTgtC);return;}
  if(pTgtG>=0){Gard*g=&gard[pTgtG];g->st=3;g->t=0;g->talkYaw=qatan2(PL.x-g->x,PL.z-g->z);char b[160];
    if(!g->met){g->met=1;snprintf(b,sizeof b,"They call me \"%s\". %s",GNAME[g->name],GLINES[(int)QT(qfloor(frand()*NGL))]);pSay(g,b);if(g->want<0)gWant(g);return;}
    if(g->want>=0&&basket[g->want]>=g->wantN){basket[g->want]-=g->wantN;const int pts=60+g->wantN*15+QT((ITM[g->want].sz*200));score+=QI(pts);pGifts++;g->gifts++;
      snprintf(b,sizeof b,"Dyakuyu! That's %s sorted. Here, have some honey.",ITM[g->want].dish);pSay(g,b);basket[IT_HONEY]++;
      char t[96];snprintf(t,sizeof t,"GIFT FOR \"%s\" +%d \xc2\xb7 GOT A HONEY JAR",GNAME[g->name],pts);toast(t,0xff7dff8a,QL(26,10));sndCheckpoint();g->want=-1;return;}
    if(g->want<0)gWant(g);
    if(g->want>=0&&frand()<QL(6,10)){snprintf(b,sizeof b,"Bring me %d %s? I'm making %s.",g->wantN,g->wantN>1?ITM[g->want].many:ITM[g->want].one,ITM[g->want].dish);pSay(g,b);}
    else pSay(g,GLINES[QT(qfloor(frand()*NGL))]);
    return;}
  if(pTgt<0)return;
  PThing*t=&pth[pTgt];char b[96];
  switch(t->k){
    case PK_TREE:case PK_BUSH:case PK_BED:{const int s=ripeSlot(t);
      if(s>=0){t->gr[s]=0;basket[t->it]++;pHarv++;score+=QI(10);sndPluck();
        const q32*q=t->sp[s];const q32 x=t->x+q[0],y=t->y+q[1],z=t->z+q[2];
        for(int i=0;i<4;i++)addPart((Part){.k=0,.x=x,.y=y,.z=z,.vx=rnd(QI(-1),QI(1)),.vy=rnd(QL(5,10),QI(2)),.vz=rnd(QI(-1),QI(1)),.life=QL(5,10),.max=QL(5,10),.size=QL(3,100),.rot=rnd(0,TAU),.col={QL(3,10),QL(6,10),QL(2,10)},.hasCol=1});
        snprintf(b,sizeof b,"+1 %s  (%d)",ITM[t->it].one,basket[t->it]);toast(b,0xffffe08a,QL(12,10));}
      else if(pWater>0&&t->wet<=0){pWater--;t->wet=QI(40);score+=QI(5);sndPour();
        for(int i=0;i<10;i++)addPart((Part){.k=0,.x=t->x+QM(rnd(-t->r,t->r),QL(6,10)),.y=t->y+QL(12,10),.z=t->z+QM(rnd(-t->r,t->r),QL(6,10)),.vx=rnd(-QL(3,10),QL(3,10)),.vy=rnd(QI(-1),0),.vz=rnd(-QL(3,10),QL(3,10)),.life=QL(6,10),.max=QL(6,10),.size=QL(4,100),.col={QL(4,10),QL(65,100),QI(1)},.hasCol=1});
        toast("WATERED \xc2\xb7 IT GROWS FASTER NOW",0xff9fd8ff,QL(16,10));}
      break;}
    case PK_HIVE:if(t->cd<=0){basket[IT_HONEY]++;pHarv++;score+=QI(20);t->cd=QI(45);sndNoise(0,QL(9,10),FT_BP,QI(240),QI(6),QL(12,100),0,QI(260));
        if(frand()<QL(3,10)){PL.hurt=mind(QI(1),PL.hurt+QL(35,100));shake+=QL(25,100);toast("+1 HONEY JAR \xc2\xb7 A BEE GOT YOU. WORTH IT.",0xffffc040,QI(2));}else toast("+1 HONEY JAR",0xffffc040,QL(14,10));}break;
    case PK_COOP:if(t->aux>=QI(1)){const int n=(int)QT(t->aux);basket[IT_EGG]+=n;pHarv+=n;score+=QI(8*n);t->aux=0;snprintf(b,sizeof b,"+%d EGG%s",n,n>1?"S":"");toast(b,0xfff4ecd2,QL(14,10));sndPluck();}break;
    case PK_WELL:if(pWater<8){pWater=8;sndNoise(0,QL(5,10),FT_BP,QI(600),QI(1),QL(1,10),0,QI(1400));sndPour();toast("WATERING CAN FULL \xc2\xb7 8 WATERINGS",0xff9fd8ff,QL(18,10));}
      else{PL.hp=mind(QI(100),PL.hp+QI(10));PL.stam=QI(100);sndPour();toast("COLD WELL WATER",0xff9fd8ff,QL(14,10));}break;
    case PK_TABLE:if(t->cd<=0){PL.hp=mind(QI(100),PL.hp+QI(25));PL.stam=QI(100);t->cd=QI(20);score+=QI(5);sndPour();toast("A GLASS OF TEA FROM THE SAMOVAR",0xffffd27a,QL(18,10));}break;
    case PK_BENCH:case PK_SWING:pSit=1+(t->k==PK_SWING);PL.crouch=1;PL.vx=PL.vz=0;PL.x=t->x;PL.z=t->z;PL.yaw=t->aux+M_PI;swingT=0;
      toast(t->k==PK_SWING?"YOU SWING A LITTLE. BIRDS. WIND. NOTHING ELSE.":"YOU SIT A WHILE. IT IS QUIET.",0xffe8e4d2,QL(24,10));break;
    case PK_CAT:t->aux=QL(25,10);score+=QI(5);sndNoise(0,QL(14,10),FT_LP,QI(110),QI(3),QL(22,100),0,0);
      for(int i=0;i<4;i++)addPart((Part){.k=3,.x=t->x+rnd(-QL(2,10),QL(2,10)),.y=t->y+QL(4,10),.z=t->z+rnd(-QL(2,10),QL(2,10)),.vx=rnd(-QL(3,10),QL(3,10)),.vy=rnd(QL(6,10),QL(12,10)),.vz=rnd(-QL(3,10),QL(3,10)),.life=QL(9,10),.max=QL(9,10),.size=QL(4,100)});
      toast(t->it==0?"THE CAT PURRS":t->it==1?"THE CAT ALLOWS IT":"THE CAT HEADBUTTS YOUR HAND",0xffffd27a,QL(14,10));break;
  }
}
static int peaceCanRepeat(void){if(pTgt<0||pTgtG>=0)return 0;const PThing*t=&pth[pTgt];return (t->k==PK_TREE||t->k==PK_BUSH||t->k==PK_BED)&&ripeCount(t)>0;}
static void peaceEat(void){
  int best=-1;for(int i=0;i<IT_COUNT;i++)if(basket[i]>0&&i!=IT_HONEY&&ITM[i].food>0&&(best<0||ITM[i].food<ITM[best].food))best=i;
  if(best<0&&basket[IT_HONEY]>0)best=IT_HONEY;
  if(best<0){toast("THE BASKET IS EMPTY",0xffb9b39a,QL(12,10));return;}
  basket[best]--;PL.hp=mind(QI(100),PL.hp+QI(ITM[best].food*2));PL.stam=mind(QI(100),PL.stam+QI(ITM[best].food*4));sndNoise(0,QL(12,100),FT_BP,QI(1300),QL(15,10),QL(12,100),0,0);sndNoise(QL(16,100),QL(1,10),FT_BP,QI(1100),QL(15,10),QL(1,10),0,0);
  char b[64];if(best==IT_MILK)snprintf(b,sizeof b,"DRANK A JUG OF MILK");else snprintf(b,sizeof b,best==IT_HONEY?"A SPOON OF HONEY":"ATE %s %s",best==IT_EGG?"AN":"A",ITM[best].one);toast(b,0xffffe08a,QL(14,10));
}
static void peaceTarget(void){
  pTgt=-1;pTgtG=-1;pTgtC=-1;pTgtB=-1;mcTgt=-1;pPrompt[0]=0;if(!PL.alive)return;
  if(pRide>=0){snprintf(pPrompt,sizeof pPrompt,"*F* get off \xc2\xb7 W/S walk \xc2\xb7 A/D turn");return;}
  if(afTarget())return;
  q32 best=QHUGE;const q32 fx=qsin(PL.yaw),fz=qcos(PL.yaw);
  for(int i=0;i<nPth;i++){const PThing*t=&pth[i];const q32 dx=t->x-PL.x,dz=t->z-PL.z,d=hyp2(dx,dz),e=d-t->r;if(e>QL(17,10)||qabs(t->y-PL.y)>QL(25,10))continue;
    const q32 al=d>QL(1,100)?QD((QM(dx,fx)+QM(dz,fz)),d):QI(1);if(al<QL(2,10)&&e>QL(4,10))continue;const q32 sc=e+QM((QI(1)-al),QL(12,10));if(sc<best){best=sc;pTgt=i;}}
  for(int i=0;i<nGard;i++){const Gard*g=&gard[i];const q32 dx=g->x-PL.x,dz=g->z-PL.z,d=hyp2(dx,dz);if(d>QL(24,10))continue;const q32 al=d>QL(1,100)?QD((QM(dx,fx)+QM(dz,fz)),d):QI(1);if(al<QL(3,10))continue;
    const q32 sc=d-QL(6,10)+QM((QI(1)-al),QL(12,10));if(sc<best){best=sc;pTgtG=i;pTgt=-1;}}
  for(int i=0;i<nCrit;i++){const Critter*c=&crit[i];if(c->sp==SP_BIRD)continue;const q32 dx=c->x-PL.x,dz=c->z-PL.z,d=hyp2(dx,dz),e=d-QM(SPD[c->sp].rad,c->sc);if(e>QL(15,10))continue;
    const q32 al=d>QL(1,100)?QD((QM(dx,fx)+QM(dz,fz)),d):QI(1);if(al<QL(3,10)&&e>QL(3,10))continue;const q32 sc=e+QM((QI(1)-al),QL(12,10));if(sc<best){best=sc;pTgtC=i;pTgt=-1;pTgtG=-1;}}
  if(pSit){snprintf(pPrompt,sizeof pPrompt,"*F* stand up");return;}
  if(mcTarget(best)){pTgt=-1;pTgtG=-1;pTgtC=-1;pTgtB=-1;return;}
  if(beachTarget(best)){pTgt=-1;pTgtG=-1;pTgtC=-1;return;}
  if(muTarget(best)){pTgt=-1;pTgtG=-1;pTgtC=-1;return;}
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
    case PK_HIVE:if(t->cd<=0)snprintf(pPrompt,sizeof pPrompt,"*F* take honey (bees!)");else snprintf(pPrompt,sizeof pPrompt,"the bees are busy \xc2\xb7 %ds",(int)QT(qceil(t->cd)));break;
    case PK_COOP:if(t->aux>=QI(1))snprintf(pPrompt,sizeof pPrompt,"*F* collect %d egg%s",(int)QT(t->aux),t->aux>=QI(2)?"s":"");else snprintf(pPrompt,sizeof pPrompt,"no eggs yet");break;
    case PK_WELL:snprintf(pPrompt,sizeof pPrompt,pWater<8?"*F* fill the watering can":"*F* drink");break;
    case PK_TABLE:if(t->cd<=0)snprintf(pPrompt,sizeof pPrompt,"*F* tea from the samovar");else snprintf(pPrompt,sizeof pPrompt,"the samovar is heating up");break;
    case PK_BENCH:snprintf(pPrompt,sizeof pPrompt,"*F* sit");break;
    case PK_SWING:snprintf(pPrompt,sizeof pPrompt,"*F* swing");break;
    case PK_CAT:snprintf(pPrompt,sizeof pPrompt,"*F* pet the cat");break;
  }
}
/* ---- the beach (PEACE): sand and surf past the north edge (z > WORLD), a beach party with DJ Kokos,
 *      the Coconut Funworld fort, dancers, a drum and bass soundtrack and a D&B race ---- */
#define BPLEV QL(13,10)     /* party pad: stage, dance floor, bonfire */
#define BFLEV QL(27,10)     /* fort pad */
#define BFX0 QI(121)
#define BFX1 QI(137)
#define BFZ0 QL(1955,10)
#define BFZ1 QL(2045,10)
static q32 bSS(q32 a,q32 b,q32 x){const q32 t=clampd(QD((x-a),(b-a)),0,QI(1));return QM(QM(t,t),(QI(3)-2*t));}
static q32 bPad(q32 x,q32 z,q32 x0,q32 x1,q32 z0,q32 z1){return QM(QM(QM(bSS(x0-QI(3),x0,x),(QI(1)-bSS(x1,x1+QI(3),x))),bSS(z0-QI(3),z0,z)),(QI(1)-bSS(z1,z1+QI(3),z)));}
/* sand height south of the map edge: the land's own edge, a low dune, then a gentle slope into the sea (shore near z 212) */
static q32 beachH(q32 x,q32 z){
  const q32 u=z-QI(WORLD),e=terrainH(clampd(x,0,QI(WORLD)-QL(1,1000)),QI(WORLD)-QL(1,1000));
  const q32 dune=QM(QM(QL(5,10),qsin(QM(clampd(u/6,0,QI(1)),M_PI))),(QL(65,100)+QM(QL(35,100),qsin(QM(x,QL(21,100))))+QM(QL(2,10),qsin(QM(x,QL(57,100))+QL(13,10)))));
  const q32 plane=QL(9,10)-QM(QL(75,1000),(u-QI(8)))+QM(QL(1,10),qsin(QM(x,QL(13,100))))+QM(QL(5,100),qsin(QM(x,QL(41,100))+QM(z,QL(2,10))));
  q32 h=lerp(e+dune,plane,bSS(QI(3),QI(16),u));
  h=lerp(h,BPLEV,bPad(x,z,QI(84),QI(108),QI(195),QI(204)));
  h=lerp(h,BFLEV,bPad(x,z,BFX0-QI(1),BFX1+QI(1),QI(195),QI(205)));
  return h<-QL(32,10)?-QL(32,10):h;
}
static q32 sandAt(q32 x,q32 z){return x<0||x>QI(WORLD)?-QL(32,10):beachH(x,z);}
static int beachBuilt=0,bRace=0,bDance=0,bSeen=0;   /* bRace: 1 countdown, 2 racing, 3 results */
static q32 bT=0,bBeat=0,bRaceT=0,bCount=0,bBest=0,bBarCd=0,bFireCd=0,bDanceN=0,bEndT=0;
static int64_t mT0=-1;static long mStep=0;
static Mesh M_BSKIRT,M_BLEI;
static void skiMeshes(void);static void buildIslands(void);static void seaLifeBuild(void);
typedef struct{q32 x,y,z,yaw,ph,lineT;int style,skin,hair,flw,name;char line[100];}Dancer;
#define BMAXD 16
static Dancer dnc[BMAXD];static int nDnc=0;
static const char*DNAME[16]={"KOKOSKA","PALMA","MANGO","LAGUNA","HVYLIA","SONECHKO","PERLYNA","MALYNKA","ZORIA","CHAIKA","KORAL","LILIA","IRIS","BRIZ","VISHNIA","DJ KOKOS"};
static const char*DLINES[]={"Welcome to Coconut Funworld!","174 BPM. Keep up, soldier!","The bass is louder than the drones ever were.",
  "Talk to DJ Kokos and race the jet skis!","Peace tastes like coconut.","Sand in my shoes, bass in my bones.","High five! Now dance!",
  "The sea came back. So did we.","Grab a cocktail at the fort bar!","Last summer we hid. This summer we dance.","Shake the palms, the coconuts are ripe!"};
#define NDL ((int)(sizeof DLINES/sizeof DLINES[0]))
static void dSay(Dancer*d,const char*s){snprintf(d->line,sizeof d->line,"%s",s);d->lineT=QI(4);}
enum{BS_DJ,BS_BAR,BS_FIRE,BS_FLOOR,BS_DANCE,BS_DANCER=16,BS_SL=40};

/* ---- building ---- */
static void bAdd(MB*mb){addStaticTo(mb,I3,&PSTv,&nPST,&capPST);}
static void bBoxCol(q32 x0,q32 z0,q32 x1,q32 z1,q32 top){addCol((Coll){.k=1,.pc=1,.x=(x0+x1)/2,.z=(z0+z1)/2,.hx=(x1-x0)/2,.hz=(z1-z0)/2,.c=QI(1),.s=0,.top=top});}
static void bMeshes(void){
  MB b;mbInit(&b,QI(32));
  for(int i=0;i<16;i++){const q32 a0=i*TAU/16,a1=(i+1)*TAU/16,rb=(i&1)?QL(25,100):QL(23,100),yb=(i&1)?-QL(42,100):-QL(38,100);const Col3 c=(i&1)?CL(QL(82,100),QL(7,10),QL(38,100)):CL(QL(46,100),QL(66,100),QL(26,100));
    mbQuadN(&b,V(QM(qsin(a0),QL(16,100)),0,QM(qcos(a0),QL(16,100))),V(QM(qsin(a1),QL(16,100)),0,QM(qcos(a1),QL(16,100))),V(QM(qsin(a1),rb),yb,QM(qcos(a1),rb)),V(QM(qsin(a0),rb),yb,QM(qcos(a0),rb)),TX_HAY,c,V(qsin((a0+a1)/2),QL(3,10),qcos((a0+a1)/2)),1);}
  mbCyl(&b,0,0,-QL(3,100),QL(4,100),QL(165,1000),QL(165,1000),10,TX_FLAT,CL(QI(1),QL(42,100),QL(7,10)),0);M_BSKIRT=mbMesh(&b);
  mbInit(&b,QI(32));static const q32 LC[4][3]={{QI(1),QL(4,10),QL(7,10)},{QI(1),QL(85,100),QL(2,10)},{QI(1),QI(1),QL(95,100)},{QI(1),QL(55,100),QL(2,10)}};
  for(int i=0;i<12;i++){const q32 a=i*TAU/12;const int st=b.n;mbOcta(&b,QL(45,1000),TX_FLAT,CL(LC[i&3][0],LC[i&3][1],LC[i&3][2]));mbXf(&b,st,mT(QM(qsin(a),QL(13,100)),QM(-QL(2,100),qcos(a)),QM(qcos(a),QL(12,100))));}
  M_BLEI=mbMesh(&b);mbFree(&b);
  skiMeshes();
}
static void bPalm(q32 x,q32 z,q32 lean,q32 lyaw){
  MB mb;mbInit(&mb,QI(32));const q32 h=rr(QL(52,10),QL(78,10)),g=beachH(x,z),sx=qsin(lyaw),sz=qcos(lyaw);
  for(int k=0;k<8;k++){const q32 t0=QD(QI(k),QI(8)),t1=QD(QI((k+1)),QI(8)),ax=QM(QM(QM(sx,lean),t0),t0),az=QM(QM(QM(sz,lean),t0),t0),bx=QM(QM(QM(sx,lean),t1),t1),bz=QM(QM(QM(sz,lean),t1),t1),ya=QM(h,t0),yb=QM(h,t1);
    const q32 dx=bx-ax,dz=bz-az,dy=yb-ya,len=hyp3(dx,dy,dz),tilt=qatan2(hyp2(dx,dz),dy);const int st=mb.n;
    mbCyl(&mb,0,0,-QL(5,100),len,QL(2,10)-QM(QL(6,100),t0),QL(2,10)-QM(QL(6,100),t1),6,TX_BARK,k&1?CL(QL(86,100),QL(76,100),QL(6,10)):CL(QL(74,100),QL(64,100),QL(5,10)),0);mbXf(&mb,st,mC(3,mT(ax,ya,az),mRY(qatan2(dx,dz)),mRX(tilt)));}
  const q32 tx=QM(sx,lean),tz=QM(sz,lean);
  for(int f=0;f<9;f++){const q32 a=f*TAU/9+rr(-QL(2,10),QL(2,10)),ca=qsin(a),cz=qcos(a),L=rr(QL(24,10),QL(32,10)),droop=rr(QL(6,10),QL(12,10));
    q32 px=tx,py=h,pz=tz;const Col3 c=cjit(QL(3,10),QL(6,10),QL(22,100),QL(12,100));
    for(int s=1;s<=5;s++){const q32 t=QD(QI(s),QI(5)),nx=tx+QM(QM(ca,L),t),nz=tz+QM(QM(cz,L),t),ny=h+QM(QL(5,10),t)-QM(QM(QM(droop,t),t),QL(16,10)),w=QM(QL(42,100),qsin(QM(t,M_PI)))+QL(8,100);
      const q32 qx=QM(cz,w),qz=QM(-ca,w);
      mbTri(&mb,V(px,py,pz),V(nx+qx,ny-QL(12,100),nz+qz),V(nx,ny,nz),TX_LEAF,c,0,1,NULL,NULL);
      mbTri(&mb,V(px,py,pz),V(nx,ny,nz),V(nx-qx,ny-QL(12,100),nz-qz),TX_LEAF,c,0,1,NULL,NULL);
      mbTri(&mb,V(px,py,pz),V(nx,ny,nz),V(px,py+QL(2,100),pz),TX_LEAF,c,3,1,NULL,NULL);
      px=nx;py=ny;pz=nz;}}
  {const int st=mb.n;mbIco(&mb,QL(3,10),TX_BARK,CL(QL(55,100),QL(42,100),QL(28,100)));mbXf(&mb,st,mT(tx,h-QL(1,10),tz));}
  addStaticTo(&mb,mT(x,g-QL(1,10),z),&PSTv,&nPST,&capPST);pCirc(x,z,QL(25,100),h);
  PThing*t=pThing(PK_TREE,IT_COCONUT,x,z,QL(9,10));if(!t)return;t->y=g-QL(1,10);
  for(int i=0;i<6;i++){const q32 a=i*TAU/6+rr(-QL(3,10),QL(3,10));pSlot(t,tx+QM(qsin(a),QL(33,100)),h-QL(32,100)-rr(0,QL(12,100)),tz+QM(qcos(a),QL(33,100)));}
}
static void bUmbrella(q32 x,q32 z){
  MB mb;mbInit(&mb,QI(32));static const q32 UC[5][3]={{QL(95,100),QL(25,100),QL(35,100)},{QL(2,10),QL(6,10),QL(95,100)},{QI(1),QL(8,10),QL(15,100)},{QL(3,10),QL(8,10),QL(5,10)},{QI(1),QL(5,10),QL(75,100)}};
  const q32*c1=UC[QT(qfloor(RNG()*5))];const q32 tl=rr(-QL(15,100),QL(15,100)),g=beachH(x,z);
  {const int st=mb.n;mbCyl(&mb,0,0,-QL(4,10),QL(24,10),QL(35,1000),QL(35,1000),5,TX_FLAT,CL(QL(95,100),QL(95,100),QL(92,100)),0);
    for(int i=0;i<10;i++){const q32 a0=i*TAU/10,a1=(i+1)*TAU/10;const Col3 c=(i&1)?CL(QL(98,100),QL(98,100),QL(95,100)):CL(c1[0],c1[1],c1[2]);
      mbTri(&mb,V(0,QL(255,100),0),V(QM(qsin(a0),QL(15,10)),QL(205,100),QM(qcos(a0),QL(15,10))),V(QM(qsin(a1),QL(15,10)),QL(205,100),QM(qcos(a1),QL(15,10))),TX_FLAT,c,2,1,NULL,NULL);}
    mbXf(&mb,st,mRX(tl));}
  for(int k=-1;k<=1;k+=2){const q32 lx=k*QL(9,10);const Col3 cu=CL(QM(c1[0],QL(9,10)),QM(c1[1],QL(9,10)),QM(c1[2],QL(9,10)));
    mbBox(&mb,lx-QL(32,100),QL(18,100),-QL(9,10),lx+QL(32,100),QL(3,10),QL(6,10),TX_PLANK,CL(QL(9,10),QL(86,100),QL(8,10)),NULL);
    {const int st=mb.n;mbBox(&mb,lx-QL(32,100),0,-QL(2,100),lx+QL(32,100),QL(7,10),QL(1,10),TX_PLANK,CL(QL(9,10),QL(86,100),QL(8,10)),NULL);mbXf(&mb,st,mC(2,mT(0,QL(25,100),QL(6,10)),mRX(-QL(5,10))));}
    mbBox(&mb,lx-QL(28,100),QL(3,10),-QL(85,100),lx+QL(28,100),QL(36,100),QL(55,100),TX_FLAT,cu,NULL);}
  if(RNG()<QL(6,10)){const q32 tx=rr(-QL(5,10),QL(5,10));mbBox(&mb,tx+QL(14,10),QL(1,100),-QL(9,10),tx+QL(22,10),QL(3,100),QL(9,10),TX_FLAT,RNG()<QL(5,10)?CL(QL(2,10),QL(75,100),QL(85,100)):CL(QI(1),QL(55,100),QL(3,10)),NULL);}
  addStaticTo(&mb,mC(2,mT(x,g,z),mRY(rr(-QL(4,10),QL(4,10)))),&PSTv,&nPST,&capPST);
  pCirc(x,z,QL(12,100),QL(24,10));
}
static void bSurfboard(q32 x,q32 z){
  MB mb;mbInit(&mb,QI(32));const Col3 c=RNG()<QL(5,10)?CL(QI(1),QL(45,100),QL(2,10)):CL(QL(3,10),QL(85,100),QL(95,100));
  mbBox(&mb,-QL(26,100),0,-QL(4,100),QL(26,100),QI(2),QL(4,100),TX_FLAT,c,NULL);mbBox(&mb,-QL(8,100),QL(1,10),-QL(5,100),QL(8,100),QL(19,10),QL(5,100),TX_FLAT,CL(QL(98,100),QL(98,100),QL(95,100)),NULL);
  {const int st=mb.n;mbOcta(&mb,QL(27,100),TX_FLAT,c);mbXf(&mb,st,mC(2,mT(0,QI(2),0),mS(QI(1),QL(9,10),QL(15,100))));}
  addStaticTo(&mb,mC(3,mT(x,beachH(x,z)-QL(4,10),z),mRY(rr(0,TAU)),mRZ(rr(-QL(15,100),QL(15,100)))),&PSTv,&nPST,&capPST);pCirc(x,z,QL(2,10),QL(18,10));
}
static void bTorch(MB*mb,q32 x,q32 z,q32 y){mbCyl(mb,x,z,y-QL(4,10),y+QL(19,10),QL(5,100),QL(45,1000),5,TX_BARK,CL(QL(85,100),QL(75,100),QL(55,100)),0);mbCyl(mb,x,z,y+QL(175,100),y+QL(205,100),QL(9,100),QL(12,100),6,TX_HAY,W1,1);}
static void bStage(void){
  const q32 L=BPLEV;const Col3 dk=CL(QL(16,100),QL(16,100),QL(18,100)),sil=CL(QL(78,100),QL(8,10),QL(84,100)),pk=CL(QI(1),QL(35,100),QL(7,10)),bm=CL(QL(86,100),QL(8,10),QL(55,100));
  MB mb;mbInit(&mb,QI(32));
  mbBox(&mb,QI(91),L-QI(1),QL(1932,10),QI(101),L+QL(9,10),QL(1966,10),TX_PLANK,CL(QL(5,10),QL(42,100),QL(36,100)),"b");mbBox(&mb,QL(911,10),L-QL(3,10),QL(1966,10),QL(1009,10),L+QL(88,100),QL(19664,100),TX_FLAT,dk,NULL);
  mbBox(&mb,QL(942,10),L+QL(9,10),QL(1947,10),QL(978,10),L+QL(19,10),QL(1956,10),TX_FLAT,dk,"b");mbBox(&mb,QL(942,10),L+QI(1),QL(1956,10),QL(978,10),L+QL(18,10),QL(19564,100),TX_FLAT,pk,NULL);
  for(int s=-1;s<=1;s+=2){mbCyl(&mb,QI(96)+s*QL(11,10),QL(1951,10),L+QL(19,10),L+QL(195,100),QL(3,10),QL(3,10),10,TX_FLAT,CL(QL(1,10),QL(1,10),QL(1,10)),1);}
  mbBox(&mb,QL(956,10),L+QL(19,10),QL(19485,100),QL(964,10),L+QL(198,100),QL(1954,10),TX_FLAT,CL(QL(3,10),QL(3,10),QL(34,100)),NULL);
  /* truss frame */
  for(int sx=-1;sx<=1;sx+=2)for(int sz=0;sz<2;sz++){const q32 px=QI(96)+sx*QL(47,10),pz=sz?QL(1963,10):QL(1935,10);mbBox(&mb,px-QL(15,100),L-QL(5,10),pz-QL(15,100),px+QL(15,100),L+QL(55,10),pz+QL(15,100),TX_FLAT,sil,NULL);}
  mbBox(&mb,QL(9115,100),L+QL(52,10),QL(19615,100),QL(10085,100),L+QL(55,10),QL(19645,100),TX_FLAT,sil,NULL);mbBox(&mb,QL(9115,100),L+QL(52,10),QL(19335,100),QL(10085,100),L+QL(55,10),QL(19365,100),TX_FLAT,sil,NULL);
  for(int sx=-1;sx<=1;sx+=2)mbBox(&mb,QI(96)+sx*QL(47,10)-QL(15,100),L+QL(52,10),QL(1935,10),QI(96)+sx*QL(47,10)+QL(15,100),L+QL(55,10),QL(1963,10),TX_FLAT,sil,NULL);
  /* banner over the stage */
  mbBox(&mb,QL(925,10),L+QL(43,10),QL(1962,10),QL(995,10),L+QL(515,100),QL(19626,100),TX_FLAT,pk,NULL);
  /* speaker stacks */
  for(int s=-1;s<=1;s+=2){const q32 cx=QI(96)+s*QL(68,10);mbBox(&mb,cx-QL(8,10),L-QL(3,10),QL(1946,10),cx+QL(8,10),L+QI(3),QI(196),TX_FLAT,dk,"b");
    for(int k=0;k<3;k++){const q32 y=L+QL(55,100)+k*QL(95,100);const int st=mb.n;mbCyl(&mb,0,0,0,QL(6,100),k==0?QL(55,100):QL(32,100),k==0?QL(45,100):QL(25,100),10,TX_FLAT,CL(QL(32,100),QL(32,100),QL(36,100)),1);mbXf(&mb,st,mC(2,mT(cx,y,QI(196)),mRX(M_PI/2)));}}
  /* dance floor deck */
  mbBox(&mb,QL(918,10),L-QL(6,10),QI(197),QL(1002,10),L+QL(22,100),QL(2032,10),TX_PLANK,CL(QL(36,100),QL(34,100),QL(38,100)),"b");
  addStaticTo(&mb,I3,&PSTv,&nPST,&capPST);
  bBoxCol(QI(91),QL(1932,10),QI(101),QL(1966,10),L+QL(9,10));bBoxCol(QL(918,10),QI(197),QL(1002,10),QL(2032,10),L+QL(22,100));
  for(int s=-1;s<=1;s+=2){bBoxCol(QI(96)+s*QL(68,10)-QL(8,10),QL(1946,10),QI(96)+s*QL(68,10)+QL(8,10),QI(196),L+QI(3));}
  /* bonfire with log benches, torches and string-light poles */
  mbInit(&mb,QI(32));
  for(int i=0;i<10;i++){const q32 a=i*TAU/10;const int st=mb.n;mbIco(&mb,QL(22,100),TX_CONC,CL(QL(6,10),QL(58,100),QL(55,100)));mbXf(&mb,st,mT(QI(86)+QM(qsin(a),QL(9,10)),L+QL(5,100),QL(2015,10)+QM(qcos(a),QL(9,10))));}
  for(int i=0;i<4;i++){const int st=mb.n;mbCyl(&mb,0,0,-QL(6,10),QL(6,10),QL(9,100),QL(9,100),5,TX_BARK,W1,1);mbXf(&mb,st,mC(4,mT(QI(86),L+QL(3,10),QL(2015,10)),mRY(i*M_PI/4),mRX(M_PI/2-QL(6,10)),mT(0,0,0)));}
  for(int i=0;i<3;i++){const q32 a=QL(9,10)+i*QL(15,10);const int st=mb.n;mbCyl(&mb,0,0,QI(-1),QI(1),QL(22,100),QL(22,100),7,TX_BARK,bm,1);mbXf(&mb,st,mC(3,mT(QI(86)+QM(qsin(a),QL(26,10)),L+QL(2,10),QL(2015,10)+QM(qcos(a),QL(26,10))),mRY(a+M_PI/2),mRX(M_PI/2)));
    addCol((Coll){.k=1,.pc=1,.x=QI(86)+QM(qsin(a),QL(26,10)),.z=QL(2015,10)+QM(qcos(a),QL(26,10)),.hx=QI(1),.hz=QL(22,100),.c=qcos(a+M_PI/2),.s=qsin(a+M_PI/2),.top=L+QL(42,100)});}
  static const q32 TP[6][2]={{QL(846,10),QL(1962,10)},{QL(846,10),QL(2046,10)},{QL(1074,10),QL(1962,10)},{QL(1074,10),QL(2046,10)},{QI(90),QI(206)},{QI(102),QI(206)}};
  for(int i=0;i<6;i++)bTorch(&mb,TP[i][0],TP[i][1],beachH(TP[i][0],TP[i][1]));
  static const q32 LP[5][2]={{QL(845,10),QI(198)},{QL(845,10),QL(2054,10)},{QI(96),QL(2064,10)},{QL(1075,10),QL(2054,10)},{QL(1075,10),QI(198)}};
  for(int i=0;i<5;i++){const q32 g=beachH(LP[i][0],LP[i][1]);mbCyl(&mb,LP[i][0],LP[i][1],g-QL(4,10),BPLEV+QL(36,10),QL(7,100),QL(6,100),5,TX_BARK,CL(QL(85,100),QL(78,100),QL(5,10)),0);pCirc(LP[i][0],LP[i][1],QL(1,10),QI(3));}
  addStaticTo(&mb,I3,&PSTv,&nPST,&capPST);
}
static void bFort(void){
  const q32 L=BFLEV;const Col3 lg=CL(QL(86,100),QL(74,100),QL(56,100)),pk=CL(QI(1),QL(38,100),QL(72,100)),tq=CL(QL(2,10),QL(82,100),QL(84,100));
  /* palisade, one static per side; the gate faces the party (west) */
  for(int side=0;side<4;side++){MB mb;mbInit(&mb,QI(32));const int alongX=side<2;const q32 a0=alongX?BFX0:BFZ0,a1=alongX?BFX1:BFZ1,fix=side==0?BFZ0:side==1?BFZ1:side==2?BFX0:BFX1;
    for(q32 p=a0;p<=a1+QL(1,100);p+=QL(44,100)){if(side==2&&p>QL(1984,10)&&p<QL(2016,10))continue;const q32 x=alongX?p:fix,z=alongX?fix:p,ht=rr(QI(3),QL(34,10));
      mbCyl(&mb,x,z,L-QL(6,10),L+ht,QL(21,100),QL(21,100),6,TX_BARK,cjit(lg.r,lg.g,lg.b,QL(8,100)),0);mbCyl(&mb,x,z,L+ht,L+ht+QL(45,100),QL(21,100),0,6,TX_BARK,lg,0);}
    {const q32 y=L+QL(22,10);if(alongX)mbBox(&mb,a0,y,fix-QL(3,10),a1,y+QL(16,100),fix-QL(22,100),TX_BARK,lg,NULL);else{mbBox(&mb,fix-QL(3,10),y,a0,fix-QL(22,100),y+QL(16,100),a1,TX_BARK,lg,NULL);}}
    bAdd(&mb);
    if(side==2){bBoxCol(BFX0-QL(25,100),BFZ0,BFX0+QL(25,100),QL(1984,10),L+QL(32,10));bBoxCol(BFX0-QL(25,100),QL(2016,10),BFX0+QL(25,100),BFZ1,L+QL(32,10));}
    else if(alongX){bBoxCol(BFX0,fix-QL(25,100),BFX1,fix+QL(25,100),L+QL(32,10));}else{bBoxCol(fix-QL(25,100),BFZ0,fix+QL(25,100),BFZ1,L+QL(32,10));}}
  MB mb;mbInit(&mb,QI(32));
  /* corner towers: four posts, a deck at 4 m, a railing and a flag pole */
  for(int cx=0;cx<2;cx++)for(int cz=0;cz<2;cz++){const q32 tx=cx?BFX1:BFX0,tz=cz?BFZ1:BFZ0;
    for(int px=-1;px<=1;px+=2)for(int pz=-1;pz<=1;pz+=2)mbCyl(&mb,tx+px*QL(105,100),tz+pz*QL(105,100),L-QL(5,10),L+QL(51,10),QL(14,100),QL(13,100),6,TX_BARK,lg,0);
    mbBox(&mb,tx-QL(13,10),L+QI(4),tz-QL(13,10),tx+QL(13,10),L+QL(425,100),tz+QL(13,10),TX_PLANK,CL(QL(8,10),QL(68,100),QL(5,10)),NULL);
    for(int s=0;s<4;s++){const q32 o=s<2?(s?QL(125,100):-QL(125,100)):0;if(s<2)mbBox(&mb,tx-QL(13,10),L+QL(495,100),tz+o-QL(5,100),tx+QL(13,10),L+QL(505,100),tz+o+QL(5,100),TX_BARK,lg,NULL);
      else mbBox(&mb,tx+(s==3?QL(125,100):-QL(125,100))-QL(5,100),L+QL(495,100),tz-QL(13,10),tx+(s==3?QL(125,100):-QL(125,100))+QL(5,100),L+QL(505,100),tz+QL(13,10),TX_BARK,lg,NULL);}
    mbCyl(&mb,tx+QL(115,100),tz+QL(115,100),L+QL(425,100),L+QL(72,10),QL(4,100),QL(35,1000),5,TX_FLAT,CL(QL(9,10),QL(9,10),QL(92,100)),0);}
  /* the gate: two big posts, a lintel log and the sign board */
  for(int s=-1;s<=1;s+=2)mbCyl(&mb,BFX0,QI(200)+s*QL(16,10),L-QL(6,10),L+QL(47,10),QL(3,10),QL(28,100),7,TX_BARK,lg,1);
  {const int st=mb.n;mbCyl(&mb,0,0,-QL(21,10),QL(21,10),QL(24,100),QL(24,100),7,TX_BARK,lg,1);mbXf(&mb,st,mC(2,mT(BFX0,L+QL(44,10),QI(200)),mRX(M_PI/2)));}
  mbBox(&mb,BFX0-QL(32,100),L+QL(345,100),QL(1985,10),BFX0-QL(2,10),L+QL(415,100),QL(2015,10),TX_FLAT,pk,NULL);
  {const int st=mb.n;mbIco(&mb,QL(26,100),TX_BARK,CL(QL(55,100),QL(4,10),QL(25,100)));mbXf(&mb,st,mT(BFX0-QL(4,10),L+QL(38,10),QL(1985,10)));}
  {const int st=mb.n;mbIco(&mb,QL(26,100),TX_BARK,CL(QL(55,100),QL(4,10),QL(25,100)));mbXf(&mb,st,mT(BFX0-QL(4,10),L+QL(38,10),QL(2015,10)));}
  /* tiki bar: bamboo counter, thatched roof, bottles, stools */
  mbBox(&mb,QL(1304,10),L,QI(198),QL(1312,10),L+QL(11,10),QI(202),TX_PLANK,CL(QL(9,10),QL(8,10),QL(5,10)),"b");mbBox(&mb,QL(13025,100),L+QL(11,10),QL(1979,10),QL(13135,100),L+QL(118,100),QL(2021,10),TX_PLANK,CL(QL(7,10),QL(5,10),QL(32,100)),NULL);
  for(q32 z=QL(1982,10);z<QI(202);z+=QL(3,10))mbCyl(&mb,QL(13036,100),z,L,L+QL(108,100),QL(5,100),QL(5,100),5,TX_FLAT,((QT((QM((z-QI(198)),QL(34,10)))))&1)?CL(QL(86,100),QL(8,10),QL(42,100)):CL(QL(6,10),QL(75,100),QL(35,100)),0);
  for(int px=0;px<2;px++)for(int pz=0;pz<2;pz++)mbCyl(&mb,px?QL(1334,10):QL(1299,10),pz?QL(2025,10):QL(1975,10),L,L+QL(26,10),QL(7,100),QL(7,100),5,TX_BARK,CL(QL(86,100),QL(8,10),QL(5,10)),0);
  {const q32 y0=L+QL(25,10),y1=L+QL(35,10),ax=QL(1289,10),bx=QL(1344,10),az=QL(1966,10),bz=QL(2034,10),mx=QL(13165,100),mz=QI(200);
    mbTri(&mb,V(ax,y0,az),V(bx,y0,az),V(mx,y1,mz),TX_HAY,W1,7,1,NULL,NULL);mbTri(&mb,V(bx,y0,az),V(bx,y0,bz),V(mx,y1,mz),TX_HAY,W1,7,1,NULL,NULL);
    mbTri(&mb,V(bx,y0,bz),V(ax,y0,bz),V(mx,y1,mz),TX_HAY,W1,7,1,NULL,NULL);mbTri(&mb,V(ax,y0,bz),V(ax,y0,az),V(mx,y1,mz),TX_HAY,W1,7,1,NULL,NULL);}
  mbBox(&mb,QL(1332,10),L+QL(12,10),QL(1982,10),QL(1335,10),L+QL(126,100),QL(2018,10),TX_PLANK,W1,NULL);
  {static const q32 BC[5][3]={{QL(3,10),QL(7,10),QL(35,100)},{QL(75,100),QL(45,100),QL(15,100)},{QL(25,100),QL(5,10),QL(9,10)},{QL(95,100),QL(85,100),QL(4,10)},{QL(9,10),QL(3,10),QL(4,10)}};
    for(int i=0;i<10;i++){const q32*c=BC[i%5];mbCyl(&mb,QL(13335,100),QL(1984,10)+i*QL(36,100),L+QL(126,100),L+QL(155,100),QL(5,100),QL(5,100),5,TX_FLAT,CL(c[0],c[1],c[2]),1);mbCyl(&mb,QL(13335,100),QL(1984,10)+i*QL(36,100),L+QL(155,100),L+QL(165,100),QL(5,100),QL(2,100),5,TX_FLAT,CL(c[0],c[1],c[2]),1);}}
  for(int i=0;i<3;i++){const q32 z=QL(1988,10)+i*QL(12,10);mbCyl(&mb,QL(1295,10),z,L,L+QL(7,10),QL(5,100),QL(5,100),4,TX_FLAT,CL(QL(4,10),QL(4,10),QL(42,100)),0);mbCyl(&mb,QL(1295,10),z,L+QL(7,10),L+QL(78,100),QL(2,10),QL(2,10),8,TX_FLAT,i==1?pk:tq,1);}
  /* bean bags and a rug in the yard */
  mbBox(&mb,QI(124),L+QL(1,100),QL(1984,10),QL(1274,10),L+QL(3,100),QL(2016,10),TX_FLAT,CL(QL(95,100),QL(55,100),QL(35,100)),NULL);
  for(int i=0;i<4;i++){const int st=mb.n;mbIco(&mb,QL(45,100),TX_FLAT,i&1?pk:tq);mbXf(&mb,st,mC(2,mT(QL(1246,10)+(i&1)*QL(22,10),L+QL(25,100),QL(1989,10)+(i>>1)*QL(22,10)),mS(QI(1),QL(55,100),QI(1))));}
  bAdd(&mb);
  bBoxCol(QL(13025,100),QL(1979,10),QL(13135,100),QL(2021,10),L+QL(118,100));bBoxCol(QL(1331,10),QL(1981,10),QL(1336,10),QL(2019,10),L+QL(16,10));
  for(int cx=0;cx<2;cx++)for(int cz=0;cz<2;cz++)bBoxCol((cx?BFX1:BFX0)-QL(12,10),(cz?BFZ1:BFZ0)-QL(12,10),(cx?BFX1:BFX0)+QL(12,10),(cz?BFZ1:BFZ0)+QL(12,10),L+QL(32,10));
  for(int s=-1;s<=1;s+=2)pCirc(BFX0,QI(200)+s*QL(16,10),QL(32,100),L+QL(47,10));
}
static void bDancer(q32 x,q32 y,q32 z,q32 yaw,int style){
  if(nDnc>=BMAXD){return;}Dancer*d=&dnc[nDnc];memset(d,0,sizeof*d);d->x=x;d->y=y;d->z=z;d->yaw=yaw;d->style=style;d->ph=RNG();
  d->skin=QT(qfloor(RNG()*5));d->hair=QT(qfloor(RNG()*6));d->flw=QT(qfloor(RNG()*4));d->name=nDnc;nDnc++;}
/* ---- more plants in PEACE: tropical plants along the beach, and hollyhocks, lupins, lilacs and
 *      peonies around the dachas and out in the meadows. All on their own seeds. ---- */
static void tropPlant(MB*mb,int k,q32 x,q32 y,q32 z){
  switch(k){
    case 0:{ /* banana: a soft trunk, huge drooping leaves and a bunch */
      const q32 h=rr(QL(18,10),QL(28,10));mbCyl(mb,x,z,y-QL(2,10),y+h,QL(15,100),QL(1,10),6,TX_BARK,CL(QL(55,100),QL(62,100),QL(32,100)),0);
      for(int f=0;f<7;f++){const q32 a=f*TAU/7+rr(-QL(3,10),QL(3,10)),ca=qsin(a),cz=qcos(a),L=rr(QL(15,10),QL(22,10));q32 px=x,py=y+h,pz=z;const Col3 c=cjit(QL(36,100),QL(72,100),QL(26,100),QL(1,10));
        for(int s=1;s<=3;s++){const q32 t=QD(QI(s),QI(3)),nx=x+QM(QM(ca,L),t),nz=z+QM(QM(cz,L),t),ny=y+h+QM(QL(7,10),t)-QM(QM(QL(11,10),t),t),w=QM(QL(42,100),qsin(QM(QM(t,M_PI),QL(85,100))))+QL(6,100),qx=QM(cz,w),qz=QM(-ca,w);
          mbTri(mb,V(px,py,pz),V(nx+qx,ny,nz+qz),V(nx,ny+QL(4,100),nz),TX_LEAF,c,0,1,NULL,NULL);mbTri(mb,V(px,py,pz),V(nx,ny+QL(4,100),nz),V(nx-qx,ny,nz-qz),TX_LEAF,c,0,1,NULL,NULL);px=nx;py=ny;pz=nz;}}
      {const int st=mb->n;mbOcta(mb,QL(2,10),TX_FLAT,CL(QL(72,100),QL(8,10),QL(25,100)));mbXf(mb,st,mC(2,mT(x+QL(18,100),y+h-QL(35,100),z),mS(QL(9,10),QL(14,10),QL(9,10))));}break;}
    case 1:{ /* hibiscus bush with big flowers */
      const q32 r=rr(QL(55,100),QL(85,100));{const int st=mb->n;mbIco(mb,r,TX_LEAF,cjit(QL(24,100),QL(5,10),QL(2,10),QL(1,10)));mbXf(mb,st,mC(2,mT(x,y+QM(r,QL(6,10)),z),mS(QI(1),QL(8,10),QI(1))));}
      static const q32 HC[4][3]={{QL(95,100),QL(12,100),QL(2,10)},{QI(1),QL(42,100),QL(62,100)},{QI(1),QL(55,100),QL(12,100)},{QI(1),QL(9,10),QL(25,100)}};const q32*c=HC[QT(qfloor(RNG()*4))];
      for(int i=0;i<8;i++){const q32 a=QM(RNG(),TAU),e=rr(0,QL(12,10));wfHead(mb,x+QM(QM(QM(qcos(a),qcos(e)),r),QL(102,100)),y+QM(r,QL(6,10))+QM(QM(qsin(e),r),QL(8,10)),z+QM(QM(QM(qsin(a),qcos(e)),r),QL(102,100)),QL(13,100),QL(9,10),CL(c[0],c[1],c[2]));}break;}
    case 2:{ /* agave: a rosette of spiky blue-green blades */
      for(int i=0;i<11;i++){const q32 a=i*TAU/11+rr(-QL(2,10),QL(2,10)),ca=qsin(a),cz=qcos(a),L=rr(QL(7,10),QL(115,100)),up=rr(QL(4,10),QL(9,10));
        mbTri(mb,V(x+QM(cz,QL(9,100)),y,z-QM(ca,QL(9,100))),V(x+QM(QM(ca,L),QL(75,100)),y+QM(up,L),z+QM(QM(cz,L),QL(75,100))),V(x-QM(cz,QL(9,100)),y,z+QM(ca,QL(9,100))),TX_FLAT,CL(QL(42,100),QL(62,100),QL(52,100)),0,1,NULL,NULL);}break;}
    case 3:{ /* bird of paradise: paddle leaves and orange-and-blue flower heads */
      for(int i=0;i<5;i++){const q32 a=QM(RNG(),TAU),ca=QM(qsin(a),QL(25,100)),cz=QM(qcos(a),QL(25,100)),h=rr(QL(9,10),QL(14,10));
        mbTri(mb,V(x,y,z),V(x+ca+QM(cz,QL(18,100)),y+h,z+cz-QM(ca,QL(18,100))),V(x+ca-QM(cz,QL(18,100)),y+h,z+cz+QM(ca,QL(18,100))),TX_LEAF,CL(QL(22,100),QL(5,10),QL(28,100)),0,1,NULL,NULL);}
      for(int i=0;i<3;i++){const q32 a=QM(RNG(),TAU),ca=qsin(a),cz=qcos(a),h=rr(QI(1),QL(13,10)),bx=x+QM(ca,QL(2,10)),bz=z+QM(cz,QL(2,10));
        mbTri(mb,V(bx,y,bz),V(bx+QL(2,100),y+h,bz),V(bx-QL(2,100),y+h,bz),TX_FLAT,CL(QL(3,10),QL(5,10),QL(25,100)),0,1,NULL,NULL);
        mbTri(mb,V(bx,y+h,bz),V(bx+QM(ca,QL(35,100)),y+h+QL(5,100),bz+QM(cz,QL(35,100))),V(bx,y+h+QL(3,10),bz),TX_FLAT,CL(QI(1),QL(5,10),QL(8,100)),0,1,NULL,NULL);
        mbTri(mb,V(bx,y+h,bz),V(bx+QM(ca,QL(3,10)),y+h+QL(2,100),bz+QM(cz,QL(3,10))),V(bx+QM(cz,QL(8,100)),y+h+QL(12,100),bz-QM(ca,QL(8,100))),TX_FLAT,CL(QL(2,10),QL(35,100),QL(95,100)),0,1,NULL,NULL);}break;}
    default:{ /* monstera clump: broad split leaves low to the ground */
      for(int i=0;i<6;i++){const q32 a=i*TAU/6+rr(-QL(3,10),QL(3,10)),ca=qsin(a),cz=qcos(a),L=rr(QL(8,10),QL(12,10)),h=rr(QL(4,10),QL(8,10)),w=QL(38,100);
        const V3 b=V(x,y,z),m=V(x+QM(QM(ca,L),QL(55,100)),y+h,z+QM(QM(cz,L),QL(55,100))),t=V(x+QM(ca,L),y+QM(h,QL(7,10)),z+QM(cz,L));const Col3 c=cjit(QL(16,100),QL(46,100),QL(2,10),QL(1,10));
        mbTri(mb,b,V(m.v[0]+QM(cz,w),m.v[1]-QL(5,100),m.v[2]-QM(ca,w)),t,TX_LEAF,c,0,1,NULL,NULL);mbTri(mb,b,t,V(m.v[0]-QM(cz,w),m.v[1]-QL(5,100),m.v[2]+QM(ca,w)),TX_LEAF,c,0,1,NULL,NULL);}break;}
  }
}
static void beachPlants(void){
  MB ch[12];for(int i=0;i<12;i++)mbInit(&ch[i],QI(32));
  for(int k=0;k<150;k++){const q32 x=rr(QI(2),QI(190)),z=QI(WORLD)+rr(QL(3,10),QL(95,10));const int kind=QT(qfloor(RNG()*5));
    if(bPad(x,z,QI(84),QI(108),QI(195),QI(204))>QL(1,100)||bPad(x,z,BFX0-QI(1),BFX1+QI(1),QI(195),QI(205))>QL(1,100))continue;
    const q32 g=beachH(x,z);if(g<QL(35,100))continue;
    const int n=kind==0?1:1+QT(qfloor(RNG()*2));
    for(int i=0;i<n;i++){const q32 px=x+rr(-QL(12,10),QL(12,10)),pz=z+rr(-QL(8,10),QL(8,10));tropPlant(&ch[clampi(QT(qfloor(px/16)),0,11)],kind,px,beachH(px,pz)-QL(5,100),pz);}}
  for(int i=0;i<12;i++)addStaticTo(&ch[i],I3,&PSTv,&nPST,&capPST);
}
static void gardenPlant(MB*mb,int k,q32 x,q32 y,q32 z){
  switch(k){
    case 0:{ /* hollyhock: a tall stalk hung with flowers, biggest at the bottom */
      static const q32 HC[5][3]={{QI(1),QL(45,100),QL(65,100)},{QL(85,100),QL(1,10),QL(25,100)},{QI(1),QL(95,100),QL(85,100)},{QI(1),QL(82,100),QL(3,10)},{QL(55,100),QL(15,100),QL(35,100)}};const q32*c=HC[QT(qfloor(RNG()*5))];const q32 h=rr(QL(16,10),QL(23,10));
      mbTri(mb,V(x-QL(3,100),y,z),V(x+QL(3,100),y,z),V(x,y+h,z),TX_FLAT,CL(QL(3,10),QL(5,10),QL(22,100)),0,1,NULL,NULL);
      for(int i=0;i<7;i++){const q32 t=QL(35,100)+i*QL(9,100),a=i*QL(24,10);wfHead(mb,x+QM(qsin(a),QL(6,100)),y+QM(h,t),z+QM(qcos(a),QL(6,100)),QM(QL(12,100),(QL(11,10)-QM(t,QL(6,10)))),QL(9,10),CL(c[0],c[1],c[2]));}
      for(int i=0;i<3;i++){const q32 a=QM(RNG(),TAU);mbTri(mb,V(x,y+QL(15,100)+i*QL(2,10),z),V(x+QM(qsin(a),QL(35,100)),y+QL(25,100)+i*QL(2,10),z+QM(qcos(a),QL(35,100))),V(x+QM(qsin(a+QL(6,10)),QL(3,10)),y+QL(3,10)+i*QL(2,10),z+QM(qcos(a+QL(6,10)),QL(3,10))),TX_LEAF,CL(QL(28,100),QL(5,10),QL(22,100)),0,1,NULL,NULL);}break;}
    case 1:{ /* lupins: spikes in blue, purple, pink and white */
      static const q32 LC[4][3]={{QL(35,100),QL(4,10),QL(95,100)},{QL(6,10),QL(3,10),QL(85,100)},{QI(1),QL(5,10),QL(75,100)},{QL(97,100),QL(95,100),QL(98,100)}};const int n=3+QT(qfloor(RNG()*4));
      for(int i=0;i<n;i++){const q32*c=LC[QT(qfloor(RNG()*4))];const q32 px=x+rr(-QL(35,100),QL(35,100)),pz=z+rr(-QL(35,100),QL(35,100)),h=rr(QL(6,10),QI(1));
        mbTri(mb,V(px-QL(2,100),y,pz),V(px+QL(2,100),y,pz),V(px,y+QM(h,QL(55,100)),pz),TX_FLAT,CL(QL(3,10),QL(52,100),QL(22,100)),0,1,NULL,NULL);
        mbTri(mb,V(px-QL(7,100),y+QM(h,QL(5,10)),pz),V(px+QL(7,100),y+QM(h,QL(5,10)),pz),V(px,y+h,pz),TX_FLAT,CL(c[0],c[1],c[2]),0,1,NULL,NULL);
        mbTri(mb,V(px,y+QM(h,QL(5,10)),pz-QL(7,100)),V(px,y+QM(h,QL(5,10)),pz+QL(7,100)),V(px,y+h,pz),TX_FLAT,CL(QM(c[0],QL(85,100)),QM(c[1],QL(85,100)),QM(c[2],QL(85,100))),0,1,NULL,NULL);}
      for(int i=0;i<5;i++){const q32 a=i*TAU/5;mbTri(mb,V(x,y+QL(15,100),z),V(x+QM(qsin(a),QL(3,10)),y+QL(12,100),z+QM(qcos(a),QL(3,10))),V(x+QM(qsin(a+QL(5,10)),QL(3,10)),y+QL(12,100),z+QM(qcos(a+QL(5,10)),QL(3,10))),TX_LEAF,CL(QL(3,10),QL(55,100),QL(25,100)),0,1,NULL,NULL);}break;}
    case 2:{ /* lilac: a big bush with purple and white flower cones */
      const q32 r=rr(QL(9,10),QL(13,10));{const int st=mb->n;mbIco(mb,r,TX_LEAF,cjit(QL(24,100),QL(46,100),QL(2,10),QL(1,10)));mbXf(mb,st,mC(2,mT(x,y+r,z),mS(QI(1),QL(105,100),QI(1))));}
      const int wh=RNG()<QL(3,10);for(int i=0;i<9;i++){const q32 a=QM(RNG(),TAU),e=rr(QL(1,10),QL(12,10));const int st=mb->n;mbOcta(mb,QL(17,100),TX_FLAT,wh?CL(QL(96,100),QL(94,100),QL(98,100)):CL(QL(72,100),QL(5,10),QL(86,100)));
        mbXf(mb,st,mC(2,mT(x+QM(QM(qcos(a),qcos(e)),r),y+r+QM(qsin(e),r),z+QM(QM(qsin(a),qcos(e)),r)),mS(QI(1),QL(17,10),QI(1))));}break;}
    default:{ /* peonies */
      static const q32 PC[3][3]={{QI(1),QL(6,10),QL(75,100)},{QL(95,100),QL(2,10),QL(4,10)},{QI(1),QL(92,100),QL(92,100)}};const q32*c=PC[QT(qfloor(RNG()*3))];
      {const int st=mb->n;mbIco(mb,QL(4,10),TX_LEAF,CL(QL(22,100),QL(48,100),QL(22,100)));mbXf(mb,st,mC(2,mT(x,y+QL(3,10),z),mS(QI(1),QL(7,10),QI(1))));}
      for(int i=0;i<5;i++){const q32 a=QM(RNG(),TAU);const int st=mb->n;mbIco(mb,QL(1,10),TX_FLAT,CL(c[0],c[1],c[2]));mbXf(mb,st,mT(x+QM(qcos(a),QL(3,10)),y+QL(55,100),z+QM(qsin(a),QL(3,10))));}break;}
  }
}
static void pMeadows(void){
  const uint32_t saved=rngState;rngSeed(20260615);
  MB ch[144];for(int i=0;i<144;i++)mbInit(&ch[i],QI(32));
  #define GP(k,wx,wz) do{const q32 _x=(wx),_z=(wz);if(muCovers(_x,_z))break;gardenPlant(&ch[clampi(QT(qfloor(QD(_z,QI(16)))),0,11)*12+clampi(QT(qfloor(QD(_x,QI(16)))),0,11)],k,_x,terrainH(_x,_z)-QL(3,100),_z);}while(0)
  /* hollyhocks along every front fence, lilacs at the corners, peonies by the gate */
  for(int pi=0;pi<nPlots;pi++){plotFrame(pi);const Plot*p=&plots[pi];q32 wx,wz;
    for(int i=0;i<7;i++){lw(rr(-p->hx+QL(5,10),p->hx-QL(5,10)),-p->hz-QL(55,100),&wx,&wz);if(critOpen(wx,wz,QL(1,10),0))GP(0,wx,wz);}
    for(int c=0;c<4;c++){if(RNG()<QL(35,100))continue;lw((c&1?1:-1)*(p->hx+QL(16,10)),(c&2?1:-1)*(p->hz+QL(16,10)),&wx,&wz);if(critOpen(wx,wz,QL(6,10),0))GP(2,wx,wz);}
    for(int i=0;i<3;i++){lw(rr(-p->hx+QI(1),p->hx-QI(1)),-p->hz-QL(13,10),&wx,&wz);if(critOpen(wx,wz,QL(3,10),0))GP(3,wx,wz);}}
  /* lupin meadows out on the steppe */
  for(int m=0;m<26;m++){const q32 cx=rr(QI(10),QI(WORLD-10)),cz=rr(QI(10),QI(WORLD-10));if(!farFromPlots(cx,cz,QI(2)))continue;
    const int n=6+QT(qfloor(RNG()*10));for(int i=0;i<n;i++){const q32 x=cx+rr(QI(-4),QI(4)),z=cz+rr(QI(-4),QI(4));if(critOpen(x,z,QL(2,10),0))GP(1,x,z);}}
  #undef GP
  for(int i=0;i<144;i++)addStaticTo(&ch[i],I3,&PSTv,&nPST,&capPST);
  rngState=saved;
}
static void beachBuild(void){
  if(beachBuilt){return;}beachBuilt=1;bBuild=1;
  const uint32_t saved=rngState;rngSeed(20260704);pcPlot=-1;
  bMeshes();
  /* sand, 16 m chunks; 2 m cells to z 232, then coarser under the sea */
  q32 ZR[32];int nz=0;for(q32 z=QI(WORLD);z<QL(23201,100);z+=QI(2))ZR[nz++]=z;ZR[nz++]=QI(236);ZR[nz++]=QI(242);ZR[nz++]=QI(250);ZR[nz++]=QI(260);
  for(int cx=0;cx<12;cx++){MB mb;mbInit(&mb,QI(32));const q32 x0=cx*QI(16);
    for(int j=0;j<nz-1;j++)for(int i=0;i<8;i++){const q32 xa=x0+QI(i*2),xb=xa+QI(2),za=ZR[j],zb=ZR[j+1];
      const q32 h00=beachH(xa,za),h10=beachH(xb,za),h01=beachH(xa,zb),h11=beachH(xb,zb),hm=(h00+h10+h01+h11)/4,k=clampd(QD((hm-QL(2,10)),QL(6,10)),0,QI(1)),j2=QI(1)+rr(-QL(3,100),QL(3,100));
      const Col3 c=hm<-QL(4,10)?CL(QM(QL(62,100),j2),QM(QL(66,100),j2),QM(QL(62,100),j2)):CL(QM(lerp(QL(74,100),QI(1),k),j2),QM(lerp(QL(68,100),QI(1),k),j2),QM(lerp(QL(6,10),QI(1),k),j2));
      mbQuadN(&mb,V(xa,h00,za),V(xb,h10,za),V(xb,h11,zb),V(xa,h01,zb),TX_SAND,c,V(0,QI(1),0),0);
      if((cx==0&&i==0)||(cx==11&&i==7)){const q32 ex=cx==0?xa:xb,h0=cx==0?h00:h10,h1=cx==0?h01:h11;
        mbQuadN(&mb,V(ex,h0,za),V(ex,h1,zb),V(ex,-QL(36,10),zb),V(ex,-QL(36,10),za),TX_SAND,CL(QL(8,10),QL(74,100),QL(62,100)),V(QI(cx==0?-1:1),0,0),0);}}
    /* dune grass and shells */
    for(int k=0;k<16;k++){const q32 x=rr(x0,x0+QI(16)),z=QI(WORLD)+rr(QL(4,10),QI(6));if(bPad(x,z,QI(84),QI(108),QI(195),QI(204))>QL(1,100)||bPad(x,z,BFX0-QI(1),BFX1+QI(1),QI(195),QI(205))>QL(1,100))continue;
      const int st=mb.n;weeds(&mb,0,0,rr(QL(4,10),QL(95,100)),5,cjit(QL(56,100),QL(62,100),QL(3,10),QL(1,10)));mbXf(&mb,st,mT(x,beachH(x,z)-QL(5,100),z));}
    for(int k=0;k<6;k++){const q32 x=rr(x0,x0+QI(16)),z=QI(WORLD)+rr(QI(9),QI(19));const int st=mb.n;mbOcta(&mb,QL(6,100),TX_FLAT,RNG()<QL(5,10)?CL(QI(1),QL(9,10),QL(85,100)):CL(QI(1),QL(6,10),QL(5,10)));mbXf(&mb,st,mC(2,mT(x,beachH(x,z)+QL(1,100),z),mS(QL(13,10),QL(4,10),QI(1))));}
    bAdd(&mb);}
  bStage();bFort();
  /* palms: around the party and the fort, then up and down the shore */
  static const q32 PP[8][2]={{QL(842,10),QL(1956,10)},{QL(1082,10),QI(196)},{QI(83),QL(2056,10)},{QI(109),QL(2058,10)},{QL(1248,10),QL(1969,10)},{QI(125),QL(2032,10)},{QI(118),QL(1975,10)},{QL(1395,10),QI(203)}};
  for(int i=0;i<8;i++)bPalm(PP[i][0],PP[i][1],rr(QL(5,10),QL(16,10)),rr(-QL(6,10),QL(6,10)));
  q32 used[64][2];int nu=0;
  for(int tries=0;tries<400&&nu<34;tries++){const q32 x=rr(QI(4),QI(188)),z=QI(WORLD)+rr(QL(15,10),QL(75,10));if(qabs(x-QI(96))<QI(16)||qabs(x-QI(129))<QI(13))continue;int ok=1;
    for(int i=0;i<nu;i++){if(hyp2(x-used[i][0],z-used[i][1])<QI(5)){ok=0;break;}}if(!ok)continue;used[nu][0]=x;used[nu][1]=z;nu++;
    if(nu%3==0)bUmbrella(x,z+QL(15,10));else{bPalm(x,z,rr(QL(6,10),QL(19,10)),rr(-QL(5,10),QL(5,10)));if(RNG()<QL(25,100))bSurfboard(x+rr(-QL(15,10),QL(15,10)),z+QL(22,10));}}
  /* the Coconut Funworld dancers */
  static const q32 FL[10][2]={{QI(93),QL(1983,10)},{QL(953,10),QL(1981,10)},{QL(976,10),QL(1984,10)},{QL(992,10),QL(1982,10)},{QL(936,10),QL(2004,10)},{QL(962,10),QL(2003,10)},{QL(988,10),QL(2006,10)},{QL(943,10),QL(2024,10)},{QL(969,10),QL(2025,10)},{QL(993,10),QL(2023,10)}};
  for(int i=0;i<10;i++)bDancer(FL[i][0]+rr(-QL(2,10),QL(2,10)),BPLEV+QL(22,100),FL[i][1]+rr(-QL(2,10),QL(2,10)),M_PI+rr(-QL(4,10),QL(4,10)),i%5);
  bDancer(QL(922,10),BPLEV+QL(9,10),QL(1957,10),QL(2,10),0);bDancer(QL(998,10),BPLEV+QL(9,10),QL(1957,10),-QL(2,10),1);
  bDancer(BFX0,BFLEV+QL(425,100),BFZ0,-M_PI/2-QL(4,10),2);bDancer(BFX0,BFLEV+QL(425,100),BFZ1,-M_PI/2+QL(4,10),4);
  bDancer(QL(1322,10),BFLEV,QI(200),-M_PI/2,6);dnc[nDnc-1].name=13;
  bDancer(QI(96),BPLEV+QL(9,10),QL(1945,10),0,5);dnc[nDnc-1].name=15;
  buildIslands();beachPlants();seaLifeBuild();
  bBuild=0;rngState=saved;
}

/* ---- drum and bass: a small sequencer on the audio clock, 174 BPM ---- */
static void dnbStep(long k,q32 g,q32 pan,int hard){
  const int st=(int)(k%16),bar=(int)((k/16)%8);
  static const q32 ROOT[8]={QL(412,10),QL(412,10),QI(49),QL(367,10),QL(412,10),QL(412,10),QI(55),QI(49)},CH[3]={QI(1),QL(1189,1000),QL(1498,1000)};
  const q32 r=ROOT[bar],pc=QM(pan,QL(3,10));
  if(st==0||st==10||(hard&&st==13&&(bar&1))){sndTone(0,QL(24,100),OSC_SINE,QI(170),QI(44),QM(QL(55,100),g),pc,0);sndNoise(0,QL(18,1000),FT_HP,QI(2500),QL(7,10),QM(QL(12,100),g),pc,0);}
  if(st==4||st==12){sndNoise(0,QL(22,100),FT_BP,QI(1900),QL(7,10),QM(QL(34,100),g),pc,QI(1100));sndTone(0,QL(1,10),OSC_SINE,QI(240),QI(170),QM(QL(16,100),g),pc,0);}
  else if(hard&&(st==7||st==9||st==15))sndNoise(0,QL(7,100),FT_BP,QI(2200),QI(1),QM(QL(9,100),g),pc,0);
  if(hard&&bar==7&&st>=12)sndNoise(0,QL(8,100),FT_BP,QI(2000+st*80),QL(8,10),QM(QL(18,100),g),pc,0);
  if(st==6||st==14)sndNoise(0,QL(14,100),FT_HP,QI(7500),QL(7,10),QM(QL(7,100),g),clampd(pan+QL(25,100),QI(-1),QI(1)),0);
  else if(!(st&1)||hard)sndNoise(0,QL(3,100),FT_HP,QI(9000),QL(7,10),QM(((st&1)?QL(35,1000):QL(6,100)),g),clampd(pan+QL(2,10),QI(-1),QI(1)),0);
  if(st==0){sndTone(0,QL(62,100),OSC_SAW,r*2,r*2,QM(QL(6,100),g),clampd(pan-QL(15,100),QI(-1),QI(1)),0);sndTone(0,QL(62,100),OSC_SAW,QM(r*2,QL(1012,1000)),QM(r*2,QL(1012,1000)),QM(QL(6,100),g),clampd(pan+QL(15,100),QI(-1),QI(1)),0);sndTone(0,QL(7,10),OSC_SINE,r,r,QM(QL(22,100),g),pc,0);}
  if(st==8&&(bar&1)){sndTone(0,QL(32,100),OSC_SAW,r*3,r*2,QM(QL(5,100),g),pan,0);sndTone(0,QL(36,100),OSC_SINE,QM(r,QL(15,10)),r,QM(QL(16,100),g),pc,0);}
  if(st==11&&hard)sndTone(0,QL(2,10),OSC_SAW,r*4,r*2,QM(QL(45,1000),g),pan,0);
  if((st==3||st==11)&&(bar>=4||hard))for(int q=0;q<3;q++)sndTone(0,QL(12,100),OSC_SQUARE,QM(r*8,CH[q]),QM(r*8,CH[q]),QM(QL(18,1000),g),clampd(pan+(q-1)*QL(3,10),QI(-1),QI(1)),0);
  if(st==0&&(bar&3)==0)for(int q=0;q<3;q++)sndTone(0,QL(36,10),OSC_SINE,QM(r*16,CH[q]),QM(r*16,CH[q]),QM(QL(2,100),g),(q-1)*QL(6,10),1);
}
#define BSTEP (QD(QD(QI(60),QI(174)),QI(4)))
static int64_t stepAt(long k){return mT0+QT(qfloor(k*BSTEP*SR+QL(5,10)));}
static void dnbUpdate(void){
  const q32 fb=bT*174/60;
  if(!auLive()||muted){mT0=-1;bBeat=fb;return;}
  const q32 d=hyp2(PL.x-QI(96),PL.z-QI(197));q32 g=bRace?QI(1):clampd(QI(1)-(d-QI(14))/85,0,QI(1));g=QM(g,g);
  if(g<QL(4,1000)){mT0=-1;bBeat=fb;return;}
  pthread_mutex_lock(&AU.mu);const int64_t now=AU.t;pthread_mutex_unlock(&AU.mu);
  if(mT0<0){mT0=now+QT((QL(12,100)*SR));mStep=0;}
  while(stepAt(mStep)<now)mStep++;
  const q32 pan=bRace?0:panOf(QI(96),QI(195));
  while(stepAt(mStep)<now+QT((QL(2,10)*SR))){sndAt=stepAt(mStep);dnbStep(mStep,QM(g,QL(8,10)),pan,bRace>=2);sndAt=-1;mStep++;}
  bBeat=QI((now-mT0))/SR*174/60;
}

/* ---- the sea ---- */
static q32 seaY(q32 x,q32 z,q32*foam){
  const q32 ph=QD((z-QI(212)),QI(9))+QM(bT,QL(45,100))+QM(QL(6,10),qsin(QM(x,QL(31,1000))))+QM(QL(3,10),qsin(QM(x,QL(83,1000))+QL(17,10))),fr=ph-qfloor(ph),c=qpow(QL(5,10)+QM(QL(5,10),qcos(QM(TAU,fr))),QI(5));
  const q32 grow=QM(bSS(QI(203),QI(213),z),(QI(1)-QM(QL(65,100),bSS(QI(226),QI(280),z)))),A=QL(6,100)+QM(QL(38,100),grow);
  if(foam)*foam=QM(QM(clampd(QD((c-QL(3,10)),QL(45,100)),0,QI(1)),grow),(QI(1)-bSS(QI(215),QI(236),z)));
  return QM(A,(c-QL(25,100)))+QM(QL(5,100),qsin(QM(x,QL(9,10))+QM(bT,QL(17,10))))+QM(QL(4,100),qsin(QM(z,QL(13,10))-QM(bT,QL(21,10))+QM(x,QL(4,10))));
}
static void seaTri(q32 ax,q32 ay,q32 az,q32 bx,q32 by,q32 bz,q32 cx,q32 cy,q32 cz,q32 foam,int mask){
  const q32 ux=bx-ax,uy=by-ay,uz=bz-az,vx=cx-ax,vy=cy-ay,vz=cz-az;
  q32 nx=QM(uy,vz)-QM(uz,vy),ny=QM(uz,vx)-QM(ux,vz),nzz=QM(ux,vy)-QM(uy,vx);q32 nl=hyp3(nx,ny,nzz);if(nl==0)nl=QI(1);if(ny<0)nl=-nl;nx=QD(nx,nl);ny=QD(ny,nl);nzz=QD(nzz,nl);
  const q32 mx=(ax+bx+cx)/3,my=(ay+by+cy)/3,mz=(az+bz+cz)/3;
  q32 ex=mx-CX,ey=my-CY,ez=mz-CZ;q32 el=hyp3(ex,ey,ez);if(el==0)el=QI(1);ex=QD(ex,el);ey=QD(ey,el);ez=QD(ez,el);
  const q32 dn=QM(ex,nx)+QM(ey,ny)+QM(ez,nzz);if(dn>=0)return;
  const q32 dep=my-sandAt(mx,mz),dk=clampd(QD(dep,QL(25,10)),0,QI(1)),sh=dep<QL(15,100)?QM((QI(1)-QD(maxd(0,dep),QL(15,100))),(QL(65,100)+QM(QL(35,100),qsin(bT*3+QM(mx,QL(23,10))+QM(mz,QL(17,10)))))):0,fm=maxd(foam,QM(sh,QL(8,10)));
  q32 r=lerp(QI(52),QI(14),dk),g=lerp(QI(196),QI(92),dk),b=lerp(QI(186),QI(150),dk),a=clampd(QL(55,100)+QM(dep,QL(3,10)),QL(55,100),dep>QL(24,10)?QI(1):QL(9,10));
  if(MODE==M_VECTOR){const q32 k=QL(55,100)+QM(QL(45,100),fm);setWire(60*k+190*fm,150*k+100*fm,255*k);MCR=MCG=MCB=0;MBL=0;MTWO=1;}
  else if(MODE==RTM){r=lerp(r,QI(245),fm);g=lerp(g,QI(250),fm);b=lerp(b,QI(250),fm);MCR=r;MCG=g;MCB=b;MA=maxd(a,QM(QL(92,100),fm));MBL=3;MTWO=1;}
  else if(LUSHY){
    const q32 ry=ey-QM(2*dn,ny),sp=QM((ex-QM(2*dn,nx)),LX)+QM(ry,LY)+QM((ez-QM(2*dn,nzz)),LZ),fr=QL(1,10)+QM(QL(9,10),qpow(QI(1)+dn,QI(4))),t=ry>0?qsqrt(mind(QI(1),QD(qasin(mind(QI(1),ry)),QL(125,100)))):0;
    r=lerp(r,lerp(LFOG[0],LZEN[0],t),fr);g=lerp(g,lerp(LFOG[1],LZEN[1],t),fr);b=lerp(b,lerp(LFOG[2],LZEN[2],t),fr);
    const q32 dif=QL(84,100)+QM(QL(3,10),maxd(0,QM(nx,LX)+QM(ny,LY)+QM(nzz,LZ)));r=QM(r,dif);g=QM(g,dif);b=QM(b,dif);
    const q32 spec=sp>0?QM(qpow(sp,QI(10)),QL(5,10))+QM(qpow(sp,QI(60)),QL(14,10)):0;if(spec>QL(1,100)){r+=spec*255;g+=spec*250;b+=spec*230;a=maxd(a,mind(QI(1),spec));}
    r=lerp(r,QI(248),fm);g=lerp(g,QI(252),fm);b=lerp(b,QI(252),fm);a=maxd(a,QM(QL(92,100),fm));
    MCR=r>QI(255)?QI(255):r;MCG=g>QI(255)?QI(255):g;MCB=b>QI(255)?QI(255):b;MA=a;MBL=3;MTWO=1;}
  else{const q32 dif=QL(75,100)+QM(QL(35,100),maxd(0,QM(nx,LX)+QM(ny,LY)+QM(nzz,LZ)));r=lerp(QM(QM(r,QL(8,10)),dif),QI(240),fm);g=lerp(QM(QM(g,QL(8,10)),dif),QI(245),fm);b=lerp(QM(QM(b,QL(85,100)),dif),QI(245),fm);MCR=mind(QI(255),r);MCG=mind(QI(255),g);MCB=mind(QI(255),b);MA=maxd(a,QM(QL(9,10),fm));MBL=3;MTWO=1;}
  camXf(ax,ay,az,0);camXf(bx,by,bz,5);camXf(cx,cy,cz,10);CV[3]=CV[4]=CV[8]=CV[9]=CV[13]=CV[14]=0;tri3(MODE==M_VECTOR?mask:0);MTWO=0;MBL=0;
}
static int seaList(q32*o,int max,q32 a,q32 b,q32 cam){int n=0;q32 v=a;o[n++]=v;
  while(v<b&&n<max){const q32 d=qabs(v-cam),st=d<QI(14)?QL(15,10):QI(d<QI(30)?3:d<QI(56)?6:12);v=QM((qfloor(QD(v,st)+QL(1,1000000))+QI(1)),st);if(v>b)v=b;o[n++]=v;}return n;}
static void drawSea(void){
  if(CZ+FAR<QI(200))return;
  static q32 SXv[128],SZv[96],SY[128*96],SF[128*96],SS[128*96];
  const int nx=seaList(SXv,128,CX-FAR,CX+FAR,CX),nz=seaList(SZv,96,QI(200),maxd(QI(204),CZ+FAR),CZ);
  for(int j=0;j<nz;j++)for(int i=0;i<nx;i++){const int o=j*nx+i;SY[o]=seaY(SXv[i],SZv[j],&SF[o]);SS[o]=sandAt(SXv[i],SZv[j]);}
  for(int j=0;j+1<nz;j++)for(int i=0;i+1<nx;i++){const int a=j*nx+i,b=a+1,c=a+nx+1,d=a+nx;
    if(mind(mind(SS[a],SS[b]),mind(SS[c],SS[d]))>maxd(maxd(SY[a],SY[b]),maxd(SY[c],SY[d]))+QL(5,100))continue;
    const q32 x0=SXv[i],x1=SXv[i+1],z0=SZv[j],z1=SZv[j+1];
    seaTri(x0,SY[a],z0,x1,SY[b],z0,x1,SY[c],z1,(SF[a]+SF[b]+SF[c])/3,1);seaTri(x0,SY[a],z0,x1,SY[c],z1,x0,SY[d],z1,(SF[a]+SF[c]+SF[d])/3,4);}
}

/* ---- the party: lit dance floor, string lights, lasers, fire, flags and the dancers ---- */
static const q32 NEON[5][3]={{QI(1),QL(24,100),QL(7,10)},{QL(16,100),QL(9,10),QI(1)},{QI(1),QL(86,100),QL(16,100)},{QL(6,10),QL(24,100),QI(1)},{QL(47,100),QI(1),QL(32,100)}};
static void glowBox(q32 x,q32 y,q32 z,q32 sx,q32 sy,q32 sz,M34 R,const q32*c){drawMeshO(&M_UNIT,mC(3,mT(x,y,z),R,mS(sx,sy,sz)),DO(.lit=1,.tint=c));}
static void drawDancer(const Dancer*d){
  static const q32 SKN[5][3]={{QL(12,10),QI(1),QL(86,100)},{QL(108,100),QL(82,100),QL(64,100)},{QL(86,100),QL(6,10),QL(44,100)},{QL(62,100),QL(42,100),QL(3,10)},{QL(125,100),QL(108,100),QL(95,100)}};
  static const q32 HRC[6][3]={{QL(8,100),QL(6,100),QL(5,100)},{QL(34,100),QL(2,10),QL(1,10)},{QL(95,100),QL(8,10),QL(45,100)},{QL(72,100),QL(26,100),QL(1,10)},{QI(1),QL(45,100),QL(75,100)},{QL(2,10),QL(8,10),QL(8,10)}};
  static const q32 FLC[4][3]={{QI(1),QL(3,10),QL(55,100)},{QI(1),QL(85,100),QL(2,10)},{QI(1),QI(1),QI(1)},{QI(1),QL(5,10),QL(15,100)}},BRN[3]={QL(5,10),QL(32,100),QL(17,100)},SND[3]={QL(9,10),QL(5,10),QL(3,10)},BK[3]={QL(1,10),QL(1,10),QL(12,100)};
  const q32*SK=SKN[d->skin],*HR=HRC[d->hair],*FC=FLC[d->flw];
  const q32 b=bBeat+(d->style==5?0:QM(d->ph,QL(12,100))),pulse=qabs(qsin(QM(M_PI,b))),sw=qsin(QM(M_PI,b));
  q32 sway=0,bounce=QM(QL(6,100),pulse),spin=0,shift=0,nod=QM(QL(1,10),pulse),lean=QL(5,100),az[2]={QL(25,100),QL(25,100)},ax[2]={0,0},ex[2]={-QL(3,10),-QL(3,10)},leg[2]={0,0};
  switch(d->style){
    case 0:for(int s=0;s<2;s++){az[s]=QL(25,10)+QM(QL(3,10),qsin(QM(M_PI,b)+s*M_PI));ex[s]=-QL(35,100);}sway=QM(QL(6,100),sw);break;
    case 1:sway=QM(QL(13,100),sw);for(int s=0;s<2;s++){az[s]=QL(125,100)+QM(QL(35,100),qsin(QM(QM(M_PI,b),QL(5,10))+s*M_PI));ax[s]=-QL(35,100);ex[s]=-QL(5,10)-QM(QL(4,10),qsin(QM(M_PI,b)+QI(s)));}bounce=QM(QL(3,100),pulse);break;
    case 2:az[1]=QL(3,10);ax[1]=-(QL(23,10)+QM(QL(6,10),pulse));ex[1]=-QL(3,10);az[0]=QL(7,10);ax[0]=QL(4,10);ex[0]=-QL(17,10);sway=QM(QL(4,100),sw);break;
    case 3:spin=QM(QM(b,M_PI),QL(5,10));az[0]=az[1]=QL(145,100);ex[0]=ex[1]=-QL(2,10);break;
    case 4:shift=QM(QL(25,100),qsin(QM(QM(M_PI,b),QL(5,10))));for(int s=0;s<2;s++){leg[s]=QM(-QL(55,100),maxd(0,qsin(QM(M_PI,b)+s*M_PI)));ax[s]=-QL(5,10)-QM(QL(5,10),qsin(QM(M_PI,b)+s*M_PI));ex[s]=-QL(15,10);}break;
    case 5:az[1]=QL(55,100);ax[1]=-QL(23,10);ex[1]=-QL(23,10);az[0]=QL(15,100);ax[0]=-QL(95,100);ex[0]=-QL(5,10)+QM(QL(25,100),qsin(QM(M_PI,b)*2));nod=QM(QL(22,100),pulse);bounce=QM(QL(3,100),pulse);break;
    case 7:for(int s=0;s<2;s++){az[s]=QL(22,100);ax[s]=-QL(12,10);ex[s]=-QL(3,10);leg[s]=-QL(13,10);}bounce=0;sway=0;lean=QL(32,100);nod=QM(QL(6,100),pulse);break; /* on a jet ski */
    default:{const q32 sh=QM(QL(25,100),qsin(bT*17));for(int s=0;s<2;s++){az[s]=QL(25,100);ax[s]=-QL(15,10)+sh;ex[s]=-QL(13,10);}sway=QM(QL(8,100),sw);bounce=QM(QL(2,100),pulse);}break;}
  const M34 root=mC(3,mT(d->x+QM(qcos(d->yaw),shift),d->y,d->z-QM(qsin(d->yaw),shift)),mRY(d->yaw+spin),mT(0,0,0));
  const M34 hips=mMul(root,mC(2,mT(sway,QL(9,10)-bounce,0),mRZ(QM(-sway,QL(12,10)))));
  for(int s=0;s<2;s++){const q32 side=QI(s?1:-1),kb=QM(QM(QL(35,100),pulse),(d->style==1?QL(4,10):QI(1)))+(leg[s]<0?QM(-leg[s],QL(14,10)):0);
    const M34 hip=mMul(hips,mC(2,mT(QM(side,QL(85,1000)),0,0),mRX(QM(-QL(18,100),pulse)+leg[s]+QM(QM(sway,side),QL(6,10)))));part3(hip,0,-QL(22,100),0,QL(13,100),QL(44,100),QL(14,100),TX_SKIN,SK);
    const M34 kn=mMul(hip,mC(2,mT(0,-QL(44,100),0),mRX(kb)));part3(kn,0,-QL(2,10),0,QL(11,100),QL(42,100),QL(12,100),TX_SKIN,SK);part3(kn,0,-QL(43,100),QL(4,100),QL(1,10),QL(5,100),QL(22,100),TX_FLAT,SND);}
  drawMeshO(&M_BSKIRT,mMul(hips,mT(0,QL(3,100),0)),DO());
  const M34 torso=mMul(hips,mC(2,mRZ(QM(sway,QL(16,10))),mRX(lean)));
  part3(torso,0,QL(27,100),0,QL(3,10),QL(52,100),QL(18,100),TX_SKIN,SK);
  for(int s=-1;s<=1;s+=2)drawMeshO(&M_ICO,mMul(torso,mC(2,mT(s*QL(75,1000),QL(38,100),QL(85,1000)),mS(QL(75,1000),QL(7,100),QL(5,100)))),DO(.tint=BRN));
  part3(torso,0,QL(39,100),0,QL(31,100),QL(25,1000),QL(185,1000),TX_FLAT,BRN);
  drawMeshO(&M_BLEI,mMul(torso,mT(0,QL(5,10),0)),DO());
  const M34 head=mMul(torso,mC(2,mT(0,QL(62,100),QL(1,100)),mRX(nod)));
  part3(head,0,0,0,QL(18,100),QL(2,10),QL(19,100),TX_SKIN,SK);part3(head,0,QL(8,100),-QL(1,100),QL(2,10),QL(8,100),QL(21,100),TX_FLAT,HR);
  part3(mMul(head,mRX(QM(-QL(15,100),sw))),0,-QL(12,100),-QL(9,100),QL(2,10),QL(36,100),QL(6,100),TX_FLAT,HR);part3(head,-QL(95,1000),-QL(2,100),-QL(2,100),QL(3,100),QL(2,10),QL(15,100),TX_FLAT,HR);part3(head,QL(95,1000),-QL(2,100),-QL(2,100),QL(3,100),QL(2,10),QL(15,100),TX_FLAT,HR);
  drawMeshO(&M_OCTA,mMul(head,mC(2,mT(QL(1,10),QL(7,100),QL(3,100)),mS(QL(6,100),QL(6,100),QL(6,100)))),DO(.tint=FC));
  part3(head,-QL(45,1000),QL(2,100),QL(96,1000),QL(3,100),QL(25,1000),QL(1,100),TX_FLAT,BK);part3(head,QL(45,1000),QL(2,100),QL(96,1000),QL(3,100),QL(25,1000),QL(1,100),TX_FLAT,BK);
  if(d->style==5){part3(head,0,QL(115,1000),0,QL(23,100),QL(3,100),QL(5,100),TX_FLAT,BK);part3(head,-QL(11,100),0,0,QL(5,100),QL(11,100),QL(11,100),TX_FLAT,BK);part3(head,QL(11,100),0,0,QL(5,100),QL(11,100),QL(11,100),TX_FLAT,BK);}
  for(int s=0;s<2;s++){const q32 side=QI(s?1:-1);
    const M34 shd=mMul(torso,mC(3,mT(QM(side,QL(19,100)),QL(48,100),0),mRZ(QM(side,az[s])),mRX(ax[s])));part3(shd,0,-QL(13,100),0,QL(85,1000),QL(27,100),QL(85,1000),TX_SKIN,SK);
    const M34 el=mMul(shd,mC(2,mT(0,-QL(27,100),0),mRX(ex[s])));part3(el,0,-QL(12,100),0,QL(75,1000),QL(25,100),QL(75,1000),TX_SKIN,SK);part3(el,0,-QL(27,100),0,QL(75,1000),QL(8,100),QL(75,1000),TX_SKIN,SK);
    part3(el,0,-QL(2,10),0,QL(9,100),QL(3,100),QL(9,100),TX_FLAT,FC);}
  if(d->style==6&&qmod(bT,QI(6))<QI(4)){const M34 sh=mMul(torso,mT(0,QL(42,100)+QM(QL(12,100),qsin(bT*17)),QL(36,100)));part3(sh,0,0,0,QL(9,100),QL(2,10),QL(9,100),TX_FLAT,FC);}
}
static q32 bulbPt(int seg,q32 t,q32*y,q32*z){
  static const q32 LP[7][3]={{QL(913,10),0,QL(1963,10)},{QL(845,10),0,QI(198)},{QL(845,10),0,QL(2054,10)},{QI(96),0,QL(2064,10)},{QL(1075,10),0,QL(2054,10)},{QL(1075,10),0,QI(198)},{QL(1007,10),0,QL(1963,10)}};
  const q32*a=LP[seg],*b=LP[seg+1],ya=seg==0?BPLEV+QL(53,10):BPLEV+QL(35,10),yb=seg==5?BPLEV+QL(53,10):BPLEV+QL(35,10);
  *y=lerp(ya,yb,t)-QM(QL(7,10),qsin(QM(t,M_PI)));*z=lerp(a[2],b[2],t);return lerp(a[0],b[0],t);}
/* ---- the magic river (PEACE): a ribbon of water that rises out of the sea and flows UPHILL, its waves
 *      rolling up the slope, over a floating island and off a lip in a waterfall. Floating islands with
 *      waterfalls (one pours upward), a rainbow, giant lotus flowers, glowing orbs, koi and flying fish.
 *      The jet ski race runs out to sea, up the river, off the lip and back to the party. ---- */
#define RV_NC 10
static const q32 RVC[RV_NC][4]={{QI(139),QI(221),-QL(2,10),QI(5)},{QI(153),QL(2255,10),QL(6,10),QI(5)},{QI(165),QI(235),QL(22,10),QL(46,10)},{QL(1715,10),QI(249),QL(46,10),QL(44,10)},{QI(166),QL(2635,10),QL(72,10),QL(44,10)},
  {QI(152),QL(2715,10),QL(96,10),QL(46,10)},{QI(137),QI(270),QL(114,10),QL(52,10)},{QI(125),QL(2635,10),QL(123,10),QL(66,10)},{QL(1135,10),QL(2605,10),QL(128,10),QL(54,10)},{QI(103),QL(2595,10),QI(13),QL(46,10)}};
#define RV_MAX 200
static q32 rvX[RV_MAX],rvZ[RV_MAX],rvY[RV_MAX],rvW[RV_MAX],rvS[RV_MAX],rvTX[RV_MAX],rvTZ[RV_MAX],rvLen=0;static int rvN=0;
#define RV_FLOW QI(5)
/* floating islands: x, z, top, radius (0 is the one the river crosses) */
#define NFI 5
static const q32 FI[NFI][4]={{QI(126),QI(265),QL(117,10),QI(10)},{QI(91),QI(287),QI(21),QI(7)},{QI(163),QI(293),QI(17),QL(65,10)},{QI(58),QI(299),QI(27),QI(5)},{QI(187),QI(263),QI(9),QI(4)}};
#define NJG 12
#define NLAP 2
#define NJGT (NJG*NLAP)
typedef struct{q32 x,z,s;}JGate;     /* s >= 0: a gate on the river, that far up it */
static JGate JG[NJG];
static void rvBuild(void){
  if(rvN)return;
  for(int k=0;k<RV_NC-1;k++){const q32*p0=RVC[k>0?k-1:0],*p1=RVC[k],*p2=RVC[k+1],*p3=RVC[k+2<RV_NC?k+2:RV_NC-1];
    const int ns=16,last=k==RV_NC-2;
    for(int j=0;j<ns+(last?1:0);j++){const q32 t=QI(j)/ns,t2=QM(t,t),t3=QM(t2,t);q32 v[4];
      for(int c=0;c<4;c++)v[c]=QM(QL(5,10),(2*p1[c]+QM((-p0[c]+p2[c]),t)+QM((2*p0[c]-5*p1[c]+4*p2[c]-p3[c]),t2)+QM((-p0[c]+3*p1[c]-3*p2[c]+p3[c]),t3)));
      rvX[rvN]=v[0];rvZ[rvN]=v[1];rvY[rvN]=v[2];rvW[rvN]=v[3];rvN++;}}
  rvS[0]=0;for(int i=1;i<rvN;i++)rvS[i]=rvS[i-1]+hyp2(rvX[i]-rvX[i-1],rvZ[i]-rvZ[i-1]);rvLen=rvS[rvN-1];
  for(int i=0;i<rvN;i++){const int a=i>0?i-1:0,b=i<rvN-1?i+1:rvN-1;const q32 dx=rvX[b]-rvX[a],dz=rvZ[b]-rvZ[a],l=hyp2(dx,dz);rvTX[i]=QD(dx,l);rvTZ[i]=QD(dz,l);}
  static const JGate G0[NJG]={{QI(121),QL(2195,10),QI(-1)},{QI(133),QI(222),QI(-1)},{0,0,QI(8)},{0,0,QI(36)},{0,0,QI(64)},{0,0,QI(96)},{0,0,0},{QI(52),QI(250),QI(-1)},{QI(50),QI(236),QI(-1)},{QI(62),QI(226),QI(-1)},{QI(80),QI(221),QI(-1)},{QI(95),QI(219),QI(-1)}};
  for(int i=0;i<NJG;i++)JG[i]=G0[i];JG[6].s=rvLen-QL(15,10);
}
/* river centreline at distance s: position, height, half width, tangent */
static int rvIdx(q32 s){int a=0,b=rvN-1;if(s<=0)return 0;if(s>=rvLen)return rvN-2;while(b-a>1){const int m=(a+b)/2;if(rvS[m]<=s)a=m;else b=m;}return a;}
static void rvAt(q32 s,q32*x,q32*z,q32*y,q32*w,q32*tx,q32*tz){
  const int i=rvIdx(s);const q32 f=clampd(QD((s-rvS[i]),maxd(QL(1,1000000),rvS[i+1]-rvS[i])),0,QI(1));
  if(x)*x=lerp(rvX[i],rvX[i+1],f);if(z)*z=lerp(rvZ[i],rvZ[i+1],f);if(y)*y=lerp(rvY[i],rvY[i+1],f);if(w)*w=lerp(rvW[i],rvW[i+1],f);
  if(tx){q32 a=lerp(rvTX[i],rvTX[i+1],f),b=lerp(rvTZ[i],rvTZ[i+1],f);const q32 l=hyp2(a,b);*tx=QD(a,l);*tz=QD(b,l);}}
/* nearest point: distance up the river and signed offset across it (search near hint, or everywhere) */
static void rvProject(q32 x,q32 z,int hint,q32*s,q32*u,int*idx){
  int i0=0,i1=rvN-2;if(hint>=0){i0=hint-10<0?0:hint-10;i1=hint+10>rvN-2?rvN-2:hint+10;}
  q32 bd=QHUGE,bs=0,bu=0;int bi=0;
  for(int i=i0;i<=i1;i++){const q32 ax=rvX[i],az=rvZ[i],dx=rvX[i+1]-ax,dz=rvZ[i+1]-az,l2=QM(dx,dx)+QM(dz,dz);
    q32 f=QD((QM((x-ax),dx)+QM((z-az),dz)),l2);const q32 fc=clampd(f,0,QI(1));const q32 px=ax+QM(dx,fc),pz=az+QM(dz,fc),d=QM((x-px),(x-px))+QM((z-pz),(z-pz));
    if(d<bd){bd=d;bi=i;const q32 tx=lerp(rvTX[i],rvTX[i+1],fc),tz=lerp(rvTZ[i],rvTZ[i+1],fc);
      if(i==0&&f<0)bs=QM(f,qsqrt(l2));else if(i==rvN-2&&f>QI(1))bs=rvS[i]+QM(f,qsqrt(l2));else bs=rvS[i]+QM(fc,qsqrt(l2));bu=QM((x-px),tz)-QM((z-pz),tx);}}
  *s=bs;*u=bu;if(idx)*idx=bi;}
/* waves on the river roll UP it: the crests move towards larger s */
static q32 rvWave(q32 s,q32 u){const q32 c=QL(5,10)+QM(QL(5,10),qcos(QM(TAU,(QD(s,QL(75,10))-QM(bT,QL(85,100))))));return QM(QM(QM(QL(3,10),c),c),c)+QM(QL(35,1000),qsin(QM(u,QL(17,10))+QM(bT,QL(31,10))+QM(s,QL(6,10))));}
static q32 rvSurf(q32 s,q32 u){q32 y;rvAt(s,NULL,NULL,&y,NULL,NULL,NULL);return y+rvWave(s,u);}

/* ---- jet skis: you plus half the ravers; one physics for everybody ---- */
typedef struct{q32 x,z,y,vy,yaw,spd,s,u,en,lean,pitch,skill,lane,finT,eng,wakeT,stuck;int riv,air,gate,fin,dn,hint,place;}Ski;
#define NSKI 7
static Ski sk[NSKI];static int nSki=0,skPlace=0;
static Mesh M_JSKI,M_JSKI2,M_LOTUS;
static const q32 SKC[NSKI][3]={{QI(1),QL(86,100),QL(12,100)},{QI(1),QL(3,10),QL(62,100)},{QL(2,10),QL(86,100),QI(1)},{QL(6,10),QL(3,10),QI(1)},{QL(45,100),QI(1),QL(35,100)},{QI(1),QL(5,10),QL(15,100)},{QL(95,100),QL(95,100),QL(98,100)}};
static void skiMeshes(void){
  MB b;mbInit(&b,QI(32));const Col3 Wh=CL(QI(1),QI(1),QI(1));
  /* hull: a flat-bottomed wedge, +Z forward */
  const V3 H[10]={V(-QL(42,100),QL(8,100),-QL(125,100)),V(QL(42,100),QL(8,100),-QL(125,100)),V(QL(42,100),QL(8,100),QL(75,100)),V(-QL(42,100),QL(8,100),QL(75,100)),V(0,QL(2,100),QL(145,100)),
                  V(-QL(45,100),QL(42,100),-QL(13,10)),V(QL(45,100),QL(42,100),-QL(13,10)),V(QL(45,100),QL(42,100),QL(75,100)),V(-QL(45,100),QL(42,100),QL(75,100)),V(0,QL(36,100),QL(15,10))};
  static const int HF[16][3]={{0,1,2},{0,2,3},{3,2,4},{5,7,6},{5,8,7},{8,9,7},{0,5,6},{0,6,1},{1,6,7},{1,7,2},{0,3,8},{0,8,5},{3,4,9},{3,9,8},{2,7,9},{2,9,4}};
  mbPoly(&b,H,HF,16,TX_FLAT,Wh);
  mbBox(&b,-QL(12,100),QL(42,100),QL(55,100),QL(12,100),QL(6,10),QL(105,100),TX_FLAT,Wh,"");
  M_JSKI=mbMesh(&b);mbFree(&b);
  mbInit(&b,QI(32));const Col3 Dk=CL(QL(16,100),QL(16,100),QL(18,100)),St=CL(QL(95,100),QL(95,100),QL(95,100)),Gl=CL(QL(3,10),QL(5,10),QL(6,10));
  mbBox(&b,-QL(24,100),QL(42,100),-QL(105,100),QL(24,100),QL(62,100),QL(15,100),TX_FLAT,Dk,"");mbBox(&b,-QL(46,100),QL(12,100),-QL(12,10),-QL(44,100),QL(2,10),QL(7,10),TX_FLAT,St,"");mbBox(&b,QL(44,100),QL(12,100),-QL(12,10),QL(46,100),QL(2,10),QL(7,10),TX_FLAT,St,"");
  mbBox(&b,-QL(5,100),QL(55,100),QL(38,100),QL(5,100),QL(9,10),QL(46,100),TX_FLAT,Dk,"");mbBox(&b,-QL(4,10),QL(86,100),QL(36,100),QL(4,10),QL(92,100),QL(44,100),TX_FLAT,Dk,"");
  mbTri(&b,V(-QL(16,100),QL(6,10),QL(62,100)),V(QL(16,100),QL(6,10),QL(62,100)),V(0,QL(86,100),QL(5,10)),TX_FLAT,Gl,7,1,NULL,NULL);
  mbBox(&b,-QL(3,10),QL(2,100),-QL(132,100),QL(3,10),QL(12,100),-QL(122,100),TX_FLAT,Dk,"");
  M_JSKI2=mbMesh(&b);mbFree(&b);
  /* a giant lotus: two rings of petals around a seed head */
  mbInit(&b,QI(32));
  for(int r=0;r<2;r++)for(int i=0;i<8;i++){const q32 a=QM((QI(i)+r*QL(5,10)),TAU)/8,ca=qsin(a),cz=qcos(a),L=r?QL(15,10):QL(21,10),up=r?QL(9,10):QL(45,100),w=r?QL(42,100):QL(6,10);const Col3 c=r?CL(QI(1),QL(62,100),QL(82,100)):CL(QI(1),QL(84,100),QL(92,100));
    const V3 o=V(QM(ca,QL(3,10)),QL(5,100),QM(cz,QL(3,10))),t=V(QM(ca,L),up+QL(25,100),QM(cz,L)),m1=V(QM(QM(ca,L),QL(55,100))+QM(cz,w),QM(up,QL(4,10))+QL(1,10),QM(QM(cz,L),QL(55,100))-QM(ca,w)),m2=V(QM(QM(ca,L),QL(55,100))-QM(cz,w),QM(up,QL(4,10))+QL(1,10),QM(QM(cz,L),QL(55,100))+QM(ca,w));
    mbTri(&b,o,m1,t,TX_FLAT,c,7,1,NULL,NULL);mbTri(&b,o,t,m2,TX_FLAT,c,7,1,NULL,NULL);}
  for(int i=0;i<9;i++){const q32 a=i*TAU/9;const int st=b.n;mbOcta(&b,QL(16,10),TX_FLAT,CL(QL(2,10),QL(55,100),QL(25,100)));mbXf(&b,st,mC(2,mT(QM(qsin(a),QL(16,10)),-QL(2,100),QM(qcos(a),QL(16,10))),mS(QI(1),QL(4,100),QI(1))));}
  mbCyl(&b,0,0,QL(5,100),QL(45,100),QL(32,100),QL(38,100),8,TX_FLAT,CL(QI(1),QL(86,100),QL(25,100)),1);
  M_LOTUS=mbMesh(&b);mbFree(&b);
}
static q32 skiSurf(const Ski*k){return k->riv?rvSurf(k->s,k->u):seaY(k->x,k->z,NULL);}
static void skiSpray(const Ski*k,int n,q32 up){
  for(int i=0;i<n;i++){const q32 bx=k->x-QM(qsin(k->yaw),QL(13,10))+rnd(-QL(3,10),QL(3,10)),bz=k->z-QM(qcos(k->yaw),QL(13,10))+rnd(-QL(3,10),QL(3,10));
    addPart((Part){.k=0,.x=bx,.y=k->y+QL(15,100),.z=bz,.vx=rnd(-QL(15,10),QL(15,10))-qsin(k->yaw)*2,.vy=QM(rnd(QI(1),QL(25,10)),up),.vz=rnd(-QL(15,10),QL(15,10))-qcos(k->yaw)*2,.life=QL(55,100),.max=QL(55,100),.size=rnd(QL(5,100),QL(9,100)),.col={QL(85,100),QL(95,100),QI(1)},.hasCol=1});}}
static void skiStep(Ski*k,q32 steer,q32 thr,int boost,q32 dt){
  const q32 ox=k->x,oz=k->z;
  if(boost&&k->en>QI(2)&&!k->air){k->en-=30*dt;}else{boost=0;k->en=mind(QI(100),k->en+8*dt);}
  const q32 ga=k->air?QL(25,100):QI(1);
  k->yaw+=QM(QM(QM(steer,(QL(12,10)+QM(QI(1),mind(QI(1),k->spd/9)))),dt),ga);
  k->lean+=QM((QM(clampd(QM(steer,mind(QI(1),k->spd/8)),QI(-1),QI(1)),QL(42,100))-k->lean),mind(QI(1),dt*6));
  if(!k->air){const q32 top=QM((QL(175,10)+(boost?QL(65,10):0)),k->skill),want=thr>=0?QM(thr,top):thr*5;k->spd+=QM((want-k->spd),mind(QI(1),QM((want>k->spd?QL(75,100):QL(14,10)),dt)));}
  else k->spd=QM(k->spd,qexp(QM(-QL(5,100),dt)));
  q32 vx=QM(qsin(k->yaw),k->spd),vz=QM(qcos(k->yaw),k->spd);
  if(k->riv){q32 tx,tz;rvAt(k->s,NULL,NULL,NULL,NULL,&tx,&tz);vx+=QM(tx,RV_FLOW);vz+=QM(tz,RV_FLOW);}
  k->x+=QM(vx,dt);k->z+=QM(vz,dt);
  /* where are we: on the river, or on the sea */
  q32 s,u;int idx;rvProject(k->x,k->z,k->riv?k->hint:-1,&s,&u,&idx);
  if(k->riv){
    k->hint=idx;k->s=s;k->u=u;
    if(s>=rvLen){k->riv=0;k->spd+=RV_FLOW;k->air=1;k->vy=maxd(k->vy,QL(15,10));sndNoise(0,QL(9,10),FT_LP,QI(900),QL(6,10),QL(1,10),panOf(k->x,k->z),QI(300));} /* off the lip */
    else if(s<-QL(5,10)){k->riv=0;}
    else{q32 w;rvAt(s,NULL,NULL,NULL,&w,NULL,NULL);const q32 lim=w-QL(75,100);
      if(qabs(u)>lim){q32 tx,tz;rvAt(s,NULL,NULL,NULL,NULL,&tx,&tz);const q32 nx=tz,nz=-tx,sg=QI(u>0?1:-1);k->x-=QM(QM(nx,(qabs(u)-lim)),sg);k->z-=QM(QM(nz,(qabs(u)-lim)),sg);k->u=QM(sg,lim);
        const q32 ry=qatan2(tx,tz),d=wrapA(k->yaw-ry);if(QM(d,sg)>0)k->yaw=ry+QM(d,QL(35,100));if(k->stuck<=0){k->spd=QM(k->spd,QL(82,100));k->stuck=QL(25,100);sndNoise(0,QL(12,100),FT_BP,QI(1400),QI(1),QL(6,100),panOf(k->x,k->z),0);}}}}
  else if(s>QI(-1)&&s<rvLen-QI(4)){q32 ry,w;rvAt(maxd(0,s),NULL,NULL,&ry,&w,NULL,NULL);
    if(qabs(u)<w-QL(4,10)&&k->y>ry-QL(9,10)&&k->y<ry+QL(14,10)){k->riv=1;k->hint=idx;k->s=s;k->u=u;}}
  k->stuck=maxd(0,k->stuck-dt);
  /* height: follow the water, leave it when it drops away faster than you fall */
  const q32 surf=skiSurf(k);
  if(k->air){k->vy-=13*dt;k->y+=QM(k->vy,dt);
    if(k->y<=surf){const q32 hit=-k->vy;k->y=surf;k->air=0;k->vy=0;if(hit>QI(5)){k->spd=QM(k->spd,QL(86,100));skiSpray(k,hit>QI(10)?14:6,QL(16,10));
      sndNoise(0,QL(5,10),FT_LP,QI(700),QL(7,10),QM(mind(QL(3,10),QM(QL(3,100),hit)),clampd(QI(1)-hyp2(k->x-PL.x,k->z-PL.z)/60,0,QI(1))),panOf(k->x,k->z),QI(200));}}}
  else{const q32 vs=QD((surf-k->y),dt);
    if(vs<k->vy-13*dt-QL(5,10)){k->air=1;k->vy-=13*dt;k->y+=QM(k->vy,dt);}
    else{k->vy=clampd(vs,QI(-20),QL(55,10));k->y=surf;}}
  /* the beach is sand: skis run aground and slide back off it */
  if(!k->riv&&!k->air){const q32 sd=sandAt(k->x,k->z);if(sd>surf-QL(22,100)){k->x=ox;k->z=oz;k->spd=QM(k->spd,qexp(-5*dt));k->yaw+=QM(wrapA(qatan2(0,QI(1))-k->yaw),mind(QI(1),QM(dt,QL(15,10))));}}
  k->x=clampd(k->x,QI(-40),QI(235));k->z=clampd(k->z,QI(WORLD+6),QI(310));
  k->pitch+=QM((clampd(QM(-k->vy,QL(6,100)),-QL(45,100),QL(45,100))-k->pitch),mind(QI(1),dt*5));
  if(!k->air&&k->spd>QI(4)){k->wakeT-=dt;if(k->wakeT<=0){k->wakeT=hyp2(k->x-CX,k->z-CZ)<QI(40)?QL(7,100):QL(3,10);skiSpray(k,1,QI(1));}}
}
static q32 skiProgress(const Ski*k){
  if(k->fin)return QI(1000000)-k->finT;
  if(k->gate>=NJGT)return QI(100000);
  const JGate*g=&JG[k->gate%NJG];q32 d;
  if(g->s>=0)d=k->riv?g->s-k->s:hyp2(k->x-rvX[0],k->z-rvZ[0])+g->s;else d=hyp2(k->x-g->x,k->z-g->z);
  return QI(k->gate*1000)-d;}
static void skiCheckGate(Ski*k,int me,q32 raceT){
  if(k->fin||k->gate>=NJGT)return;const JGate*g=&JG[k->gate%NJG];int pass;
  if(g->s>=0)pass=k->riv&&k->s>=g->s;else pass=hyp2(k->x-g->x,k->z-g->z)<QL(65,10)&&k->y<QI(5);
  if(!pass)return;k->gate++;
  if(me){sndCheckpoint();q32 gx,gy,gz;if(g->s>=0){rvAt(g->s,&gx,&gz,&gy,NULL,NULL,NULL);}else{gx=g->x;gz=g->z;gy=0;}
    for(int i=0;i<10;i++)addPart((Part){.k=3,.x=gx+rnd(QI(-3),QI(3)),.y=gy+rnd(QL(5,10),QI(4)),.z=gz+rnd(QI(-1),QI(1)),.vx=rnd(QI(-2),QI(2)),.vy=rnd(0,QI(3)),.vz=rnd(QI(-2),QI(2)),.life=QL(7,10),.max=QL(7,10),.size=QL(7,100)});}
  if(k->gate>=NJGT){k->fin=1;k->finT=raceT;k->place=++skPlace;}
}
/* AI: aim along the course, lanes keep them apart, the river is followed by its centreline */
static void skiAI(Ski*k,q32 dt){
  q32 tx,tz;
  if(k->fin){skiStep(k,0,QL(15,100),0,dt);return;}
  const JGate*g=&JG[k->gate%NJG];
  if(k->riv){q32 x,z,w,a,b;const q32 s=mind(rvLen,k->s+QI(8));rvAt(s,&x,&z,NULL,&w,&a,&b);tx=x+QM(QM(QM(b,k->lane),w),QL(45,100));tz=z-QM(QM(QM(a,k->lane),w),QL(45,100));if(s>=rvLen-QL(1,100)){tx+=a*10;tz+=b*10;}}
  else if(g->s>=0){const q32 mx=rvX[0]-rvTX[0]*6,mz=rvZ[0]-rvTZ[0]*6;const q32 d=hyp2(k->x-mx,k->z-mz);
    if(d>QI(4)&&hyp2(k->x-rvX[0],k->z-rvZ[0])>QI(5)){tx=mx;tz=mz;}else{tx=rvX[3];tz=rvZ[3];}}
  else{tx=g->x+QM(k->lane,QL(18,10));tz=g->z+QM(k->lane,QL(6,10));
    /* past the lip we're still in the air: nothing to steer */}
  const q32 want=qatan2(tx-k->x,tz-k->z),d=wrapA(want-k->yaw),st=clampd(QM(d,QL(24,10)),QI(-1),QI(1));
  const int boost=k->en>QI(45)&&qabs(d)<QL(25,100)&&frand()<QL(6,10);
  skiStep(k,st,QI(1)-QM(QL(45,100),qabs(st)),boost,dt);
}
static void skiPlace(Ski*k,q32 x,q32 z,q32 yaw){memset(k,0,sizeof*k);k->x=x;k->z=z;k->yaw=yaw;k->y=seaY(x,z,NULL);k->en=QI(100);k->skill=QI(1);k->hint=-1;k->dn=-1;}
/* the player's ski drives the soldier: you sit on it, the camera follows */
static void skiSyncPlayer(void){const Ski*k=&sk[0];PL.x=k->x;PL.z=k->z;PL.y=k->y+QL(6,100);PL.yaw=k->yaw;PL.vx=PL.vz=PL.vy=0;PL.grounded=1;PL.crouch=1;PL.ch=QI(1);PL.bobAmt=0;}

/* ---- drawing the river, the islands' waterfalls and the rest of the magic ---- */
static void rvQuad(q32 ax,q32 ay,q32 az,q32 bx,q32 by,q32 bz,q32 cx,q32 cy,q32 cz,q32 dx,q32 dy,q32 dz){ctri(ax,ay,az,bx,by,bz,cx,cy,cz,3);ctri(ax,ay,az,cx,cy,cz,dx,dy,dz,6);}
static q32 rvLight(q32 ax,q32 ay,q32 az,q32 bx,q32 by,q32 bz,q32 cx,q32 cy,q32 cz){
  const q32 ux=bx-ax,uy=by-ay,uz=bz-az,vx=cx-ax,vy=cy-ay,vz=cz-az;q32 nx=QM(uy,vz)-QM(uz,vy),ny=QM(uz,vx)-QM(ux,vz),nz=QM(ux,vy)-QM(uy,vx);const q32 l=hyp3(nx,ny,nz);if(l<QL(1,1000000000))return QI(1);
  nx=QD(nx,l);ny=QD(ny,l);nz=QD(nz,l);if(ny<0){nx=-nx;ny=-ny;nz=-nz;}return AMB+QM(DIF,maxd(0,QM(nx,LX)+QM(ny,LY)+QM(nz,LZ)));}
static void drawRiver(void){
  rvBuild();
  enum{RC=4};static q32 PX[RV_MAX][RC+1],PY[RV_MAX][RC+1],PZ[RV_MAX][RC+1];
  int i0=-1,i1=-1;
  for(int i=0;i<rvN;i++){const q32 d=hyp2(rvX[i]-CX,rvZ[i]-CZ);if(d<FAR+QI(12)){if(i0<0)i0=i;i1=i;}}
  if(i0<0)return;i0=i0>0?i0-1:0;i1=i1<rvN-1?i1+1:rvN-1;
  for(int i=i0;i<=i1;i++){const q32 nx=rvTZ[i],nz=-rvTX[i],w=rvW[i];
    for(int c=0;c<=RC;c++){const q32 u=-w+2*w*c/RC;PX[i][c]=rvX[i]+QM(nx,u);PZ[i][c]=rvZ[i]+QM(nz,u);PY[i][c]=rvY[i]+rvWave(rvS[i],u);}}
  /* the water: turquoise into violet, crests lit up as they roll uphill */
  for(int i=i0;i<i1;i++){const q32 s=rvS[i],hue=QL(5,10)+QM(QL(5,10),qsin(QM(s,QL(5,100))-QM(bT,QL(4,10))));
    for(int c=0;c<RC;c++){
      const q32 cr=QL(5,10)+QM(QL(5,10),qcos(QM(TAU,(QD((s+QL(5,10)),QL(75,10))-QM(bT,QL(85,100)))))),fo=QM(QM(QM(QM(cr,cr),cr),cr),(c==0||c==RC-1?QL(8,10):QI(1))),sh=QM(QL(8,100),qsin(QM(s,QL(13,10))+c*QL(21,10)+bT*4));
      q32 r=lerp(QI(28),QI(120),hue)+sh*80,g=lerp(QI(196),QI(110),hue)+sh*60,b=lerp(QI(214),QI(246),hue);r=lerp(r,QI(236),QM(fo,QL(85,100)));g=lerp(g,QI(250),QM(fo,QL(85,100)));b=lerp(b,QI(255),QM(fo,QL(85,100)));
      const q32 L=QM(rvLight(PX[i][c],PY[i][c],PZ[i][c],PX[i][c+1],PY[i][c+1],PZ[i][c+1],PX[i+1][c],PY[i+1][c],PZ[i+1][c]),QL(108,100));
      if(fo>QL(5,10))RT_SELF=1;cMat(TX_FLAT,mind(QI(255),r),mind(QI(255),g),mind(QI(255),b),L,0,1);
      rvQuad(PX[i][c],PY[i][c],PZ[i][c],PX[i+1][c],PY[i+1][c],PZ[i+1][c],PX[i+1][c+1],PY[i+1][c+1],PZ[i+1][c+1],PX[i][c+1],PY[i][c+1],PZ[i][c+1]);RT_SELF=0;}}
  /* crystal banks and the glassy underside */
  for(int i=i0;i<i1;i++){
    for(int sd=0;sd<2;sd++){const int c=sd?RC:0;const q32 ya=rvY[i]-QL(5,100),yb=rvY[i+1]-QL(5,100),pu=QL(75,100)+QM(QL(25,100),qsin(bT*3+i*QL(7,10)));const q32*nc=NEON[(i/3+sd)%5];
      const q32 ax=PX[i][c],az=PZ[i][c],bx=PX[i+1][c],bz=PZ[i+1][c];
      RT_SELF=1;cMat(TX_FLAT,QM(nc[0]*255,pu),QM(nc[1]*255,pu),QM(nc[2]*255,pu),QI(1),0,1);rvQuad(ax,ya,az,bx,yb,bz,bx,yb+QL(55,100),bz,ax,ya+QL(55,100),az);RT_SELF=0;
      cMat(TX_FLAT,QI(46),QI(40),QI(120),QL(75,100),0,1);rvQuad(ax,ya,az,bx,yb,bz,bx,yb-QL(9,10),bz,ax,ya-QL(9,10),az);}
    cMat(TX_FLAT,QI(30),QI(26),QI(84),QL(6,10),0,1);rvQuad(PX[i][0],rvY[i]-QL(95,100),PZ[i][0],PX[i+1][0],rvY[i+1]-QL(95,100),PZ[i+1][0],PX[i+1][RC],rvY[i+1]-QL(95,100),PZ[i+1][RC],PX[i][RC],rvY[i]-QL(95,100),PZ[i][RC]);}
}
/* a curtain of falling (or rising, dir<0) water between two heights, stripes moving with the flow */
static void waterfall(q32 x,q32 z,q32 ytop,q32 ybot,q32 ux,q32 uz,q32 hw,q32 ox,q32 oz,q32 dir,int lip){
  const int NY=10,NXs=4;
  for(int j=0;j<NY;j++){const q32 fa=QI(j)/NY,fb=QI((j+1))/NY,ya=lerp(ytop,ybot,fa),yb=lerp(ytop,ybot,fb);
    const q32 pa=lip?qsqrt(fa)*4:0,pb=lip?qsqrt(fb)*4:0,wa=QM(hw,(QI(1)+QM(fa,QL(35,100)))),wb=QM(hw,(QI(1)+QM(fb,QL(35,100))));
    for(int i=0;i<NXs;i++){const q32 ua=QI(-1)+QI(2)*i/NXs,ub=QI(-1)+QI(2)*(i+1)/NXs;
      const q32 st=QL(5,10)+QM(QL(5,10),qsin(QM((ya+yb),QL(45,100))+QM(dir,bT)*7+QM(QL(6,10),qsin(i*QL(23,10)+QM((ya+yb),QL(2,10)))))),k=QL(85,100)+QM(QL(15,100),st);
      RT_SELF=1;cMat(TX_FLAT,QM(lerp(QI(150),QI(250),st),k),QM(lerp(QI(220),QI(252),st),k),255*k,QI(1),0,1);
      rvQuad(x+QM(QM(ux,ua),wa)+QM(ox,pa),ya,z+QM(QM(uz,ua),wa)+QM(oz,pa),x+QM(QM(ux,ub),wa)+QM(ox,pa),ya,z+QM(QM(uz,ub),wa)+QM(oz,pa),x+QM(QM(ux,ub),wb)+QM(ox,pb),yb,z+QM(QM(uz,ub),wb)+QM(oz,pb),x+QM(QM(ux,ua),wb)+QM(ox,pb),yb,z+QM(QM(uz,ua),wb)+QM(oz,pb));RT_SELF=0;}}
}
static void waterColumn(q32 x,q32 z,q32 y0,q32 y1,q32 r,q32 dir){
  const int NY=8,NA=8;
  for(int j=0;j<NY;j++){const q32 ya=lerp(y0,y1,QI(j)/NY),yb=lerp(y0,y1,QI((j+1))/NY),ra=QM(r,(QI(1)-QL(35,100)*j/NY)),rb=QM(r,(QI(1)-QL(35,100)*(j+1)/NY));
    for(int a=0;a<NA;a++){const q32 a0=a*TAU/NA+QM(ya,QL(15,100)),a1=(a+1)*TAU/NA+QM(ya,QL(15,100)),st=QL(5,10)+QM(QL(5,10),qsin(QM(ya,QL(11,10))-QM(dir,bT)*8+a*QL(23,10))),k=QL(8,10)+QM(QL(2,10),st);
      RT_SELF=1;cMat(TX_FLAT,QM(lerp(QI(120),QI(240),st),k),QM(lerp(QI(210),QI(250),st),k),255*k,QI(1),0,1);
      rvQuad(x+QM(qcos(a0),ra),ya,z+QM(qsin(a0),ra),x+QM(qcos(a1),ra),ya,z+QM(qsin(a1),ra),x+QM(qcos(a1),rb),yb,z+QM(qsin(a1),rb),x+QM(qcos(a0),rb),yb,z+QM(qsin(a0),rb));RT_SELF=0;}}
}
static void drawFish(q32 x,q32 y,q32 z,q32 yaw,q32 pit,const q32*c,q32 s){
  const M34 M=mC(4,mT(x,y,z),mRY(yaw),mRX(pit),mS(s,s,s));drawMeshO(&M_ICO,mMul(M,mS(QL(12,100),QL(12,100),QL(32,100))),DO(.tint=c));
  const M34 T=mMul(M,mC(2,mT(0,0,-QL(36,100)),mRY(QM(qsin(bT*14+x),QL(5,10)))));part3(T,0,0,-QL(1,10),QL(2,100),QL(22,100),QL(2,10),TX_FLAT,c);}
static void drawMagic(void){
  if(CZ<QI(WORLD-10))return;
  rvBuild();
  setWire(QI(120),QI(255),QI(255));drawRiver();
  /* the lip: the river pours off the end into the sea */
  {q32 x,z,y,w,tx,tz;rvAt(rvLen,&x,&z,&y,&w,&tx,&tz);if(hyp2(x-CX,z-CZ)<FAR+QI(20)){waterfall(x+QM(tx,QL(2,10)),z+QM(tz,QL(2,10)),y+QL(1,10),-QL(2,10),tz,-tx,w,tx,tz,QI(1),1);
    static const q32 FM[3]={QL(95,100),QL(98,100),QI(1)};for(int i=0;i<6;i++){const q32 a=i*QL(105,100)+QM(bT,QL(6,10)),f=QL(75,100)+QM(QL(25,100),qsin(bT*5+QI(i)));drawMeshO(&M_ICO,mC(2,mT(x+tx*4+QM(QM(qsin(a),w),QL(8,10)),QL(2,10),z+tz*4+QM(QM(qcos(a),w),QL(8,10))),mS(QM(QL(14,10),f),QM(QL(6,10),f),QM(QL(14,10),f))),DO(.lit=1,.tint=FM));}}}
  /* island waterfalls: three pour down, one pours UP out of the sea into the island above */
  for(int i=1;i<NFI;i++){const q32*f=FI[i];if(hyp2(f[0]-CX,f[1]-CZ)>FAR+QI(30))continue;
    if(i==1){waterColumn(f[0],f[1],-QL(3,10),f[2]-QM(f[3],QL(9,10)),QL(15,10),QI(-1));
      static const q32 KC[3][3]={{QI(1),QL(45,100),QL(1,10)},{QI(1),QL(92,100),QL(85,100)},{QL(95,100),QL(25,100),QL(15,100)}};
      for(int q=0;q<5;q++){const q32 t=qmod(QM(bT,QL(22,100))+QD(QI(q),QI(5)),QI(1)),y=QM(t,(f[2]-QM(f[3],QL(9,10)))),a=QM(bT,QL(15,10))+q*QL(126,100);drawFish(f[0]+QM(qcos(a),QL(17,10)),y,f[1]+QM(qsin(a),QL(17,10)),a+M_PI,-QL(12,10),KC[q%3],QL(12,10));}}
    else{const q32 ex=f[0],ez=f[1]-QM(f[3],QL(92,100));waterfall(ex,ez,f[2]-QL(1,10),-QL(2,10),QI(1),0,QL(13,10)+QM(QL(15,100),f[3]),0,QI(-1),QI(1),1);}}
  /* rainbow over the island, unfogged like a real one */
  {const q32 cx=QI(126),cz=QI(278),cy=QI(-4),R=QI(34);if(hyp2(cx-CX,cz-CZ)<FAR+QI(40)){static const q32 RB[6][3]={{QI(1),QL(15,100),QL(15,100)},{QI(1),QL(55,100),QL(1,10)},{QI(1),QL(95,100),QL(2,10)},{QL(25,100),QL(95,100),QL(3,10)},{QL(2,10),QL(5,10),QI(1)},{QL(55,100),QL(25,100),QL(95,100)}};
    NOFOG=1;for(int b=0;b<6;b++){const q32 r0=R-b*QL(14,10),r1=r0-QL(14,10);cMat(TX_FLAT,RB[b][0]*70,RB[b][1]*70,RB[b][2]*70,QI(1),2,1);
      for(int k=0;k<20;k++){const q32 a0=QL(25,100)+k*(M_PI-QL(5,10))/20,a1=QL(25,100)+(k+1)*(M_PI-QL(5,10))/20;
        rvQuad(cx+QM(qcos(a0),r0),cy+QM(qsin(a0),r0),cz,cx+QM(qcos(a1),r0),cy+QM(qsin(a1),r0),cz,cx+QM(qcos(a1),r1),cy+QM(qsin(a1),r1),cz,cx+QM(qcos(a0),r1),cy+QM(qsin(a0),r1),cz);}}NOFOG=0;}}
  /* giant lotus flowers riding the swell */
  for(int i=0;i<12;i++){const q32 x=QI(40)+hash2(i,1,601)*150,z=QI(226)+hash2(i,2,601)*42;if(hyp2(x-CX,z-CZ)>QI(70))continue;
    const q32 sc=QL(7,10)+QM(QL(6,10),hash2(i,3,601));setWire(QI(255),QI(160),QI(220));drawMeshO(&M_LOTUS,mC(3,mT(x,seaY(x,z,NULL)+QL(2,100),z),mRY(QM(hash2(i,4,601),TAU)+QM(bT,QL(5,100))),mS(sc,sc,sc)),DO());}
  /* glowing orbs drifting over the river */
  for(int i=0;i<30;i++){const q32 s=qmod(i*QL(53,10)+QM(bT,QL(12,10)),rvLen);q32 x,z,y,w,tx,tz;rvAt(s,&x,&z,&y,&w,&tx,&tz);if(hyp2(x-CX,z-CZ)>QI(60))continue;
    const q32 u=QM(QM((hash2(i,1,611)*2-QI(1)),w),QL(11,10)),h=QL(14,10)+QM(QL(16,10),hash2(i,2,611))+QM(QL(4,10),qsin(QM(bT,QL(17,10))+QI(i)));const q32*c=NEON[i%5];const q32 t[3]={QM(c[0],QL(9,10))+QL(1,10),QM(c[1],QL(9,10))+QL(1,10),QM(c[2],QL(9,10))+QL(1,10)},sz=QL(11,100)+QM(QL(4,100),qsin(bT*4+QI(i)));
    drawMeshO(&M_ICO,mC(2,mT(x+QM(tz,u),y+h,z-QM(tx,u)),mS(sz,sz,sz)),DO(.lit=1,.tint=t));}
  /* flying fish skipping across the bay */
  static const q32 FF[3]={QL(55,100),QL(75,100),QL(95,100)};
  for(int i=0;i<6;i++){const q32 per=QL(32,10)+hash2(i,1,621),t=QD(qmod(bT+QM(hash2(i,2,621),per),per),per);if(t>QL(35,100))continue;
    const q32 u=QD(t,QL(35,100)),cyc=qfloor(QD((bT+QM(hash2(i,2,621),per)),per)),bx=QI(50)+hash2(i,QT(cyc),622)*130,bz=QI(230)+hash2(i,QT(cyc)+7,622)*30,a=QM(hash2(i,QT(cyc)+3,622),TAU),L=QI(9);
    const q32 x=bx+QM(QM(qsin(a),L),u),z=bz+QM(QM(qcos(a),L),u),y=QM(qsin(QM(u,M_PI)),QL(22,10));if(hyp2(x-CX,z-CZ)>QI(55))continue;drawFish(x,y,z,a,QM(-qcos(QM(u,M_PI)),QL(9,10)),FF,QL(13,10));}
}
/* island meshes go into the peace statics */
static void fiPalm(MB*mb,q32 x,q32 y,q32 z,q32 h,q32 lean,q32 ly){
  const q32 sx=qsin(ly),sz=qcos(ly);
  for(int k=0;k<6;k++){const q32 t0=QD(QI(k),QI(6)),t1=QD(QI((k+1)),QI(6)),ax=QM(QM(QM(sx,lean),t0),t0),az=QM(QM(QM(sz,lean),t0),t0),bx=QM(QM(QM(sx,lean),t1),t1),bz=QM(QM(QM(sz,lean),t1),t1),dx=bx-ax,dz=bz-az,dy=h/6,len=hyp3(dx,dy,dz),tilt=qatan2(hyp2(dx,dz),dy);
    const int st=mb->n;mbCyl(mb,0,0,-QL(5,100),len,QL(18,100)-QM(QL(5,100),t0),QL(18,100)-QM(QL(5,100),t1),5,TX_BARK,k&1?CL(QL(86,100),QL(76,100),QL(6,10)):CL(QL(74,100),QL(64,100),QL(5,10)),0);mbXf(mb,st,mC(4,mT(x,y,z),mT(ax,QM(h,t0),az),mRY(qatan2(dx,dz)),mRX(tilt)));}
  const q32 tx=x+QM(sx,lean),tz=z+QM(sz,lean),ty=y+h;
  for(int f=0;f<7;f++){const q32 a=f*TAU/7+rr(-QL(2,10),QL(2,10)),ca=qsin(a),cz=qcos(a),L=rr(QI(2),QL(28,10));q32 px=tx,py=ty,pz=tz;const Col3 c=cjit(QL(28,100),QL(66,100),QL(26,100),QL(12,100));
    for(int s=1;s<=4;s++){const q32 t=QD(QI(s),QI(4)),nx=tx+QM(QM(ca,L),t),nz=tz+QM(QM(cz,L),t),ny=ty+QM(QL(4,10),t)-QM(QM(QL(14,10),t),t),w=QM(QL(4,10),qsin(QM(t,M_PI)))+QL(8,100),qx=QM(cz,w),qz=QM(-ca,w);
      mbTri(mb,V(px,py,pz),V(nx+qx,ny-QL(1,10),nz+qz),V(nx,ny,nz),TX_LEAF,c,0,1,NULL,NULL);mbTri(mb,V(px,py,pz),V(nx,ny,nz),V(nx-qx,ny-QL(1,10),nz-qz),TX_LEAF,c,0,1,NULL,NULL);px=nx;py=ny;pz=nz;}}
}
static void buildIslands(void){
  rvBuild();
  for(int i=0;i<NFI;i++){const q32 cx=FI[i][0],cz=FI[i][1],top=FI[i][2],R=FI[i][3];MB mb;mbInit(&mb,QI(32));
    enum{NA=12};q32 ring[5][NA][3];static const q32 RR[5]={QI(1),QL(92,100),QL(7,10),QL(42,100),QL(12,100)},RY[5]={0,-QL(5,10),-QL(32,100),-QL(62,100),-QL(92,100)};
    for(int r=0;r<5;r++)for(int a=0;a<NA;a++){const q32 an=a*TAU/NA,j=r?QL(85,100)+QM(QL(3,10),RNG()):QI(1);ring[r][a][0]=cx+QM(QM(QM(qcos(an),R),RR[r]),j);ring[r][a][2]=cz+QM(QM(QM(qsin(an),R),RR[r]),j);ring[r][a][1]=top+(r?QM(QM(RY[r],R),(QL(9,10)+QM(QL(2,10),RNG())))+(r==1?QM(R,QL(45,100)):0):0);}
    for(int a=0;a<NA;a++){const int b=(a+1)%NA;mbTri(&mb,V(cx,top+QL(15,100),cz),V(ring[0][b][0],top,ring[0][b][2]),V(ring[0][a][0],top,ring[0][a][2]),TX_FLAT,CL(QL(42,100),QL(78,100),QL(3,10)),0,0,NULL,NULL);
      for(int r=0;r<4;r++){const Col3 c=r==0?CL(QL(38,100),QL(58,100),QL(26,100)):cjit(QL(5,10)-QL(4,100)*r,QL(4,10)-QL(4,100)*r,QL(36,100)-QL(3,100)*r,QL(8,100));
        mbQuadN(&mb,V(ring[r][a][0],ring[r][a][1],ring[r][a][2]),V(ring[r][b][0],ring[r][b][1],ring[r][b][2]),V(ring[r+1][b][0],ring[r+1][b][1],ring[r+1][b][2]),V(ring[r+1][a][0],ring[r+1][a][1],ring[r+1][a][2]),TX_CONC,c,V(qcos(a*TAU/NA),-QL(3,10),qsin(a*TAU/NA)),1);}
      mbTri(&mb,V(ring[4][a][0],ring[4][a][1],ring[4][a][2]),V(ring[4][b][0],ring[4][b][1],ring[4][b][2]),V(cx,top-QM(R,QL(105,100)),cz),TX_CONC,CL(QL(34,100),QL(28,100),QL(26,100)),7,1,NULL,NULL);}
    /* palms, bushes and glowing flowers on top (the river island keeps its middle clear) */
    const int np=i==0?3:2+QT((R/3));
    for(int k=0;k<np;k++){const q32 a=QM(RNG(),TAU),d=QM(R,(i==0?QL(78,100):rr(QL(2,10),QL(65,100))));fiPalm(&mb,cx+QM(qcos(a),d),top,cz+QM(qsin(a),d),rr(QL(35,10),QL(55,10)),rr(QL(4,10),QL(12,10)),rr(0,TAU));}
    for(int k=0;k<QT((QM(R,QL(22,10))));k++){const q32 a=QM(RNG(),TAU),d=QM(R,rr(QL(25,100),QL(92,100)));const q32 x=cx+QM(qcos(a),d),z=cz+QM(qsin(a),d);if(i==0){q32 s,u;rvProject(x,z,-1,&s,&u,NULL);if(qabs(u)<QL(75,10))continue;}
      const int st=mb.n;mbIco(&mb,rr(QL(4,10),QL(9,10)),TX_LEAF,cjit(QL(25,100),QL(6,10),QL(25,100),QL(15,100)));mbXf(&mb,st,mC(2,mT(x,top+QL(3,10),z),mS(QI(1),QL(7,10),QI(1))));
      static const q32 FC[4][3]={{QI(1),QL(4,10),QL(8,10)},{QL(4,10),QL(9,10),QI(1)},{QI(1),QL(9,10),QL(3,10)},{QL(75,100),QL(5,10),QI(1)}};const q32*fc=FC[QT((RNG()*4))];flowerDots(&mb,x,top+QL(75,100),z,QL(8,100),5,CL(fc[0],fc[1],fc[2]));}
    /* vines hanging off the rock */
    for(int k=0;k<10;k++){const q32 a=QM(RNG(),TAU),x=cx+QM(QM(qcos(a),R),QL(97,100)),z=cz+QM(QM(qsin(a),R),QL(97,100)),L=rr(QL(15,10),QM(R,QL(8,10)));mbBox(&mb,x-QL(5,100),top-L,z-QL(5,100),x+QL(5,100),top,z+QL(5,100),TX_LEAF,CL(QL(3,10),QL(6,10),QL(25,100)),NULL);}
    addStaticTo(&mb,I3,&PSTv,&nPST,&capPST);}
}
/* gates: neon arches, on the sea or straddling the river */
static void jgPos(int i,q32*x,q32*y,q32*z,q32*yaw,q32*hw){
  const JGate*g=&JG[i];
  if(g->s>=0){q32 w,tx,tz;rvAt(g->s,x,z,y,&w,&tx,&tz);*yaw=qatan2(tx,tz);*hw=w+QL(4,10);}
  else{*x=g->x;*z=g->z;*y=0;const q32 px=i?(JG[i-1].s>=0?rvX[rvN-1]:JG[i-1].x):QI(100),pz=i?(JG[i-1].s>=0?rvZ[rvN-1]:JG[i-1].z):QI(220);*yaw=qatan2(g->x-px,g->z-pz);*hw=QL(34,10);}}
static void drawJGate(int i,int hot){
  q32 x,y,z,yaw,hw;jgPos(i,&x,&y,&z,&yaw,&hw);if(hyp2(x-CX,z-CZ)>FAR+QI(10))return;
  const q32*col=hot?NEON[(QT(qfloor(bBeat)))&1?0:1]:NEON[3];q32 k[3];const q32 gl=hot?QL(75,100)+QM(QL(35,100),qexp(-(bBeat-qfloor(bBeat))*3)):QL(5,10);for(int q=0;q<3;q++)k[q]=QM(col[q],gl);
  const q32 c=qcos(yaw),s=qsin(yaw);const M34 R=mRY(yaw);
  for(int sd=-1;sd<=1;sd+=2)glowBox(x+QM(c,hw)*sd,y+QI(2),z-QM(s,hw)*sd,QL(22,100),QL(46,10),QL(22,100),R,k);
  glowBox(x,y+QL(43,10),z,hw*2+QL(2,10),QL(24,100),QL(24,100),R,k);
  if(hot){static const q32 WH[3]={QI(1),QI(1),QI(1)};glowBox(x,y+QL(385,100),z,QL(12,10),QL(5,10),QL(6,100),R,WH);}
}
static void drawSkis(void){
  for(int i=0;i<nSki;i++){const Ski*k=&sk[i];if(hyp2(k->x-CX,k->z-CZ)>FAR+QI(5))continue;
    const M34 M=mC(4,mT(k->x,k->y,k->z),mRY(k->yaw),mRZ(-k->lean),mRX(k->pitch));
    setWire(QI(255),QI(230),QI(90));drawMeshO(&M_JSKI,M,DO(.tint=SKC[i]));drawMesh(&M_JSKI2,M);
    if(k->dn>=0){Dancer d=dnc[k->dn];d.x=k->x-QM(qsin(k->yaw),QL(35,100));d.z=k->z-QM(qcos(k->yaw),QL(35,100));d.y=k->y-QL(28,100);d.yaw=k->yaw;d.style=7;setWire(QI(255),QI(140),QI(220));drawDancer(&d);}}
}
/* ---- shore and sea life (PEACE): crabs on the sand, flamingos in the shallows, dolphins and turtles offshore ---- */
enum{SL_CRAB,SL_FLAMINGO,SL_DOLPHIN,SL_TURTLE};
typedef struct{int k;q32 x,z,y,yaw,tx,tz,t,ph,walk,flee,leg;}SeaLife;
#define MAXSL 48
static SeaLife sl[MAXSL];static int nSl=0;
static q32 waterDepth(q32 x,q32 z){return seaY(x,z,NULL)-sandAt(x,z);}
static void seaLifeBuild(void){
  nSl=0;
  for(int i=0;i<18;i++){SeaLife*c=&sl[nSl++];memset(c,0,sizeof*c);c->k=SL_CRAB;for(int t=0;t<40;t++){c->x=rr(QI(4),QI(188));c->z=QI(WORLD)+rr(QI(9),QI(19));if(qabs(c->x-QI(96))>QI(14)&&qabs(c->x-QI(129))>QI(11))break;}c->tx=c->x;c->tz=c->z;c->ph=QM(RNG(),TAU);}
  static const q32 FL[2][2]={{QI(34),QI(214)},{QI(168),QI(214)}};
  for(int g=0;g<2;g++)for(int i=0;i<5;i++){SeaLife*c=&sl[nSl++];memset(c,0,sizeof*c);c->k=SL_FLAMINGO;c->x=c->tx=FL[g][0]+rr(QI(-5),QI(5));c->z=c->tz=FL[g][1]+rr(-QL(15,10),QL(15,10));c->yaw=QM(RNG(),TAU);c->ph=QM(RNG(),TAU);c->leg=QI(RNG()<QL(4,10));}
  for(int i=0;i<5;i++){SeaLife*c=&sl[nSl++];memset(c,0,sizeof*c);c->k=SL_DOLPHIN;c->x=rr(QI(30),QI(170));c->z=rr(QI(236),QI(262));c->ph=QM(RNG(),TAU);c->t=rr(0,QI(6));}
  for(int i=0;i<4;i++){SeaLife*c=&sl[nSl++];memset(c,0,sizeof*c);c->k=SL_TURTLE;c->x=rr(QI(30),QI(170));c->z=rr(QI(222),QI(240));c->yaw=QM(RNG(),TAU);c->ph=QM(RNG(),TAU);}
}
static void seaLifeUpdate(q32 dt){
  for(int i=0;i<nSl;i++){SeaLife*c=&sl[i];c->t-=dt;c->flee=maxd(0,c->flee-dt);const q32 pd=hyp2(PL.x-c->x,PL.z-c->z);
    switch(c->k){
      case SL_CRAB:{ /* scuttle sideways between spots on the wet sand, bolt from you */
        if(pd<QI(3)&&c->flee<=0){const q32 a=qatan2(c->x-PL.x,c->z-PL.z)+rnd(-QL(6,10),QL(6,10));c->tx=c->x+qsin(a)*4;c->tz=c->z+qcos(a)*4;c->flee=QL(12,10);}
        else if(c->t<=0){c->t=rnd(QL(15,10),QI(5));c->tx=clampd(c->x+rnd(QI(-3),QI(3)),QI(2),QI(190));c->tz=clampd(c->z+rnd(QI(-2),QI(2)),QI(WORLD+8),QI(WORLD+21));}
        const q32 dx=c->tx-c->x,dz=c->tz-c->z,d=hyp2(dx,dz),sp=c->flee>0?QL(32,10):QL(8,10);
        if(d>QL(5,100)&&sandAt(c->tx,c->tz)>seaY(c->tx,c->tz,NULL)-QL(1,10)){c->x+=QM(QD(dx,d),mind(d,QM(sp,dt)));c->z+=QM(QD(dz,d),mind(d,QM(sp,dt)));c->yaw+=QM(wrapA(qatan2(dx,dz)+M_PI/2-c->yaw),mind(QI(1),dt*4));c->walk+=QM(dt,sp)*14;}
        else c->tx=c->x,c->tz=c->z;
        c->y=sandAt(c->x,c->z);break;}
      case SL_FLAMINGO:{ /* wade slowly, sometimes on one leg */
        if(c->t<=0){c->t=rnd(QI(4),QI(12));if(frand()<QL(5,10)){c->leg=QI(!c->leg);}else{const q32 a=QM(frand(),TAU);const q32 tx=c->x+qsin(a)*3,tz=c->z+qcos(a)*3,dp=waterDepth(tx,tz);if(dp>QL(8,100)&&dp<QL(6,10)){c->tx=tx;c->tz=tz;c->leg=0;}}}
        if(pd<QI(4)&&c->flee<=0){const q32 a=qatan2(c->x-PL.x,c->z-PL.z);const q32 tx=c->x+qsin(a)*5,tz=c->z+qcos(a)*5;if(waterDepth(tx,tz)>QL(5,100)){c->tx=tx;c->tz=tz;}c->flee=QI(3);c->leg=0;}
        const q32 dx=c->tx-c->x,dz=c->tz-c->z,d=hyp2(dx,dz),sp=c->flee>0?QL(18,10):QL(5,10);
        if(d>QL(5,100)){c->x+=QM(QD(dx,d),mind(d,QM(sp,dt)));c->z+=QM(QD(dz,d),mind(d,QM(sp,dt)));c->yaw+=QM(wrapA(qatan2(dx,dz)-c->yaw),mind(QI(1),dt*3));c->walk+=QM(dt,sp)*4;}
        c->y=sandAt(c->x,c->z);break;}
      case SL_DOLPHIN:{ /* swim a loop, leaping out every few seconds */
        c->ph+=QM(dt,QL(22,100));c->x+=QM(qsin(c->ph)*7,dt);c->z+=QM(qcos(c->ph)*7,dt);c->yaw=c->ph;c->z=clampd(c->z,QI(232),QI(280));
        if(c->t<=0)c->t=rnd(QI(3),QI(7));
        const q32 j=c->t<QL(11,10)?qsin(QM(QD(c->t,QL(11,10)),M_PI)):-QL(6,10);c->y=j>0?QM(j,QL(22,10))-QL(3,10):-QL(7,10);c->walk=c->t<QL(11,10)?(QD(c->t,QL(11,10))):0;
        if(c->t<QL(5,100)&&hyp2(c->x-PL.x,c->z-PL.z)<QI(60))for(int q=0;q<6;q++)addPart((Part){.k=0,.x=c->x,.y=QL(1,10),.z=c->z,.vx=rnd(-QL(15,10),QL(15,10)),.vy=rnd(QL(15,10),QL(35,10)),.vz=rnd(-QL(15,10),QL(15,10)),.life=QL(6,10),.max=QL(6,10),.size=QL(7,100),.col={QL(85,100),QL(95,100),QI(1)},.hasCol=1});
        break;}
      default:{ /* turtles paddle around just under the surface */
        c->ph+=QM(dt,QL(8,100));c->yaw=c->ph+M_PI/2;c->x+=QM(QM(qsin(c->yaw),QL(12,10)),dt);c->z+=QM(QM(qcos(c->yaw),QL(12,10)),dt);c->walk+=dt*2;c->y=seaY(c->x,c->z,NULL)-QL(25,100)+QM(QL(1,10),qsin(QM(peaceT,QL(7,10))+QI(i)));break;}
    }}
}
static void drawSeaLife(void){
  static const q32 CRAB[3]={QL(92,100),QL(36,100),QL(14,100)},CRD[3]={QL(7,10),QL(22,100),QL(8,100)},BK[3]={QL(5,100),QL(5,100),QL(5,100)},PINK[3]={QI(1),QL(5,10),QL(62,100)},PNK2[3]={QL(95,100),QL(4,10),QL(55,100)},BEAK[3]={QL(15,100),QL(12,100),QL(12,100)},
    DOL[3]={QL(48,100),QL(54,100),QL(62,100)},DOLB[3]={QL(86,100),QL(88,100),QL(9,10)},SHELL[3]={QL(42,100),QL(36,100),QL(2,10)},SKIN[3]={QL(45,100),QL(55,100),QL(38,100)};
  for(int i=0;i<nSl;i++){const SeaLife*c=&sl[i];const q32 d=hyp2(c->x-CX,c->z-CZ);
    switch(c->k){
      case SL_CRAB:if(d<QI(30)){setWire(QI(255),QI(120),QI(60));const M34 r=mC(2,mT(c->x,c->y,c->z),mRY(c->yaw));
        drawMeshO(&M_ICO,mMul(r,mC(2,mT(0,QL(8,100),0),mS(QL(17,100),QL(6,100),QL(13,100)))),DO(.tint=CRAB));
        for(int s=-1;s<=1;s+=2){for(int l=0;l<3;l++){const M34 lg=mMul(r,mC(3,mT(s*QL(13,100),QL(6,100),-QL(7,100)+l*QL(7,100)),mRZ(s*(QL(6,10)+QM(QL(3,10),qsin(c->walk+QI(l*2)+QI(s))))),mT(s*QL(7,100),0,0)));part3(lg,0,0,0,QL(14,100),QL(2,100),QL(2,100),TX_FLAT,CRD);}
          const M34 cl=mMul(r,mC(2,mT(s*QL(1,10),QL(9,100),QL(15,100)),mRY(s*QL(4,10)+QM(QL(3,10),qsin(peaceT*3+c->ph)))));part3(cl,0,0,QL(4,100),QL(7,100),QL(4,100),QL(9,100),TX_FLAT,CRAB);
          part3(r,s*QL(4,100),QL(15,100),QL(1,10),QL(15,1000),QL(6,100),QL(15,1000),TX_FLAT,CRD);part3(r,s*QL(4,100),QL(19,100),QL(1,10),QL(25,1000),QL(25,1000),QL(25,1000),TX_FLAT,BK);}}break;
      case SL_FLAMINGO:if(d<QI(50)){setWire(QI(255),QI(140),QI(180));const M34 r=mC(2,mT(c->x,c->y,c->z),mRY(c->yaw));const q32 mv=QI(hyp2(c->tx-c->x,c->tz-c->z)>QL(5,100));
        for(int s=-1;s<=1;s+=2){const int up=c->leg&&s>0;const q32 a=mv?QM(qsin(c->walk+(s>0?0:M_PI)),QL(4,10)):0;
          const M34 hp=mMul(r,mC(2,mT(s*QL(6,100),QI(1),0),mRX(a)));part3(hp,0,-QL(25,100),0,QL(3,100),QL(5,10),QL(3,100),TX_FLAT,PNK2);
          const M34 kn=mMul(hp,mC(2,mT(0,-QL(5,10),0),mRX(up?-QL(26,10):0)));part3(kn,0,-QL(24,100),0,QL(3,100),QL(48,100),QL(3,100),TX_FLAT,PNK2);}
        drawMeshO(&M_ICO,mMul(r,mC(2,mT(0,QL(112,100),-QL(2,100)),mS(QL(17,100),QL(16,100),QL(3,10)))),DO(.tint=PINK));part3(r,0,QL(114,100),-QL(32,100),QL(12,100),QL(6,100),QL(16,100),TX_FLAT,PNK2);
        const q32 bob=QM(QL(15,100),qsin(QM(peaceT,QL(9,10))+c->ph));const M34 n1=mMul(r,mC(2,mT(0,QL(118,100),QL(2,10)),mRX(-QL(3,10)+bob)));part3(n1,0,QL(22,100),0,QL(5,100),QL(44,100),QL(5,100),TX_FLAT,PINK);
        const M34 n2=mMul(n1,mC(2,mT(0,QL(44,100),0),mRX(QL(9,10))));part3(n2,0,QL(15,100),0,QL(45,1000),QL(3,10),QL(45,1000),TX_FLAT,PINK);
        const M34 hd=mMul(n2,mC(2,mT(0,QL(3,10),QL(3,100)),mRX(QI(1))));part3(hd,0,0,QL(3,100),QL(7,100),QL(7,100),QL(1,10),TX_FLAT,PINK);part3(hd,0,-QL(3,100),QL(11,100),QL(35,1000),QL(5,100),QL(9,100),TX_FLAT,BEAK);}break;
      case SL_DOLPHIN:if(d<QI(80)&&c->y>-QL(65,100)){setWire(QI(150),QI(180),QI(220));const q32 pit=c->walk>0?QM(-(c->walk-QL(5,10)),QL(22,10)):0;const M34 r=mC(3,mT(c->x,c->y,c->z),mRY(c->yaw),mRX(pit));
        drawMeshO(&M_ICO,mMul(r,mS(QL(32,100),QL(3,10),QI(1))),DO(.tint=DOL));drawMeshO(&M_ICO,mMul(r,mC(2,mT(0,-QL(8,100),QL(5,100)),mS(QL(26,100),QL(2,10),QL(8,10)))),DO(.tint=DOLB));
        part3(r,0,0,QL(105,100),QL(1,10),QL(1,10),QL(35,100),TX_FLAT,DOL);part3(mMul(r,mC(2,mT(0,QL(3,10),-QL(1,10)),mRX(-QL(5,10)))),0,QL(12,100),0,QL(4,100),QL(3,10),QL(22,100),TX_FLAT,DOL);
        part3(mMul(r,mT(0,0,-QI(1))),0,0,-QL(15,100),QL(6,10),QL(4,100),QL(25,100),TX_FLAT,DOL);for(int s=-1;s<=1;s+=2)part3(mMul(r,mC(2,mT(s*QL(3,10),-QL(12,100),QL(35,100)),mRZ(s*QL(5,10)))),s*QL(12,100),0,0,QL(25,100),QL(3,100),QL(15,100),TX_FLAT,DOL);}break;
      default:if(d<QI(45)){setWire(QI(140),QI(200),QI(120));const M34 r=mC(2,mT(c->x,c->y,c->z),mRY(c->yaw));const q32 fl=QM(qsin(c->walk),QL(5,10));
        drawMeshO(&M_ICO,mMul(r,mS(QL(45,100),QL(16,100),QL(55,100))),DO(.tint=SHELL));part3(r,0,QL(2,100),QL(58,100),QL(16,100),QL(12,100),QL(2,10),TX_FLAT,SKIN);
        for(int s=-1;s<=1;s+=2){part3(mMul(r,mC(3,mT(s*QL(38,100),0,QL(25,100)),mRY(s*(QL(4,10)+fl)),mT(s*QL(18,100),0,0))),0,0,0,QL(38,100),QL(3,100),QL(16,100),TX_FLAT,SKIN);
          part3(mMul(r,mC(3,mT(s*QL(3,10),0,-QL(35,100)),mRY(s*(-QL(3,10)-QM(fl,QL(5,10)))),mT(s*QL(8,100),0,0))),0,0,0,QL(18,100),QL(3,100),QL(12,100),TX_FLAT,SKIN);}}break;
    }}
}
static int seaLifeTarget(q32*bs){int bk=-1;const q32 fx=qsin(PL.yaw),fz=qcos(PL.yaw);
  for(int i=0;i<nSl;i++){const SeaLife*c=&sl[i];if(c->k>SL_FLAMINGO)continue;const q32 dx=c->x-PL.x,dz=c->z-PL.z,d=hyp2(dx,dz);if(d>QL(22,10))continue;const q32 al=d>QL(1,100)?QD((QM(dx,fx)+QM(dz,fz)),d):QI(1);if(al<QL(3,10))continue;
    const q32 sc=d-QL(6,10)+QM((QI(1)-al),QL(12,10));if(sc<*bs){*bs=sc;bk=i;}}return bk;}
static int dOnSki(int i){for(int k=1;k<nSki;k++)if(sk[k].dn==i)return 1;return 0;}
static void drawBeach(void){
  if(CZ<QI(WORLD-90))return;
  const q32 dp=hyp2(QI(96)-CX,QI(200)-CZ),df=hyp2(QI(129)-CX,QI(200)-CZ);
  if(dp<QI(110)){
    /* dance floor tiles */
    const int bi=QT(qfloor(bBeat)),pat=(bi/16)&3;const q32 hit=QL(35,100)+QM(QL(65,100),qexp(QM(-(bBeat-QI(bi)),QL(32,10))));setWire(QI(255),QI(80),QI(200));
    for(int j=0;j<6;j++)for(int i=0;i<8;i++){int on,ci;
      switch(pat){case 0:on=((i+j+bi)&1);ci=bi%5;break;case 1:{const int r=QT(qfloor(hyp2(QI(i)-QL(35,10),QI(j)-QL(25,10))));on=(r==(bi%4));ci=(r+bi/4)%5;}break;
        case 2:on=(i==(bi%8))||(j==((bi/2)%6));ci=(i+j)%5;break;default:on=hash2(i+bi*7,j,333)<QL(45,100);ci=QT((hash2(i,j+bi,334)*5));}
      const q32 k=on?QM(hit,QL(115,100)):QL(12,100);q32 t[3];for(int q=0;q<3;q++)t[q]=QM(NEON[ci][q],k)+QL(5,100);
      glowBox(QL(923,10)+i*QL(105,100),BPLEV+QL(235,1000),QL(19755,100)+j*QI(1),QL(96,100),QL(3,100),QL(92,100),I3,t);}
    /* string lights */
    setWire(QI(255),QI(230),QI(120));
    for(int sg=0;sg<6;sg++)for(int q=0;q<7;q++){q32 y,z;const q32 x=bulbPt(sg,(QI(q)+QL(5,10))/7,&y,&z);const int ci=(sg*7+q+QT(qfloor(bBeat/2)))%5;q32 t[3];for(int c=0;c<3;c++)t[c]=QM(NEON[ci][c],QL(11,10));
      drawMeshO(&M_OCTA,mC(2,mT(x,y,z),mS(QL(1,10),QL(13,100),QL(1,10))),DO(.lit=1,.tint=t));}
    /* stage par cans on the truss, and lasers out over the sea */
    for(int q=0;q<6;q++){q32 t[3];const int ci=(q+QT(qfloor(bBeat)))%5;for(int c=0;c<3;c++)t[c]=QM(NEON[ci][c],(QL(6,10)+QM(QL(6,10),hit)));drawMeshO(&M_ICO,mC(2,mT(QL(924,10)+q*QL(144,100),BPLEV+QL(505,100),QL(19635,100)),mS(QL(16,100),QL(16,100),QL(16,100))),DO(.lit=1,.tint=t));}
    setWire(QI(120),QI(255),QI(140));
    for(int q=0;q<4;q++){const q32 ya=QM(qsin(QM(bT,QL(7,10))+q*QL(16,10)),QL(9,10)),pa=-QL(6,100)+QM(QL(1,10),qsin(QM(bT,QL(45,100))+QI(q))),Ln=QI(45);static const q32 LZ0[3]={QL(5,100),QL(55,100),QL(12,100)},LZ1[3]={QL(5,10),QL(8,100),QL(45,100)};
      drawMeshO(&M_UNIT,mC(5,mT(QI(96)+QM((QI(q)-QL(15,10)),QL(12,10)),BPLEV+QL(53,10),QL(1964,10)),mRY(ya),mRX(-pa),mT(0,0,Ln/2),mS(QL(6,100),QL(6,100),Ln)),DO(.lit=1,.blend=2,.tint=q&1?LZ0:LZ1));}
    /* bonfire and torches */
    setWire(QI(255),QI(160),QI(60));
    {static const q32 FO[3]={QI(1),QL(45,100),QL(8,100)},FY[3]={QI(1),QL(85,100),QL(3,10)};for(int q=0;q<5;q++){const q32 a=q*QL(13,10)+QM(bT,QL(7,10)),f=QL(8,10)+QM(QL(3,10),qsin(bT*11+q*QL(21,10)));
        drawMeshO(&M_ICO,mC(2,mT(QI(86)+QM(qsin(a),QL(25,100)),BPLEV+QL(45,100)+QM(QL(2,10),f),QL(2015,10)+QM(qcos(a),QL(25,100))),mS(QM(QL(32,100),f),QM(QL(7,10),f),QM(QL(32,100),f))),DO(.lit=1,.tint=FO));}
      drawMeshO(&M_ICO,mC(2,mT(QI(86),BPLEV+QL(5,10),QL(2015,10)),mS(QL(25,100),QL(45,100)+QM(QL(1,10),qsin(bT*13)),QL(25,100))),DO(.lit=1,.tint=FY));
      static const q32 TP[6][2]={{QL(846,10),QL(1962,10)},{QL(846,10),QL(2046,10)},{QL(1074,10),QL(1962,10)},{QL(1074,10),QL(2046,10)},{QI(90),QI(206)},{QI(102),QI(206)}};
      for(int q=0;q<6;q++){const q32 f=QL(8,10)+QM(QL(25,100),qsin(bT*12+q*QL(19,10)));drawMeshO(&M_ICO,mC(2,mT(TP[q][0],beachH(TP[q][0],TP[q][1])+QL(22,10)+QM(QL(1,10),f),TP[q][1]),mS(QM(QL(13,100),f),QM(QL(26,100),f),QM(QL(13,100),f))),DO(.lit=1,.tint=FO));}}
    /* the DJ's spinning records */
    {static const q32 WH[3]={QL(9,10),QL(9,10),QL(9,10)};for(int s=-1;s<=1;s+=2)part3(mC(2,mT(QI(96)+s*QL(11,10),BPLEV+QL(196,100),QL(1951,10)),mRY(QM(bT,QL(35,10))*s)),0,0,QL(14,100),QL(3,100),QL(1,100),QL(26,100),TX_FLAT,WH);}
  }
  if(df<QI(110)){ /* flags on the fort towers */
    static const q32 FA[3]={QI(1),QL(38,100),QL(72,100)},FB[3]={QL(2,10),QL(82,100),QL(84,100)};
    for(int cx=0;cx<2;cx++)for(int cz=0;cz<2;cz++){const q32 tx=(cx?BFX1:BFX0)+QL(115,100),tz=(cz?BFZ1:BFZ0)+QL(115,100),w=QM(QL(35,100),qsin(QM(bT,QL(23,10))+QI(cx*2)+QI(cz)));
      part3(mC(2,mT(tx,BFLEV+QL(685,100),tz),mRY(M_PI/2+QL(6,10)+w)),0,0,QL(5,10),QL(3,100),QL(6,10),QI(1),TX_FLAT,(cx+cz)&1?FA:FB);}
  }
  for(int i=0;i<nDnc;i++){const Dancer*d=&dnc[i];if(!dOnSki(i)&&hyp2(d->x-CX,d->z-CZ)<QI(70)){setWire(QI(255),QI(140),QI(220));drawDancer(d);}}
  rvBuild();
  if(bRace){setWire(QI(255),QI(80),QI(220));if(bRace==1)drawJGate(0,1);else{const int g=sk[0].gate;for(int i=g;i<NJGT&&i<g+3;i++)drawJGate(i%NJG,i==g);}}
  else if(dp<QI(90)){setWire(QI(170),QI(90),QI(255));drawJGate(0,0);}
  drawSkis();
  drawSeaLife();
  drawMagic();
  drawSea();
}

/* ---- simulation ---- */
static void beachReset(void){bRace=0;nSki=0;bDance=0;mT0=-1;bSeen=0;bBest=0;bBarCd=0;bFireCd=0;for(int i=0;i<nDnc;i++)dnc[i].lineT=0;}
static void beachOff(void){bRace=0;nSki=0;bDance=0;mT0=-1;PL.crouch=0;if(PL.z>QI(WORLD-1)){PL.z=QI(WORLD)-QL(15,10);PL.y=terrainH(PL.x,PL.z);PL.vy=0;}}
static void fmtRace(char*b,size_t n,q32 t){const q32 sec=qmod(t,QI(60));snprintf(b,n,"%d:%s%s",(int)QT((t/60)),sec<QI(10)?"0":"",qstr(sec,1));}
/* half the ravers (every other one on the floor, and a stage dancer) jump on jet skis with you */
static const int RACERS[NSKI-1]={0,2,4,6,8,10};
static void raceStart(void){
  rvBuild();bRace=1;bCount=QL(35,10);bDance=0;pSit=0;skPlace=0;nSki=0;
  static const int SLOT[NSKI]={3,0,1,2,4,5,6};
  for(int i=0;i<NSKI;i++){Ski*k=&sk[nSki++];skiPlace(k,QI(100),QI(218)+SLOT[i]*QL(26,10),M_PI/2);
    if(i){k->dn=RACERS[i-1];k->skill=QL(9,10)+QM(QL(11,100),hash2(i,QT(bT),641));k->lane=QI((i%3)-1);}}
  skiSyncPlayer();PL.pitch=-QL(8,100);
  toast("DJ KOKOS DROPS THE BEAT \xc2\xb7 JET SKI RACE!",0xffff6ad5,QL(26,10));toast("W throttle \xc2\xb7 A/D steer \xc2\xb7 SHIFT boost \xc2\xb7 up the magic river, off the falls",0xffe8e4d2,QI(4));
  dSay(&dnc[nDnc-1],"Six of my dancers against you. Out to sea, up the river, off the falls. GO GO GO!");
  for(int i=0;i<NSKI-1;i++)dSay(&dnc[RACERS[i]],i&1?"Jet ski time!":"See you at the waterfall!");
}
static void raceEnd(void){
  bRace=0;nSki=0;PL.crouch=0;PL.ch=0;PL.x=QI(96);PL.z=QI(WORLD)+QL(165,10);PL.y=beachH(PL.x,PL.z);PL.vx=PL.vz=PL.vy=0;PL.yaw=M_PI;PL.pitch=0;PL.grounded=1;
}
static int skiRank(int i){int r=1;const q32 p=skiProgress(&sk[i]);for(int k=0;k<nSki;k++)if(k!=i&&skiProgress(&sk[k])>p)r++;return r;}
static const char*ORD[8]={"1ST","2ND","3RD","4TH","5TH","6TH","7TH","8TH"};
static void raceUpdate(q32 dt){
  if(!bRace||!nSki)return;
  if(bRace==1){const q32 prev=bCount;bCount-=dt;
    for(int i=0;i<nSki;i++){Ski*k=&sk[i];k->y=seaY(k->x,k->z,NULL);k->spd=0;}
    if(qceil(prev)!=qceil(bCount)&&bCount>0)sndTone(0,QL(14,100),OSC_SQUARE,QI(660),QI(660),QL(8,100),0,0);
    if(bCount<=0){bRace=2;bRaceT=0;sndTone(0,QL(35,100),OSC_SQUARE,QI(1320),QI(1320),QL(9,100),0,0);toast("GO!",0xffff6ad5,QI(1));}
    skiSyncPlayer();return;}
  bRaceT+=dt;
  Ski*p=&sk[0];const int g0=p->gate;
  if(bRace==2&&!p->fin){
    const q32 st=QI(((K[KC_D]||K[KC_RIGHT])?1:0)-((K[KC_A]||K[KC_LEFT])?1:0)),th=(K[KC_W]||K[KC_UP])?QI(1):(K[KC_S]||K[KC_DOWN])?QI(-1):QL(12,100);
    skiStep(p,st,th,K[KC_LSHIFT]||K[KC_RSHIFT]||K[KC_SPACE],dt);skiCheckGate(p,1,bRaceT);
    p->eng-=dt;if(p->eng<=0){p->eng=QL(9,100);const q32 f=QI(70)+p->spd*7+QI((p->air?60:0));sndTone(0,QL(12,100),OSC_SAW,f,QM(f,QL(104,100)),QL(14,1000),0,0);sndNoise(0,QL(1,10),FT_BP,QI(600)+p->spd*40,QI(1),QL(2,100),0,0);}}
  else skiStep(p,0,QL(1,10),0,dt);
  for(int i=1;i<nSki;i++){skiAI(&sk[i],dt);skiCheckGate(&sk[i],0,bRaceT);}
  /* skis bump each other apart */
  for(int i=0;i<nSki;i++)for(int j=i+1;j<nSki;j++){Ski*a=&sk[i],*b=&sk[j];const q32 dx=b->x-a->x,dz=b->z-a->z,d=hyp2(dx,dz);
    if(d<QL(15,10)&&d>QL(1,1000)&&qabs(a->y-b->y)<QI(1)){const q32 push=QM((QL(15,10)-d),QL(5,10));a->x-=QM(QD(dx,d),push);a->z-=QM(QD(dz,d),push);b->x+=QM(QD(dx,d),push);b->z+=QM(QD(dz,d),push);}}
  if(p->gate!=g0){char b[96],t[16];fmtRace(t,sizeof t,bRaceT);
    if(p->fin){const int pl=p->place,pts=pl==1?1000:pl==2?700:pl==3?500:300;score+=QI(pts);const int nb=bBest<=0||bRaceT<bBest;if(nb)bBest=bRaceT;
      snprintf(b,sizeof b,"FINISH %s \xc2\xb7 %s PLACE \xc2\xb7 +%d%s",t,ORD[pl-1],pts,nb?" \xc2\xb7 NEW BEST":"");toast(b,0xffff6ad5,QI(4));
      for(int q=0;q<6;q++)sndTone(q*QL(9,100),QL(2,10),OSC_SQUARE,523*qpow(QL(126,100),QI(q%3))*(q>=3?2:1),523*qpow(QL(126,100),QI(q%3))*(q>=3?2:1),QL(6,100),0,0);
      dSay(&dnc[nDnc-1],pl==1?"FIRST! The whole beach is screaming for you!":"Nice ride! Again? Talk to me any time.");bRace=3;bEndT=0;}
    else if(p->gate%NJG==3)toast("UP THE MAGIC RIVER \xc2\xb7 IT FLOWS UPHILL",0xff2fe6ff,QI(2));
    else if(p->gate%NJG==7)toast("OFF THE FALLS!",0xff2fe6ff,QL(16,10));
    else if(p->gate==NJG){snprintf(b,sizeof b,"LAP 2 \xc2\xb7 %s \xc2\xb7 %s",t,ORD[skiRank(0)-1]);toast(b,0xffff6ad5,QL(16,10));}
    else{snprintf(b,sizeof b,"GATE %d/%d \xc2\xb7 %s \xc2\xb7 %s",p->gate%NJG,NJG,t,ORD[skiRank(0)-1]);toast(b,0xffff6ad5,QL(9,10));}}
  if(bRace==3){bEndT+=dt;if(bEndT>QI(7)){raceEnd();return;}}
  if(bRaceT>QI(240)&&bRace==2){toast("THE RACE TIMED OUT",0xffb9b39a,QI(2));raceEnd();return;}
  skiSyncPlayer();
}
static void beachUpdate(q32 dt){
  bT+=dt;bBarCd=maxd(0,bBarCd-dt);bFireCd=maxd(0,bFireCd-dt);
  const q32 pb=bBeat;dnbUpdate();
  if(!bSeen&&PL.z>QI(WORLD+2)){bSeen=1;score+=QI(100);toast("THE SEA! \xc2\xb7 +100",0xff9fd8ff,QL(24,10));}
  /* waves crashing on the shore near you */
  {const q32 ph=QD(QI(2),QI(9))+QM(bT,QL(45,100))+QM(QL(6,10),qsin(QM(PL.x,QL(31,1000))))+QM(QL(3,10),qsin(QM(PL.x,QL(83,1000))+QL(17,10)));static long last=0;const long k=QT(qfloor(ph));
    if(k!=last){last=k;const q32 d=qabs(PL.z-QI(213));if(d<QI(70))sndNoise(0,QL(17,10),FT_LP,QI(1500),QL(5,10),QM(QL(17,100),clampd(QI(1)-d/70,0,QI(1))),panOf(PL.x,QI(213)),QI(240));}}
  if(PL.z>QI(WORLD)&&hyp2(PL.vx,PL.vz)>QI(1)){const q32 dep=seaY(PL.x,PL.z,NULL)-beachH(PL.x,PL.z);
    if(dep>QL(8,100)&&frand()<dt*14)addPart((Part){.k=0,.x=PL.x+rnd(-QL(3,10),QL(3,10)),.y=PL.y+dep,.z=PL.z+rnd(-QL(3,10),QL(3,10)),.vx=rnd(QI(-1),QI(1))+QM(PL.vx,QL(2,10)),.vy=rnd(QI(1),QL(25,10)),.vz=rnd(QI(-1),QI(1))+QM(PL.vz,QL(2,10)),.life=QL(5,10),.max=QL(5,10),.size=QL(5,100),.col={QL(75,100),QL(9,10),QI(1)},.hasCol=1});
    if(dep>QL(8,100)&&frand()<dt*3)sndNoise(0,QL(18,100),FT_BP,QI(1200),QL(8,10),QL(6,100),0,QI(600));}
  /* fire */
  if(hyp2(PL.x-QI(86),PL.z-QL(2015,10))<QI(60)){
    if(frand()<dt*3)addPart((Part){.k=1,.x=QI(86)+rnd(-QL(2,10),QL(2,10)),.y=BPLEV+QL(12,10),.z=QL(2015,10)+rnd(-QL(2,10),QL(2,10)),.vx=rnd(-QL(1,10),QL(1,10)),.vy=rnd(QL(6,10),QI(1)),.vz=rnd(-QL(1,10),QL(1,10)),.life=QL(24,10),.max=QL(24,10),.size=rnd(QL(15,100),QL(25,100)),.rot=rnd(0,TAU),.rv=QL(3,10),.grow=QL(8,10)});
    if(frand()<dt*4)addPart((Part){.k=3,.x=QI(86)+rnd(-QL(3,10),QL(3,10)),.y=BPLEV+QL(8,10),.z=QL(2015,10)+rnd(-QL(3,10),QL(3,10)),.vx=rnd(-QL(4,10),QL(4,10)),.vy=rnd(QL(15,10),QI(3)),.vz=rnd(-QL(4,10),QL(4,10)),.life=QL(9,10),.max=QL(9,10),.size=QL(3,100)});}
  /* dancers chat when you come close */
  for(int i=0;i<nDnc;i++){Dancer*d=&dnc[i];d->lineT=maxd(0,d->lineT-dt);
    if(d->lineT<=0&&hyp2(PL.x-d->x,PL.z-d->z)<QL(32,10)&&qabs(PL.y-d->y)<QI(2)&&frand()<QM(dt,QL(12,100)))dSay(d,DLINES[QT(qfloor(frand()*NDL))]);}
  /* you, dancing */
  if(bDance){if(K[KC_W]||K[KC_A]||K[KC_S]||K[KC_D]||K[KC_UP]||K[KC_DOWN]||PL.jumpBuf>0)bDance=0;
    else if(qfloor(bBeat)!=qfloor(pb)&&bBeat>pb){PL.landDip=QL(16,100);score+=QI(2);bDanceN+=QI(1);PL.stam=mind(QI(100),PL.stam+QI(4));
      if(qmod(bDanceN,QI(32))==0)toast("THE FLOOR IS YOURS \xc2\xb7 +64",0xffff6ad5,QL(16,10));}}
  seaLifeUpdate(dt);
  raceUpdate(dt);
}
static int onFloor(void){return PL.x>QL(918,10)&&PL.x<QL(1002,10)&&PL.z>QI(197)&&PL.z<QL(2032,10)&&PL.y>BPLEV;}
static int beachTarget(q32 best){
  pTgtB=-1;
  if(bRace==1){snprintf(pPrompt,sizeof pPrompt,"get ready\xe2\x80\xa6 %d",(int)QT(qceil(bCount)));return 1;}
  if(bRace){pPrompt[0]=0;return 1;}
  if(bDance){snprintf(pPrompt,sizeof pPrompt,"*F* stop dancing \xc2\xb7 or just walk off");pTgtB=BS_DANCE;return 1;}
  if(PL.z<QI(WORLD-6))return 0;
  const q32 fx=qsin(PL.yaw),fz=qcos(PL.yaw);
  static const q32 SP[3][3]={{QI(96),QL(1973,10),QL(16,10)},{QL(1296,10),QI(200),QL(12,10)},{QI(86),QL(2015,10),QL(25,10)}};
  q32 bs=best;int bk=-1;
  for(int i=0;i<3;i++){const q32 dx=SP[i][0]-PL.x,dz=SP[i][1]-PL.z,d=hyp2(dx,dz),e=d-SP[i][2];if(e>QL(9,10))continue;const q32 al=d>QL(1,100)?QD((QM(dx,fx)+QM(dz,fz)),d):QI(1);if(al<QL(2,10)&&e>QL(3,10))continue;
    const q32 sc=e-QL(5,10)+(QI(1)-al);if(sc<bs){bs=sc;bk=i;}}
  for(int i=0;i<nDnc;i++){const Dancer*d=&dnc[i];const q32 dx=d->x-PL.x,dz=d->z-PL.z,dd=hyp2(dx,dz);if(dd>QL(21,10)||qabs(d->y-PL.y)>QL(12,10))continue;const q32 al=dd>QL(1,100)?QD((QM(dx,fx)+QM(dz,fz)),dd):QI(1);if(al<QL(35,100))continue;
    const q32 sc=dd-QL(8,10)+QM((QI(1)-al),QL(12,10));if(sc<bs){bs=sc;bk=BS_DANCER+i;}}
  {const int k=seaLifeTarget(&bs);if(k>=0)bk=BS_SL+k;}
  if(bk<0&&onFloor()&&best>QL(6,10))bk=BS_FLOOR;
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
    case BS_BAR:if(bBarCd<=0){bBarCd=QI(12);PL.hp=QI(100);PL.stam=QI(100);score+=QI(5);sndPour();toast("A COCONUT COCKTAIL \xc2\xb7 TINY UMBRELLA INCLUDED",0xffffd27a,QL(22,10));
        for(int i=0;i<nDnc;i++)if(dnc[i].style==6)dSay(&dnc[i],"Coconut, pineapple, a tiny umbrella. Na zdorovya!");}break;
    case BS_FIRE:if(bFireCd<=0){bFireCd=QI(8);PL.hp=mind(QI(100),PL.hp+QI(15));toast("WARM. THE FIRE CRACKLES IN TIME WITH THE BASS.",0xffffb060,QI(2));
        for(int i=0;i<8;i++)addPart((Part){.k=3,.x=QI(86),.y=BPLEV+QL(8,10),.z=QL(2015,10),.vx=rnd(QI(-1),QI(1)),.vy=rnd(QI(2),QI(4)),.vz=rnd(QI(-1),QI(1)),.life=QI(1),.max=QI(1),.size=QL(4,100)});}break;
    case BS_FLOOR:bDance=1;bDanceN=0;toast("YOU DANCE. NOBODY IS FILMING. PROBABLY.",0xffff6ad5,QI(2));break;
    case BS_DANCE:bDance=0;break;
    default:if(k>=BS_SL&&k<BS_SL+nSl){SeaLife*c=&sl[k-BS_SL];score+=QI(3);
        if(c->k==SL_CRAB){c->flee=QL(15,10);c->tx=c->x+(c->x-PL.x)*2;c->tz=c->z+(c->z-PL.z)*2;toast(frand()<QL(5,10)?"THE CRAB WAVES A CLAW AT YOU":"THE CRAB SCUTTLES OFF SIDEWAYS",0xffffb060,QL(16,10));}
        else{c->leg=QI(1);c->t=QI(8);sndTone(0,QL(25,100),OSC_SAW,QI(300),QI(260),QL(4,100),0,0);toast("THE FLAMINGO STANDS ON ONE LEG, UNIMPRESSED",0xffff8ab8,QL(18,10));}break;}
      if(k>=BS_DANCER&&k<BS_DANCER+nDnc){Dancer*d=&dnc[k-BS_DANCER];
        if(d->style==5)dSay(d,"Wanna race the jet skis? Press F on my booth and I'll drop the beat.");
        else{score+=QI(5);sndNoise(0,QL(5,100),FT_BP,QI(1500),QI(1),QL(25,100),0,0);dSay(d,DLINES[QT(qfloor(frand()*NDL))]);toast("HIGH FIVE +5",0xffff6ad5,QI(1));}}}
}
static void updatePeace(q32 dt){
  peaceT+=dt;
  for(int i=0;i<nPth;i++){PThing*t=&pth[i];t->wet=maxd(0,t->wet-dt);t->cd=maxd(0,t->cd-dt);
    if(t->k==PK_COOP){t->aux=mind(QI(4),t->aux+dt/22);}
    else if(t->k==PK_CAT)t->aux=maxd(0,t->aux-dt);
    else{const q32 rate=(t->wet>0?QL(32,10):QI(1))/(t->k==PK_TREE?55:t->k==PK_BUSH?40:48);for(int s=0;s<t->ns;s++)if(t->gr[s]<QL(12,10))t->gr[s]=mind(QL(12,10),t->gr[s]+QM(QM(rate,dt),(QL(7,10)+QM(QL(6,10),hash2(i,s,31)))));}}
  /* gardeners: walk to a plant, work it, sometimes chat */
  for(int i=0;i<nGard;i++){Gard*g=&gard[i];g->t+=dt;g->lineT=maxd(0,g->lineT-dt);
    const q32 pd=hyp2(PL.x-g->x,PL.z-g->z);
    if(g->st==3){g->yaw+=QM(wrapA(g->talkYaw-g->yaw),mind(QI(1),dt*6));if(g->t>QL(45,10)){g->st=1;g->t=QI(5);}continue;}
    if(g->st==0){const q32 dx=g->tx-g->x,dz=g->tz-g->z,d=hyp2(dx,dz);
      if(d<QL(25,100)){g->st=1;g->t=0;if(g->target>=0){const PThing*t=&pth[g->target];g->yaw=qatan2(t->x-g->x,t->z-g->z);}}
      else{const q32 sp=QL(12,10);g->x+=QM(QM(QD(dx,d),sp),dt);g->z+=QM(QM(QD(dz,d),sp),dt);g->yaw+=QM(wrapA(qatan2(dx,dz)-g->yaw),mind(QI(1),dt*5));g->walk+=QM(QM(dt,sp),QL(26,10));}}
    else if(g->st==1){
      if(g->target>=0&&g->tool==1&&pth[g->target].k!=PK_HIVE){PThing*t=&pth[g->target];t->wet=maxd(t->wet,QI(20));
        if(frand()<dt*12){const q32 fx=qsin(g->yaw),fz=qcos(g->yaw);addPart((Part){.k=0,.x=g->x+QM(fx,QL(75,100)),.y=terrainH(g->x,g->z)+QL(6,10),.z=g->z+QM(fz,QL(75,100)),.vx=QM(fx,QL(8,10)),.vy=-QL(5,10),.vz=QM(fz,QL(8,10)),.life=QL(5,10),.max=QL(5,10),.size=QL(3,100),.col={QL(4,10),QL(65,100),QI(1)},.hasCol=1});}}
      if(g->tool==0&&g->target>=0&&frand()<dt*3){const q32 fx=qsin(g->yaw),fz=qcos(g->yaw);const q32 x=g->x+QM(fx,QL(12,10)),z=g->z+QM(fz,QL(12,10));
        addPart((Part){.k=0,.x=x,.y=terrainH(x,z)+QL(25,100),.z=z,.vx=rnd(-QL(4,10),QL(4,10)),.vy=rnd(QL(6,10),QL(13,10)),.vz=rnd(-QL(4,10),QL(4,10)),.life=QL(5,10),.max=QL(5,10),.size=QL(4,100),.rot=rnd(0,TAU)});}
      if(g->t>QI(8)+hash2(i,QT(peaceT),5)*6){
        /* next job in the same plot */
        int cand[64],nc=0;for(int k=0;k<nPth&&nc<64;k++){const PThing*t=&pth[k];if(t->plot==g->plot&&(t->k==PK_TREE||t->k==PK_BUSH||t->k==PK_BED||t->k==PK_HIVE||t->k==PK_TABLE))cand[nc++]=k;}
        if(nc){g->target=cand[QT(qfloor(frand()*nc))];const PThing*t=&pth[g->target];q32 ax=g->x-t->x,az=g->z-t->z;q32 l=hyp2(ax,az);if(l<QL(1,100)){ax=QI(1);az=0;l=QI(1);}
          const q32 rd=t->r+(t->k==PK_TREE?QL(3,10):QL(55,100));g->tx=t->x+QM(QD(ax,l),rd);g->tz=t->z+QM(QD(az,l),rd);g->st=0;g->t=0;
          g->tool=t->k==PK_TREE?2:t->k==PK_BED?(frand()<QL(5,10)?0:1):t->k==PK_BUSH?(frand()<QL(5,10)?1:2):2;}}
    }
    if(g->st!=3&&pd<QI(3)&&g->lineT<=0&&frand()<QM(dt,QL(15,100))){g->st=3;g->t=QI(2);g->talkYaw=qatan2(PL.x-g->x,PL.z-g->z);
      if(!g->met){char b[160];snprintf(b,sizeof b,"Hey, I'm \"%s\". %s",GNAME[g->name],GLINES[(int)QT(qfloor(frand()*NGL))]);pSay(g,b);g->met=1;if(g->want<0)gWant(g);}
      else pSay(g,GLINES[QT(qfloor(frand()*NGL))]);}
  }
  /* hens wander, peck, and scatter from you */
  for(int i=0;i<nHens;i++){Hen*h=&hens[i];h->t-=dt;h->flee=maxd(0,h->flee-dt);const q32 pd=hyp2(PL.x-h->x,PL.z-h->z);
    if(pd<QL(18,10)&&h->flee<=0){const q32 k=QD(QI(3),maxd(pd,QL(1,10)));h->tx=h->x+QM((h->x-PL.x),k);h->tz=h->z+QM((h->z-PL.z),k);h->flee=QL(9,10);if(frand()<QL(4,10))sndTone(0,QL(8,100),OSC_SAW,QI(700),QI(900),QL(3,100),0,0);}
    const q32 dx=h->tx-h->x,dz=h->tz-h->z,d=hyp2(dx,dz);
    if(d>QL(1,10)){const q32 sp=h->flee>0?QL(26,10):QL(6,10);h->x+=QM(QD(dx,d),mind(d,QM(sp,dt)));h->z+=QM(QD(dz,d),mind(d,QM(sp,dt)));h->yaw+=QM(wrapA(qatan2(dx,dz)-h->yaw),mind(QI(1),dt*8));h->walk+=QM(dt,sp)*9;h->peck=0;}
    else{h->peck+=dt;if(h->t<=0){const Plot*p=&plots[h->plot];plotFrame(h->plot);q32 nx,nz;lw(rnd(-p->hx+QL(15,10),p->hx-QL(15,10)),rnd(-p->hz+QL(15,10),p->hz-QL(15,10)),&nx,&nz);
      h->tx=h->x+clampd(nx-h->x,QI(-3),QI(3));h->tz=h->z+clampd(nz-h->z,QI(-3),QI(3));h->t=rnd(QI(2),QI(6));}}
  }
  /* visiting dachas */
  for(int i=0;i<nPlots;i++){Plot*p=&plots[i];if(p->visited)continue;const q32 dx=PL.x-p->x,dz=PL.z-p->z,lx=QM(qcos(p->yaw),dx)-QM(qsin(p->yaw),dz),lz=QM(qsin(p->yaw),dx)+QM(qcos(p->yaw),dz);
    if(qabs(lx)<p->hx&&qabs(lz)<p->hz){p->visited=1;score+=QI(50);char b[80];snprintf(b,sizeof b,"%s \xc2\xb7 +50",p->n);toast(b,0xff7dff8a,QL(24,10));}}
  /* summer sounds and a slow heal */
  birdT-=dt;if(birdT<=0){birdT=rnd(QL(8,10),QL(35,10));sndChirp(rnd(QI(-1),QI(1)));}
  PL.hp=mind(QI(100),PL.hp+QM(dt,QL(15,10)));
  if(pSit){PL.stam=mind(QI(100),PL.stam+dt*30);PL.hp=mind(QI(100),PL.hp+dt*4);swingT+=dt;}
  for(int i=0;i<nPth;i++){const PThing*t=&pth[i];if(t->k!=PK_TABLE)continue;if(hyp2(t->x-PL.x,t->z-PL.z)<QI(30)&&frand()<QM(dt,QL(25,10)))
    addPart((Part){.k=1,.x=t->x+t->sp[0][0],.y=t->y+QL(13,10),.z=t->z+t->sp[0][2],.vx=rnd(-QL(5,100),QL(5,100)),.vy=rnd(QL(3,10),QL(5,10)),.vz=rnd(-QL(5,100),QL(5,100)),.life=QI(2),.max=QI(2),.size=rnd(QL(4,100),QL(7,100)),.rot=rnd(0,TAU),.rv=QL(3,10),.grow=QL(6,10)});}
  critUpdate(dt);
  beachUpdate(dt);
  afUpdate(dt);
  mcUpdate(dt);
  muUpdate(dt);
  peaceTarget();
}

/* ---- drawing ---- */
static void drawProduceO(const PThing*t,int i);
static void drawProduce(const PThing*t,int i){lushFur(LC_FRUIT);drawProduceO(t,i);lushFur(0);}
static void drawProduceO(const PThing*t,int i){
  const ItemDef*d=&ITM[t->it];const q32 g=t->gr[i];if(g<QL(2,10))return;
  const q32 k=clampd(QD((g-QL(45,100)),QL(55,100)),0,QI(1)),s=QM(d->sz,(QL(45,100)+QM(QL(55,100),mind(QI(1),g))));
  const q32 col[3]={d->g[0]+QM((d->c[0]-d->g[0]),k),d->g[1]+QM((d->c[1]-d->g[1]),k),d->g[2]+QM((d->c[2]-d->g[2]),k)};
  const q32 x=t->x+t->sp[i][0],y=t->y+t->sp[i][1],z=t->z+t->sp[i][2];
  if(t->it==IT_SEEDS){drawMeshO(&M_PSUN,mC(3,mT(x,y,z),mRY(t->aux+M_PI),mS(s,s,s)),DO());return;}
  if(t->it==IT_CARROT){drawMeshO(&M_PCONE,mC(2,mT(x,y+QM(s,QL(3,10)),z),mS(s,QM(s,QL(22,10)),s)),DO(.tint=col));return;}
  const Mesh*m=s<QL(6,100)?&M_OCTA:&M_ICO;const q32 ay=d->ay;
  M34 Mw=mC(2,mT(x,y-(ay>QL(15,10)?QM(QM(s,ay),QL(5,10)):0)+(t->k==PK_BED&&ay<QI(1)?QM(QM(s,ay),QL(6,10)):0),z),mS(s,QM(s,ay),s));
  if(t->it==IT_PEAR)Mw=mC(2,mT(x,y-QM(s,QL(3,10)),z),mS(s,QM(s,ay),s));
  drawMeshO(m,Mw,DO(.tint=col));
}
static void drawGardener(const Gard*g){
  const q32 gy=terrainH(g->x,g->z),walking=QI(g->st==0),ph=g->walk,amp=QI(walking?1:0),tt=QM(peaceT,QI(1))+g->x;
  int tool=g->tool;q32 bend=0,armL=0,armR=0,armRz=0;
  if(g->st==1){if(tool==0){const q32 s=maxd(0,qsin(QM(tt,QL(36,10))));bend=QL(3,10)+QM(QL(25,100),s);armL=armR=-QI(1)-QM(QL(9,10),s);}
    else if(tool==1){bend=QL(15,100);armR=-QL(9,10);armL=-QL(2,10);}
    else{bend=-QL(1,10);armL=-QL(7,10);armR=-QL(26,10)+QM(QL(3,10),qsin(QM(tt,QL(23,10))));}}
  else if(g->st==3){armR=-QL(7,10)+QM(QL(35,100),qsin(tt*5));armRz=QL(2,10);armL=QL(1,10);}
  const M34 root=mC(2,mT(g->x,gy,g->z),mRY(g->yaw));
  const M34 hips=mMul(root,mT(0,QL(95,100)+QM(QM(qabs(qsin(ph)),QL(4,100)),amp),0));
  const M34 torso=mMul(hips,mRX(QM(QL(6,100),amp)+bend));
  setWire(QI(120),QI(255),QI(160));
  static const q32 Wt[3]={QI(1),QI(1),QI(1)},SK[3]={QL(105,100),QL(92,100),QL(85,100)},BO[3]={QL(45,100),QL(4,10),QL(36,100)};
  const q32*sh=SHIRTS[g->shirt];
  part3(torso,0,QL(3,10),0,QL(42,100),QL(6,10),QL(24,100),TX_FLAT,sh);
  const M34 head=mMul(torso,mT(0,QL(72,100),QL(2,100)));part3(head,0,0,0,QL(2,10),QL(22,100),QL(22,100),TX_SKIN,SK);
  static const q32 HC[4][3]={{QL(9,10),QL(86,100),QL(72,100)},{QL(4,10),QL(46,100),QL(3,10)},{QL(86,100),QL(24,100),QL(2,10)},{QL(3,10),QL(3,10),QL(32,100)}};
  if(g->hat==0){part3(head,0,QL(1,10),0,QL(42,100),QL(3,100),QL(42,100),TX_FLAT,HC[0]);part3(head,0,QL(16,100),0,QL(24,100),QL(1,10),QL(24,100),TX_FLAT,HC[0]);}
  else if(g->hat==1){part3(head,0,QL(1,10),0,QL(24,100),QL(1,10),QL(25,100),TX_OLIVE,Wt);part3(head,0,QL(8,100),QL(15,100),QL(22,100),QL(3,100),QL(14,100),TX_OLIVE,Wt);}
  else if(g->hat==2)part3(head,0,QL(9,100),0,QL(23,100),QL(8,100),QL(24,100),TX_FLAT,HC[2]);
  for(int side=-1;side<=1;side+=2){
    const q32 q=ph+(side>0?0:M_PI),a=QM(QM(qsin(q),QL(75,100)),amp),kneel=g->st==1&&tool==0?QL(2,10):0;
    const M34 hip=mMul(hips,mC(2,mT(side*QL(12,100),0,0),mRX(-a+kneel)));part3(hip,0,-QL(22,100),0,QL(17,100),QL(46,100),QL(18,100),TX_CAMO,Wt);
    const M34 knee=mMul(hip,mC(2,mT(0,-QL(45,100),0),mRX(QM(QM(maxd(0,qsin(q-QL(13,10))),QL(11,10)),amp))));part3(knee,0,-QL(21,100),0,QL(15,100),QL(44,100),QL(16,100),TX_CAMO,Wt);part3(knee,0,-QL(45,100),QL(5,100),QL(16,100),QL(1,10),QL(28,100),TX_DRONE,BO);
    const q32 arm=side>0?armR:armL,sw=walking?QM(-qsin(q),QL(55,100)):0;
    const M34 shd=mMul(torso,mC(3,mT(side*QL(27,100),QL(55,100),0),mRX(arm+sw),mRZ(side*(-QL(8,100)-(side>0?armRz:0)))));part3(shd,0,-QL(12,100),0,QL(13,100),QL(26,100),QL(13,100),TX_FLAT,sh);
    const M34 el=mMul(shd,mC(2,mT(0,-QL(26,100),0),mRX(g->st==1&&tool==2?0:-QL(25,100))));part3(el,0,-QL(14,100),0,QL(1,10),QL(28,100),QL(1,10),TX_SKIN,SK);
    const M34 hand=mMul(el,mT(0,-QL(3,10),0));
    if(side>0){if(tool==0&&g->st!=3)drawMesh(&M_PHOE,mMul(hand,mC(2,mRX(M_PI/2+QL(2,10)),mT(0,-QL(7,10),0))));
      else if(tool==1)drawMesh(&M_PCAN,mMul(hand,mC(2,mT(0,-QL(2,10),0),mRX(g->st==1?QL(6,10):0))));}
    else if(tool==2&&g->st!=0)part3(hand,0,-QL(5,100),QL(5,100),QL(18,100),QL(12,100),QL(24,100),TX_HAY,Wt);
  }
}
static void drawHen(const Hen*h){
  static const q32 HC[3][3]={{QL(95,100),QL(93,100),QL(88,100)},{QL(7,10),QL(42,100),QL(2,10)},{QL(3,10),QL(26,100),QL(24,100)}},RD[3]={QL(9,10),QL(12,100),QL(1,10)},YL[3]={QI(1),QL(75,100),QL(2,10)};
  const q32 gy=terrainH(h->x,h->z),bob=QM(qabs(qsin(h->walk)),QL(3,100)),pk=h->peck>0?QM(maxd(0,qsin(h->peck*7)),QL(6,10)):0;
  const M34 root=mC(2,mT(h->x,gy+QL(2,10)+bob,h->z),mRY(h->yaw));
  part3(root,0,0,0,QL(2,10),QL(18,100),QL(3,10),TX_FLAT,HC[h->col]);part3(root,0,QL(6,100),-QL(17,100),QL(14,100),QL(16,100),QL(8,100),TX_FLAT,HC[h->col]);
  const M34 nk=mMul(root,mC(2,mT(0,QL(8,100),QL(12,100)),mRX(pk)));part3(nk,0,QL(12,100),QL(4,100),QL(11,100),QL(13,100),QL(11,100),TX_FLAT,HC[h->col]);part3(nk,0,QL(2,10),QL(4,100),QL(3,100),QL(5,100),QL(8,100),TX_FLAT,RD);part3(nk,0,QL(12,100),QL(12,100),QL(4,100),QL(3,100),QL(6,100),TX_FLAT,YL);
  part3(root,-QL(5,100),-QL(15,100),0,QL(2,100),QL(12,100),QL(2,100),TX_FLAT,YL);part3(root,QL(5,100),-QL(15,100),0,QL(2,100),QL(12,100),QL(2,100),TX_FLAT,YL);
}
static void drawCat(const PThing*t){
  static const q32 C[3][3]={{QL(95,100),QL(6,10),QL(25,100)},{QL(45,100),QL(45,100),QL(48,100)},{QL(12,100),QL(1,10),QL(1,10)}};const q32*c=C[t->it%3];
  const q32 wag=QM(qsin(QM(peaceT,(t->aux>0?QI(7):QL(15,10)))+t->ph),QL(5,10)),pur=t->aux>0?QM(qsin(peaceT*30),QL(1,100)):0;
  const M34 root=mC(2,mT(t->x,t->y+QL(11,100)+pur,t->z),mRY(t->ph));
  part3(root,0,0,0,QL(22,100),QL(2,10),QL(4,10),TX_FLAT,c);const M34 hd=mMul(root,mT(0,QL(12,100),QL(22,100)));part3(hd,0,0,0,QL(18,100),QL(15,100),QL(14,100),TX_FLAT,c);
  part3(hd,-QL(6,100),QL(1,10),0,QL(4,100),QL(6,100),QL(3,100),TX_FLAT,c);part3(hd,QL(6,100),QL(1,10),0,QL(4,100),QL(6,100),QL(3,100),TX_FLAT,c);
  part3(mMul(root,mC(2,mT(0,0,-QL(2,10)),mRY(wag))),0,QL(2,100),-QL(18,100),QL(4,100),QL(4,100),QL(34,100),TX_FLAT,c);
}
static void drawPeace(void){
  if(!peace)return;
  for(int i=0;i<nPth;i++){const PThing*t=&pth[i];const q32 dc=hyp2(t->x-CX,t->z-CZ);if(dc>QI(60))continue;
    if(t->k==PK_TREE||t->k==PK_BUSH||t->k==PK_BED){setWire(QI(255),QI(140),QI(90));lShade=lcAt(t->x,t->z);for(int s=0;s<t->ns;s++)drawProduce(t,s);lShade=256;}
    else if(t->k==PK_HIVE&&dc<QI(30)){setWire(QI(255),QI(220),QI(80));static const q32 BY[3]={QI(1),QL(8,10),QL(1,10)};for(int b=0;b<6;b++){const q32 a=QM(peaceT,(QL(15,10)+b*QL(3,10)))+b*QL(11,10)+t->ph;
        drawMeshO(&M_OCTA,mC(2,mT(t->x+QM(qsin(a),QL(7,10)),t->y+QI(1)+QM(QL(3,10),qsin(QM(a,QL(17,10)))),t->z+QM(qcos(QM(a,QL(13,10))),QL(7,10))),mS(QL(25,1000),QL(2,100),QL(25,1000))),DO(.tint=BY));}
      if(t->cd<=0)drawMesh(&M_PJAR,mT(t->x,t->y+QL(92,100),t->z));}
    else if(t->k==PK_COOP&&t->aux>=QI(1)){static const q32 EG[3]={QL(96,100),QL(92,100),QL(82,100)};for(int e=0;e<QT(t->aux);e++)drawMeshO(&M_ICO,mC(2,mT(t->x-QL(3,10)+e*QL(18,100),t->y+QL(37,100),t->z-QL(25,100)),mS(QL(35,1000),QL(45,1000),QL(35,1000))),DO(.tint=EG));}
    else if(t->k==PK_CAT&&dc<QI(40)){setWire(QI(255),QI(200),QI(120));lushFur(LC_FUR);drawCat(t);lushFur(0);}
    else if(t->k==PK_SWING&&dc<QI(40)){setWire(QI(255),QI(200),QI(120));const q32 sw=pSit==2&&hyp2(PL.x-t->x,PL.z-t->z)<QL(5,10)?QM(qsin(QM(swingT,QL(18,10))),QL(35,100)):QM(qsin(QM(peaceT,QL(7,10))+t->ph),QL(5,100));static const q32 WD[3]={QL(7,10),QL(58,100),QL(44,100)},CU[3]={QL(95,100),QL(85,100),QL(6,10)};
      const M34 piv=mC(3,mT(t->x,t->y+QL(22,10),t->z),mRY(t->aux),mRX(sw));part3(piv,0,-QL(175,100),0,QL(16,10),QL(6,100),QL(45,100),TX_PLANK,WD);part3(piv,0,-QL(145,100),QL(2,10),QL(16,10),QL(6,10),QL(6,100),TX_PLANK,WD);part3(piv,0,-QL(168,100),-QL(2,100),QL(15,10),QL(6,100),QL(4,10),TX_FLAT,CU);
      for(int s=-1;s<=1;s+=2)part3(piv,s*QL(78,100),-QL(88,100),0,QL(2,100),QL(175,100),QL(2,100),TX_FLAT,WD);}
  }
  lushFur(LC_FUR);drawCritters();lushFur(0);
  for(int i=0;i<nGard;i++)if(hyp2(gard[i].x-CX,gard[i].z-CZ)<QI(70)){lShade=lcAt(gard[i].x,gard[i].z);drawGardener(&gard[i]);}lShade=256;
  lushFur(LC_FUR);setWire(QI(255),QI(240),QI(200));for(int i=0;i<nHens;i++)if(hyp2(hens[i].x-CX,hens[i].z-CZ)<QI(50))drawHen(&hens[i]);lushFur(0);
  drawBeach();afDraw();
  mcDraw();
  muDraw();
  sgDraw();tgDraw();
}

/* =====================================================================
 *  THE SOUTH COAST (PEACE, C only). Past the south edge (z < 0, SOUTH on
 *  the compass) the land drops to a harbour town with a Monaco-style
 *  street circuit: the start/finish straight with the pits and a
 *  grandstand, Sainte Devote, the climb up Beau Rivage, Massenet and
 *  Casino Square, down Mirabeau to the Grand Hotel hairpin, Portier, the
 *  tunnel along the sea, the chicane, Tabac, the swimming pool esses,
 *  La Rascasse and Anthony Noghes. The harbour is full of yachts; the
 *  palace sits on the Rock. Six F1 cars run on soft tyres: five AI
 *  drivers lap all day, the sixth is yours (F in its pit box), and the
 *  race marshal starts a 3-lap Grand Prix with five red lights.
 *  Everything static goes into the PEACE lists and the colliders into
 *  their own grid (mcgrid), so war frames do not change.
 * ===================================================================== */
#define MCX1 192
#define MCZ1 330
#define MCGS 2
#define MCGW (MCX1/MCGS+1)
#define MCGD (MCZ1/MCGS+1)
#define MCNM 1400
#define MCHW QL(55,10)          /* half width of the road */
#define MCNC 6                  /* cars: 0 is yours */
#define MCLAPS 3
static q32 mcHg[MCGW*MCGD],mcGu[MCGW*MCGD];static int mcGridOK=0,mcBuilt=0;
static q32 mcX[MCNM],mcZ[MCNM],mcY[MCNM],mcTX[MCNM],mcTZ[MCNM],mcK[MCNM],mcV[MCNM],mcRL[MCNM];
static uint8_t mcSec[MCNM],mcTun[MCNM];
static int mcN=0,mcS0=0;static q32 mcLen=QI(1),mcDS=QI(1),mcS0p=0;
static const short MCP[][2]={{40,-240},{40,-200},{40,-165},{41,-140},{46,-127},{58,-119},{80,-104},{102,-88},{116,-76},{124,-66},{126,-56},{132,-48},{140,-47},{146,-53},
  {146,-66},{145,-84},{144,-106},{144,-120},{147,-130},{153,-133},{159,-129},{161,-120},{161,-108},{164,-100},{172,-97},{178,-102},{180,-114},{180,-140},
  {178,-175},{174,-210},{166,-238},{154,-256},{142,-266},{134,-272},{124,-271},{112,-268},{100,-270},{90,-266},{82,-272},{72,-272},{66,-266},{60,-270},
  {54,-276},{47,-273},{44,-264},{41,-252}};
#define MCNP ((int)(sizeof MCP/sizeof MCP[0]))
static const uint8_t MCPS[MCNP]={0,0,0,0,1,1,2,2,2,3,3,4,4,5,5,5,5,6,6,6,6,7,7,7,7,8,8,9,9,9,9,9,10,10,10,11,11,12,12,12,12,12,13,13,14,14};
static const char*MCSN[15]={"START / FINISH","SAINTE DEVOTE","BEAU RIVAGE","MASSENET","CASINO SQUARE","MIRABEAU","GRAND HOTEL HAIRPIN","MIRABEAU BAS","PORTIER","THE TUNNEL",
  "NOUVELLE CHICANE","TABAC","SWIMMING POOL","LA RASCASSE","ANTHONY NOGHES"};
typedef struct{q32 x,z,y,yaw,v,steer,sIn,s,u,tu,skill,rpm,tw,tt,skid,pitch,roll,alat,lapT,best,last,finT,engT,skidT,wallCd,shift,pn;int hint,gear,lap,fin,place,parked;}F1;
static F1 mcc[MCNC];
static const q32 MCLIV[MCNC][3]={{QI(1),QL(80,100),QL(4,100)},{QL(80,100),QL(5,100),QL(8,100)},{QL(78,100),QL(80,100),QL(83,100)},{QI(1),QL(48,100),0},{QL(8,100),QL(13,100),QL(42,100)},{0,QL(45,100),QL(30,100)}};
static const q32 MCHEL[MCNC][3]={{QL(15,100),QL(60,100),QI(1)},{QI(1),QI(1),QI(1)},{QL(1,10),QL(1,10),QL(12,100)},{QL(2,10),QL(55,100),QI(1)},{QI(1),QL(85,100),QL(1,10)},{QI(1),QI(1),QI(1)}};
static const char*MCDN[MCNC]={"YOU","MARCHETTI","BRANDT","OKAFOR","NAKAMURA","VASQUEZ"};
static const q32 MCSK[MCNC]={QI(1),QL(95,100),QL(93,100),QL(96,100),QL(91,100),QL(94,100)};
static int mcIn=0,mcRace=0,mcSeen=0,mcLit=0,mcPlace=0,mcLapOn=0,mcFar=0,mcPH=-1,mcPedOn=0;
static q32 mcT=0,mcRT=0,mcGoT=0,mcRaceT=0,mcEndT=0,mcBest=0,mcCY=0,mcSplashT=0,mcBumpT=0,mcPS=0,mcPU=0;
static q32 mcMX,mcMZ,mcMY,mcMYaw;   /* the race marshal */
static Mesh M_F1B,M_F1C,M_F1W;

static Col3 mcol(int tex,int r,int g,int b){const q32*A=LUSHC[tex];return CL(QD(QI(r),maxd(QI(8),A[0])),QD(QI(g),maxd(QI(8),A[1])),QD(QI(b),maxd(QI(8),A[2])));}
static void mcAdd(MB*mb){addStaticTo(mb,I3,&PSTv,&nPST,&capPST);}
static void mcAddCol(Coll k){
  if(nCols==capCols){capCols=capCols?capCols*2:256;cols=realloc(cols,sizeof(Coll)*capCols);}
  const int id=nCols;k.pc=1;cols[nCols++]=k;
  const q32 rad=(k.k?hyp2(k.hx,k.hz):k.r)+QL(12,10);
  const int x0=clampi(QT(qfloor((k.x-rad)/CG)),0,MCGX-1),x1=clampi(QT(qfloor((k.x+rad)/CG)),0,MCGX-1);
  const int z0=clampi(-1-QT(qfloor((k.z+rad)/CG)),0,MCGZ-1),z1=clampi(-1-QT(qfloor((k.z-rad)/CG)),0,MCGZ-1);
  for(int z=z0;z<=z1;z++)for(int x=x0;x<=x1;x++){IList*l=&mcgrid[z*MCGX+x];if(l->n==l->cap){l->cap=l->cap?l->cap*2:8;l->v=realloc(l->v,sizeof(int)*l->cap);}l->v[l->n++]=id;}
}
static void mcBoxCol(q32 x,q32 z,q32 hx,q32 hz,q32 yaw,q32 top){mcAddCol((Coll){.k=1,.x=x,.z=z,.hx=hx,.hz=hz,.c=qcos(yaw),.s=qsin(yaw),.top=top});}
static void mcCircCol(q32 x,q32 z,q32 r,q32 top){mcAddCol((Coll){.k=0,.x=x,.z=z,.r=r,.top=top});}

/* ---- the land: the main world's edge, the hill with the casino, the Rock, the harbour, the sea ---- */
static q32 mcHarbSD(q32 x,q32 z){const q32 qx=maxd(qabs(x-QI(94))-QI(24),0),qz=maxd(qabs(z+QI(197))-QI(45),0);return hyp2(qx,qz)-QI(10);}
static q32 mcBase(q32 x,q32 z,int harb){
  const q32 e=terrainH(clampd(x,0,QI(WORLD)-QL(1,1000)),0);
  const q32 hill=bSS(QI(100),QI(30),hyp2(x-QI(150),z+QI(70)));
  q32 h=QL(12,10)+QM(QI(9),hill)+QM(QI(3),bSS(QI(-160),QI(-30),z));
  h=lerp(e,h,bSS(0,QI(-40),z));
  h=lerp(h,-QI(4),bSS(QI(-283),QI(-298),z));
  h=lerp(h,-QI(4),bSS(QL(1885,10),QL(1915,10),x));
  {const q32 k=QM(QM(bSS(QI(31),QI(19),x),bSS(QI(-249),QI(-261),z)),bSS(QI(-334),QI(-322),z));h=lerp(h,QI(22)+QM(QL(15,10),qsin(QM(x,QL(3,10)))),k);}
  if(harb)h=lerp(h,-QL(32,10),bSS(-QL(5,10),-QL(25,10),mcHarbSD(x,z)));
  return h;
}
static q32 mcH(q32 x,q32 z){
  if(!mcGridOK)return mcBase(x,z,1);
  const q32 gx=clampd(x,0,QI(MCX1)-QL(1,1000))/MCGS,gz=clampd(-z,0,QI(MCZ1)-QL(1,1000))/MCGS;
  const int ix=QT(gx),iz=QT(gz);const q32 fx=gx-QI(ix),fz=gz-QI(iz);const q32*r0=mcHg+iz*MCGW+ix,*r1=r0+MCGW;
  if(fx>=fz)return r0[0]+QM(r0[1]-r0[0],fx)+QM(r1[1]-r0[1],fz);
  return r0[0]+QM(r1[1]-r1[0],fx)+QM(r1[0]-r0[0],fz);
}

/* ---- the track: a closed Catmull-Rom spline through MCP, resampled every metre ---- */
static void mcCR(const q32*p0,const q32*p1,const q32*p2,const q32*p3,q32 t,q32*o){const q32 t2=QM(t,t),t3=QM(t2,t);
  for(int k=0;k<2;k++)o[k]=(2*p1[k]+QM(p2[k]-p0[k],t)+QM(2*p0[k]-5*p1[k]+4*p2[k]-p3[k],t2)+QM(3*p1[k]-p0[k]-3*p2[k]+p3[k],t3))/2;}
static q32 mcWrap(q32 d){if(d>mcLen/2)d-=mcLen;if(d<-mcLen/2)d+=mcLen;return d;}
static q32 mcRel(q32 s){q32 r=s-mcS0p;if(r<0)r+=mcLen;if(r>=mcLen)r-=mcLen;return r;}
static void mcAt(q32 s,q32*x,q32*z,q32*y,q32*tx,q32*tz){
  s=qmod(s,mcLen);if(s<0)s+=mcLen;const q32 g=QD(s,mcDS);int k=QT(g);if(k>=mcN)k=mcN-1;if(k<0)k=0;const q32 f=g-QI(k);const int k1=(k+1)%mcN;
  if(x)*x=lerp(mcX[k],mcX[k1],f);if(z)*z=lerp(mcZ[k],mcZ[k1],f);if(y)*y=lerp(mcY[k],mcY[k1],f);if(tx)*tx=lerp(mcTX[k],mcTX[k1],f);if(tz)*tz=lerp(mcTZ[k],mcTZ[k1],f);}
static void mcProj(q32 x,q32 z,int*hint,q32*s,q32*u){
  int bi=0;q32 bd=QHUGE;
  if(*hint<0||*hint>=mcN){for(int k=0;k<mcN;k++){const q32 dx=x-mcX[k],dz=z-mcZ[k],d=QM(dx,dx)+QM(dz,dz);if(d<bd){bd=d;bi=k;}}}
  else for(int o=-14;o<=14;o++){const int k=(*hint+o+mcN)%mcN;const q32 dx=x-mcX[k],dz=z-mcZ[k],d=QM(dx,dx)+QM(dz,dz);if(d<bd){bd=d;bi=k;}}
  *hint=bi;const q32 dx=x-mcX[bi],dz=z-mcZ[bi];
  if(u)*u=QM(dx,mcTZ[bi])-QM(dz,mcTX[bi]);
  if(s){q32 a=mcDS*bi+QM(dx,mcTX[bi])+QM(dz,mcTZ[bi]);if(a<0)a+=mcLen;if(a>=mcLen)a-=mcLen;*s=a;}
}
static void mcSmooth(q32*a,int r,int passes){static q32 t[MCNM];for(int p=0;p<passes;p++){for(int k=0;k<mcN;k++){q32 s=0;for(int o=-r;o<=r;o++)s+=a[(k+o+mcN)%mcN];t[k]=s/(2*r+1);}memcpy(a,t,sizeof(q32)*mcN);}}
static void mcTrack(void){
  q32 P[MCNP][2];for(int i=0;i<MCNP;i++){P[i][0]=QI(MCP[i][0]);P[i][1]=QI(MCP[i][1]);}
  enum{SUB=16};static q32 D[MCNP*SUB+1][2],C[MCNP*SUB+1];static uint8_t DS[MCNP*SUB+1];int nd=0;
  for(int i=0;i<MCNP;i++)for(int j=0;j<SUB;j++){mcCR(P[(i+MCNP-1)%MCNP],P[i],P[(i+1)%MCNP],P[(i+2)%MCNP],QI(j)/SUB,D[nd]);DS[nd]=(uint8_t)i;nd++;}
  D[nd][0]=D[0][0];D[nd][1]=D[0][1];DS[nd]=0;
  C[0]=0;for(int i=1;i<=nd;i++)C[i]=C[i-1]+hyp2(D[i][0]-D[i-1][0],D[i][1]-D[i-1][1]);
  mcLen=C[nd];mcN=QT(mcLen);if(mcN>MCNM)mcN=MCNM;mcDS=QD(mcLen,QI(mcN));
  int j=0;for(int k=0;k<mcN;k++){const q32 s=mcDS*k;while(j<nd-1&&C[j+1]<s)j++;const q32 f=QD(s-C[j],maxd(C[j+1]-C[j],QL(1,1000)));
    mcX[k]=lerp(D[j][0],D[j+1][0],f);mcZ[k]=lerp(D[j][1],D[j+1][1],f);const int seg=DS[j];mcSec[k]=MCPS[seg];mcTun[k]=seg>=26&&seg<=30;}
  for(int k=0;k<mcN;k++){const int a=(k+mcN-1)%mcN,b=(k+1)%mcN;q32 tx=mcX[b]-mcX[a],tz=mcZ[b]-mcZ[a];const q32 l=maxd(hyp2(tx,tz),QL(1,1000));mcTX[k]=QD(tx,l);mcTZ[k]=QD(tz,l);}
  for(int k=0;k<mcN;k++){const int a=(k+mcN-1)%mcN,b=(k+1)%mcN;mcK[k]=QD(QM(mcTX[a],mcTZ[b])-QM(mcTZ[a],mcTX[b]),2*mcDS);}
  mcSmooth(mcK,2,1);
  /* heights: the land under the centreline, smoothed into gentle grades */
  for(int k=0;k<mcN;k++)mcY[k]=mcBase(mcX[k],mcZ[k],0);
  mcSmooth(mcY,10,4);for(int k=0;k<mcN;k++)mcY[k]=maxd(mcY[k],QL(12,10));
  {q32 bd=QHUGE;for(int k=0;k<mcN;k++){const q32 d=hyp2(mcX[k]-QI(40),mcZ[k]+QI(205));if(d<bd){bd=d;mcS0=k;}}mcS0p=mcDS*mcS0;}
  /* the AI's speed limit: grip (with downforce) in the corners, then braking zones before them */
  for(int k=0;k<mcN;k++){const q32 K=qabs(mcK[k]);q32 lim=QI(84);if(K>QL(588,100000)+QL(2,10000)){const q32 v2=QD(QL(1568,100),K-QL(588,100000));if(v2<QI(7000))lim=mind(lim,qsqrt(v2));}mcV[k]=lim;}
  for(int it=0;it<3;it++)for(int k=mcN-1;k>=0;k--){const int kn=(k+1)%mcN;mcV[k]=mind(mcV[k],qsqrt(QM(mcV[kn],mcV[kn])+QM(QI(48),mcDS)));}
  /* racing line: towards the inside of each corner */
  {static q32 ks[MCNM];memcpy(ks,mcK,sizeof(q32)*mcN);mcSmooth(ks,10,2);for(int k=0;k<mcN;k++)mcRL[k]=QM(clampd(QM(-ks[k],QI(90)),QI(-1),QI(1)),MCHW-QL(16,10));mcSmooth(mcRL,6,2);}
}
static void mcGrid(void){
  for(int iz=0;iz<MCGD;iz++)for(int ix=0;ix<MCGW;ix++){const q32 x=QI(ix*MCGS),z=-QI(iz*MCGS);q32 h=mcBase(x,z,1);
    int bi=0;q32 bd=QHUGE;for(int k=0;k<mcN;k+=2){const q32 dx=x-mcX[k],dz=z-mcZ[k],d=QM(dx,dx)+QM(dz,dz);if(d<bd){bd=d;bi=k;}}
    q32 u;mcProj(x,z,&bi,NULL,&u);const q32 au=qabs(u);mcGu[iz*MCGW+ix]=au;
    if(au<MCHW+QI(12)){const q32 ry=mcY[bi],rp=au<MCHW+QL(3,10)?ry-QL(4,100):ry+QL(1,10);h=lerp(rp,h,bSS(MCHW+QL(35,10),MCHW+QI(11),au));}
    h=lerp(h,-QI(4),QM(bSS(QL(1885,10),QL(1915,10),x),bSS(MCHW+QL(25,10),MCHW+QL(55,10),au)));   /* the sea wall past the tunnel */
    mcHg[iz*MCGW+ix]=h;}
  mcGridOK=1;
}
static void mcGroundMesh(void){
  const Col3 PAV=mcol(TX_CONC,200,192,178),PAV2=mcol(TX_CONC,186,178,166),GR=mcol(TX_GRASS,96,150,70),GR2=mcol(TX_GRASS,80,134,62),SAND=mcol(TX_SAND,214,198,160),SEA=mcol(TX_SAND,120,116,96),ROCK=mcol(TX_CONC,168,148,118),QUAY=mcol(TX_CONC,176,170,158);
  for(int cz=0;cz<MCGD-1;cz+=8)for(int cx=0;cx<MCGW-1;cx+=8){MB mb;mbInit(&mb,QI(32));
    for(int iz=cz;iz<cz+8&&iz<MCGD-1;iz++)for(int ix=cx;ix<cx+8&&ix<MCGW-1;ix++){
      const int i00=iz*MCGW+ix,i10=i00+1,i01=i00+MCGW,i11=i01+1;
      if(maxd(maxd(mcGu[i00],mcGu[i10]),maxd(mcGu[i01],mcGu[i11]))<MCHW-QL(3,10))continue;   /* the road covers it */
      const q32 x0=QI(ix*MCGS),x1=x0+QI(MCGS),z0=-QI(iz*MCGS),z1=z0-QI(MCGS),h00=mcHg[i00],h10=mcHg[i10],h01=mcHg[i01],h11=mcHg[i11];
      const q32 hm=(h00+h10+h01+h11)/4,hx=maxd(maxd(h00,h10),maxd(h01,h11)),hn=mind(mind(h00,h10),mind(h01,h11)),xm=x0+QI(1),zm=z0-QI(1),au=mind(mind(mcGu[i00],mcGu[i10]),mind(mcGu[i01],mcGu[i11]));
      const q32 j=QI(1)+QM(QL(6,100),hash2(ix,iz,612)-QL(5,10));Col3 c;int tex=TX_CONC;
      if(hm<-QL(15,10)){c=SEA;tex=TX_SAND;}
      else if(hx-hn>QL(18,10)&&mcHarbSD(xm,zm)<QI(3)){c=QUAY;}
      else if(hm<QL(7,10)){c=SAND;tex=TX_SAND;}
      else if(xm<QI(32)&&zm<QI(-248)&&hm>QI(4)){c=ROCK;if(hx-hn<QI(1)){c=GR2;tex=TX_GRASS;}}
      else if(au<MCHW+QL(45,10)||mcHarbSD(xm,zm)<QI(9))c=PAV;
      else if(hash2(ix/3,iz/3,613)<QL(55,100))c=((ix+iz)&1)?PAV:PAV2;
      else{c=hash2(ix,iz,614)<QL(5,10)?GR:GR2;tex=TX_GRASS;}
      c=CL(QM(c.r,j),QM(c.g,j),QM(c.b,j));
      mbQuadN(&mb,V(x0,h00,z0),V(x1,h10,z0),V(x1,h11,z1),V(x0,h01,z1),tex,c,V(0,QI(1),0),0);
      if(ix==MCGW-2&&hx>-QI(4))mbQuadN(&mb,V(x1,h10,z0),V(x1,h11,z1),V(x1,-QI(5),z1),V(x1,-QI(5),z0),TX_CONC,QUAY,V(QI(1),0,0),0);
      if(iz==MCGD-2&&hx>-QI(4))mbQuadN(&mb,V(x0,h01,z1),V(x1,h11,z1),V(x1,-QI(5),z1),V(x0,-QI(5),z1),TX_CONC,ROCK,V(0,0,QI(-1)),0);
    }
    mcAdd(&mb);}
}

/* ---- road, kerbs, barriers, the tunnel, start line and grid ---- */
static V3 mcRP(int k,q32 u,q32 dy){return V(mcX[k]+QM(u,mcTZ[k]),mcY[k]+dy,mcZ[k]-QM(u,mcTX[k]));}
static V3 mcSP(q32 s,q32 u,q32 dy){q32 x,z,y,tx,tz;mcAt(s,&x,&z,&y,&tx,&tz);return V(x+QM(u,tz),y+dy,z-QM(u,tx));}
static void mcStrip(MB*mb,int a,int b,q32 u0,q32 u1,q32 dy,int tex,Col3 c){mbQuadN(mb,mcRP(a,u0,dy),mcRP(a,u1,dy),mcRP(b,u1,dy),mcRP(b,u0,dy),tex,c,V(0,QI(1),0),0);}
static void mcQuadS(MB*mb,q32 s0,q32 s1,q32 u0,q32 u1,q32 dy,int tex,Col3 c){mbQuadN(mb,mcSP(s0,u0,dy),mcSP(s0,u1,dy),mcSP(s1,u1,dy),mcSP(s1,u0,dy),tex,c,V(0,QI(1),0),0);}
/* an upright slab from a to b (on the ground), th thick and h tall */
static void mcSlab(MB*mb,V3 a,V3 b,q32 th,q32 h,int tex,Col3 c){
  const q32 dx=b.v[0]-a.v[0],dz=b.v[2]-a.v[2],l=maxd(hyp2(dx,dz),QL(1,1000)),nx=QM(QD(dz,l),th/2),nz=QM(QD(-dx,l),th/2);
  const V3 P[8]={V(a.v[0]-nx,a.v[1],a.v[2]-nz),V(a.v[0]+nx,a.v[1],a.v[2]+nz),V(b.v[0]+nx,b.v[1],b.v[2]+nz),V(b.v[0]-nx,b.v[1],b.v[2]-nz),
    V(a.v[0]-nx,a.v[1]+h,a.v[2]-nz),V(a.v[0]+nx,a.v[1]+h,a.v[2]+nz),V(b.v[0]+nx,b.v[1]+h,b.v[2]+nz),V(b.v[0]-nx,b.v[1]+h,b.v[2]-nz)};
  mbQuadN(mb,P[0],P[3],P[7],P[4],tex,c,V(-dz,0,dx),0);mbQuadN(mb,P[1],P[2],P[6],P[5],tex,c,V(dz,0,-dx),0);mbQuadN(mb,P[4],P[5],P[6],P[7],tex,c,V(0,QI(1),0),0);
  mbQuadN(mb,P[0],P[1],P[5],P[4],tex,c,V(-dx,0,-dz),0);mbQuadN(mb,P[3],P[2],P[6],P[7],tex,c,V(dx,0,dz),0);}
static const short MCAD[8][3]={{236,236,232},{30,80,170},{206,32,34},{240,200,40},{20,120,70},{236,236,232},{90,90,96},{230,110,20}};
static void mcRoadMesh(void){
  const q32 hw=MCHW;const Col3 AS=mcol(TX_CONC,66,68,74),AST=mcol(TX_CONC,46,46,50),KR=mcol(TX_FLAT,206,32,34),KW=mcol(TX_FLAT,236,236,232),LN=mcol(TX_FLAT,232,232,226),CURB=mcol(TX_CONC,178,174,166);
  const Col3 TW=mcol(TX_CONC,150,146,138),TR=mcol(TX_CONC,96,94,92),STL=mcol(TX_FLAT,170,174,180);
  for(int c0=0;c0<mcN;c0+=24){MB mb;mbInit(&mb,QI(32));
    for(int k=c0;k<c0+24&&k<mcN;k+=2){const int b=k+2>=mcN?0:k+2,tun=mcTun[k],kerb=maxd(qabs(mcK[k]),qabs(mcK[b]))>QL(14,1000)&&!tun;
      mcStrip(&mb,k,b,-hw+QL(9,10),hw-QL(9,10),QL(3,100),TX_CONC,tun?AST:AS);
      for(int sd=-1;sd<=1;sd+=2){const q32 ua=sd*(hw-QL(9,10)),ub=sd*hw;
        if(kerb)mcStrip(&mb,k,b,ua,ub,QL(5,100),TX_FLAT,((k/2)&1)?KR:KW);
        else{mcStrip(&mb,k,b,ua,ub,QL(3,100),TX_CONC,tun?AST:AS);mcStrip(&mb,k,b,sd*(hw-QL(5,10)),sd*(hw-QL(35,100)),QL(45,1000),TX_FLAT,LN);}
        mcStrip(&mb,k,b,ub,sd*(hw+QL(5,10)),QL(9,100),TX_CONC,CURB);
        const q32 u=sd*(hw+QL(75,100));
        if(tun){mcSlab(&mb,mcRP(k,u,0),mcRP(b,u,0),QL(4,10),QL(62,10),TX_CONC,TW);}
        else{const short*A=MCAD[((k/14)+(sd>0?3:0))%8];const Col3 ad=((k/14)&1)?STL:mcol(TX_FLAT,A[0],A[1],A[2]);
          mcSlab(&mb,mcRP(k,u,QL(38,100)),mcRP(b,u,QL(38,100)),QL(1,10),QL(6,10),TX_FLAT,ad);
          if(k%4==0)mcSlab(&mb,mcRP(k,u+sd*QL(12,100),0),mcRP(k+1<mcN?k+1:0,u+sd*QL(12,100),0),QL(12,100),QL(95,100),TX_FLAT,STL);}
        if(k%4==0){const int m=(k+2)%mcN;const V3 p=mcRP(m,u,0);mcBoxCol(p.v[0],p.v[2],tun?QL(3,10):QL(15,10)/10,QL(21,10),qatan2(mcTX[m],mcTZ[m]),mcY[m]+(tun?QL(67,10):QI(1)));}}
      if(tun){const V3 a=mcRP(k,-hw-QL(95,100),QL(62,10)),bb=mcRP(k,hw+QL(95,100),QL(62,10)),cc=mcRP(b,hw+QL(95,100),QL(62,10)),d=mcRP(b,-hw-QL(95,100),QL(62,10));
        mbQuadN(&mb,a,bb,cc,d,TX_CONC,TR,V(0,QI(-1),0),0);const q32 up=QL(5,10);
        mbQuadN(&mb,V(a.v[0],a.v[1]+up,a.v[2]),V(bb.v[0],bb.v[1]+up,bb.v[2]),V(cc.v[0],cc.v[1]+up,cc.v[2]),V(d.v[0],d.v[1]+up,d.v[2]),TX_CONC,TW,V(0,QI(1),0),0);}
    }
    mcAdd(&mb);}
  /* start line, grid slots, your pit box, the gantry */
  {MB mb;mbInit(&mb,QI(32));const Col3 BK=mcol(TX_FLAT,30,30,32),YL=mcol(TX_FLAT,240,200,40);
    for(int r=0;r<2;r++)for(int q=0;q<22;q++){const q32 u0=-hw+QM(QI(q),QL(5,10));mcQuadS(&mb,mcS0p-QL(5,10)+QM(QI(r),QL(5,10)),mcS0p+QM(QI(r),QL(5,10)),u0,u0+QL(5,10),QL(5,100),TX_FLAT,((q+r)&1)?KW:BK);}
    for(int g=0;g<MCNC;g++){const q32 s=mcS0p-QI(6)-QM(QI(g),QL(75,10))+QI(3),u=g&1?QL(23,10):-QL(23,10);
      mcQuadS(&mb,s,s+QL(15,100),u-QL(11,10),u+QL(11,10),QL(5,100),TX_FLAT,KW);
      for(int sd=-1;sd<=1;sd+=2)mcQuadS(&mb,s-QL(14,10),s,u+sd*QL(11,10)-QL(6,100),u+sd*QL(11,10)+QL(6,100),QL(5,100),TX_FLAT,KW);}
    {const q32 s=mcS0p-QI(52),u=-QL(36,10);for(int sd=-1;sd<=1;sd+=2){mcQuadS(&mb,s-QI(3),s+QI(3),u+sd*QL(12,10)-QL(7,100),u+sd*QL(12,10)+QL(7,100),QL(5,100),TX_FLAT,YL);
        mcQuadS(&mb,s+sd*QI(3)-QL(7,100),s+sd*QI(3)+QL(7,100),u-QL(12,10),u+QL(12,10),QL(5,100),TX_FLAT,YL);}}
    {const V3 a=mcSP(mcS0p,-hw-QL(14,10),QL(63,10)),b=mcSP(mcS0p,hw+QL(14,10),QL(63,10));mcSlab(&mb,a,b,QL(6,10),QL(8,10),TX_FLAT,mcol(TX_FLAT,40,42,48));
      for(int sd=-1;sd<=1;sd+=2){const V3 p=mcSP(mcS0p,sd*(hw+QL(12,10)),0),q=mcSP(mcS0p+QL(3,10),sd*(hw+QL(12,10)),0);mcSlab(&mb,p,q,QL(35,100),QL(71,10),TX_FLAT,mcol(TX_FLAT,50,52,58));}}
    mcAdd(&mb);}
}

/* ---- the town ---- */
static const short MCPAL[10][3]={{232,196,150},{236,206,180},{226,170,140},{240,226,190},{214,180,120},{236,234,224},{204,162,130},{222,200,170},{238,214,160},{216,190,196}};
static void mcFace(MB*mb,int f,q32 off,q32 a0,q32 a1,q32 y0,q32 y1,int tex,Col3 c){
  switch(f){case 0:mbQuadN(mb,V(a0,y0,off),V(a1,y0,off),V(a1,y1,off),V(a0,y1,off),tex,c,V(0,0,QI(1)),0);break;
    case 1:mbQuadN(mb,V(a0,y0,-off),V(a1,y0,-off),V(a1,y1,-off),V(a0,y1,-off),tex,c,V(0,0,QI(-1)),0);break;
    case 2:mbQuadN(mb,V(off,y0,a0),V(off,y0,a1),V(off,y1,a1),V(off,y1,a0),tex,c,V(QI(1),0,0),0);break;
    default:mbQuadN(mb,V(-off,y0,a0),V(-off,y0,a1),V(-off,y1,a1),V(-off,y1,a0),tex,c,V(QI(-1),0,0),0);}}
/* a Riviera block: pastel walls, a window grid, shutters, balconies and awnings on the street side, flat or tiled roof */
static void mcBuilding(q32 cx,q32 cz,q32 hw,q32 hd,q32 yaw,int fl,int pal,int roof,int seed,q32 base,q32*oTop){
  const q32 c=qcos(yaw),s=qsin(yaw);q32 gmin=QHUGE,gmax=-QHUGE;
  for(int k=0;k<5;k++){const q32 lx=k==4?0:((k&1)?hw:-hw),lz=k==4?0:((k&2)?hd:-hd);const q32 g=terrainH(cx+QM(c,lx)+QM(s,lz),cz-QM(s,lx)+QM(c,lz));gmin=mind(gmin,g);gmax=maxd(gmax,g);}
  const q32 g0=base>-QHUGE?base:gmin-QL(8,10),gf=base>-QHUGE?base:gmax+QL(1,10),FH=QL(31,10),top=gf+fl*FH;
  MB mb;mbInit(&mb,QI(32));const short*P=MCPAL[pal%10];
  const Col3 wall=mcol(TX_CONC,P[0],P[1],P[2]),trim=mcol(TX_CONC,242,238,228),glass=mcol(TX_FLAT,58,70,86),shop=mcol(TX_FLAT,36,40,48),stone=mcol(TX_CONC,190,182,168);
  const Col3 shut=(seed&1)?mcol(TX_FLAT,70,116,84):mcol(TX_FLAT,104,128,146);
  mbBox(&mb,-hw,g0,-hd,hw,top,hd,TX_CONC,wall,"b");
  mbBox(&mb,-hw-QL(2,10),top-QL(35,100),-hd-QL(2,10),hw+QL(2,10),top,hd+QL(2,10),TX_CONC,trim,"b");
  if(base<=-QHUGE)mbBox(&mb,-hw-QL(5,100),g0,-hd-QL(5,100),hw+QL(5,100),gf+QL(3,10),hd+QL(5,100),TX_CONC,stone,"bt");
  for(int f=0;f<4;f++){const q32 len=f<2?hw:hd,off=(f<2?hd:hw)+QL(4,100);const int ncol=QT(QD(2*len-QI(1),QL(27,10)));if(ncol<1)continue;const q32 pitch=QD(2*len,QI(ncol));
    for(int k=0;k<fl;k++){const int gr=k==0&&base<=-QHUGE;if(gr&&f!=0)continue;
      const q32 y0=gf+k*FH+(gr?QL(3,10):QL(85,100)),y1=y0+(gr?QL(24,10):QL(155,100));
      for(int q=0;q<ncol;q++){const q32 a=-len+QM(pitch,QI(q)+QL(5,10)),ww=gr?QM(pitch,QL(4,10)):QL(6,10);
        mcFace(&mb,f,off,a-ww,a+ww,y0,y1,TX_FLAT,gr?shop:glass);
        if(f==0&&!gr&&(seed&2)){mcFace(&mb,f,off+QL(1,100),a-ww-QL(45,100),a-ww-QL(5,100),y0,y1,TX_FLAT,shut);mcFace(&mb,f,off+QL(1,100),a+ww+QL(5,100),a+ww+QL(45,100),y0,y1,TX_FLAT,shut);}}
      if(f==0&&!gr&&k>=1&&(seed&4)){const q32 by=gf+k*FH+QL(5,100);mbBox(&mb,-len+QL(4,10),by,off-QL(4,100),len-QL(4,10),by+QL(16,100),off+QL(9,10),TX_CONC,trim,NULL);
        mbBox(&mb,-len+QL(4,10),by+QL(95,100),off+QL(82,100),len-QL(4,10),by+QL(101,100),off+QL(9,10),TX_FLAT,mcol(TX_FLAT,40,40,44),NULL);}}
    if(f==0&&(seed&8)&&base<=-QHUGE){static const short AW[4][3]={{40,110,70},{190,40,40},{30,70,150},{220,170,40}};const short*A=AW[(seed>>4)&3];
      mbQuadN(&mb,V(-len+QL(3,10),gf+QL(29,10),off),V(len-QL(3,10),gf+QL(29,10),off),V(len-QL(3,10),gf+QL(24,10),off+QL(14,10)),V(-len+QL(3,10),gf+QL(24,10),off+QL(14,10)),TX_FLAT,mcol(TX_FLAT,A[0],A[1],A[2]),V(0,QI(1),QL(3,10)),1);}}
  if(roof){const int ax=hw>=hd;const q32 L=ax?hw:hd,Sx=ax?hd:hw,e=QL(3,10),rh=QM(Sx,QL(55,100)),r0=L-Sx,y=top;const Col3 tc=roof==2?mcol(TX_ROOF,104,112,124):mcol(TX_ROOF,186,96,66);
    #define RV(a,b,h) (ax?V((a),(h),(b)):V((b),(h),(a)))
    mbQuad(&mb,RV(-L-e,Sx+e,y),RV(L+e,Sx+e,y),RV(r0,0,y+rh),RV(-r0,0,y+rh),TX_ROOF,tc,NULL,0);
    mbQuad(&mb,RV(L+e,-Sx-e,y),RV(-L-e,-Sx-e,y),RV(-r0,0,y+rh),RV(r0,0,y+rh),TX_ROOF,tc,NULL,0);
    {const V3 n1=ax?V(QI(1),QI(1),0):V(0,QI(1),QI(1)),n2=ax?V(QI(-1),QI(1),0):V(0,QI(1),QI(-1));
      mbTri(&mb,RV(L+e,Sx+e,y),RV(L+e,-Sx-e,y),RV(r0,0,y+rh),TX_ROOF,tc,7,0,&n1,NULL);mbTri(&mb,RV(-L-e,-Sx-e,y),RV(-L-e,Sx+e,y),RV(-r0,0,y+rh),TX_ROOF,tc,7,0,&n2,NULL);}
    #undef RV
    if(oTop)*oTop=top+rh;}
  else{if(seed&16)mbBox(&mb,-QL(15,10),top,-QL(12,10),QL(15,10),top+QL(26,10),QL(12,10),TX_CONC,wall,"b");if(oTop)*oTop=top;}
  addStaticTo(&mb,mC(2,mT(cx,0,cz),mRY(yaw)),&PSTv,&nPST,&capPST);
  if(base<=-QHUGE)mcBoxCol(cx,cz,hw,hd,yaw,top);
}
static void mcPalm(q32 x,q32 z){
  MB mb;mbInit(&mb,QI(32));const q32 h=rr(QL(62,10),QL(88,10)),g=terrainH(x,z),lean=rr(QL(2,10),QL(9,10)),ly=rr(0,TAU),sx=qsin(ly),sz=qcos(ly);
  for(int k=0;k<8;k++){const q32 t0=QD(QI(k),QI(8)),t1=QD(QI(k+1),QI(8)),ax=QM(QM(QM(sx,lean),t0),t0),az=QM(QM(QM(sz,lean),t0),t0),bx=QM(QM(QM(sx,lean),t1),t1),bz=QM(QM(QM(sz,lean),t1),t1),ya=QM(h,t0),yb=QM(h,t1);
    const q32 dx=bx-ax,dz=bz-az,dy=yb-ya,len=hyp3(dx,dy,dz),tilt=qatan2(hyp2(dx,dz),dy);const int st=mb.n;
    mbCyl(&mb,0,0,-QL(5,100),len,QL(22,100)-QM(QL(7,100),t0),QL(22,100)-QM(QL(7,100),t1),6,TX_BARK,k&1?CL(QL(86,100),QL(76,100),QL(6,10)):CL(QL(74,100),QL(64,100),QL(5,10)),0);mbXf(&mb,st,mC(3,mT(ax,ya,az),mRY(qatan2(dx,dz)),mRX(tilt)));}
  const q32 tx=QM(sx,lean),tz=QM(sz,lean);
  for(int f=0;f<9;f++){const q32 a=f*TAU/9+rr(-QL(2,10),QL(2,10)),ca=qsin(a),cz=qcos(a),L=rr(QL(26,10),QL(34,10)),droop=rr(QL(6,10),QL(12,10));q32 px=tx,py=h,pz=tz;const Col3 c=cjit(QL(3,10),QL(6,10),QL(22,100),QL(12,100));
    for(int s=1;s<=5;s++){const q32 t=QD(QI(s),QI(5)),nx=tx+QM(QM(ca,L),t),nz=tz+QM(QM(cz,L),t),ny=h+QM(QL(5,10),t)-QM(QM(QM(droop,t),t),QL(16,10)),w=QM(QL(42,100),qsin(QM(t,M_PI)))+QL(8,100),qx=QM(cz,w),qz=QM(-ca,w);
      mbTri(&mb,V(px,py,pz),V(nx+qx,ny-QL(12,100),nz+qz),V(nx,ny,nz),TX_LEAF,c,0,1,NULL,NULL);mbTri(&mb,V(px,py,pz),V(nx,ny,nz),V(nx-qx,ny-QL(12,100),nz-qz),TX_LEAF,c,0,1,NULL,NULL);px=nx;py=ny;pz=nz;}}
  addStaticTo(&mb,mT(x,g-QL(1,10),z),&PSTv,&nPST,&capPST);mcCircCol(x,z,QL(28,100),g+h);
}
/* a tapered block, centred on its own middle: P[0..3] rear ring (bl,br,tr,tl), P[4..7] front ring */
static void mcBlk(MB*mb,const V3*P,int tex,Col3 c){
  static const int F[12][3]={{0,2,1},{0,3,2},{4,5,6},{4,6,7},{0,1,5},{0,5,4},{3,7,6},{3,6,2},{0,4,7},{0,7,3},{1,2,6},{1,6,5}};
  q32 m[3]={0,0,0};for(int i=0;i<8;i++)for(int k=0;k<3;k++)m[k]+=P[i].v[k]/8;
  for(int f=0;f<12;f++){const V3 a=P[F[f][0]],b=P[F[f][1]],cc=P[F[f][2]];const V3 n=V((a.v[0]+b.v[0]+cc.v[0])/3-m[0],(a.v[1]+b.v[1]+cc.v[1])/3-m[1],(a.v[2]+b.v[2]+cc.v[2])/3-m[2]);mbTri(mb,a,b,cc,tex,c,7,0,&n,NULL);}}
static void mcHex(MB*mb,q32 z0,q32 xb0,q32 xt0,q32 ya0,q32 yb0,q32 z1,q32 xb1,q32 xt1,q32 ya1,q32 yb1,q32 ox,int tex,Col3 c){
  const V3 P[8]={V(ox-xb0,ya0,z0),V(ox+xb0,ya0,z0),V(ox+xt0,yb0,z0),V(ox-xt0,yb0,z0),V(ox-xb1,ya1,z1),V(ox+xb1,ya1,z1),V(ox+xt1,yb1,z1),V(ox-xt1,yb1,z1)};mcBlk(mb,P,tex,c);}
static void mcYacht(q32 x,q32 z,q32 yaw,q32 L,int style){
  MB mb;mbInit(&mb,QI(32));const q32 B=QM(L,QL(21,100)),h=L/2;
  static const short HC[4][3]={{240,240,236},{34,44,76},{120,126,134},{28,28,32}};const Col3 hull=mcol(TX_FLAT,HC[style&3][0],HC[style&3][1],HC[style&3][2]),wh=mcol(TX_FLAT,242,242,238),gl=mcol(TX_FLAT,40,52,66),teak=mcol(TX_PLANK,176,126,82);
  mcHex(&mb,-h,QM(B,QL(36,100)),B/2,-QL(6,10),QL(16,10),QL(15,100),QM(B,QL(4,10)),B/2,-QL(7,10),QL(16,10),0,TX_FLAT,hull);
  {const V3 P[8]={V(-QM(B,QL(4,10)),-QL(7,10),QL(15,100)),V(QM(B,QL(4,10)),-QL(7,10),QL(15,100)),V(B/2,QL(16,10),QL(15,100)),V(-B/2,QL(16,10),QL(15,100)),
      V(-QL(1,10),-QL(2,10),h-QI(1)),V(QL(1,10),-QL(2,10),h-QI(1)),V(QL(1,10),QL(19,10),h),V(-QL(1,10),QL(19,10),h)};mcBlk(&mb,P,TX_FLAT,hull);}
  mbQuadN(&mb,V(-B/2+QL(1,10),QL(161,100),-h+QL(2,10)),V(B/2-QL(1,10),QL(161,100),-h+QL(2,10)),V(B/2-QL(1,10),QL(161,100),QL(15,100)),V(-B/2+QL(1,10),QL(161,100),QL(15,100)),TX_PLANK,teak,V(0,QI(1),0),0);
  const int tiers=L>QI(30)?3:L>QI(18)?2:1;
  for(int t=0;t<tiers;t++){const q32 w=QM(B,QL(38,100)-QI(t)/20),z0=-QM(L,QL(3,10)-QI(t)/20),z1=QM(L,QL(15,100)-QI(t)/12),y0=QL(16,10)+QM(QI(t),QL(21,10)),y1=y0+QL(21,10);
    mbBox(&mb,-w,y0,z0,w,y1,z1,TX_FLAT,wh,"b");
    mbQuadN(&mb,V(-w-QL(2,100),y0+QL(7,10),z0+QL(3,10)),V(-w-QL(2,100),y0+QL(7,10),z1-QL(3,10)),V(-w-QL(2,100),y1-QL(4,10),z1-QL(3,10)),V(-w-QL(2,100),y1-QL(4,10),z0+QL(3,10)),TX_FLAT,gl,V(QI(-1),0,0),0);
    mbQuadN(&mb,V(w+QL(2,100),y0+QL(7,10),z0+QL(3,10)),V(w+QL(2,100),y0+QL(7,10),z1-QL(3,10)),V(w+QL(2,100),y1-QL(4,10),z1-QL(3,10)),V(w+QL(2,100),y1-QL(4,10),z0+QL(3,10)),TX_FLAT,gl,V(QI(1),0,0),0);
    mbQuadN(&mb,V(-w+QL(3,10),y0+QL(7,10),z1+QL(2,100)),V(w-QL(3,10),y0+QL(7,10),z1+QL(2,100)),V(w-QL(3,10),y1-QL(4,10),z1+QL(2,100)),V(-w+QL(3,10),y1-QL(4,10),z1+QL(2,100)),TX_FLAT,gl,V(0,0,QI(1)),0);}
  {const q32 my=QL(16,10)+QM(QI(tiers),QL(21,10));mbBox(&mb,-QL(6,100),my,-QL(2,10),QL(6,100),my+QL(3,1),-QL(1,10),TX_FLAT,wh,"b");mbBox(&mb,-QL(8,10),my+QL(22,10),-QL(15,100),QL(8,10),my+QL(24,10),-QL(5,100),TX_FLAT,wh,NULL);}
  addStaticTo(&mb,mC(2,mT(x,0,z),mRY(yaw)),&PSTv,&nPST,&capPST);
}
static int mcFree(q32 x,q32 z,q32 r,const q32(*used)[3],int nu){
  if(x<QI(36)&&z>QI(-254)&&z<QI(-138))return 0;          /* pits and race control */
  if(x>QI(44)&&x<QI(60)&&z<QI(-146)&&z>QI(-248))return 0; /* grandstand */
  if(x>QI(98)&&x<QI(170)&&z>QI(-46))return 0;             /* casino, Hotel de Paris, the avenue */
  if(x>QI(166)&&z<QI(-108)&&z>QI(-180))return 0;          /* Grand Hotel over the tunnel */
  if(x<QI(36)&&z<QI(-248))return 0;                        /* the Rock */
  if(z>-QI(6)-r||x<r+QI(2)||x>QI(MCX1)-r-QI(1))return 0;
  if(mcHarbSD(x,z)<r+QI(4))return 0;
  if(mcBase(x,z,0)<QI(1))return 0;
  for(int i=0;i<nu;i++)if(hyp2(x-used[i][0],z-used[i][1])<r+used[i][2]+QI(2))return 0;
  return 1;
}
static void mcPerson(MB*mb,q32 x,q32 y,q32 z,uint32_t h){
  static const short SH[8][3]={{220,40,40},{240,240,236},{40,90,180},{250,200,40},{30,30,34},{40,150,90},{240,120,170},{230,110,30}},SK[3][3]={{236,196,160},{196,140,100},{120,84,60}};
  const short*a=SH[h%8],*b=SK[(h>>3)%3];mbBox(mb,x-QL(22,100),y,z-QL(17,100),x+QL(22,100),y+QL(62,100),z+QL(17,100),TX_FLAT,mcol(TX_FLAT,a[0],a[1],a[2]),"b");
  const int st=mb->n;mbOcta(mb,QL(13,100),TX_FLAT,mcol(TX_FLAT,b[0],b[1],b[2]));mbXf(mb,st,mC(2,mT(x,y+QL(78,100),z),mS(QI(1),QL(12,10),QI(1))));}
static void mcTown(void){
  q32 used[160][3];int nu=0;q32 top;
  /* landmarks */
  mcBuilding(QI(136),QI(-27),QI(15),QI(8),M_PI,4,3,0,4,-QHUGE,&top);used[nu][0]=QI(136);used[nu][1]=QI(-27);used[nu][2]=QI(16);nu++;
  {MB mb;mbInit(&mb,QI(32));const Col3 cu=mcol(TX_ROOF,96,154,132),gd=mcol(TX_FLAT,236,186,72),st=mcol(TX_CONC,236,222,186);q32 g=terrainH(QI(136),QI(-27));(void)g;
    for(int sd=-1;sd<=1;sd+=2){mbCyl(&mb,sd*QL(135,10),QI(8),top-QI(13),top+QI(5),QL(26,10),QL(26,10),12,TX_CONC,st,0);mbCyl(&mb,sd*QL(135,10),QI(8),top+QI(5),top+QI(10),QL(29,10),QL(2,10),12,TX_ROOF,cu,0);
      const int s0=mb.n;mbOcta(&mb,QL(35,100),TX_FLAT,gd);mbXf(&mb,s0,mT(sd*QL(135,10),top+QL(104,10),QI(8)));}
    mbCyl(&mb,0,0,top,top+QL(25,10),QL(45,10),QL(45,10),14,TX_CONC,st,0);mbCyl(&mb,0,0,top+QL(25,10),top+QL(65,10),QL(48,10),QL(6,10),14,TX_ROOF,cu,0);
    for(int i=0;i<6;i++){const q32 x=-QI(5)+QM(QI(i),QI(2));mbCyl(&mb,x,QL(98,10),top-QI(13),top-QI(4),QL(35,100),QL(35,100),8,TX_CONC,st,0);}
    mbBox(&mb,-QL(62,10),top-QI(4),QL(85,10),QL(62,10),top-QI(3),QL(112,10),TX_CONC,st,NULL);
    addStaticTo(&mb,mC(2,mT(QI(136),0,QI(-27)),mRY(M_PI)),&PSTv,&nPST,&capPST);}
  mcBuilding(QI(111),QI(-31),QI(11),QI(6),M_PI,5,5,2,6,-QHUGE,NULL);used[nu][0]=QI(111);used[nu][1]=QI(-31);used[nu][2]=QI(13);nu++;
  mcBuilding(QI(158),QI(-30),QI(7),QI(5),M_PI,3,1,0,9+16,-QHUGE,NULL);used[nu][0]=QI(158);used[nu][1]=QI(-30);used[nu][2]=QI(9);nu++;
  {q32 my=0;for(int k=0;k<mcN;k++)if(mcTun[k]&&mcZ[k]<QI(-116)&&mcZ[k]>QI(-174))my=maxd(my,mcY[k]);
    mcBuilding(QI(182),QI(-145),QL(85,10),QI(27),0,6,3,0,4,my+QL(67,10),NULL);}
  mcBuilding(QI(19),QI(-198),QI(46),QI(6),M_PI/2,2,5,0,0,-QHUGE,NULL);
  mcBuilding(QI(20),QI(-148),QI(4),QI(4),M_PI/2,5,5,0,16,-QHUGE,NULL);
  mcBuilding(QI(16),QI(-292),QI(16),QI(6),M_PI/2,3,9,0,2,-QHUGE,&top);
  {MB mb;mbInit(&mb,QI(32));const Col3 c=mcol(TX_CONC,226,190,170);for(int i=-7;i<=7;i++)mbBox(&mb,QI(i*2)-QL(4,10),top,-QL(66,10),QI(i*2)+QL(4,10),top+QL(9,10),-QL(58,10),TX_CONC,c,"b");
    mbCyl(&mb,QI(14),QI(4),top-QI(9),top+QI(6),QL(25,10),QL(25,10),10,TX_CONC,c,1);addStaticTo(&mb,mC(2,mT(QI(16),0,QI(-292)),mRY(M_PI/2)),&PSTv,&nPST,&capPST);}
  /* the pit lane (asphalt), the garages' team colours, the grandstand with its crowd */
  {MB mb;mbInit(&mb,QI(32));const q32 g=terrainH(QI(30),QI(-200))+QL(5,100);mbQuadN(&mb,V(QI(25),g,QI(-152)),V(QL(335,10),g,QI(-152)),V(QL(335,10),g,QI(-246)),V(QI(25),g,QI(-246)),TX_CONC,mcol(TX_CONC,72,74,80),V(0,QI(1),0),0);
    for(int i=0;i<10;i++){const short*A=MCAD[(i*3)%8];mbBox(&mb,QI(25),g+QL(33,10),QI(-242)+QM(QI(i),QL(9,1)),QL(252,10),g+QL(38,10),QI(-235)+QM(QI(i),QL(9,1)),TX_FLAT,mcol(TX_FLAT,MCLIV[i%MCNC][0]>>24,MCLIV[i%MCNC][1]>>24,MCLIV[i%MCNC][2]>>24),NULL);(void)A;}
    mcAdd(&mb);}
  {MB mb;mbInit(&mb,QI(32));const q32 g=terrainH(QI(52),QI(-200));const Col3 sb=mcol(TX_FLAT,40,90,170),sw=mcol(TX_FLAT,230,230,226),bk=mcol(TX_CONC,170,166,158);
    for(int r=0;r<6;r++){const q32 x0=QI(48)+QM(QI(r),QL(14,10)),y=g+QL(6,10)+QM(QI(r),QL(6,10));mbBox(&mb,x0,g-QL(5,10),QI(-238),x0+QL(14,10),y,QI(-160),TX_FLAT,(r&1)?sw:sb,"b");
      for(q32 z=QI(-237);z<QI(-161);z+=QL(68,100)){const uint32_t h=(uint32_t)QT(hash2(r,QT(z*4),881)*1000000);if(h%100<62)mcPerson(&mb,x0+QL(7,10),y,z,h/100);}}
    mbBox(&mb,QL(564,10),g-QL(5,10),QI(-238),QL(572,10),g+QI(8),QI(-160),TX_CONC,bk,"b");
    mbBox(&mb,QL(475,10),g+QL(78,10),QI(-239),QL(58,1),g+QL(82,10),QI(-159),TX_FLAT,sw,NULL);
    mcAdd(&mb);mcBoxCol(QI(53),QI(-199),QI(5),QI(39),0,g+QL(43,10));}
  /* yachts: stern-to along the quays, the big ones in the middle */
  for(q32 z=QI(-236);z<QI(-158);z+=QL(95,10)){const q32 L=rr(QI(13),QI(23));mcYacht(QI(61)+L/2,z,M_PI/2,L,QT(RNG()*4));}
  for(q32 z=QI(-232);z<QI(-160);z+=QL(105,10)){const q32 L=rr(QI(13),QI(22));mcYacht(QI(127)-L/2,z,-M_PI/2,L,QT(RNG()*4));}
  for(q32 x=QI(88);x<QI(114);x+=QL(95,10)){const q32 L=rr(QI(12),QI(18));mcYacht(x,QI(-143)-L/2,M_PI,L,QT(RNG()*4));}
  mcYacht(QI(94),QI(-200),rr(-QL(1,10),QL(1,10)),QI(42),1);mcYacht(QI(94),QI(-236),rr(-QL(1,10),QL(1,10)),QI(28),0);
  /* palms: the quays, Beau Rivage, the casino gardens, the straight */
  for(int i=0;i<26;i++){const q32 t=QD(QI(i),QI(26)),a=QM(t,TAU);const q32 x=QI(94)+QM(qsin(a),QI(40)),z=QI(-197)+QM(qcos(a),QI(62));const q32 px=clampd(x,QI(57),QI(131)),pz=clampd(z,QI(-256),QI(-139));
    if(mcHarbSD(px,pz)>QI(1)&&mcHarbSD(px,pz)<QI(6))mcPalm(px,pz);}
  for(int k=0;k<mcN;k+=11){if(mcSec[k]!=2&&mcSec[k]!=12)continue;for(int sd=-1;sd<=1;sd+=2){const V3 p=mcRP(k,sd*(MCHW+QI(3)),0);
    if(mcHarbSD(p.v[0],p.v[2])<QI(2)||!mcFree(p.v[0],p.v[2],QI(1),used,0))continue;mcPalm(p.v[0],p.v[2]);}}
  for(int i=0;i<7;i++){const q32 a=QM(QD(QI(i),QI(7)),TAU);mcPalm(QI(128)+QM(qsin(a),QI(9)),QI(-12)+QM(qcos(a),QI(6)));}
  /* the town: Riviera blocks facing the road */
  for(q32 z=-QI(10);z>QI(-326);z-=QI(15))for(q32 x=QI(8);x<QI(188);x+=QI(15)){
    const q32 px=x+rr(-QI(3),QI(3)),pz=z+rr(-QI(3),QI(3)),hw=rr(QI(4),QI(7)),hd=rr(QI(4),QL(65,10)),r=hyp2(hw,hd);
    if(nu>=160||!mcFree(px,pz,r,used,nu))continue;
    int h=-1;q32 s,u;mcProj(px,pz,&h,&s,&u);if(qabs(u)<MCHW+QI(5))continue;
    q32 yaw;if(qabs(u)<QI(40)){const q32 sg=u>0?QI(1):-QI(1);yaw=qatan2(-QM(sg,mcTZ[h]),QM(sg,mcTX[h]));}else yaw=QM(QI(QT(RNG()*4)),M_PI/2);
    int ok=1;{const q32 c=qcos(yaw),sn=qsin(yaw);for(int q=0;q<9&&ok;q++){const q32 lx=QM(hw,QI(q%3-1)),lz=QM(hd,QI(q/3-1)),wx=px+QM(c,lx)+QM(sn,lz),wz=pz-QM(sn,lx)+QM(c,lz);int hh=-1;q32 uu;mcProj(wx,wz,&hh,NULL,&uu);if(qabs(uu)<MCHW+QI(3))ok=0;}}
    if(!ok)continue;
    const int fl=3+QT(RNG()*4)+(hyp2(px-QI(150),pz+QI(70))<QI(70)?1:0);
    mcBuilding(px,pz,hw,hd,yaw,fl,QT(RNG()*10),RNG()<QL(35,100),QT(RNG()*256),-QHUGE,NULL);
    used[nu][0]=px;used[nu][1]=pz;used[nu][2]=r;nu++;}
}

/* ---- the cars: livery body (tinted), carbon parts, a wheel with the soft tyre's red stripe ---- */
#define MQC(a) QL(a,100)
static void mcBoxS(MB*b,q32 x0,q32 y0,q32 z0,q32 x1,q32 y1,q32 z1,int tex,Col3 c){mbBox(b,mind(x0,x1),mind(y0,y1),mind(z0,z1),maxd(x0,x1),maxd(y0,y1),maxd(z0,z1),tex,c,NULL);}
static void mcCarMeshes(void){
  MB b;mbInit(&b,QI(32));const Col3 L=mcol(TX_FLAT,255,255,255);
  mcHex(&b,-MQC(35),MQC(36),MQC(30),MQC(12),MQC(66),MQC(125),MQC(30),MQC(22),MQC(14),MQC(58),0,TX_FLAT,L);
  mcHex(&b,MQC(125),MQC(30),MQC(22),MQC(14),MQC(58),MQC(250),MQC(11),MQC(7),MQC(12),MQC(26),0,TX_FLAT,L);
  mcHex(&b,-MQC(195),MQC(16),MQC(8),MQC(14),MQC(42),-MQC(35),MQC(40),MQC(18),MQC(12),MQC(98),0,TX_FLAT,L);
  for(int sd=-1;sd<=1;sd+=2){const V3 P[8]={V(sd*MQC(30),MQC(14),-MQC(135)),V(sd*MQC(55),MQC(14),-MQC(135)),V(sd*MQC(55),MQC(40),-MQC(135)),V(sd*MQC(30),MQC(40),-MQC(135)),
      V(sd*MQC(36),MQC(14),MQC(40)),V(sd*MQC(86),MQC(14),MQC(40)),V(sd*MQC(86),MQC(62),MQC(40)),V(sd*MQC(36),MQC(62),MQC(40))};mcBlk(&b,P,TX_FLAT,L);
    mcBoxS(&b,sd*MQC(50),MQC(30),-MQC(278),sd*MQC(53),MQC(102),-MQC(212),TX_FLAT,L);
    mcBoxS(&b,sd*MQC(96),MQC(5),MQC(220),sd*MQC(99),MQC(30),MQC(285),TX_FLAT,L);}
  mcBoxS(&b,-QL(12,1000),MQC(45),-MQC(195),QL(12,1000),MQC(98),-MQC(45),TX_FLAT,L);
  M_F1B=mbMesh(&b);
  mbInit(&b,QI(32));const Col3 C=mcol(TX_FLAT,30,30,34),T=mcol(TX_FLAT,52,52,58),R=mcol(TX_FLAT,230,24,24),Wh=mcol(TX_FLAT,236,236,232);
  mcBoxS(&b,-MQC(85),MQC(4),-MQC(195),MQC(85),MQC(10),MQC(105),TX_FLAT,C);
  mcBoxS(&b,-MQC(50),MQC(4),-MQC(230),MQC(50),MQC(28),-MQC(195),TX_FLAT,C);
  mcBoxS(&b,-MQC(98),MQC(6),MQC(225),MQC(98),MQC(11),MQC(285),TX_FLAT,C);
  mcBoxS(&b,-MQC(95),MQC(12),MQC(222),-MQC(20),MQC(17),MQC(246),TX_FLAT,C);mcBoxS(&b,MQC(20),MQC(12),MQC(222),MQC(95),MQC(17),MQC(246),TX_FLAT,C);
  mcBoxS(&b,-MQC(50),MQC(86),-MQC(275),MQC(50),MQC(93),-MQC(242),TX_FLAT,C);mcBoxS(&b,-MQC(50),MQC(95),-MQC(248),MQC(50),MQC(100),-MQC(224),TX_FLAT,C);
  mcBoxS(&b,-MQC(50),MQC(40),-MQC(255),MQC(50),MQC(45),-MQC(230),TX_FLAT,C);mcBoxS(&b,-MQC(3),MQC(30),-MQC(250),MQC(3),MQC(88),-MQC(240),TX_FLAT,C);
  for(int sd=-1;sd<=1;sd+=2){mcBoxS(&b,sd*MQC(22),MQC(84),-MQC(32),sd*MQC(30),MQC(92),MQC(40),TX_FLAT,T);mcBoxS(&b,sd*MQC(26),MQC(62),-MQC(36),sd*MQC(32),MQC(86),-MQC(28),TX_FLAT,T);
    mcBoxS(&b,sd*MQC(30),MQC(33),MQC(170),sd*MQC(66),MQC(37),MQC(185),TX_FLAT,C);mcBoxS(&b,sd*MQC(28),MQC(45),MQC(172),sd*MQC(66),MQC(48),MQC(182),TX_FLAT,C);
    mcBoxS(&b,sd*MQC(30),MQC(33),-MQC(162),sd*MQC(62),MQC(37),-MQC(148),TX_FLAT,C);mcBoxS(&b,sd*MQC(28),MQC(44),-MQC(160),sd*MQC(62),MQC(47),-MQC(150),TX_FLAT,C);
    mcBoxS(&b,sd*MQC(48),MQC(62),MQC(50),sd*MQC(62),MQC(70),MQC(56),TX_FLAT,C);mcBoxS(&b,sd*MQC(36),MQC(60),MQC(51),sd*MQC(48),MQC(63),MQC(55),TX_FLAT,C);}
  mcBoxS(&b,-MQC(24),MQC(86),MQC(40),MQC(24),MQC(92),MQC(46),TX_FLAT,T);mcBoxS(&b,-MQC(3),MQC(62),MQC(55),MQC(3),MQC(90),MQC(66),TX_FLAT,T);
  mbQuadN(&b,V(-MQC(26),MQC(667),-MQC(30)),V(MQC(26),MQC(667),-MQC(30)),V(MQC(26),MQC(667),MQC(45)),V(-MQC(26),MQC(667),MQC(45)),TX_FLAT,C,V(0,QI(1),0),0);
  mbQuadN(&b,V(-MQC(12),MQC(82),-MQC(34)),V(MQC(12),MQC(82),-MQC(34)),V(MQC(12),MQC(96),-MQC(34)),V(-MQC(12),MQC(96),-MQC(34)),TX_FLAT,C,V(0,0,QI(1)),0);
  mcBoxS(&b,-MQC(5),MQC(30),-MQC(236),MQC(5),MQC(38),-MQC(231),TX_FLAT,R);
  mcBoxS(&b,-MQC(9),MQC(30),MQC(150),MQC(9),MQC(31),MQC(185),TX_FLAT,Wh);
  M_F1C=mbMesh(&b);
  /* 18-inch wheel: black tyre, the soft compound's red band on both sidewalls, a dark rim */
  mbInit(&b,QI(32));const Col3 TY=mcol(TX_FLAT,26,26,28),RIM=mcol(TX_FLAT,70,72,78);
  mbCyl(&b,0,0,-MQC(19),MQC(19),MQC(36),MQC(36),14,TX_FLAT,TY,1);
  for(int sd=-1;sd<=1;sd+=2){const q32 y=sd*QL(193,1000);const V3 n=V(0,sd*QI(1),0);
    for(int i=0;i<14;i++){const q32 a0=QM(QI(i)/14,TAU),a1=QM(QI(i+1)/14,TAU);
      mbQuadN(&b,V(QM(qsin(a0),MQC(26)),y,QM(qcos(a0),MQC(26))),V(QM(qsin(a1),MQC(26)),y,QM(qcos(a1),MQC(26))),V(QM(qsin(a1),MQC(31)),y,QM(qcos(a1),MQC(31))),V(QM(qsin(a0),MQC(31)),y,QM(qcos(a0),MQC(31))),TX_FLAT,R,n,0);
      mbTri(&b,V(0,y,0),V(QM(qsin(a0),MQC(21)),y,QM(qcos(a0),MQC(21))),V(QM(qsin(a1),MQC(21)),y,QM(qcos(a1),MQC(21))),TX_FLAT,RIM,7,0,&n,NULL);}}
  mbXf(&b,0,mRZ(M_PI/2));M_F1W=mbMesh(&b);
}

/* ---- driving: one physics for everybody ---- */
static void mcPlaceCar(F1*c,q32 s,q32 u){q32 x,z,y,tx,tz;mcAt(s,&x,&z,&y,&tx,&tz);
  c->x=x+QM(u,tz);c->z=z-QM(u,tx);c->y=y;c->yaw=qatan2(tx,tz);c->v=0;c->steer=0;c->sIn=0;c->gear=1;c->hint=-1;mcProj(c->x,c->z,&c->hint,&c->s,&c->u);c->tu=c->u;c->rpm=QI(4200);c->pitch=0;c->roll=0;c->skid=0;}
static void mcCarsInit(void){
  for(int i=0;i<MCNC;i++){F1*c=&mcc[i];memset(c,0,sizeof*c);c->skill=MCSK[i];c->tt=QL(7,10);
    if(i==0){mcPlaceCar(c,mcS0p-QI(52),-QL(36,10));c->parked=1;}
    else{const q32 s=qmod(mcS0p+QI(25)+QD(QM(mcLen,QI(i-1)),QI(MCNC-1)),mcLen);mcPlaceCar(c,s,mcRL[QT(QD(s,mcDS))%mcN]);c->v=QI(18);}}
}
static const q32 MCGM[9]={0,QI(24),QI(33),QI(42),QI(51),QI(59),QI(67),QI(75),QI(85)};
/* returns how hard it hit a barrier (m/s into it) */
static q32 f1Step(F1*c,q32 st,q32 thr,q32 brk,q32 dt){
  const q32 av=qabs(c->v),grip=QM(QL(88,100)+QM(QL(12,100),mind(QI(1),QD(c->tt,QL(8,10)))),QI(1)-QM(QL(15,100),c->tw));
  const q32 maxS=QD(QL(5,10),QI(1)+av/12);c->steer+=QM(QM(st,maxS)-c->steer,mind(QI(1),dt*12));
  q32 a=0;
  if(thr>0&&c->v>=-QL(5,10))a+=QM(thr,mind(QM(QL(115,10),grip),QD(QI(950),maxd(av,QI(8)))));
  if(thr>0&&c->v<-QL(5,10))a+=QM(thr,QI(14));
  if(brk>0){if(c->v>QL(5,10))a-=QM(brk,QM(QI(22)+QM(QL(32,100),c->v),grip));else if(thr<=0)a-=QM(brk,QI(5));}
  a-=QM(QM(QL(18,10000),c->v),av)+(c->v>QL(1,10)?QL(4,10):c->v<-QL(1,10)?-QL(4,10):0);
  const q32 ov=c->v;c->v=clampd(c->v+QM(a,dt),-QI(6),QI(95));
  if(thr<=0&&brk<=0&&qabs(c->v)<QL(2,10))c->v=0;
  if(ov>0&&c->v<0&&thr<=0&&brk>0&&ov>QL(5,10))c->v=0;
  /* turning: the yaw the wheels ask for, clipped by what the soft tyres can hold */
  const q32 yr0=QD(QM(c->v,qtan(c->steer)),QL(36,10)),alat=QM(c->v,yr0),amax=QM(QM(QL(98,10),QL(16,10)+QM(QL(6,10000),QM(c->v,c->v))),grip);
  q32 yr=yr0;c->skid=0;
  if(qabs(alat)>amax){yr=QD(yr0>0?amax:-amax,maxd(av,QI(1)));c->skid=mind(QI(1),QD(qabs(alat)-amax,amax));c->v=QM(c->v,QI(1)-QM(QM(c->skid,QL(6,10)),dt));c->tw=mind(QI(1),c->tw+QM(QM(c->skid,dt),QL(3,1000)));}
  c->alat=clampd(QM(c->v,yr),-QI(60),QI(60));
  c->yaw=wrapA(c->yaw+QM(yr,dt));
  c->x+=QM(QM(qsin(c->yaw),c->v),dt);c->z+=QM(QM(qcos(c->yaw),c->v),dt);
  c->tt+=QM(QM(clampd(QL(35,100)+av/150+QD(qabs(c->alat),QI(60)),0,QI(1))-c->tt,QL(15,100)),dt);
  c->tw=mind(QI(1),c->tw+QM(dt,QL(4,10000)+QD(qabs(c->alat),QI(30000))));
  if(c->gear<1)c->gear=1;
  if(c->gear<8&&av>QM(MCGM[c->gear],QL(97,100))){c->gear++;c->shift=QL(12,100);}
  else if(c->gear>1&&av<QM(MCGM[c->gear-1],QL(72,100))){c->gear--;c->shift=QL(8,100);}
  c->rpm=lerp(c->rpm,clampd(QM(QD(av,MCGM[c->gear]),QI(12000)),QI(4200),QI(12400)),mind(QI(1),dt*14));
  c->shift=maxd(0,c->shift-dt);
  /* the barriers: Monaco has no run-off */
  q32 hit=0;
  mcProj(c->x,c->z,&c->hint,&c->s,&c->u);
  const q32 lim=MCHW-QL(95,100);
  if(qabs(c->u)>lim){const int k=c->hint;const q32 sg=c->u>0?QI(1):-QI(1),over=qabs(c->u)-lim;
    c->x-=QM(QM(mcTZ[k],over),sg);c->z+=QM(QM(mcTX[k],over),sg);c->u=QM(sg,lim);
    const q32 ty=qatan2(mcTX[k],mcTZ[k]),d=wrapA(c->yaw-ty);
    if(c->v>0&&QM(d,sg)>0){const q32 sn=qabs(qsin(d)),loss=mind(QL(7,10),QM(sn,QL(16,10))+QL(3,100));hit=QM(c->v,sn);c->v=QM(c->v,QI(1)-loss);c->yaw=ty+QM(d,QL(3,10));}
    else if(c->v<0){hit=QM(-c->v,QL(5,10));c->v=QM(c->v,QL(5,10));}}
  {q32 y0,y1;mcAt(c->s,NULL,NULL,&c->y,NULL,NULL);mcAt(c->s+QI(2),NULL,NULL,&y1,NULL,NULL);mcAt(c->s-QI(2),NULL,NULL,&y0,NULL,NULL);
    q32 sl=qatan2(y1-y0,QI(4));const q32 hd=wrapA(c->yaw-qatan2(mcTX[c->hint],mcTZ[c->hint]));if(qabs(hd)>M_PI/2)sl=-sl;c->pitch=-sl;}
  c->roll+=QM(clampd(QM(c->alat,QL(15,10000)),-QL(5,100),QL(5,100))-c->roll,mind(QI(1),dt*6));
  return hit;
}
static void mcLapCross(F1*c,q32 olds){
  const q32 a=mcRel(olds),b=mcRel(c->s);
  if(a>QM(mcLen,QL(75,100))&&b<QM(mcLen,QL(25,100)))c->lap++;
  else if(a<QM(mcLen,QL(25,100))&&b>QM(mcLen,QL(75,100)))c->lap--;}
static q32 mcProg(const F1*c){return c->fin?QI(100000)*4-c->finT:QM(QI(c->lap),mcLen)+mcRel(c->s);}
static int mcRank(int i){int r=1;const q32 p=mcProg(&mcc[i]);for(int k=0;k<MCNC;k++)if(k!=i&&mcProg(&mcc[k])>p)r++;return r;}
static void mcSync(void){const F1*c=&mcc[0];PL.x=c->x;PL.z=c->z;PL.y=c->y+QL(3,10);PL.yaw=c->yaw;PL.vx=PL.vz=PL.vy=0;PL.grounded=1;PL.crouch=1;PL.ch=QI(1);PL.bobAmt=0;PL.jumpBuf=0;}
static void mcEnter(void){F1*c=&mcc[0];mcIn=1;c->parked=0;mcLapOn=0;c->lapT=0;mcCY=c->yaw;mcSync();
  sndTone(0,QL(6,10),OSC_SAW,QI(90),QI(260),QL(3,100),0,1);sndNoise(0,QL(3,10),FT_BP,QI(500),QI(1),QL(5,100),0,QI(900));
  toast("FRESH SOFTS \xc2\xb7 THE RED STRIPE \xc2\xb7 MAXIMUM GRIP",0xffff3b30,QL(24,10));toast("W gas \xc2\xb7 S brake \xc2\xb7 A/D steer \xc2\xb7 V camera \xc2\xb7 F climb out when stopped",0xffe8e4d2,QI(4));}
static void mcExit(void){F1*c=&mcc[0];mcIn=0;c->parked=1;c->v=0;c->steer=0;c->sIn=0;
  const q32 ox=-mcTZ[c->hint],oz=mcTX[c->hint];PL.x=c->x+QM(ox,QL(19,10));PL.z=c->z+QM(oz,QL(19,10));PL.y=groundAt(PL.x,PL.z,c->y+QI(1));PL.ecam=PL.y+QL(162,100);
  PL.vx=PL.vz=PL.vy=0;PL.crouch=0;PL.ch=0;PL.grounded=1;PL.pitch=0;}
static void mcRaceStart(void){
  mcRace=1;mcRT=0;mcLit=0;mcGoT=QI(5)+rnd(QL(4,10),QL(19,10));mcPlace=0;mcRaceT=0;
  static const int ORDER[MCNC]={1,2,3,0,4,5};
  for(int g=0;g<MCNC;g++){F1*c=&mcc[ORDER[g]];mcPlaceCar(c,mcS0p-QI(6)-QM(QI(g),QL(75,10)),g&1?QL(23,10):-QL(23,10));c->lap=0;c->fin=0;c->place=0;c->tw=0;c->tt=QL(75,100);c->parked=0;}
  mcIn=1;mcCY=mcc[0].yaw;mcSync();
  toast("THE MONACO GRAND PRIX \xc2\xb7 3 LAPS \xc2\xb7 YOU START P4",0xffff3b30,QI(3));toast("Five red lights. When they go out: GO.",0xffe8e4d2,QI(3));
}
static void mcRaceEnd(void){mcRace=0;for(int i=1;i<MCNC;i++)mcc[i].fin=0;}
static void mcWaterOut(void){
  q32 x=PL.x,z=PL.z;
  if(mcHarbSD(x,z)<QI(1)){const q32 d[4]={x-QI(60),QI(128)-x,z+QI(252),-QI(142)-z};int b=0;for(int i=1;i<4;i++)if(d[i]<d[b])b=i;
    if(b==0)x=QI(56);else if(b==1)x=QI(132);else if(b==2)z=QI(-256);else z=QI(-138);}
  else{int h=-1;q32 u;mcProj(x,z,&h,NULL,&u);const q32 sg=u>0?QI(1):-QI(1),uu=QM(sg,MCHW+QI(2));x=mcX[h]+QM(uu,mcTZ[h]);z=mcZ[h]-QM(uu,mcTX[h]);}
  PL.x=x;PL.z=z;PL.y=groundAt(x,z,QI(60));PL.ecam=PL.y+QL(162,100);PL.vx=PL.vz=PL.vy=0;PL.grounded=1;mcSplashT=QI(3);
  sndNoise(0,QL(6,10),FT_LP,QI(900),QL(6,10),QL(15,100),0,QI(300));toast("SPLASH! A WATER TAXI FISHES YOU OUT",0xff9fd8ff,QL(24,10));}
/* AI: chase a point ahead on the racing line, slow for the corners, go round slower cars and anything stopped */
typedef struct{q32 s,u,v;int parked;}MObs;
static void mcAI(F1*c,int i,const MObs*ob,int no,q32 dt){
  if(c->parked){c->v=0;return;}
  const q32 v=maxd(c->v,0);const int k=c->hint;q32 want=mcRL[k],vcap=QHUGE;
  for(int j=0;j<no;j++){if(j==i)continue;const MObs*o=&ob[j];const q32 ds=mcWrap(o->s-c->s);if(ds<=0||ds>QI(14)+QM(v,QL(8,10)))continue;
    if(qabs(o->u-want)<QL(24,10)&&(o->v<v-QI(1)||o->parked)){want=clampd(o->u+(o->u>0?-QI(3):QI(3)),-(MCHW-QL(13,10)),MCHW-QL(13,10));}
    if(ds<QI(11)&&qabs(o->u-c->u)<QL(21,10))vcap=mind(vcap,maxd(0,o->v-QI(1)));}
  c->tu+=QM(want-c->tu,mind(QI(1),QM(dt,QL(15,10))));
  const q32 look=QI(7)+QM(v,QL(45,100));q32 px,pz,ux,uz;mcAt(c->s+look,&px,&pz,NULL,&ux,&uz);px+=QM(uz,c->tu);pz-=QM(ux,c->tu);
  const q32 d=wrapA(qatan2(px-c->x,pz-c->z)-c->yaw),ang=qatan(QD(QM(QL(72,10),qsin(d)),look)),maxS=QD(QL(5,10),QI(1)+v/12);
  const q32 st=clampd(QD(ang,maxS),QI(-1),QI(1));
  q32 vt=QM(mind(mcV[k],mcV[(k+4)%mcN]),c->skill);if(c->fin)vt=QM(vt,QL(55,100));vt=mind(vt,vcap);
  const q32 thr=v<vt-QI(1)?QI(1):v<vt?QL(4,10):0,brk=v>vt+QL(15,10)?clampd(QD(v-vt,QI(6)),QL(2,10),QI(1)):0;
  const q32 olds=c->s;const q32 hit=f1Step(c,st,thr,brk,dt);mcLapCross(c,olds);(void)hit;
}
static void mcSparks(const F1*c,q32 hit){const q32 sx=c->x+QM(qsin(c->yaw),QI(1)),sz=c->z+QM(qcos(c->yaw),QI(1));
  for(int k=0;k<8;k++)addPart((Part){.k=3,.x=sx+rnd(-QL(5,10),QL(5,10)),.y=c->y+QL(3,10),.z=sz+rnd(-QL(5,10),QL(5,10)),.vx=rnd(QI(-3),QI(3)),.vy=rnd(QI(1),QI(4)),.vz=rnd(QI(-3),QI(3)),.life=QL(5,10),.max=QL(5,10),.size=QL(4,100)});
  sndNoise(0,QL(3,10),FT_LP,QI(700),QL(7,10),mind(QL(3,10),QM(hit,QL(3,100))),panOf(c->x,c->z),QI(200));sndNoise(0,QL(15,100),FT_BP,QI(2400),QI(2),QL(6,100),panOf(c->x,c->z),0);}
static void mcUpdate(q32 dt){
  if(!mcBuilt)return;
  mcT+=dt;mcBumpT=maxd(0,mcBumpT-dt);mcSplashT=maxd(0,mcSplashT-dt);
  if(!mcSeen&&PL.z<-QI(6)){mcSeen=1;score+=QI(100);toast("THE SOUTH COAST \xc2\xb7 A STREET CIRCUIT BY THE SEA \xc2\xb7 +100",0xffff3b30,QL(26,10));}
  if(mcIn&&!mcFar){setFar(QI(150),QI(60));mcFar=1;}else if(!mcIn&&mcFar){setFar(QI(82),QI(26));mcFar=0;}
  if(!mcIn&&PL.z<0&&PL.grounded&&mcH(PL.x,PL.z)<-QL(6,10))mcWaterOut();
  /* the start: five red lights, one a second, then out */
  if(mcRace==1){mcRT+=dt;const int n=mind(QI(5),qfloor(mcRT))>>32;if(n>mcLit){mcLit=n;sndTone(0,QL(18,100),OSC_SQUARE,QI(440),QI(440),QL(7,100),0,0);}
    if(mcRT>=mcGoT){mcRace=2;mcRaceT=0;mcLit=0;sndTone(0,QL(4,10),OSC_SQUARE,QI(880),QI(880),QL(8,100),0,0);toast("LIGHTS OUT AND AWAY WE GO!",0xffff3b30,QL(18,10));}}
  else if(mcRace==2){mcRaceT+=dt;if(mcRaceT>QI(480)){toast("THE RACE TIMED OUT",0xffb9b39a,QI(2));mcRaceEnd();}}
  else if(mcRace==3){mcRaceT+=dt;mcEndT+=dt;if(mcEndT>QI(9))mcRaceEnd();}
  /* who is where on the track */
  MObs ob[MCNC+1];int no=0;for(int i=0;i<MCNC;i++){const F1*c=&mcc[i];ob[no++]=(MObs){c->s,c->u,c->v,c->parked||(i==0&&!mcIn)};}
  mcPedOn=0;if(!mcIn&&PL.z<0){mcProj(PL.x,PL.z,&mcPH,&mcPS,&mcPU);mcPedOn=qabs(mcPU)<MCHW+QL(3,10)&&qabs(PL.y-mcY[mcPH])<QI(2);if(mcPedOn)ob[no++]=(MObs){mcPS,mcPU,0,1};}
  /* your car */
  F1*p=&mcc[0];
  if(mcIn){const q32 st=QI(((K[KC_D]||K[KC_RIGHT])?1:0)-((K[KC_A]||K[KC_LEFT])?1:0)),thr=(K[KC_W]||K[KC_UP])?QI(1):0,brk=(K[KC_S]||K[KC_DOWN])?QI(1):0;
    p->sIn+=clampd(st-p->sIn,-QM(dt,QI(5)),QM(dt,QI(5)));
    if(mcRace==1){p->v=0;p->rpm=lerp(p->rpm,thr?QI(11000):QI(4200),mind(QI(1),dt*5));}
    else{const q32 olds=p->s;const q32 hit=f1Step(p,p->sIn,thr,brk,dt);const int lap0=p->lap;mcLapCross(p,olds);
      if(hit>QI(2)&&p->wallCd<=0){mcSparks(p,hit);shake+=mind(QL(6,10),QM(hit,QL(4,100)));p->wallCd=QL(3,10);}
      if(mcRace==0&&p->lap!=lap0){if(p->lap>lap0&&mcLapOn){char b[96],t[16];p->last=p->lapT;const int nb=mcBest<=0||p->last<mcBest;if(nb)mcBest=p->last;fmtRace(t,sizeof t,p->last);
          snprintf(b,sizeof b,"LAP %s%s",t,nb?" \xc2\xb7 NEW BEST":"");toast(b,nb?0xffb06aff:0xffe8e4d2,QI(2));score+=QI(nb?60:20);sndCheckpoint();}
        if(p->lap>lap0){mcLapOn=1;p->lapT=0;}}
      if(mcRace==2&&!p->fin&&p->lap>lap0&&p->lap>1&&p->lap<=MCLAPS){char b[64];snprintf(b,sizeof b,"LAP %d/%d \xc2\xb7 %s",p->lap,MCLAPS,ORD[mcRank(0)-1]);toast(b,0xffff3b30,QL(16,10));sndCheckpoint();}
      if(mcRace==2&&p->lap>MCLAPS&&!p->fin){p->fin=1;p->finT=mcRaceT;p->place=++mcPlace;const int pl=p->place,pts=pl==1?1500:pl==2?1000:pl==3?700:300;score+=QI(pts);
        char b[96],t[16];fmtRace(t,sizeof t,p->finT);snprintf(b,sizeof b,"CHEQUERED FLAG \xc2\xb7 %s \xc2\xb7 %s \xc2\xb7 +%d",t,ORD[pl-1],pts);toast(b,0xffff3b30,QI(4));
        if(pl==1)toast("YOU WON THE MONACO GRAND PRIX! INTO THE HARBOUR WITH YOU... (NOT REALLY)",0xffffd400,QI(4));
        sndNoise(0,QL(28,10),FT_BP,QI(1400),QL(6,10),QL(12,100),0,QI(900));for(int q=0;q<6;q++)sndTone(q*QL(9,100),QL(2,10),OSC_SQUARE,523*qpow(QL(126,100),QI(q%3))*(q>=3?2:1),523*qpow(QL(126,100),QI(q%3))*(q>=3?2:1),QL(6,100),0,0);
        mcRace=3;mcEndT=0;}}
    p->lapT+=dt;p->wallCd=maxd(0,p->wallCd-dt);
    /* engine, gearshifts, tyre squeal, smoke */
    p->engT-=dt;if(p->engT<=0){p->engT=QL(35,1000);const q32 f=p->rpm/20,g=QL(8,1000)+QM(thr,QL(9,1000));sndTone(0,QL(6,100),OSC_SAW,f,QM(f,QL(101,100)),g,0,0);sndTone(0,QL(6,100),OSC_SQUARE,f/2,f/2,QL(4,1000),0,0);}
    if(p->shift>QL(1,10)){p->shift=QL(1,10);sndNoise(0,QL(5,100),FT_BP,QI(900),QI(2),QL(5,100),0,0);}
    if(p->skid>QL(15,100)){p->skidT-=dt;if(p->skidT<=0){p->skidT=QL(7,100);sndNoise(0,QL(1,10),FT_BP,QI(2600),QI(5),QL(3,100)+QM(p->skid,QL(5,100)),0,0);
      for(int sd=-1;sd<=1;sd+=2)addPart((Part){.k=1,.x=p->x-QM(qsin(p->yaw),QL(15,10))+QM(qcos(p->yaw),sd*QL(8,10)),.y=p->y+QL(25,100),.z=p->z-QM(qcos(p->yaw),QL(15,10))-QM(qsin(p->yaw),sd*QL(8,10)),.vx=rnd(-QL(5,10),QL(5,10)),.vy=rnd(QL(3,10),QL(8,10)),.vz=rnd(-QL(5,10),QL(5,10)),.life=QL(12,10),.max=QL(12,10),.size=rnd(QL(2,10),QL(35,100)),.rot=rnd(0,TAU),.rv=QL(3,10),.grow=QL(9,10)});}}
    mcSync();}
  /* the others */
  for(int i=1;i<MCNC;i++){F1*c=&mcc[i];if(mcRace==1){c->v=0;continue;}const int lap0=c->lap;mcAI(c,i,ob,no,dt);
    if(mcRace==2&&!c->fin&&c->lap>MCLAPS&&lap0<=MCLAPS){c->fin=1;c->finT=mcRaceT;c->place=++mcPlace;}}
  /* cars bump each other (in track space) */
  for(int i=0;i<MCNC;i++)for(int j=i+1;j<MCNC;j++){F1*a=&mcc[i],*b=&mcc[j];const q32 ds=mcWrap(b->s-a->s),du=b->u-a->u;
    if(qabs(ds)>=QI(5)||qabs(du)>=QL(195,100)||qabs(a->y-b->y)>QI(2))continue;
    const q32 os=QI(5)-qabs(ds),ou=QL(195,100)-qabs(du);
    if(ou<QM(os,QL(6,10))){const q32 m=ou/2+QL(1,100),sg=du>0?QI(1):-QI(1);
      a->x-=QM(QM(mcTZ[a->hint],m),sg);a->z+=QM(QM(mcTX[a->hint],m),sg);a->u-=QM(m,sg);b->x+=QM(QM(mcTZ[b->hint],m),sg);b->z-=QM(QM(mcTX[b->hint],m),sg);b->u+=QM(m,sg);}
    else{F1*r=ds>0?a:b,*f=ds>0?b:a;r->x-=QM(mcTX[r->hint],os);r->z-=QM(mcTZ[r->hint],os);r->s-=os;if(r->v>f->v){const q32 vv=(r->v+f->v)/2;r->v=QM(vv,QL(97,100));if(!f->parked)f->v=vv;}}
    if((i==0&&mcIn)&&mcBumpT<=0){mcBumpT=QL(4,10);sndNoise(0,QL(2,10),FT_LP,QI(500),QL(8,10),QL(15,100),0,QI(200));shake+=QL(2,10);}}
  /* people on the track get shoved out of the way */
  if(mcPedOn)for(int i=0;i<MCNC;i++){const F1*c=&mcc[i];if(i==0&&!mcIn)continue;const q32 fx=qsin(c->yaw),fz=qcos(c->yaw),dx=PL.x-c->x,dz=PL.z-c->z,lz=QM(dx,fx)+QM(dz,fz),lx=QM(dx,fz)-QM(dz,fx);
    if(qabs(lz)<QL(29,10)&&qabs(lx)<QL(13,10)){const q32 sg=lx>0?QI(1):-QI(1),push=QL(13,10)-qabs(lx);PL.x+=QM(QM(fz,push),sg);PL.z-=QM(QM(fx,push),sg);
      if(qabs(c->v)>QI(5)){PL.vx=QM(QM(fz,sg),QI(6))+QM(fx,c->v/3);PL.vz=QM(QM(-fx,sg),QI(6))+QM(fz,c->v/3);PL.vy=QI(5);PL.grounded=0;PL.hurt=mind(QI(1),PL.hurt+QL(3,10));shake+=QL(3,10);
        if(mcBumpT<=0){mcBumpT=QI(2);toast("YELLOW FLAGS! GET BEHIND THE BARRIERS",0xffffd400,QI(2));sndNoise(0,QL(3,10),FT_LP,QI(400),QL(8,10),QL(2,10),0,QI(150));}}}}
  /* the nearest other car, heard with a little doppler */
  {int bi=-1;q32 bd=QI(75);for(int i=0;i<MCNC;i++){if(i==0&&mcIn)continue;const F1*c=&mcc[i];if(c->parked||c->v<QI(2))continue;const q32 d=hyp2(c->x-PL.x,c->z-PL.z);if(d<bd){bd=d;bi=i;}}
    static q32 aiT=0;aiT-=dt;if(bi>=0&&aiT<=0){aiT=QL(6,100);const F1*c=&mcc[bi];const q32 dx=PL.x-c->x,dz=PL.z-c->z,l=maxd(bd,QI(1)),vr=clampd(QD(QM(QM(qsin(c->yaw),c->v),dx)+QM(QM(qcos(c->yaw),c->v),dz),l),-QI(150),QI(150));
      const q32 f=QM(c->rpm/20,QD(QI(340),QI(340)-vr)),k=QI(1)-QD(bd,QI(75)),g=QM(QM(k,k),QL(2,100));sndTone(0,QL(8,100),OSC_SAW,f,f,g,panOf(c->x,c->z),0);sndTone(0,QL(8,100),OSC_SQUARE,f/2,f/2,g/3,panOf(c->x,c->z),0);}}
}

/* ---- drawing: water, cars, the start lights, the tunnel lamps, the marshal ---- */
static q32 mcWY(q32 x,q32 z){return QM(QL(5,100),qsin(QM(x,QL(7,10))+QM(mcT,QL(13,10))))+QM(QL(4,100),qsin(QM(z,QL(9,10))-QM(mcT,QL(17,10))+QM(x,QL(3,10))));}
static void mcWaterTri(q32 ax,q32 ay,q32 az,q32 bx,q32 by,q32 bz,q32 cx,q32 cy,q32 cz,q32 dep,int mask){
  const q32 ux=bx-ax,uy=by-ay,uz=bz-az,vx=cx-ax,vy=cy-ay,vz=cz-az;
  q32 nx=QM(uy,vz)-QM(uz,vy),ny=QM(uz,vx)-QM(ux,vz),nzz=QM(ux,vy)-QM(uy,vx);q32 nl=hyp3(nx,ny,nzz);if(nl==0)nl=QI(1);if(ny<0)nl=-nl;nx=QD(nx,nl);ny=QD(ny,nl);nzz=QD(nzz,nl);
  const q32 mx=(ax+bx+cx)/3,my=(ay+by+cy)/3,mz=(az+bz+cz)/3;
  q32 ex=mx-CX,ey=my-CY,ez=mz-CZ;q32 el=hyp3(ex,ey,ez);if(el==0)el=QI(1);ex=QD(ex,el);ey=QD(ey,el);ez=QD(ez,el);
  const q32 dn=QM(ex,nx)+QM(ey,ny)+QM(ez,nzz);if(dn>=0)return;
  const q32 dk=clampd(QD(dep,QI(3)),0,QI(1)),fm=dep<QL(2,10)?QM(QM(QI(1)-QD(maxd(0,dep),QL(2,10)),QL(7,10)+QM(QL(3,10),qsin(mcT*3+QM(mx,QL(23,10))+QM(mz,QL(17,10))))),QL(6,10)):0;
  q32 r=lerp(QI(46),QI(10),dk),g=lerp(QI(170),QI(84),dk),b=lerp(QI(186),QI(150),dk),a=clampd(QL(6,10)+QM(dep,QL(25,100)),QL(6,10),dep>QI(3)?QI(1):QL(92,100));
  if(MODE==M_VECTOR){const q32 k=QL(55,100)+QM(QL(45,100),fm);setWire(60*k+190*fm,150*k+100*fm,255*k);MCR=MCG=MCB=0;MBL=0;MTWO=1;}
  else if(MODE==RTM){r=lerp(r,QI(245),fm);g=lerp(g,QI(250),fm);b=lerp(b,QI(250),fm);MCR=r;MCG=g;MCB=b;MA=maxd(a,QM(QL(92,100),fm));MBL=3;MTWO=1;}
  else if(LUSHY){
    const q32 ry=ey-QM(2*dn,ny),sp=QM((ex-QM(2*dn,nx)),LX)+QM(ry,LY)+QM((ez-QM(2*dn,nzz)),LZ),fr=QL(1,10)+QM(QL(9,10),qpow(QI(1)+dn,QI(4))),t=ry>0?qsqrt(mind(QI(1),QD(qasin(mind(QI(1),ry)),QL(125,100)))):0;
    r=lerp(r,lerp(LFOG[0],LZEN[0],t),fr);g=lerp(g,lerp(LFOG[1],LZEN[1],t),fr);b=lerp(b,lerp(LFOG[2],LZEN[2],t),fr);
    const q32 dif=QL(84,100)+QM(QL(3,10),maxd(0,QM(nx,LX)+QM(ny,LY)+QM(nzz,LZ)));r=QM(r,dif);g=QM(g,dif);b=QM(b,dif);
    const q32 spec=sp>0?QM(qpow(sp,QI(10)),QL(5,10))+QM(qpow(sp,QI(60)),QL(14,10)):0;if(spec>QL(1,100)){r+=spec*255;g+=spec*250;b+=spec*230;a=maxd(a,mind(QI(1),spec));}
    r=lerp(r,QI(248),fm);g=lerp(g,QI(252),fm);b=lerp(b,QI(252),fm);a=maxd(a,QM(QL(92,100),fm));
    MCR=r>QI(255)?QI(255):r;MCG=g>QI(255)?QI(255):g;MCB=b>QI(255)?QI(255):b;MA=a;MBL=3;MTWO=1;}
  else{const q32 dif=QL(75,100)+QM(QL(35,100),maxd(0,QM(nx,LX)+QM(ny,LY)+QM(nzz,LZ)));r=lerp(QM(QM(r,QL(8,10)),dif),QI(240),fm);g=lerp(QM(QM(g,QL(8,10)),dif),QI(245),fm);b=lerp(QM(QM(b,QL(85,100)),dif),QI(245),fm);MCR=mind(QI(255),r);MCG=mind(QI(255),g);MCB=mind(QI(255),b);MA=maxd(a,QM(QL(9,10),fm));MBL=3;MTWO=1;}
  camXf(ax,ay,az,0);camXf(bx,by,bz,5);camXf(cx,cy,cz,10);CV[3]=CV[4]=CV[8]=CV[9]=CV[13]=CV[14]=0;tri3(MODE==M_VECTOR?mask:0);MTWO=0;MBL=0;
}
static void mcWaterRect(q32 x0,q32 x1,q32 z0,q32 z1){
  const q32 a=maxd(x0,CX-FAR),b=mind(x1,CX+FAR),c=maxd(z0,CZ-FAR),d=mind(z1,CZ+FAR);if(a>=b||c>=d)return;
  static q32 XS[128],ZS[128],YY[128*128],DD[128*128];
  const int nx=seaList(XS,128,a,b,CX),nz=seaList(ZS,128,c,d,CZ);
  for(int j=0;j<nz;j++)for(int i=0;i<nx;i++){const int o=j*nx+i;YY[o]=mcWY(XS[i],ZS[j]);DD[o]=YY[o]-mcH(XS[i],ZS[j]);}
  for(int j=0;j+1<nz;j++)for(int i=0;i+1<nx;i++){const int p=j*nx+i,q=p+1,r=p+nx+1,s=p+nx;
    if(maxd(maxd(DD[p],DD[q]),maxd(DD[r],DD[s]))<-QL(5,100))continue;
    const q32 xa=XS[i],xb=XS[i+1],za=ZS[j],zb=ZS[j+1];
    mcWaterTri(xa,YY[p],za,xb,YY[q],za,xb,YY[r],zb,maxd(0,(DD[p]+DD[q]+DD[r])/3),1);mcWaterTri(xa,YY[p],za,xb,YY[r],zb,xa,YY[s],zb,maxd(0,(DD[p]+DD[r]+DD[s])/3),4);}
}
static void mcDrawCar(const F1*c,int i,int cock){
  const M34 M=mC(4,mT(c->x,c->y,c->z),mRY(c->yaw),mRX(c->pitch),mRZ(c->roll));
  setWire(QM(MCLIV[i][0],QI(200))+QI(55),QM(MCLIV[i][1],QI(200))+QI(55),QM(MCLIV[i][2],QI(200))+QI(55));
  drawMeshO(&M_F1B,M,DO(.tint=MCLIV[i]));drawMesh(&M_F1C,M);
  for(int w=0;w<4;w++){const q32 sx=(w&1)?QI(1):-QI(1);
    drawMesh(&M_F1W,w<2?mMul(M,mC(2,mT(QM(sx,QL(82,100)),QL(36,100),QL(178,100)),mRY(c->steer))):mMul(M,mC(2,mT(QM(sx,QL(8,10)),QL(36,100),-QL(155,100)),mS(QL(11,10),QI(1),QI(1)))));}
  if(!cock)drawMeshO(&M_ICO,mMul(M,mC(2,mT(0,QL(8,10),-QL(15,100)),mS(QL(15,100),QL(16,100),QL(18,100)))),DO(.tint=MCHEL[i]));
}
static void mcDraw(void){
  if(!mcBuilt||CZ>FAR+QI(4))return;
  mcWaterRect(QI(54),QI(134),QI(-258),QI(-136));mcWaterRect(QI(-40),QI(262),QI(-440),QI(-282));mcWaterRect(QI(186),QI(262),QI(-282),QI(-30));
  for(int i=0;i<MCNC;i++){const F1*c=&mcc[i];if(hyp2(c->x-CX,c->z-CZ)>FAR+QI(6))continue;mcDrawCar(c,i,i==0&&mcIn&&!thirdPerson);}
  /* start lights on the gantry: five pods of two */
  {q32 x,z,y,tx,tz;mcAt(mcS0p,&x,&z,&y,&tx,&tz);if(hyp2(x-CX,z-CZ)<FAR){const M34 R=mRY(qatan2(tx,tz));static const q32 RD[3]={QI(1),QL(8,100),QL(6,100)},DK[3]={QL(18,100),QL(16,100),QL(16,100)};
    for(int p=0;p<5;p++)for(int r=0;r<2;r++){const q32 u=QM(QI(p-2),QL(8,10)),px=x+QM(u,tz)-QM(tx,QL(4,10)),pz=z-QM(u,tx)-QM(tz,QL(4,10)),py=y+QL(66,10)-QM(QI(r),QL(42,100));
      if(mcRace==1&&p<mcLit){setWire(QI(255),QI(40),QI(30));glowBox(px,py,pz,QL(3,10),QL(3,10),QL(8,100),R,RD);}else drawMeshO(&M_UNIT,mC(3,mT(px,py,pz),R,mS(QL(3,10),QL(3,10),QL(8,100))),DO(.tint=DK));}}}
  /* tunnel lamps */
  {static const q32 TL[3]={QI(1),QL(88,100),QL(62,100)};setWire(QI(255),QI(220),QI(150));
    for(int k=0;k<mcN;k+=6){if(!mcTun[k]||hyp2(mcX[k]-CX,mcZ[k]-CZ)>FAR)continue;const M34 R=mRY(qatan2(mcTX[k],mcTZ[k]));
      for(int sd=-1;sd<=1;sd+=2){const V3 p=mcRP(k,sd*QI(3),QL(61,10));glowBox(p.v[0],p.v[1],p.v[2],QL(25,100),QL(6,100),QL(15,10),R,TL);}}}
  /* the race marshal with a flag: green in practice, chequered at the finish */
  if(hyp2(mcMX-CX,mcMZ-CZ)<QI(60)){const M34 B=mC(2,mT(mcMX,mcMY,mcMZ),mRY(mcMYaw));static const q32 OR[3]={QI(1),QL(5,10),QL(1,10)},DKB[3]={QL(2,10),QL(2,10),QL(24,100)},SKN[3]={QL(93,100),QL(76,100),QL(62,100)},GF[3]={QL(1,10),QL(75,100),QL(25,100)},WH[3]={QI(1),QI(1),QI(1)},BKF[3]={QL(1,10),QL(1,10),QL(1,10)};
    setWire(QI(255),QI(160),QI(60));
    part3(B,-QL(11,100),QL(42,100),0,QL(16,100),QL(84,100),QL(18,100),TX_FLAT,DKB);part3(B,QL(11,100),QL(42,100),0,QL(16,100),QL(84,100),QL(18,100),TX_FLAT,DKB);
    part3(B,0,QL(118,100),0,QL(44,100),QL(7,10),QL(26,100),TX_FLAT,OR);part3(B,0,QL(165,100),0,QL(2,10),QL(24,100),QL(22,100),TX_FLAT,SKN);
    const q32 wv=mcRace==3?QM(qsin(mcT*9),QL(6,10)):QM(qsin(mcT*2),QL(15,100));const M34 A=mMul(B,mC(2,mT(QL(28,100),QL(145,100),0),mRZ(QL(25,10)+wv)));part3(A,0,QL(35,100),0,QL(1,10),QL(7,10),QL(1,10),TX_FLAT,OR);
    if(mcRace!=1){const M34 F=mMul(A,mT(0,QL(75,100),0));if(mcRace==3){for(int a=0;a<4;a++)for(int b=0;b<3;b++)part3(F,QL(12,100)+QM(QI(a),QL(15,100)),QM(QI(b),QL(15,100)),0,QL(15,100),QL(15,100),QL(2,100),TX_FLAT,((a+b)&1)?BKF:WH);}
      else part3(F,QL(32,100),QL(15,100),0,QL(6,10),QL(45,100),QL(2,100),TX_FLAT,GF);}}
}
static void mcCam(q32*cx,q32*cy,q32*cz,q32*yaw,q32*pit){
  const F1*c=&mcc[0];
  if(thirdPerson){mcCY+=QM(wrapA(c->yaw-mcCY),mind(QI(1),lastDt*5));const q32 d=QL(68,10);*cx=c->x-QM(qsin(mcCY),d);*cz=c->z-QM(qcos(mcCY),d);*cy=maxd(c->y+QL(24,10),terrainH(*cx,*cz)+QI(1));*yaw=mcCY;*pit=-QL(15,100);}
  else{const q32 b=-QL(70,100);*cx=c->x+QM(qsin(c->yaw),b);*cz=c->z+QM(qcos(c->yaw),b);*cy=c->y+QL(145,100)-QM(c->pitch,b);*yaw=c->yaw;*pit=-c->pitch-QL(8,100);mcCY=c->yaw;}
}
/* ---- PEACE plumbing ---- */
static int mcTarget(q32 best){
  (void)best;mcTgt=-1;if(!mcBuilt)return 0;
  if(mcIn){if(mcRace==1)snprintf(pPrompt,sizeof pPrompt,"lights\xe2\x80\xa6 %d",mcLit);
    else if(qabs(mcc[0].v)<QI(2)){snprintf(pPrompt,sizeof pPrompt,mcRace==2?"*F* retire from the race":"*F* climb out");mcTgt=2;}else pPrompt[0]=0;return 1;}
  if(PL.z>QI(2))return 0;
  const F1*c=&mcc[0];
  if(hyp2(c->x-PL.x,c->z-PL.z)<QL(34,10)&&qabs(c->y-PL.y)<QI(2)){mcTgt=0;snprintf(pPrompt,sizeof pPrompt,"*F* drive your F1 car \xc2\xb7 soft tyres");return 1;}
  if(hyp2(mcMX-PL.x,mcMZ-PL.z)<QL(26,10)){if(mcRace){snprintf(pPrompt,sizeof pPrompt,"the Grand Prix is on");return 1;}
    mcTgt=1;snprintf(pPrompt,sizeof pPrompt,"*F* start the Monaco Grand Prix \xc2\xb7 3 laps \xc2\xb7 5 rivals");return 1;}
  return 0;
}
static void mcUse(void){
  if(mcIn){if(mcRace==1)return;if(qabs(mcc[0].v)>=QI(2))return;if(mcRace==2){toast("RETIRED. THE MARSHALS PUSH YOU INTO THE PIT BOX.",0xffb9b39a,QL(24,10));mcRaceEnd();}mcExit();return;}
  if(mcTgt==0)mcEnter();else if(mcTgt==1&&!mcRace)mcRaceStart();
}
static void mcBuild(void){
  if(mcBuilt)return;mcBuilt=1;mcBuildF=1;const uint32_t saved=rngState;rngSeed(19290414);
  mcTrack();mcGrid();mcGroundMesh();mcRoadMesh();mcTown();mcCarMeshes();
  {const V3 m=mcSP(mcS0p+QI(4),-(MCHW+QL(28,10)),0);mcMX=m.v[0];mcMZ=m.v[2];mcMY=terrainH(mcMX,mcMZ);mcMYaw=M_PI/2;mcCircCol(mcMX,mcMZ,QL(3,10),mcMY+QL(18,10));}
  mcCarsInit();
  mcBuildF=0;rngState=saved;
}
static void mcOff(void){
  if(mcFar){setFar(QI(82),QI(26));mcFar=0;}
  if(!mcBuilt)return;
  mcIn=0;mcRace=0;mcLit=0;mcCarsInit();
  if(PL.z<QI(1)){PL.z=QL(15,10);PL.x=clampd(PL.x,QI(1),QI(WORLD-1));PL.y=terrainH(PL.x,PL.z);PL.vy=0;PL.crouch=0;PL.ch=0;}
}
static void mcReset(void){if(mcFar){setFar(QI(82),QI(26));mcFar=0;}mcIn=0;mcRace=0;mcLit=0;mcSeen=0;mcBest=0;mcLapOn=0;mcPH=-1;if(mcBuilt)mcCarsInit();}
#undef MQC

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
#define KB QI(15)       /* keep body half size */
#define KTR QL(65,10)       /* keep tower radius */
#define KTY QI(21)      /* roof terrace */
#define KSR QL(445,100)      /* staircase well */
#define KNS 28        /* steps per turn of each helix (one turn per floor) */
#define KUP 40        /* steps of helix A above the terrace, up the lantern */
#define KGZ (-QI(112))  /* the slipgate, on the avenue south of the chateau */
#define KRMAX QI(300)
static const q32 KFY[4]={0,QI(7),QI(14),QI(21)};
typedef struct{uint8_t k;q32 x,z,hx,hz,c,s,r,y0,y1;}KCol;  /* k: 0 cylinder, 1 box (yaw c,s), 2 slab with a round hole at (c,s) radius r, 3 ring sector r hx..hz angles c..s */
static KCol*kcol=NULL;static int nKcol=0,capKcol=0;
#define KGN 80
#define KGC QI(8)
static IList kgrid[KGN*KGN];
static Static*KSTv=NULL;static int nKST=0,capKST=0;
static int chBuilt=0;static q32 chT=0,chGateCD=0,chPrevD=0,chPrevDH=0,chFlash=0;
static char chWhere[80],chPrompt[120],chSay[160];static q32 chSayT=0;static int chSayI=-1,chSeen=0;
/* the dacha slipgate */
static int sgPlot=-1,sgBuilt=0;static q32 sgX,sgZ,sgY,sgYaw;
static void kAddCol(KCol k){
  if(nKcol==capKcol){capKcol=capKcol?capKcol*2:1024;kcol=realloc(kcol,sizeof(KCol)*capKcol);}
  const int id=nKcol;kcol[nKcol++]=k;
  q32 rad;if(k.k==0)rad=k.r;else if(k.k==3)rad=k.hz;else rad=hyp2(k.hx,k.hz);rad+=QI(1);
  const q32 cx=k.x,cz=k.z;
  const int x0=clampi(QT(qfloor(QD((cx-rad),KGC)))+KGN/2,0,KGN-1),x1=clampi(QT(qfloor(QD((cx+rad),KGC)))+KGN/2,0,KGN-1),z0=clampi(QT(qfloor(QD((cz-rad),KGC)))+KGN/2,0,KGN-1),z1=clampi(QT(qfloor(QD((cz+rad),KGC)))+KGN/2,0,KGN-1);
  for(int z=z0;z<=z1;z++)for(int x=x0;x<=x1;x++){IList*l=&kgrid[z*KGN+x];if(l->n==l->cap){l->cap=l->cap?l->cap*2:8;l->v=realloc(l->v,sizeof(int)*l->cap);}l->v[l->n++]=id;}
}
static const IList*kNear(q32 x,q32 z){const int gx=QT(qfloor(QD(x,KGC)))+KGN/2,gz=QT(qfloor(QD(z,KGC)))+KGN/2;if(gx<0||gz<0||gx>=KGN||gz>=KGN)return &EMPTYL;return &kgrid[gz*KGN+gx];}
static int kIn(const KCol*k,q32 x,q32 z,q32 pad){
  const q32 dx=x-k->x,dz=z-k->z;
  switch(k->k){
  case 0:return QM(dx,dx)+QM(dz,dz)<QM((k->r+pad),(k->r+pad));
  case 1:{const q32 lx=QM(k->c,dx)-QM(k->s,dz),lz=QM(k->s,dx)+QM(k->c,dz);return qabs(lx)<k->hx+pad&&qabs(lz)<k->hz+pad;}
  case 2:return qabs(dx)<k->hx&&qabs(dz)<k->hz&&hyp2(x-k->c,z-k->s)>k->r;
  default:{const q32 r=hyp2(dx,dz);if(r<k->hx-pad||r>k->hz+pad)return 0;q32 a=qatan2(dx,dz)-k->c;a=qmod(a,TAU);if(a<0)a+=TAU;return a<=k->s-k->c;}
  }
}
/* where the ground is: inside the chateau the courtyard, outside lawns, the moat and the Cosson */
static int kFoot(q32 x,q32 z){
  if(x>QI(-62)&&x<QI(62)&&z>QI(-70)&&z<QI(15))return 1;
  const q32 ax=qabs(x);
  return hyp2(ax-QI(62),z-QI(13))<QI(9)||hyp2(ax-QI(62),z+QI(70))<QI(8)||hyp2(ax-KB,z-KB)<KTR;
}
static int kMoat(q32 x,q32 z){return x>QI(-84)&&x<QI(84)&&z>QI(-92)&&z<QI(37)&&!kFoot(x,z);}
static q32 kTerr(q32 x,q32 z){
  if(kFoot(x,z))return 0;
  if(kMoat(x,z))return -QL(17,10);
  q32 h=0;const q32 rv=qabs(z-QI(96));if(rv<QI(8))h=QM(-QL(18,10),kss(QI(8),QL(45,10),rv));
  const q32 r=hyp2(x,QM(z,QL(9,10)));if(r>QI(150))h+=QM(QM(QL(24,10),kss(QI(150),QI(260),r)),vnoise(x/40+QI(9),z/40+QI(9),77,0));
  return h;
}
static q32 chGround(q32 x,q32 z,q32 feet){
  q32 g=chWorld?trTerr(x,z):kTerr(x,z);const IList*l=kNear(x,z);
  for(int i=0;i<l->n;i++){const KCol*k=&kcol[l->v[i]];if(k->y1<=g||feet<k->y1-STEP)continue;if(kIn(k,x,z,0))g=k->y1;}
  return g;
}
static q32 chPush(q32 x,q32 z,q32 feet,q32*ox,q32*oz){
  q32 bx=x,bz=z,top=-QHUGE;const IList*l=kNear(x,z);
  for(int i=0;i<l->n;i++){const KCol*k=&kcol[l->v[i]];if(k->k==2||k->y1<=feet+STEP||k->y0>=feet+QL(175,100))continue;
    if(!kIn(k,bx,bz,PR))continue;
    if(k->k==0){q32 dx=bx-k->x,dz=bz-k->z,d=hyp2(dx,dz);if(d<QL(1,10000)){dx=QI(1);d=QI(1);}bx=k->x+QM(QD(dx,d),(k->r+PR));bz=k->z+QM(QD(dz,d),(k->r+PR));}
    else if(k->k==1){const q32 dx=bx-k->x,dz=bz-k->z,lx=QM(k->c,dx)-QM(k->s,dz),lz=QM(k->s,dx)+QM(k->c,dz),ex=k->hx+PR,ez=k->hz+PR;q32 nlx=lx,nlz=lz;
      if(ex-qabs(lx)<ez-qabs(lz))nlx=(lx<0?-1:1)*ex;else nlz=(lz<0?-1:1)*ez;bx=k->x+QM(k->c,nlx)+QM(k->s,nlz);bz=k->z-QM(k->s,nlx)+QM(k->c,nlz);}
    else{const q32 dx=bx-k->x,dz=bz-k->z,d=maxd(hyp2(dx,dz),QL(1,10000)),to=(d-k->hx<k->hz-d)?k->hx-PR:k->hz+PR;bx=k->x+QM(QD(dx,d),to);bz=k->z+QM(QD(dz,d),to);}
    if(k->y1>top)top=k->y1;}
  *ox=bx;*oz=bz;return top;
}
/* ---- building ---- */
static Col3 kc(int tex,q32 r,q32 g,q32 b){const q32*A=LUSHC[tex];return CL(QD(r,maxd(QI(8),A[0])),QD(g,maxd(QI(8),A[1])),QD(b,maxd(QI(8),A[2])));}
static Col3 K_TUF,K_TUFD,K_SLATE,K_WOOD,K_DARKW,K_TILE,K_COB,K_GRASS,K_GRAV,K_GOLD,K_WST,K_MUD,K_WHITE,K_RED,K_BLUE,K_BLACK,K_HEDGE;
static void kCols(void){
  K_TUF=kc(TX_CONC,QI(232),QI(220),QI(190));K_TUFD=kc(TX_CONC,QI(206),QI(192),QI(160));K_SLATE=kc(TX_CONC,QI(78),QI(86),QI(104));K_WOOD=kc(TX_PLANK,QI(158),QI(104),QI(60));K_DARKW=kc(TX_PLANK,QI(96),QI(62),QI(40));
  K_TILE=kc(TX_BRICK,QI(190),QI(96),QI(62));K_COB=kc(TX_ROAD,QI(176),QI(164),QI(140));K_GRASS=kc(TX_GRASS,QI(98),QI(158),QI(64));K_GRAV=kc(TX_SAND,QI(214),QI(198),QI(160));K_GOLD=kc(TX_FLAT,QI(236),QI(186),QI(72));
  K_WST=kc(TX_CONC,QI(168),QI(160),QI(138));K_MUD=kc(TX_DIRT,QI(70),QI(62),QI(46));K_WHITE=kc(TX_FLAT,QI(236),QI(232),QI(224));K_RED=kc(TX_FLAT,QI(150),QI(30),QI(34));K_BLUE=kc(TX_FLAT,QI(34),QI(52),QI(128));K_BLACK=kc(TX_FLAT,QI(40),QI(38),QI(40));
  K_HEDGE=kc(TX_LEAF,QI(52),QI(110),QI(46));
}
static void kAdd(MB*mb){addStaticTo(mb,I3,&KSTv,&nKST,&capKST);}
/* box rotated by yaw about its centre (local x along (c,-s)), optionally solid */
static void kOBox(MB*mb,q32 cx,q32 cz,q32 hx,q32 hz,q32 yaw,q32 y0,q32 y1,int tex,Col3 col,int mat,int coll){
  const q32 c=qcos(yaw),s=qsin(yaw);V3 P[8];
  for(int k=0;k<8;k++){const q32 lx=(k&1)?hx:-hx,lz=(k&2)?hz:-hz;P[k]=V(cx+QM(c,lx)+QM(s,lz),(k&4)?y1:y0,cz-QM(s,lx)+QM(c,lz));}
  mbMat=mat;
  const V3 ex=V(c,0,-s),ez=V(s,0,c);
  mbQuadN(mb,P[0],P[2],P[6],P[4],tex,col,V(-ex.v[0],0,-ex.v[2]),0);mbQuadN(mb,P[1],P[3],P[7],P[5],tex,col,ex,0);
  mbQuadN(mb,P[0],P[1],P[5],P[4],tex,col,V(-ez.v[0],0,-ez.v[2]),0);mbQuadN(mb,P[2],P[3],P[7],P[6],tex,col,ez,0);
  mbQuadN(mb,P[4],P[5],P[7],P[6],tex,col,V(0,QI(1),0),0);if(y0>-QL(16,10))mbQuadN(mb,P[0],P[1],P[3],P[2],tex,col,V(0,QI(-1),0),0);
  mbMat=0;
  if(coll)kAddCol((KCol){.k=1,.x=cx,.z=cz,.hx=hx,.hz=hz,.c=c,.s=s,.y0=y0,.y1=y1});
}
static void kBox(MB*mb,q32 x0,q32 y0,q32 z0,q32 x1,q32 y1,q32 z1,int tex,Col3 col,int mat,int coll){
  kOBox(mb,(x0+x1)/2,(z0+z1)/2,qabs(x1-x0)/2,qabs(z1-z0)/2,0,y0,y1,tex,col,mat,coll);}
typedef struct{q32 s0,s1,y0,y1;int win;}KOp;
/* a straight wall a->b of thickness th from y0 to y1, with door and window openings; windows get Chambord's stone cross */
static void kWall(MB*mb,q32 ax,q32 az,q32 bx,q32 bz,q32 th,q32 y0,q32 y1,const KOp*op,int nop,int mat){
  const q32 L=hyp2(bx-ax,bz-az),ux=QD((bx-ax),L),uz=QD((bz-az),L),yaw=qatan2(-uz,ux);
  #define KPC(s0,s1,ya,yb) do{const q32 s0_=(s0),s1_=(s1);if(s1_-s0_>QL(1,100)&&(yb)-(ya)>QL(1,100)){const q32 sm=QD((s0_+s1_),QI(2));kOBox(mb,ax+QM(ux,sm),az+QM(uz,sm),QD((s1_-s0_),QI(2)),QD(th,QI(2)),yaw,(ya),(yb),TX_CONC,K_TUF,mat,1);}}while(0)
  q32 s=0;
  for(int i=0;i<nop;i++){const KOp*o=&op[i];KPC(s,o->s0,y0,y1);KPC(o->s0,o->s1,y0,o->y0);KPC(o->s0,o->s1,o->y1,y1);
    if(o->win){const q32 sm=(o->s0+o->s1)/2,ty=o->y0+QM(QL(62,100),(o->y1-o->y0));
      kOBox(mb,ax+QM(ux,sm),az+QM(uz,sm),QL(8,100),QM(th,QL(18,100)),yaw,o->y0,o->y1,TX_CONC,K_TUF,KM_CARVE,1);
      kOBox(mb,ax+QM(ux,sm),az+QM(uz,sm),(o->s1-o->s0)/2,QM(th,QL(18,100)),yaw,ty-QL(8,100),ty+QL(8,100),TX_CONC,K_TUF,KM_CARVE,0);}
    s=o->s1;}
  KPC(s,L,y0,y1);
  #undef KPC
}
/* a round wall: chord segments between angles a0..a1 (x=sin a, z=cos a); win[] per segment: 0 solid, 1 window, 2 door */
static void kRing(MB*mb,q32 cx,q32 cz,q32 rIn,q32 rOut,q32 y0,q32 y1,q32 a0,q32 a1,int seg,const int*kind,q32 wy0,q32 wy1,int mat){
  const q32 rm=(rIn+rOut)/2,th=rOut-rIn,da=(a1-a0)/seg,ext=QM(th,qtan(da/2))+QL(5,100);
  for(int i=0;i<seg;i++){const q32 sa=a0+i*da,sb=sa+da,ax=cx+QM(qsin(sa),rm),az=cz+QM(qcos(sa),rm),bx=cx+QM(qsin(sb),rm),bz=cz+QM(qcos(sb),rm);
    const q32 L=hyp2(bx-ax,bz-az),ux=QD((bx-ax),L),uz=QD((bz-az),L);const q32 Ax=ax-QM(ux,ext)/2,Az=az-QM(uz,ext)/2,Bx=bx+QM(ux,ext)/2,Bz=bz+QM(uz,ext)/2,LL=L+ext;
    const int k=kind?kind[i]:0;
    if(k==1){const KOp o={LL/2-QL(7,10),LL/2+QL(7,10),wy0,wy1,1};kWall(mb,Ax,Az,Bx,Bz,th,y0,y1,&o,1,mat);}
    else if(k==2){const KOp o={LL/2-QL(9,10),LL/2+QL(9,10),y0,y0+QL(32,10),0};kWall(mb,Ax,Az,Bx,Bz,th,y0,y1,&o,1,mat);}
    else kWall(mb,Ax,Az,Bx,Bz,th,y0,y1,NULL,0,mat);}
}
/* square slab with a round hole, both faces, as a fan between the hole and the square */
static void kSlab(MB*mb,q32 cx,q32 cz,q32 h,q32 hole,q32 y0,q32 y1,int mtop,Col3 ctop,int ttop,int mbot,Col3 cbot,int tbot,int coll){
  const int S=32;
  for(int i=0;i<S;i++){const q32 a0=i*TAU/S,a1=(i+1)*TAU/S;q32 P[2][2],Q[2][2];
    for(int k=0;k<2;k++){const q32 a=k?a1:a0,sx=qsin(a),sz=qcos(a),m=maxd(qabs(sx),qabs(sz));P[k][0]=cx+QM(sx,hole);P[k][1]=cz+QM(sz,hole);Q[k][0]=cx+QM(QD(sx,m),h);Q[k][1]=cz+QM(QD(sz,m),h);}
    for(int r=0;r<3;r++){const q32 t0=QD(QI(r),QI(3)),t1=QD(QI((r+1)),QI(3));   /* three rings */
      #define SL(k,t) (P[k][0]+QM((Q[k][0]-P[k][0]),(t))),(P[k][1]+QM((Q[k][1]-P[k][1]),(t)))
      q32 A0[2]={SL(0,t0)},A1[2]={SL(1,t0)},B1[2]={SL(1,t1)},B0[2]={SL(0,t1)};
      #undef SL
      mbMat=mtop;mbQuadN(mb,V(A0[0],y1,A0[1]),V(A1[0],y1,A1[1]),V(B1[0],y1,B1[1]),V(B0[0],y1,B0[1]),ttop,ctop,V(0,QI(1),0),0);
      mbMat=mbot;mbQuadN(mb,V(A0[0],y0,A0[1]),V(A1[0],y0,A1[1]),V(B1[0],y0,B1[1]),V(B0[0],y0,B0[1]),tbot,cbot,V(0,QI(-1),0),0);}
    mbMat=KM_CARVE;mbQuadN(mb,V(P[0][0],y0,P[0][1]),V(P[1][0],y0,P[1][1]),V(P[1][0],y1,P[1][1]),V(P[0][0],y1,P[0][1]),TX_CONC,K_TUF,V(-qsin((a0+a1)/2),0,-qcos((a0+a1)/2)),0);}
  mbMat=0;
  if(coll)kAddCol((KCol){.k=2,.x=cx,.z=cz,.hx=h,.hz=h,.c=cx,.s=cz,.r=hole,.y0=y0,.y1=y1});
}
/* wedge between radii r0..r1, angles a0..a1, heights y0..y1 */
static void kWedge(MB*mb,q32 cx,q32 cz,q32 r0,q32 r1,q32 a0,q32 a1,q32 y0,q32 y1,int tex,Col3 col,int mat){
  V3 P[8];for(int k=0;k<8;k++){const q32 a=(k&1)?a1:a0,r=(k&2)?r1:r0;P[k]=V(cx+QM(qsin(a),r),(k&4)?y1:y0,cz+QM(qcos(a),r));}
  const q32 am=(a0+a1)/2;mbMat=mat;
  mbQuadN(mb,P[4],P[5],P[7],P[6],tex,col,V(0,QI(1),0),0);mbQuadN(mb,P[0],P[1],P[3],P[2],tex,col,V(0,QI(-1),0),0);
  mbQuadN(mb,P[2],P[3],P[7],P[6],tex,col,V(qsin(am),0,qcos(am)),0);mbQuadN(mb,P[0],P[1],P[5],P[4],tex,col,V(-qsin(am),0,-qcos(am)),0);
  mbQuadN(mb,P[0],P[2],P[6],P[4],tex,col,V(-qcos(a0),0,qsin(a0)),0);mbQuadN(mb,P[1],P[3],P[7],P[5],tex,col,V(qcos(a1),0,-qsin(a1)),0);
  mbMat=0;
}
static void kSector(q32 cx,q32 cz,q32 r0,q32 r1,q32 a0,q32 a1,q32 y0,q32 y1){
  kAddCol((KCol){.k=3,.x=cx,.z=cz,.hx=r0,.hz=r1,.c=a0,.s=a1,.y0=y0,.y1=y1});}
static void kCylCol(q32 x,q32 z,q32 r,q32 y0,q32 y1){kAddCol((KCol){.k=0,.x=x,.z=z,.r=r,.y0=y0,.y1=y1});}
static void kCyl(MB*mb,q32 cx,q32 cz,q32 y0,q32 y1,q32 r0,q32 r1,int seg,int tex,Col3 col,int mat,int caps){mbMat=mat;mbCyl(mb,cx,cz,y0,y1,r0,r1,seg,tex,col,caps);mbMat=0;}
/* pitched roof over a rectangle, ridge along x (alongX) or z, slate slopes and stone gables */
static void kRoof(MB*mb,q32 x0,q32 z0,q32 x1,q32 z1,q32 y0,q32 rise,int alongX){
  const q32 ym=y0+rise;
  if(alongX){const q32 zm=(z0+z1)/2;mbMat=KM_SLATE;
    mbQuadN(mb,V(x0,y0,z0),V(x1,y0,z0),V(x1,ym,zm),V(x0,ym,zm),TX_CONC,K_SLATE,V(0,z1-zm,-rise),0);
    mbQuadN(mb,V(x0,y0,z1),V(x1,y0,z1),V(x1,ym,zm),V(x0,ym,zm),TX_CONC,K_SLATE,V(0,z1-zm,rise),0);
    mbMat=KM_TUF;mbTri(mb,V(x0,y0,z0),V(x0,y0,z1),V(x0,ym,zm),TX_CONC,K_TUF,7,0,&(V3){{QI(-1),0,0}},NULL);mbTri(mb,V(x1,y0,z0),V(x1,y0,z1),V(x1,ym,zm),TX_CONC,K_TUF,7,0,&(V3){{QI(1),0,0}},NULL);}
  else{const q32 xm=(x0+x1)/2;mbMat=KM_SLATE;
    mbQuadN(mb,V(x0,y0,z0),V(x0,y0,z1),V(xm,ym,z1),V(xm,ym,z0),TX_CONC,K_SLATE,V(-rise,x1-xm,0),0);
    mbQuadN(mb,V(x1,y0,z0),V(x1,y0,z1),V(xm,ym,z1),V(xm,ym,z0),TX_CONC,K_SLATE,V(rise,x1-xm,0),0);
    mbMat=KM_TUF;mbTri(mb,V(x0,y0,z0),V(x1,y0,z0),V(xm,ym,z0),TX_CONC,K_TUF,7,0,&(V3){{0,0,QI(-1)}},NULL);mbTri(mb,V(x0,y0,z1),V(x1,y0,z1),V(xm,ym,z1),TX_CONC,K_TUF,7,0,&(V3){{0,0,QI(1)}},NULL);}
  mbMat=0;
  kAddCol((KCol){.k=1,.x=((x0+x1)/2),.z=((z0+z1)/2),.hx=(qabs(x1-x0)/2),.hz=(qabs(z1-z0)/2),.c=QI(1),.s=0,.y0=y0,.y1=(y0+QM(rise,QL(7,10)))}); /* bump into it, never stand on it */
}
/* a Chambord chimney: tall stack with slate inlays, a carved cornice and little arcades on top */
static void kChimney(MB*mb,q32 x,q32 z,q32 y0,q32 h,q32 w,q32 d){
  kBox(mb,x-w/2,y0,z-d/2,x+w/2,y0+h,z+d/2,TX_CONC,K_TUF,KM_INLAY,1);
  kBox(mb,x-w/2-QL(15,100),y0+h,z-d/2-QL(15,100),x+w/2+QL(15,100),y0+h+QL(35,100),z+d/2+QL(15,100),TX_CONC,K_TUF,KM_CARVE,0);
  for(int sx=-1;sx<=1;sx+=2)for(int sz=-1;sz<=1;sz+=2)kBox(mb,x+sx*(w/2-QL(1,10))-QL(1,10),y0+h+QL(35,100),z+sz*(d/2-QL(1,10))-QL(1,10),x+sx*(w/2-QL(1,10))+QL(1,10),y0+h+QL(14,10),z+sz*(d/2-QL(1,10))+QL(1,10),TX_CONC,K_TUF,KM_CARVE,0);
  kBox(mb,x-w/2-QL(1,10),y0+h+QL(14,10),z-d/2-QL(1,10),x+w/2+QL(1,10),y0+h+QL(17,10),z+d/2+QL(1,10),TX_CONC,K_TUF,KM_CARVE,0);
  kCyl(mb,x,z,y0+h+QL(17,10),y0+h+QL(26,10),QM(mind(w,d),QL(32,100)),QL(5,100),6,TX_CONC,K_SLATE,KM_SLATE,0);
}
/* a dormer on a roof edge facing (fx,fz) */
static void kDormer(MB*mb,q32 x,q32 z,q32 y0,q32 fx,q32 fz){
  const q32 yaw=qatan2(fx,fz);
  kOBox(mb,x,z,QL(9,10),QL(5,10),yaw,y0,y0+QL(24,10),TX_CONC,K_TUF,KM_CARVE,1);
  kOBox(mb,x+QM(fx,QL(52,100)),z+QM(fz,QL(52,100)),QL(45,100),QL(4,100),yaw,y0+QL(5,10),y0+QL(19,10),TX_FLAT,kc(TX_FLAT,QI(40),QI(46),QI(58)),0,0);
  const q32 c=qcos(yaw),s=qsin(yaw),ex=c,ez=-s;mbMat=KM_SLATE;   /* little pointed gable */
  mbTri(mb,V(x-ex+QM(fx,QL(55,100)),y0+QL(24,10),z-ez+QM(fz,QL(55,100))),V(x+ex+QM(fx,QL(55,100)),y0+QL(24,10),z+ez+QM(fz,QL(55,100))),V(x+QM(fx,QL(55,100)),y0+QL(36,10),z+QM(fz,QL(55,100))),TX_CONC,K_TUF,7,1,NULL,NULL);
  mbTri(mb,V(x-ex+QM(fx,QL(55,100)),y0+QL(24,10),z-ez+QM(fz,QL(55,100))),V(x-ex-QM(fx,QL(5,10)),y0+QL(24,10),z-ez-QM(fz,QL(5,10))),V(x+QM(fx,QL(55,100)),y0+QL(36,10),z+QM(fz,QL(55,100))),TX_CONC,K_SLATE,7,1,NULL,NULL);
  mbTri(mb,V(x+ex+QM(fx,QL(55,100)),y0+QL(24,10),z+ez+QM(fz,QL(55,100))),V(x+ex-QM(fx,QL(5,10)),y0+QL(24,10),z+ez-QM(fz,QL(5,10))),V(x+QM(fx,QL(55,100)),y0+QL(36,10),z+QM(fz,QL(55,100))),TX_CONC,K_SLATE,7,1,NULL,NULL);
  mbMat=0;
}
/* a pinnacle turret: small round tower with a cone and a gilt ball */
static void kTurret(MB*mb,q32 x,q32 z,q32 y0,q32 r,q32 h){
  kCyl(mb,x,z,y0,y0+h,r,r,10,TX_CONC,K_TUF,KM_TUF,0);kCylCol(x,z,r,y0,y0+h);
  kCyl(mb,x,z,y0+h,y0+h+QL(3,10),r+QL(15,100),r+QL(15,100),10,TX_CONC,K_TUF,KM_CARVE,1);
  kCyl(mb,x,z,y0+h+QL(3,10),y0+h+QM(r,QL(26,10)),r+QL(1,10),QL(6,100),10,TX_CONC,K_SLATE,KM_SLATE,0);
  mbMat=KM_GILT;{const int st=mb->n;mbIco(mb,QL(16,100),TX_FLAT,K_GOLD);mbXf(mb,st,mT(x,y0+h+QM(r,QL(26,10))+QL(12,100),z));}mbMat=0;
}
/* a fireplace against a wall facing (fx,fz) */
static void kFireplace(MB*mb,q32 x,q32 z,q32 y0,q32 fx,q32 fz,q32 ceil){
  const q32 yaw=qatan2(fx,fz),c=qcos(yaw),s=qsin(yaw);
  #define LP(a,b) (x+QM(c,(a))+QM(s,(b))),(z-QM(s,(a))+QM(c,(b)))
  kOBox(mb,LP(-QL(125,100),QL(45,100)),QL(22,100),QL(45,100),yaw,y0,y0+QL(19,10),TX_CONC,K_TUF,KM_CARVE,1);
  kOBox(mb,LP(QL(125,100),QL(45,100)),QL(22,100),QL(45,100),yaw,y0,y0+QL(19,10),TX_CONC,K_TUF,KM_CARVE,1);
  kOBox(mb,LP(0,QL(5,10)),QL(15,10),QL(55,100),yaw,y0+QL(19,10),y0+QL(24,10),TX_CONC,K_TUF,KM_CARVE,0);
  kOBox(mb,LP(0,QL(3,10)),QL(135,100),QL(35,100),yaw,y0+QL(24,10),ceil,TX_CONC,K_TUF,KM_INLAY,0);
  kOBox(mb,LP(0,QL(12,100)),QI(1),QL(1,10),yaw,y0,y0+QL(185,100),TX_FLAT,kc(TX_FLAT,QI(34),QI(28),QI(26)),0,0);
  kOBox(mb,LP(0,QL(55,100)),QL(6,10),QL(2,10),yaw,y0,y0+QL(25,100),TX_PLANK,K_DARKW,KM_PARQ,0);
  #undef LP
}
/* a canopy bed */
static void kBed(MB*mb,q32 x,q32 z,q32 y0,q32 yaw,Col3 drape){
  const q32 c=qcos(yaw),s=qsin(yaw);
  #define LP(a,b) (x+QM(c,(a))+QM(s,(b))),(z-QM(s,(a))+QM(c,(b)))
  kOBox(mb,x,z,QL(95,100),QL(115,100),yaw,y0,y0+QL(65,100),TX_PLANK,K_DARKW,KM_PARQ,1);
  kOBox(mb,LP(0,QL(5,100)),QL(9,10),QL(105,100),yaw,y0+QL(65,100),y0+QL(85,100),TX_FLAT,K_WHITE,KM_WEAVE,0);
  for(int a=-1;a<=1;a+=2)for(int b=-1;b<=1;b+=2)kOBox(mb,LP(a*QL(9,10),b*QL(11,10)),QL(7,100),QL(7,100),yaw,y0,y0+QL(29,10),TX_PLANK,K_DARKW,KM_CARVE,0);
  kOBox(mb,x,z,QI(1),QL(12,10),yaw,y0+QL(29,10),y0+QL(32,10),TX_FLAT,drape,KM_WEAVE,0);
  kOBox(mb,LP(0,-QL(118,100)),QI(1),QL(4,100),yaw,y0+QL(85,100),y0+QL(29,10),TX_FLAT,drape,KM_WEAVE,0);
  #undef LP
}
static void kTable(MB*mb,q32 x,q32 z,q32 y0,q32 hx,q32 hz){
  kBox(mb,x-hx,y0+QL(74,100),z-hz,x+hx,y0+QL(82,100),z+hz,TX_PLANK,K_WOOD,KM_PARQ,0);
  for(int a=-1;a<=1;a+=2)for(int b=-1;b<=1;b+=2)kBox(mb,x+a*(hx-QL(1,10))-QL(5,100),y0,z+b*(hz-QL(1,10))-QL(5,100),x+a*(hx-QL(1,10))+QL(5,100),y0+QL(74,100),z+b*(hz-QL(1,10))+QL(5,100),TX_PLANK,K_DARKW,KM_PARQ,0);
  kAddCol((KCol){.k=1,.x=x,.z=z,.hx=hx,.hz=hz,.c=QI(1),.s=0,.y0=y0,.y1=(y0+QL(82,100))});
}
/* a tapestry on a wall facing (fx,fz) */
static void kTapestry(MB*mb,q32 x,q32 z,q32 y0,q32 fx,q32 fz,q32 w,q32 h,Col3 col){
  const q32 yaw=qatan2(fx,fz);
  kOBox(mb,x,z,w/2,QL(3,100),yaw,y0,y0+h,TX_FLAT,col,KM_WEAVE,0);
  kOBox(mb,x+QM(fx,QL(4,100)),z+QM(fz,QL(4,100)),w/2+QL(1,10),QL(5,100),yaw,y0+h,y0+h+QL(12,100),TX_PLANK,K_DARKW,KM_PARQ,0);
}
/* the stone ring of a slipgate, facing yaw, standing on y */
static void kGateRing(MB*mb,q32 x,q32 y,q32 z,q32 yaw,Col3 stone,int mat){
  const q32 c=qcos(yaw),s=qsin(yaw),R=QL(19,10),cy=y+QL(215,100);
  for(int i=0;i<18;i++){const q32 a0=i*TAU/18,a1=(i+1)*TAU/18;
    for(int q=0;q<4;q++){ /* square-section ring: 4 faces per segment */
      const q32 o[4][2]={{-QL(22,100),-QL(22,100)},{QL(22,100),-QL(22,100)},{QL(22,100),QL(22,100)},{-QL(22,100),QL(22,100)}};const int A=q,B=(q+1)&3;
      V3 P[4];const q32 aa[2]={a0,a1};
      for(int k=0;k<4;k++){const q32 a=aa[k==1||k==2],rr=R+o[(k<2)?A:B][0],dd=o[(k<2)?A:B][1],lx=QM(qsin(a),rr),ly=QM(qcos(a),rr);P[k]=V(x+QM(c,lx)+QM(s,dd),cy+ly,z-QM(s,lx)+QM(c,dd));}
      const q32 am=(a0+a1)/2,mo[2]={(o[A][0]+o[B][0])/2,(o[A][1]+o[B][1])/2},nl=hyp2(mo[0],mo[1]);
      const q32 nlx=QD(QM(qsin(am),mo[0]),nl),nly=QD(QM(qcos(am),mo[0]),nl),nd=QD(mo[1],nl);mbMat=mat;
      mbQuadN(mb,P[0],P[1],P[2],P[3],TX_FLAT,stone,V(QM(c,nlx)+QM(s,nd),nly,QM(-s,nlx)+QM(c,nd)),0);mbMat=0;}
    if(i%3==0){const q32 a=a0,lx=QM(qsin(a),(R+QL(3,10))),ly=QM(qcos(a),(R+QL(3,10)));const int st=mb->n;mbMat=KM_GILT;mbOcta(mb,QL(16,100),TX_FLAT,CL(QI(1),QL(8,10),QL(3,10)));mbMat=0;mbXf(mb,st,mT(x+QM(c,lx),cy+ly,z-QM(s,lx)));}}
  for(int sd=-1;sd<=1;sd+=2){const q32 px=x+QM(c*sd,QL(19,10)),pz=z-QM(s*sd,QL(19,10));const int st=mb->n;mbMat=mat;mbBox(mb,-QL(5,10),y-QL(4,10),-QL(5,10),QL(5,10),y+QL(35,100),QL(5,10),TX_FLAT,stone,NULL);mbMat=0;
    mbXf(mb,st,mC(2,mT(px,0,pz),mRY(yaw)));}
}
/* ---- the chateau ---- */
static void kHelices(void){
  const q32 da=TAU/KNS;
  for(int hx=0;hx<2;hx++){const q32 a0=hx?M_PI:0;const int nst=hx?3*KNS:3*KNS+KUP;MB mb;mbInit(&mb,QI(32));
    for(int j=0;j<nst;j++){const q32 top=(j+1)*QL(25,100),a=a0+j*da;const q32 r1=j>=3*KNS+3?QI(3):QL(44,10);
      kWedge(&mb,0,0,QL(12,10),r1,a,a+da,top-QL(25,100),top,TX_CONC,K_TUF,KM_TUF);kSector(0,0,QL(12,10),r1,a,a+da,top-QL(28,100),top);
      int nearF=0;for(int k=0;k<4;k++)if(qabs(top-KFY[k])<=QL(5,10))nearF=1;
      if(!hx&&qabs(top-QI(31))<=QL(5,10))nearF=1;
      if(!nearF){kWedge(&mb,0,0,r1,r1+QL(25,100),a,a+da,top,top+QI(1),TX_CONC,K_TUF,KM_CARVE);kSector(0,0,r1-QL(5,100),r1+QL(3,10),a,a+da,top,top+QI(1));}
      if((j%14)==13){kAdd(&mb);mbInit(&mb,QI(32));}}
    kAdd(&mb);}
  /* the open core: six slender columns and a band at every floor */
  {MB mb;mbInit(&mb,QI(32));for(int i=0;i<6;i++){const q32 a=i*TAU/6;kCyl(&mb,QM(qsin(a),QI(1)),QM(qcos(a),QI(1)),0,QL(332,10),QL(16,100),QL(16,100),6,TX_CONC,K_TUF,KM_CARVE,0);}
    for(int k=0;k<5;k++){const q32 y=k<4?KFY[k]:QI(31);kCyl(&mb,0,0,y-QL(6,10),y,QL(125,100),QL(125,100),12,TX_CONC,K_TUF,KM_CARVE,1);}
    kCylCol(0,0,QL(12,10),0,QL(332,10));kAdd(&mb);}
  /* the cage: eight pillars around the well on every floor, and a railing with gaps where the flights land */
  for(int f=0;f<4;f++){MB mb;mbInit(&mb,QI(32));const q32 y=KFY[f];
    if(f<3)for(int i=0;i<8;i++){const q32 a=M_PI/8+i*M_PI/4,x=QM(qsin(a),QL(485,100)),z=QM(qcos(a),QL(485,100));kCyl(&mb,x,z,y,y+QL(65,10),QL(3,10),QL(3,10),8,TX_CONC,K_TUF,KM_CARVE,0);kCylCol(x,z,QL(3,10),y,y+QL(65,10));
      kBox(&mb,x-QL(42,100),y+QL(61,10),z-QL(42,100),x+QL(42,100),y+QL(65,10),z+QL(42,100),TX_CONC,K_TUF,KM_CARVE,0);}
    const int NS=36;const q32 dg=TAU/NS;
    for(int i=0;i<NS;i++){const q32 a=i*dg,am=a+dg/2;int gap=0;
      for(int h=0;h<2;h++){const q32 e=wrapA(am-(h?M_PI:0));if(e>QM(-QL(32,10),da)&&e<QM(QL(22,10),da))gap=1;}
      if(gap)continue;kWedge(&mb,0,0,KSR,KSR+QL(3,10),a,a+dg,y,y+QI(1),TX_CONC,K_TUF,KM_CARVE);kSector(0,0,KSR-QL(5,100),KSR+QL(35,100),a,a+dg,y,y+QI(1));}
    kAdd(&mb);}
}
static void kLantern(void){
  MB mb;mbInit(&mb,QI(32));const q32 da=TAU/KNS,aEnd=(3*KNS+KUP)*da;
  for(int i=0;i<8;i++){const q32 a=i*M_PI/4+M_PI/8,x=QM(qsin(a),QL(51,10)),z=QM(qcos(a),QL(51,10));kOBox(&mb,x,z,QL(45,100),QL(45,100),a,KTY,QL(305,10),TX_CONC,K_TUF,KM_INLAY,1);
    kOBox(&mb,QM(qsin(a+M_PI/8),QL(51,10)),QM(qcos(a+M_PI/8),QL(51,10)),QL(16,10),QL(35,100),a+M_PI/8+M_PI/2,QL(286,10),QL(305,10),TX_CONC,K_TUF,KM_CARVE,0);}
  kSlab(&mb,0,0,QL(57,10),QI(3),QL(305,10),QI(31),KM_TILE,K_TILE,TX_BRICK,KM_CARVE,K_TUF,TX_CONC,1);
  for(int i=0;i<32;i++){const q32 a=i*TAU/32;kWedge(&mb,0,0,QL(53,10),QL(56,10),a,a+TAU/32,QI(31),QI(32),TX_CONC,K_TUF,KM_CARVE);}
  kAddCol((KCol){.k=3,.x=0,.z=0,.hx=QL(525,100),.hz=QL(575,100),.c=0,.s=TAU,.y0=QI(31),.y1=QI(32)});
  for(int i=0;i<8;i++){const q32 a=aEnd+M_PI/8+i*M_PI/4,x=QM(qsin(a),QL(28,10)),z=QM(qcos(a),QL(28,10));kCyl(&mb,x,z,QI(31),QL(332,10),QL(16,100),QL(16,100),6,TX_CONC,K_TUF,KM_CARVE,0);kCylCol(x,z,QL(16,100),QI(31),QL(332,10));}
  kRing(&mb,0,0,QL(255,100),QL(31,10),QL(332,10),QI(37),0,TAU,12,NULL,0,0,KM_INLAY);
  kCyl(&mb,0,0,QI(37),QL(374,10),QL(335,100),QL(335,100),16,TX_CONC,K_TUF,KM_CARVE,1);
  kCyl(&mb,0,0,QL(374,10),QL(406,10),QL(32,10),QL(35,100),16,TX_CONC,K_SLATE,KM_SLATE,0);
  kCyl(&mb,0,0,QI(33),QL(332,10),QI(3),QI(3),16,TX_CONC,K_TUF,KM_COFFER,1);
  /* the fleur-de-lis */
  mbMat=KM_GILT;
  {const int st=mb.n;mbIco(&mb,QL(45,100),TX_FLAT,K_GOLD);mbXf(&mb,st,mT(0,QL(409,10),0));}
  for(int r=0;r<2;r++){const q32 yaw=r*M_PI/2;const int st=mb.n;
    mbBox(&mb,-QL(12,100),QL(409,10),-QL(5,100),QL(12,100),QL(434,10),QL(5,100),TX_FLAT,K_GOLD,NULL);
    for(int sd=-1;sd<=1;sd+=2){mbTri(&mb,V(sd*QL(1,10),QL(413,10),0),V(sd*QL(105,100),QL(422,10),0),V(sd*QL(15,100),QL(423,10),0),TX_FLAT,K_GOLD,7,1,NULL,NULL);mbTri(&mb,V(sd*QL(105,100),QL(422,10),0),V(sd*QL(75,100),QI(43),0),V(sd*QL(15,100),QL(423,10),0),TX_FLAT,K_GOLD,7,1,NULL,NULL);}
    mbTri(&mb,V(-QL(25,100),QI(43),0),V(QL(25,100),QI(43),0),V(0,QL(442,10),0),TX_FLAT,K_GOLD,7,1,NULL,NULL);
    mbBox(&mb,-QL(6,10),QL(4115,100),-QL(8,100),QL(6,10),QL(4135,100),QL(8,100),TX_FLAT,K_GOLD,NULL);
    mbXf(&mb,st,mRY(yaw));}
  mbMat=0;
  kAdd(&mb);
}
/* one floor of the keep: outer walls, tower rings, the cross of halls, and what is in them */
static void kKeepFloor(int f){
  const q32 y=KFY[f],yt=KFY[f+1]-QL(5,10);MB mb;
  /* outer walls between the towers */
  for(int sd=0;sd<4;sd++){const q32 nx=QI(sd==0?0:sd==1?0:sd==2?1:-1),nz=QI(sd==0?1:sd==1?-1:0),tx=nz,tz=-nx;mbInit(&mb,QI(32));
    const q32 cx=QM(nx,KB),cz=QM(nz,KB),ax=cx-QM(tx,QL(85,10)),az=cz-QM(tz,QL(85,10)),bx=cx+QM(tx,QL(85,10)),bz=cz+QM(tz,QL(85,10));
    KOp op[3];for(int w=0;w<3;w++){const q32 s=QL(28,10)+w*QL(57,10);op[w]=(KOp){s-QL(8,10),s+QL(8,10),y+QI(1),y+QL(46,10),1};}
    if(f==0){op[1]=(KOp){QL(72,10),QL(98,10),y,y+QL(38,10),0};}
    kWall(&mb,ax,az,bx,bz,QL(14,10),f==0?-QL(17,10):y,KFY[f+1],op,3,KM_TUF);
    /* string course and pilasters on the outside face */
    kOBox(&mb,cx+QM(nx,QL(75,100)),cz+QM(nz,QL(75,100)),QL(85,10),QL(12,100),qatan2(-tz,tx),KFY[f+1]-QL(45,100),KFY[f+1]-QL(1,10),TX_CONC,K_TUF,KM_CARVE,0);
    for(int p=0;p<4;p++){const q32 s=p==0?QL(9,10):p==1?QL(565,100):p==2?QL(1135,100):QL(161,10);kOBox(&mb,ax+QM(tx,s)+QM(nx,QL(76,100)),az+QM(tz,s)+QM(nz,QL(76,100)),QL(32,100),QL(8,100),qatan2(-tz,tx),y+QL(2,10),KFY[f+1]-QL(45,100),TX_CONC,K_TUF,KM_CARVE,0);}
    kAdd(&mb);}
  /* tower rings, with three windows each floor */
  for(int t=0;t<4;t++){const q32 sx=QI((t&1)?1:-1),sz=QI((t&2)?1:-1),ao=qatan2(sx,sz);mbInit(&mb,QI(32));
    int kind[12]={0};kind[2]=kind[6]=kind[9]=1;if(f==0)kind[6]=1;
    kRing(&mb,QM(sx,KB),QM(sz,KB),QL(53,10),KTR,f==0?-QL(17,10):y,KFY[f+1],ao-3*M_PI/4,ao+3*M_PI/4,12,kind,y+QI(1),y+QL(44,10),KM_TUF);
    kCyl(&mb,QM(sx,KB),QM(sz,KB),KFY[f+1]-QL(45,100),KFY[f+1]-QL(1,10),KTR+QL(12,100),KTR+QL(12,100),24,TX_CONC,K_TUF,KM_CARVE,0);
    if(f>0){kCyl(&mb,QM(sx,KB),QM(sz,KB),y-QL(5,10),y,QL(54,10),QL(54,10),20,TX_PLANK,K_WOOD,KM_PARQ,1);kCylCol(QM(sx,KB),QM(sz,KB),QL(54,10),y-QL(5,10),y);}
    kAdd(&mb);}
  /* the cross: walls between the halls and the corner apartments, a door in each */
  for(int q=0;q<4;q++){const q32 sx=QI((q&1)?1:-1),sz=QI((q&2)?1:-1);mbInit(&mb,QI(32));
    const KOp d={QI(4),QL(56,10),y,y+QL(32,10),0};
    kWall(&mb,sx*5,sz*5,sx*5,QM(sz,(KB-QL(7,10))),QL(8,10),y,yt,&d,1,KM_TUF);
    kWall(&mb,sx*5,sz*5,QM(sx,(KB-QL(7,10))),sz*5,QL(8,10),y,yt,&d,1,KM_TUF);
    /* a fireplace in every apartment, against the hall wall */
    kFireplace(&mb,QM(sx,QL(545,100)),QM(sz,QL(74,10)),y,sx,0,yt);
    kAdd(&mb);}
  /* floors and ceilings */
  mbInit(&mb,QI(32));
  if(f==0){kSlab(&mb,0,0,KB-QL(6,10),KSR,-QL(5,100),0,KM_TILE,K_TILE,TX_BRICK,KM_TILE,K_TILE,TX_BRICK,0);kCyl(&mb,0,0,-QL(6,100),0,KSR+QL(5,100),KSR+QL(5,100),28,TX_BRICK,K_TILE,KM_TILE,1);}
  kSlab(&mb,0,0,KB-QL(6,10),KSR,yt,KFY[f+1],f==2?KM_TUF:KM_PARQ,f==2?K_TUFD:K_WOOD,f==2?TX_CONC:TX_PLANK,KM_TUF,K_TUFD,TX_CONC,1);
  kAdd(&mb);
  if(f<2){ /* French ceilings: oak beams across the halls */
    mbInit(&mb,QI(32));
    for(int arm=0;arm<4;arm++){const q32 ax=QI(arm==2?1:arm==3?-1:0),az=QI(arm==0?1:arm==1?-1:0);
      for(q32 s=QL(62,10);s<QL(142,10);s+=QL(135,100)){const q32 cx=QM(ax,s),cz=QM(az,s);if(ax!=0)kBox(&mb,cx-QL(13,100),yt-QL(38,100),QI(-5),cx+QL(13,100),yt,QI(5),TX_PLANK,K_DARKW,KM_PARQ,0);else kBox(&mb,QI(-5),yt-QL(38,100),cz-QL(13,100),QI(5),yt,cz+QL(13,100),TX_PLANK,K_DARKW,KM_PARQ,0);}}
    kAdd(&mb);
  }else{ /* the coffered barrel vaults of the second floor */
    const int NVS=12;
    for(int arm=0;arm<4;arm++){mbInit(&mb,QI(32));const int alongZ=arm<2;const q32 sg=QI((arm==0||arm==2)?1:-1);const q32 s0=QI(5),s1=KB-QL(7,10);
      for(int i=0;i<NVS;i++){const q32 p0=-M_PI/2+i*M_PI/NVS,p1=p0+M_PI/NVS;const q32 w0=5*qsin(p0),h0=QL(175,10)+3*qcos(p0),w1=5*qsin(p1),h1=QL(175,10)+3*qcos(p1);
        V3 A,B,C,D;const q32 pm=(p0+p1)/2,nw=-qsin(pm)/5,nh=-qcos(pm)/3;
        if(alongZ){A=V(w0,h0,QM(sg,s0));B=V(w1,h1,QM(sg,s0));C=V(w1,h1,QM(sg,s1));D=V(w0,h0,QM(sg,s1));mbMat=KM_COFFER;mbQuadN(&mb,A,B,C,D,TX_CONC,K_TUF,V(nw,nh,0),0);
          mbMat=KM_TUF;mbQuadN(&mb,V(w0,h0,QM(sg,s0)),V(w1,h1,QM(sg,s0)),V(w1,yt,QM(sg,s0)),V(w0,yt,QM(sg,s0)),TX_CONC,K_TUF,V(0,0,-sg),0);}
        else{A=V(QM(sg,s0),h0,w0);B=V(QM(sg,s0),h1,w1);C=V(QM(sg,s1),h1,w1);D=V(QM(sg,s1),h0,w0);mbMat=KM_COFFER;mbQuadN(&mb,A,B,C,D,TX_CONC,K_TUF,V(0,nh,nw),0);
          mbMat=KM_TUF;mbQuadN(&mb,V(QM(sg,s0),h0,w0),V(QM(sg,s0),h1,w1),V(QM(sg,s0),yt,w1),V(QM(sg,s0),yt,w0),TX_CONC,K_TUF,V(-sg,0,0),0);}}
      mbMat=0;kAdd(&mb);}
  }
  /* rooms */
  mbInit(&mb,QI(32));
  if(f==0){
    kTable(&mb,QI(-10),0,0,QL(32,10),QL(6,10));for(int b=-1;b<=1;b+=2)kBox(&mb,QI(-13),0,b*QL(12,10)-QL(2,10),QI(-7),QL(45,100),b*QL(12,10)+QL(2,10),TX_PLANK,K_WOOD,KM_PARQ,1);
    for(int b=-1;b<=1;b+=2)kBox(&mb,b*QL(42,10)-QL(25,100),0,-QL(135,10),b*QL(42,10)+QL(25,100),QL(45,100),-QL(65,10),TX_PLANK,K_WOOD,KM_PARQ,1);
    for(int i=0;i<4;i++){const q32 x=QI(7+i*2);for(int b=-1;b<=1;b+=2){kBox(&mb,x-QL(35,100),QI(3),b*QL(455,100)-QL(6,100),x+QL(35,100),QL(37,10),b*QL(455,100)+QL(6,100),TX_PLANK,K_DARKW,KM_PARQ,0);
      for(int t=-1;t<=1;t+=2){kOBox(&mb,x+t*QL(35,100),b*QL(435,100),QL(5,100),QL(5,100),0,QL(36,10),QL(44,10),TX_FLAT,kc(TX_FLAT,QI(226),QI(214),QI(190)),0,0);kOBox(&mb,x+t*QL(6,10),b*QL(43,10),QL(25,100),QL(4,100),0,QL(425,100),QL(432,100),TX_FLAT,kc(TX_FLAT,QI(226),QI(214),QI(190)),0,0);}}}
    for(int b=-1;b<=1;b+=2){kTapestry(&mb,b*QL(455,100),QI(11),QL(12,10),QI(-b),0,QL(35,10),QL(34,10),K_RED);kTapestry(&mb,-b*QL(455,100),QI(9),QL(12,10),QI(b),0,QI(3),QL(32,10),K_BLUE);}
  }else if(f==1){
    kBed(&mb,QL(105,10),QI(11),y,QM(M_PI,QL(25,100)),K_BLUE);kBed(&mb,-QL(105,10),QI(-11),y,QM(M_PI,QL(125,100)),K_RED);kBed(&mb,QL(105,10),QI(-11),y,QM(-M_PI,QL(25,100)),kc(TX_FLAT,QI(40),QI(96),QI(60)));kBed(&mb,-QL(105,10),QI(11),y,QM(M_PI,QL(75,100)),kc(TX_FLAT,QI(120),QI(40),QI(110)));
    for(int b=-1;b<=1;b+=2){for(int i=0;i<3;i++)kBox(&mb,QL(65,10)+i*QL(25,10),y,b*QI(4)-QL(3,10),QL(83,10)+i*QL(25,10),y+QL(34,10),b*QI(4)+QL(3,10),TX_PLANK,K_DARKW,KM_PARQ,1);}
    for(int b=-1;b<=1;b+=2){kTapestry(&mb,b*QL(455,100),QI(-10),y+QL(12,10),QI(-b),0,QI(4),QL(36,10),kc(TX_FLAT,QI(46),QI(92),QI(70)));kTapestry(&mb,b*QL(455,100),QI(10),y+QL(12,10),QI(-b),0,QI(4),QL(36,10),kc(TX_FLAT,QI(128),QI(46),QI(40)));}
    kTable(&mb,QI(-10),0,y,QL(12,10),QL(12,10));
  }else{
    for(int b=-1;b<=1;b+=2){kTapestry(&mb,b*QL(455,100),QI(10),y+QL(13,10),QI(-b),0,QL(45,10),QL(34,10),kc(TX_FLAT,QI(70),QI(60),QI(120)));kTapestry(&mb,QI(10),b*QL(455,100),y+QL(13,10),0,QI(-b),QL(45,10),QL(34,10),kc(TX_FLAT,QI(120),QI(90),QI(40)));}
    kTable(&mb,0,QI(-10),y,QL(9,10),QL(22,10));
  }
  kAdd(&mb);
}
static void kKeepRoof(void){
  MB mb;mbInit(&mb,QI(32));
  kSlab(&mb,0,0,KB,KSR,KTY-QL(5,10),KTY,KM_TILE,kc(TX_BRICK,QI(206),QI(180),QI(150)),TX_BRICK,0,K_TUF,TX_CONC,1);
  kAdd(&mb);
  /* cornice and the balustrade round the terrace */
  for(int sd=0;sd<4;sd++){const q32 nx=QI(sd==0?0:sd==1?0:sd==2?1:-1),nz=QI(sd==0?1:sd==1?-1:0),tx=nz,tz=-nx,yaw=qatan2(-tz,tx);mbInit(&mb,QI(32));
    kOBox(&mb,QM(nx,(KB+QL(3,10))),QM(nz,(KB+QL(3,10))),QL(86,10),QL(6,10),yaw,KTY-QL(6,10),KTY+QL(1,10),TX_CONC,K_TUF,KM_CARVE,0);
    kOBox(&mb,QM(nx,(KB-QL(25,100))),QM(nz,(KB-QL(25,100))),QL(85,10),QL(25,100),yaw,KTY,KTY+QL(115,100),TX_CONC,K_TUF,KM_CARVE,1);
    kAdd(&mb);}
  /* low slate roofs on the arms of the cross, a dormer at the end of each */
  mbInit(&mb,QI(32));
  kRoof(&mb,-QL(35,10),QL(65,10),QL(35,10),QL(135,10),KTY,QL(42,10),0);kRoof(&mb,-QL(35,10),-QL(135,10),QL(35,10),-QL(65,10),KTY,QL(42,10),0);kRoof(&mb,QL(65,10),-QL(35,10),QL(135,10),QL(35,10),KTY,QL(42,10),1);kRoof(&mb,-QL(135,10),-QL(35,10),-QL(65,10),QL(35,10),KTY,QL(42,10),1);
  kDormer(&mb,0,QL(133,10),KTY,0,QI(1));kDormer(&mb,0,-QL(133,10),KTY,0,QI(-1));kDormer(&mb,QL(133,10),0,KTY,QI(1),0);kDormer(&mb,-QL(133,10),0,KTY,QI(-1),0);
  kAdd(&mb);
  /* the tower cones with their lanterns, the chimneys and the stair turrets */
  for(int t=0;t<4;t++){const q32 sx=QI((t&1)?1:-1),sz=QI((t&2)?1:-1),cx=QM(sx,KB),cz=QM(sz,KB);mbInit(&mb,QI(32));
    kCyl(&mb,cx,cz,KTY-QL(6,10),KTY+QL(2,10),KTR+QL(35,100),KTR+QL(35,100),24,TX_CONC,K_TUF,KM_CARVE,1);
    kCyl(&mb,cx,cz,KTY+QL(2,10),KTY+QL(105,10),KTR+QL(1,10),QL(5,10),24,TX_CONC,K_SLATE,KM_SLATE,0);kCylCol(cx,cz,KTR+QL(2,10),KTY,KTY+QL(105,10));
    kTurret(&mb,cx,cz,KTY+QI(10),QL(55,100),QL(16,10));
    for(int d=0;d<3;d++){const q32 a=qatan2(sx,sz)+(d-1)*QL(9,10),dx=qsin(a),dz=qcos(a);kDormer(&mb,cx+QM(dx,(KTR-QL(6,10))),cz+QM(dz,(KTR-QL(6,10))),KTY+QL(2,10),dx,dz);}
    kChimney(&mb,QM(sx,QL(69,10)),QM(sz,QL(123,10)),KTY,QL(52,10)+hash2(t,1,1101)*2,QL(11,10),QL(16,10));
    kChimney(&mb,QM(sx,QL(123,10)),QM(sz,QL(69,10)),KTY,QL(46,10)+hash2(t,2,1101)*2,QL(16,10),QL(11,10));
    kChimney(&mb,QM(sx,QL(22,10)),QM(sz,QL(98,10)),KTY,QL(62,10),QL(9,10),QL(13,10));
    kTurret(&mb,QM(sx,QL(96,10)),QM(sz,QL(96,10)),KTY,QL(95,100),QL(46,10));
    kAdd(&mb);}
  kLantern();
}
/* a wing: ground floor hall you can walk through, upper windows blind on two storey wings, roof with dormers and chimneys.
   outSide is the moat side (0 z0, 1 z1, 2 x0, 3 x1); the opposite long side faces the courtyard (an arcade if arcade) */
static void kWing(q32 x0,q32 z0,q32 x1,q32 z1,q32 h,int alongX,int outSide,q32 courtDoor,q32 moatDoor,int arcade,int openEnd){
  MB mb;mbInit(&mb,QI(32));
  const q32 th=QI(1);
  for(int sd=0;sd<4;sd++){q32 ax,az,bx,bz;
    if(sd==0){ax=x0;az=z0;bx=x1;bz=z0;}else if(sd==1){ax=x0;az=z1;bx=x1;bz=z1;}else if(sd==2){ax=x0;az=z0;bx=x0;bz=z1;}else{ax=x1;az=z0;bx=x1;bz=z1;}
    if(sd==openEnd)continue;
    const q32 L=hyp2(bx-ax,bz-az);const int lng=(sd<2)==(alongX!=0),moat=sd==outSide,court=lng&&sd==(outSide^1);
    if(arcade&&court){for(q32 s=0;s<=L+QL(1,100);s+=QL(45,10)){const q32 px=ax+QD(QM((bx-ax),s),L),pz=az+QD(QM((bz-az),s),L);kBox(&mb,px-QL(45,100),0,pz-QL(45,100),px+QL(45,100),QL(46,10),pz+QL(45,100),TX_CONC,K_TUF,KM_CARVE,1);}
      kWall(&mb,ax,az,bx,bz,th,QL(46,10),h,NULL,0,KM_TUF);continue;}
    KOp op[24];int n=0;
    if(lng)for(q32 s=QI(3);s<L-QL(25,10)&&n<20;s+=QL(55,10)){const q32 dp=court?courtDoor:moat?moatDoor:QNAN;const int dr=!QISNAN(dp)&&qabs((alongX?dp-x0:dp-z0)-s)<QL(28,10);
      op[n++]=dr?(KOp){s-QL(12,10),s+QL(12,10),0,QL(36,10),0}:(KOp){s-QL(75,100),s+QL(75,100),QI(1),QL(44,10),1};}
    kWall(&mb,ax,az,bx,bz,th,moat?-QL(17,10):0,h,op,n,KM_TUF);
    if(lng&&h>QI(8)){const q32 ox=QI(sd==2?-1:sd==3?1:0),oz=QI(sd==0?-1:sd==1?1:0);   /* blind upper windows: dark panes with the stone cross */
      for(q32 s=QI(3);s<L-QL(25,10);s+=QL(55,10)){const q32 px=ax+QD(QM((bx-ax),s),L)+QM(ox,QL(52,100)),pz=az+QD(QM((bz-az),s),L)+QM(oz,QL(52,100)),hw=QL(75,100),ux=QD((bx-ax),L),uz=QD((bz-az),L),yaw=qatan2(-uz,ux);
        kOBox(&mb,px,pz,hw,QL(3,100),yaw,QI(8),QL(114,10),TX_FLAT,kc(TX_FLAT,QI(36),QI(42),QI(54)),0,0);
        kOBox(&mb,px+QM(ox,QL(4,100)),pz+QM(oz,QL(4,100)),QL(8,100),QL(4,100),yaw,QI(8),QL(114,10),TX_CONC,K_TUF,KM_CARVE,0);kOBox(&mb,px+QM(ox,QL(4,100)),pz+QM(oz,QL(4,100)),hw,QL(4,100),yaw,QI(10),QL(1016,100),TX_CONC,K_TUF,KM_CARVE,0);}}
  }
  kAdd(&mb);mbInit(&mb,QI(32));
  if(h>QI(8)){kBox(&mb,x0+th/2,QL(65,10),z0+th/2,x1-th/2,QI(7),z1-th/2,TX_CONC,K_TUFD,KM_TUF,0);
    for(q32 s=(alongX?x0:z0)+QL(15,10);s<(alongX?x1:z1)-QI(1);s+=QL(14,10)){if(alongX)kBox(&mb,s-QL(12,100),QL(615,100),z0+th/2,s+QL(12,100),QL(65,10),z1-th/2,TX_PLANK,K_DARKW,KM_PARQ,0);else kBox(&mb,x0+th/2,QL(615,100),s-QL(12,100),x1-th/2,QL(65,10),s+QL(12,100),TX_PLANK,K_DARKW,KM_PARQ,0);}}
  else kBox(&mb,x0+th/2,h-QL(5,10),z0+th/2,x1-th/2,h,z1-th/2,TX_PLANK,K_WOOD,KM_PARQ,0);
  kBox(&mb,x0-QL(3,10),h-QL(1,10),z0-QL(3,10),x1+QL(3,10),h+QL(35,100),z1+QL(3,10),TX_CONC,K_TUF,KM_CARVE,0);
  kRoof(&mb,x0-QL(2,10),z0-QL(2,10),x1+QL(2,10),z1+QL(2,10),h+QL(35,100),alongX?QM((z1-z0),QL(55,100)):QM((x1-x0),QL(55,100)),alongX);
  const q32 L=alongX?x1-x0:z1-z0;
  for(q32 s=QI(4);s<L-QI(3);s+=QI(7)){for(int sd=-1;sd<=1;sd+=2){const q32 x=alongX?x0+s:(sd<0?x0:x1),z=alongX?(sd<0?z0:z1):z0+s;kDormer(&mb,x,z,h+QL(35,100),QI(alongX?0:sd),QI(alongX?sd:0));}}
  for(q32 s=QI(9);s<L-QI(5);s+=QI(13)){const q32 x=alongX?x0+s:(x0+x1)/2,z=alongX?(z0+z1)/2:z0+s;kChimney(&mb,x,z,h+QI(1),QL(45,10),QI(1),QL(14,10));}
  kAdd(&mb);
}
/* the ground: courtyard setts, lawns, parterres, the avenue, the moat bed and the Cosson */
static int kGroundMat(q32 x,q32 z,Col3*c,int*tex){
  if(qabs(x)<QL(55,10)&&z<QI(-92)){*c=K_GRAV;*tex=TX_SAND;return KM_GRAVEL;}            /* the avenue */
  if(z>QI(40)&&z<QI(86)&&qabs(x)<QI(72)){const q32 px=qmod(qabs(x),QI(18)),pz=qmod(z-QI(40),QI(12)),r=hyp2(x,z-QI(62));
    if(px<QL(26,10)||pz<QL(22,10)||(r>QI(6)&&r<QL(95,10))||qabs(x)<QI(3)){*c=K_GRAV;*tex=TX_SAND;return KM_GRAVEL;}}
  if(qabs(z-QI(96))<QL(65,10)){*c=kc(TX_DIRT,QI(96),QI(84),QI(62));*tex=TX_DIRT;return KM_GRAVEL;}
  *c=K_GRASS;*tex=TX_GRASS;return KM_LAWN;
}
static void kGround(void){
  const q32 CS=QI(12);
  for(int bz=0;bz<13;bz++)for(int bx=0;bx<13;bx++){MB mb;mbInit(&mb,QI(16));
    for(int jz=0;jz<4;jz++)for(int jx=0;jx<4;jx++){const int ix=bx*4+jx-25,iz=bz*4+jz-25;if(ix>=25||iz>=25)continue;
      const q32 x0=ix*CS,z0=QI(4)+iz*CS,x1=x0+CS,z1=z0+CS;
      if(x0>=QI(-84)&&x1<=QI(84)&&z0>=QI(-92)&&z1<=QI(40))continue;
      const int sub=(z0<QI(108)&&z1>QI(40)&&qabs(x0+QI(6))<QI(90))||(qabs(x0+QI(6))<QI(14)&&z1<=QI(-92));const int n=sub?4:1;const q32 d=CS/n;
      for(int a=0;a<n;a++)for(int b=0;b<n;b++){const q32 ax=x0+b*d,az=z0+a*d,cx=ax+d,cz=az+d;Col3 c;int tex;const int m=kGroundMat(ax+d/2,az+d/2,&c,&tex);
        const q32 h00=kTerr(ax,az),h10=kTerr(cx,az),h11=kTerr(cx,cz),h01=kTerr(ax,cz);mbMat=m;
        mbTri(&mb,V(ax,h00,az),V(cx,h10,az),V(cx,h11,cz),tex,c,3,0,&(V3){{0,QI(1),0}},NULL);mbTri(&mb,V(ax,h00,az),V(cx,h11,cz),V(ax,h01,cz),tex,c,6,0,&(V3){{0,QI(1),0}},NULL);}}
    mbMat=0;kAdd(&mb);}
  /* inside the walls */
  for(int bz=0;bz<3;bz++)for(int bx=0;bx<4;bx++){MB mb;mbInit(&mb,QI(16));
    for(int jz=0;jz<5;jz++)for(int jx=0;jx<5;jx++){const q32 x0=QI(-62)+(bx*5+jx)*QL(62,10),z0=QI(-70)+(bz*5+jz)*QL(5666,1000),x1=x0+QL(62,10),z1=z0+QL(5666,1000);
      if(x0>=-KB&&x1<=KB&&z0>=-KB&&z1<=KB)continue;
      const int court=x0>=-QL(535,10)&&x1<=QL(535,10)&&z0>=-QL(625,10)&&z1<=QL(65,10);mbMat=court?KM_COBBLE:KM_TILE;
      mbQuadN(&mb,V(x0,0,z0),V(x1,0,z0),V(x1,0,z1),V(x0,0,z1),court?TX_ROAD:TX_BRICK,court?K_COB:K_TILE,V(0,QI(1),0),0);}
    mbMat=0;kAdd(&mb);}
  {MB mb;mbInit(&mb,QI(16));const q32 T[6][3]={{QI(62),QI(13),QI(9)},{QI(-62),QI(13),QI(9)},{QI(62),QI(-70),QI(8)},{QI(-62),QI(-70),QI(8)},{KB,KB,KTR},{-KB,KB,KTR}};
    for(int i=0;i<6;i++)kCyl(&mb,T[i][0],T[i][1],-QL(6,100),0,T[i][2]-QL(4,10),T[i][2]-QL(4,10),20,TX_BRICK,K_TILE,KM_TILE,1);kAdd(&mb);}
  /* the moat bed and its stone banks */
  {static const q32 S[4][4]={{QI(-84),QI(15),QI(84),QI(40)},{QI(-84),QI(-92),QI(84),QI(-70)},{QI(-84),QI(-70),QI(-62),QI(15)},{QI(62),QI(-70),QI(84),QI(15)}};
    for(int i=0;i<4;i++){MB mb;mbInit(&mb,QI(16));mbMat=KM_GRAVEL;
      for(q32 x=S[i][0];x<S[i][2]-QL(1,100);x+=QI(11))for(q32 z=S[i][1];z<S[i][3]-QL(1,100);z+=QI(11)){const q32 x1=mind(x+QI(11),S[i][2]),z1=mind(z+QI(11),S[i][3]);
        mbQuadN(&mb,V(x,-QL(17,10),z),V(x1,-QL(17,10),z),V(x1,-QL(17,10),z1),V(x,-QL(17,10),z1),TX_DIRT,K_MUD,V(0,QI(1),0),0);}
      mbMat=0;kAdd(&mb);}
    MB mb;mbInit(&mb,QI(32));
    const q32 gaps[3][4]={{-QL(45,10),QL(45,10),0,0},{QI(-4),QI(4),QI(1),0},{-QL(345,10),-QL(255,10),QI(2),0}};(void)gaps;
    /* north bank (gap for the bridge), south bank (gap), west, east (gap) */
    kBox(&mb,-QL(848,10),-QL(17,10),QI(40),QI(-4),QL(9,10),QL(408,10),TX_CONC,K_WST,KM_WSTONE,1);kBox(&mb,QI(4),-QL(17,10),QI(40),QL(848,10),QL(9,10),QL(408,10),TX_CONC,K_WST,KM_WSTONE,1);
    kBox(&mb,-QL(848,10),-QL(17,10),-QL(928,10),-QL(45,10),QL(9,10),QI(-92),TX_CONC,K_WST,KM_WSTONE,1);kBox(&mb,QL(45,10),-QL(17,10),-QL(928,10),QL(848,10),QL(9,10),QI(-92),TX_CONC,K_WST,KM_WSTONE,1);
    kBox(&mb,-QL(848,10),-QL(17,10),QI(-92),QI(-84),QL(9,10),QI(40),TX_CONC,K_WST,KM_WSTONE,1);
    kBox(&mb,QI(84),-QL(17,10),QI(-92),QL(848,10),QL(9,10),-QL(345,10),TX_CONC,K_WST,KM_WSTONE,1);kBox(&mb,QI(84),-QL(17,10),-QL(255,10),QL(848,10),QL(9,10),QI(40),TX_CONC,K_WST,KM_WSTONE,1);
    kAdd(&mb);}
}
/* bridges: deck, parapets and piers */
static void kBridge(q32 x0,q32 z0,q32 x1,q32 z1,int alongZ){
  MB mb;mbInit(&mb,QI(32));
  kBox(&mb,x0,-QL(5,10),z0,x1,QL(2,100),z1,TX_ROAD,K_COB,KM_COBBLE,1);
  if(alongZ){for(int sd=0;sd<2;sd++){const q32 x=sd?x1-QL(25,100):x0+QL(25,100);kBox(&mb,x-QL(25,100),QL(2,100),z0,x+QL(25,100),QI(1),z1,TX_CONC,K_TUF,KM_TUF,1);}
    for(q32 z=z0+QI(5);z<z1-QI(2);z+=QL(65,10))kBox(&mb,x0+QL(3,10),-QL(18,10),z-QI(1),x1-QL(3,10),-QL(5,10),z+QI(1),TX_CONC,K_WST,KM_WSTONE,0);}
  else{for(int sd=0;sd<2;sd++){const q32 z=sd?z1-QL(25,100):z0+QL(25,100);kBox(&mb,x0,QL(2,100),z-QL(25,100),x1,QI(1),z+QL(25,100),TX_CONC,K_TUF,KM_TUF,1);}
    for(q32 x=x0+QI(5);x<x1-QI(2);x+=QL(65,10))kBox(&mb,x-QI(1),-QL(18,10),z0+QL(3,10),x+QI(1),-QL(5,10),z1-QL(3,10),TX_CONC,K_WST,KM_WSTONE,0);}
  kAdd(&mb);
}
static void kTree(MB*mb,q32 x,q32 z,q32 s,int seed){
  const q32 g=kTerr(x,z);kCyl(mb,x,z,g-QL(2,10),g+QM(QL(32,10),s),QM(QL(28,100),s),QM(QL(2,10),s),5,TX_BARK,CL(QI(1),QI(1),QI(1)),0,0);kCylCol(x,z,QM(QL(4,10),s),g,g+QI(4));
  const q32 t=hash2(seed,1,1201);const Col3 c=kc(TX_FLAT,lerp(QI(40),QI(74),t),lerp(QI(92),QI(128),t),lerp(QI(36),QI(50),t));
  lushBlob(mb,x,g+QM(QL(46,10),s),z,QM(QL(24,10),s),QM(QL(22,10),s),QM(QL(24,10),s),c,seed);lushBlob(mb,x+QM(QL(8,10),s),g+QM(QL(59,10),s),z-QM(QL(4,10),s),QM(QL(16,10),s),QM(QL(15,10),s),QM(QL(16,10),s),c,seed+1);
}
static void kGrounds(void){
  /* the forest all round, an avenue of limes down to the gate, topiary in the parterres */
  for(int ring=0;ring<12;ring++){MB mb;mbInit(&mb,QI(32));
    for(int i=0;i<26;i++){const int id=ring*26+i;const q32 a=QM((QI(ring)+hash2(id,1,1211)),TAU)/12,r=lerp(QI(175),QI(290),hash2(id,2,1211)),x=QM(qsin(a),r),z=QM(qcos(a),r);
      if(qabs(x)<QI(14)&&z<0)continue;
      if(qabs(z-QI(96))<QI(10))continue;
      kTree(&mb,x,z,QL(9,10)+QM(QL(5,10),hash2(id,3,1211)),id);}
    kAdd(&mb);}
  {MB mb;mbInit(&mb,QI(32));for(q32 z=QI(-104);z>QI(-270);z-=QI(13))for(int sd=-1;sd<=1;sd+=2)kTree(&mb,sd*QL(95,10),z,QL(85,100),QT((-z*3+QI(sd))));kAdd(&mb);}
  {MB mb;mbInit(&mb,QI(32));
    for(q32 x=QI(-63);x<=QI(63);x+=QI(18))for(q32 z=QI(46);z<=QI(82);z+=QI(12)){if(hyp2(x,z-QI(62))<QI(12))continue;
      kCyl(&mb,x,z,0,QL(3,10),QL(7,10),QL(7,10),8,TX_LEAF,K_HEDGE,KM_LAWN,0);kCyl(&mb,x,z,QL(3,10),QL(26,10),QL(75,100),QL(5,100),8,TX_LEAF,K_HEDGE,KM_LAWN,0);kCylCol(x,z,QL(6,10),0,QL(26,10));}
    /* the fountain basin in the middle of the parterres */
    kRing(&mb,0,QI(62),QL(46,10),QL(52,10),0,QL(7,10),0,TAU,16,NULL,0,0,KM_CARVE);kCyl(&mb,0,QI(62),-QL(4,10),-QL(38,100),QL(47,10),QL(47,10),16,TX_CONC,K_WST,KM_WSTONE,0);kCyl(&mb,0,QI(62),0,QL(16,10),QL(5,10),QL(35,100),8,TX_CONC,K_TUF,KM_CARVE,1);
    kAdd(&mb);}
  kBridge(QI(-4),QI(-92),QI(4),QI(-70),1);kBridge(-QL(35,10),QI(15),QL(35,10),QI(40),1);kBridge(QI(62),QI(-34),QI(84),QI(-26),0);kBridge(-QL(45,10),QI(86),QL(45,10),QI(106),1);
  /* the slipgate home */
  {MB mb;mbInit(&mb,QI(32));kGateRing(&mb,0,0,KGZ,0,kc(TX_FLAT,QI(150),QI(140),QI(170)),KM_CARVE);
    kCylCol(-QL(19,10),KGZ,QL(45,100),0,QI(1));kCylCol(QL(19,10),KGZ,QL(45,100),0,QI(1));
    kCyl(&mb,0,KGZ,-QL(1,10),QL(12,100),QL(42,10),QL(44,10),20,TX_ROAD,K_COB,KM_COBBLE,0);kAdd(&mb);}
}
/* the outer buildings: wings, galleries, corner towers, chapel, gatehouse, chess board */
static void kGalleryWing(int sd);static void kMarvels(void);static void kSynthRooms(void);
static void kOuter(void){
  kWing(-QL(536,10),QI(6),QI(-19),QI(15),QI(14),1,1,-QL(365,10),QNAN,0,2);kWing(QI(19),QI(6),QL(536,10),QI(15),QI(14),1,1,QL(365,10),QNAN,0,3);
  kGalleryWing(1);kGalleryWing(-1);kMarvels();kSynthRooms();   /* the side galleries, with their new upper floors */
  kWing(QI(-53),QI(-70),QI(-6),QI(-62),QI(7),1,0,QNAN,QNAN,1,-1);kWing(QI(6),QI(-70),QI(53),QI(-62),QI(7),1,0,QNAN,QNAN,1,-1);
  /* the east side door to its bridge */
  /* Porte Royale: gatehouse with a passage and a lantern */
  {MB mb;mbInit(&mb,QI(32));
    kBox(&mb,-QL(65,10),-QL(17,10),QI(-72),QI(-3),QI(12),QI(-60),TX_CONC,K_TUF,KM_TUF,1);kBox(&mb,QI(3),-QL(17,10),QI(-72),QL(65,10),QI(12),QI(-60),TX_CONC,K_TUF,KM_TUF,1);
    kBox(&mb,QI(-3),QL(58,10),QI(-72),QI(3),QI(12),QI(-60),TX_CONC,K_TUF,KM_TUF,1);kBox(&mb,-QL(31,10),QL(53,10),-QL(722,10),QL(31,10),QL(58,10),-QL(598,10),TX_CONC,K_TUF,KM_CARVE,0);
    for(int sd=-1;sd<=1;sd+=2)for(int e=0;e<2;e++){const q32 z=e?-QL(597,10):-QL(723,10);kBox(&mb,sd*QL(475,100)-QL(4,10),0,z-QL(12,100),sd*QL(475,100)+QL(4,10),QL(114,10),z+QL(12,100),TX_CONC,K_TUF,KM_CARVE,0);}
    kBox(&mb,-QL(69,10),QL(116,10),-QL(724,10),QL(69,10),QL(122,10),-QL(596,10),TX_CONC,K_TUF,KM_CARVE,0);
    kRoof(&mb,-QL(69,10),-QL(724,10),QL(69,10),-QL(596,10),QL(122,10),QI(5),0);kTurret(&mb,0,QI(-66),QI(16),QL(8,10),QL(26,10));
    kAdd(&mb);}
  /* front corner towers: the chapel (west) and the king's cabinet (east) */
  for(int sd=-1;sd<=1;sd+=2){MB mb;mbInit(&mb,QI(32));const q32 cx=QI(sd*62),cz=QI(13);
    int kind[16]={0};for(int i=0;i<16;i++)kind[i]=(i%2)?1:0;
    const int door=sd<0?4:11;kind[door]=2;   /* toward the front wing */
    kRing(&mb,cx,cz,QL(78,10),QI(9),-QL(17,10),QI(7),0,TAU,16,kind,QL(12,10),QL(54,10),KM_TUF);
    int k2[16];for(int i=0;i<16;i++)k2[i]=(i%2)?1:0;kRing(&mb,cx,cz,QL(78,10),QI(9),QI(7),QI(18),0,TAU,16,k2,QL(82,10),QL(135,10),KM_TUF);
    kCyl(&mb,cx,cz,QL(174,10),QL(184,10),QL(93,10),QL(93,10),28,TX_CONC,K_TUF,KM_CARVE,1);
    kCyl(&mb,cx,cz,QL(184,10),QI(31),QL(91,10),QL(6,10),28,TX_CONC,K_SLATE,KM_SLATE,0);kTurret(&mb,cx,cz,QL(305,10),QL(7,10),QI(2));
    kCyl(&mb,cx,cz,QI(17),QL(174,10),QL(79,10),QL(79,10),24,TX_CONC,K_TUF,KM_COFFER,0);
    for(int d=0;d<4;d++){const q32 a=d*M_PI/2+M_PI/4,dx=qsin(a),dz=qcos(a);kDormer(&mb,cx+QM(dx,QL(83,10)),cz+QM(dz,QL(83,10)),QL(184,10),dx,dz);}
    if(sd<0){ /* chapel: altar, pews, a gilt cross */
      kBox(&mb,cx-QL(16,10),0,cz+QL(52,10),cx+QL(16,10),QL(11,10),cz+QL(64,10),TX_CONC,K_TUF,KM_CARVE,1);
      mbMat=KM_GILT;mbBox(&mb,cx-QL(6,100),QL(11,10),cz+QL(57,10),cx+QL(6,100),QL(24,10),cz+QL(59,10),TX_FLAT,K_GOLD,NULL);mbBox(&mb,cx-QL(4,10),QL(19,10),cz+QL(57,10),cx+QL(4,10),QL(202,100),cz+QL(59,10),TX_FLAT,K_GOLD,NULL);mbMat=0;
      for(int r=0;r<5;r++)for(int s2=-1;s2<=1;s2+=2)kBox(&mb,cx+s2*QL(28,10)-QL(16,10),0,cz-QI(3)+r*QL(15,10),cx+s2*QL(28,10)+QL(16,10),QL(5,10),cz-QL(26,10)+r*QL(15,10),TX_PLANK,K_WOOD,KM_PARQ,1);
    }else{kFireplace(&mb,cx,cz+QL(74,10),0,0,QI(-1),QL(45,10));kTable(&mb,cx,cz,0,QL(14,10),QL(8,10));}
    kAdd(&mb);}
  /* rear corner towers: low, unfinished, with a flat top */
  for(int sd=-1;sd<=1;sd+=2){MB mb;mbInit(&mb,QI(32));const q32 cx=QI(sd*62),cz=QI(-70);int kind[16]={0};for(int i=1;i<16;i+=3)kind[i]=1;
    kRing(&mb,cx,cz,QL(68,10),QI(8),-QL(17,10),QL(126,10),0,TAU,16,kind,QI(4),QI(7),KM_TUF);kCyl(&mb,cx,cz,QL(121,10),QL(128,10),QL(825,100),QL(825,100),24,TX_CONC,K_TUF,KM_CARVE,0);
    kCyl(&mb,cx,cz,QI(12),QL(122,10),QL(69,10),QL(69,10),20,TX_CONC,K_TUFD,KM_TUF,0);kAdd(&mb);}
  /* the giant chess board in the courtyard */
  {MB mb;mbInit(&mb,QI(32));mbMat=KM_MARBLE;
    for(int i=0;i<8;i++)for(int j=0;j<8;j++){const q32 x=QI(24)+i*QL(15,10),z=QI(-52)+j*QL(15,10);const Col3 c=((i+j)&1)?kc(TX_FLAT,QI(232),QI(226),QI(214)):kc(TX_FLAT,QI(52),QI(50),QI(56));
      mbQuadN(&mb,V(x,QL(8,100),z),V(x+QL(15,10),QL(8,100),z),V(x+QL(15,10),QL(8,100),z+QL(15,10)),V(x,QL(8,100),z+QL(15,10)),TX_FLAT,c,V(0,QI(1),0),0);}
    mbMat=KM_CARVE;mbBox(&mb,QL(236,10),0,-QL(524,10),QL(364,10),QL(7,100),-QL(396,10),TX_CONC,K_TUF,NULL);mbMat=0;kAdd(&mb);}
}
/* ---- the enchanted things ---- */
typedef struct{q32 x,y,z,yaw,hy,x0,z0,x1,z1,t,bow,clank;int patrol,line;}KArm;
#define KNA 11
static KArm karm[KNA];static int nKarm=0;
#define KNC 96
static q32 kcand[KNC][4];static int nKcand=0;
typedef struct{int kind,side,i,j,pi,pj;q32 t;}KPiece;
static KPiece kps[16];static q32 kChessT=QI(2);
typedef struct{q32 px,pz,tx,tz,nx,nz,range,y0,y1,ph;}KSal;
static const KSal KSALS[10]={{0,-QL(1575,100),QI(1),0,0,QI(-1),QI(6),QI(1),QI(12),0},{QL(1575,100),0,0,QI(1),QI(1),0,QI(6),QI(2),QI(13),QL(13,10)},{-QL(1575,100),0,0,QI(-1),QI(-1),0,QI(6),QI(8),QI(18),QL(21,10)},{0,QL(1575,100),QI(-1),0,0,QI(1),QI(6),QL(5,10),QI(16),QL(33,10)},
  {QI(30),QL(545,100),QI(1),0,0,QI(-1),QI(9),QL(15,10),QI(6),QL(41,10)},{QI(-30),QL(545,100),QI(1),0,0,QI(-1),QI(9),QI(8),QI(12),QL(52,10)},{QL(5245,100),QI(-30),0,QI(1),QI(-1),0,QI(14),QI(5),QL(66,10),QL(63,10)},{-QL(5245,100),QI(-20),0,QI(-1),QI(1),0,QI(14),QI(5),QL(66,10),QL(7,10)},{QI(-30),-QL(6145,100),QI(1),0,0,QI(1),QI(12),QI(5),QL(66,10),QL(19,10)},{QI(30),-QL(6145,100),QI(-1),0,0,QI(1),QI(12),QI(5),QL(66,10),QL(26,10)}};
static Mesh M_KRING;static int kSeenN=0;static uint32_t kSeen[64];
static q32 kBunny[6][5];   /* x z hop-t home-x home-z */
static q32 kStagA=0,kStagFade=QI(1);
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
  static const q32 A[KNA][7]={ /* x z floor yaw patrol: x1 z1 */
    {QL(36,10),-QL(75,10),0,-M_PI/2,0,0,0},{-QL(36,10),-QL(75,10),0,M_PI/2,0,0,0},{QL(36,10),QI(-12),0,-M_PI/2,0,0,0},{-QL(36,10),QI(-12),0,M_PI/2,0,0,0},
    {-QL(26,10),QL(65,10),0,0,QI(1),-QL(26,10),QL(132,10)},{QI(-9),QL(38,10),QI(1),M_PI,0,0,0},{-QL(115,10),-QL(38,10),QI(1),0,0,0,0},{QI(7),QL(8,10),QI(2),M_PI/2,QI(1),QL(134,10),QL(8,10)},
    {QL(26,10),-QL(166,10),0,M_PI,0,0,0},{-QL(26,10),-QL(166,10),0,M_PI,0,0,0},{QI(36),QI(12),0,M_PI,QI(1),QI(46),QI(12)}};
  for(int i=0;i<KNA;i++){KArm*a=&karm[nKarm++];memset(a,0,sizeof*a);a->x=a->x0=A[i][0];a->z=a->z0=A[i][1];a->y=KFY[QT(A[i][2])];a->yaw=A[i][3];a->patrol=QT(A[i][4]);a->x1=A[i][5];a->z1=A[i][6];a->t=i*QL(17,10);a->line=i%NKL;}
  karm[KNA-1].y=0;
  nKcand=0;
  for(int f=0;f<3;f++)for(int arm=0;arm<8&&nKcand<KNC;arm++){
    const q32 ax=QI(arm==2?1:arm==3?-1:0),az=QI(arm==0?1:arm==1?-1:0);const int apt=arm>=4;const q32 sx=QI((arm&1)?1:-1),sz=QI((arm&2)?1:-1);
    const int n=apt?2:6;for(int k=0;k<n&&nKcand<KNC;k++){const int id=f*100+arm*10+k;q32 x,z;
      if(apt){x=QM(sx,(QI(8)+5*hash2(id,1,1301)));z=QM(sz,(QI(8)+5*hash2(id,2,1301)));}
      else{const q32 s=QL(65,10)+7*hash2(id,1,1301),w=(hash2(id,2,1301)-QL(5,10))*7;x=ax?QM(ax,s):w;z=az?QM(az,s):w;}
      kcand[nKcand][0]=x;kcand[nKcand][2]=z;kcand[nKcand][1]=KFY[f]+(f==2?QL(36,10):QI(4))+QM(hash2(id,3,1301),QL(13,10));kcand[nKcand][3]=QM(hash2(id,4,1301),TAU);nKcand++;}}
  for(int k=0;k<6&&nKcand<KNC;k++){kcand[nKcand][0]=QI(-62)+QM(qsin(k*QL(11,10)),QL(45,10));kcand[nKcand][2]=QI(13)+QM(qcos(k*QL(11,10)),QL(45,10));kcand[nKcand][1]=QI(4)+k*QL(6,10);kcand[nKcand][3]=QI(k);nKcand++;}
  static const int KIND[8]={1,2,3,4,5,3,2,1};
  for(int s=0;s<2;s++)for(int i=0;i<8;i++){KPiece*p=&kps[s*8+i];p->kind=KIND[i];p->side=s;p->i=p->pi=i;p->j=p->pj=s?7:0;p->t=QI(1);}
  for(int k=0;k<6;k++){kBunny[k][0]=kBunny[k][3]=QI(-54)+k*QL(205,10);kBunny[k][1]=kBunny[k][4]=QI(k&1?52:74);kBunny[k][2]=k*QL(7,10);}
  MB b;mbInit(&b,QI(32));for(int i=0;i<24;i++){const q32 am=QM((QI(i)+QL(5,10)),TAU)/24,L=2*qsin(M_PI/24)+QL(12,1000);const int st=b.n;
    mbBox(&b,-L/2,-QL(45,1000),-QL(45,1000),L/2,QL(45,1000),QL(45,1000),TX_FLAT,W1,NULL);mbXf(&b,st,mC(2,mT(qsin(am),qcos(am),0),mRZ(-am)));}
  M_KRING=mbMesh(&b);
}
static int kOcc(int i,int j){for(int k=0;k<16;k++)if(kps[k].i==i&&kps[k].j==j)return 1;return 0;}
static void kDot(q32 x,q32 y,q32 z,q32 s){camXf(x,y,z,0);const q32 a=CV[0],b=CV[1],c=CV[2];cvSet(0,a-s,b-QM(s,QL(6,10)),c,0,0);cvSet(5,a+s,b-QM(s,QL(6,10)),c,0,0);cvSet(10,a,b+s,c,0,0);tri3(0);}
/* swirling slipgate surface in the plane of a gate facing yaw */
static void kGateSwirl(q32 x,q32 y,q32 z,q32 yaw,q32 t){
  const q32 c=qcos(yaw),s=qsin(yaw),cy=y+QL(215,100),R=QL(172,100);
  #define GP(lx,ly) (x+QM(c,(lx))),(cy+(ly)),(z-QM(s,(lx)))
  RT_SELF=1;cMat(TX_FLAT,QI(46),QI(14),QI(84),QI(1),0,1);
  for(int i=0;i<24;i++){const q32 a0=i*TAU/24,a1=(i+1)*TAU/24;ctri(GP(0,0),GP(QM(qsin(a0),R),QM(qcos(a0),R)),GP(QM(qsin(a1),R),QM(qcos(a1),R)),0);}
  RT_SELF=0;
  for(int k=0;k<3;k++)for(int i=0;i<18;i++){const q32 r0=R*i/18,r1=R*(i+1)/18,a0=QM(t,QL(18,10))+k*TAU/3+QM(r0,QL(24,10)),a1=QM(t,QL(18,10))+k*TAU/3+QM(r1,QL(24,10)),w=QL(22,100);
    const q32 f=QI(1)-QD(QI(i),QI(18));cMat(TX_FLAT,(k==1?60:140)*f,(k==2?200:90)*f,255*f,QI(1),2,1);
    ctri(GP(QM(qsin(a0),r0),QM(qcos(a0),r0)),GP(QM(qsin(a1),r1),QM(qcos(a1),r1)),GP(QM(qsin(a1+w),r1),QM(qcos(a1+w),r1)),0);ctri(GP(QM(qsin(a0),r0),QM(qcos(a0),r0)),GP(QM(qsin(a1+w),r1),QM(qcos(a1+w),r1)),GP(QM(qsin(a0+w),r0),QM(qcos(a0+w),r0)),0);}
  for(int i=0;i<16;i++){const q32 a=QM(t,(QL(7,10)+QL(1,10)*(i%5)))+i*QL(9,10),r=QM(R,(QL(4,10)+QM(QL(6,10),hash2(i,1,1401))));cMat(TX_FLAT,QI(200),QI(180),QI(255),QI(1),2,1);
    const q32 fx=QM(-s,QL(5,100))*(i%3);kDot(x+QM(QM(c,qsin(a)),r)+fx,cy+QM(qcos(a),r),z-QM(QM(s,qsin(a)),r)+QM(c,QL(5,100))*(i%3),QL(4,100));}
  #undef GP
}
static void kDrawArmour(const KArm*a){
  static const q32 ST[3]={QL(8,10),QL(82,100),QL(88,100)},DK[3]={QL(12,100),QL(12,100),QL(14,100)},PLM[3]={QL(86,100),QL(12,100),QL(14,100)},WD[3]={QL(45,100),QL(3,10),QL(18,100)};
  const q32 sw=a->patrol?QM(qsin(QM(a->t,QL(32,10))),QL(4,10)):0;
  const M34 R=mC(3,mT(a->x,a->y,a->z),mRY(a->yaw),mT(0,0,0));
  RT_MID=KM_GILT;
  for(int s=-1;s<=1;s+=2){const M34 L=mMul(R,mC(2,mT(s*QL(13,100),QL(92,100),0),mRX(s*sw)));part3(L,0,-QL(46,100),0,QL(17,100),QL(92,100),QL(2,10),TX_FLAT,ST);part3(L,0,-QL(88,100),QL(6,100),QL(18,100),QL(1,10),QL(32,100),TX_FLAT,ST);}
  const M34 B=mMul(R,mC(2,mT(0,QL(9,10),0),mRX(-a->bow)));
  part3(B,0,QL(5,100),0,QL(5,10),QL(22,100),QL(34,100),TX_FLAT,ST);part3(B,0,QL(4,10),0,QL(56,100),QL(56,100),QL(34,100),TX_FLAT,ST);
  for(int s=-1;s<=1;s+=2){part3(B,s*QL(36,100),QL(62,100),0,QL(24,100),QL(15,100),QL(32,100),TX_FLAT,ST);const M34 Ar=mMul(B,mC(2,mT(s*QL(37,100),QL(58,100),0),mRX(QM(-a->bow,QL(12,10))-QM(s*sw,QL(6,10)))));part3(Ar,0,-QL(3,10),0,QL(13,100),QL(58,100),QL(15,100),TX_FLAT,ST);}
  const M34 Hd=mMul(B,mC(2,mT(0,QL(86,100),0),mRY(a->hy)));part3(Hd,0,QL(2,100),0,QL(3,10),QL(36,100),QL(32,100),TX_FLAT,ST);
  RT_MID=0;part3(Hd,0,QL(4,100),QL(165,1000),QL(22,100),QL(4,100),QL(2,100),TX_FLAT,DK);part3(Hd,0,QL(3,10),-QL(4,100),QL(6,100),QL(26,100),QL(34,100),TX_FLAT,PLM);
  part3(B,QL(5,10),QL(3,10),QL(18,100),QL(5,100),QL(26,10),QL(5,100),TX_FLAT,WD);RT_MID=KM_GILT;part3(B,QL(5,10),QL(16,10),QL(25,100),QL(2,100),QL(34,100),QL(24,100),TX_FLAT,ST);RT_MID=0;
}
static void kDrawSal(const KSal*q,q32 t){
  const q32 s=QM(q->range,qsin(QM(t,QL(23,100))+q->ph)),h=lerp(q->y0,q->y1,QL(5,10)+QM(QL(5,10),qsin(QM(t,QL(17,100))+q->ph*2))),ds=QM(QM(q->range,QL(23,100)),qcos(QM(t,QL(23,100))+q->ph)),dh=QM(QM(QM((q->y1-q->y0),QL(5,10)),QL(17,100)),qcos(QM(t,QL(17,100))+q->ph*2));
  const q32 px=q->px+QM(q->tx,s)+QM(q->nx,QL(6,100)),py=h,pz=q->pz+QM(q->tz,s)+QM(q->nz,QL(6,100));
  q32 fx=QM(q->tx,ds),fy=dh,fz=QM(q->tz,ds);q32 l=hyp3(fx,fy,fz);if(l<QL(1,1000000)){fx=q->tx;fy=0;fz=q->tz;l=QI(1);}fx=QD(fx,l);fy=QD(fy,l);fz=QD(fz,l);
  const q32 nx=q->nx,ny=0,nz=q->nz,sx=QM(ny,fz)-QM(nz,fy),sy=QM(nz,fx)-QM(nx,fz),sz=QM(nx,fy)-QM(ny,fx);
  const M34 M=mRaw(sx,nx,fx,px,sy,ny,fy,py,sz,nz,fz,pz);
  const q32 fl=QL(8,10)+QM(QL(2,10),qsin(t*13+q->ph*5)),BO[3]={1*fl,QM(QL(42,100),fl),QM(QL(8,100),fl)},SP[3]={QI(1),QL(85,100),QL(2,10)};
  drawMeshO(&M_UNIT,mMul(M,mRaw(QL(13,100),0,0,0,0,QL(7,100),0,QL(4,100),0,0,QL(44,100),0)),DO(.lit=1,.tint=BO));
  drawMeshO(&M_UNIT,mMul(M,mRaw(QL(11,100),0,0,0,0,QL(7,100),0,QL(5,100),0,0,QL(13,100),QL(27,100))),DO(.lit=1,.tint=BO));
  const q32 wg=QM(qsin(t*6+q->ph),QL(5,10));const M34 T=mMul(M,mC(2,mT(0,QL(3,100),-QL(2,10)),mRY(wg)));drawMeshO(&M_UNIT,mMul(T,mRaw(QL(6,100),0,0,0,0,QL(4,100),0,0,0,0,QL(36,100),-QL(18,100))),DO(.lit=1,.tint=BO));
  for(int a=-1;a<=1;a+=2)for(int b=-1;b<=1;b+=2){const q32 st=QM(qsin(t*5+QI(a*b)+q->ph),QL(5,100));drawMeshO(&M_UNIT,mMul(M,mRaw(QL(14,100),0,0,a*QL(11,100),0,QL(3,100),0,QL(2,100),0,0,QL(4,100),b*QL(13,100)+st)),DO(.lit=1,.tint=BO));}
  for(int k=0;k<3;k++)drawMeshO(&M_UNIT,mMul(M,mRaw(QL(25,1000),0,0,QL(2,100)*(k-1),0,QL(25,1000),0,QL(8,100),0,0,QL(25,1000),QL(5,100)-k*QL(12,100))),DO(.lit=1,.tint=SP));
}
static void kDrawPiece(const KPiece*p){
  const q32 u=clampd(p->t,0,QI(1)),e=QM(QM(u,u),(QI(3)-2*u)),fi=lerp(QI(p->pi),QI(p->i),e),fj=lerp(QI(p->pj),QI(p->j),e),hop=QM(qsin(QM(u,M_PI)),QL(7,10));
  const q32 x=QI(24)+QM(fi,QL(15,10))+QL(75,100),z=QI(-52)+QM(fj,QL(15,10))+QL(75,100),y=QL(8,100)+hop;
  const q32 C[3]={p->side?QL(2,10):QL(94,100),p->side?QL(2,10):QL(92,100),p->side?QL(23,100):QL(86,100)};
  const M34 M=mC(2,mT(x,y,z),mRY(p->side?M_PI:0));RT_MID=KM_MARBLE;
  part3(M,0,QL(1,10),0,QL(95,100),QL(2,10),QL(95,100),TX_FLAT,C);part3(M,0,QL(3,10),0,QL(7,10),QL(2,10),QL(7,10),TX_FLAT,C);
  const q32 hgt=p->kind==5?QL(16,10):p->kind==4?QL(15,10):p->kind==3?QL(13,10):QI(1);part3(M,0,QL(4,10)+hgt/2,0,QL(42,100),hgt,QL(42,100),TX_FLAT,C);
  if(p->kind==1){for(int k=0;k<4;k++){const q32 a=k*M_PI/2;part3(M,QM(qsin(a),QL(25,100)),QL(4,10)+hgt+QL(12,100),QM(qcos(a),QL(25,100)),QL(2,10),QL(25,100),QL(2,10),TX_FLAT,C);}part3(M,0,QL(4,10)+hgt,0,QL(65,100),QL(12,100),QL(65,100),TX_FLAT,C);}
  else if(p->kind==2){const M34 H=mMul(M,mC(2,mT(0,QL(15,10),QL(1,10)),mRX(-QL(5,10))));part3(H,0,0,QL(2,10),QL(36,100),QL(4,10),QL(8,10),TX_FLAT,C);part3(H,0,QL(3,10),-QL(1,10),QL(12,100),QL(3,10),QL(2,10),TX_FLAT,C);}
  else if(p->kind==3)drawMeshO(&M_OCTA,mMul(M,mC(2,mT(0,QL(4,10)+hgt+QL(25,100),0),mS(QL(28,100),QL(42,100),QL(28,100)))),DO(.tint=C));
  else if(p->kind==4){drawMeshO(&M_ICO,mMul(M,mC(2,mT(0,QL(4,10)+hgt+QL(2,10),0),mS(QL(32,100),QL(25,100),QL(32,100)))),DO(.tint=C));for(int k=0;k<5;k++){const q32 a=k*TAU/5;part3(M,QM(qsin(a),QL(25,100)),QL(4,10)+hgt+QL(42,100),QM(qcos(a),QL(25,100)),QL(8,100),QL(2,10),QL(8,100),TX_FLAT,C);}}
  else if(p->kind==5){part3(M,0,QL(4,10)+hgt+QL(35,100),0,QL(12,100),QL(7,10),QL(12,100),TX_FLAT,C);part3(M,0,QL(4,10)+hgt+QL(45,100),0,QL(45,100),QL(12,100),QL(12,100),TX_FLAT,C);}
  RT_MID=0;
}
static void kDrawStag(q32 t){
  const q32 a=kStagA,r=QI(125),x=QM(qsin(a),r),z=QI(-26)+QM(qcos(a),r),y=kTerr(x,z),yaw=a+M_PI/2,k=QM(kStagFade,(QL(75,100)+QM(QL(25,100),qsin(QM(t,QL(23,10))))));
  const q32 G[3]={QM(QL(42,100),k),QM(QL(55,100),k),QM(QL(72,100),k)},AN[3]={QM(QL(6,10),k),QM(QL(66,100),k),QM(QL(8,10),k)};const M34 M=mC(2,mT(x,y,z),mRY(yaw));
  #define GB(M_,ox,oy,oz,sx,sy,sz,T) drawMeshO(&M_UNIT,mMul(M_,mRaw(sx,0,0,ox,0,sy,0,oy,0,0,sz,oz)),DO(.lit=1,.blend=2,.tint=T))
  GB(M,0,QL(145,100),0,QL(55,100),QL(6,10),QL(15,10),G);
  for(int a2=-1;a2<=1;a2+=2)for(int b=-1;b<=1;b+=2){const q32 sw=QM(qsin(QM(t,QL(42,10))+(a2*b>0?0:M_PI)),QL(45,100));const M34 L=mMul(M,mC(2,mT(a2*QL(2,10),QL(125,100),b*QL(6,10)),mRX(sw)));GB(L,0,-QL(62,100),0,QL(12,100),QL(125,100),QL(12,100),G);}
  const M34 NK=mMul(M,mC(2,mT(0,QL(175,100),QL(7,10)),mRX(-QL(6,10))));GB(NK,0,QL(4,10),0,QL(26,100),QL(9,10),QL(3,10),G);
  const M34 Hh=mMul(NK,mC(2,mT(0,QL(9,10),QL(1,10)),mRX(QL(9,10))));GB(Hh,0,0,QL(18,100),QL(24,100),QL(26,100),QL(55,100),G);
  for(int s=-1;s<=1;s+=2){const M34 A=mMul(Hh,mC(3,mT(s*QL(1,10),QL(12,100),-QL(5,100)),mRZ(-s*QL(5,10)),mRX(-QL(3,10))));GB(A,0,QL(45,100),0,QL(5,100),QL(9,10),QL(5,100),AN);
    for(int tn=0;tn<3;tn++){const M34 T=mMul(A,mC(2,mT(0,QL(3,10)+tn*QL(22,100),0),mRX(QL(9,10))));GB(T,0,QL(16,100),0,QL(4,100),QL(32,100),QL(4,100),AN);}}
  #undef GB
}
static void kDrawBooks(q32 t){
  static const q32 BC[5][3]={{QL(55,100),QL(12,100),QL(1,10)},{QL(12,100),QL(25,100),QL(5,10)},{QL(15,100),QL(4,10),QL(2,10)},{QL(5,10),QL(35,100),QL(1,10)},{QL(35,100),QL(12,100),QL(4,10)}},PG[3]={QL(95,100),QL(92,100),QL(82,100)};
  const q32 cx=QL(96,10),cy=KFY[1]+QL(34,10),cz=0;
  for(int b=0;b<18;b++){const q32 th=QM(t,QL(55,100))+b*TAU/18,r=QL(23,10)+QM(QL(5,10),qsin(b*QL(17,10)+QM(t,QL(8,10)))),x=cx+QM(qsin(th),r),z=cz+QM(QM(qcos(th),r),QL(85,100)),y=cy+QM(QL(9,10),qsin(QM(t,QL(9,10))+b*QL(21,10)));
    const q32 fl=QL(35,100)+QM(QL(45,100),(QL(5,10)+QM(QL(5,10),qsin(t*7+QI(b)))));const M34 M=mC(3,mT(x,y,z),mRY(th+M_PI/2),mRX(QM(QL(15,100),qsin(t+QI(b)))));
    part3(M,0,0,0,QL(4,100),QL(5,100),QL(3,10),TX_FLAT,PG);
    for(int s=-1;s<=1;s+=2){const M34 C=mMul(M,mRZ(s*fl));part3(C,s*QL(13,100),0,0,QL(26,100),QL(2,100),QL(32,100),TX_FLAT,BC[b%5]);}}
}
static void kDrawArmillary(q32 t){
  const q32 cx=QL(96,10),cy=KFY[2]+QI(3),cz=0;static const q32 GD[3]={QI(1),QL(78,100),QL(3,10)},BL[3]={QL(2,10),QL(35,100),QL(9,10)};
  RT_MID=KM_GILT;
  drawMeshO(&M_KRING,mC(4,mT(cx,cy,cz),mRY(QM(t,QL(35,100))),mRX(QL(4,10)),mS(QL(16,10),QL(16,10),QL(16,10))),DO(.tint=GD));
  drawMeshO(&M_KRING,mC(4,mT(cx,cy,cz),mRY(QM(-t,QL(5,10))),mRZ(QL(11,10)),mS(QL(13,10),QL(13,10),QL(13,10))),DO(.tint=GD));
  drawMeshO(&M_KRING,mC(4,mT(cx,cy,cz),mRX(QM(t,QL(7,10))),mRY(M_PI/2),mS(QI(1),QI(1),QI(1))),DO(.tint=GD));
  drawMeshO(&M_KRING,mC(4,mT(cx,cy,cz),mRZ(QL(41,100)),mRX(M_PI/2),mS(QL(185,100),QL(185,100),QL(185,100))),DO(.tint=GD));
  drawMeshO(&M_ICO,mC(2,mT(cx,cy,cz),mS(QL(34,100),QL(34,100),QL(34,100))),DO(.tint=GD));
  RT_MID=0;
  for(int k=0;k<5;k++){const q32 a=QM(t,(QL(9,10)-k*QL(12,100)))+k*QL(13,10),r=QL(55,100)+k*QL(25,100);const q32 C[3]={QL(4,10)+QL(12,100)*k,QL(55,100),QI(1)-QL(1,10)*k};drawMeshO(&M_ICO,mC(2,mT(cx+QM(qsin(a),r),cy+QM(QL(2,10),qsin(a*2)),cz+QM(qcos(a),r)),mS(QL(7,100),QL(7,100),QL(7,100))),DO(.lit=1,.tint=C));(void)BL;}
  part3(mT(cx,KFY[2],cz),0,QL(6,10),0,QL(3,10),QL(12,10),QL(3,10),TX_PLANK,NULL);
}
static void kDrawOrnithopter(q32 t){
  static const q32 WD[3]={QL(62,100),QL(42,100),QL(24,100)},SL[3]={QL(95,100),QL(88,100),QL(7,10)},SK[3]={QL(9,10),QL(7,10),QL(55,100)},RD[3]={QL(6,10),QL(12,100),QL(1,10)};
  const q32 ph=QM(t,QL(22,100)),r=QI(19),x=QM(qsin(ph),r),z=QM(qcos(ph),r),y=QI(49)+2*qsin(QM(t,QL(5,10))),yaw=ph+M_PI/2,fl=QM(qsin(QM(t,QL(31,10))),QL(55,100));
  const M34 M=mC(3,mT(x,y,z),mRY(yaw),mRZ(QL(18,100)));
  part3(M,0,0,0,QL(28,100),QL(28,100),QL(32,10),TX_PLANK,WD);part3(M,0,QL(25,100),-QI(2),QL(18,10),QL(5,100),QI(1),TX_FLAT,SL);part3(M,0,QL(55,100),-QL(21,10),QL(5,100),QL(6,10),QL(9,10),TX_FLAT,SL);
  for(int s=-1;s<=1;s+=2){const M34 Wg=mMul(M,mC(2,mT(s*QL(15,100),QL(1,10),QL(2,10)),mRZ(s*fl)));part3(Wg,s*QL(23,10),0,0,QL(46,10),QL(4,100),QL(17,10),TX_FLAT,SL);part3(Wg,s*QL(23,10),QL(4,100),QL(8,10),QL(46,10),QL(8,100),QL(8,100),TX_PLANK,WD);
    for(int k=1;k<4;k++)part3(Wg,s*k*QL(115,100),QL(4,100),QL(1,10),QL(6,100),QL(6,100),QL(15,10),TX_PLANK,WD);}
  part3(M,0,-QL(35,100),QL(3,10),QL(3,10),QL(4,10),QL(6,10),TX_FLAT,RD);part3(M,0,0,QL(45,100),QL(2,10),QL(2,10),QL(2,10),TX_FLAT,SK);
}
static void kDrawKoi(q32 t){
  static const q32 KC[3][3]={{QI(1),QL(45,100),QL(12,100)},{QL(95,100),QL(92,100),QL(86,100)},{QI(1),QL(78,100),QL(2,10)}};
  const q32 X0=QI(-73),X1=QI(73),Z0=QI(-81),Z1=QL(275,10),P=2*(X1-X0)+2*(Z1-Z0);
  for(int i=0;i<18;i++){const q32 p=qmod(QM(t,(QL(11,10)+QM(QL(25,100),hash2(i,1,1501))))+i*P/18+1000*P,P);q32 x,z,hx,hz;
    if(p<X1-X0){x=X0+p;z=Z0;hx=QI(1);hz=0;}else if(p<X1-X0+Z1-Z0){x=X1;z=Z0+(p-(X1-X0));hx=0;hz=QI(1);}else if(p<2*(X1-X0)+Z1-Z0){x=X1-(p-(X1-X0)-(Z1-Z0));z=Z1;hx=QI(-1);hz=0;}else{x=X0;z=Z1-(p-2*(X1-X0)-(Z1-Z0));hx=0;hz=QI(-1);}
    const q32 off=(hash2(i,2,1501)-QL(5,10))*14+2*qsin(QM(t,QL(4,10))+QI(i));x+=QM(hz,off);z-=QM(hx,off);if(hyp2(x-CX,z-CZ)>QI(70))continue;
    const q32 yaw=qatan2(hx,hz)+QM(QL(25,100),qsin(t*3+QI(i))),wg=QM(qsin(t*6+QI(i)),QL(4,10));const M34 M=mC(2,mT(x,-QL(125,100)-QM(QL(15,100),qsin(t+QI(i))),z),mRY(yaw));const q32*C=KC[i%3];
    drawMeshO(&M_ICO,mMul(M,mS(QL(14,100),QL(1,10),QL(38,100))),DO(.lit=1,.tint=C));const M34 T=mMul(M,mC(2,mT(0,0,-QL(35,100)),mRY(wg)));drawMeshO(&M_UNIT,mMul(T,mRaw(QL(1,100),0,0,0,0,QL(16,100),0,0,0,0,QL(22,100),-QL(1,10))),DO(.lit=1,.tint=C,.two=1));}
}
static void kDrawBunnies(q32 t){
  static const q32 HG[3]={QL(22,100),QL(48,100),QL(2,10)};(void)t;
  for(int k=0;k<6;k++){const q32*b=kBunny[k];const q32 hp=clampd(b[2],0,QI(1)),y=QM(qsin(QM(hp,M_PI)),QL(9,10));const M34 M=mC(2,mT(b[0],y,b[1]),mRY(k*QL(13,10)+QM(hp,QL(4,10))));RT_MID=KM_LAWN;
    drawMeshO(&M_ICO,mMul(M,mC(2,mT(0,QL(75,100),0),mS(QL(75,100),QL(65,100),QL(9,10)))),DO(.tint=HG));drawMeshO(&M_ICO,mMul(M,mC(2,mT(0,QL(135,100),QL(65,100)),mS(QL(42,100),QL(4,10),QL(42,100)))),DO(.tint=HG));
    for(int s=-1;s<=1;s+=2)part3(M,s*QL(15,100),QL(195,100),QL(6,10),QL(14,100),QL(75,100),QL(1,10),TX_LEAF,HG);RT_MID=0;}
}
static void kDrawFountain(q32 t){
  for(int i=0;i<110;i++){const q32 T=QL(32,10)+QM(QL(16,10),hash2(i,1,1601)),u=qmod(QD(t,T)+hash2(i,2,1601),QI(1)),a=QM(hash2(i,3,1601),TAU)+QM(u,QL(12,10)),r=QL(6,10)+QM(QM(QL(32,10),hash2(i,4,1601)),(QI(1)-QM(u,QL(5,10))));
    const q32 x=QM(qsin(a),r),z=QI(62)+QM(qcos(a),r),y=QL(2,10)+QM(u,QL(95,10)),f=QM((QI(1)-u),(u<QL(1,10)?u*10:QI(1)));cMat(TX_FLAT,150*f,200*f,255*f,QI(1),2,1);kDot(x,y,z,QL(6,100));}
}
static void kDrawWisps(q32 t){
  for(int i=0;i<14;i++){const q32 a=QM(t,QL(3,10))+i*QL(45,100),x=QM(qsin(a+QI(i)),(QI(3)+i*QL(4,10))),z=KGZ+QM(qcos(QM(a,QL(13,10))),(QL(25,10)+i*QL(3,10)))+QI((i&1?3:-3)),y=QL(8,10)+QM(QL(14,10),(QL(5,10)+QM(QL(5,10),qsin(QM(t,QL(11,10))+i*QL(23,10)))));
    const q32 f=QL(6,10)+QM(QL(4,10),qsin(t*5+QI(i)));cMat(TX_FLAT,170*f,255*f,140*f,QI(1),2,1);kDot(x,y,z,QL(7,100));}
}
/* ---- where you are ---- */
/* ---- the side galleries' upper floors ------------------------------------------------------------------------
 *  Both arcaded side wings get a real first floor, reached by a stair along their south end wall.
 *  East: a museum and workshop of technical marvels (Maudslay's bench micrometer, gauge blocks, a difference engine
 *  fragment, an Antikythera reconstruction in progress, a flyball governor, a granite surface plate with three cast
 *  iron plates being scraped flat, an engine lathe, bench vises, a Bridgeport knee mill, a Stirling engine).
 *  West: rooms of records, a wall of modular synthesizer that Richard D James plays (melodic microtuned acid, in
 *  17 notes to the octave, made up as it goes), and a tape room. */
#define GUF QL(56,10)    /* upper floor level */
#define GWH QL(105,10)   /* eaves */
static Col3 K_IRON,K_GRAN,K_STEEL,K_PAINT,K_PAINT2,K_PANEL,K_BRASS,K_BLK,K_OAK,K_CREAM;
static Mesh M_KCYL,M_KGEAR;static int kGalMeshes=0;
static void kWorkCols(void){
  K_IRON=kc(TX_FLAT,QI(74),QI(76),QI(80));K_GRAN=kc(TX_FLAT,QI(36),QI(36),QI(40));K_STEEL=kc(TX_FLAT,QI(178),QI(182),QI(188));K_PAINT=kc(TX_FLAT,QI(112),QI(124),QI(118));K_PAINT2=kc(TX_FLAT,QI(58),QI(82),QI(124));
  K_PANEL=kc(TX_FLAT,QI(196),QI(198),QI(202));K_BRASS=kc(TX_FLAT,QI(198),QI(156),QI(74));K_BLK=kc(TX_FLAT,QI(26),QI(26),QI(28));K_OAK=kc(TX_FLAT,QI(150),QI(104),QI(62));K_CREAM=kc(TX_FLAT,QI(226),QI(218),QI(196));
}
/* horizontal cylinder along x (axis 0) or z (axis 2) from a0 to a1, centred on (b,y): b is z for axis x, x for axis z */
static void kHCyl(MB*mb,int axis,q32 a0,q32 a1,q32 b,q32 y,q32 r,int seg,Col3 col,int mat){
  const int st=mb->n;mbMat=mat;mbCyl(mb,0,0,0,a1-a0,r,r,seg,TX_FLAT,col,1);mbMat=0;
  mbXf(mb,st,axis==0?mC(2,mT(a0,y,b),mRZ(-M_PI/2)):mC(2,mT(b,y,a0),mRX(M_PI/2)));}
static void kWorkMeshes(void){
  if(kGalMeshes)return;
  kGalMeshes=1;MB mb;const Col3 W1=CL(QI(1),QI(1),QI(1));
  mbInit(&mb,QI(32));mbCyl(&mb,0,0,0,QI(1),QI(1),QI(1),12,TX_FLAT,W1,1);M_KCYL=mbMesh(&mb);
  /* a gear, radius 1 at the tips, 0..1 thick along y, 24 teeth */
  mbInit(&mb,QI(32));{const int T=24,NP=T*4;V3 P[96];for(int i=0;i<NP;i++){const q32 a=i*TAU/NP,r=(i%4==1||i%4==2)?QI(1):QL(86,100);P[i]=V(QM(qsin(a),r),0,QM(qcos(a),r));}
    const V3 up=V(0,QI(1),0),dn=V(0,QI(-1),0);
    for(int i=0;i<NP;i++){const V3 a=P[i],b=P[(i+1)%NP];const V3 a1=V(a.v[0],QI(1),a.v[2]),b1=V(b.v[0],QI(1),b.v[2]);
      mbTri(&mb,V(0,QI(1),0),a1,b1,TX_FLAT,W1,0,0,&up,NULL);mbTri(&mb,V(0,0,0),a,b,TX_FLAT,W1,0,0,&dn,NULL);
      const q32 mx=(a.v[0]+b.v[0])/2,mz=(a.v[2]+b.v[2])/2;mbQuadN(&mb,a,b,b1,a1,TX_FLAT,W1,V(mx,0,mz),0);}}
  M_KGEAR=mbMesh(&mb);
}
static const M34 KI={{QI(1),0,0,0,0,QI(1),0,0,0,0,QI(1),0}};
static void kBoxD(q32 x0,q32 y0,q32 z0,q32 x1,q32 y1,q32 z1,const q32*c){part3(KI,(x0+x1)/2,(y0+y1)/2,(z0+z1)/2,qabs(x1-x0),qabs(y1-y0),qabs(z1-z0),TX_FLAT,c);}
/* a cylinder from a to b of radius r, turned by ang about its axis */
static void kCylP(q32 ax,q32 ay,q32 az,q32 bx,q32 by,q32 bz,q32 r,q32 ang,const q32*c,int lit){
  q32 u[3]={bx-ax,by-ay,bz-az};const q32 l=hyp3(u[0],u[1],u[2]);if(l<QL(1,1000000000))return;for(int i=0;i<3;i++)u[i]=QD(u[i],l);
  q32 t[3]={0,0,0};if(qabs(u[1])<QL(9,10))t[1]=QI(1);else t[0]=QI(1);
  q32 a[3]={QM(t[1],u[2])-QM(t[2],u[1]),QM(t[2],u[0])-QM(t[0],u[2]),QM(t[0],u[1])-QM(t[1],u[0])};const q32 al=hyp3(a[0],a[1],a[2]);for(int i=0;i<3;i++)a[i]=QD(a[i],al);
  q32 b[3]={QM(a[1],u[2])-QM(a[2],u[1]),QM(a[2],u[0])-QM(a[0],u[2]),QM(a[0],u[1])-QM(a[1],u[0])};
  const q32 cs=qcos(ang),sn=qsin(ang);q32 A[3],B[3];for(int i=0;i<3;i++){A[i]=QM(a[i],cs)+QM(b[i],sn);B[i]=QM(-a[i],sn)+QM(b[i],cs);}
  drawMeshO(&M_KCYL,mRaw(QM(A[0],r),QM(u[0],l),QM(B[0],r),ax,QM(A[1],r),QM(u[1],l),QM(B[1],r),ay,QM(A[2],r),QM(u[2],l),QM(B[2],r),az),DO(.texp1=TX_FLAT+1,.lit=lit,.tint=c));}
/* a gear centred at p, axis along unit (ax,ay,az) through its centre, radius r, thickness th, turned by ang */
static void kGearD(q32 px,q32 py,q32 pz,int axis,q32 r,q32 th,q32 ang,const q32*c){
  M34 R=axis==0?mRZ(-M_PI/2):axis==2?mRX(M_PI/2):mT(0,0,0);
  drawMeshO(&M_KGEAR,mC(4,mT(px,py,pz),R,mRY(ang),mC(2,mT(0,-th/2,0),mS(r,th,r))),DO(.texp1=TX_FLAT+1,.tint=c));}

/* the wing itself */
static void kGalleryWing(int sd){
  MB mb;mbInit(&mb,QI(32));
  const q32 xc=sd*QI(53),xm=sd*QI(62),x0=qmin(xc,xm),x1=qmax(xc,xm),z0=QI(-62),z1=QI(6),th=QI(1),L=z1-z0;
  for(q32 s=0;s<=L+QL(1,100);s+=QL(45,10)){const q32 pz=z0+s;kBox(&mb,xc-QL(45,100),0,pz-QL(45,100),xc+QL(45,100),QL(46,10),pz+QL(45,100),TX_CONC,K_TUF,KM_CARVE,1);}
  KOp up[16],lo[16];int nu=0,nl=0;const q32 door=sd>0?QI(-30):QNAN;
  for(q32 s=QI(3);s<L-QL(25,10)&&nl<14;s+=QL(55,10)){
    const int dr=!QISNAN(door)&&qabs(door-z0-s)<QL(28,10);lo[nl++]=dr?(KOp){s-QL(12,10),s+QL(12,10),0,QL(36,10),0}:(KOp){s-QL(75,100),s+QL(75,100),QI(1),QL(44,10),1};
    if(z0+s<QL(5,10))up[nu++]=(KOp){s-QL(75,100),s+QL(75,100),GUF+QI(1),GUF+QL(38,10),1};}
  kWall(&mb,xc,z0,xc,z1,th,QL(46,10),GWH,up,nu,KM_TUF);
  kWall(&mb,xm,z0,xm,z1,th,-QL(17,10),GUF,lo,nl,KM_TUF);kWall(&mb,xm,z0,xm,z1,th,GUF,GWH,up,nu,KM_TUF);
  kWall(&mb,x0,z0,x1,z0,th,0,GWH,NULL,0,KM_TUF);kWall(&mb,x0,z1,x1,z1,th,0,GWH,NULL,0,KM_TUF);
  kAdd(&mb);mbInit(&mb,QI(32));
  #define SX(a) (QM(QI(sd),(a)))
  #define KBX(xa,y0,za,xb,y1,zb,...) kBox(&mb,qmin(SX(xa),SX(xb)),y0,za,qmax(SX(xa),SX(xb)),y1,zb,__VA_ARGS__)
  /* the stair: 22 steps along the south end wall, climbing toward the courtyard */
  const q32 sx0=QL(602,10),run=QL(28,100),sz0=-QL(615,10),sz1=-QL(598,10);const int NS=22;const q32 hx0=sx0-NS*run,hx1=sx0;
  for(int i=0;i<NS;i++)KBX(sx0-i*run,0,sz0,sx0-(i+1)*run,(i+1)*GUF/NS,sz1,TX_CONC,K_TUFD,KM_TUF,1);
  /* the floor, with the stairwell left open */
  KBX(QL(535,10),QL(52,10),sz0,hx0,GUF,sz1,TX_PLANK,K_WOOD,KM_PARQ,1);KBX(hx1,QL(52,10),sz0,QL(615,10),GUF,sz1,TX_PLANK,K_WOOD,KM_PARQ,1);
  KBX(QL(535,10),QL(52,10),sz1,QL(615,10),GUF,QL(55,10),TX_PLANK,K_WOOD,KM_PARQ,1);
  /* balustrade round the stairwell, open where the stair arrives */
  KBX(hx0+QL(14,10),GUF,sz1,hx1+QL(14,100),GUF+QI(1),sz1+QL(14,100),TX_CONC,K_TUF,KM_CARVE,1);KBX(hx1,GUF,sz0,hx1+QL(14,100),GUF+QI(1),sz1,TX_CONC,K_TUF,KM_CARVE,1);
  /* beams under the floor and over the rooms, the ceiling */
  for(q32 z=-QL(584,10);z<QI(5);z+=QL(16,10)){KBX(QL(535,10),QL(49,10),z-QL(12,100),QL(615,10),QL(52,10),z+QL(12,100),TX_PLANK,K_DARKW,KM_PARQ,0);KBX(QL(535,10),GWH-QL(8,10),z-QL(12,100),QL(615,10),GWH-QL(5,10),z+QL(12,100),TX_PLANK,K_DARKW,KM_PARQ,0);}
  KBX(QL(535,10),GWH-QL(5,10),-QL(615,10),QL(615,10),GWH,QL(55,10),TX_PLANK,K_WOOD,KM_PARQ,0);
  /* the rooms: cross walls with doors down the middle */
  const q32 cw[4]={QI(sd>0?-46:-44),QI(sd>0?-28:-16),sd>0?QI(-12):QNAN,QI(2)};
  for(int k=0;k<4;k++){const q32 z=cw[k];if(QISNAN(z))continue;const KOp d={QL(31,10),QL(49,10),GUF,GUF+QL(26,10),0};kWall(&mb,SX(QL(535,10)),z,SX(QL(615,10)),z,QL(3,10),GUF,GWH-QL(5,10),&d,k<3,KM_TUF);}
  kBox(&mb,x0-QL(3,10),GWH-QL(1,10),z0-QL(3,10),x1+QL(3,10),GWH+QL(35,100),z1+QL(3,10),TX_CONC,K_TUF,KM_CARVE,0);
  kRoof(&mb,x0-QL(2,10),z0-QL(2,10),x1+QL(2,10),z1+QL(2,10),GWH+QL(35,100),QM((x1-x0),QL(42,100)),0);
  for(q32 s=QI(4);s<L-QI(3);s+=QI(7))for(int e=-1;e<=1;e+=2)kDormer(&mb,e<0?x0:x1,z0+s,GWH+QL(35,100),QI(e),0);
  for(q32 s=QI(9);s<L-QI(5);s+=QI(13))kChimney(&mb,(x0+x1)/2,z0+s,GWH+QI(1),QL(45,10),QI(1),QL(14,10));
  kAdd(&mb);
  #undef KBX
  #undef SX
}

/* ---- east: the museum and the workshop ---- */
#define KF GUF
static const q32 KLX=QI(60),KLY=GUF+QL(12,10);          /* lathe spindle axis (along z), headstock at +z */
static const q32 KMX=QL(58865,1000),KMZ=-QI(5);           /* Bridgeport spindle */
static void kPlinth(MB*mb,q32 x,q32 z,q32 hx,q32 hz,q32 h){kBox(mb,x-hx,KF,z-hz,x+hx,KF+h,z+hz,TX_FLAT,K_OAK,KM_PARQ,1);kBox(mb,x-hx-QL(3,100),KF+h-QL(3,100),z-hz-QL(3,100),x+hx+QL(3,100),KF+h,z+hz+QL(3,100),TX_FLAT,K_OAK,KM_PARQ,0);}
static void kPlaque(MB*mb,q32 x,q32 z,int alongZ,q32 h){kOBox(mb,x,z,QL(16,100),QL(12,1000),alongZ?M_PI/2:0,KF+h-QL(3,10),KF+h-QL(12,100),TX_FLAT,K_BRASS,KM_GILT,0);}  /* on the front of a plinth h tall */
static void kBench(MB*mb,q32 x0,q32 z0,q32 x1,q32 z1,q32 h){
  kBox(mb,x0,KF+h-QL(6,100),z0,x1,KF+h,z1,TX_FLAT,K_OAK,KM_PARQ,1);
  for(int i=0;i<4;i++){const q32 x=(i&1)?x1-QL(8,100):x0+QL(8,100),z=(i&2)?z1-QL(8,100):z0+QL(8,100);kBox(mb,x-QL(4,100),KF,z-QL(4,100),x+QL(4,100),KF+h-QL(6,100),z+QL(4,100),TX_FLAT,K_OAK,KM_PARQ,0);}
  kBox(mb,x0+QL(5,100),KF+QL(18,100),z0+QL(5,100),x1-QL(5,100),KF+QL(21,100),z1-QL(5,100),TX_FLAT,K_OAK,KM_PARQ,0);}
static void kMarvels(void){
  kWorkCols();kWorkMeshes();
  MB mb;mbInit(&mb,QI(32));
  /* MUSEUM: Maudslay's bench micrometer */
  kPlinth(&mb,QL(603,10),QI(-56),QL(45,100),QI(1),QL(9,10));kPlaque(&mb,QL(5984,100),QI(-56),1,QL(9,10));
  kBox(&mb,QL(6015,100),KF+QL(9,10),-QL(566,10),QL(6045,100),KF+QL(97,100),-QL(554,10),TX_FLAT,K_IRON,KM_IRON,0);
  kBox(&mb,QL(602,10),KF+QL(97,100),-QL(5655,100),QL(604,10),KF+QL(112,100),-QL(5645,100),TX_FLAT,K_IRON,KM_IRON,0);kBox(&mb,QL(602,10),KF+QL(97,100),-QL(5575,100),QL(604,10),KF+QL(112,100),-QL(5565,100),TX_FLAT,K_IRON,KM_IRON,0);
  kHCyl(&mb,2,-QL(565,10),-QL(553,10),QL(603,10),KF+QL(106,100),QL(12,1000),8,K_STEEL,KM_STEEL);kHCyl(&mb,2,-QL(566,10),-QL(5645,100),QL(603,10),KF+QL(106,100),QL(2,100),8,K_STEEL,KM_STEEL);
  /* gauge blocks in their case, and a wrung stack */
  kPlinth(&mb,QL(603,10),QI(-51),QL(45,100),QL(9,10),QL(9,10));kPlaque(&mb,QL(5984,100),QI(-51),1,QL(9,10));
  kBox(&mb,QI(60),KF+QL(9,10),-QL(516,10),QL(606,10),KF+QL(95,100),-QL(504,10),TX_FLAT,K_OAK,KM_PARQ,0);kBox(&mb,QL(6058,100),KF+QL(95,100),-QL(516,10),QL(6062,100),KF+QL(125,100),-QL(504,10),TX_FLAT,K_OAK,KM_PARQ,0);
  kBox(&mb,QL(6002,100),KF+QL(95,100),-QL(5158,100),QL(6056,100),KF+QL(96,100),-QL(5042,100),TX_FLAT,kc(TX_FLAT,QI(110),QI(30),QI(40)),0,0);
  for(int r=0;r<5;r++)for(int i=0;i<16;i++){const q32 z=-QL(515,10)+i*QL(66,1000),x=QL(6007,100)+r*QL(1,10),h=QL(4,1000)+QL(3,1000)*(i%5)+QM(QL(12,1000),(r==4?QD(QI(i),QI(16)):0));
    kBox(&mb,x,KF+QL(96,100),z,x+QL(35,1000),KF+QL(96,100)+QL(9,1000)+h,z+QL(9,1000)+QM(QL(25,1000),(r>=3?QD(QI(i),QI(16)):QL(2,10))),TX_FLAT,K_STEEL,KM_STEEL,0);}
  for(int k=0;k<6;k++)kBox(&mb,QL(6008,100),KF+QL(9,10)+k*QL(2,100),-QL(5025,100)-QL(5,1000)*k,QL(60115,1000),KF+QL(92,100)+k*QL(2,100),-QL(5024,100)-QL(5,1000)*k+QL(9,1000),TX_FLAT,K_STEEL,KM_STEEL,0);
  /* a fragment of the Difference Engine: brass plates, three columns of figure wheels */
  kPlinth(&mb,QL(545,10),-QL(505,10),QL(5,10),QL(9,10),QL(75,100));kPlaque(&mb,QL(5501,100),-QL(505,10),1,QL(75,100));
  kBox(&mb,QL(541,10),KF+QL(75,100),-QL(512,10),QL(549,10),KF+QL(79,100),-QL(498,10),TX_FLAT,K_BRASS,KM_GILT,0);kBox(&mb,QL(541,10),KF+QL(155,100),-QL(512,10),QL(549,10),KF+QL(159,100),-QL(498,10),TX_FLAT,K_BRASS,KM_GILT,0);
  for(int c=0;c<3;c++){const q32 z=-QL(5095,100)+c*QL(45,100);kCyl(&mb,QL(545,10),z,KF+QL(79,100),KF+QL(155,100),QL(12,1000),QL(12,1000),8,TX_FLAT,K_STEEL,KM_STEEL,0);
    for(int k=0;k<6;k++)kCyl(&mb,QL(545,10),z,KF+QL(86,100)+k*QL(11,100),KF+QL(9,10)+k*QL(11,100),QL(11,100),QL(11,100),16,TX_FLAT,K_BRASS,KM_GILT,1);}
  for(int k=0;k<4;k++){const q32 x=k&1?QL(5485,100):QL(5415,100),z=k&2?-QL(4985,100):-QL(5115,100);kCyl(&mb,x,z,KF+QL(79,100),KF+QL(155,100),QL(2,100),QL(2,100),8,TX_FLAT,K_BRASS,KM_GILT,0);}
  /* the Antikythera bench: the case taking shape, parts laid out, a lamp */
  kBench(&mb,QL(5375,100),-QL(487,10),QL(5555,100),-QL(474,10),QL(85,100));kPlaque(&mb,QL(5465,100),-QL(4871,100),0,QL(85,100));
  kBox(&mb,QL(5448,100),KF+QL(85,100),-QL(4805,100),QL(5482,100),KF+QL(86,100),-QL(4785,100),TX_FLAT,K_OAK,KM_PARQ,0);
  kBox(&mb,QL(5448,100),KF+QL(86,100),-QL(4787,100),QL(5482,100),KF+QL(104,100),-QL(4785,100),TX_FLAT,K_OAK,KM_PARQ,0);
  for(int i=0;i<7;i++){const q32 x=QL(5395,100)+i*QL(8,100),z=-QL(4845,100)+QL(5,100)*(i&1);kCyl(&mb,x,z,KF+QL(85,100),KF+QL(856,1000),QL(15,1000)+QL(8,1000)*(i%3),QL(15,1000)+QL(8,1000)*(i%3),12,TX_FLAT,K_BRASS,KM_GILT,1);}
  kCyl(&mb,QL(5535,100),-QL(476,10),KF+QL(85,100),KF+QL(13,10),QL(12,1000),QL(12,1000),6,TX_FLAT,K_BLK,0,0);kCyl(&mb,QL(5525,100),-QL(4775,100),KF+QL(126,100),KF+QL(132,100),QL(8,100),QL(5,100),10,TX_FLAT,K_BLK,0,0);
  /* the model engine with its flyball governor */
  kPlinth(&mb,QL(575,10),QI(-56),QL(5,10),QL(5,10),QL(6,10));kPlaque(&mb,QL(575,10),-QL(5651,100),0,QL(6,10));
  kBox(&mb,QL(5715,100),KF+QL(6,10),-QL(5625,100),QL(5785,100),KF+QL(64,100),-QL(5575,100),TX_FLAT,K_IRON,KM_IRON,0);kHCyl(&mb,0,QL(572,10),QL(5748,100),-QL(561,10),KF+QL(72,100),QL(6,100),12,K_PAINT2,0);
  kCyl(&mb,QL(577,10),-QL(559,10),KF+QL(64,100),KF+QL(95,100),QL(1,100),QL(1,100),6,TX_FLAT,K_BRASS,KM_GILT,0);
  kAdd(&mb);mbInit(&mb,QI(32));
  /* METROLOGY: the granite surface plate on its stand */
  kBox(&mb,QL(569,10),KF+QL(65,100),-QL(379,10),QL(581,10),KF+QL(9,10),-QL(361,10),TX_FLAT,K_GRAN,KM_GRANITE,1);
  kBox(&mb,QI(57),KF+QL(55,100),-QL(378,10),QI(58),KF+QL(65,100),-QL(362,10),TX_FLAT,K_PAINT2,KM_PAINT,0);
  for(int k=0;k<4;k++){const q32 x=k&1?QL(579,10):QL(571,10),z=k&2?-QL(363,10):-QL(377,10);kBox(&mb,x-QL(4,100),KF,z-QL(4,100),x+QL(4,100),KF+QL(55,100),z+QL(4,100),TX_FLAT,K_PAINT2,KM_PAINT,0);}
  kBox(&mb,QL(5705,100),KF+QL(15,100),-QL(3775,100),QL(5795,100),KF+QL(19,100),-QL(3625,100),TX_FLAT,K_PAINT2,KM_PAINT,0);
  /* the scraping bench: blue, scrapers, a surface gauge */
  kBench(&mb,QL(605,10),QI(-44),QL(614,10),-QL(385,10),QL(88,100));
  kCyl(&mb,QL(609,10),-QL(433,10),KF+QL(88,100),KF+QL(94,100),QL(4,100),QL(4,100),12,TX_FLAT,kc(TX_FLAT,QI(30),QI(50),QI(150)),0,1);
  for(int i=0;i<3;i++)kBox(&mb,QL(607,10)+i*QL(15,100),KF+QL(88,100),-QL(426,10),QL(6072,100)+i*QL(15,100),KF+QL(9,10),-QL(422,10)+QL(5,100)*i,TX_FLAT,K_STEEL,KM_STEEL,0);
  kBox(&mb,QL(608,10),KF+QL(88,100),-QL(403,10),QI(61),KF+QL(9,10),-QL(401,10),TX_FLAT,K_IRON,KM_IRON,0);kCyl(&mb,QL(609,10),-QL(402,10),KF+QL(9,10),KF+QL(12,10),QL(8,1000),QL(8,1000),6,TX_FLAT,K_STEEL,KM_STEEL,0);
  kBox(&mb,QL(606,10),KF+QL(88,100),-QL(394,10),QL(613,10),KF+QL(93,100),-QL(388,10),TX_FLAT,K_IRON,KM_IRON,0);
  kAdd(&mb);mbInit(&mb,QI(32));
  /* LATHE ROOM: an engine lathe, headstock to your left as you face it */
  kBox(&mb,QL(596,10),KF,-QL(193,10),QL(605,10),KF+QL(85,100),-QL(182,10),TX_FLAT,K_PAINT,KM_PAINT,1);kBox(&mb,QL(596,10),KF,-QL(215,10),QL(605,10),KF+QL(85,100),-QL(205,10),TX_FLAT,K_PAINT,KM_PAINT,1);
  kBox(&mb,QL(5945,100),KF+QL(85,100),-QL(216,10),QL(6065,100),KF+QL(9,10),-QL(181,10),TX_FLAT,K_IRON,KM_IRON,1);
  kBox(&mb,QL(5975,100),KF+QL(9,10),-QL(215,10),QL(6025,100),KF+QI(1),-QL(183,10),TX_FLAT,K_PAINT,KM_PAINT,0);
  kBox(&mb,QL(5977,100),KF+QI(1),-QL(215,10),QL(5982,100),KF+QL(1015,1000),-QL(194,10),TX_FLAT,K_STEEL,KM_STEEL,0);kBox(&mb,QL(6018,100),KF+QI(1),-QL(215,10),QL(6023,100),KF+QL(1015,1000),-QL(194,10),TX_FLAT,K_STEEL,KM_STEEL,0);
  kBox(&mb,QL(596,10),KF+QI(1),-QL(194,10),QL(604,10),KF+QL(145,100),-QL(183,10),TX_FLAT,K_PAINT,KM_PAINT,1);kBox(&mb,QL(596,10),KF+QL(9,10),-QL(183,10),QL(6045,100),KF+QL(15,10),-QL(181,10),TX_FLAT,K_PAINT,KM_PAINT,0);
  kHCyl(&mb,2,-QL(1948,100),-QL(194,10),KLX,KLY,QL(5,100),12,K_PAINT,0);
  for(int i=0;i<3;i++)kHCyl(&mb,0,QL(5955,100),QL(596,10),-QL(189,10)+i*QL(18,100),KF+QL(13,10)-i*QL(7,100),QL(3,100),8,K_BLK,0);
  kHCyl(&mb,2,-QL(214,10),-QL(194,10),QL(5962,100),KF+QL(93,100),QL(9,1000),8,K_STEEL,KM_STEEL);kHCyl(&mb,2,-QL(214,10),-QL(194,10),QL(5962,100),KF+QL(88,100),QL(7,1000),8,K_STEEL,KM_STEEL);
  kBox(&mb,QL(598,10),KF+QI(1),-QL(2095,100),QL(602,10),KF+QL(127,100),-QL(2045,100),TX_FLAT,K_PAINT,KM_PAINT,0);kHCyl(&mb,2,-QL(2045,100),-QL(202,10),KLX,KLY,QL(3,100),10,K_PAINT,0);
  kHCyl(&mb,2,-QL(202,10),-QL(2008,100),KLX,KLY,QL(12,1000),8,K_STEEL,KM_STEEL);kHCyl(&mb,2,-QL(211,10),-QL(2095,100),KLX,KLY,QL(5,100),10,K_STEEL,KM_STEEL);
  kPlaque(&mb,QL(5959,100),-QI(20),1,QL(85,100));
  /* the vise bench */
  kBench(&mb,QL(536,10),QI(-26),QL(545,10),-QL(195,10),QL(86,100));
  for(int k=0;k<2;k++){const q32 z=k?-QI(21):-QL(245,10);kBox(&mb,QI(54),KF+QL(86,100),z-QL(9,100),QL(5442,100),KF+QL(92,100),z+QL(9,100),TX_FLAT,K_PAINT2,KM_PAINT,0);
    kBox(&mb,QI(54),KF+QL(92,100),z-QL(1,10),QL(541,10),KF+QL(106,100),z+QL(1,10),TX_FLAT,K_PAINT2,KM_PAINT,0);kBox(&mb,QL(541,10),KF+QL(98,100),z-QL(1,10),QL(5411,100),KF+QL(106,100),z+QL(1,10),TX_FLAT,K_STEEL,KM_STEEL,0);}
  kAdd(&mb);mbInit(&mb,QI(32));
  /* MILL ROOM: a Bridgeport knee mill, the operator facing east */
  kBox(&mb,QL(589,10),KF,KMZ-QL(5,10),QL(602,10),KF+QL(12,100),KMZ+QL(5,10),TX_FLAT,K_PAINT,KM_PAINT,1);
  kBox(&mb,QL(5935,100),KF+QL(12,100),KMZ-QL(3,10),QI(60),KF+QL(155,100),KMZ+QL(3,10),TX_FLAT,K_PAINT,KM_PAINT,1);
  kBox(&mb,QL(586,10),KF+QL(5,10),KMZ-QL(3,10),QL(5935,100),KF+QL(95,100),KMZ+QL(3,10),TX_FLAT,K_PAINT,KM_PAINT,1);
  kCyl(&mb,QL(5895,100),KMZ,KF+QL(12,100),KF+QL(5,10),QL(4,100),QL(4,100),8,TX_FLAT,K_STEEL,KM_STEEL,0);
  kBox(&mb,QL(5862,100),KF+QL(95,100),KMZ-QL(2,10),QL(5932,100),KF+QL(104,100),KMZ+QL(2,10),TX_FLAT,K_PAINT,KM_PAINT,0);
  kCyl(&mb,QL(5967,100),KMZ,KF+QL(155,100),KF+QL(165,100),QL(3,10),QL(3,10),16,TX_FLAT,K_PAINT,KM_PAINT,1);
  kBox(&mb,QL(5872,100),KF+QL(165,100),KMZ-QL(17,100),QL(5995,100),KF+QL(186,100),KMZ+QL(17,100),TX_FLAT,K_PAINT,KM_PAINT,0);
  kBox(&mb,QL(587,10),KF+QL(142,100),KMZ-QL(15,100),QL(5905,100),KF+QL(17,10),KMZ+QL(15,100),TX_FLAT,K_PAINT,KM_PAINT,0);
  kCyl(&mb,QL(5892,100),KMZ,KF+QL(186,100),KF+QL(216,100),QL(12,100),QL(12,100),14,TX_FLAT,K_PAINT,KM_PAINT,1);kCyl(&mb,QL(5892,100),KMZ,KF+QL(216,100),KF+QL(222,100),QL(7,100),QL(4,100),10,TX_FLAT,K_PAINT,KM_PAINT,1);
  kCyl(&mb,KMX,KMZ,KF+QL(133,100),KF+QL(142,100),QL(4,100),QL(4,100),12,TX_FLAT,K_STEEL,KM_STEEL,1);
  kBox(&mb,QL(5855,100),KF+QL(68,100),KMZ-QL(6,100),QL(586,10),KF+QL(78,100),KMZ+QL(6,100),TX_FLAT,K_STEEL,KM_STEEL,0);
  for(int i=0;i<3;i++){const q32 a=i*TAU/3;kBox(&mb,QL(5868,100),KF+QL(15,10)+QM(qsin(a),QL(9,100))-QL(8,1000),KMZ+QL(16,100)+QM(qcos(a),QL(9,100))-QL(8,1000),QL(587,10),KF+QL(15,10)+QM(qsin(a),QL(9,100))+QL(8,1000),KMZ+QL(16,100)+QM(qcos(a),QL(9,100))+QL(8,1000),TX_FLAT,K_BLK,0,0);}
  kPlaque(&mb,QL(5859,100),-QI(5),1,QL(92,100));
  /* a cabinet of tooling, and the Stirling engine bench */
  kBox(&mb,QL(607,10),KF,-QL(95,10),QL(614,10),KF+QL(11,10),-QL(82,10),TX_FLAT,K_PAINT2,KM_PAINT,1);
  for(int i=0;i<4;i++)kBox(&mb,QL(6069,100),KF+QL(12,100)+i*QL(25,100),-QL(945,100),QL(607,10),KF+QL(3,10)+i*QL(25,100),-QL(825,100),TX_FLAT,K_STEEL,KM_STEEL,0);
  kBench(&mb,QL(536,10),-QL(85,10),QL(545,10),-QL(45,10),QL(86,100));
  kBox(&mb,QL(5385,100),KF+QL(86,100),-QL(685,100),QL(542,10),KF+QL(88,100),-QL(625,100),TX_FLAT,K_BRASS,KM_GILT,0);kCyl(&mb,QL(5402,100),-QL(67,10),KF+QL(88,100),KF+QI(1),QL(35,1000),QL(35,1000),12,TX_FLAT,K_STEEL,KM_STEEL,1);
  kCyl(&mb,QL(5402,100),-QL(64,10),KF+QL(88,100),KF+QL(98,100),QL(2,100),QL(2,100),10,TX_FLAT,K_BRASS,KM_GILT,1);kBox(&mb,QL(5394,100),KF+QL(88,100),-QL(625,100),QL(5398,100),KF+QL(112,100),-QL(621,100),TX_FLAT,K_BRASS,KM_GILT,0);
  for(int i=0;i<5;i++)kCyl(&mb,QL(5425,100),-QL(52,10)+i*QL(1,10),KF+QL(86,100),KF+QL(87,100),QL(1,100)+QL(4,1000)*i,QL(1,100)+QL(4,1000)*i,8,TX_FLAT,K_BRASS,KM_GILT,1);
  kAdd(&mb);
}
/* ---- west: records, the modular studio, the tape room ---- */
#define KNLED 90
static q32 kLed[KNLED][4];static int nKLed=0;      /* x y z colour */
static const q32 KRX=-QL(6055,100),KRZ=-QL(3425,100);           /* where Richard stands, facing the modular */
static void kSynthRooms(void){
  kWorkCols();kWorkMeshes();
  MB mb;mbInit(&mb,QI(32));
  /* RECORD ROOM: low cabinets of records under the windows, tall shelves on the north wall */
  kBox(&mb,-QL(615,10),KF,-QI(58),-QI(61),KF+QL(9,10),-QI(45),TX_FLAT,K_OAK,KM_PARQ,1);
  for(int sh=0;sh<2;sh++){const q32 x=-QL(615,10),y0=KF+QL(6,100)+sh*QL(43,100);q32 z=-QL(579,10);int i=0;
    while(z<-QL(451,10)){const q32 w=QL(3,100)+QM(QL(12,100),hash2(i,sh,2101)),e=qmin(z+w,-QL(451,10));const q32 h=QL(31,100)+QM(QL(2,100),hash2(i,sh,2102)),t=hash2(i,sh,2103);
      const Col3 c=kc(TX_FLAT,QI(60)+180*hash2(i,sh,2104),QI(50)+QM(170*hash2(i,sh,2105),t),QI(50)+QM(190*hash2(i,sh,2106),(QI(1)-t)));
      kBox(&mb,x+QL(5,100),y0,z,-QL(6098,100),y0+h,e,TX_FLAT,c,0,0);z=e+QL(2,1000);i++;}
    kBox(&mb,-QL(615,10),KF+QL(42,100)+sh*QL(43,100),-QI(58),-QL(6097,100),KF+QL(45,100)+sh*QL(43,100),-QI(45),TX_FLAT,K_OAK,KM_PARQ,0);}
  for(int side=0;side<2;side++){const q32 xa=side?-QL(564,10):-QL(614,10),xb=side?-QL(536,10):-QL(586,10);
    kBox(&mb,xa,KF,-QL(446,10),xb,KF+QL(23,10),-QL(4415,100),TX_FLAT,K_OAK,KM_PARQ,1);
    for(int sh=0;sh<5;sh++){const q32 y0=KF+QL(8,100)+sh*QL(44,100);q32 x=xa+QL(4,100);int i=side*1000+sh*100;
      while(x<xb-QL(6,100)){const q32 w=QL(3,100)+QM(QL(1,10),hash2(i,7,2111)),e=qmin(x+w,xb-QL(4,100)),h=QL(31,100)+QM(QL(3,100),hash2(i,7,2112));
        const Col3 c=kc(TX_FLAT,QI(40)+200*hash2(i,7,2113),QI(40)+200*hash2(i,7,2114),QI(40)+200*hash2(i,7,2115));
        kBox(&mb,x,y0,-QL(4462,100),e,y0+h,-QL(446,10)+QL(32,100),TX_FLAT,c,0,0);x=e+QL(2,1000);i++;}}}
  /* the turntable console, a rug, two armchairs */
  kBox(&mb,-QL(581,10),KF,-QL(524,10),-QL(569,10),KF+QL(72,100),-QL(516,10),TX_FLAT,K_OAK,KM_PARQ,1);
  kBox(&mb,-QL(5775,100),KF+QL(72,100),-QL(5225,100),-QL(5725,100),KF+QL(8,10),-QL(5185,100),TX_FLAT,K_BLK,0,0);
  kBox(&mb,-QL(595,10),KF,-QI(56),-QL(555,10),KF+QL(12,1000),-QI(48),TX_FLAT,kc(TX_FLAT,QI(120),QI(40),QI(36)),KM_WEAVE,0);
  for(int k=0;k<2;k++){const q32 x=k?-QL(562,10):-QL(588,10),z=-QI(55);kBox(&mb,x-QL(45,100),KF,z-QL(45,100),x+QL(45,100),KF+QL(42,100),z+QL(45,100),TX_FLAT,kc(TX_FLAT,QI(70),QI(90),QI(60)),KM_WEAVE,1);
    kBox(&mb,x-QL(45,100),KF+QL(42,100),z-QL(45,100),x+QL(45,100),KF+QI(1),z-QL(3,10),TX_FLAT,kc(TX_FLAT,QI(70),QI(90),QI(60)),KM_WEAVE,0);
    for(int s=-1;s<=1;s+=2)kBox(&mb,x+s*QL(45,100)-QL(8,100),KF+QL(42,100),z-QL(45,100),x+s*QL(45,100)+QL(8,100),KF+QL(62,100),z+QL(45,100),TX_FLAT,kc(TX_FLAT,QI(70),QI(90),QI(60)),KM_WEAVE,0);}
  for(int k=0;k<2;k++){const q32 z=k?-QI(51):-QI(53);kBox(&mb,-QL(596,10),KF,z-QL(15,100),-QL(593,10),KF+QL(85,100),z+QL(15,100),TX_FLAT,K_BLK,0,1);kCyl(&mb,-QL(5929,100),z,KF+QL(55,100),KF+QL(56,100),QL(9,100),QL(9,100),12,TX_FLAT,kc(TX_FLAT,QI(60),QI(60),QI(64)),0,0);}
  /* crates of records on the floor */
  for(int k=0;k<3;k++){const q32 x=-QI(54),z=-QI(50)+k*QL(45,100);kBox(&mb,x-QL(2,10),KF,z-QL(18,100),x+QL(2,10),KF+QL(3,10),z+QL(18,100),TX_FLAT,kc(TX_FLAT,QI(40+k*70),QI(120),QI(160-k*40)),0,1);}
  kAdd(&mb);mbInit(&mb,QI(32));
  kCylCol(KRX,KRZ,QL(32,100),KF,KF+QL(18,10));
  /* STUDIO: the modular wall, between two windows, its rows of modules facing the room */
  const q32 mz0=-QL(362,10),mz1=-QL(323,10),fx=-QL(6108,100);
  kBox(&mb,-QL(615,10),KF,mz0-QL(5,100),-QL(611,10),KF+QL(285,100),mz1+QL(5,100),TX_FLAT,K_OAK,KM_PARQ,1);
  nKLed=0;
  for(int row=0;row<4;row++){const q32 y0=KF+QL(8,10)+row*QL(5,10),y1=y0+QL(44,100);q32 z=mz0;int i=row*100;
    kBox(&mb,fx-QL(2,100),y0-QL(3,100),mz0,fx+QL(5,1000),y0,mz1,TX_FLAT,K_BLK,0,0);
    while(z<mz1-QL(5,100)){static const q32 WS[5]={QL(8,100),QL(12,100),QL(16,100),QL(2,10),QL(32,100)};const q32 w=WS[QT((hash2(i,1,2201)*5))];const q32 e=qmin(z+w,mz1);
      const int dark=hash2(i,2,2202)<QL(3,10);mbMat=KM_PANEL;
      mbQuadN(&mb,V(fx,y0,z),V(fx,y0,e),V(fx,y1,e),V(fx,y1,z),TX_FLAT,dark?K_BLK:K_PANEL,V(QI(1),0,0),0);mbMat=0;
      const int nk=QT((QD((e-z),QL(6,100))));
      for(int k=0;k<nk;k++){const q32 kz=z+QM((QI(k)+QL(5,10)),(e-z))/nk;
        for(int r=0;r<3;r++){const q32 ky=y1-QL(8,100)-r*QL(12,100);const q32 sz=r==0?QL(22,1000):QL(15,1000);
          if(hash2(i*7+k,r,2203)<QL(75,100)){const int st=mb.n;mbCyl(&mb,0,0,0,QL(25,1000),sz,QM(sz,QL(85,100)),8,TX_FLAT,hash2(i,k,2204)<QL(5,10)?K_BLK:K_CREAM,1);mbXf(&mb,st,mC(2,mT(fx,ky,kz),mRZ(-M_PI/2)));}
          else kBox(&mb,fx,ky-QL(8,1000),kz-QL(8,1000),fx+QL(12,1000),ky+QL(8,1000),kz+QL(8,1000),TX_FLAT,K_STEEL,KM_STEEL,0);}
        const q32 jy=y0+QL(6,100);kBox(&mb,fx,jy-QL(7,1000),kz-QL(7,1000),fx+QL(1,100),jy+QL(7,1000),kz+QL(7,1000),TX_FLAT,K_BLK,0,0);
        if(nKLed<KNLED&&hash2(i,k,2205)<QL(55,100)){q32*l=kLed[nKLed++];l[0]=fx+QL(8,1000);l[1]=y1-QL(35,1000);l[2]=kz;l[3]=qfloor(hash2(i,k,2206)*4);}}
      z=e+QL(2,1000);i++;}}
  /* patch cables hanging between the rows */
  for(int c=0;c<26;c++){const q32 za=mz0+QL(1,10)+QM(QL(37,10),hash2(c,1,2211)),zb=qmin(mz1-QL(5,100),qmax(mz0+QL(5,100),za+QM((hash2(c,2,2212)-QL(5,10)),QL(12,10))));
    const int ra=QT((hash2(c,3,2213)*4)),rb=QT((hash2(c,4,2214)*4));const q32 ya=KF+QL(86,100)+ra*QL(5,10),yb=KF+QL(86,100)+rb*QL(5,10),sag=QL(12,100)+QM(QL(25,100),hash2(c,5,2215));
    static const q32 CC[6][3]={{QI(230),QI(60),QI(50)},{QI(250),QI(200),QI(40)},{QI(60),QI(170),QI(240)},{QI(240),QI(240),QI(240)},{QI(40),QI(40),QI(40)},{QI(240),QI(110),QI(200)}};const q32*cc=CC[c%6];const Col3 col=kc(TX_FLAT,cc[0],cc[1],cc[2]);
    for(int s=0;s<10;s++){const q32 t0=QD(QI(s),QI(10)),t1=QD(QI((s+1)),QI(10));
      const q32 y0=ya+QM((yb-ya),t0)-QM(QM(sag*4,t0),(QI(1)-t0)),y1=ya+QM((yb-ya),t1)-QM(QM(sag*4,t1),(QI(1)-t1)),z0=za+QM((zb-za),t0),z1=za+QM((zb-za),t1),x0=fx+QL(3,100)+QM(QL(5,100),qsin(QM(t0,M_PI))),x1=fx+QL(3,100)+QM(QL(5,100),qsin(QM(t1,M_PI))),w=QL(4,1000);
      mbQuadN(&mb,V(x0,y0-w,z0),V(x1,y1-w,z1),V(x1,y1+w,z1),V(x0,y0+w,z0),TX_FLAT,col,V(QI(1),0,0),1);}}
  /* the desk with the microtonal keyboard and a mixer, the monitors, a sofa, a rug */
  kBox(&mb,-QL(596,10),KF,-QL(364,10),-QL(566,10),KF+QL(1,100),-QL(319,10),TX_FLAT,kc(TX_FLAT,QI(40),QI(56),QI(96)),KM_WEAVE,0);
  kBench(&mb,-QL(594,10),-QL(378,10),-QL(585,10),-QL(365,10),QL(78,100));
  kBox(&mb,-QL(593,10),KF+QL(78,100),-QL(3765,100),-QL(586,10),KF+QL(83,100),-QL(3665,100),TX_FLAT,K_BLK,0,0);
  for(int r=0;r<5;r++)for(int k=0;k<12;k++){const q32 x=-QL(5925,100)+r*QL(13,100),z=-QL(376,10)+k*QL(8,100)+(r&1)*QL(4,100);kCyl(&mb,x,z,KF+QL(83,100),KF+QL(845,1000),QL(3,100),QL(3,100),6,TX_FLAT,(k*3+r*2)%17<5?K_BLK:K_CREAM,0,1);}
  kBench(&mb,-QL(594,10),-QI(32),-QL(585,10),-QL(309,10),QL(78,100));kBox(&mb,-QL(593,10),KF+QL(78,100),-QL(319,10),-QL(586,10),KF+QL(84,100),-QI(31),TX_FLAT,kc(TX_FLAT,QI(70),QI(70),QI(74)),0,0);
  for(int k=0;k<2;k++){const q32 z=k?-QL(306,10):-QL(382,10);kCyl(&mb,-QL(584,10),z,KF,KF+QI(1),QL(3,100),QL(3,100),6,TX_FLAT,K_BLK,0,0);kBox(&mb,-QL(5855,100),KF+QI(1),z-QL(13,100),-QL(5825,100),KF+QL(142,100),z+QL(13,100),TX_FLAT,K_BLK,0,1);
    kHCyl(&mb,0,-QL(5825,100),-QL(5824,100),z,KF+QL(112,100),QL(7,100),12,kc(TX_FLAT,QI(90),QI(90),QI(96)),0);kHCyl(&mb,0,-QL(5825,100),-QL(5824,100),z,KF+QL(133,100),QL(3,100),10,kc(TX_FLAT,QI(120),QI(120),QI(126)),0);}
  kBox(&mb,-QL(545,10),KF,-QI(37),-QL(536,10),KF+QL(45,100),-QI(33),TX_FLAT,kc(TX_FLAT,QI(150),QI(60),QI(40)),KM_WEAVE,1);kBox(&mb,-QL(5385,100),KF+QL(45,100),-QI(37),-QL(536,10),KF+QL(95,100),-QI(33),TX_FLAT,kc(TX_FLAT,QI(150),QI(60),QI(40)),KM_WEAVE,0);
  kAdd(&mb);mbInit(&mb,QI(32));
  /* TAPE ROOM: a reel-to-reel against the wall, a table with the drum machine, the little silver box and a scope */
  kBox(&mb,-QL(614,10),KF,-QL(1295,100),-QL(604,10),KF+QL(9,10),-QL(1185,100),TX_FLAT,kc(TX_FLAT,QI(88),QI(70),QI(52)),KM_PARQ,1);
  kBox(&mb,-QL(614,10),KF+QL(9,10),-QL(1295,100),-QL(611,10),KF+QL(165,100),-QL(1185,100),TX_FLAT,kc(TX_FLAT,QI(150),QI(150),QI(154)),KM_PANEL,1);
  kBox(&mb,-QL(611,10),KF+QL(98,100),-QL(125,10),-QL(6106,100),KF+QL(106,100),-QL(123,10),TX_FLAT,K_STEEL,KM_STEEL,0);
  kBench(&mb,-QL(596,10),-QL(37,10),-QL(554,10),-QL(28,10),QL(8,10));
  kBox(&mb,-QL(594,10),KF+QL(8,10),-QL(36,10),-QL(586,10),KF+QL(86,100),-QI(3),TX_FLAT,kc(TX_FLAT,QI(210),QI(206),QI(198)),0,0);
  kBox(&mb,-QL(583,10),KF+QL(8,10),-QL(35,10),-QL(577,10),KF+QL(84,100),-QL(305,100),TX_FLAT,K_PANEL,KM_PANEL,0);
  for(int k=0;k<13;k++)kBox(&mb,-QL(5827,100)+k*QL(42,1000),KF+QL(84,100),-QL(342,100),-QL(5824,100)+k*QL(42,1000),KF+QL(846,1000),-QL(337,100),TX_FLAT,k%2?K_BLK:K_CREAM,0,0);
  for(int k=0;k<6;k++)mbCyl(&mb,-QL(582,10)+k*QL(9,100),-QL(318,100),KF+QL(84,100),KF+QL(86,100),QL(12,1000),QL(1,100),8,TX_FLAT,K_BLK,1);
  kBox(&mb,-QL(571,10),KF+QL(8,10),-QL(35,10),-QL(565,10),KF+QL(11,10),-QI(3),TX_FLAT,kc(TX_FLAT,QI(150),QI(152),QI(156)),KM_PANEL,0);
  kBox(&mb,-QI(57),KF+QL(88,100),-QL(351,100),-QL(5675,100),KF+QL(105,100),-QL(35,10),TX_FLAT,kc(TX_FLAT,QI(10),QI(30),QI(16)),0,0);
  kBox(&mb,-QL(562,10),KF+QL(8,10),-QL(345,100),-QL(556,10),KF+QI(1),-QL(305,100),TX_FLAT,K_BLK,0,0);
  kAdd(&mb);
}

/* ---- the moving parts ---- */
static struct{
  q32 lathe,lr,lr0,lz,lph,millT,mill,mz,mdep,vise[2],viseW[2],gov,govW,diff,diffW,stir,warp;
  int lrun,mrun,mpass,plStep,plPhase,plPair;q32 plT,plErr[3],antik;
}KW={0};
#define KPL_N 3
static const q32 KPLZ[3]={-QL(3755,100),-QI(37),-QL(3645,100)},KPLX=QL(5725,100);
static void kGalInit(void){
  memset(&KW,0,sizeof KW);KW.lr=KW.lr0=QL(254,10000);KW.lz=-QL(2007,100);KW.vise[0]=QL(2,100);KW.vise[1]=QL(8,100);KW.viseW[0]=QL(2,100);KW.viseW[1]=QL(8,100);KW.govW=QL(6,10);KW.gov=QL(6,10);
  KW.plErr[0]=QI(38);KW.plErr[1]=QI(44);KW.plErr[2]=QI(51);KW.plPhase=-1;KW.mdep=0;KW.mz=0;
}
static q32 kPlateSpots(int p){return clampd(QL(15,10)+QM((QI(60)-KW.plErr[p]),QL(42,100)),QL(15,10),QI(24));}
static const char*kPlName="ABC";
/* the generative acid in the studio (and on the turntable in the record room) */
#define AC_BPM QI(132)
static struct{uint32_t seed;int deg[16],oct[16],gate[16],acc[16],sld[16];int side,rec;q32 vis,lastF;long bars;}KA={0};
static int64_t acT0=-1;static long acStep=0;
static const q32 KA17[7]={0,QI(3),QI(5),QI(7),QI(10),QI(12),QI(14)};   /* degrees of 17 equal steps to the octave: neutral thirds and sixths */
static void acidGen(uint32_t seed){
  KA.seed=seed;uint32_t s=seed*2654435761u+12345u;
  #define AR() ((s=s*1664525u+1013904223u),u24unit(s>>8))
  for(int i=0;i<16;i++){KA.gate[i]=AR()<QL(72,100)||i==0;KA.deg[i]=QT((AR()*7));if(i%4==0&&AR()<QL(6,10))KA.deg[i]=0;KA.oct[i]=AR()<QL(25,100)?1:AR()<QL(12,100)?-1:0;KA.acc[i]=AR()<QL(3,10);KA.sld[i]=AR()<QL(22,100);}
  #undef AR
}
static q32 acidHz(int deg,int oct,q32 base){return QM(base,qpow(QI(2),QI(oct)+QD(KA17[deg%7],QI(17))));}
static void acidStep(long k,q32 g,q32 pan){
  const int st=(int)(k%16);const long bar=k/16;const q32 sd=QD(QI(60),AC_BPM)/4;
  const q32 wow=QI(1)+QM(QM(QL(12,1000),KW.warp),qsin(k*QL(9,10)))+QM(QL(3,1000),qsin(k*QL(13,100)));
  /* drums: four on the floor, claps, ticking hats, drill rolls at the end of each eight bars */
  if(st%4==0)sndTone(0,QL(24,100),OSC_SINE,QI(140),QI(42),QM(QL(5,10),g),QM(pan,QL(3,10)),0);
  if(st==4||st==12)sndNoise(0,QL(16,100),FT_BP,QI(1500),QL(9,10),QM(QL(22,100),g),pan,QI(900));
  if(st%2==0)sndNoise(0,QL(25,1000),FT_HP,QI(8500),QL(7,10),QM(QL(5,100),g),clampd(pan+QL(25,100),QI(-1),QI(1)),0);else if(st%4==3)sndNoise(0,QL(1,10),FT_HP,QI(7000),QL(7,10),QM(QL(35,1000),g),clampd(pan+QL(3,10),QI(-1),QI(1)),0);
  if(bar%8==7&&st>=8){const int n=st>=12?4:2;for(int q=0;q<n;q++)sndNoise(q*sd/n,QL(35,1000),FT_BP,QI(1600+st*140+q*220),QL(14,10),QM(QL(13,100),g),clampd(pan-QL(2,10)+QL(1,10)*q,QI(-1),QI(1)),0);}
  /* the acid line */
  const int i=st;if(KA.gate[i]){const q32 f=QM(acidHz(KA.deg[i],KA.oct[i],QI(55)),wow),f0=KA.sld[i]&&KA.lastF>0?KA.lastF:f;
    const q32 sweep=QL(5,10)+QM(QL(5,10),qsin(k*QL(21,1000)+KA.seed*QL(37,100))),fc=(KA.acc[i]?2600:1300)*(QL(35,100)+sweep);
    sndAcid(0,KA.sld[(i+1)%16]?QM(sd,QL(105,100)):QM(sd,QL(62,100)),(bar/4)%2?OSC_SQUARE:OSC_SAW,f0,f,fc,QI(140),QI(KA.acc[i]?17:12),QM((KA.acc[i]?QL(12,100):QL(85,1000)),g),pan);KA.lastF=f;}
  /* a melodic line above it, every other bar */
  if(bar%2==1&&(st==0||st==3||st==6||st==10||st==13)){const int d=(KA.deg[(st*5)%16]+st/3)%7;const q32 f=QM(acidHz(d,3,QI(55)),wow);
    sndTone(0,QM(sd,QL(26,10)),OSC_SINE,f,f,QM(QL(35,1000),g),clampd(pan+QL(35,100),QI(-1),QI(1)),0);sndTone(0,QM(sd,QL(26,10)),OSC_SINE,QM(f,QL(1003,1000)),QM(f,QL(1003,1000)),QM(QL(2,100),g),clampd(pan-QL(35,100),QI(-1),QI(1)),0);}
  /* slow chords every two bars */
  if(st==0&&bar%2==0){const int r=KA.deg[(bar/2)%16]%7;for(int q=0;q<3;q++){const q32 f=QM(acidHz((r+q*2)%7,2+((r+q*2)>=7),QI(55)),wow);sndTone(0,sd*30,OSC_SINE,f,f,QM(QL(22,1000),g),(q-1)*QL(5,10),1);}}
  if(st==15&&bar%4==3){acidGen(KA.seed+(uint32_t)(KA.side*7919+1));}  /* every four bars it mutates a little */
}
static void acidUpdate(q32 dt){
  const q32 sd=QD(QI(60),AC_BPM)/4;
  /* the studio is the source; the record room has its own when a record is on */
  const q32 ds=hyp2(PL.x-KRX,PL.z-KRZ),dr=hyp2(PL.x+QL(575,10),PL.z+QI(52));const int up=PL.y>GUF-QL(8,10)&&PL.x<-QL(533,10)&&PL.z<QL(22,10);
  q32 gs=clampd(QI(1)-(ds-QI(5))/34,0,QI(1)),gr=KA.rec?clampd(QI(1)-(dr-QI(5))/26,0,QI(1)):0;gs=QM(gs,gs);gr=QM(gr,gr);if(!up){gs=QM(gs,QL(22,100));gr=QM(gr,QL(22,100));}
  const q32 g=qmax(gs,gr),pan=gs>=gr?panOf(KRX,KRZ):panOf(-QL(575,10),QI(-52));
  if(!auLive()||muted||g<QL(4,1000)){acT0=-1;KA.vis+=QD(dt,sd);return;}
  pthread_mutex_lock(&AU.mu);const int64_t now=AU.t;pthread_mutex_unlock(&AU.mu);
  if(acT0<0){acT0=now+QT((QL(12,100)*SR));acStep=QT(KA.vis)+1;acT0-=QT(qfloor(acStep*sd*SR+QL(5,10)));}
  #define ACAT(k) (acT0+QT(qfloor(QM((k),sd)*SR+QL(5,10))))
  while(ACAT(QI(acStep))<now)acStep++;
  while(ACAT(QI(acStep))<now+QT((QL(2,10)*SR))){sndAt=ACAT(QI(acStep));acidStep(acStep,QM(g,QL(9,10)),pan);sndAt=-1;acStep++;}
  KA.vis=QD(QI((now-acT0))/SR,sd);
  #undef ACAT
}
/* things you can work with F */
typedef struct{q32 x,y,z,r;const char*prompt;}KItem;
enum{KI_MAUD,KI_GAUGE,KI_DIFF,KI_ANTIK,KI_GOV,KI_PLATES,KI_LATHE,KI_VISE1,KI_VISE2,KI_MILL,KI_STIR,KI_TT,KI_RDJ,KI_TAPE,KI_BOX,KI_N};
static const KItem KITEMS[KI_N]={
  {QL(603,10),GUF,QI(-56),QL(15,10),"*F* read about Maudslay's bench micrometer"},{QL(603,10),GUF,QI(-51),QL(15,10),"*F* read about the gauge blocks"},
  {QL(545,10),GUF,-QL(505,10),QL(15,10),"*F* turn the Difference Engine's crank"},{QL(5465,100),GUF,QI(-48),QL(13,10),"*F* look at the Antikythera reconstruction"},
  {QL(575,10),GUF,QI(-56),QL(14,10),"*F* open the steam valve"},{QL(575,10),GUF,QI(-37),QI(2),"*F* scrape and test the plates (three-plate method)"},
  {QI(59),GUF,-QL(199,10),QL(19,10),"*F* start the lathe"},{QL(549,10),GUF,-QL(245,10),QL(9,10),"*F* work the vise"},{QL(549,10),GUF,-QI(21),QL(9,10),"*F* work the vise"},
  {QI(58),GUF,-QI(5),QL(17,10),"*F* start the Bridgeport"},{QL(549,10),GUF,-QL(65,10),QL(11,10),"*F* nudge the Stirling engine"},
  {-QL(575,10),GUF,QI(-52),QL(15,10),"*F* put a record on"},{-QL(598,10),GUF,-QL(3425,100),QL(19,10),"*F* watch Richard D James play"},
  {-QI(60),GUF,-QL(124,10),QL(15,10),"*F* warp the tape"},{-QI(58),GUF,-QI(4),QL(16,10),"*F* new pattern on the little silver box"}};
static int kItNear(void){
  int bi=-1;q32 bd=QHUGE;
  for(int i=0;i<KI_N;i++){const KItem*k=&KITEMS[i];if(qabs(PL.y-k->y)>QL(14,10))continue;const q32 d=hyp2(PL.x-k->x,PL.z-k->z);if(d<k->r&&d<bd){bd=d;bi=i;}}
  return bi;
}
static void kItPrompt(void){
  const int i=kItNear();if(i<0)return;
  const char*p=KITEMS[i].prompt;
  if(i==KI_LATHE&&KW.lrun)p="*F* stop the lathe";else if(i==KI_MILL&&KW.mrun)p="*F* stop the Bridgeport";
  else if(i==KI_PLATES&&KW.plPhase>=0)p="Rubbing, scraping, testing...";else if(i==KI_TT&&KA.rec)p="*F* turn the record over";
  snprintf(chPrompt,sizeof chPrompt,"%s",p);
}
static void kSay(const char*s,q32 t){snprintf(chSay,sizeof chSay,"%s",s);chSayT=t;chSayI=-2;}
static int kItUse(void){
  const int i=kItNear();if(i<0)return 0;
  static int rdjLine=0;char b[160];
  switch(i){
  case KI_MAUD:kSay("Henry Maudslay's bench micrometer, about 1805. His shop called it the Lord Chancellor: its screw settled every argument about size.",QI(7));break;
  case KI_GAUGE:kSay("Johansson gauge blocks. Wring two together and they cling: a set of 81 stacks into thousands of lengths, each true to a few millionths of an inch.",QI(7));break;
  case KI_DIFF:{KW.diffW+=QI(1);static int n=0;n++;snprintf(b,sizeof b,"Clunk. The columns add their differences: n\xc2\xb2 + n + 41 = %d. Charles Babbage's fragment, 1832.",n*n+n+41);kSay(b,QI(5));
    sndNoise(0,QL(8,100),FT_BP,QI(900),QI(3),QL(12,100),0,0);sndNoise(QL(25,100),QL(6,100),FT_BP,QI(1300),QI(3),QL(1,10),0,0);}break;
  case KI_ANTIK:KW.antik=QI(6);kSay("An Antikythera mechanism, being rebuilt from the surviving fragments: a hand crank, bronze gears, the Sun and Moon on the front dial. Watch it turn.",QI(7));break;
  case KI_GOV:KW.govW=KW.govW>QL(15,10)?QL(6,10):QL(24,10);kSay(KW.govW>QL(15,10)?"Full steam: the balls fly out and the governor closes the throttle. James Watt fitted these to his engines from 1788.":"The valve eases and the balls drop back in.",QI(5));
    sndNoise(0,QL(6,10),FT_HP,QI(3000),QL(7,10),QL(6,100),0,0);break;
  case KI_PLATES:if(KW.plPhase<0){KW.plPhase=0;KW.plT=0;KW.plPair=KW.plStep%3;
      snprintf(b,sizeof b,"Blue on plate %c, then rub %c face down on it...",kPlName[KW.plPair],kPlName[(KW.plPair+1)%3]);kSay(b,QI(3));}break;
  case KI_LATHE:KW.lrun=!KW.lrun;if(KW.lrun&&KW.lr<=QL(127,10000)+QL(1,1000000)){KW.lr=KW.lr0=QL(254,10000);KW.lz=-QL(2007,100);}
    kSay(KW.lrun?"The lathe spins up: a 2 in steel bar, turned down 0.100 in a pass to 1.000 in.":"The lathe runs down.",QI(4));sndTone(0,QL(6,10),OSC_SAW,QI(60),QI(140),QL(4,100),QL(3,10),1);break;
  case KI_VISE1:case KI_VISE2:{const int v=i==KI_VISE2;KW.viseW[v]=KW.viseW[v]>QL(5,100)?0:QL(12,100);kSay(KW.viseW[v]>QL(5,100)?"You spin the handle. The jaw opens.":"You spin the handle. The jaw closes and bites.",QL(25,10));
    sndNoise(0,QL(3,10),FT_BP,QI(2400),QI(2),QL(5,100),0,0);}break;
  case KI_MILL:KW.mrun=!KW.mrun;kSay(KW.mrun?"The Bridgeport hums: a 1/2 in end mill cuts a slot in an aluminium block, 2 mm deeper each pass.":"The spindle winds down.",QI(4));sndTone(0,QL(6,10),OSC_SAW,QI(80),QI(180),QL(4,100),QL(3,10),1);break;
  case KI_STIR:KW.stir=qmin(QI(3),KW.stir+QL(12,10));kSay("A Stirling engine, half built: no exhaust and no valves, only a candle's warmth on the hot end, and it turns.",QI(5));break;
  case KI_TT:KA.rec=1;KA.side^=1;acidGen(KA.seed*31+7+KA.side);kSay(KA.side?"Side B. Melodic microtuned acid, pressed in Cornwall.":"Side A. Melodic microtuned acid, pressed in Cornwall.",QI(4));
    sndNoise(0,QL(4,10),FT_LP,QI(900),QL(7,10),QL(6,100),0,0);break;
  case KI_RDJ:{static const char*L[6]={
      "Richard D James is tuning an oscillator to seventeen notes per octave. He doesn't look up.",
      "He pulls a patch cable and the acid line folds back on itself.",
      "He nudges a clock divider and the hi-hats tumble into a drill roll.",
      "He sends the bassline a few cents flat on purpose, and nods.",
      "He hands you a cable. You plug it in somewhere. It sounds better.",
      "He turns the filter up until the room squelches, then lets it settle."};
    kSay(L[rdjLine++%6],QI(5));acidGen(KA.seed*1103515245u+(uint32_t)rdjLine);}break;
  case KI_TAPE:KW.warp=QI(1);kSay("The tape warps: wow and flutter bend every note on the way past the heads.",QI(4));break;
  case KI_BOX:acidGen(KA.seed+0x9e3779b9u);kSay("A new 16-step pattern on the little silver box: slides, accents, a lot of resonance.",QI(4));break;
  }
  return 1;
}
static void kGalUpdate(q32 dt){
  /* lathe: passes from the free end toward the chuck, 0.050 in off the diameter each time */
  if(KW.lrun){KW.lph+=dt*28;KW.lz+=QM(dt,QL(12,100));
    if(KW.lz>-QL(1956,100)){KW.lr0=KW.lr;KW.lz=-QL(2007,100);if(KW.lr<=QL(127,10000)+QL(1,1000000)){KW.lrun=0;kSay("Finished: 1.000 in diameter. Take out your rule (G) and check it.",QI(6));}else KW.lr=qmax(QL(127,10000),KW.lr-QL(127,100000));}}
  else if(KW.lph>0)KW.lph+=dt*2;
  /* mill: the table feeds the block under the cutter, then returns; the slot gets deeper */
  if(KW.mrun){KW.millT+=dt;const q32 ph=qmod(KW.millT,QI(9));KW.mz=ph<QI(6)?-QL(12,100)+QM(QL(24,100),ph)/6:QL(12,100)-QM(QL(24,100),(ph-QI(6)))/3;
    if(ph<dt){KW.mpass++;KW.mdep=qmin(QL(3,100),KW.mdep+QL(2,1000));if(KW.mdep>=QL(3,100)-QL(1,1000000)){KW.mrun=0;KW.millT=0;KW.mz=0;kSay("The slot is cut, 30 mm deep. The block is yours to measure.",QI(5));}}}
  for(int v=0;v<2;v++)KW.vise[v]+=QM((KW.viseW[v]-KW.vise[v]),qmin(QI(1),QM(dt,QL(25,10))));
  KW.gov+=QM((KW.govW-KW.gov),qmin(QI(1),QM(dt,QL(8,10))));KW.diff+=QM((KW.diffW-KW.diff),qmin(QI(1),dt*3));KW.stir=qmax(QL(8,10),KW.stir-QM(dt,QL(15,100)));KW.warp=qmax(0,KW.warp-QM(dt,QL(15,100)));KW.antik=qmax(0,KW.antik-dt);
  /* the three plates */
  if(KW.plPhase>=0){KW.plT+=dt;
    if(KW.plPhase==0&&KW.plT>QL(24,10)){KW.plPhase=1;KW.plT=0;kSay("The high spots show blue. Scrape them down.",QL(25,10));}
    else if(KW.plPhase==1&&KW.plT>QL(22,10)){KW.plPhase=2;KW.plT=0;
      for(int q=0;q<2;q++){const int p=(KW.plPair+q)%3;KW.plErr[p]=QM(KW.plErr[p],QL(7,10))+QL(5,10);}}
    else if(KW.plPhase==2&&KW.plT>QL(26,10)){KW.plPhase=-1;KW.plStep++;char b[160];
      const q32 mx=qmax(KW.plErr[0],qmax(KW.plErr[1],KW.plErr[2]));
      if(mx<QI(3))snprintf(b,sizeof b,"Tested on the granite: A %s, B %s, C %s \xc2\xb5m. Three plates that all fit each other must all be flat.",qstr(KW.plErr[0],1),qstr(KW.plErr[1],1),qstr(KW.plErr[2],1));
      else snprintf(b,sizeof b,"Tested on the granite: A %s, B %s, C %s \xc2\xb5m out of flat \xc2\xb7 %s spots per square inch. Again.",qstr(KW.plErr[0],0),qstr(KW.plErr[1],0),qstr(KW.plErr[2],0),qstr(kPlateSpots(KW.plPair),0));
      kSay(b,QI(7));sndTone(0,QL(15,100),OSC_SINE,QI(1200),QI(1200),QL(3,100),0,0);}
    if(KW.plPhase==1&&qmod(KW.plT,QL(35,100))<dt)sndNoise(0,QL(7,100),FT_BP,QI(3200),QI(3),QL(4,100),0,0);}
  if(KW.lrun&&qmod(chT,QL(5,10))<dt&&hyp2(PL.x-QL(595,10),PL.z+QI(22))<QI(12))sndNoise(0,QL(5,10),FT_BP,QI(2600),QI(2),QL(2,100),0,0);
  if(KW.mrun&&qmod(chT,QL(4,10))<dt&&hyp2(PL.x-QL(588,10),PL.z+QI(5))<QI(12))sndNoise(0,QL(4,10),FT_BP,QI(4200),QI(3),QL(2,100),0,0);
  acidUpdate(dt);
}
static void kDrawGalleries(q32 t){
  static const q32 STL[3]={QL(72,100),QL(74,100),QL(78,100)},IRN[3]={QL(3,10),QL(31,100),QL(33,100)},BRS[3]={QL(8,10),QL(62,100),QL(3,10)},PNT[3]={QL(44,100),QL(49,100),QL(46,100)},BLU[3]={QL(12,100),QL(22,100),QL(6,10)},BLK[3]={QL(1,10),QL(1,10),QL(11,100)},
    ALU[3]={QL(82,100),QL(83,100),QL(85,100)},SKIN[3]={QL(86,100),QL(68,100),QL(56,100)},HOOD[3]={QL(16,100),QL(16,100),QL(19,100)},TROU[3]={QL(12,100),QL(13,100),QL(17,100)},HAIR[3]={QL(33,100),QL(22,100),QL(14,100)},CU[3]={QL(85,100),QL(5,10),QL(3,10)},VNL[3]={QL(6,100),QL(6,100),QL(7,100)};
  const int east=CX>QI(30)&&hyp2(CX-QL(575,10),CZ+QI(28))<QI(60),west=CX<QI(-30)&&hyp2(CX+QL(575,10),CZ+QI(28))<QI(60);
  if(east){
    setWire(QI(220),QI(220),QI(230));
    /* the micrometer's wheel, the governor, the difference engine's crank, the Antikythera gears */
    if(hyp2(CX-QI(60),CZ+QI(54))<QI(14)){
      RT_MID=KM_GILT;kGearD(QL(603,10),KF+QL(106,100),-QL(5532,100),2,QL(12,100),QL(2,100),QM(t,QL(5,100)),BRS);
      const q32 w=QM(t,KW.gov)*7,sp=QL(25,100)+QM(QL(55,100),clampd(QD((KW.gov-QL(6,10)),QL(18,10)),0,QI(1)));
      kGearD(QL(5732,100),KF+QL(72,100),-QL(559,10),0,QL(1,10),QL(2,100),w,IRN);
      for(int s=0;s<2;s++){const q32 a=w+s*M_PI,bx=QL(577,10)+QM(QM(qsin(a),QL(12,100)),qsin(QM(sp,QL(12,10)))),bz=-QL(559,10)+QM(QM(qcos(a),QL(12,100)),qsin(QM(sp,QL(12,10)))),by=KF+QL(95,100)-QM(QL(12,100),qcos(QM(sp,QL(12,10))));
        kCylP(QL(577,10),KF+QL(95,100),-QL(559,10),bx,by,bz,QL(4,1000),0,BRS,0);drawMeshO(&M_ICO,mC(2,mT(bx,by,bz),mS(QL(25,1000),QL(25,1000),QL(25,1000))),DO(.texp1=TX_FLAT+1,.tint=BRS));}
      kCylP(QL(545,10),KF+QL(159,100),-QL(505,10),QL(545,10),KF+QL(17,10),-QL(505,10),QL(1,100),0,STL,0);{const q32 a=QM(KW.diff,TAU);kCylP(QL(545,10),KF+QL(17,10),-QL(505,10),QL(545,10)+QM(qsin(a),QL(15,100)),KF+QL(17,10),-QL(505,10)+QM(qcos(a),QL(15,100)),QL(8,1000),0,STL,0);}
      const q32 av=QM(t,(KW.antik>0?QL(12,10):QL(15,100)));
      kGearD(QL(5465,100),KF+QL(98,100),-QL(479,10),2,QL(75,1000),QL(4,1000),av,BRS);kGearD(QL(5457,100),KF+QL(96,100),-QL(4793,100),2,QL(45,1000),QL(4,1000),QD(QM(-av,QL(75,1000)),QL(45,1000)),BRS);kGearD(QL(5475,100),KF+QL(93,100),-QL(4793,100),2,QL(35,1000),QL(4,1000),QM(-av,QL(21,10)),BRS);
      kGearD(QL(5458,100),KF+QI(1),-QL(4796,100),2,QL(28,1000),QL(4,1000),QM(av,QL(27,10)),BRS);kGearD(QL(5405,100),KF+QL(86,100),-QL(482,10),1,QL(5,100),QL(4,1000),QL(3,10),BRS);RT_MID=0;}
    /* the three plates on the granite, the height gauge, a rule lying there */
    if(hyp2(CX-QL(575,10),CZ+QI(37))<QI(16)){
      const int ph=KW.plPhase;const int pa=KW.plPair,pb=(pa+1)%3;
      for(int p=0;p<3;p++){q32 px=KPLX,pz=KPLZ[p],py=KF+QL(9,10);
        if(ph==0&&p==pb){const q32 a=KW.plT*5;px=KPLX+QM(QL(3,100),qsin(a));pz=KPLZ[pa]+QM(QL(5,100),qcos(QM(a,QL(7,10))));py=KF+QL(96,100);}
        RT_MID=KM_IRON;kBoxD(px-QL(15,100),py,pz-QL(225,1000),px+QL(15,100),py+QL(6,100),pz+QL(225,1000),IRN);RT_MID=0;
        kBoxD(px-QL(17,100),py+QL(2,100),pz-QL(3,100),px-QL(15,100),py+QL(35,1000),pz+QL(3,100),IRN);kBoxD(px+QL(15,100),py+QL(2,100),pz-QL(3,100),px+QL(17,100),py+QL(35,1000),pz+QL(3,100),IRN);
        if(ph==0&&p==pb)continue;
        /* the transfer: blue where the plate bears, more and finer as it comes flat */
        if(hyp2(px-CX,pz-CZ)<QI(5)&&(p==pa||p==pb||KW.plStep>0)){const q32 bear=clampd(QI(1)-KW.plErr[p]/60,QL(8,100),QL(92,100)),cs=QD(QL(3,10),qmax(QI(4),QM(qsqrt(QM(kPlateSpots(p),QL(16,10))),QL(32,10))));
          const q32 sh=ph==1&&(p==pa||p==pb)?QI(1)-QM(QL(5,10),clampd(QD(KW.plT,QL(22,10)),0,QI(1))):QI(1);cMat(TX_FLAT,QI(40),QI(70),QI(170),QI(1),0,1);
          for(q32 u=-QL(14,100);u<QL(14,100);u+=cs)for(q32 v=-QL(215,1000);v<QL(215,1000);v+=cs){const int iu=QT(qfloor(QD(u,cs)*3+KW.plErr[p])),iv=QT(qfloor(QD(v,cs)*3+QI(p*31)));
            if(hash2(iu,iv,2301+p)<=QM(bear,sh)){const q32 r=QM(cs,QL(32,100)),ox=px+u+QM(cs,QL(5,10)),oz=pz+v+QM(cs,QL(5,10)),y=py+QL(605,10000);
              ctri(ox-r,y,oz-r,ox+r,y,oz-r,ox+r,y,oz+r,0);ctri(ox-r,y,oz-r,ox+r,y,oz+r,ox-r,y,oz+r,0);}}}}
      if(ph==1){const int p=QT((QD(KW.plT,QL(11,10))))?pb:pa;const q32 a=QD(qmod(KW.plT,QL(11,10)),QL(11,10)),sx=KPLX-QL(12,100)+QM(QL(24,100),a),sz=KPLZ[p]+QM(QL(1,10),qsin(KW.plT*17));
        kCylP(sx-QL(25,100),KF+QL(12,10),sz,sx,KF+QL(965,1000),sz,QL(8,1000),0,STL,0);}
      /* height gauge: base, column, arm, dial */
      const q32 gz=ph==2?-QL(3775,100)+QM(QL(15,10),clampd(QD(KW.plT,QL(24,10)),0,QI(1))):-QL(363,10),gx=QL(5775,100),dial=ph==2?QM(QM(qsin(KW.plT*9),KW.plErr[QT(clampd(QD((gz+QL(378,10)),QL(55,100)),0,QI(2)))]),QL(2,100)):0;
      kBoxD(gx-QL(6,100),KF+QL(9,10),gz-QL(8,100),gx+QL(6,100),KF+QL(93,100),gz+QL(8,100),STL);kCylP(gx,KF+QL(93,100),gz,gx,KF+QL(125,100),gz,QL(12,1000),0,STL,0);
      kBoxD(gx-QL(5,10),KF+QL(103,100),gz-QL(12,1000),gx,KF+QL(105,100),gz+QL(12,1000),STL);kCylP(gx-QL(5,10),KF+QL(104,100),gz-QL(2,100),gx-QL(5,10),KF+QL(104,100),gz+QL(2,100),QL(3,100),0,ALU,0);
      kCylP(gx-QL(5,10),KF+QL(104,100),gz+QL(21,1000),gx-QL(5,10)+QM(qsin(dial),QL(25,1000)),KF+QL(104,100)+QM(qcos(dial),QL(25,1000)),gz+QL(21,1000),QL(15,10000),0,BLK,1);
      kCylP(gx-QL(5,10),KF+QL(101,100),gz,gx-QL(5,10),KF+QL(97,100),gz,QL(3,1000),0,STL,0);
      {const q32 o[3]={QL(5745,100),KF+QL(9,10),-QL(362,10)},u[3]={QI(1),0,0},n[3]={0,QI(1),0};ruleBuild();ruleDraw(ruleFrame(o,u,n),hyp3(QL(5748,100)-CX,KF+QL(9,10)-CY,-QL(3625,100)-CZ),0);}}
    /* lathe: chuck and jaws, the bar (turned and not yet turned), the carriage and the tool, chips */
    if(hyp2(CX-QI(60),CZ+QI(22))<QI(16)){
      const q32 a=KW.lph,cz=-QL(194,10),ez=-QL(2008,100),tz=KW.lrun?KW.lz:ez-QL(6,100);
      kCylP(KLX,KLY,cz,KLX,KLY,cz-QL(8,100),QL(9,100),a,STL,0);
      for(int j=0;j<3;j++){const q32 ja=a+j*TAU/3,r=KW.lr0+QL(2,100);kCylP(KLX+QM(qsin(ja),r),KLY+QM(qcos(ja),r),cz-QL(8,100),KLX+QM(qsin(ja),r),KLY+QM(qcos(ja),r),cz-QL(11,100),QL(14,1000),ja,STL,0);}
      RT_MID=KM_STEEL;
      if(KW.lrun&&tz>ez){kCylP(KLX,KLY,cz-QL(8,100),KLX,KLY,tz,KW.lr0,a,STL,0);kCylP(KLX,KLY,tz,KLX,KLY,ez,KW.lr,a,STL,0);}
      else kCylP(KLX,KLY,cz-QL(8,100),KLX,KLY,ez,KW.lr0,a,STL,0);
      RT_MID=0;
      const q32 cr=KW.lrun?KW.lr:KW.lr0+QL(1,100);
      kBoxD(QL(5965,100),KF+QI(1),tz-QL(16,100),QL(6035,100),KF+QL(108,100),tz+QL(16,100),PNT);kBoxD(QL(5955,100),KF+QL(82,100),tz-QL(2,10),QL(5965,100),KF+QL(106,100),tz+QL(2,10),PNT);
      kBoxD(QL(597,10),KF+QL(108,100),tz-QL(8,100),QL(5995,100)-cr,KF+QL(115,100),tz+QL(8,100),PNT);kBoxD(QL(5986,100)-cr,KF+QL(115,100),tz-QL(4,100),QL(5994,100)-cr,KF+QL(124,100),tz+QL(4,100),BLK);
      kBoxD(QL(5992,100)-cr,KLY-QL(6,1000),tz-QL(6,1000),KLX-cr+QL(1,1000),KLY+QL(6,1000),tz+QL(6,1000),STL);
      kCylP(QL(5955,100),KF+QL(95,100),tz+QL(1,10),QL(595,10),KF+QL(95,100),tz+QL(1,10),QL(6,100),QM(a,QL(1,10)),STL,0);
      if(KW.lrun){cMat(TX_FLAT,QI(120),QI(90),QI(70),QI(1),0,1);for(int c=0;c<10;c++){const q32 ph=qmod(QM(t,QL(23,10))+c*QL(37,100),QI(1)),x=KLX-cr-QL(2,100)-QM(ph,QL(6,100)),y=KLY-QM(ph,QL(35,100))-QM(QL(2,100),qsin(QI(c)+t*9)),z=tz+QM(QL(2,100),qsin(c*QL(21,10)+t*7));kDot(x,y,z,QL(6,1000));}}
      /* the vises: moving jaw, screw and handle */
      for(int v=0;v<2;v++){const q32 z=v?-QI(21):-QL(245,10),o=KW.vise[v],jx=QL(5413,100)+o;
        kBoxD(jx,KF+QL(92,100),z-QL(1,10),jx+QL(1,10),KF+QL(106,100),z+QL(1,10),BLU);kBoxD(jx,KF+QL(98,100),z-QL(1,10),jx+QL(1,100),KF+QL(106,100),z+QL(1,10),STL);
        kCylP(QL(541,10),KF+QL(96,100),z,jx+QL(25,100),KF+QL(96,100),z,QL(1,100),0,STL,0);const q32 ha=o*40;kCylP(jx+QL(24,100),KF+QL(96,100)-QM(qsin(ha),QL(13,100)),z-QM(qcos(ha),QL(13,100)),jx+QL(24,100),KF+QL(96,100)+QM(qsin(ha),QL(13,100)),z+QM(qcos(ha),QL(13,100)),QL(6,1000),0,STL,0);}}
    /* the Bridgeport: table, vise, the block and its slot, the spindle, chips */
    if(hyp2(CX-QL(588,10),CZ+QI(5))<QI(16)){
      const q32 tz=KMZ+KW.mz,ty=KF+QL(104,100);
      kBoxD(QL(5875,100),ty,tz-QL(535,1000),QL(5898,100),ty+QL(7,100),tz+QL(535,1000),PNT);
      for(int k=0;k<3;k++)kBoxD(QL(5879,100)+k*QL(7,100),ty+QL(7,100),tz-QL(535,1000),QL(588,10)+k*QL(7,100),ty+QL(71,1000),tz+QL(535,1000),BLK);
      for(int s=-1;s<=1;s+=2){kCylP(QL(58865,1000),ty+QL(35,1000),tz+s*QL(535,1000),QL(58865,1000),ty+QL(35,1000),tz+s*QL(62,100),QL(8,1000),0,STL,0);kCylP(QL(58865,1000),ty+QL(35,1000),tz+s*QL(62,100),QL(58865,1000),ty+QL(35,1000),tz+s*QL(64,100),QL(6,100),KW.mz*30,STL,0);}
      kBoxD(QL(5877,100),ty+QL(7,100),tz-QL(12,100),QL(5896,100),ty+QL(12,100),tz+QL(12,100),BLU);kBoxD(QL(5877,100),ty+QL(12,100),tz-QL(12,100),QL(5896,100),ty+QL(17,100),tz-QL(9,100),BLU);kBoxD(QL(5877,100),ty+QL(12,100),tz+QL(9,100),QL(5896,100),ty+QL(17,100),tz+QL(12,100),BLU);
      const q32 bt=ty+QL(17,100),bz0=tz-QL(75,1000),bz1=tz+QL(75,1000),wv=QL(635,100000),top=bt+QL(3,100),d1=KW.mdep,d0=qmax(0,KW.mdep-QL(2,1000)),cutz=KW.mrun?qmin(bz1,qmax(bz0,KMZ+0)):bz1;
      RT_MID=KM_STEEL;kBoxD(KMX-QL(4,100),ty+QL(12,100),bz0,KMX-wv,top,bz1,ALU);kBoxD(KMX+wv,ty+QL(12,100),bz0,KMX+QL(4,100),top,bz1,ALU);
      (void)cutz;{const q32 cz=KMZ;const int feed=KW.mrun&&qmod(KW.millT,QI(9))<QI(6);
        if(feed&&cz>bz0&&cz<bz1){kBoxD(KMX-wv,ty+QL(12,100),bz0,KMX+wv,top-d0,cz,ALU);kBoxD(KMX-wv,ty+QL(12,100),cz,KMX+wv,top-d1,bz1,ALU);}
        else kBoxD(KMX-wv,ty+QL(12,100),bz0,KMX+wv,top-(feed&&cz>=bz1?d0:d1),bz1,ALU);}
      RT_MID=0;
      const q32 sa=KW.mrun?t*40:0,bot=top-KW.mdep+(KW.mrun?0:QL(2,100));
      kCylP(KMX,KF+QL(133,100),KMZ,KMX,bot,KMZ,wv,sa,STL,0);kBoxD(KMX-QL(1,1000),bot,KMZ-wv,KMX+QL(1,1000),KF+QL(13,10),KMZ+wv,BLK);
      if(KW.mrun&&KW.mz>-QL(75,1000)&&KW.mz<QL(75,1000)){cMat(TX_FLAT,QI(200),QI(204),QI(210),QI(1),0,1);for(int c=0;c<8;c++){const q32 a=t*13+c*QL(8,10),r=QL(2,100)+QM(QL(4,100),qmod(t*3+c*QL(31,100),QI(1)));kDot(KMX+QM(qsin(a),r),top+QL(1,100)+QM(QL(2,100),qmod(c*QL(7,10)+t*5,QI(1))),KMZ+QM(qcos(a),r),QL(4,1000));}}
      /* the Stirling engine's flywheel and its candle */
      const q32 sa2=QM(t,KW.stir)*3;kGearD(QL(5402,100),KF+QI(1),-QL(655,100),2,QL(7,100),QL(6,1000),sa2,BRS);kCylP(QL(5402,100),KF+QI(1),-QL(655,100),QL(5402,100)+QM(QL(3,100),qsin(sa2)),KF+QI(1)+QM(QL(3,100),qcos(sa2)),-QL(64,10),QL(3,1000),0,STL,0);
      kCylP(QL(5402,100),KF+QL(86,100),-QL(69,10),QL(5402,100),KF+QL(92,100),-QL(69,10),QL(12,1000),0,SKIN,0);static const q32 FL[3]={QI(1),QL(75,100),QL(3,10)};drawMeshO(&M_ICO,mC(2,mT(QL(5402,100),KF+QL(935,1000),-QL(69,10)),mS(QL(6,1000),QL(14,1000),QL(6,1000))),DO(.lit=1,.tint=FL));}
  }
  if(west){
    setWire(QI(200),QI(200),QI(255));
    /* the turntable, spinning when a record is on */
    if(hyp2(CX+QL(575,10),CZ+QI(52))<QI(14)){const q32 a=KA.rec?QM(t,QL(349,100)):0;kCylP(-QL(575,10),KF+QL(8,10),-QL(5205,100),-QL(575,10),KF+QL(812,1000),-QL(5205,100),QL(15,100),a,BLK,0);kCylP(-QL(575,10),KF+QL(812,1000),-QL(5205,100),-QL(575,10),KF+QL(815,1000),-QL(5205,100),QL(145,1000),a,VNL,0);
      kCylP(-QL(575,10),KF+QL(815,1000),-QL(5205,100),-QL(575,10),KF+QL(817,1000),-QL(5205,100),QL(45,1000),a,KA.side?CU:BRS,0);kCylP(-QL(575,10)+QM(QL(3,100),qsin(a)),KF+QL(818,1000),-QL(5205,100)+QM(QL(3,100),qcos(a)),-QL(575,10)+QM(QL(3,100),qsin(a)),KF+QL(819,1000),-QL(5205,100)+QM(QL(3,100),qcos(a)),QL(6,1000),0,BLK,0);
      const q32 ta=KA.rec?QL(45,100):QL(1,10);kCylP(-QL(5732,100),KF+QL(83,100),-QL(519,10),-QL(5732,100)-QM(qsin(ta),QL(2,10)),KF+QL(83,100),-QL(519,10)-QM(qcos(ta),QL(2,10)),QL(4,1000),0,STL,0);}
    /* the modular's lights on the beat, and Richard */
    if(hyp2(CX-KRX,CZ-KRZ)<QI(22)){const q32 v=KA.vis;const long st=QT(qfloor(v));const q32 fr=v-qfloor(v);
      for(int i=0;i<nKLed;i++){const q32*l=kLed[i];const int k=QT(l[3]);const int on=k==0?(st+i)%4==0:k==1?KA.gate[(st+i)%16]:k==2?QT((hash2((int)st,i,2401)*3))==0:((st/4+i)&1);
        if(!on&&fr>QL(5,10))continue;
        const q32 b=on?QI(1)-QM(fr,QL(7,10)):QL(25,100);static const q32 LC[4][3]={{QI(255),QI(60),QI(40)},{QI(80),QI(255),QI(90)},{QI(255),QI(190),QI(40)},{QI(80),QI(160),QI(255)}};
        cMat(TX_FLAT,QM(LC[k][0],b),QM(LC[k][1],b),QM(LC[k][2],b),QI(1),0,1);RT_SELF=1;kDot(l[0],l[1],l[2],QL(9,1000));RT_SELF=0;}
      /* Richard D James at the modular: low-poly, swaying on the beat, reaching for the knobs */
      const q32 beat=v/4,bp=beat-qfloor(beat),sway=QM(QL(5,100),qsin(QM(beat,M_PI))),nod=QM(QL(12,100),qpow(qsin(QM(bp,M_PI)),QI(2))),reach=QL(115,100)+QM(QL(28,100),qsin(QM(t,QL(13,10))))+QM(QL(1,10),qsin(QM(t,QL(31,10)))),reach2=QL(5,10)+QM(QL(35,100),qsin(QM(t,QL(9,10))+QI(1)));
      const M34 R=mC(2,mT(KRX,KF,KRZ),mRY(-M_PI/2));
      for(int s=-1;s<=1;s+=2){part3(R,s*QL(1,10),QL(45,100),0,QL(14,100),QL(9,10),QL(16,100),TX_FLAT,TROU);part3(R,s*QL(1,10),QL(4,100),QL(5,100),QL(12,100),QL(8,100),QL(28,100),TX_FLAT,BLK);}
      const M34 B=mMul(R,mC(2,mT(0,QL(9,10),0),mRZ(sway)));part3(B,0,QL(32,100),0,QL(44,100),QL(66,100),QL(26,100),TX_FLAT,HOOD);
      for(int s=-1;s<=1;s+=2){const M34 A=mMul(B,mC(2,mT(s*QL(27,100),QL(58,100),0),mRX(-(s>0?reach:reach2))));part3(A,0,-QL(28,100),0,QL(12,100),QL(56,100),QL(13,100),TX_FLAT,HOOD);part3(A,0,-QL(6,10),0,QL(9,100),QL(1,10),QL(1,10),TX_FLAT,SKIN);}
      const M34 Hd=mMul(B,mC(2,mT(0,QL(7,10),0),mRX(nod)));part3(Hd,0,QL(13,100),0,QL(22,100),QL(26,100),QL(24,100),TX_FLAT,SKIN);part3(Hd,0,QL(27,100),-QL(2,100),QL(24,100),QL(6,100),QL(25,100),TX_FLAT,HAIR);
      part3(Hd,0,QL(18,100),-QL(12,100),QL(23,100),QL(14,100),QL(4,100),TX_FLAT,HAIR);part3(Hd,0,QL(4,100),QL(115,1000),QL(16,100),QL(7,100),QL(2,100),TX_FLAT,HAIR);}
    /* the tape room: reels, the drum machine's running light, the scope */
    if(hyp2(CX+QI(58),CZ+QI(7))<QI(16)){const q32 rs=QM(t,(QL(22,10)+QM(QM(KW.warp,QL(15,10)),qsin(t*4))));
      for(int k=0;k<2;k++){const q32 z=k?-QL(1215,100):-QL(1265,100);kCylP(-QL(611,10),KF+QL(138,100),z,-QL(6108,100),KF+QL(138,100),z,QL(13,100),QM(rs,(k?QL(13,10):QI(1))),ALU,0);kCylP(-QL(6108,100),KF+QL(138,100),z,-QL(6107,100),KF+QL(138,100),z,QL(8,100),0,CU,0);
        for(int sp=0;sp<3;sp++){const q32 a=QM(rs,(k?QL(13,10):QI(1)))+sp*TAU/3;kBoxD(-QL(61075,1000),KF+QL(138,100)+QM(qcos(a),QL(6,100))-QL(6,1000),z+QM(qsin(a),QL(6,100))-QL(6,1000),-QL(6106,100),KF+QL(138,100)+QM(qcos(a),QL(6,100))+QL(6,1000),z+QM(qsin(a),QL(6,100))+QL(6,1000),BLK);}}
      const int st=(int)(QT(qfloor(KA.vis))%16);for(int k=0;k<16;k++){static const q32 LO[3]={QL(3,10),QL(3,10),QL(32,100)},HI[3]={QI(1),QL(35,100),QL(2,10)},AC_[3]={QI(1),QL(75,100),QL(3,10)};
        const q32 x=-QL(5937,100)+k*QL(47,1000);if(k==st)drawMeshO(&M_UNIT,mC(2,mT(x+QL(12,1000),KF+QL(866,1000),-QL(315,100)),mS(QL(25,1000),QL(12,1000),QL(4,100))),DO(.lit=1,.tint=HI));
        else drawMeshO(&M_UNIT,mC(2,mT(x+QL(12,1000),KF+QL(864,1000),-QL(315,100)),mS(QL(25,1000),QL(8,1000),QL(4,100))),DO(.tint=KA.gate[k]?AC_:LO));}
      cMat(TX_FLAT,QI(80),QI(255),QI(120),QI(1),2,1);RT_SELF=1;const q32 ph=KA.vis;
      for(int i=0;i<30;i++){const q32 u0=QD(QI(i),QI(30)),u1=QD(QI((i+1)),QI(30));
        #define SCW(u) (QM(QM(QL(5,10),(QM(qmod(QM((u),QI(3))+ph,QI(1)),QI(2))-QI(1))),qexp(QM(-qmod(QM((u),QI(3))+ph,QI(1)),QL(15,10))))+QM(QL(15,100),qsin(QM(((u)+ph),QI(37)))))
        const q32 x0=-QI(57)+QM(u0,QL(25,100)),x1=-QI(57)+QM(u1,QL(25,100)),y0=KF+QL(965,1000)+QM(SCW(u0),QL(6,100)),y1=KF+QL(965,1000)+QM(SCW(u1),QL(6,100)),z=-QL(3515,1000);
        #undef SCW
        ctri(x0,y0-QL(2,1000),z,x1,y1-QL(2,1000),z,x1,y1+QL(2,1000),z,0);ctri(x0,y0-QL(2,1000),z,x1,y1+QL(2,1000),z,x0,y0+QL(2,1000),z,0);}
      RT_SELF=0;}
  }
}
static void kWhereAt(q32 x,q32 y,q32 z,char*o,size_t n){
  const int inKeep=(qabs(x)<KB+QL(8,10)&&qabs(z)<KB+QL(8,10))||hyp2(qabs(x)-KB,qabs(z)-KB)<KTR;
  if(inKeep&&y<-QL(5,10)){snprintf(o,n,"THE MOAT");return;}
  if(inKeep){
    if(y>QL(304,10)){snprintf(o,n,"THE LANTERN");return;}
    if(y>QL(204,10)){snprintf(o,n,hyp2(x,z)<QL(56,10)?"THE LANTERN":"THE ROOF TERRACES");return;}
    const int f=y<QI(6)?0:y<QI(13)?1:2;static const char*FL[3]={"GROUND FLOOR","FIRST FLOOR","SECOND FLOOR"};
    if(hyp2(x,z)<QL(52,10)){snprintf(o,n,"THE DOUBLE STAIRCASE \xc2\xb7 %s",FL[f]);return;}
    const char*r;
    if(hyp2(qabs(x)-KB,qabs(z)-KB)<KTR-QL(5,10))r="TOWER ROOM";
    else if(qabs(x)<QI(5))r=z>0?(f==0?"ENTRANCE HALL":"NORTH HALL"):(f==0?"GUARD HALL":"SOUTH HALL");
    else if(qabs(z)<QI(5))r=x>0?(f==0?"TROPHY HALL":f==1?"THE FLYING LIBRARY":"THE ARMILLARY"):(f==0?"BANQUET HALL":"WEST HALL");
    else r=f==1?"ROYAL APARTMENT":"APARTMENT";
    snprintf(o,n,"%s \xc2\xb7 %s%s",FL[f],r,f==2&&(qabs(x)<QI(5)||qabs(z)<QI(5))?" \xc2\xb7 COFFERED VAULT":"");return;}
  if(kFoot(x,z)){
    if(hyp2(x+QI(62),z-QI(13))<QI(9)){snprintf(o,n,"THE CHAPEL");return;}
    if(hyp2(x-QI(62),z-QI(13))<QI(9)){snprintf(o,n,"THE KING'S CABINET");return;}
    if(z>QL(55,10)){snprintf(o,n,x>0?"FRANCIS I WING":"WEST WING");return;}
    if(qabs(x)>QL(533,10)&&z<QL(22,10)&&y>GUF-QL(6,10)){const char*r;  /* the side galleries' upper floors */
      if(x>0)r=z<QI(-46)?"THE MUSEUM OF MARVELS":z<QI(-28)?"THE METROLOGY ROOM":z<QI(-12)?"THE LATHE ROOM":"THE MILL ROOM";
      else r=z<QI(-44)?"THE RECORD ROOM":z<QI(-16)?"THE MODULAR STUDIO":"THE TAPE ROOM";
      snprintf(o,n,"%s \xc2\xb7 %s",x>0?"EAST GALLERY":"WEST GALLERY",r);return;}
    if(qabs(x)>QL(533,10)&&z<-QL(596,10)&&y>QL(4,10)){snprintf(o,n,"THE GALLERY STAIRS");return;}
    if(qabs(x)>QL(525,10)||z<-QL(615,10)){snprintf(o,n,qabs(x)<QL(65,10)&&z<QI(-59)?"PORTE ROYALE":"THE GALLERIES");return;}
    snprintf(o,n,x>QI(23)&&x<QI(37)&&z>QI(-53)&&z<QI(-39)?"COURTYARD \xc2\xb7 THE CHESS GAME":"THE COURTYARD");return;}
  if(kMoat(x,z)){snprintf(o,n,y>-QL(4,10)?"BRIDGE OVER THE MOAT":"THE MOAT");return;}
  if(hyp2(x,z-KGZ)<QI(9)){snprintf(o,n,"THE SLIPGATE");return;}
  if(z>QI(40)&&z<QI(86)&&qabs(x)<QI(72)){snprintf(o,n,"THE PARTERRES");return;}
  if(qabs(z-QI(96))<QI(10)){snprintf(o,n,"THE COSSON");return;}
  if(z<QI(-92)&&qabs(x)<QI(14)){snprintf(o,n,"THE AVENUE");return;}
  snprintf(o,n,hyp2(x,z)>QI(170)?"THE FOREST OF CHAMBORD":"THE PARK");
}
/* the dacha end: pick a free spot just outside one of the plots, set the stone ring there */
static void sgSetup(void){
  if(sgBuilt||!nPlots)return;sgBuilt=1;kCols();
  for(int pi=0;pi<nPlots&&sgPlot<0;pi++){const Plot*p=&plots[pi];plotFrame(pi);
    const q32 cand[3][2]={{0,p->hz+QL(36,10)},{-p->hx-QL(36,10),0},{p->hx+QL(36,10),0}};
    for(int c=0;c<3&&sgPlot<0;c++){q32 wx,wz;lw(cand[c][0],cand[c][1],&wx,&wz);int ok=1;q32 lo=QHUGE,hi=-QHUGE;
      for(q32 dz=QI(-3);dz<=QI(3)&&ok;dz+=QI(1))for(q32 dx=QI(-3);dx<=QI(3)&&ok;dx+=QI(1)){const q32 px=wx+dx,pz=wz+dz;const int ce=cellAt(px,pz);
        if(ce<0||ctype[ce]==T_TRENCH||ctype[ce]==T_ROAD||ctype[ce]==T_FOREST){ok=0;break;}
        const IList*l=colsNear(px,pz);for(int i=0;i<l->n;i++)if(insideCol(&cols[l->v[i]],px,pz,QL(6,10))){ok=0;break;}
        if(waterLevelAt(px,pz)>terrainH(px,pz)-QL(4,10))ok=0;const q32 h=terrainH(px,pz);lo=mind(lo,h);hi=maxd(hi,h);}
      if(!ok||hi-lo>QL(12,10))continue;
      const q32 dx=wx-p->x,dz=wz-p->z;sgPlot=pi;sgX=wx;sgZ=wz;sgY=terrainH(wx,wz);
      sgYaw=qatan2(dx,dz);}}
  if(sgPlot<0){sgPlot=0;plotFrame(0);lw(0,plots[0].hz+QL(36,10),&sgX,&sgZ);sgY=terrainH(sgX,sgZ);sgYaw=plots[0].yaw;}
  MB mb;mbInit(&mb,QI(32));kGateRing(&mb,sgX,sgY,sgZ,sgYaw,CL(QL(62,100),QL(58,100),QL(7,10)),KM_CARVE);addStaticTo(&mb,I3,&PSTv,&nPST,&capPST);rtStaticsBuilt=-1;
}
static void chBuild(void){
  if(chBuilt)return;chBuilt=1;kCols();
  kHelices();for(int f=0;f<3;f++)kKeepFloor(f);kKeepRoof();kOuter();kGround();kGrounds();
  chDynInit();kGalInit();acidGen(20261216u);
}
static void chBuildBVH(void){bvClear(&bvK);rtStaticList(&bvK,KSTv,nKST);bvBuild(&bvK);}
static void sndGate(void){for(int i=0;i<5;i++)sndTone(i*QL(7,100),QL(5,10),OSC_SINE,440*qpow(QL(1335,1000),QI(i)),QM(440*qpow(QL(1335,1000),QI(i)),QL(101,100)),QL(45,1000),0,1);sndNoise(0,QL(8,10),FT_BP,QI(1800),QL(7,10),QL(5,100),0,0);}
static void chEnter(void){
  chBuild();
  for(int i=0;i<nDrones;i++)if(drones[i].voice>=0)stopVoice(drones[i].voice);
  nDrones=0;nMunis=0;nParts=0;
  if(pRide>=0)critDismount();pSit=0;PL.crouch=0;
  inCh=1;rtHistOK=0;setFar(QI(240),QI(70));
  PL.x=0;PL.z=KGZ+QL(35,10);PL.y=0;PL.ecam=PL.y+QL(162,100);PL.yaw=0;PL.pitch=QL(6,100);PL.vx=PL.vz=PL.vy=0;PL.grounded=1;PL.surface=0;PL.inTrench=PL.underRoof=PL.hidden=0;PL.mantleOn=0;
  chPrevD=PL.z-KGZ;chGateCD=QL(12,10);chFlash=QI(1);chT=0;flashT=0;
  sndGate();toast("THROUGH THE SLIPGATE",0xffc8a0ff,QL(26,10));
}
static void chLeave(void){
  inCh=0;rtHistOK=0;setFar(QI(82),QI(26));
  const q32 fx=qsin(sgYaw),fz=qcos(sgYaw);PL.x=sgX+QM(fx,QL(26,10));PL.z=sgZ+QM(fz,QL(26,10));PL.yaw=sgYaw;PL.pitch=0;PL.vx=PL.vz=PL.vy=0;PL.grounded=1;PL.mantleOn=0;
  PL.y=groundAt(PL.x,PL.z,terrainH(PL.x,PL.z)+QL(5,10));PL.ecam=PL.y+QL(162,100);
  chPrevDH=QL(26,10);chGateCD=QL(12,10);chFlash=QI(1);
  sndGate();{char b[96];snprintf(b,sizeof b,"BACK AT %s",plots[sgPlot].n);toast(b,0xffc8a0ff,QL(26,10));}
}
/* the dacha side: walk through the ring */
static void sgUpdate(q32 dt){
  if(sgPlot<0)return;chGateCD-=dt;chFlash=maxd(0,chFlash-QM(dt,QL(15,10)));
  const q32 dx=PL.x-sgX,dz=PL.z-sgZ,d=QM(dx,qsin(sgYaw))+QM(dz,qcos(sgYaw)),l=QM(dx,qcos(sgYaw))-QM(dz,qsin(sgYaw));
  if(chGateCD<=0&&QM(chPrevDH,d)<=0&&qabs(l)<QL(14,10)&&PL.y<sgY+QL(26,10)&&!bRace&&PL.alive)chEnter();
  else chPrevDH=d;
}
static void chUse(void){
  if(chWorld){trUse();return;}
  /* armour, books, chess, fountain, salamanders, bunnies, the gate */
  int bi=-1;q32 bd=QL(28,10);for(int i=0;i<nKarm;i++){const KArm*a=&karm[i];if(qabs(a->y-PL.y)>QI(2))continue;const q32 d=hyp2(a->x-PL.x,a->z-PL.z);if(d<bd){bd=d;bi=i;}}
  if(bi>=0){KArm*a=&karm[bi];a->bow=QL(9,10);a->line=(a->line+1+(int)QT((frand()*3)))%NKL;snprintf(chSay,sizeof chSay,"%s",KLINES[a->line]);chSayT=QL(45,10);chSayI=bi;
    sndNoise(0,QL(18,100),FT_BP,QI(2600),QI(3),QL(8,100),0,0);sndNoise(QL(12,100),QL(14,100),FT_BP,QI(3400),QI(3),QL(6,100),0,0);return;}
  if(qabs(PL.y-KFY[1])<QI(2)&&hyp2(PL.x-QL(96,10),PL.z)<QL(55,10)){snprintf(chSay,sizeof chSay,"%s",KFACTS[kFact%NKF]);kFact++;chSayT=QI(6);chSayI=-2;
    for(int i=0;i<4;i++)sndNoise(i*QL(5,100),QL(6,100),FT_HP,QI(3000),QL(7,10),QL(5,100),0,0);return;}
  if(qabs(PL.y-KFY[2])<QI(2)&&hyp2(PL.x-QL(96,10),PL.z)<QI(5)){snprintf(chSay,sizeof chSay,"The rings turn by themselves. The little planets hum when you lean close.");chSayT=QI(4);chSayI=-2;
    for(int i=0;i<3;i++)sndTone(i*QL(15,100),QL(6,10),OSC_SINE,523*qpow(QL(15,10),QI(i)),523*qpow(QL(15,10),QI(i)),QL(4,100),0,1);return;}
  if(PL.x>QI(22)&&PL.x<QI(38)&&PL.z>QI(-54)&&PL.z<QI(-38)&&PL.y<QL(15,10)){kChessT=0;snprintf(chSay,sizeof chSay,"The pieces ignore you and play on. Black is winning.");chSayT=QL(35,10);chSayI=-2;return;}
  if(hyp2(PL.x,PL.z-QI(62))<QI(7)){score+=QI(5);snprintf(chSay,sizeof chSay,"You toss a coin into the fountain. It falls upward. +5");chSayT=QI(3);chSayI=-2;sndTone(0,QL(4,10),OSC_SINE,QI(1800),QI(2400),QL(4,100),0,0);return;}
  for(int k=0;k<6;k++)if(hyp2(PL.x-kBunny[k][0],PL.z-kBunny[k][1])<QI(3)){kBunny[k][2]=0;snprintf(chSay,sizeof chSay,"The topiary rabbit hops. Leaves everywhere.");chSayT=QL(25,10);chSayI=-2;return;}
  if(hyp2(PL.x,PL.z-KGZ)<QI(5)){snprintf(chSay,sizeof chSay,"Walk through the ring to go back to the dacha.");chSayT=QI(3);chSayI=-2;return;}
  if(kItUse())return;
  for(int i=0;i<10;i++){const KSal*q=&KSALS[i];if(PL.y<GUF-QI(1)&&qabs(QM(q->nx,(PL.x-q->px))+QM(q->nz,(PL.z-q->pz)))<QI(3)&&hyp2(PL.x-q->px,PL.z-q->pz)<q->range+QI(3)){
    snprintf(chSay,sizeof chSay,"\"Nutrisco et extinguo.\" The salamander winks.");chSayT=QI(3);chSayI=-2;sndNoise(0,QL(4,10),FT_LP,QI(600),QL(7,10),QL(1,10),0,0);return;}}
}
static void chUpdate(q32 dt){
  if(chWorld){trUpdate(dt);return;}
  chT+=dt;chGateCD-=dt;chFlash=maxd(0,chFlash-QM(dt,QL(15,10)));chSayT=maxd(0,chSayT-dt);
  /* the gate home */
  {const q32 d=PL.z-KGZ;if(chGateCD<=0&&QM(chPrevD,d)<=0&&qabs(PL.x)<QL(14,10)&&PL.y<QL(26,10)){chLeave();return;}chPrevD=d;}
  /* armour: patrol, turn their heads to you, straighten up after a bow */
  for(int i=0;i<nKarm;i++){KArm*a=&karm[i];a->bow=maxd(0,a->bow-QM(dt,QL(8,10)));
    if(a->patrol){a->t+=dt;const q32 u=QL(5,10)-QM(QL(5,10),qcos(QM(a->t,QL(25,100)))),nx=lerp(a->x0,a->x1,u),nz=lerp(a->z0,a->z1,u);if(hyp2(nx-a->x,nz-a->z)>QL(1,10000))a->yaw=qatan2(nx-a->x,nz-a->z);a->x=nx;a->z=nz;
      a->clank-=dt;if(a->clank<=0){a->clank=QL(5,10);const q32 dd=hyp2(a->x-PL.x,a->z-PL.z);if(dd<QI(14)&&qabs(a->y-PL.y)<QI(3))sndNoise(0,QL(6,100),FT_BP,QI(2200)+frand()*600,QI(4),QM(QL(5,100),(QI(1)-dd/14)),QM(clampd(qsin(qatan2(a->x-PL.x,a->z-PL.z)-PL.yaw),QI(-1),QI(1)),QL(7,10)),0);}}
    const q32 dx=PL.x-a->x,dz=PL.z-a->z,d=hyp2(dx,dz);q32 want=0;if(d<QI(9)&&qabs(PL.y-a->y)<QI(3))want=clampd(wrapA(qatan2(dx,dz)-a->yaw),-QL(12,10),QL(12,10));a->hy+=QM((want-a->hy),mind(QI(1),dt*3));
    if(d<QL(75,100)&&qabs(PL.y-a->y)<QL(15,10)){PL.x=a->x+QM(QD(dx,maxd(d,QL(1,1000))),QL(75,100));PL.z=a->z+QM(QD(dz,maxd(d,QL(1,1000))),QL(75,100));}}
  /* chess plays itself */
  for(int k=0;k<16;k++)kps[k].t=mind(QL(12,10),kps[k].t+dt);
  kChessT-=dt;if(kChessT<=0){kChessT=QL(26,10)+QM(frand(),QL(16,10));
    for(int tries=0;tries<20;tries++){KPiece*p=&kps[QT((frand()*16))];int di,dj;
      if(p->kind==2){static const int KN[8][2]={{1,2},{2,1},{-1,2},{-2,1},{1,-2},{2,-1},{-1,-2},{-2,-1}};const int q=QT((frand()*8));di=KN[q][0];dj=KN[q][1];}
      else{di=QT((frand()*3))-1;dj=(p->side?-1:1)*(QT((frand()*2)));if(!di&&!dj)continue;if(p->kind>=3&&frand()<QL(5,10)){di*=2;dj*=2;}}
      const int ni=p->i+di,nj=p->j+dj;if(ni<0||nj<0||ni>7||nj>7||kOcc(ni,nj))continue;
      p->pi=p->i;p->pj=p->j;p->i=ni;p->j=nj;p->t=0;if(hyp2(PL.x-QI(30),PL.z+QI(46))<QI(25))sndNoise(QL(95,100),QL(1,10),FT_BP,QI(700),QI(2),QL(8,100),0,0);break;}}
  /* topiary rabbits hop round their beds */
  for(int k=0;k<6;k++){q32*b=kBunny[k];const q32 was=b[2];b[2]+=QM(dt,QL(14,10));if(b[2]>QI(3)+k*QL(3,10)){b[2]=0;}
    if(was<QI(1)&&b[2]<QI(1)){const q32 a=k*QL(21,10)+QM(chT,QL(3,10));b[0]+=QM(QM(qsin(a),dt),QL(18,10));b[1]+=QM(QM(qcos(a),dt),QL(18,10));}
    b[0]=b[3]+clampd(b[0]-b[3],QI(-4),QI(4));b[1]=b[4]+clampd(b[1]-b[4],QI(-3),QI(3));}
  /* the white stag walks the park, fades near you and comes back */
  kStagA+=QM(dt,QL(14,10))/125;{const q32 x=qsin(kStagA)*125,z=QI(-26)+qcos(kStagA)*125,d=hyp2(x-PL.x,z-PL.z);kStagFade+=QM((QI((d<QI(10)?0:1))-kStagFade),mind(QI(1),QM(dt,QL(15,10))));}
  /* where you are; new places score */
  kWhereAt(PL.x,PL.y,PL.z,chWhere,sizeof chWhere);
  {uint32_t h=2166136261u;for(const char*p=chWhere;*p;p++)h=(h^(uint8_t)*p)*16777619u;int seen=0;for(int i=0;i<kSeenN;i++)if(kSeen[i]==h)seen=1;
    if(!seen&&kSeenN<64){kSeen[kSeenN++]=h;if(kSeenN>1){score+=QI(25);char b[120];snprintf(b,sizeof b,"%s \xc2\xb7 +25",chWhere);toast(b,0xffffd78a,QL(22,10));}chSeen=kSeenN;}}
  kGalUpdate(dt);
  /* the prompt */
  chPrompt[0]=0;
  {int near=0;for(int i=0;i<nKarm;i++)if(qabs(karm[i].y-PL.y)<QI(2)&&hyp2(karm[i].x-PL.x,karm[i].z-PL.z)<QL(28,10))near=1;
    if(near)snprintf(chPrompt,sizeof chPrompt,"*F* talk to the armour");
    else if(qabs(PL.y-KFY[1])<QI(2)&&hyp2(PL.x-QL(96,10),PL.z)<QL(55,10))snprintf(chPrompt,sizeof chPrompt,"*F* catch a flying book");
    else if(qabs(PL.y-KFY[2])<QI(2)&&hyp2(PL.x-QL(96,10),PL.z)<QI(5))snprintf(chPrompt,sizeof chPrompt,"*F* touch the armillary");
    else if(hyp2(PL.x,PL.z-QI(62))<QI(7))snprintf(chPrompt,sizeof chPrompt,"*F* toss a coin");
    else if(hyp2(PL.x,PL.z-KGZ)<QI(5))snprintf(chPrompt,sizeof chPrompt,"Walk through the ring to go home");
    else kItPrompt();}
  /* sounds: birds outside, a chime now and then */
  birdT-=dt;if(birdT<=0){birdT=rnd(QL(12,10),QI(4));if(PL.y<QI(1)||PL.y>QI(20)){if(!(qabs(PL.x)<KB&&qabs(PL.z)<KB&&PL.y<QI(20)))sndChirp(rnd(QI(-1),QI(1)));}}
  PL.hp=mind(QI(100),PL.hp+dt*2);
}
/* ---- drawing ---- */
static void kWaterTri(q32 ax,q32 ay,q32 az,q32 bx,q32 by,q32 bz,q32 cx,q32 cy,q32 cz,q32 dep){
  const q32 ux=bx-ax,uy=by-ay,uz=bz-az,vx=cx-ax,vy=cy-ay,vz=cz-az;q32 nx=QM(uy,vz)-QM(uz,vy),ny=QM(uz,vx)-QM(ux,vz),nzz=QM(ux,vy)-QM(uy,vx);q32 nl=hyp3(nx,ny,nzz);if(nl==0)nl=QI(1);nx=QD(nx,nl);ny=QD(ny,nl);nzz=QD(nzz,nl);if(ny<0){nx=-nx;ny=-ny;nzz=-nzz;}
  const q32 mx=(ax+bx+cx)/3,my=(ay+by+cy)/3,mz=(az+bz+cz)/3;q32 ex=mx-CX,ey=my-CY,ez=mz-CZ;q32 el=hyp3(ex,ey,ez);if(el==0)el=QI(1);ex=QD(ex,el);ey=QD(ey,el);ez=QD(ez,el);
  const q32 dn=QM(ex,nx)+QM(ey,ny)+QM(ez,nzz),dk=clampd(QD(dep,QL(12,10)),0,QI(1));
  if(MODE==RTM){MCR=lerp(QI(40),QI(18),dk);MCG=lerp(QI(110),QI(70),dk);MCB=lerp(QI(110),QI(86),dk);MA=QL(62,100)+QM(QL(2,10),dk);MBL=3;MTWO=1;}
  else{const q32 ry=ey-QM(2*dn,ny),sp=QM((ex-QM(2*dn,nx)),LX)+QM(ry,LY)+QM((ez-QM(2*dn,nzz)),LZ),fr=QL(1,10)+QM(QL(9,10),qpow(QI(1)+mind(0,dn),QI(4))),t=ry>0?qsqrt(mind(QI(1),QD(qasin(mind(QI(1),ry)),QL(125,100)))):0;
    q32 r=lerp(QI(44),QI(18),dk),g=lerp(QI(130),QI(74),dk),b=lerp(QI(126),QI(92),dk);r=lerp(r,lerp(LFOG[0],LZEN[0],t),fr);g=lerp(g,lerp(LFOG[1],LZEN[1],t),fr);b=lerp(b,lerp(LFOG[2],LZEN[2],t),fr);
    q32 a=QL(7,10)+QM(QL(2,10),dk);const q32 spec=sp>0?QM(qpow(sp,QI(10)),QL(5,10))+QM(qpow(sp,QI(60)),QL(14,10)):0;if(spec>QL(1,100)){r+=spec*255;g+=spec*250;b+=spec*230;a=maxd(a,mind(QI(1),spec));}
    if(MODE==M_VECTOR){setWire(QI(60),QI(150),QI(200));}
    MCR=r>QI(255)?QI(255):r;MCG=g>QI(255)?QI(255):g;MCB=b>QI(255)?QI(255):b;MA=a;MBL=3;MTWO=1;}
  camXf(ax,ay,az,0);camXf(bx,by,bz,5);camXf(cx,cy,cz,10);CV[3]=CV[4]=CV[8]=CV[9]=CV[13]=CV[14]=0;tri3(0);
}
static q32 kWave(q32 x,q32 z){return -QL(9,10)+QM(QL(3,100),qsin(QM(x,QL(9,10))+QM(lushT,QL(13,10))))+QM(QL(25,1000),qsin(QM(z,QL(11,10))-QM(lushT,QL(11,10))))+QM(QL(15,1000),qsin(QM((x+z),QL(23,10))+QM(lushT,QL(21,10))));}
static void kWaterRect(q32 x0,q32 z0,q32 x1,q32 z1,q32 cs,q32 dep){
  const q32 cx=(x0+x1)/2,cz=(z0+z1)/2,r=hyp2(x1-x0,z1-z0)/2;if(hyp2(cx-CX,cz-CZ)-r>FAR)return;
  for(q32 x=x0;x<x1-QL(1,100);x+=cs)for(q32 z=z0;z<z1-QL(1,100);z+=cs){const q32 xa=mind(x+cs,x1),za=mind(z+cs,z1);if(hyp2(x+cs/2-CX,z+cs/2-CZ)>FAR+cs)continue;
    const q32 h00=kWave(x,z),h10=kWave(xa,z),h11=kWave(xa,za),h01=kWave(x,za);
    kWaterTri(x,h00,z,xa,h10,z,xa,h11,za,dep);kWaterTri(x,h00,z,xa,h11,za,x,h01,za,dep);}
}
static void chRender(void){
  if(chWorld){trRender();return;}
  if(MODE==M_VECTOR){FR=FG=FB=0;}else if(LUSHY){FR=LFOG[0];FG=LFOG[1];FB=LFOG[2];}else{FR=FOGC[0];FG=FOGC[1];FB=FOGC[2];}
  triCount=0;
  if(LUSHY)lushInit();
  drawSky();memset(zb,0,sizeof(q32)*W*H);
  setWire(QI(230),QI(212),QI(160));drawStatics(KSTv,nKST);
  /* the enchanted things */
  const q32 t=chT;
  setWire(QI(255),QI(220),QI(140));
  for(int i=0;i<nKcand;i++){const q32*c=kcand[i];if(hyp3(c[0]-CX,c[1]-CY,c[2]-CZ)>QI(36))continue;const q32 y=c[1]+QM(QL(12,100),qsin(QM(t,QL(13,10))+c[3]));static const q32 WX[3]={QL(96,100),QL(94,100),QL(86,100)},FL[3]={QI(1),QL(8,10),QL(35,100)},GL[3]={QL(22,100),QL(13,100),QL(4,100)};
    part3(mT(c[0],y,c[2]),0,0,0,QL(6,100),QL(28,100),QL(6,100),TX_FLAT,WX);const q32 fk=QI(1)+QM(QL(15,100),qsin(t*17+c[3]*7));
    drawMeshO(&M_ICO,mC(2,mT(c[0],y+QL(2,10),c[2]),mS(QM(QL(35,1000),fk),QM(QL(75,1000),fk),QM(QL(35,1000),fk))),DO(.lit=1,.tint=FL));drawMeshO(&M_ICO,mC(2,mT(c[0],y+QL(2,10),c[2]),mS(QL(2,10),QL(2,10),QL(2,10))),DO(.lit=1,.blend=2,.tint=GL));}
  setWire(QI(200),QI(210),QI(230));for(int i=0;i<nKarm;i++)if(hyp2(karm[i].x-CX,karm[i].z-CZ)<QI(45))kDrawArmour(&karm[i]);
  setWire(QI(255),QI(140),QI(60));for(int i=0;i<10;i++)if(hyp2(KSALS[i].px-CX,KSALS[i].pz-CZ)<QI(80))kDrawSal(&KSALS[i],t);
  setWire(QI(240),QI(240),QI(240));if(hyp2(QI(30)-CX,QI(-46)-CZ)<QI(90))for(int k=0;k<16;k++)kDrawPiece(&kps[k]);
  setWire(QI(200),QI(160),QI(255));if(hyp2(QL(96,10)-CX,-CZ)<QI(30))kDrawBooks(t);
  setWire(QI(255),QI(210),QI(90));if(hyp2(QL(96,10)-CX,-CZ)<QI(30))kDrawArmillary(t);
  setWire(QI(230),QI(200),QI(150));kDrawOrnithopter(t);
  setWire(QI(160),QI(200),QI(255));if(kStagFade>QL(3,100)){lushFur(LC_FUR);kDrawStag(t);lushFur(0);}
  setWire(QI(255),QI(150),QI(80));kDrawKoi(t);
  setWire(QI(90),QI(200),QI(90));if(hyp2(-CX,QI(62)-CZ)<QI(120)){lushFur(LC_FUR);kDrawBunnies(t);lushFur(0);}
  kDrawGalleries(t);
  if(thirdPerson){setWire(QI(255),QI(120),QI(60));drawSoldier();}
  /* water: the moat, the Cosson, the fountain */
  kWaterRect(QI(-84),QI(15),QI(84),QI(40),QL(42,10),QL(8,10));kWaterRect(QI(-84),QI(-92),QI(84),QI(-70),QL(42,10),QL(8,10));kWaterRect(QI(-84),QI(-70),QI(-62),QI(15),QL(44,10),QL(8,10));kWaterRect(QI(62),QI(-70),QI(84),QI(15),QL(44,10),QL(8,10));
  kWaterRect(QI(-260),QI(89),QI(260),QI(103),QL(65,10),QL(14,10));
  {const q32 cx=0,cz=QI(62);for(int i=0;i<16;i++){const q32 a0=i*TAU/16,a1=(i+1)*TAU/16;kWaterTri(cx,QL(25,100),cz,cx+QM(qsin(a0),QL(46,10)),QL(25,100),cz+QM(qcos(a0),QL(46,10)),cx+QM(qsin(a1),QL(46,10)),QL(25,100),cz+QM(qcos(a1),QL(46,10)),QL(5,10));}}
  if(hyp2(-CX,QI(62)-CZ)<QI(120))kDrawFountain(t);
  if(hyp2(-CX,KGZ-CZ)<QI(90)){kDrawWisps(t);kGateSwirl(0,0,KGZ,0,t);}
  ruleAim();ruleDrawWorld();if(!thirdPerson&&PL.alive&&ruleOut)drawRuleVM();
  if(MODE==RTM)rtResolve();
  if(LUSHY){lushSplat();drawFlare();}
}
/* the dacha side, drawn with PEACE */
static void sgDraw(void){
  if(sgPlot<0||hyp2(sgX-CX,sgZ-CZ)>FAR+QI(5))return;
  kGateSwirl(sgX,sgY,sgZ,sgYaw,peaceT);
  for(int i=0;i<10;i++){const q32 a=QM(peaceT,QL(5,10))+i*QL(63,100),r=QL(26,10)+QM(QL(6,10),qsin(peaceT+QI(i))),y=sgY+QL(6,10)+QM(QL(18,10),(QL(5,10)+QM(QL(5,10),qsin(QM(peaceT,QL(12,10))+i*QL(19,10))))),f=QL(6,10)+QM(QL(4,10),qsin(peaceT*5+QI(i)));
    cMat(TX_FLAT,190*f,150*f,255*f,QI(1),2,1);kDot(sgX+QM(qsin(a),r),y,sgZ+QM(qcos(a),r),QL(6,100));}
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
#define TGZ (-QI(70))   /* the slipgate home, on the forest floor south of the Grandmother Tree */
#define TPX (-QI(20))   /* the Mirror Pond */
#define TPZ QI(95)
#define TPR QI(24)
#define TNS 56        /* root stair steps, 0.25 m each, up to the low ring */
static const q32 TLY[TNL]={QI(14),QI(52),QI(96),QI(148),QI(204),QI(262)};
static const char*const TLN[TNL]={"THE LOW RING","THE BRANCH RING","THE MARKET RING","THE CLOUD RING","THE SKY RING","THE CROWN RING"};
typedef struct{q32 x,z,r0;const char*n;int lv,style;q32 bark[3],leaf[3],wood[3],roof[3];}TTree;
static const TTree TT[TRN]={
  {0,0,QI(17),"THE GRANDMOTHER TREE",0x3f,0,{QI(150),QI(84),QI(60)},{QI(52),QI(124),QI(50)},{QI(178),QI(126),QI(80)},{QI(186),QI(74),QI(58)}},
  {QI(125),QI(55),QI(13),"THE LANTERN OAK",0x17,1,{QI(112),QI(88),QI(66)},{QI(214),QI(148),QI(44)},{QI(164),QI(116),QI(72)},{QI(132),QI(66),QI(128)}},
  {QI(-128),QI(48),QI(12),"THE MOSSBELL SPRUCE",0x1b,2,{QI(98),QI(88),QI(74)},{QI(40),QI(112),QI(104)},{QI(150),QI(122),QI(92)},{QI(72),QI(132),QI(92)}},
  {QI(70),QI(-112),QI(12),"THE HONEYCOMB ASH",0x0d,3,{QI(142),QI(130),QI(112)},{QI(132),QI(172),QI(62)},{QI(212),QI(164),QI(74)},{QI(232),QI(172),QI(44)}},
  {QI(-88),QI(-104),QI(12),"THE MUSHROOM TOWER",0x07,4,{QI(122),QI(98),QI(92)},{QI(124),QI(96),QI(156)},{QI(184),QI(154),QI(124)},{QI(204),QI(62),QI(62)}},
  {QI(18),QI(168),QI(13),"THE WHISTLING PINE",0x2d,0,{QI(122),QI(82),QI(58)},{QI(32),QI(94),QI(62)},{QI(170),QI(122),QI(82)},{QI(62),QI(92),QI(164)}},
  {QI(-205),QI(-55),QI(11),"THE STARGAZER CEDAR",0x29,1,{QI(132),QI(112),QI(102)},{QI(124),QI(154),QI(174)},{QI(152),QI(132),QI(122)},{QI(44),QI(54),QI(116)}},
  {QI(200),QI(-50),QI(11),"THE BLOSSOM ELM",0x13,2,{QI(102),QI(82),QI(72)},{QI(242),QI(164),QI(194)},{QI(192),QI(152),QI(122)},{QI(232),QI(124),QI(164)}},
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
static const q32 TIC[TNI][3]={{QL(8,10),QL(55,100),QL(3,10)},{QI(1),QL(6,10),QL(15,100)},{QL(35,100),QL(7,10),QL(35,100)},{QI(1),QL(8,10),QL(2,10)},{QL(9,10),QL(85,100),QL(75,100)},{QL(6,10),QL(45,100),QL(3,10)},{QL(3,10),QL(4,10),QL(9,10)},{QI(1),QL(6,10),QL(75,100)},{QL(4,10),QI(1),QL(9,10)},{QL(95,100),QL(95,100),QI(1)}};
/* the world's pieces */
typedef struct{int t,k;q32 a,x,y,z,yaw;int style,item;}THouse;
#define TMH 96
static THouse thouse[TMH];static int nTH=0;
typedef struct{int c;q32 a[2],x[2],y[2],z[2],len,sag;int fl;}TSpan;   /* a bridge, vine or zip: ends 0 and 1 */
static TSpan tspan[TNC];
typedef struct{int t,ns,stop[TNL+1],fl,w[4],gate[TNL+1];q32 a,cx,cz,sy[TNL+1],per,ph,y,py;int dock;q32 left;}TLift;
static TLift tlift[TRN];
typedef struct{int side,busy;q32 sw,swT;}TVineS;
static TVineS tvine[TNC];
static q32 tStairA[TRN];      /* angle of the top step of each root stair */
static q32 tSlA,tSlR;         /* the spiral slide round the Mushroom Tower, from the branch ring */
#define TSLT QL(1625,1000)               /* turns */
typedef struct{q32 x,y,z,r,g,b,s;}TLamp;
static TLamp*tlamp=NULL;static int nTL=0,capTL=0;
typedef struct{q32 x,y,z,yaw;int area;}TRack;
static TRack track[TRN+1];
static int trBuilt=0,trMade=0;
static q32 trT=0;
/* the stash: whichever of Chambord and the Tallwood is not live */
static struct{KCol*col;int n,cap;IList grid[KGN*KGN];Static*st;int nst,capst;BVH bv;}trStash;
static void trSwap(void){
  {KCol*c=kcol;kcol=trStash.col;trStash.col=c;int t=nKcol;nKcol=trStash.n;trStash.n=t;t=capKcol;capKcol=trStash.cap;trStash.cap=t;}
  for(int i=0;i<KGN*KGN;i++){const IList l=kgrid[i];kgrid[i]=trStash.grid[i];trStash.grid[i]=l;}
  {Static*s=KSTv;KSTv=trStash.st;trStash.st=s;int t=nKST;nKST=trStash.nst;trStash.nst=t;t=capKST;capKST=trStash.capst;trStash.capst=t;}
  {const BVH b=bvK;bvK=trStash.bv;trStash.bv=b;}
}
static q32 trR(int t,q32 y){const q32 u=clampd(y/300,0,QI(1));return QM(QM(TT[t].r0,(QI(1)-QM(QL(6,10),qpow(u,QL(8,10))))),(QI(1)+QM(QL(12,100),qexp(-maxd(y,0)/4))));}
static q32 trRo(int t,int k){return trR(t,TLY[k])+QI(9);}
static void trAt(int t,q32 r,q32 a,q32*x,q32*z){*x=TT[t].x+QM(qsin(a),r);*z=TT[t].z+QM(qcos(a),r);}
static q32 trAng(int t,q32 x,q32 z){return qatan2(x-TT[t].x,z-TT[t].z);}
static q32 trRsi(int t){return QM(TT[t].r0,QL(112,100))+QL(4,10);}
static q32 trRc(int t){return trRo(t,0)+QL(19,10);}
static q32 trTerr(q32 x,q32 z){
  q32 h=QM(QL(14,10),(vnoise(x/38+QI(3),z/38+QI(7),4401,0)-QL(5,10)))+QM(QL(6,10),(vnoise(x/13,z/13,4402,0)-QL(5,10)));
  for(int t=0;t<TRN;t++){const q32 d=hyp2(x-TT[t].x,z-TT[t].z),R=trRc(t)+QI(6);if(d<R+QI(16))h=QM(h,kss(R,R+QI(16),d));}
  {const q32 d=hyp2(x,z-TGZ);if(d<QI(22))h=QM(h,kss(QI(10),QI(22),d));}
  {const q32 d=hyp2(x-TPX,QM((z-TPZ),QL(13,10)));h-=QM(QL(26,10),kss(TPR+QI(8),TPR-QI(6),d));}
  const q32 r=hyp2(x,z);if(r>QI(240))h+=QM(5*kss(QI(240),QI(300),r),(QL(5,10)+vnoise(x/30,z/30,4403,0)));
  return h;
}
/* ---- building helpers ---- */
static Col3 tcol(int tex,const q32*c,q32 k){return kc(tex,QM(c[0],k),QM(c[1],k),QM(c[2],k));}
static void tSec(int t,q32 r0,q32 r1,q32 a0,q32 a1,q32 y0,q32 y1){
  kAddCol((KCol){.k=3,.x=TT[t].x,.z=TT[t].z,.hx=r0,.hz=r1,.c=a0,.s=a1,.y0=y0,.y1=y1});}
static int tBoxC(q32 cx,q32 cz,q32 hx,q32 hz,q32 yaw,q32 y0,q32 y1){
  kAddCol((KCol){.k=1,.x=cx,.z=cz,.hx=hx,.hz=hz,.c=qcos(yaw),.s=qsin(yaw),.y0=y0,.y1=y1});return nKcol-1;}
/* a square prism from a to b, w0 wide at a and w1 at b */
static void tBeam(MB*mb,V3 a,V3 b,q32 w0,q32 w1,int tex,Col3 col,int mat){
  q32 d[3]={b.v[0]-a.v[0],b.v[1]-a.v[1],b.v[2]-a.v[2]};const q32 l=hyp3(d[0],d[1],d[2]);if(l<QL(1,1000000))return;for(int k=0;k<3;k++)d[k]=QD(d[k],l);
  q32 u[3]={0,QI(1),0};if(qabs(d[1])>QL(9,10)){u[0]=QI(1);u[1]=0;}
  q32 s1[3]={QM(d[1],u[2])-QM(d[2],u[1]),QM(d[2],u[0])-QM(d[0],u[2]),QM(d[0],u[1])-QM(d[1],u[0])};const q32 sl=hyp3(s1[0],s1[1],s1[2]);for(int k=0;k<3;k++)s1[k]=QD(s1[k],sl);
  const q32 s2[3]={QM(s1[1],d[2])-QM(s1[2],d[1]),QM(s1[2],d[0])-QM(s1[0],d[2]),QM(s1[0],d[1])-QM(s1[1],d[0])};
  static const q32 C[4][2]={{QI(-1),QI(-1)},{QI(1),QI(-1)},{QI(1),QI(1)},{QI(-1),QI(1)}};V3 A[4],B[4];
  for(int i=0;i<4;i++){A[i]=V(a.v[0]+QM((QM(s1[0],C[i][0])+QM(s2[0],C[i][1])),w0)/2,a.v[1]+QM((QM(s1[1],C[i][0])+QM(s2[1],C[i][1])),w0)/2,a.v[2]+QM((QM(s1[2],C[i][0])+QM(s2[2],C[i][1])),w0)/2);
    B[i]=V(b.v[0]+QM((QM(s1[0],C[i][0])+QM(s2[0],C[i][1])),w1)/2,b.v[1]+QM((QM(s1[1],C[i][0])+QM(s2[1],C[i][1])),w1)/2,b.v[2]+QM((QM(s1[2],C[i][0])+QM(s2[2],C[i][1])),w1)/2);}
  mbMat=mat;
  for(int i=0;i<4;i++){const int j=(i+1)&3;const q32 nx=QM(s1[0],(C[i][0]+C[j][0]))+QM(s2[0],(C[i][1]+C[j][1])),ny=QM(s1[1],(C[i][0]+C[j][0]))+QM(s2[1],(C[i][1]+C[j][1])),nz=QM(s1[2],(C[i][0]+C[j][0]))+QM(s2[2],(C[i][1]+C[j][1]));
    mbQuadN(mb,A[i],A[j],B[j],B[i],tex,col,V(nx,ny,nz),0);}
  mbQuadN(mb,B[0],B[1],B[2],B[3],tex,col,V(d[0],d[1],d[2]),0);
  mbMat=0;
}
/* a lumpy ellipsoid: leaf clumps, mushroom caps, domes (lower half skipped when half) */
static void tBlob(MB*mb,q32 cx,q32 cy,q32 cz,q32 rx,q32 ry,q32 rz,int lon,int lat,q32 bump,int seed,int tex,Col3 col,int mat,int half){
  #define BP(i,j) blobP[(j)*(lon+1)+(i)]
  V3 blobP[(24+1)*(14+1)];if(lon>24)lon=24;if(lat>14)lat=14;
  for(int j=0;j<=lat;j++)for(int i=0;i<=lon;i++){const q32 th=QM((half?QL(5,10):QI(1)),M_PI)*j/lat,ph=TAU*(i%lon)/lon;const q32 k=QI(1)+QM(bump,(hash2(i%lon,j,seed)-QL(5,10)))*(j>0&&j<lat);
    BP(i,j)=V(cx+QM(QM(QM(qsin(th),qsin(ph)),rx),k),cy+QM(QM(qcos(th),ry),k),cz+QM(QM(QM(qsin(th),qcos(ph)),rz),k));}
  mbMat=mat;
  for(int j=0;j<lat;j++)for(int i=0;i<lon;i++){V3 a=BP(i,j),b=BP(i+1,j),c=BP(i+1,j+1),d=BP(i,j+1);const V3 n=V((a.v[0]+c.v[0])/2-cx,(a.v[1]+c.v[1])/2-cy,(a.v[2]+c.v[2])/2-cz);
    const q32 sh=QL(86,100)+QM(QL(28,100),hash2(i,j,seed+1));const Col3 cc=CL(QM(col.r,sh),QM(col.g,sh),QM(col.b,sh));
    if(j==0)mbTri(mb,a,c,d,tex,cc,7,0,&n,NULL);else mbQuadN(mb,a,b,c,d,tex,cc,n,0);}
  if(half){V3 n=V(0,QI(-1),0);for(int i=0;i<lon;i++)mbTri(mb,V(cx,cy,cz),BP(i,lat),BP(i+1,lat),tex,col,7,0,&n,NULL);}
  mbMat=0;
  #undef BP
}
static void tLamp(q32 x,q32 y,q32 z,q32 r,q32 g,q32 b,q32 s){
  if(nTL==capTL){capTL=capTL?capTL*2:512;tlamp=realloc(tlamp,sizeof(TLamp)*capTL);}tlamp[nTL++]=(TLamp){x,y,z,r,g,b,s};}
/* ---- reservations: which angles of each ring are taken ---- */
#define TRES 48
static q32 tres[TRN][TNL+1][TRES][2];static int ntres[TRN][TNL+1];  /* level TNL = the forest floor round the tree */
static void tReserve(int t,int k,q32 a,q32 hw){if(ntres[t][k]<TRES){tres[t][k][ntres[t][k]][0]=a;tres[t][k][ntres[t][k]][1]=hw;ntres[t][k]++;}}
static q32 tClear(int t,int k,q32 a,q32 hw){q32 m=QHUGE;for(int i=0;i<ntres[t][k];i++)m=mind(m,qabs(wrapA(a-tres[t][k][i][0]))-tres[t][k][i][1]-hw);return m;}
/* the free angle with the most room, near pref if it has room there */
static q32 tFree(int t,int k,q32 hw,q32 pref){q32 best=pref,bc=-QHUGE;
  for(int i=0;i<180;i++){const q32 a=pref+i*TAU/180,c=tClear(t,k,a,hw)-QM(QL(2,100),qabs(wrapA(a-pref)));if(c>bc){bc=c;best=a;}}return wrapA(best);}
static int tmini(int a,int b){return a<b?a:b;}
static int tHas(int t,int k){return (TT[t].lv>>k)&1;}
/* ---- the trees ---- */
static void tTrunk(int t){
  const TTree*T=&TT[t];const int S=28;
  for(int part=0;part<5;part++){MB mb;mbInit(&mb,QI(32));
    for(int j=part*10;j<part*10+10;j++){const q32 y0=j*QI(6),y1=y0+QI(6);
      for(int i=0;i<S;i++){const q32 a0=i*TAU/S,a1=(i+1)*TAU/S,am=(a0+a1)/2;
        #define TRV(ii,jj,a,y) V(T->x+QM(QM(qsin(a),trR(t,y)),(QI(1)+QM(QL(7,100),(hash2((ii)%S,jj,t*31+7)-QL(5,10))))),y,T->z+QM(QM(qcos(a),trR(t,y)),(QI(1)+QM(QL(7,100),(hash2((ii)%S,jj,t*31+7)-QL(5,10))))))
        const q32 sh=QL(85,100)+QM(QL(25,100),hash2(i,j,t*31+8));mbMat=KM_BARK;
        mbQuadN(&mb,TRV(i,j,a0,y0),TRV(i+1,j,a1,y0),TRV(i+1,j+1,a1,y1),TRV(i,j+1,a0,y1),TX_BARK,tcol(TX_BARK,T->bark,sh),V(qsin(am),QL(5,100),qcos(am)),0);
        if(j==49){mbTri(&mb,TRV(i,j+1,a0,y1),TRV(i+1,j+1,a1,y1),V(T->x,y1+QI(22),T->z),TX_BARK,tcol(TX_BARK,T->bark,QM(sh,QL(9,10))),7,0,&(V3){{qsin(am),QL(4,10),qcos(am)}},NULL);}
        #undef TRV
      }
      kCylCol(T->x,T->z,QM(trR(t,y0),QL(985,1000)),y0,y1);}
    mbMat=0;kAdd(&mb);}
  /* buttress roots, clear of the stair, the lift and the paths */
  {MB mb;mbInit(&mb,QI(32));for(int i=0;i<9;i++){const q32 a=i*TAU/9+QI(t);if(tClear(t,TNL,a,QL(12,100))<0)continue;
      const q32 r0=T->r0,len=QM(r0,(QL(7,10)+QM(QL(3,10),hash2(i,t,4411))));q32 x0,z0,x1,z1;trAt(t,QM(r0,QL(9,10)),a,&x0,&z0);trAt(t,QM(r0,QL(9,10))+len,a,&x1,&z1);
      tBeam(&mb,V(x0,QL(65,10),z0),V(x1,-QL(2,10),z1),QL(26,10),QL(9,10),TX_BARK,tcol(TX_BARK,T->bark,QL(9,10)),KM_BARK);
      q32 cx,cz;trAt(t,QM(r0,QL(9,10))+QM(len,QL(45,100)),a,&cx,&cz);tBoxC(cx,cz,QL(7,10),QM(len,QL(45,100)),a,QI(-1),QL(26,10));}
    kAdd(&mb);}
  /* branches and the crown; a branch never crosses a ring */
  for(int part=0;part<3;part++){MB mb;mbInit(&mb,QI(32));
    for(int b=part;b<15;b+=3){q32 hb=QI(120+12*b)+8*hash2(b,t,4412);int bad=1;
      for(int tries=0;tries<6&&bad;tries++){bad=0;for(int k=0;k<TNL;k++)if(tHas(t,k)&&hb>TLY[k]-QI(24)&&hb<TLY[k]+QI(5))bad=1;if(bad)hb+=QI(7);}
      if(bad||hb>QI(290))continue;
      const q32 ab=b*QL(239996,100000)+t*QL(13,10),len=QI(34)+30*hash2(b,t,4413),rise=QI(12)+16*hash2(b,t,4414),rb=trR(t,hb);
      q32 x0,z0,x1,z1,xm,zm;trAt(t,QM(rb,QL(6,10)),ab,&x0,&z0);trAt(t,rb+len,ab,&x1,&z1);trAt(t,rb+QM(len,QL(55,100)),ab+QL(8,100),&xm,&zm);
      const Col3 bc=tcol(TX_BARK,T->bark,QL(95,100));
      tBeam(&mb,V(x0,hb,z0),V(xm,hb+QM(rise,QL(4,10)),zm),QM(rb,QL(5,10)),QM(rb,QL(26,100)),TX_BARK,bc,KM_BARK);tBeam(&mb,V(xm,hb+QM(rise,QL(4,10)),zm),V(x1,hb+rise,z1),QM(rb,QL(26,100)),QL(12,10),TX_BARK,bc,KM_BARK);
      const q32 R=QI(13)+9*hash2(b,t,4415);tBlob(&mb,x1,hb+rise+QM(R,QL(25,100)),z1,R,QM(R,QL(62,100)),R,10,6,QL(35,100),t*100+b,TX_LEAF,tcol(TX_LEAF,T->leaf,QL(85,100)+QM(QL(3,10),hash2(b,t,4416))),KM_LAWN,0);
      tBlob(&mb,xm,hb+QM(rise,QL(4,10))+QM(R,QL(35,100)),zm,QM(R,QL(6,10)),QM(R,QL(4,10)),QM(R,QL(6,10)),8,5,QL(35,100),t*100+b+50,TX_LEAF,tcol(TX_LEAF,T->leaf,QL(8,10)),KM_LAWN,0);}
    kAdd(&mb);}
  {MB mb;mbInit(&mb,QI(32));const q32 cr=QI(30)+T->r0;
    tBlob(&mb,T->x,QI(312),T->z,cr,QM(cr,QL(62,100)),cr,14,8,QL(3,10),t*100+90,TX_LEAF,tcol(TX_LEAF,T->leaf,QI(1)),KM_LAWN,0);
    for(int i=0;i<5;i++){const q32 a=i*TAU/5+t*QL(7,10);q32 x,z;trAt(t,QM(cr,QL(75,100)),a,&x,&z);tBlob(&mb,x,QI(292)+6*hash2(i,t,4417),z,QM(cr,QL(55,100)),QM(cr,QL(4,10)),QM(cr,QL(55,100)),10,6,QL(35,100),t*100+91+i,TX_LEAF,tcol(TX_LEAF,T->leaf,QL(85,100)),KM_LAWN,0);}
    kAdd(&mb);}
  /* hanging vines off the branches, for looks */
  {MB mb;mbInit(&mb,QI(32));const Col3 vc=kc(TX_LEAF,QI(40),QI(96),QI(44));
    for(int i=0;i<14;i++){const q32 a=i*QL(21,10)+QI(t),r=trR(t,QI(150))+QI(12)+40*hash2(i,t,4418),top=QI(150)+120*hash2(i,t,4419),L=QI(25)+45*hash2(i,t,4420);q32 x,z;trAt(t,r,a,&x,&z);
      int clash=0;for(int k=0;k<TNL;k++)if(tHas(t,k)&&TLY[k]<top&&TLY[k]>top-L&&r<trRo(t,k)+QI(3))clash=1;if(clash)continue;
      for(int s=0;s<2;s++){const q32 c=s?QL(5,10):0,dx=QM(qsin(a+M_PI/2+c),QL(35,100)),dz=QM(qcos(a+M_PI/2+c),QL(35,100));
        mbQuadN(&mb,V(x-dx,top,z-dz),V(x+dx,top,z+dz),V(x+QM(dx,QL(4,10)),top-L,z+QM(dz,QL(4,10))),V(x-QM(dx,QL(4,10)),top-L,z-QM(dz,QL(4,10))),TX_LEAF,vc,V(dz,0,-dx),1);}}
    kAdd(&mb);}
}
/* the ring platform round a trunk at level k: plank deck on struts, a railing with gaps where things leave */
static void tRing(int t,int k){
  const TTree*T=&TT[t];const q32 y=TLY[k],rt=trR(t,y),ri=rt-QL(5,10),ro=rt+QI(9);const int S=40;
  const Col3 dk=tcol(TX_PLANK,T->wood,QI(1)),dd=tcol(TX_PLANK,T->wood,QL(6,10)),rl=tcol(TX_PLANK,T->wood,QL(8,10));
  q32 h0=0,h1=0;const q32 rsi=trRsi(t),rso=rsi+QL(32,10);
  if(k==0){const q32 da=QD(QL(75,100),((rsi+rso)/2));h1=tStairA[t]+QL(4,100);h0=tStairA[t]-12*da;}
  MB mb;mbInit(&mb,QI(32));
  for(int i=0;i<S;i++){const q32 a0=i*TAU/S,a1=(i+1)*TAU/S,am=(a0+a1)/2;
    const int hole=k==0&&qabs(wrapA(am-(h0+h1)/2))<(h1-h0)/2+QM(TAU/S,QL(5,10));
    q32 rr[2][2]={{ri,ro},{0,0}};int nr=1;if(hole){rr[0][0]=rso+QL(5,100);if(rsi-QL(5,100)-ri>QL(6,10)){rr[1][0]=ri;rr[1][1]=rsi-QL(5,100);nr=2;}}
    for(int q=0;q<nr;q++){const q32 r0=rr[q][0],r1=rr[q][1];
      #define RP(r,a,yy) V(T->x+QM(qsin(a),(r)),yy,T->z+QM(qcos(a),(r)))
      mbMat=KM_PARQ;mbQuadN(&mb,RP(r0,a0,y),RP(r1,a0,y),RP(r1,a1,y),RP(r0,a1,y),TX_PLANK,dk,V(0,QI(1),0),0);
      mbMat=0;mbQuadN(&mb,RP(r0,a0,y-QL(5,10)),RP(r1,a0,y-QL(5,10)),RP(r1,a1,y-QL(5,10)),RP(r0,a1,y-QL(5,10)),TX_PLANK,dd,V(0,QI(-1),0),0);
      mbQuadN(&mb,RP(r1,a0,y-QL(5,10)),RP(r1,a1,y-QL(5,10)),RP(r1,a1,y),RP(r1,a0,y),TX_PLANK,dd,V(qsin(am),0,qcos(am)),0);
      if(q==0&&hole)mbQuadN(&mb,RP(r0,a0,y-QL(5,10)),RP(r0,a1,y-QL(5,10)),RP(r0,a1,y),RP(r0,a0,y),TX_PLANK,dd,V(-qsin(am),0,-qcos(am)),0);
      tSec(t,r0,r1,a0,a1,y-QL(5,10),y);}
    /* railing, unless something leaves here */
    if(tClear(t,k,am,QM((TAU/S),QL(5,10)))>0){
      q32 px,pz;trAt(t,ro-QL(12,100),a0,&px,&pz);mbMat=KM_CARVE;mbBox(&mb,px-QL(9,100),y,pz-QL(9,100),px+QL(9,100),y+QL(115,100),pz+QL(9,100),TX_PLANK,rl,"b");
      tBeam(&mb,RP(ro-QL(12,100),a0,y+QL(11,10)),RP(ro-QL(12,100),a1,y+QL(11,10)),QL(14,100),QL(14,100),TX_PLANK,rl,KM_PARQ);tBeam(&mb,RP(ro-QL(12,100),a0,y+QL(55,100)),RP(ro-QL(12,100),a1,y+QL(55,100)),QL(6,100),QL(6,100),TX_PLANK,rl,0);
      tSec(t,ro-QL(3,10),ro,a0,a1,y,y+QL(115,100));
      if(i%3==1){q32 lx,lz;trAt(t,ro-QL(12,100),am,&lx,&lz);tLamp(lx,y+QL(16,10),lz,QI(1),QL(78,100),QL(38,100),QL(16,100));tBeam(&mb,V(lx,y+QL(115,100),lz),V(lx,y+QL(148,100),lz),QL(3,100),QL(3,100),TX_FLAT,CL(QL(2,10),QL(2,10),QL(2,10)),0);}}
    #undef RP
  }
  /* struts under the deck */
  for(int i=0;i<10;i++){const q32 a=QM((QI(i)+QL(5,10)),TAU)/10;q32 x0,z0,x1,z1;trAt(t,QM(rt,QL(97,100)),a,&x0,&z0);trAt(t,ro-QL(12,10),a,&x1,&z1);
    tBeam(&mb,V(x0,y-QI(8),z0),V(x1,y-QL(45,100),z1),QL(5,10),QL(35,100),TX_PLANK,dd,KM_PARQ);}
  kAdd(&mb);
}
/* the root stair: a helix of wedge steps round the trunk from the floor up to the low ring */
static void tStair(int t){
  const TTree*T=&TT[t];const q32 rsi=trRsi(t),rso=rsi+QL(32,10),da=QD(QL(75,100),((rsi+rso)/2)),a0=tStairA[t]-TNS*da;
  MB mb;mbInit(&mb,QI(32));const Col3 sc=tcol(TX_PLANK,T->wood,QL(9,10)),bc=tcol(TX_BARK,T->bark,QL(8,10));
  for(int j=0;j<TNS;j++){const q32 top=(j+1)*QL(25,100),a=a0+j*da;
    kWedge(&mb,T->x,T->z,rsi,rso,a,a+QM(da,QL(104,100)),top-QL(22,100),top,TX_PLANK,sc,KM_PARQ);tSec(t,rsi,rso,a,a+da,top-QL(28,100),top);
    if(j%3==0){q32 x,z;trAt(t,rso-QL(15,100),a,&x,&z);mbBox(&mb,x-QL(7,100),top,z-QL(7,100),x+QL(7,100),top+QL(11,10),z+QL(7,100),TX_PLANK,sc,"b");}
    if(j%2==0){q32 x,z;trAt(t,rso-QL(2,10),a,&x,&z);if(top>QI(1))tBeam(&mb,V(x,0,z),V(x,top-QL(22,100),z),QL(35,100),QL(3,10),TX_BARK,bc,KM_BARK);}}
  for(int j=0;j<TNS-1;j+=3){q32 xa,za,xb,zb;trAt(t,rso-QL(15,100),a0+j*da,&xa,&za);trAt(t,rso-QL(15,100),a0+tmini(j+3,TNS-1)*da,&xb,&zb);
    tBeam(&mb,V(xa,(j+1)*QL(25,100)+QL(105,100),za),V(xb,(tmini(j+3,TNS-1)+1)*QL(25,100)+QL(105,100),zb),QL(8,100),QL(8,100),TX_PLANK,sc,0);}
  kAdd(&mb);
}
/* a treehouse on a ring at angle a (its door faces the trunk) */
static void tHouseBuild(MB*mb,const TTree*T,q32 x,q32 y,q32 z,q32 a,int style,int item,int seed){
  const q32 ox=qsin(a),oz=qcos(a),tx=qcos(a),tz=-qsin(a);const int t=seed%97,k=seed/97;
  const Col3 wc=tcol(TX_PLANK,T->wood,QL(105,100)),rc=tcol(TX_FLAT,T->roof,QI(1)),dc=kc(TX_FLAT,QI(70),QI(46),QI(32)),win=kc(TX_FLAT,QI(255),QI(214),QI(120));
  q32 hd=QL(18,10);
  switch(style){
  case 0:{ /* cottage: plank walls, a pitched shingle roof, a round door and a chimney */
    kOBox(mb,x,z,QL(23,10),QL(18,10),a,y,y+QL(29,10),TX_PLANK,wc,KM_PARQ,1);
    const q32 ry=y+QL(29,10);mbMat=KM_SLATE;
    #define HP(lt,lr,yy) V(x+QM(tx,(lt))+QM(ox,(lr)),yy,z+QM(tz,(lt))+QM(oz,(lr)))
    mbQuadN(mb,HP(-QL(26,10),-QL(22,10),ry),HP(QL(26,10),-QL(22,10),ry),HP(QL(26,10),0,ry+QL(19,10)),HP(-QL(26,10),0,ry+QL(19,10)),TX_FLAT,rc,V(-ox,QI(1),-oz),0);
    mbQuadN(mb,HP(-QL(26,10),QL(22,10),ry),HP(QL(26,10),QL(22,10),ry),HP(QL(26,10),0,ry+QL(19,10)),HP(-QL(26,10),0,ry+QL(19,10)),TX_FLAT,rc,V(ox,QI(1),oz),0);
    mbMat=KM_PARQ;mbTri(mb,HP(-QL(23,10),-QL(18,10),ry),HP(-QL(23,10),QL(18,10),ry),HP(-QL(23,10),0,ry+QL(16,10)),TX_PLANK,wc,7,0,&(V3){{-tx,0,-tz}},NULL);mbTri(mb,HP(QL(23,10),-QL(18,10),ry),HP(QL(23,10),QL(18,10),ry),HP(QL(23,10),0,ry+QL(16,10)),TX_PLANK,wc,7,0,&(V3){{tx,0,tz}},NULL);mbMat=0;
    {const V3 c=HP(QL(12,10),QL(8,10),ry);mbBox(mb,c.v[0]-QL(25,100),ry,c.v[2]-QL(25,100),c.v[0]+QL(25,100),ry+QL(26,10),c.v[2]+QL(25,100),TX_BRICK,kc(TX_BRICK,QI(150),QI(80),QI(60)),"b");}
    for(int s=-1;s<=1;s+=2){const V3 c=HP(s*QL(232,100),0,y+QL(17,10));kOBox(mb,c.v[0],c.v[2],QL(4,100),QL(45,100),a,y+QL(13,10),y+QL(21,10),TX_FLAT,win,0,0);}
    #undef HP
    break;}
  case 1:{ /* lantern pod: a round house under a tall cone, lit windows all round */
    hd=QL(21,10);kCyl(mb,x,z,y,y+QL(32,10),QL(21,10),QL(21,10),12,TX_PLANK,wc,KM_PARQ,0);kCylCol(x,z,QL(21,10),y,y+QL(32,10));
    kCyl(mb,x,z,y+QL(32,10),y+QL(64,10),QL(26,10),QL(1,10),12,TX_FLAT,rc,KM_SLATE,1);
    for(int i=0;i<4;i++){const q32 b=a+M_PI/4+i*M_PI/2;tLamp(x+QM(qsin(b),QL(215,100)),y+QL(19,10),z+QM(qcos(b),QL(215,100)),QI(1),QL(75,100),QL(3,10),QL(28,100));}
    tLamp(x,y+QL(67,10),z,QI(1),QL(85,100),QL(4,10),QL(22,100));break;}
  case 2:{ /* moss hut: round walls under a mossy dome */
    hd=QI(2);kCyl(mb,x,z,y,y+QL(26,10),QI(2),QI(2),12,TX_PLANK,wc,KM_PARQ,0);kCylCol(x,z,QI(2),y,y+QL(26,10));
    tBlob(mb,x,y+QL(25,10),z,QL(25,10),QL(19,10),QL(25,10),12,5,QL(25,100),t*1000+k*10+QT((a*7)),TX_LEAF,tcol(TX_LEAF,T->leaf,QL(9,10)),KM_LAWN,1);
    tBlob(mb,x+QM(ox,QL(3,10)),y+QL(45,10),z+QM(oz,QL(3,10)),QL(5,10),QL(6,10),QL(5,10),6,4,QL(2,10),7,TX_FLAT,rc,0,0);break;}
  case 3:{ /* honey hall: hexagonal, golden, a little cone on top */
    hd=QL(21,10);kCyl(mb,x,z,y,y+QI(3),QL(23,10),QL(23,10),6,TX_FLAT,tcol(TX_FLAT,T->roof,QI(1)),KM_CARVE,0);kCylCol(x,z,QL(22,10),y,y+QI(3));
    kCyl(mb,x,z,y+QI(3),y+QL(33,10),QL(26,10),QL(26,10),6,TX_PLANK,wc,KM_PARQ,1);kCyl(mb,x,z,y+QL(33,10),y+QL(52,10),QL(22,10),QL(3,10),6,TX_FLAT,tcol(TX_FLAT,T->roof,QL(75,100)),KM_SLATE,1);
    tLamp(x-QM(ox,QL(23,10)),y+QL(22,10),z-QM(oz,QL(23,10)),QI(1),QL(8,10),QL(2,10),QL(18,100));break;}
  default:{ /* mushroom house: a pale stem with a door, a big spotted cap */
    hd=QL(17,10);kCyl(mb,x,z,y,y+QI(3),QL(17,10),QL(15,10),12,TX_FLAT,kc(TX_FLAT,QI(236),QI(226),QI(206)),KM_CARVE,0);kCylCol(x,z,QL(17,10),y,y+QI(3));
    const Col3 cc=tcol(TX_FLAT,T->roof,QI(1));tBlob(mb,x,y+QL(28,10),z,QL(34,10),QI(2),QL(34,10),14,5,QL(12,100),t*1000+k*10+QT((a*7)),TX_FLAT,cc,KM_GILT,1);
    for(int i=0;i<7;i++){const q32 b=i*QL(9,10)+a,rr=QL(12,10)+QM(QL(16,10),hash2(i,k,4431));tBlob(mb,x+QM(qsin(b),rr),y+QL(28,10)+QM(QI(2),qsqrt(maxd(0,QI(1)-QD(QM(rr,rr),QL(116,10)))))-QL(5,100),z+QM(qcos(b),rr),QL(32,100),QL(12,100),QL(32,100),6,3,0,1,TX_FLAT,kc(TX_FLAT,QI(250),QI(246),QI(236)),0,0);}
    tLamp(x-QM(ox,QL(175,100)),y+QL(24,10),z-QM(oz,QL(175,100)),QL(6,10),QL(9,10),QI(1),QL(16,100));break;}
  }
  /* round door, an awning and a shop counter with its goods, toward the trunk */
  {const q32 dx=x-QM(ox,(hd+QL(3,100))),dz=z-QM(oz,(hd+QL(3,100)));kOBox(mb,dx,dz,QL(55,100),QL(3,100),a,y,y+QL(19,10),TX_FLAT,dc,KM_PARQ,0);
    tBlob(mb,dx,y+QL(19,10),dz,QL(55,100),QL(4,10),QL(5,100),8,3,0,1,TX_FLAT,dc,0,1);
    const q32 cx=x-QM(ox,(hd+QL(75,100)))+QM(tx,QL(13,10)),cz=z-QM(oz,(hd+QL(75,100)))+QM(tz,QL(13,10));kTable(mb,cx,cz,y,QL(55,100),QL(3,10));
    for(int i=0;i<4;i++)kBox(mb,cx-QL(4,10)+i*QL(24,100),y+QL(82,100),cz-QL(12,100),cx-QL(24,100)+i*QL(24,100),y+QL(98,100)+QL(6,100)*(i&1),cz+QL(12,100),TX_FLAT,kc(TX_FLAT,TIC[item][0]*235,TIC[item][1]*235,TIC[item][2]*235),0,0);
    const Col3 aw=(t+k)&1?kc(TX_FLAT,QI(220),QI(70),QI(60)):kc(TX_FLAT,QI(70),QI(120),QI(200));mbMat=KM_WEAVE;
    mbQuadN(mb,V(x-QM(ox,hd)+QM(tx,QL(16,10)),y+QL(25,10),z-QM(oz,hd)+QM(tz,QL(16,10))),V(x-QM(ox,hd)-QM(tx,QL(16,10)),y+QL(25,10),z-QM(oz,hd)-QM(tz,QL(16,10))),V(x-QM(ox,(hd+QL(13,10)))-QM(tx,QL(16,10)),y+QL(21,10),z-QM(oz,(hd+QL(13,10)))-QM(tz,QL(16,10))),V(x-QM(ox,(hd+QL(13,10)))+QM(tx,QL(16,10)),y+QL(21,10),z-QM(oz,(hd+QL(13,10)))+QM(tz,QL(16,10))),TX_FLAT,aw,V(-ox,QI(1),-oz),1);mbMat=0;}
}
/* ---- bridges, the log, vines and zip lines ---- */
static q32 tSpanY(const TSpan*s,q32 u){return lerp(s->y[0],s->y[1],u)-QM(QM(s->sag*4,u),(QI(1)-u));}
static void tSpanPt(const TSpan*s,q32 u,q32*x,q32*y,q32*z){*x=lerp(s->x[0],s->x[1],u);*z=lerp(s->z[0],s->z[1],u);*y=tSpanY(s,u);}
static void tSpans(void){
  for(int c=0;c<TNC;c++){const TConn*C=&TCON[c];TSpan*s=&tspan[c];s->c=c;
    s->a[0]=trAng(C->a,TT[C->b].x,TT[C->b].z);s->a[1]=trAng(C->b,TT[C->a].x,TT[C->a].z);
    const int br=C->type==TE_BRIDGE||C->type==TE_LOG;const q32 in=br?QL(4,10):QL(7,10);
    trAt(C->a,trRo(C->a,C->ka)-in,s->a[0],&s->x[0],&s->z[0]);trAt(C->b,trRo(C->b,C->kb)-in,s->a[1],&s->x[1],&s->z[1]);
    s->y[0]=TLY[C->ka];s->y[1]=TLY[C->kb];s->len=hyp2(s->x[1]-s->x[0],s->z[1]-s->z[0]);
    s->sag=C->type==TE_BRIDGE?QM(QL(22,1000),s->len):C->type==TE_VINE?mind(QM(QL(16,100),s->len),mind(s->y[0],s->y[1])-QI(5)):C->type==TE_ZIP?QM(QL(35,1000),s->len):0;
    if(C->type==TE_VINE)tvine[c].side=0;}
}
static void tSpanBuild(int c){
  const TConn*C=&TCON[c];const TSpan*s=&tspan[c];const TTree*T=&TT[C->a];
  const q32 ux=QD((s->x[1]-s->x[0]),s->len),uz=QD((s->z[1]-s->z[0]),s->len),px=-uz,pz=ux,yaw=qatan2(-uz,ux);
  MB mb;mbInit(&mb,QI(32));
  if(C->type==TE_BRIDGE||C->type==TE_LOG){
    const int n=QT(qceil(QD(s->len,QI(2))));const Col3 pk=tcol(TX_PLANK,T->wood,QI(1)),pk2=tcol(TX_PLANK,T->wood,QL(82,100)),rp=kc(TX_FLAT,QI(150),QI(120),QI(80));
    for(int i=0;i<n;i++){const q32 u0=QI(i)/n,u1=QI((i+1))/n,um=(u0+u1)/2;q32 x,y,z;tSpanPt(s,um,&x,&y,&z);
      kOBox(&mb,x,z,s->len/n/2+QL(4,100),QL(115,100),yaw,y-QL(18,100),y,TX_PLANK,(i&1)?pk:pk2,KM_PARQ,1);
      for(int sd=-1;sd<=1;sd+=2)tBoxC(x+QM(px*sd,QL(12,10)),z+QM(pz*sd,QL(12,10)),s->len/n/2,QL(8,100),yaw,y,y+QL(12,10));
      if(C->type==TE_BRIDGE&&i%2==0)for(int sd=-1;sd<=1;sd+=2){const q32 qx=x+QM(px*sd,QL(12,10)),qz=z+QM(pz*sd,QL(12,10));mbBox(&mb,qx-QL(6,100),y,qz-QL(6,100),qx+QL(6,100),y+QL(12,10),qz+QL(6,100),TX_PLANK,pk2,"b");}}
    if(C->type==TE_BRIDGE)for(int sd=-1;sd<=1;sd+=2)for(int h=0;h<2;h++){const q32 hy=h?QL(115,100):QL(6,10);
      for(int i=0;i<n;i+=2){const int j=i+2<n?i+2:n;q32 x0,y0,z0,x1,y1,z1;tSpanPt(s,QI(i)/n,&x0,&y0,&z0);tSpanPt(s,QI(j)/n,&x1,&y1,&z1);
        tBeam(&mb,V(x0+QM(px*sd,QL(12,10)),y0+hy,z0+QM(pz*sd,QL(12,10))),V(x1+QM(px*sd,QL(12,10)),y1+hy,z1+QM(pz*sd,QL(12,10))),QL(7,100),QL(7,100),TX_FLAT,rp,0);}}
    if(C->type==TE_LOG){ /* the hollow log: a tube of bark round the deck, glow mushrooms inside */
      const int SG=12;const q32 R=QL(25,10),cy=s->y[0]+QL(9,10);const Col3 bk=tcol(TX_BARK,TT[C->b].bark,QL(8,10)),in=kc(TX_PLANK,QI(120),QI(86),QI(60));
      for(int i=0;i<n;i++){const q32 u0=QI(i)/n,u1=QI((i+1))/n;
        for(int g=0;g<SG;g++){const q32 b0=g*TAU/SG,b1=(g+1)*TAU/SG,bm=(b0+b1)/2;if(qsin(bm)< -QL(85,100))continue;
          #define LP(u,b) V(lerp(s->x[0],s->x[1],u)+QM(QM(px,qcos(b)),R),cy+QM(qsin(b),R),lerp(s->z[0],s->z[1],u)+QM(QM(pz,qcos(b)),R))
          mbMat=KM_BARK;mbQuadN(&mb,LP(u0,b0),LP(u1,b0),LP(u1,b1),LP(u0,b1),TX_BARK,bk,V(QM(px,qcos(bm)),qsin(bm),QM(pz,qcos(bm))),0);
          mbMat=0;mbQuadN(&mb,LP(u0,b0),LP(u1,b0),LP(u1,b1),LP(u0,b1),TX_PLANK,in,V(QM(-px,qcos(bm)),-qsin(bm),QM(-pz,qcos(bm))),0);
          #undef LP
        }
        if(i%4==2){q32 x,y,z;tSpanPt(s,(u0+u1)/2,&x,&y,&z);const int sd=(i/4)&1?1:-1;tLamp(x+QM(px*sd,QL(16,10)),y+QL(5,10),z+QM(pz*sd,QL(16,10)),QL(4,10),QI(1),QL(8,10),QL(2,10));
          tBlob(&mb,x+QM(px*sd,QL(17,10)),y+QL(35,100),z+QM(pz*sd,QL(17,10)),QL(35,100),QL(18,100),QL(35,100),6,3,0,i,TX_FLAT,kc(TX_FLAT,QI(120),QI(255),QI(210)),0,1);}}}
  }else if(C->type==TE_ZIP){ /* a post at each end; the cable sags between them */
    const Col3 pc=tcol(TX_BARK,T->bark,QL(9,10)),cb=kc(TX_FLAT,QI(60),QI(60),QI(64));
    for(int e=0;e<2;e++){const q32 ex=s->x[e]+QM((e?-ux:ux),QL(6,10)),ez=s->z[e]+QM((e?-uz:uz),QL(6,10)),ey=s->y[e];
      tBeam(&mb,V(ex,ey-QI(1),ez),V(ex,ey+QL(42,10),ez),QL(35,100),QL(3,10),TX_BARK,pc,KM_BARK);tBeam(&mb,V(ex-QM(px,QL(8,10)),ey+QL(39,10),ez-QM(pz,QL(8,10))),V(ex+QM(px,QL(8,10)),ey+QL(39,10),ez+QM(pz,QL(8,10))),QL(25,100),QL(25,100),TX_BARK,pc,KM_BARK);}
    const int n=24;for(int i=0;i<n;i++){const q32 u0=QI(i)/n,u1=QI((i+1))/n;
      tBeam(&mb,V(lerp(s->x[0],s->x[1],u0),lerp(s->y[0]+QL(34,10),s->y[1]+QL(26,10),u0)-QM(QM(s->sag*4,u0),(QI(1)-u0)),lerp(s->z[0],s->z[1],u0)),
                V(lerp(s->x[0],s->x[1],u1),lerp(s->y[0]+QL(34,10),s->y[1]+QL(26,10),u1)-QM(QM(s->sag*4,u1),(QI(1)-u1)),lerp(s->z[0],s->z[1],u1)),QL(6,100),QL(6,100),TX_FLAT,cb,0);}
  }else{ /* a vine: a knot of leaves high above where it hangs from */
    q32 ax=(s->x[0]+s->x[1])/2,az=(s->z[0]+s->z[1])/2;const q32 ay=maxd(s->y[0],s->y[1])+QI(30)+QM(QL(22,100),s->len);
    tBlob(&mb,ax,ay+QI(4),az,QI(9),QI(6),QI(9),10,5,QL(4,10),c*7,TX_LEAF,kc(TX_LEAF,QI(50),QI(120),QI(50)),KM_LAWN,0);
    for(int e=0;e<2;e++){q32 x,z;trAt(e?C->b:C->a,trRo(e?C->b:C->a,e?C->kb:C->ka)-QL(3,10),s->a[e],&x,&z);const q32 y=s->y[e];
      tBeam(&mb,V(x,y,z),V(x,y+QL(26,10),z),QL(22,100),QL(16,100),TX_BARK,tcol(TX_BARK,TT[e?C->b:C->a].bark,QL(8,10)),0);tLamp(x,y+QL(28,10),z,QL(5,10),QI(1),QL(4,10),QL(14,100));}
  }
  kAdd(&mb);
}
/* ---- elevators: a car on a rope up a guide shaft beside the trunk, calling at every ring ---- */
#define TLDW QL(35,10)   /* seconds at each stop */
#define TLV QI(11)   /* average speed between stops, m/s */
static void tLiftSetup(int t){
  TLift*L=&tlift[t];L->t=t;L->ns=0;L->sy[L->ns]=QL(2,10);L->stop[L->ns++]=-1;
  for(int k=0;k<TNL;k++)if(tHas(t,k)){L->sy[L->ns]=TLY[k];L->stop[L->ns++]=k;}
  trAt(t,trRc(t),L->a,&L->cx,&L->cz);
  L->per=0;for(int i=0;i<2*(L->ns-1);i++){const int a=i<L->ns-1?i:2*(L->ns-1)-i,b=i<L->ns-1?i+1:2*(L->ns-1)-i-1;L->per+=TLDW+maxd(QI(4),QD(qabs(L->sy[b]-L->sy[a]),TLV));}
  L->ph=QM(hash2(t,1,4441),L->per);L->y=L->py=L->sy[0];L->dock=0;
}
static q32 tLiftAt(const TLift*L,q32 time,int*dock,q32*left){
  q32 u=qmod(time+L->ph,L->per);
  for(int i=0;i<2*(L->ns-1);i++){const int a=i<L->ns-1?i:2*(L->ns-1)-i,b=i<L->ns-1?i+1:2*(L->ns-1)-i-1;const q32 M=maxd(QI(4),QD(qabs(L->sy[b]-L->sy[a]),TLV));
    if(u<TLDW){*dock=a;*left=TLDW-u;return L->sy[a];}u-=TLDW;
    if(u<M){*dock=-1;*left=0;const q32 e=QD(u,M),s=QM(QM(e,e),(QI(3)-2*e));return lerp(L->sy[a],L->sy[b],s);}u-=M;}
  *dock=0;*left=0;return L->sy[0];
}
static void tLiftBuild(int t){
  TLift*L=&tlift[t];const TTree*T=&TT[t];const q32 a=L->a,ox=qsin(a),oz=qcos(a),tx=qcos(a),tz=-qsin(a),rc=trRc(t),top=L->sy[L->ns-1];
  MB mb;mbInit(&mb,QI(32));const Col3 pk=tcol(TX_PLANK,T->wood,QL(95,100)),bk=tcol(TX_BARK,T->bark,QL(85,100)),ir=kc(TX_FLAT,QI(70),QI(66),QI(62));
  /* jetties out to the shaft, with a gate that only opens when the car is there */
  for(int i=1;i<L->ns;i++){const int k=L->stop[i];const q32 y=TLY[k],r0=trRo(t,k)-QL(4,10),r1=rc-QL(18,10);
    if(r1-r0>QL(5,100)){const q32 rm=(r0+r1)/2;q32 x,z;trAt(t,rm,a,&x,&z);kOBox(&mb,x,z,QL(18,10),(r1-r0)/2,a,y-QL(3,10),y,TX_PLANK,pk,KM_PARQ,1);
      for(int sd=-1;sd<=1;sd+=2)if(r1-r0>QL(6,10)){tBoxC(x+QM(tx*sd,QL(185,100)),z+QM(tz*sd,QL(185,100)),QL(8,100),(r1-r0)/2,a,y,y+QL(115,100));kOBox(&mb,x+QM(tx*sd,QL(185,100)),z+QM(tz*sd,QL(185,100)),QL(6,100),(r1-r0)/2,a,y+QI(1),y+QL(112,100),TX_PLANK,pk,0,0);}}
    q32 gx,gz;trAt(t,r1-QL(5,100),a,&gx,&gz);L->gate[i]=tBoxC(gx,gz,QL(18,10),QL(6,100),a,y,y+QL(12,10));}
  L->gate[0]=-1;
  /* guide rails, the beam and wheel at the top */
  for(int sd=-1;sd<=1;sd+=2){q32 x,z;trAt(t,rc+QL(195,100),a,&x,&z);x+=QM(tx*sd,QL(19,10));z+=QM(tz*sd,QL(19,10));tBeam(&mb,V(x,-QL(5,10),z),V(x,top+QI(9),z),QL(22,100),QL(22,100),TX_FLAT,ir,0);kCylCol(x,z,QL(15,100),-QL(5,10),top+QI(9));}
  {q32 x0,z0;trAt(t,QM(trR(t,top+QI(9)),QL(9,10)),a,&x0,&z0);tBeam(&mb,V(x0,top+QI(9),z0),V(L->cx+QM(ox,QL(22,10)),top+QI(9),L->cz+QM(oz,QL(22,10))),QL(7,10),QL(5,10),TX_BARK,bk,KM_BARK);
    const int st=mb.n;mbCyl(&mb,0,0,-QL(18,100),QL(18,100),QI(1),QI(1),14,TX_FLAT,kc(TX_FLAT,QI(120),QI(90),QI(50)),1);mbXf(&mb,st,mC(3,mT(L->cx,top+QL(82,10),L->cz),mRY(a),mRX(M_PI/2)));}
  kAdd(&mb);
  /* the car's own colliders, moved every frame */
  L->fl=tBoxC(L->cx,L->cz,QL(18,10),QL(18,10),a,0,QL(2,10));
  L->w[0]=tBoxC(L->cx+QM(ox,QL(175,100)),L->cz+QM(oz,QL(175,100)),QL(18,10),QL(7,100),a,QL(2,10),QL(13,10));
  L->w[1]=tBoxC(L->cx+QM(tx,QL(175,100)),L->cz+QM(tz,QL(175,100)),QL(7,100),QL(18,10),a,QL(2,10),QL(13,10));L->w[2]=tBoxC(L->cx-QM(tx,QL(175,100)),L->cz-QM(tz,QL(175,100)),QL(7,100),QL(18,10),a,QL(2,10),QL(13,10));
  L->w[3]=tBoxC(L->cx-QM(ox,QL(175,100)),L->cz-QM(oz,QL(175,100)),QL(18,10),QL(7,100),a,QI(-9999),QI(-9999));
}
static void tColY(int i,q32 y0,q32 y1){if(i>=0&&i<nKcol){kcol[i].y0=y0;kcol[i].y1=y1;}}
static void tLiftMove(TLift*L,q32 time){
  L->py=L->y;L->y=tLiftAt(L,time,&L->dock,&L->left);const q32 y=L->y;
  tColY(L->fl,y-QL(3,10),y);for(int i=0;i<3;i++)tColY(L->w[i],y,y+QL(13,10));
  if(L->dock>=0)tColY(L->w[3],QI(-9999),QI(-9999));else tColY(L->w[3],y,y+QL(13,10));
  for(int i=1;i<L->ns;i++){const q32 sy=L->sy[i];if(L->dock==i)tColY(L->gate[i],QI(-9999),QI(-9999));else tColY(L->gate[i],sy,sy+QL(12,10));}
}
/* ---- the spiral slide round the Mushroom Tower, from the branch ring to the floor ---- */
#define TSLK 1
static void tSlidePt(q32 u,q32*x,q32*y,q32*z,q32*a){const q32 an=tSlA+QM(QM(u,TSLT),TAU);*a=an;trAt(4,tSlR,an,x,z);*y=QL(35,100)+QM(QM((TLY[TSLK]-QL(35,100)),(QI(1)-u)),(QI(1)-QM(QM(QL(12,100),u),(QI(1)-u))));}
static void tSlideBuild(void){
  MB mb;mbInit(&mb,QI(32));const int n=150;const Col3 c1=kc(TX_FLAT,QI(236),QI(200),QI(60)),c2=kc(TX_FLAT,QI(220),QI(80),QI(60)),st=tcol(TX_BARK,TT[4].bark,QL(8,10));
  for(int i=0;i<n;i++){const q32 u0=QI(i)/n,u1=QI((i+1))/n;q32 x0,y0,z0,a0,x1,y1,z1,a1;tSlidePt(u0,&x0,&y0,&z0,&a0);tSlidePt(u1,&x1,&y1,&z1,&a1);
    const Col3 cc=(i/3)&1?c1:c2;
    #define SP(r,a,y) V(TT[4].x+QM(qsin(a),(r)),y,TT[4].z+QM(qcos(a),(r)))
    mbQuadN(&mb,SP(tSlR-QI(1),a0,y0+QL(15,100)),SP(tSlR+QI(1),a0,y0-QL(1,10)),SP(tSlR+QI(1),a1,y1-QL(1,10)),SP(tSlR-QI(1),a1,y1+QL(15,100)),TX_FLAT,cc,V(0,QI(1),0),1);
    mbQuadN(&mb,SP(tSlR+QI(1),a0,y0-QL(1,10)),SP(tSlR+QL(11,10),a0,y0+QI(1)),SP(tSlR+QL(11,10),a1,y1+QI(1)),SP(tSlR+QI(1),a1,y1-QL(1,10)),TX_FLAT,cc,V(-qsin(a0),0,-qcos(a0)),1);
    mbQuadN(&mb,SP(tSlR-QI(1),a0,y0+QL(15,100)),SP(tSlR-QL(105,100),a0,y0+QL(7,10)),SP(tSlR-QL(105,100),a1,y1+QL(7,10)),SP(tSlR-QI(1),a1,y1+QL(15,100)),TX_FLAT,cc,V(qsin(a0),0,qcos(a0)),1);
    if(i%8==4&&y0>QL(25,10)){tBeam(&mb,SP(QM(trR(4,y0-QI(2)),QL(95,100)),a0,y0-QL(35,10)),SP(tSlR,a0,y0-QL(15,100)),QL(4,10),QL(3,10),TX_BARK,st,KM_BARK);}
    #undef SP
  }
  {q32 x,z;const q32 r0=trRo(4,TSLK)-QL(4,10),r1=tSlR-QL(9,10);trAt(4,(r0+r1)/2,tSlA,&x,&z);const q32 y=TLY[TSLK];
    kOBox(&mb,x,z,QL(13,10),(r1-r0)/2,tSlA,y-QL(3,10),y,TX_PLANK,tcol(TX_PLANK,TT[4].wood,QI(1)),KM_PARQ,1);
    for(int sd=-1;sd<=1;sd+=2)tBoxC(x+QM(qcos(tSlA)*sd,QL(135,100)),z-QM(qsin(tSlA)*sd,QL(135,100)),QL(8,100),(r1-r0)/2,tSlA,y,y+QL(115,100));
    q32 ex,ez;trAt(4,r1+QL(1,10),tSlA,&ex,&ez);tLamp(ex,y+QL(22,10),ez,QI(1),QL(9,10),QL(4,10),QL(2,10));}
  kAdd(&mb);
}
/* ---- the synth racks: a wooden cabinet of modules under a brass horn ---- */
static void tRackBuild(MB*mb,q32 x,q32 y,q32 z,q32 yaw,const q32*wood){
  const q32 fx=qsin(yaw),fz=qcos(yaw);const Col3 wc=kc(TX_PLANK,wood[0],wood[1],wood[2]);
  kOBox(mb,x,z,QL(155,100),QL(34,100),yaw,y+QL(55,100),y+QL(245,100),TX_PLANK,wc,KM_PARQ,1);
  for(int sx=-1;sx<=1;sx+=2)for(int sz=-1;sz<=1;sz+=2)kOBox(mb,x+QM(qcos(yaw)*sx,QL(14,10))+QM(fx*sz,QL(25,100)),z-QM(qsin(yaw)*sx,QL(14,10))+QM(fz*sz,QL(25,100)),QL(7,100),QL(7,100),yaw,y,y+QL(56,100),TX_PLANK,wc,KM_PARQ,0);
  static const q32 MC[8][3]={{QI(60),QI(60),QI(70)},{QI(70),QI(50),QI(50)},{QI(50),QI(64),QI(74)},{QI(66),QI(66),QI(50)},{QI(50),QI(70),QI(56)},{QI(72),QI(56),QI(74)},{QI(58),QI(58),QI(58)},{QI(74),QI(62),QI(48)}};
  for(int m=0;m<8;m++){const q32 lx=-QL(14,10)+QL(175,1000)+m*QL(35,100);kOBox(mb,x+QM(qcos(yaw),lx)+QM(fx,QL(35,100)),z-QM(qsin(yaw),lx)+QM(fz,QL(35,100)),QL(165,1000),QL(15,1000),yaw,y+QL(62,100),y+QL(22,10),TX_FLAT,kc(TX_FLAT,MC[m][0],MC[m][1],MC[m][2]),KM_GILT,0);}
  kOBox(mb,x+QM(fx,QL(35,100)),z+QM(fz,QL(35,100)),QL(145,100),QL(15,1000),yaw,y+QL(224,100),y+QL(24,10),TX_FLAT,kc(TX_FLAT,QI(30),QI(30),QI(34)),0,0);
  kCyl(mb,x-QM(fx,QL(5,100)),z-QM(fz,QL(5,100)),y+QL(245,100),y+QL(29,10),QL(1,10),QL(1,10),8,TX_FLAT,kc(TX_FLAT,QI(200),QI(160),QI(70)),KM_GILT,0);
  kCyl(mb,x-QM(fx,QL(5,100)),z-QM(fz,QL(5,100)),y+QL(29,10),y+QL(37,10),QL(12,100),QL(8,10),14,TX_FLAT,kc(TX_FLAT,QI(220),QI(176),QI(80)),KM_GILT,0);
}
/* ---- the forest floor ---- */
static const TTree TFLOOR={TPX,TPZ,TPR,"THE MOSSY FLOOR",0,4,{QI(110),QI(90),QI(70)},{QI(60),QI(120),QI(60)},{QI(170),QI(140),QI(110)},{QI(150),QI(110),QI(200)}};
static int tFloorFree(q32 x,q32 z,q32 pad){
  for(int t=0;t<TRN;t++)if(hyp2(x-TT[t].x,z-TT[t].z)<trRc(t)+pad+QI(2))return 0;
  if(hyp2(x,z-TGZ)<QI(10)+pad)return 0;if(hyp2(x-TPX,QM((z-TPZ),QL(13,10)))<TPR+QI(4)+pad)return 0;if(hyp2(x,z)>QI(292))return 0;
  if(hyp2(x-track[TRN].x,z-track[TRN].z)<QI(4)+pad)return 0;
  /* under the slide, and the hollow log on the floor */
  if(hyp2(x-TT[4].x,z-TT[4].z)<tSlR+QI(3)+pad)return 0;if(qabs(x-QI(56))<QI(14)+pad&&qabs(z-QI(30))<QI(4)+pad)return 0;
  return 1;
}
static void tGround(void){
  const q32 CS=QI(12);
  for(int bz=0;bz<4;bz++)for(int bx=0;bx<4;bx++){MB mb;mbInit(&mb,QI(16));
    for(int jz=0;jz<13;jz++)for(int jx=0;jx<13;jx++){const q32 x0=QI(-312)+(bx*13+jx)*CS,z0=QI(-312)+(bz*13+jz)*CS;if(hyp2(x0+QI(6),z0+QI(6))>QI(335))continue;
      const int sub=hyp2(x0+QI(6)-TPX,QM((z0+QI(6)-TPZ),QL(13,10)))<TPR+QI(18)?4:1;const q32 d=CS/sub;
      for(int a=0;a<sub;a++)for(int b=0;b<sub;b++){const q32 ax=x0+b*d,az=z0+a*d,cx=ax+d,cz=az+d,mx=ax+d/2,mz=az+d/2;
        const q32 h00=trTerr(ax,az),h10=trTerr(cx,az),h11=trTerr(cx,cz),h01=trTerr(ax,cz),hm=(h00+h10+h11+h01)/4;
        q32 sh=QL(8,10)+QM(QL(3,10),vnoise(mx/20,mz/20,4451,0));int dark=0;for(int t=0;t<TRN;t++)if(hyp2(mx-TT[t].x,mz-TT[t].z)<QI(70))dark=1;if(dark)sh=QM(sh,QL(85,100));
        Col3 c;int tex,mat;if(hm<-QL(75,100)){c=kc(TX_DIRT,QI(96),QI(82),QI(58));tex=TX_DIRT;mat=KM_GRAVEL;}else{c=kc(TX_GRASS,72*sh,128*sh,58*sh);tex=TX_GRASS;mat=KM_LAWN;}
        mbMat=mat;mbTri(&mb,V(ax,h00,az),V(cx,h10,az),V(cx,h11,cz),tex,c,3,0,&(V3){{0,QI(1),0}},NULL);mbTri(&mb,V(ax,h00,az),V(cx,h11,cz),V(ax,h01,cz),tex,c,6,0,&(V3){{0,QI(1),0}},NULL);}}
    mbMat=0;kAdd(&mb);}
}
static void tFloor(void){
  uint32_t sd=4461;
  #define FR() (sd=sd*1664525u+1013904223u,u24unit(sd>>8))
  /* ordinary trees: tall for anywhere else, saplings here */
  {MB mb;mbInit(&mb,QI(32));int n=0;
    for(int i=0;i<400&&n<110;i++){const q32 a=QM(FR(),TAU),r=n<70?QI(250)+45*FR():QI(60)+190*FR(),x=QM(qsin(a),r),z=QM(qcos(a),r);if(!tFloorFree(x,z,QI(4)))continue;n++;
      const q32 h=QI(22)+18*FR(),y=trTerr(x,z),tr=QL(5,10)+QM(QL(3,10),FR());kCyl(&mb,x,z,y-QL(5,10),y+QM(h,QL(4,10)),tr,QM(tr,QL(7,10)),7,TX_BARK,kc(TX_BARK,QI(96),QI(70),QI(52)),KM_BARK,0);kCylCol(x,z,tr,y-QL(5,10),y+QM(h,QL(4,10)));
      if(FR()<QL(6,10)){const q32 q1=FR(),q2=FR();const Col3 lc=kc(TX_LEAF,QI(34)+20*q1,QI(86)+30*q2,QI(48));for(int c=0;c<3;c++)kCyl(&mb,x,z,y+QM(h,(QL(25,100)+QL(22,100)*c)),y+QM(h,(QL(55,100)+QL(2,10)*c)),QM(h,(QL(2,10)-QL(5,100)*c)),QL(2,10),9,TX_LEAF,lc,KM_LAWN,1);}
      else tBlob(&mb,x,y+QM(h,QL(62,100)),z,QM(h,QL(25,100)),QM(h,QL(22,100)),QM(h,QL(25,100)),9,5,QL(35,100),i,TX_LEAF,kc(TX_LEAF,QI(60)+40*FR(),QI(130),QI(50)),KM_LAWN,0);
      if(n%12==0){kAdd(&mb);mbInit(&mb,QI(32));}}
    kAdd(&mb);}
  /* giant mushrooms, some of them glowing underneath */
  {MB mb;mbInit(&mb,QI(32));int n=0;
    for(int i=0;i<300&&n<34;i++){const q32 x=(FR()-QL(5,10))*520,z=(FR()-QL(5,10))*520;if(!tFloorFree(x,z,QI(3)))continue;n++;
      const q32 h=QI(2)+6*FR(),y=trTerr(x,z),r=QL(25,100)+QM(QL(12,100),h);const int glow=FR()<QL(5,10);
      kCyl(&mb,x,z,y-QL(3,10),y+h,QM(r,QL(12,10)),r,9,TX_FLAT,kc(TX_FLAT,QI(232),QI(224),QI(204)),KM_CARVE,0);kCylCol(x,z,r,y-QL(3,10),y+h);
      const q32 q1=FR(),q2=FR();const Col3 cc=glow?kc(TX_FLAT,QI(80),QI(150)+80*q1,QI(220)):kc(TX_FLAT,QI(200)+40*q1,QI(90)+60*q2,QI(60));
      tBlob(&mb,x,y+h-QL(2,10),z,QM(r,QL(45,10)),QM(r,QL(22,10)),QM(r,QL(45,10)),12,4,QL(12,100),i,TX_FLAT,cc,KM_GILT,1);
      if(glow)for(int k=0;k<3;k++){const q32 b=k*QL(21,10);tLamp(x+QM(QM(qsin(b),r),QL(25,10)),y+h-QL(5,10),z+QM(QM(qcos(b),r),QL(25,10)),QL(4,10),QL(9,10),QI(1),QL(18,100));}}
    kAdd(&mb);}
  /* ferns and boulders */
  {MB mb;mbInit(&mb,QI(32));int n=0;
    for(int i=0;i<900&&n<220;i++){const q32 x=(FR()-QL(5,10))*560,z=(FR()-QL(5,10))*560;if(!tFloorFree(x,z,QI(1)))continue;n++;const q32 y=trTerr(x,z);
      if(n%9==0){const q32 r=QL(8,10)+QM(QL(18,10),FR());tBlob(&mb,x,y-QM(r,QL(3,10)),z,QM(r,QL(12,10)),r,r,8,5,QL(4,10),i,TX_CONC,kc(TX_CONC,QI(120),QI(124),QI(110)),KM_WSTONE,0);
        tBlob(&mb,x,y+QM(r,QL(55,100)),z,QM(r,QL(9,10)),QM(r,QL(35,100)),QM(r,QL(8,10)),8,3,QL(3,10),i+1,TX_LEAF,kc(TX_LEAF,QI(70),QI(140),QI(60)),KM_LAWN,1);kCylCol(x,z,r,y-QI(1),y+QM(r,QL(6,10)));continue;}
      const q32 q1=FR(),q2=FR();const Col3 fc=kc(TX_LEAF,QI(50)+30*q1,QI(120)+40*q2,QI(50));
      for(int f=0;f<5;f++){const q32 a=f*TAU/5+FR(),L=QL(8,10)+QM(QL(9,10),FR()),dx=qsin(a),dz=qcos(a);
        mbQuadN(&mb,V(x-QM(dz,QL(12,100)),y,z+QM(dx,QL(12,100))),V(x+QM(dz,QL(12,100)),y,z-QM(dx,QL(12,100))),V(x+QM(dx,L)+QM(dz,QL(3,10)),y+QM(QL(7,10),L),z+QM(dz,L)-QM(dx,QL(3,10))),V(x+QM(dx,L)-QM(dz,QL(3,10)),y+QM(QL(7,10),L),z+QM(dz,L)+QM(dx,QL(3,10))),TX_LEAF,fc,V(0,QI(1),0),1);}
      if(FR()<QL(35,100)){static const q32 FL[4][3]={{QL(5,10),QL(6,10),QI(1)},{QI(1),QL(5,10),QL(9,10)},{QL(6,10),QI(1),QL(8,10)},{QI(1),QL(9,10),QL(4,10)}};const q32*q=FL[QT((FR()*4))];tLamp(x,y+QL(5,10),z,q[0],q[1],q[2],QL(1,10));}
      if(n%40==0){kAdd(&mb);mbInit(&mb,QI(32));}}
    kAdd(&mb);}
  /* the hollow log lying on the floor: walk through it */
  {MB mb;mbInit(&mb,QI(32));const q32 x0=QI(42),x1=QI(70),zc=QI(30),R=QL(24,10),y=trTerr(QI(56),QI(30));const Col3 bk=kc(TX_BARK,QI(104),QI(80),QI(60)),in=kc(TX_PLANK,QI(130),QI(96),QI(66));
    for(int i=0;i<14;i++){const q32 u0=x0+(x1-x0)*i/14,u1=x0+(x1-x0)*(i+1)/14;
      for(int g=0;g<14;g++){const q32 b0=g*TAU/14,b1=(g+1)*TAU/14,bm=(b0+b1)/2;if(qsin(bm)<-QL(8,10))continue;
        mbMat=KM_BARK;mbQuadN(&mb,V(u0,y+QL(12,10)+QM(qsin(b0),R),zc+QM(qcos(b0),R)),V(u1,y+QL(12,10)+QM(qsin(b0),R),zc+QM(qcos(b0),R)),V(u1,y+QL(12,10)+QM(qsin(b1),R),zc+QM(qcos(b1),R)),V(u0,y+QL(12,10)+QM(qsin(b1),R),zc+QM(qcos(b1),R)),TX_BARK,bk,V(0,qsin(bm),qcos(bm)),0);
        mbMat=0;mbQuadN(&mb,V(u0,y+QL(12,10)+QM(QM(qsin(b0),R),QL(94,100)),zc+QM(QM(qcos(b0),R),QL(94,100))),V(u1,y+QL(12,10)+QM(QM(qsin(b0),R),QL(94,100)),zc+QM(QM(qcos(b0),R),QL(94,100))),V(u1,y+QL(12,10)+QM(QM(qsin(b1),R),QL(94,100)),zc+QM(QM(qcos(b1),R),QL(94,100))),V(u0,y+QL(12,10)+QM(QM(qsin(b1),R),QL(94,100)),zc+QM(QM(qcos(b1),R),QL(94,100))),TX_PLANK,in,V(0,-qsin(bm),-qcos(bm)),0);}
      if(i%3==1)tLamp((u0+u1)/2,y+QL(3,10),zc+(i&2?QL(15,10):-QL(15,10)),QL(4,10),QI(1),QL(7,10),QL(14,100));}
    for(int sd=-1;sd<=1;sd+=2)tBoxC(QI(56),zc+sd*QL(23,10),QI(14),QL(2,10),0,y-QI(1),y+QL(35,10));
    kAdd(&mb);}
  /* lily pads */
  {MB mb;mbInit(&mb,QI(32));for(int i=0;i<26;i++){const q32 a=QM(FR(),TAU),r=QM(qsqrt(FR()),(TPR-QI(4))),x=TPX+QM(qsin(a),r),z=TPZ+QD(QM(qcos(a),r),QL(13,10)),s=QL(5,10)+QM(QL(6,10),FR());
      tBlob(&mb,x,-QL(88,100),z,s,QL(4,100),s,8,2,QL(1,10),i,TX_LEAF,kc(TX_LEAF,QI(60),QI(140),QI(60)),0,1);if(i%5==0)tLamp(x,-QL(7,10),z,QI(1),QL(6,10),QL(9,10),QL(12,100));}
    kAdd(&mb);}
  #undef FR
}
/* ---- the network: rings and the floor are nodes; bridges, the log, vines, zips, stairs, lifts and the slide are edges ---- */
#define TGN (TRN*TNL)
#define TNN (TGN+1)
typedef struct{int from,to,type,id,a,b;q32 cost;}TEdge;
static TEdge tedge[192];static int nTE=0;
static void tEdge(int f,int t,int ty,int id,int a,int b,q32 cost){if(nTE<192)tedge[nTE++]=(TEdge){f,t,ty,id,a,b,cost};}
static void tGraph(void){
  nTE=0;
  for(int c=0;c<TNC;c++){const TConn*C=&TCON[c];const int na=C->a*TNL+C->ka,nb=C->b*TNL+C->kb;const q32 L=tspan[c].len;
    if(C->type==TE_ZIP)tEdge(na,nb,TE_ZIP,c,0,1,QM(L,QL(3,10)));
    else{const q32 k=C->type==TE_VINE?QL(6,10):QI(1);tEdge(na,nb,C->type,c,0,1,QM(L,k)+QI((C->type==TE_VINE?12:0)));tEdge(nb,na,C->type,c,1,0,QM(L,k)+QI((C->type==TE_VINE?12:0)));}}
  for(int t=0;t<TRN;t++){tEdge(TGN,t*TNL,TE_STAIR,t,0,0,QI(45));tEdge(t*TNL,TGN,TE_STAIR,t,1,0,QI(45));
    const TLift*L=&tlift[t];for(int i=0;i+1<L->ns;i++){const int n0=i?t*TNL+L->stop[i]:TGN,n1=t*TNL+L->stop[i+1];const q32 c=QI(25)+QM(qabs(L->sy[i+1]-L->sy[i]),QL(6,10));
      tEdge(n0,n1,TE_LIFT,t,i,i+1,c);tEdge(n1,n0,TE_LIFT,t,i+1,i,c);}}
  tEdge(4*TNL+TSLK,TGN,TE_SLIDE,0,0,0,QI(50));
}
/* where an edge starts (s=0) and ends (s=1) */
static void tPort(const TEdge*e,int s,q32*x,q32*y,q32*z){
  switch(e->type){
  case TE_BRIDGE:case TE_LOG:case TE_VINE:case TE_ZIP:{const int d=s?e->b:e->a;const TSpan*p=&tspan[e->id];*x=p->x[d];*y=p->y[d];*z=p->z[d];return;}
  case TE_STAIR:{const int t=e->id,top=(e->a==0)==(s==1);const q32 rsm=trRsi(t)+QL(16,10),da=QD(QL(75,100),rsm);trAt(t,rsm,top?tStairA[t]:tStairA[t]-TNS*da+QM(da,QL(5,10)),x,z);*y=top?TLY[0]:0;return;}
  case TE_LIFT:{const TLift*L=&tlift[e->id];const int st=s?e->b:e->a;trAt(e->id,trRc(e->id)-QL(24,10),L->a,x,z);*y=st?L->sy[st]:0;return;}
  default:if(!s){trAt(4,tSlR-QL(14,10),tSlA,x,z);*y=TLY[TSLK];}else{q32 a;tSlidePt(QI(1),x,y,z,&a);*x+=qcos(a)*3;*z-=qsin(a)*3;*y=trTerr(*x,*z);}return;
  }
}
static q32 tPathCost=0;
static int tPath(int from,int to,int*out,int max){
  q32 dist[TNN];int prev[TNN],done[TNN];for(int i=0;i<TNN;i++){dist[i]=QHUGE;prev[i]=-1;done[i]=0;}dist[from]=0;
  for(;;){int u=-1;for(int i=0;i<TNN;i++)if(!done[i]&&dist[i]<QHUGE&&(u<0||dist[i]<dist[u]))u=i;if(u<0||u==to)break;done[u]=1;
    for(int e=0;e<nTE;e++)if(tedge[e].from==u){const q32 nd=dist[u]+tedge[e].cost;if(nd<dist[tedge[e].to]){dist[tedge[e].to]=nd;prev[tedge[e].to]=e;}}}
  if(from!=to&&prev[to]<0)return -1;
  tPathCost=dist[to];
  int n=0,tmp[64];for(int v=to;v!=from&&n<64;v=tedge[prev[v]].from)tmp[n++]=prev[v];if(n>max)return -1;
  for(int i=0;i<n;i++)out[i]=tmp[n-1-i];return n;
}
/* ---- the creatures ---- */
enum{WK_WALK,WK_GWALK,WK_LIFT,WK_VINE,WK_ZIP,WK_SLIDE,WK_TRADE,WK_HOME};
typedef struct{q32 x,y,z;uint8_t k;int8_t a,b;int16_t id;}TWp;
#define TWPN 420
enum{CK_BLOOMP,CK_SNOOT,CK_MOTH,CK_FROG,CK_TWIG,CK_SNAIL,CK_N};
static const char*const CKN[CK_N]={"bloomp","snoot","mothkin","puddlefrog","twiglet","housesnail"};
static const char*const CKHI[CK_N]={"Bloop bloop!","Hrrnk! Hello!","Oh! A visitor!","Ribbit and hello!","Creak creak, hello!","Slowly but surely, hello!"};
typedef struct{
  int kind,house,node,item,carry,partner,state,nwp,wi,sub,slot;
  q32 x,y,z,sx,sy,sz,yaw,ph,spd,timer,sayT,giftCD,rideT,hop;
  q32 c1[3],c2[3];char name[16],say[140];
  TWp wp[TWPN];
}TCrit;
#define TNCR 48
static TCrit tcr[TNCR];static int nTC=0,tTrades=0;
static int tHouseNode(int h){return thouse[h].k<0?TGN:thouse[h].t*TNL+thouse[h].k;}
static void tDoor(int h,q32*x,q32*y,q32*z){const THouse*H=&thouse[h];const q32 dd=H->k<0?QI(5):QL(29,10);*x=H->x-QM(qsin(H->a),dd);*z=H->z-QM(qcos(H->a),dd);*y=H->k<0?trTerr(*x,*z):H->y;}
static const char*tHouseWhere(int h){return thouse[h].k<0?"the Mirror Pond":TT[thouse[h].t].n;}
static int tAdd(TCrit*c,q32 x,q32 y,q32 z,int k,int a,int b,int id){if(c->nwp>=TWPN-1)return 0;c->wp[c->nwp++]=(TWp){x,y,z,(uint8_t)k,(int8_t)a,(int8_t)b,(int16_t)id};return 1;}
static q32 tRw(int t,int k){const q32 rt=trR(t,TLY[k]);return k==0?mind(rt+QL(26,10),trRsi(t)-QL(9,10)):rt+QL(26,10);}
static void tWalkRing(TCrit*c,int t,int k,q32 px,q32 pz,q32 qx,q32 qy,q32 qz){
  const q32 rw=tRw(t,k),y=TLY[k],ap=trAng(t,px,pz),aq=trAng(t,qx,qz),rp=hyp2(px-TT[t].x,pz-TT[t].z),rq=hyp2(qx-TT[t].x,qz-TT[t].z);q32 x,z;
  if(qabs(rp-rw)>QL(4,10)){trAt(t,rw,ap,&x,&z);tAdd(c,x,y,z,WK_WALK,0,0,0);}
  const q32 d=wrapA(aq-ap);const int n=QT(qceil(QM(qabs(d),rw)/3));for(int i=1;i<n;i++){trAt(t,rw,ap+d*i/n,&x,&z);tAdd(c,x,y,z,WK_WALK,0,0,0);}
  if(qabs(rq-rw)>QL(4,10)){trAt(t,rw,aq,&x,&z);tAdd(c,x,y,z,WK_WALK,0,0,0);}
  tAdd(c,qx,qy,qz,WK_WALK,0,0,0);
}
static int tNearTree(q32 x,q32 z){for(int t=0;t<TRN;t++)if(hyp2(x-TT[t].x,z-TT[t].z)<TT[t].r0*2+QL(15,10))return t;return -1;}
static void tWalkGround(TCrit*c,q32 px,q32 pz,q32 qx,q32 qz){
  const int ta=tNearTree(px,pz),tb=tNearTree(qx,qz);q32 x,z;
  if(ta>=0&&ta==tb){const q32 R=TT[ta].r0*2+QI(2),ap=trAng(ta,px,pz),aq=trAng(ta,qx,qz),d=wrapA(aq-ap);const int n=QT(qceil(QM(qabs(d),R)/4));
    trAt(ta,R,ap,&x,&z);tAdd(c,x,0,z,WK_GWALK,0,0,0);for(int i=1;i<=n;i++){trAt(ta,R,ap+d*i/n,&x,&z);tAdd(c,x,0,z,WK_GWALK,0,0,0);}
    tAdd(c,qx,0,qz,WK_GWALK,0,0,0);return;}
  q32 cx=px,cz=pz,ex=qx,ez=qz;
  if(ta>=0){trAt(ta,TT[ta].r0*2+QI(2),trAng(ta,px,pz),&cx,&cz);tAdd(c,cx,0,cz,WK_GWALK,0,0,0);}
  if(tb>=0)trAt(tb,TT[tb].r0*2+QI(2),trAng(tb,qx,qz),&ex,&ez);
  for(int it=0;it<6;it++){ /* step round trees and the pond */
    const q32 dx=ex-cx,dz=ez-cz,L=hyp2(dx,dz);if(L<QI(1))break;int hit=-1;q32 bt=QHUGE,hx=0,hz=0,hr=0;
    for(int o=0;o<=TRN;o++){const q32 ox=o<TRN?TT[o].x:TPX,oz=o<TRN?TT[o].z:TPZ,R=o<TRN?TT[o].r0*2+QI(2):TPR+QI(4);
      if(o==ta||o==tb)continue;const q32 u=clampd(QD((QM((ox-cx),dx)+QM((oz-cz),dz)),(QM(L,L))),0,QI(1)),qx2=cx+QM(dx,u),qz2=cz+QM(dz,u);
      if(hyp2(qx2-ox,qz2-oz)<R&&QM(u,L)<bt&&u>QL(1,100)&&u<QL(99,100)){bt=QM(u,L);hit=o;hx=ox;hz=oz;hr=R;}}
    if(hit<0)break;
    const q32 u=QD((QM((hx-cx),dx)+QM((hz-cz),dz)),(QM(L,L))),qx2=cx+QM(dx,u),qz2=cz+QM(dz,u);q32 nx=qx2-hx,nz=qz2-hz,nl=hyp2(nx,nz);if(nl<QL(1,10)){nx=QD(-dz,L);nz=QD(dx,L);nl=QI(1);}
    cx=hx+QM(QD(nx,nl),(hr+QI(3)));cz=hz+QM(QD(nz,nl),(hr+QI(3)));tAdd(c,cx,0,cz,WK_GWALK,0,0,0);}
  if(tb>=0)tAdd(c,ex,0,ez,WK_GWALK,0,0,0);
  tAdd(c,qx,0,qz,WK_GWALK,0,0,0);
}
static void tWalkOn(TCrit*c,int node,q32 px,q32 pz,q32 qx,q32 qy,q32 qz){
  if(node==TGN)tWalkGround(c,px,pz,qx,qz);else tWalkRing(c,node/TNL,node%TNL,px,pz,qx,qy,qz);}
static void tTraverse(TCrit*c,const TEdge*e){
  q32 x,y,z;
  switch(e->type){
  case TE_BRIDGE:case TE_LOG:{const TSpan*s=&tspan[e->id];const int n=QT(qceil(QD(s->len,QL(25,10))));for(int i=1;i<=n;i++){const q32 u=e->a?QI(1)-QI(i)/n:QI(i)/n;tSpanPt(s,u,&x,&y,&z);tAdd(c,x,y,z,WK_WALK,0,0,0);}break;}
  case TE_STAIR:{const int t=e->id;const q32 rsm=trRsi(t)+QL(16,10),da=QD(QL(75,100),rsm),a0=tStairA[t]-TNS*da+QM(da,QL(5,10));
    for(int j=0;j<=TNS;j+=4){const int jj=e->a==0?j:TNS-j;trAt(t,rsm,a0+jj*da,&x,&z);tAdd(c,x,jj*QL(25,100),z,WK_WALK,0,0,0);}break;}
  case TE_LIFT:tPort(e,1,&x,&y,&z);tAdd(c,x,y,z,WK_LIFT,e->a,e->b,e->id);break;
  case TE_VINE:tPort(e,1,&x,&y,&z);tAdd(c,x,y,z,WK_VINE,e->a,0,e->id);break;
  case TE_ZIP:tPort(e,1,&x,&y,&z);tAdd(c,x,y,z,WK_ZIP,0,0,e->id);break;
  default:tPort(e,1,&x,&y,&z);tAdd(c,x,y,z,WK_SLIDE,0,0,0);break;
  }
}
static int tRoute(TCrit*c,int house,int kind){
  int path[48];const int n=tPath(c->node,tHouseNode(house),path,48);if(n<0)return 0;
  c->nwp=0;c->wi=0;c->sub=0;q32 px=c->x,pz=c->z;int node=c->node;
  for(int i=0;i<n;i++){const TEdge*e=&tedge[path[i]];q32 sx,sy,sz;tPort(e,0,&sx,&sy,&sz);tWalkOn(c,node,px,pz,sx,sy,sz);tTraverse(c,e);
    q32 ex,ey,ez;tPort(e,1,&ex,&ey,&ez);px=ex;pz=ez;node=e->to;}
  q32 dx,dy,dz;tDoor(house,&dx,&dy,&dz);tWalkOn(c,node,px,pz,dx,dy,dz);
  if(!tAdd(c,dx,dy,dz,kind,0,0,house))return 0;
  c->sx=c->x;c->sy=c->y;c->sz=c->z;return 1;
}
/* rides, shared by the creatures and you: where you are at u in 0..1 */
static q32 tVineDur(int c){return QL(22,10)+tspan[c].len/45;}
static void tVinePos(int c,int dir,q32 u,q32*x,q32*y,q32*z){
  const TSpan*s=&tspan[c];const q32 e=QL(5,10)-QM(QL(5,10),qcos(QM(M_PI,clampd(u,0,QI(1))))),w=dir?QI(1)-e:e;
  *x=lerp(s->x[0],s->x[1],w);*z=lerp(s->z[0],s->z[1],w);*y=lerp(s->y[0],s->y[1],w)-QM(s->sag,qsin(QM(M_PI,w)))+QL(5,100);}
static void tVineAnchor(int c,q32*x,q32*y,q32*z){const TSpan*s=&tspan[c];*x=(s->x[0]+s->x[1])/2;*z=(s->z[0]+s->z[1])/2;*y=maxd(s->y[0],s->y[1])+QI(30)+QM(QL(22,100),s->len);}
static q32 tZipDur(int c){return QL(25,10)+tspan[c].len/20;}
static void tZipCable(int c,q32 u,q32*x,q32*y,q32*z){const TSpan*s=&tspan[c];*x=lerp(s->x[0],s->x[1],u);*z=lerp(s->z[0],s->z[1],u);*y=lerp(s->y[0]+QL(34,10),s->y[1]+QL(26,10),u)-QM(QM(s->sag*4,u),(QI(1)-u));}
static void tZipPos(int c,q32 t,q32*x,q32*y,q32*z){const q32 u=qpow(clampd(QD(t,tZipDur(c)),0,QI(1)),QL(14,10));tZipCable(c,u,x,y,z);*y-=QL(225,100);}
#define TSLD QI(13)
static void tSlidePos(q32 t,q32*x,q32*y,q32*z,q32*a){const q32 u=clampd(QD(t,TSLD),0,QI(1));tSlidePt(u,x,y,z,a);*y+=QL(2,10);}
/* who lives where */
static const char*const TNAMES[]={"Pim","Wobble","Tansy","Bramble","Fennick","Quill","Mopsy","Nib","Juniper","Bobbin","Clover","Pip","Hazel","Tumble","Fig","Moss",
  "Wren","Button","Dandy","Sorrel","Pudding","Twill","Nettle","Marlo","Bimble","Acorn","Lark","Puddle","Thimble","Basil","Kip","Willow",
  "Noodle","Fern","Biscuit","Rumble","Plum","Sprig","Loam","Toffee","Burdock","Minnow","Pebble","Dew","Hob","Saffy","Gumdrop","Ozzie"};
static void tCritsInit(void){
  nTC=0;uint32_t sd=4471;
  #define CR() (sd=sd*1664525u+1013904223u,u24unit(sd>>8))
  for(int h=0;h<nTH&&nTC<TNCR;h++)for(int r=0;r<(h%3==0?2:1)&&nTC<TNCR;r++){TCrit*c=&tcr[nTC];memset(c,0,sizeof*c);
    c->kind=thouse[h].k<0?(r?CK_FROG:CK_SNAIL):QT((CR()*CK_N));if(c->kind>=CK_N)c->kind=CK_N-1;
    c->house=h;c->node=tHouseNode(h);c->item=c->carry=thouse[h].item;c->state=0;c->timer=QI(1)+CR()*14;c->slot=nTC%4;
    tDoor(h,&c->x,&c->y,&c->z);c->yaw=thouse[h].a+M_PI;c->spd=c->kind==CK_SNAIL?QL(9,10):QL(16,10)+QM(QL(8,10),CR());c->ph=QM(CR(),TAU);
    static const q32 PAL[12][3]={{QI(1),QL(55,100),QL(6,10)},{QL(55,100),QL(8,10),QI(1)},{QI(1),QL(85,100),QL(4,10)},{QL(6,10),QL(95,100),QL(55,100)},{QL(85,100),QL(6,10),QI(1)},{QI(1),QL(65,100),QL(3,10)},{QL(4,10),QL(85,100),QL(8,10)},{QL(95,100),QL(95,100),QL(9,10)},{QL(7,10),QL(5,10),QL(35,100)},{QL(95,100),QL(45,100),QL(45,100)},{QL(5,10),QL(6,10),QL(95,100)},{QL(75,100),QL(9,10),QL(4,10)}};
    const int p=QT((CR()*12))%12,q=(p+3+QT((CR()*6)))%12;for(int k=0;k<3;k++){c->c1[k]=PAL[p][k];c->c2[k]=PAL[q][k];}
    if(c->kind==CK_TWIG){c->c1[0]=QL(55,100);c->c1[1]=QL(4,10);c->c1[2]=QL(26,100);}if(c->kind==CK_FROG){c->c1[0]=QL(35,100)+QM(QL(2,10),CR());c->c1[1]=QL(75,100);c->c1[2]=QL(35,100);}
    snprintf(c->name,sizeof c->name,"%s",TNAMES[nTC%(int)(sizeof TNAMES/sizeof TNAMES[0])]);nTC++;}
  #undef CR
}
static void tChime(q32 x,q32 y,q32 z,int area,int deg){
  const q32 d=hyp3(x-PL.x,y-PL.y,z-PL.z);if(d>QI(40))return;const q32 g=QM(QL(5,100),(QI(1)-d/40)),pan=QM(clampd(qsin(qatan2(x-PL.x,z-PL.z)-PL.yaw),QI(-1),QI(1)),QL(7,10));
  const q32 f=440*qpow(QI(2),QD(QI((msNote(&MS[area],deg)+12-69)),QI(12)));sndTone(0,QL(6,10),OSC_SINE,f,f,g,pan,0);sndTone(QL(12,100),QL(7,10),OSC_SINE,QM(f,QL(15,10)),QM(f,QL(15,10)),QM(g,QL(7,10)),pan,0);}
static void tCritSay(TCrit*c,const char*s){snprintf(c->say,sizeof c->say,"%s",s);c->sayT=QI(4);}
static void tCritUpdate(TCrit*c,q32 dt){
  c->sayT-=dt;c->giftCD-=dt;c->hop=maxd(0,c->hop-dt*2);
  if(c->state==0){c->timer-=dt;if(c->timer>0)return;
    /* most trips are to a neighbour not too far off; now and then a long journey */
    int best=-1;q32 bc=QHUGE;const int far=frand()<QL(25,100);int tmp[48];
    for(int tries=0;tries<5;tries++){const int p=QT((frand()*nTH))%nTH;if(p==c->house||thouse[p].item==c->item)continue;
      if(tPath(c->node,tHouseNode(p),tmp,48)<0)continue;const q32 cost=far?-tPathCost:tPathCost;if(cost<bc){bc=cost;best=p;}}
    if(best>=0&&tRoute(c,best,WK_TRADE)){c->partner=best;c->state=1;c->carry=c->item;return;}
    c->timer=QI(3);return;}
  if(c->wi>=c->nwp){c->state=0;c->timer=QI(5);return;}
  TWp*w=&c->wp[c->wi];
  #define NEXTWP() do{c->wi++;c->sub=0;c->sx=c->x;c->sy=c->y;c->sz=c->z;}while(0)
  switch(w->k){
  case WK_WALK:case WK_GWALK:{
    const q32 dx=w->x-c->x,dz=w->z-c->z,d=hyp2(dx,dz),st=QM(c->spd,dt);
    if(d>QL(1,10000))c->yaw=qatan2(dx,dz);c->ph+=QM(st,QL(32,10));
    if(d<=st){c->x=w->x;c->z=w->z;c->y=w->k==WK_GWALK?trTerr(c->x,c->z):w->y;NEXTWP();}
    else{c->x+=QM(QD(dx,d),st);c->z+=QM(QD(dz,d),st);if(w->k==WK_GWALK)c->y=trTerr(c->x,c->z);else{const q32 tot=hyp2(w->x-c->sx,w->z-c->sz);c->y=tot>QL(1,1000)?lerp(c->sy,w->y,QI(1)-QD(d,tot)):w->y;}}
    break;}
  case WK_LIFT:{TLift*L=&tlift[w->id];const q32 ox=QM(qcos(L->a),((c->slot&1)?QL(7,10):-QL(7,10))),oz=QM(-qsin(L->a),((c->slot&1)?QL(7,10):-QL(7,10))),fx=QM(qsin(L->a),((c->slot&2)?QL(6,10):-QL(6,10))),fz=QM(qcos(L->a),((c->slot&2)?QL(6,10):-QL(6,10)));
    if(c->sub==0){if(L->dock==w->a&&L->left>QL(8,10))c->sub=1;else break;}
    if(c->sub==1){const q32 tx=L->cx+ox+fx,tz=L->cz+oz+fz;const q32 dx=tx-c->x,dz=tz-c->z,d=hyp2(dx,dz);
      if(d>QL(5,100)&&L->dock>=0){c->x+=QM(QD(dx,d),mind(d,QM(c->spd,dt)));c->z+=QM(QD(dz,d),mind(d,QM(c->spd,dt)));c->ph+=QM(QM(c->spd,dt),QL(32,10));c->yaw=qatan2(dx,dz);}else{c->x=tx;c->z=tz;}
      c->y=L->y;if(L->dock==w->b){w->k=WK_WALK;c->sub=0;c->sx=c->x;c->sy=c->y;c->sz=c->z;}}
    break;}
  case WK_VINE:{TVineS*v=&tvine[w->id];
    if(c->sub==0){if(v->busy||v->swT>0)break;if(v->side!=w->a){v->swT=tVineDur(w->id);break;}v->busy=1;c->sub=1;c->rideT=0;if(frand()<QL(5,10))tCritSay(c,"Wheeeee!");}
    c->rideT+=dt;const q32 u=QD(c->rideT,tVineDur(w->id));tVinePos(w->id,w->a,u,&c->x,&c->y,&c->z);c->y-=0;c->yaw=qatan2(tspan[w->id].x[1-w->a]-tspan[w->id].x[w->a],tspan[w->id].z[1-w->a]-tspan[w->id].z[w->a]);
    if(u>=QI(1)){v->side=1-w->a;v->busy=0;NEXTWP();}break;}
  case WK_ZIP:{if(c->sub==0){c->sub=1;c->rideT=0;}c->rideT+=dt;tZipPos(w->id,c->rideT,&c->x,&c->y,&c->z);c->yaw=qatan2(tspan[w->id].x[1]-tspan[w->id].x[0],tspan[w->id].z[1]-tspan[w->id].z[0]);
    if(c->rideT>=tZipDur(w->id)){c->x=w->x;c->y=w->y;c->z=w->z;NEXTWP();}break;}
  case WK_SLIDE:{if(c->sub==0){c->sub=1;c->rideT=0;}c->rideT+=dt;q32 a;tSlidePos(c->rideT,&c->x,&c->y,&c->z,&a);c->yaw=a+M_PI/2;
    if(c->rideT>=TSLD){c->x=w->x;c->z=w->z;c->y=trTerr(c->x,c->z);NEXTWP();}break;}
  case WK_TRADE:{if(c->sub==0){c->sub=1;c->timer=QI(4);c->hop=QI(1);const int area=thouse[w->id].k<0?TRN:thouse[w->id].t;tChime(c->x,c->y,c->z,area,c->kind+2);tTrades++;
      char b[140];snprintf(b,sizeof b,"%s for %s? A lovely swap!",TIN[c->item],TIN[thouse[w->id].item]);tCritSay(c,b);c->yaw=thouse[w->id].a;}
    c->timer-=dt;if(c->timer<=QI(2)&&c->carry==c->item){c->carry=thouse[w->id].item;c->hop=QI(1);}
    if(c->timer<=0){c->node=tHouseNode(w->id);if(!tRoute(c,c->house,WK_HOME)){tDoor(c->house,&c->x,&c->y,&c->z);c->node=tHouseNode(c->house);c->state=0;c->timer=QI(8);}}
    break;}
  default:c->state=0;c->timer=QI(6)+12*frand();c->node=tHouseNode(c->house);c->carry=c->item;break;
  }
  #undef NEXTWP
}
/* ---- each area's patch to start with ---- */
static const q32 TPRE[TRN+1][MP_N]={ /* VOL TEMPO ROOT SCALE WAVE OCT DENS CUT RES DEC LRATE LDEPTH LDEST ECHO FB DRONE KNOCK */
  {QL(7,10),QL(45,100),QL(2,10),QL(5,100),QL(3,10),QL(6,10),QL(62,100),QL(5,10),QL(35,100),QL(3,10),QL(25,100),QL(35,100),QL(1,10),QL(35,100),QL(45,100),QL(25,100),QL(55,100)},  /* Grandmother: a busy market jingle */
  {QL(6,10),QL(28,100),QL(45,100),QL(5,10),QL(9,10),QL(6,10),QL(42,100),QL(62,100),QL(2,10),QL(65,100),QL(12,100),QL(25,100),QL(5,10),QL(55,100),QL(62,100),QL(2,10),QL(12,100)},  /* Lantern Oak: lydian bells */
  {QL(75,100),QL(22,100),QL(6,10),QL(35,100),QL(1,10),QL(35,100),QL(5,10),QL(4,10),QL(3,10),QL(55,100),QL(18,100),QL(7,10),QL(5,10),QL(45,100),QL(55,100),QL(55,100),QL(25,100)},  /* Mossbell: soft dorian, drifting left and right */
  {QL(55,100),QL(68,100),QL(3,10),QL(78,100),QL(7,10),QL(35,100),QL(7,10),QL(32,100),QL(55,100),QL(18,100),QL(55,100),QL(4,10),QL(1,10),QL(25,100),QL(35,100),QL(15,100),QL(75,100)},  /* Honeycomb: buzzy squares, busy knocks */
  {QL(55,100),QL(4,10),QL(1,10),QL(93,100),QL(5,10),QL(1,10),QL(55,100),QL(35,100),QL(75,100),QL(35,100),QL(2,10),QL(65,100),QL(1,10),QL(35,100),QL(5,10),QL(6,10),QL(45,100)},  /* Mushroom Tower: low resonant saw, hirajoshi */
  {QL(6,10),QL(35,100),QL(7,10),QL(65,100),QL(1,10),QL(85,100),QL(4,10),QL(7,10),QL(2,10),QL(5,10),QL(55,100),QL(12,100),QL(3,10),QL(5,10),QL(55,100),QL(25,100),QL(2,10)},  /* Whistling Pine: whistles in whole tones */
  {QL(6,10),QL(8,100),QL(35,100),QL(2,10),QL(9,10),QL(6,10),QL(35,100),QL(6,10),QL(25,100),QL(85,100),QL(8,100),QL(3,10),QL(9,10),QL(7,10),QL(75,100),QL(45,100),QL(5,100)},  /* Stargazer: slow bells, a long echo */
  {QL(65,100),QL(55,100),QL(55,100),QL(5,100),QL(3,10),QL(85,100),QL(55,100),QL(65,100),QL(3,10),QL(25,100),QL(35,100),QL(3,10),QL(7,10),QL(35,100),QL(4,10),QL(1,10),QL(45,100)},  /* Blossom Elm: bright and bouncy */
  {QL(7,10),QL(3,10),QL(15,100),QL(35,100),QL(1,10),QL(35,100),QL(3,10),QL(45,100),QL(4,10),QL(6,10),QL(1,10),QL(4,10),QL(1,10),QL(4,10),QL(5,10),QL(6,10),QL(35,100)}}; /* the floor: frogs and a drone */
static const char*const TSN[TRN+1]={"GRANDMOTHER","LANTERN OAK","MOSSBELL","HONEYCOMB","MUSHROOM TOWER","WHISTLING PINE","STARGAZER","BLOSSOM ELM","MOSSY FLOOR"};
static const char*trAreaName(int a){return a<TRN?TT[a].n:"THE MOSSY FLOOR";}
/* ---- build everything ---- */
static void trBuild(void){
  if(trBuilt)return;trBuilt=1;kCols();
  memset(ntres,0,sizeof ntres);nTH=0;nTL=0;
  tSpans();
  for(int c=0;c<TNC;c++){const TConn*C=&TCON[c];const q32 w=C->type==TE_BRIDGE||C->type==TE_LOG?QL(17,10):QL(13,10);
    tReserve(C->a,C->ka,tspan[c].a[0],QD(w,trRo(C->a,C->ka)));tReserve(C->b,C->kb,tspan[c].a[1],QD(w,trRo(C->b,C->kb)));}
  for(int t=0;t<TRN;t++){ /* the lift takes the angle clear on every ring */
    q32 best=0,bc=-QHUGE;for(int i=0;i<180;i++){const q32 a=i*TAU/180;q32 c=tClear(t,TNL,a,QL(25,100));
      for(int k=0;k<TNL;k++)if(tHas(t,k))c=mind(c,tClear(t,k,a,QD(QL(24,10),trRo(t,k))));if(c>bc){bc=c;best=a;}}
    tlift[t].a=best;for(int k=0;k<TNL;k++)tReserve(t,k,best,QD(QL(25,10),trRo(t,k)));tReserve(t,TNL,best,QL(3,10));
    /* the root stair: its top needs a clear arc on the low ring, its whole sweep on the floor */
    const q32 rsm=trRsi(t)+QL(16,10),da=QD(QL(75,100),rsm);bc=-QHUGE;
    for(int i=0;i<180;i++){const q32 a=i*TAU/180,c=mind(tClear(t,0,a-6*da,6*da+QL(8,100)),tClear(t,TNL,a-TNS*da/2,TNS*da/2+QL(12,100)));if(c>bc){bc=c;best=a;}}
    tStairA[t]=best;tReserve(t,0,best-6*da,6*da+QL(1,10));tReserve(t,TNL,best-TNS*da/2,TNS*da/2+QL(15,100));}
  { /* the slide leaves the branch ring of the Mushroom Tower where no bridge follows it round */
    q32 best=0,bm=-QHUGE;for(int i=0;i<180;i++){const q32 a=i*TAU/180;q32 m=QHUGE;
      for(int r=0;r<ntres[4][TSLK];r++){const q32 d=wrapA(tres[4][TSLK][r][0]-a),hw=tres[4][TSLK][r][1];m=mind(m,d<0?-QL(3,10)-hw-d:d>QL(95,100)+hw?d-QL(95,100)-hw:QI(-1));}
      if(m>bm){bm=m;best=a;}}
    tSlA=best;tSlR=trRc(4)+QL(46,10);tReserve(4,TSLK,best,QD(QL(16,10),trRo(4,TSLK)));}
  for(int t=0;t<TRN;t++){const q32 rt=trR(t,TLY[0]),a=tFree(t,0,QD(QL(19,10),(rt+QL(12,10)))+QL(3,100),t*QL(17,10));tReserve(t,0,a,QD(QL(19,10),(rt+QL(12,10)))+QL(3,100));
    trAt(t,rt+QL(125,100),a,&track[t].x,&track[t].z);track[t].y=TLY[0];track[t].yaw=a;track[t].area=t;}
  track[TRN]=(TRack){QI(8),0,TGZ+QI(7),-M_PI/2,TRN};
  /* houses: up to five round each ring */
  for(int t=0;t<TRN;t++)for(int k=0;k<TNL;k++)if(tHas(t,k)){const q32 rt=trR(t,TLY[k]),hw=QD(QL(29,10),(rt+QL(64,10)));const int n=t==0?5:k==0?3:2+(k&1);
    for(int i=0;i<n&&nTH<TMH;i++){const q32 a=tFree(t,k,hw,i*QL(24,10)+k*QL(9,10)+QI(t));if(tClear(t,k,a,hw)<0)break;tReserve(t,k,a,hw);
      THouse*H=&thouse[nTH++];H->t=t;H->k=k;H->a=a;trAt(t,rt+QL(64,10),a,&H->x,&H->z);H->y=TLY[k];H->yaw=a;H->item=t;H->style=(i%3==2)?(TT[t].style+1+k)%5:TT[t].style;}}
  for(int i=0;i<4&&nTH<TMH;i++){THouse*H=&thouse[nTH++];const q32 a=QL(5,10)+i*TAU/4;H->t=-1;H->k=-1;H->a=a;H->x=TPX+QM(qsin(a),(TPR+QI(11)));H->z=TPZ+QD(QM(qcos(a),(TPR+QI(11))),QL(13,10));
    H->y=trTerr(H->x,H->z)-QL(1,10);H->item=8+(i&1);H->style=4;}
  /* the meshes */
  for(int t=0;t<TRN;t++){tTrunk(t);for(int k=0;k<TNL;k++)if(tHas(t,k))tRing(t,k);tStair(t);tLiftSetup(t);tLiftBuild(t);}
  for(int c=0;c<TNC;c++)tSpanBuild(c);
  tSlideBuild();
  {MB mb;mbInit(&mb,QI(32));int last=-2;
    for(int h=0;h<nTH;h++){const THouse*H=&thouse[h];const int key=H->t*16+H->k;if(key!=last&&mb.n>2000){kAdd(&mb);mbInit(&mb,QI(32));}last=key;
      tHouseBuild(&mb,H->t>=0?&TT[H->t]:&TFLOOR,H->x,H->y,H->z,H->a,H->style,H->item,(H->t+1)+97*(H->k+1));}
    for(int a=0;a<=TRN;a++)tRackBuild(&mb,track[a].x,track[a].y,track[a].z,track[a].yaw,a<TRN?TT[a].wood:TFLOOR.wood);
    kGateRing(&mb,0,0,TGZ,0,CL(QL(5,10),QL(68,100),QL(5,10)),KM_CARVE);
    kAdd(&mb);}
  tGround();tFloor();
  tGraph();
  nMS=TRN+1;for(int a=0;a<=TRN;a++)msInit(&MS[a],TPRE[a],4500+a*17);
}
/* ---- going in and out ---- */
static int tgPlot=-1,tgBuilt=0;static q32 tgX,tgZ,tgY,tgYaw,trGateCD=0,trPrevD=0,trPrevDH=0,trFlash=0;
static int trPanel=-1,trSel=0,trSeenN=0,trGifts=0;static uint32_t trSeen[64];
static char trWhere[96],trPrompt[140],trSayS[200];static q32 trSayT=0;static int trSayI=-1;
/* the rule in hand: the trigger and F lay it out and read it; F still works things that offer it */
static int ruleWeapon(void){
  if(!ruleOut||!PL.alive)return 0;
  static int rh=0;const int mw=fireReq||mouseHeld,fw=K[KC_F],w=mw||fw;fireReq=0;
  if(w&&!rh){if(fw&&!mw&&msState==0&&inCh&&(chWorld?trPrompt[0]:chPrompt[0]))chUse();else ruleClick();}
  rh=w;return 1;
}
typedef struct{int on,type,id,dir;q32 t;}TRideS;static TRideS trRide;
static void msGains(const q32*w){
  if(auLive())pthread_mutex_lock(&AU.mu);for(int a=0;a<nMS;a++)MS[a].gainT=w?w[a]:0;if(auLive())pthread_mutex_unlock(&AU.mu);}
static void msSet(int a,int i,q32 v){if(auLive())pthread_mutex_lock(&AU.mu);MS[a].p[i]=v;if(auLive())pthread_mutex_unlock(&AU.mu);}
static void tgSetup(void){
  if(tgBuilt||!nPlots)return;tgBuilt=1;kCols();
  for(int pi=nPlots-1;pi>=0&&tgPlot<0;pi--){if(pi==sgPlot)continue;const Plot*p=&plots[pi];plotFrame(pi);
    const q32 cand[3][2]={{0,p->hz+QL(36,10)},{p->hx+QL(36,10),0},{-p->hx-QL(36,10),0}};
    for(int c=0;c<3&&tgPlot<0;c++){q32 wx,wz;lw(cand[c][0],cand[c][1],&wx,&wz);int ok=hyp2(wx-sgX,wz-sgZ)>QI(20);q32 lo=QHUGE,hi=-QHUGE;
      for(q32 dz=QI(-3);dz<=QI(3)&&ok;dz+=QI(1))for(q32 dx=QI(-3);dx<=QI(3)&&ok;dx+=QI(1)){const q32 px=wx+dx,pz=wz+dz;const int ce=cellAt(px,pz);
        if(ce<0||ctype[ce]==T_TRENCH||ctype[ce]==T_ROAD||ctype[ce]==T_FOREST){ok=0;break;}
        const IList*l=colsNear(px,pz);for(int i=0;i<l->n;i++)if(insideCol(&cols[l->v[i]],px,pz,QL(6,10))){ok=0;break;}
        if(waterLevelAt(px,pz)>terrainH(px,pz)-QL(4,10))ok=0;const q32 h=terrainH(px,pz);lo=mind(lo,h);hi=maxd(hi,h);}
      if(!ok||hi-lo>QL(12,10))continue;
      tgPlot=pi;tgX=wx;tgZ=wz;tgY=terrainH(wx,wz);tgYaw=qatan2(wx-p->x,wz-p->z);}}
  if(tgPlot<0){tgPlot=nPlots>1&&sgPlot==0?1:0;plotFrame(tgPlot);lw(-plots[tgPlot].hx-QL(36,10),0,&tgX,&tgZ);tgY=terrainH(tgX,tgZ);tgYaw=plots[tgPlot].yaw-M_PI/2;}
  MB mb;mbInit(&mb,QI(32));kGateRing(&mb,tgX,tgY,tgZ,tgYaw,CL(QL(5,10),QL(68,100),QL(5,10)),KM_CARVE);addStaticTo(&mb,I3,&PSTv,&nPST,&capPST);rtStaticsBuilt=-1;
}
static void tgDraw(void){
  if(tgPlot<0||hyp2(tgX-CX,tgZ-CZ)>FAR+QI(5))return;
  kGateSwirl(tgX,tgY,tgZ,tgYaw,QM(peaceT,QL(11,10))+QI(2));
  for(int i=0;i<10;i++){const q32 a=QM(peaceT,QL(45,100))+i*QL(63,100),r=QL(26,10)+QM(QL(6,10),qsin(peaceT+QI(i))),y=tgY+QL(6,10)+QM(QL(18,10),(QL(5,10)+QM(QL(5,10),qsin(QM(peaceT,QL(13,10))+i*QL(17,10))))),f=QL(6,10)+QM(QL(4,10),qsin(peaceT*5+QI(i)));
    cMat(TX_FLAT,120*f,255*f,140*f,QI(1),2,1);kDot(tgX+QM(qsin(a),r),y,tgZ+QM(qcos(a),r),QL(7,100));}
}
static void trEnter(void){
  if(!chWorld){trSwap();chWorld=1;}
  trBuild();if(!trMade){tCritsInit();trMade=1;}
  for(int i=0;i<nDrones;i++)if(drones[i].voice>=0)stopVoice(drones[i].voice);
  nDrones=0;nMunis=0;nParts=0;
  if(pRide>=0)critDismount();pSit=0;PL.crouch=0;
  inCh=1;rtHistOK=0;setFar(QI(520),QI(150));
  PL.x=0;PL.z=TGZ+QL(35,10);PL.y=trTerr(PL.x,PL.z);PL.ecam=PL.y+QL(162,100);PL.yaw=0;PL.pitch=QL(12,100);PL.vx=PL.vz=PL.vy=0;PL.grounded=1;PL.surface=0;PL.inTrench=PL.underRoof=PL.hidden=0;PL.mantleOn=0;
  trPrevD=PL.z-TGZ;trGateCD=QL(12,10);trFlash=QI(1);trPanel=-1;trRide.on=0;flashT=0;
  sndGate();toast("INTO THE TALLWOOD",0xffa8f0b0,QL(26,10));
}
static void trLeave(void){
  inCh=0;rtHistOK=0;setFar(QI(82),QI(26));if(chWorld){trSwap();chWorld=0;}msGains(NULL);trPanel=-1;trRide.on=0;
  const q32 fx=qsin(tgYaw),fz=qcos(tgYaw);PL.x=tgX+QM(fx,QL(26,10));PL.z=tgZ+QM(fz,QL(26,10));PL.yaw=tgYaw;PL.pitch=0;PL.vx=PL.vz=PL.vy=0;PL.grounded=1;PL.mantleOn=0;
  PL.y=groundAt(PL.x,PL.z,terrainH(PL.x,PL.z)+QL(5,10));PL.ecam=PL.y+QL(162,100);
  trPrevDH=QL(26,10);trGateCD=QL(12,10);trFlash=QI(1);
  sndGate();{char b[96];snprintf(b,sizeof b,"BACK AT %s",plots[tgPlot].n);toast(b,0xffa8f0b0,QL(26,10));}
}
static void trReset(void){if(chWorld){trSwap();chWorld=0;}msGains(NULL);trPanel=-1;trRide.on=0;trGateCD=0;}
static void tgUpdate(q32 dt){
  if(tgPlot<0)return;trGateCD-=dt;trFlash=maxd(0,trFlash-QM(dt,QL(15,10)));
  const q32 dx=PL.x-tgX,dz=PL.z-tgZ,d=QM(dx,qsin(tgYaw))+QM(dz,qcos(tgYaw)),l=QM(dx,qcos(tgYaw))-QM(dz,qsin(tgYaw));
  if(trGateCD<=0&&QM(trPrevDH,d)<=0&&qabs(l)<QL(14,10)&&PL.y<tgY+QL(26,10)&&!bRace&&PL.alive)trEnter();
  else trPrevDH=d;
}
static int trHold(void){
  if(!inCh||!chWorld||(!trRide.on&&trPanel<0))return 0;
  PL.vx=PL.vz=0;if(trRide.on)PL.vy=0;PL.bobAmt=0;PL.jumpBuf=0;return 1;
}
/* ---- rides ---- */
static void trRideStart(int type,int id,int dir){
  trRide=(TRideS){1,type,id,dir,0};trPanel=-1;PL.mantleOn=0;
  if(type==TE_SLIDE){PL.yaw=tSlA+M_PI/2;sndNoise(0,TSLD,FT_BP,QI(900),QL(6,10),QL(5,100),0,QI(500));toast("WHEEEE!",0xffffd27a,QL(15,10));}
  else{const TSpan*s=&tspan[id];PL.yaw=qatan2(s->x[1-dir]-s->x[dir],s->z[1-dir]-s->z[dir]);
    if(type==TE_VINE){tvine[id].busy=1;sndNoise(0,tVineDur(id),FT_BP,QI(500),QL(5,10),QL(6,100),0,QI(1400));toast("HOLD ON!",0xffa8f0b0,QL(12,10));}
    else{sndNoise(0,tZipDur(id),FT_BP,QI(1800),QI(2),QL(5,100),0,QI(3200));sndTone(0,tZipDur(id),OSC_SAW,QI(180),QI(420),QL(15,1000),0,1);}}
}
static void trRideUpdate(q32 dt){
  if(!trRide.on)return;trRide.t+=dt;q32 x=PL.x,y=PL.y,z=PL.z,T=QI(1),a;
  switch(trRide.type){
  case TE_VINE:T=tVineDur(trRide.id);tVinePos(trRide.id,trRide.dir,QD(trRide.t,T),&x,&y,&z);break;
  case TE_ZIP:T=tZipDur(trRide.id);tZipPos(trRide.id,trRide.t,&x,&y,&z);break;
  default:T=TSLD;tSlidePos(trRide.t,&x,&y,&z,&a);PL.yaw+=QM(wrapA(a+M_PI/2-PL.yaw),mind(QI(1),dt*3));break;
  }
  PL.x=x;PL.y=y;PL.z=z;PL.vx=PL.vz=PL.vy=0;PL.grounded=0;PL.ecam=y+QL(162,100);
  if(trRide.t<T)return;
  trRide.on=0;
  if(trRide.type==TE_SLIDE){q32 ex,ey,ez;const TEdge e={0,0,TE_SLIDE,0,0,0,0};tPort(&e,1,&ex,&ey,&ez);PL.x=ex;PL.z=ez;PL.vx=qsin(PL.yaw)*4;PL.vz=qcos(PL.yaw)*4;}
  else{const int c=trRide.id,e=trRide.type==TE_ZIP?1:1-trRide.dir,t=e?TCON[c].b:TCON[c].a;const q32 r=trRo(t,e?TCON[c].kb:TCON[c].ka)-QL(22,10);
    trAt(t,r,tspan[c].a[e],&PL.x,&PL.z);if(trRide.type==TE_VINE){tvine[c].side=1-trRide.dir;tvine[c].busy=0;}}
  PL.y=chGround(PL.x,PL.z,PL.y+QL(15,10));PL.ecam=PL.y+QL(162,100);PL.grounded=1;PL.landDip=QL(2,10);sndNoise(0,QL(16,100),FT_LP,QI(500),QL(7,10),QL(12,100),0,0);
}
/* ---- the synth panel ---- */
#define TPROWS (MP_N+2)
static const char*const MPNAME[MP_N]={"VOLUME","TEMPO","ROOT","SCALE","WAVE","OCTAVE","DENSITY","CUTOFF","RESONANCE","DECAY","LFO RATE","LFO DEPTH","LFO PATCH","ECHO","FEEDBACK","DRONE","KNOCK"};
static int msSteps(int i){return i==MP_ROOT?12:i==MP_SCALE?MS_NSC:i==MP_WAVE?MW_N:i==MP_OCT?4:i==MP_LDEST?ML_N:0;}
static void msValStr(const MSyn*m,int i,char*o,size_t n){
  static const char*NN[12]={"A","A#","B","C","C#","D","D#","E","F","F#","G","G#"};const q32 v=m->p[i];
  switch(i){
  case MP_TEMPO:snprintf(o,n,"%d BPM",(int)QT((QI(50)+130*v)));break;
  case MP_ROOT:snprintf(o,n,"%s",NN[clampi((int)QT((QM(v,QL(1199,100)))),0,11)]);break;
  case MP_SCALE:snprintf(o,n,"%s",MSCNAME[clampi((int)QT((v*MS_NSC)),0,MS_NSC-1)]);break;
  case MP_WAVE:snprintf(o,n,"%s",MWNAME[clampi((int)QT((v*MW_N)),0,MW_N-1)]);break;
  case MP_OCT:snprintf(o,n,"%+d",(int)QT((QM(v,QL(399,100))))-1);break;
  case MP_CUT:snprintf(o,n,"%d HZ",(int)QT((60*qpow(QI(120),v))));break;
  case MP_DEC:snprintf(o,n,"%d MS",(int)QT((1000*(QL(3,100)+QM(QM(QL(22,10),v),v)))));break;
  case MP_LRATE:snprintf(o,n,"%s HZ",qstr(QL(4,100)+QM(8*v,v),2));break;
  case MP_LDEST:snprintf(o,n,"\xe2\x96\xb6 %s",MLNAME[clampi((int)QT((v*ML_N)),0,ML_N-1)]);break;
  default:snprintf(o,n,"%d%%",(int)QT((v*100+QL(5,10))));
  }
}
static void trAdj(int dir){
  MSyn*m=&MS[trPanel];
  if(trSel==MP_N){if(auLive())pthread_mutex_lock(&AU.mu);msMutate(m,QT((QM(frand(),QHUGE))));if(auLive())pthread_mutex_unlock(&AU.mu);toast("NEW PATTERN",0xffa8f0b0,QI(1));}
  else if(trSel==MP_N+1){if(auLive())pthread_mutex_lock(&AU.mu);memcpy(m->p,TPRE[trPanel],sizeof m->p);msMutate(m,4500+trPanel*17);if(auLive())pthread_mutex_unlock(&AU.mu);toast("PATCH RESET",0xffa8f0b0,QI(1));}
  else{const int n=msSteps(trSel);q32 v=m->p[trSel];
    if(n){int k=clampi(QT((v*n)),0,n-1)+dir;k=(k%n+n)%n;v=(QI(k)+QL(5,10))/n;}else v=clampd(v+QD(QI(dir),QI(32)),0,QI(1));msSet(trPanel,trSel,v);}
  sndTone(0,QL(5,100),OSC_SINE,QI(1200+trSel*40),QI(1200+trSel*40),QL(2,100),0,0);
}
static void trPanelInput(q32 dt){
  static int pu=0,pd=0,pa=0;static q32 rep=0;
  const int up=K[KC_W]||K[KC_UP],dn=K[KC_S]||K[KC_DOWN],dir=((K[KC_D]||K[KC_RIGHT])?1:0)-((K[KC_A]||K[KC_LEFT])?1:0);
  if(up&&!pu)trSel=(trSel+TPROWS-1)%TPROWS;if(dn&&!pd)trSel=(trSel+1)%TPROWS;
  if(dir){if(!pa){trAdj(dir);rep=QL(35,100);}else if(trSel<MP_N){rep-=dt;if(rep<=0){trAdj(dir);rep=QL(7,100);}}}
  pu=up;pd=dn;pa=dir!=0;
}
/* ---- where you are ---- */
static void trWhereAt(char*o,size_t n){
  const q32 x=PL.x,y=PL.y,z=PL.z;
  if(trRide.on){snprintf(o,n,"%s",trRide.type==TE_VINE?"SWINGING ON A VINE":trRide.type==TE_ZIP?"ON THE ZIP LINE":"DOWN THE SPIRAL SLIDE");return;}
  for(int t=0;t<TRN;t++){const TLift*L=&tlift[t];const q32 dx=x-L->cx,dz=z-L->cz,lx=QM(qcos(L->a),dx)-QM(qsin(L->a),dz),lz=QM(qsin(L->a),dx)+QM(qcos(L->a),dz);
    if(qabs(lx)<QL(19,10)&&qabs(lz)<QL(19,10)&&qabs(y-L->y)<QI(1)){snprintf(o,n,"%s \xc2\xb7 THE ELEVATOR",TT[t].n);return;}}
  for(int c=0;c<TNC;c++){const int ty=TCON[c].type;if(ty!=TE_BRIDGE&&ty!=TE_LOG)continue;const TSpan*s=&tspan[c];
    const q32 ux=QD((s->x[1]-s->x[0]),s->len),uz=QD((s->z[1]-s->z[0]),s->len),u=QD((QM((x-s->x[0]),ux)+QM((z-s->z[0]),uz)),s->len);
    if(u<QL(3,100)||u>QL(97,100))continue;if(qabs(QM(-(x-s->x[0]),uz)+QM((z-s->z[0]),ux))<QL(18,10)&&qabs(y-tSpanY(s,u))<QI(2)){
      if(ty==TE_LOG)snprintf(o,n,"THE HOLLOW LOG \xc2\xb7 %s TO %s",TSN[TCON[c].a],TSN[TCON[c].b]);else snprintf(o,n,"ROPE BRIDGE \xc2\xb7 %s TO %s",TSN[TCON[c].a],TSN[TCON[c].b]);return;}}
  for(int t=0;t<TRN;t++){const q32 r=hyp2(x-TT[t].x,z-TT[t].z);
    for(int k=0;k<TNL;k++)if(tHas(t,k)&&qabs(y-TLY[k])<QI(3)&&r<trRo(t,k)+QI(3)){snprintf(o,n,"%s \xc2\xb7 %s",TT[t].n,TLN[k]);return;}
    if(r<trRsi(t)+QI(4)&&y>QL(6,10)&&y<QL(125,10)){snprintf(o,n,"%s \xc2\xb7 THE ROOT STAIR",TT[t].n);return;}}
  if(y>trTerr(x,z)+QI(4)){snprintf(o,n,"HIGH IN THE TALLWOOD");return;}
  if(qabs(x-QI(56))<QI(14)&&qabs(z-QI(30))<QL(25,10)){snprintf(o,n,"THE HOLLOW LOG ON THE FLOOR");return;}
  if(hyp2(x-TPX,QM((z-TPZ),QL(13,10)))<TPR+QI(14)){snprintf(o,n,"THE MIRROR POND");return;}
  if(hyp2(x,z-TGZ)<QI(10)){snprintf(o,n,"THE SLIPGATE");return;}
  for(int t=0;t<TRN;t++)if(hyp2(x-TT[t].x,z-TT[t].z)<QM(TT[t].r0,QL(26,10))){snprintf(o,n,"%s \xc2\xb7 THE ROOTS",TT[t].n);return;}
  snprintf(o,n,"THE MOSSY FLOOR");
}
/* what F does here: 1 rack, 2 vine, 3 zip, 4 slide, 5 creature, 6 gate; *arg says which */
static int trTarget(int*arg,int*arg2){
  for(int a=0;a<=TRN;a++){const TRack*r=&track[a];const q32 fx=r->x+QM(qsin(r->yaw),QL(13,10)),fz=r->z+QM(qcos(r->yaw),QL(13,10));if(hyp2(PL.x-fx,PL.z-fz)<QI(2)&&qabs(PL.y-r->y)<QL(15,10)){*arg=a;return 1;}}
  for(int c=0;c<TNC;c++){const int ty=TCON[c].type;if(ty!=TE_VINE&&ty!=TE_ZIP)continue;const TSpan*s=&tspan[c];
    for(int e=0;e<(ty==TE_ZIP?1:2);e++)if(hyp2(PL.x-s->x[e],PL.z-s->z[e])<QL(24,10)&&qabs(PL.y-s->y[e])<QL(16,10)){*arg=c;*arg2=e;return ty==TE_VINE?2:3;}}
  {q32 x,y,z;const TEdge e={0,0,TE_SLIDE,0,0,0,0};tPort(&e,0,&x,&y,&z);if(hyp2(PL.x-x,PL.z-z)<QL(22,10)&&qabs(PL.y-y)<QL(16,10))return 4;}
  {int bi=-1;q32 bd=QL(28,10);for(int i=0;i<nTC;i++){const TCrit*c=&tcr[i];if(c->state==0||qabs(c->y-PL.y)>QL(18,10))continue;const q32 d=hyp2(c->x-PL.x,c->z-PL.z);if(d<bd){bd=d;bi=i;}}if(bi>=0){*arg=bi;return 5;}}
  if(hyp2(PL.x,PL.z-TGZ)<QI(5))return 6;
  return 0;
}
static void trUse(void){
  if(trPanel>=0){trPanel=-1;sndTone(0,QL(8,100),OSC_SINE,QI(700),QI(500),QL(3,100),0,0);return;}
  if(trRide.on)return;
  int a=0,b=0;const int k=trTarget(&a,&b);
  switch(k){
  case 1:trPanel=a;trSel=0;nToasts=0;sndTone(0,QL(12,100),OSC_SINE,QI(500),QI(900),QL(3,100),0,0);break;
  case 2:{TVineS*v=&tvine[a];if(v->busy||v->swT>0){snprintf(trSayS,sizeof trSayS,"Someone is on the vine. Wait for it to come back.");trSayT=QL(25,10);trSayI=-1;}
    else if(v->side!=b){v->swT=tVineDur(a);snprintf(trSayS,sizeof trSayS,"You tug the rope. The vine swings back to you.");trSayT=QL(25,10);trSayI=-1;sndNoise(0,QL(8,10),FT_BP,QI(600),QL(5,10),QL(5,100),0,QI(1200));}
    else trRideStart(TE_VINE,a,b);break;}
  case 3:trRideStart(TE_ZIP,a,0);break;
  case 4:trRideStart(TE_SLIDE,0,0);break;
  case 5:{TCrit*c=&tcr[a];char st[120];c->hop=QI(1);c->sayT=0;
    const TWp*w=c->wi<c->nwp?&c->wp[c->wi]:NULL;
    if(w&&w->k==WK_TRADE)snprintf(st,sizeof st,"Swapping %s for %s here!",TIN[c->item],TIN[thouse[c->partner].item]);
    else if(c->carry==c->item)snprintf(st,sizeof st,"Taking %s to %s.",TIN[c->item],tHouseWhere(c->partner));
    else snprintf(st,sizeof st,"Got %s! Home to %s.",TIN[c->carry],tHouseWhere(c->house));
    snprintf(trSayS,sizeof trSayS,"%s I'm %s the %s. %s",CKHI[c->kind],c->name,CKN[c->kind],st);
    if(c->giftCD<=0&&frand()<QL(45,100)){c->giftCD=QI(90);score+=QI(10);trGifts++;const size_t l=strlen(trSayS);snprintf(trSayS+l,sizeof trSayS-l," Have some %s! +10",TIN[c->carry]);}
    trSayT=QI(5);trSayI=a;const q32 f=QI(c->kind==CK_FROG?180:c->kind==CK_SNOOT?260:c->kind==CK_SNAIL?330:520);
    for(int i=0;i<3;i++)sndTone(i*QL(9,100),QL(8,100),OSC_SINE,QM(f,(QI(1)+QL(25,100)*i)),QM(f,(QL(11,10)+QL(25,100)*i)),QL(4,100),0,0);break;}
  case 6:snprintf(trSayS,sizeof trSayS,"Walk through the green ring to go back to the dacha.");trSayT=QI(3);trSayI=-1;break;
  default:break;
  }
}
static void trUpdate(q32 dt){
  trT+=dt;trGateCD-=dt;trFlash=maxd(0,trFlash-QM(dt,QL(15,10)));trSayT=maxd(0,trSayT-dt);
  {const q32 d=PL.z-TGZ;if(trGateCD<=0&&QM(trPrevD,d)<=0&&qabs(PL.x)<QL(14,10)&&PL.y<QL(26,10)&&!trRide.on){trLeave();return;}trPrevD=d;}
  /* lifts carry whoever stands in them */
  for(int t=0;t<TRN;t++){TLift*L=&tlift[t];const q32 dx=PL.x-L->cx,dz=PL.z-L->cz,lx=QM(qcos(L->a),dx)-QM(qsin(L->a),dz),lz=QM(qsin(L->a),dx)+QM(qcos(L->a),dz);
    const int on=!trRide.on&&qabs(lx)<QL(185,100)&&qabs(lz)<QL(185,100)&&qabs(PL.y-L->y)<QL(35,100)&&PL.vy<=QL(1,100);const q32 y0=L->y;tLiftMove(L,trT);
    if(on){PL.y+=L->y-y0;PL.ecam+=L->y-y0;if(L->dock<0&&QT((trT*2))!=QT(((trT-dt)*2)))sndNoise(0,QL(2,10),FT_BP,QI(300),QI(2),QL(2,100),0,0);}
    if(L->dock>0&&L->left>TLDW-QL(1,10)&&hyp3(L->cx-PL.x,L->y-PL.y,L->cz-PL.z)<QI(25))sndTone(0,QL(3,10),OSC_SINE,QI(880),QI(880),QL(3,100),0,0);}
  for(int c=0;c<TNC;c++)if(tvine[c].swT>0){tvine[c].swT-=dt;if(tvine[c].swT<=0){tvine[c].swT=0;tvine[c].side=1-tvine[c].side;}}
  for(int i=0;i<nTC;i++){TCrit*c=&tcr[i];tCritUpdate(c,dt);
    if(c->state&&!trRide.on){const q32 dx=PL.x-c->x,dz=PL.z-c->z,d=hyp2(dx,dz);if(d<QL(7,10)&&qabs(PL.y-c->y)<QL(12,10)&&d>QL(1,1000)){PL.x=c->x+QM(QD(dx,d),QL(7,10));PL.z=c->z+QM(QD(dz,d),QL(7,10));}}
    if(c->state&&c->sayT<=0&&frand()<QM(dt,QL(4,100))&&hyp2(c->x-PL.x,c->z-PL.z)<QI(14)){static const char*CH[]={"Morning!","Lovely day up here.","Mind the gap!","The lift is my favourite bit.","Busy busy!","Have you tried the synth?","Swap you a smile!","Tra la la."};tCritSay(c,CH[QT((frand()*8))%8]);}}
  trRideUpdate(dt);
  if(trPanel>=0)trPanelInput(dt);
  /* what you hear: the areas round you, and the one you are playing */
  {q32 w[TRN+1],sum=0;const int low=PL.y<QI(10);
    for(int t=0;t<TRN;t++){const q32 d=hyp2(PL.x-TT[t].x,PL.z-TT[t].z);w[t]=QM(kss(TT[t].r0+QI(105),TT[t].r0+QI(30),d),(low?QL(6,10):QI(1)));}
    w[TRN]=low?QI(1):QL(12,100);if(trPanel>=0)w[trPanel]=maxd(w[trPanel],QL(15,10));
    for(int a=0;a<=TRN;a++)sum+=w[a];if(sum>QI(1))for(int a=0;a<=TRN;a++)w[a]=QD(w[a],sum);msGains(w);}
  trWhereAt(trWhere,sizeof trWhere);
  {uint32_t h=2166136261u;for(const char*p=trWhere;*p;p++)h=(h^(uint8_t)*p)*16777619u;int seen=0;for(int i=0;i<trSeenN;i++)if(trSeen[i]==h)seen=1;
    if(!seen&&trSeenN<64&&strcmp(trWhere,"HIGH IN THE TALLWOOD")){trSeen[trSeenN++]=h;if(trSeenN>1){score+=QI(25);char b[140];snprintf(b,sizeof b,"%s \xc2\xb7 +25",trWhere);toast(b,0xffa8f0b0,QL(22,10));}}}
  trPrompt[0]=0;
  if(trPanel<0&&!trRide.on){int a=0,b=0;switch(trTarget(&a,&b)){
    case 1:snprintf(trPrompt,sizeof trPrompt,"*F* play the %s synth",a<TRN?TSN[a]:"MOSSY FLOOR");break;
    case 2:{const TSpan*s=&tspan[a];const int o=b?TCON[a].a:TCON[a].b;snprintf(trPrompt,sizeof trPrompt,tvine[a].side==b&&!tvine[a].busy&&tvine[a].swT<=0?"*F* swing to %s":"*F* call the vine back (it is over at %s)",TSN[o]);(void)s;break;}
    case 3:snprintf(trPrompt,sizeof trPrompt,"*F* zip line down to %s",TSN[TCON[a].b]);break;
    case 4:snprintf(trPrompt,sizeof trPrompt,"*F* the spiral slide");break;
    case 5:snprintf(trPrompt,sizeof trPrompt,"*F* say hello to %s",tcr[a].name);break;
    case 6:snprintf(trPrompt,sizeof trPrompt,"Walk through the ring to go home");break;}}
  /* the air is thick with pollen: you fall like a seed */
  if(PL.vy<QI(-14))PL.vy=QI(-14);
  if(PL.y<trTerr(PL.x,PL.z)-QI(3)){PL.y=trTerr(PL.x,PL.z);PL.vy=0;PL.grounded=1;}
  birdT-=dt;if(birdT<=0){birdT=rnd(QL(15,10),QL(45,10));sndChirp(rnd(QI(-1),QI(1)));}
  PL.hp=mind(QI(100),PL.hp+dt*2);
}
/* ---- drawing ---- */
static void trRope(q32 x0,q32 y0,q32 z0,q32 x1,q32 y1,q32 z1,q32 w){
  const q32 dx=x1-x0,dy=y1-y0,dz=z1-z0,vx=(x0+x1)/2-CX,vy=(y0+y1)/2-CY,vz=(z0+z1)/2-CZ;
  q32 sx=QM(dy,vz)-QM(dz,vy),sy=QM(dz,vx)-QM(dx,vz),sz=QM(dx,vy)-QM(dy,vx);const q32 l=hyp3(sx,sy,sz);if(l<QL(1,1000000))return;sx=QM(sx,QD(w/2,l));sy=QM(sy,QD(w/2,l));sz=QM(sz,QD(w/2,l));
  ctri(x0-sx,y0-sy,z0-sz,x0+sx,y0+sy,z0+sz,x1+sx,y1+sy,z1+sz,3);ctri(x0-sx,y0-sy,z0-sz,x1+sx,y1+sy,z1+sz,x1-sx,y1-sy,z1-sz,6);
}
static void tDrawCrit(const TCrit*c){
  static const q32 WH[3]={QL(98,100),QL(98,100),QL(95,100)},BK[3]={QL(8,100),QL(7,100),QL(1,10)},GL[3]={QI(1),QL(9,10),QL(4,10)},LF[3]={QL(3,10),QL(7,10),QL(3,10)},WD[3]={QL(6,10),QL(45,100),QL(3,10)},RF[3]={QL(75,100),QL(3,10),QL(25,100)};
  const int moving=c->state==1&&c->wi<c->nwp&&(c->wp[c->wi].k==WK_WALK||c->wp[c->wi].k==WK_GWALK||(c->wp[c->wi].k==WK_LIFT&&c->sub==1&&tlift[c->wp[c->wi].id].dock>=0));
  const q32 sw=moving?QM(qsin(c->ph),QL(55,100)):0,bob=moving?QM(qabs(qsin(c->ph)),QL(6,100)):0,hop=QM(qsin(QM(c->hop,M_PI)),QL(35,100)),t=trT+c->slot*QL(13,10);
  const q32*IC=TIC[c->carry];
  const M34 M=mC(2,mT(c->x,c->y+bob+hop,c->z),mRY(c->yaw));
  #define BALL(MM,x,y,z,sx,sy,sz,T) drawMeshO(&M_ICO,mMul(MM,mC(2,mT(x,y,z),mS(sx,sy,sz))),DO(.tint=T))
  switch(c->kind){
  case CK_BLOOMP:
    for(int s=-1;s<=1;s+=2){const M34 L=mMul(M,mC(2,mT(s*QL(18,100),QL(108,100),0),mRX(s*sw)));part3(L,0,-QL(53,100),0,QL(7,100),QL(106,100),QL(7,100),TX_FLAT,c->c2);part3(L,0,-QL(105,100),QL(8,100),QL(18,100),QL(7,100),QL(28,100),TX_FLAT,c->c2);}
    BALL(M,0,QL(15,10),0,QL(55,100),QL(5,10),QL(55,100),c->c1);BALL(M,0,QL(162,100),QL(4,10),QL(2,10),QL(2,10),QL(16,100),WH);BALL(M,0,QL(163,100),QL(53,100),QL(9,100),QL(9,100),QL(6,100),BK);
    part3(M,0,QL(195,100),0,QL(62,100),QL(4,100),QL(62,100),TX_FLAT,BK);part3(M,0,QL(212,100),0,QL(36,100),QL(32,100),QL(36,100),TX_FLAT,BK);part3(M,0,QI(2),0,QL(38,100),QL(6,100),QL(38,100),TX_FLAT,c->c2);
    part3(M,0,QI(1),QL(22,100),QL(34,100),QL(24,100),QL(3,10),TX_FLAT,IC);break;
  case CK_SNOOT:
    part3(M,0,QL(85,100),0,QL(66,100),QL(56,100),QL(11,10),TX_FLAT,c->c1);
    for(int a=-1;a<=1;a+=2)for(int b=-1;b<=1;b+=2){const M34 L=mMul(M,mC(2,mT(a*QL(22,100),QL(6,10),b*QL(38,100)),mRX((a*b>0?1:-1)*sw)));part3(L,0,-QL(3,10),0,QL(14,100),QL(6,10),QL(14,100),TX_FLAT,c->c2);}
    BALL(M,0,QL(105,100),QL(7,10),QL(32,100),QL(3,10),QL(32,100),c->c1);for(int s=-1;s<=1;s+=2){BALL(M,s*QL(15,100),QL(115,100),QL(95,100),QL(7,100),QL(7,100),QL(5,100),BK);const M34 E=mMul(M,mC(2,mT(s*QL(28,100),QL(125,100),QL(62,100)),mRZ(s*(QL(5,10)+QM(QL(25,100),qsin(t*3+QI(s)))))));part3(E,s*QL(15,100),0,0,QL(3,10),QL(4,100),QL(2,10),TX_FLAT,c->c2);}
    {M34 T=mMul(M,mT(0,QL(98,100),QL(98,100)));for(int i=0;i<4;i++){T=mMul(T,mRX(QL(25,100)+QM(QL(22,100),qsin(QM(t,QL(22,10))+i*QL(8,10)))));part3(T,0,0,QL(14,100),QL(12,100)-i*QL(15,1000),QL(12,100)-i*QL(15,1000),QL(3,10),TX_FLAT,c->c1);T=mMul(T,mT(0,0,QL(28,100)));}}
    for(int s=-1;s<=1;s+=2)part3(M,s*QL(42,100),QL(95,100),-QL(5,100),QL(2,10),QL(36,100),QL(5,10),TX_FLAT,IC);break;
  case CK_MOTH:{
    for(int s=-1;s<=1;s+=2){const M34 L=mMul(M,mC(2,mT(s*QL(12,100),QL(55,100),0),mRX(s*sw)));part3(L,0,-QL(28,100),0,QL(7,100),QL(56,100),QL(7,100),TX_FLAT,BK);}
    BALL(M,0,QI(1),0,QL(32,100),QL(55,100),QL(28,100),c->c1);BALL(M,0,QL(168,100),QL(5,100),QL(25,100),QL(24,100),QL(24,100),c->c1);for(int s=-1;s<=1;s+=2)BALL(M,s*QL(12,100),QL(172,100),QL(24,100),QL(8,100),QL(9,100),QL(5,100),BK);
    const q32 fl=QL(35,100)+QM(QL(35,100),qsin(QM(t,(moving?QI(9):QL(25,10)))));
    for(int s=-1;s<=1;s+=2){const M34 W=mMul(M,mC(3,mT(s*QL(1,10),QL(125,100),-QL(22,100)),mRY(s*fl),mRZ(s*QL(2,10))));part3(W,s*QL(45,100),0,0,QL(9,10),QI(1),QL(3,100),TX_FLAT,c->c2);
      const M34 A=mMul(M,mC(2,mT(s*QL(8,100),QL(188,100),QL(8,100)),mRZ(-s*QL(45,100))));part3(A,0,QL(22,100),0,QL(3,100),QL(44,100),QL(3,100),TX_FLAT,BK);
      drawMeshO(&M_ICO,mMul(A,mC(2,mT(0,QL(46,100),0),mS(QL(7,100),QL(7,100),QL(7,100)))),DO(.lit=1,.tint=GL));}
    part3(M,0,QL(95,100),QL(3,10),QL(3,10),QL(24,100),QL(14,100),TX_FLAT,IC);break;}
  case CK_FROG:{
    for(int s=-1;s<=1;s+=2){const M34 L=mMul(M,mC(2,mT(s*QL(28,100),QL(35,100),-QL(5,100)),mRX(s*sw)));part3(L,0,-QL(15,100),QL(1,10),QL(18,100),QL(36,100),QL(42,100),TX_FLAT,c->c1);part3(L,0,-QL(33,100),QL(25,100),QL(3,10),QL(5,100),QL(34,100),TX_FLAT,c->c1);}
    BALL(M,0,QL(8,10),0,QL(55,100),QL(5,10),QL(5,10),c->c1);BALL(M,0,QL(72,100),QL(2,10),QL(42,100),QL(36,100),QL(34,100),WH);
    for(int s=-1;s<=1;s+=2){BALL(M,s*QL(24,100),QL(122,100),QL(22,100),QL(15,100),QL(15,100),QL(15,100),WH);BALL(M,s*QL(25,100),QL(124,100),QL(34,100),QL(7,100),QL(8,100),QL(5,100),BK);}
    part3(M,0,QL(105,100),QL(47,100),QL(36,100),QL(4,100),QL(4,100),TX_FLAT,BK);
    const M34 U=mMul(M,mC(2,mT(QL(32,100),QL(9,10),QL(1,10)),mRY(QM(t,QL(6,10)))));part3(U,0,QL(75,100),0,QL(5,100),QL(16,10),QL(5,100),TX_FLAT,WD);BALL(U,0,QL(16,10),0,QL(105,100),QL(16,100),QL(105,100),LF);
    part3(M,-QL(42,100),QL(75,100),QL(12,100),QL(26,100),QL(26,100),QL(26,100),TX_FLAT,IC);break;}
  case CK_TWIG:{
    for(int s=-1;s<=1;s+=2){const M34 L=mMul(M,mC(2,mT(s*QL(1,10),QL(8,10),0),mRX(s*sw)));part3(L,0,-QL(4,10),0,QL(7,100),QL(8,10),QL(7,100),TX_FLAT,c->c1);
      const M34 A=mMul(M,mC(3,mT(s*QL(12,100),QL(155,100),0),mRX(QM(-s*sw,QL(8,10))),mRZ(s*QL(35,100))));part3(A,0,-QL(45,100),0,QL(5,100),QL(9,10),QL(5,100),TX_FLAT,c->c1);}
    part3(M,0,QL(12,10),0,QL(14,100),QL(9,10),QL(12,100),TX_FLAT,c->c1);BALL(M,0,QL(18,10),0,QL(21,100),QL(22,100),QL(2,10),c->c1);for(int s=-1;s<=1;s+=2)BALL(M,s*QL(8,100),QL(184,100),QL(17,100),QL(5,100),QL(6,100),QL(4,100),BK);
    for(int i=0;i<6;i++){const M34 H=mMul(M,mC(3,mT(0,QL(195,100),0),mRY(i*QL(105,100)+QM(QL(3,10),qsin(t+QI(i)))),mRZ(QL(5,10))));part3(H,0,QL(18,100),0,QL(16,100),QL(36,100),QL(4,100),TX_FLAT,LF);}
    part3(M,0,QL(23,10),0,QL(32,100),QL(22,100),QL(32,100),TX_FLAT,IC);break;}
  default:{ /* the housesnail: a little house on its shell, smoke from the chimney */
    const q32 str=moving?QM(QL(6,100),qsin(QM(c->ph,QL(5,10)))):0;
    part3(M,0,QL(18,100),QL(1,10)+str,QL(5,10),QL(34,100),QL(15,10),TX_FLAT,c->c1);BALL(M,0,QL(42,100),QL(75,100),QL(24,100),QL(26,100),QL(24,100),c->c1);
    for(int s=-1;s<=1;s+=2){const M34 E=mMul(M,mC(2,mT(s*QL(1,10),QL(6,10),QL(82,100)),mRZ(-s*QL(25,100)+QM(QL(1,10),qsin(t*2+QI(s))))));part3(E,0,QL(2,10),0,QL(4,100),QL(4,10),QL(4,100),TX_FLAT,c->c1);BALL(E,0,QL(42,100),0,QL(7,100),QL(7,100),QL(7,100),BK);}
    BALL(M,0,QL(82,100),-QL(15,100),QL(62,100),QL(6,10),QL(58,100),c->c2);
    part3(M,0,QL(162,100),-QL(15,100),QL(5,10),QL(42,100),QL(5,10),TX_FLAT,WD);const M34 R=mMul(M,mC(2,mT(0,QL(19,10),-QL(15,100)),mRZ(M_PI/4)));part3(R,0,0,0,QL(42,100),QL(42,100),QL(6,10),TX_FLAT,RF);
    part3(M,QL(14,100),QL(205,100),-QL(28,100),QL(8,100),QL(3,10),QL(8,100),TX_FLAT,BK);part3(M,0,QL(155,100),QL(12,100),QL(14,100),QL(22,100),QL(2,100),TX_FLAT,GL);
    for(int i=0;i<3;i++){const q32 u=qmod(QM(t,QL(4,10))+QD(QI(i),QI(3)),QI(1));cMat(TX_FLAT,QI(200),QI(200),QI(210),QI(1),2,1);kDot(c->x+QL(14,100),c->y+QL(225,100)+QM(u,QL(12,10)),c->z,QL(8,100)+QM(QL(1,10),u));}
    part3(M,-QL(3,10),QL(45,100),-QL(55,100),QL(24,100),QL(24,100),QL(24,100),TX_FLAT,IC);break;}
  }
  #undef BALL
}
static void tDrawLift(const TLift*L){
  static const q32 WD[3]={QL(68,100),QL(5,10),QL(32,100)},IR[3]={QL(3,10),QL(3,10),QL(32,100)},RP[3]={QL(55,100),QL(45,100),QL(3,10)};
  const q32 y=L->y,top=L->sy[L->ns-1];const M34 M=mC(2,mT(L->cx,y,L->cz),mRY(L->a));
  part3(M,0,-QL(15,100),0,QL(36,10),QL(3,10),QL(36,10),TX_PLANK,WD);
  for(int a=-1;a<=1;a+=2)for(int b=-1;b<=1;b+=2)part3(M,a*QL(175,100),QL(14,10),b*QL(175,100),QL(12,100),QL(28,10),QL(12,100),TX_FLAT,IR);
  part3(M,0,QL(105,100),QL(175,100),QL(36,10),QL(1,10),QL(8,100),TX_PLANK,WD);for(int s=-1;s<=1;s+=2)part3(M,s*QL(175,100),QL(105,100),0,QL(8,100),QL(1,10),QL(36,10),TX_PLANK,WD);
  if(L->dock<0)part3(M,0,QL(105,100),-QL(175,100),QL(36,10),QL(1,10),QL(8,100),TX_PLANK,WD);
  part3(M,0,QL(282,100),0,QL(37,10),QL(12,100),QL(37,10),TX_PLANK,WD);part3(M,0,QL(282,100),0,QL(2,10),QL(2,10),QL(36,10),TX_FLAT,IR);part3(M,0,QL(282,100),0,QL(36,10),QL(2,10),QL(2,10),TX_FLAT,IR);
  cMat(TX_FLAT,QI(150),QI(120),QI(80),QI(1),0,1);trRope(L->cx,y+QL(29,10),L->cz,L->cx,top+QL(82,10),L->cz,QL(8,100));
  const q32 ox=QM(qsin(L->a),QL(12,10)),oz=QM(qcos(L->a),QL(12,10)),cy=top+QI(6)-QM((y-L->sy[0]),QL(9,10));trRope(L->cx+ox,cy+QL(12,10),L->cz+oz,L->cx+ox,top+QL(82,10),L->cz+oz,QL(8,100));
  part3(mT(L->cx+ox,cy,L->cz+oz),0,0,0,QL(9,10),QL(16,10),QL(9,10),TX_FLAT,RP);
  static const q32 LT[3]={QI(1),QL(85,100),QL(4,10)};drawMeshO(&M_ICO,mMul(M,mC(2,mT(0,QL(26,10),0),mS(QL(12,100),QL(12,100),QL(12,100)))),DO(.lit=1,.tint=LT));
}
static void tDrawVine(int c){
  const TVineS*v=&tvine[c];q32 ax,ay,az,hx,hy,hz;tVineAnchor(c,&ax,&ay,&az);
  int rider=0;if(trRide.on&&trRide.type==TE_VINE&&trRide.id==c){hx=PL.x;hy=PL.y;hz=PL.z;rider=1;}
  for(int i=0;i<nTC&&!rider;i++){const TCrit*k=&tcr[i];if(k->state&&k->wi<k->nwp&&k->wp[k->wi].k==WK_VINE&&k->wp[k->wi].id==c&&k->sub==1){hx=k->x;hy=k->y;hz=k->z;rider=1;}}
  if(!rider){if(v->swT>0)tVinePos(c,v->side,QI(1)-QD(v->swT,tVineDur(c)),&hx,&hy,&hz);else{const TSpan*s=&tspan[c];hx=s->x[v->side];hy=s->y[v->side];hz=s->z[v->side];
      hx+=QM(QL(15,100),qsin(QM(trT,QL(9,10))+QI(c)));hz+=QM(QL(15,100),qcos(QM(trT,QL(7,10))+QI(c)));}}
  hy+=QL(21,10);if(hyp2(hx-CX,hz-CZ)>FAR&&hyp2(ax-CX,az-CZ)>FAR)return;
  cMat(TX_LEAF,QI(60),QI(120),QI(50),QI(1),0,1);const int n=10;q32 px=ax,py=ay,pz=az;
  for(int i=1;i<=n;i++){const q32 u=QI(i)/n,x=lerp(ax,hx,u),z=lerp(az,hz,u),y=lerp(ay,hy,u)-QM(QL(15,10),qsin(QM(M_PI,u)));trRope(px,py,pz,x,y,z,QL(16,100));px=x;py=y;pz=z;}
  static const q32 LF[3]={QL(3,10),QL(65,100),QL(25,100)},HD[3]={QL(55,100),QL(4,10),QL(25,100)};part3(mT(hx,hy,hz),0,0,0,QL(12,100),QL(5,10),QL(12,100),TX_FLAT,HD);
  for(int i=0;i<4;i++)drawMeshO(&M_ICO,mC(3,mT(hx,hy+QL(3,10),hz),mRY(i*QL(16,10)+QI(c)),mC(2,mT(QL(18,100),0,0),mS(QL(2,10),QL(6,100),QL(12,100)))),DO(.tint=LF));
}
static void tDrawRack(int a){
  const TRack*r=&track[a];const MSyn*m=&MS[a];const q32 fx=qsin(r->yaw),fz=qcos(r->yaw),tx=qcos(r->yaw),tz=-qsin(r->yaw),y=r->y;
  #define RP(lx,ly,d) (r->x+QM(tx,(lx))+QM(fx,(d))),(y+(ly)),(r->z+QM(tz,(lx))+QM(fz,(d)))
  static const int KMOD[MP_N]={3,0,0,0,1,1,0,2,2,3,4,4,4,5,5,6,7},KROW[MP_N]={2,0,2,3,0,1,1,0,1,0,0,1,2,0,1,0,0};
  static const q32 KN[3]={QL(12,100),QL(11,100),QL(11,100)},PT[3]={QI(1),QL(95,100),QL(8,10)};
  for(int i=0;i<MP_N;i++){const q32 lx=-QL(14,10)+QL(175,1000)+KMOD[i]*QL(35,100),ly=QL(195,100)-KROW[i]*QL(34,100);const M34 K=mC(4,mT(RP(lx,ly,QL(37,100))),mRY(r->yaw),mRX(M_PI/2),mRY(QM(-(m->p[i]-QL(5,10)),QL(45,10))));
    part3(K,0,0,0,QL(13,100),QL(6,100),QL(13,100),TX_FLAT,KN);part3(K,0,QL(35,1000),QL(35,1000),QL(2,100),QL(2,100),QL(6,100),TX_FLAT,PT);}
  for(int s=0;s<16;s++){const int on=s==m->shown,pl=m->prob[s]<m->p[MP_DENS];const q32 C[3]={on?QI(1):pl?QL(45,100):QL(12,100),on?QL(3,10):pl?QL(8,100):QL(5,100),on?QL(2,10):QL(4,100)};
    drawMeshO(&M_UNIT,mC(3,mT(RP(-QL(13,10)+s*QL(173,1000),QL(232,100),QL(37,100))),mRY(r->yaw),mS(QL(7,100),QL(7,100),QL(3,100))),DO(.lit=on,.tint=C));}
  for(int i=0;i<24;i++){const q32 v=clampd(QM(m->scope[(m->sw+i*10)&255],QL(6,10)),-QL(5,10),QL(5,10));static const q32 SC[3]={QL(4,10),QI(1),QL(6,10)};
    drawMeshO(&M_UNIT,mC(3,mT(RP(-QL(138,100)+0+i*QL(25,1000),QL(85,100)+QM(v,QL(18,100)),QL(37,100))),mRY(r->yaw),mS(QL(2,100),QL(2,100),QL(2,100))),DO(.lit=1,.tint=SC));}
  /* the patch cables: audio path along the bottom, the LFO wherever it is patched */
  static const int DST[ML_N]={2,1,5,3,5};const int d=DST[clampi(QT((m->p[MP_LDEST]*ML_N)),0,ML_N-1)];
  const int CA[6][2]={{0,1},{1,2},{2,3},{3,5},{6,5},{7,5}};static const q32 CC[7][3]={{QI(230),QI(70),QI(60)},{QI(240),QI(200),QI(60)},{QI(70),QI(160),QI(240)},{QI(90),QI(220),QI(110)},{QI(240),QI(130),QI(40)},{QI(200),QI(90),QI(230)},{QI(255),QI(255),QI(255)}};
  for(int k=0;k<7;k++){const int m0=k<6?CA[k][0]:4,m1=k<6?CA[k][1]:d;const q32 x0=-QL(14,10)+QL(175,1000)+m0*QL(35,100),x1=-QL(14,10)+QL(175,1000)+m1*QL(35,100),y0=k<6?QL(78,100):QL(95,100),y1=k<6?QL(78,100):QL(12,10);
    cMat(TX_FLAT,CC[k][0],CC[k][1],CC[k][2],QI(1),0,1);q32 px=0,py=0,pz=0;
    for(int i=0;i<=8;i++){const q32 u=QD(QI(i),QI(8)),lx=lerp(x0,x1,u),ly=lerp(y0,y1,u)-QM((QL(18,100)+QM(QL(5,100),qabs(x1-x0))),qsin(QM(M_PI,u)));q32 X,Y,Z;X=r->x+QM(tx,lx)+QM(fx,QL(42,100));Y=y+ly;Z=r->z+QM(tz,lx)+QM(fz,QL(42,100));
      if(i)trRope(px,py,pz,X,Y,Z,QL(35,1000));px=X;py=Y;pz=Z;}}
  #undef RP
}
static void trRender(void){
  if(MODE==M_VECTOR){FR=FG=FB=0;}else if(LUSHY){FR=LFOG[0];FG=LFOG[1];FB=LFOG[2];}else{FR=FOGC[0];FG=FOGC[1];FB=FOGC[2];}
  triCount=0;
  if(LUSHY)lushInit();
  drawSky();memset(zb,0,sizeof(q32)*W*H);
  setWire(QI(120),QI(220),QI(130));drawStatics(KSTv,nKST);
  setWire(QI(255),QI(220),QI(140));
  for(int i=0;i<nTL;i++){const TLamp*l=&tlamp[i];const q32 d=hyp3(l->x-CX,l->y-CY,l->z-CZ);if(d>QI(110))continue;const q32 fk=QI(1)+QM(QL(8,100),qsin(trT*7+QI(i))),C[3]={l->r,l->g,l->b};
    drawMeshO(&M_ICO,mC(2,mT(l->x,l->y,l->z),mS(QM(l->s,fk),QM(l->s,fk),QM(l->s,fk))),DO(.lit=1,.tint=C));
    if(d<QI(45)){const q32 G[3]={QM(l->r,QL(22,100)),QM(l->g,QL(22,100)),QM(l->b,QL(22,100))};drawMeshO(&M_ICO,mC(2,mT(l->x,l->y,l->z),mS(l->s*3,l->s*3,l->s*3)),DO(.lit=1,.blend=2,.tint=G));}}
  setWire(QI(230),QI(200),QI(150));for(int t=0;t<TRN;t++)if(hyp2(tlift[t].cx-CX,tlift[t].cz-CZ)<FAR)tDrawLift(&tlift[t]);
  setWire(QI(120),QI(240),QI(120));for(int c=0;c<TNC;c++)if(TCON[c].type==TE_VINE)tDrawVine(c);
  setWire(QI(255),QI(230),QI(160));for(int a=0;a<=TRN;a++)if(hyp3(track[a].x-CX,track[a].y-CY,track[a].z-CZ)<QI(30))tDrawRack(a);
  setWire(QI(255),QI(170),QI(220));for(int i=0;i<nTC;i++){const TCrit*c=&tcr[i];if(c->state==0)continue;if(hyp3(c->x-CX,c->y-CY,c->z-CZ)<QI(90)){lushFur(LC_FUR);tDrawCrit(c);lushFur(0);}}
  if(trRide.on&&trRide.type==TE_ZIP){static const q32 TR[3]={QL(4,10),QL(4,10),QL(42,100)};q32 x,y,z;tZipCable(trRide.id,qpow(clampd(QD(trRide.t,tZipDur(trRide.id)),0,QI(1)),QL(14,10)),&x,&y,&z);part3(mT(x,y-QL(15,100),z),0,0,0,QL(3,10),QL(3,10),QL(5,10),TX_FLAT,TR);}
  if(thirdPerson){setWire(QI(255),QI(120),QI(60));drawSoldier();}
  kWaterRect(TPX-TPR-QI(8),TPZ-QD((TPR+QI(8)),QL(13,10)),TPX+TPR+QI(8),TPZ+QD((TPR+QI(8)),QL(13,10)),QL(36,10),QL(9,10));
  if(hyp2(-CX,TGZ-CZ)<QI(90)){kGateSwirl(0,0,TGZ,0,trT);
    for(int i=0;i<14;i++){const q32 a=QM(trT,QL(3,10))+i*QL(45,100),x=QM(qsin(a+QI(i)),(QI(3)+i*QL(4,10))),z=TGZ+QM(qcos(QM(a,QL(13,10))),(QL(25,10)+i*QL(3,10)))+QI((i&1?3:-3)),y=QL(8,10)+QM(QL(14,10),(QL(5,10)+QM(QL(5,10),qsin(QM(trT,QL(11,10))+i*QL(23,10))))),f=QL(6,10)+QM(QL(4,10),qsin(trT*5+QI(i)));
      cMat(TX_FLAT,120*f,255*f,150*f,QI(1),2,1);kDot(x,y,z,QL(7,100));}}
  ruleAim();ruleDrawWorld();if(!thirdPerson&&PL.alive&&ruleOut)drawRuleVM();
  if(MODE==RTM)rtResolve();
  if(LUSHY){lushSplat();drawFlare();}
}

/* ---- switching ---- */
/* =====================================================================
 *  THE HEAVISIDE AND JAMES MUSEUM (PEACE, C only). In the open field in
 *  the middle of the steppe, between the trench line and the dugout, a
 *  Cornish granite hall with a slate roof, roof lights and an engine-house
 *  chimney, dedicated to Oliver Heaviside (1850-1925) and Richard D James
 *  (Aphex Twin, who grew up in Lanner, Cornwall). The west hall is
 *  Heaviside's: his four equations in chalk, a telegraph desk whose key
 *  sends Morse, a model line you can load with coils (R/L = G/C), the
 *  coaxial cable cut open, a globe under the Heaviside layer, the gilt
 *  step function, the first Faraday Medal, granite furniture and a tea
 *  pot, his bicycle. Through an open bank-vault door is the east hall: a
 *  self-playing piano, two giant teddy bears that dance to it, a wall
 *  screen that plays a picture hidden in a spectrogram, a tin-mine cart, a
 *  pasty counter, and outside a Ferret scout car and St Piran's flag.
 *  Built once the dachas are, in the PEACE lists with PEACE colliders, so
 *  the war, Chambord and Tallwood frames do not change.
 * ===================================================================== */
#define MU_WT QL(6,10)      /* wall thickness */
#define MU_WH QL(62,10)     /* wall height above the floor */
#define MU_RH QI(9)         /* ridge height above the floor */
static const q32 MX0=QI(85),MX1=QI(111),MZ0=QI(100),MZ1=QI(113),MXP=QI(98),MZC=QL(1065,10);
static q32 muLo=0,muT=0,muNow=0;static int muBuilt=0,muVisited=0,muTgt=-1,muIn=0;
static char muSay[260];static q32 muSayT=0;
static const uint8_t*pfGlyph(uint32_t cp);
static void muAddCol(q32 x0,q32 z0,q32 x1,q32 z1,q32 top){addCol((Coll){.k=1,.pc=1,.x=(x0+x1)/2,.z=(z0+z1)/2,.hx=qabs(x1-x0)/2,.hz=qabs(z1-z0)/2,.c=QI(1),.s=0,.top=top});}
static void muBox(MB*mb,q32 x0,q32 y0,q32 z0,q32 x1,q32 y1,q32 z1,int tex,Col3 col,int mat,int coll){
  mbMat=mat;mbBox(mb,qmin(x0,x1),qmin(y0,y1),qmin(z0,z1),qmax(x0,x1),qmax(y0,y1),qmax(z0,z1),tex,col,NULL);mbMat=0;if(coll)muAddCol(x0,z0,x1,z1,qmax(y0,y1));}
static void muAdd(MB*mb){addStaticTo(mb,I3,&PSTv,&nPST,&capPST);}
/* a square beam from a to b, w half wide */
static void muBeam(MB*mb,V3 a,V3 b,q32 w,Col3 col){
  V3 u=v3sub(b,a);const q32 l=hyp3(u.v[0],u.v[1],u.v[2]);if(l<QL(1,1000))return;for(int k=0;k<3;k++)u.v[k]=QD(u.v[k],l);
  V3 s1=v3cross(u,qabs(u.v[1])<QL(9,10)?V(0,QI(1),0):V(QI(1),0,0));{const q32 m=hyp3(s1.v[0],s1.v[1],s1.v[2]);for(int k=0;k<3;k++)s1.v[k]=QD(s1.v[k],m);}
  const V3 s2=v3cross(u,s1);V3 P[8];
  for(int k=0;k<8;k++){const V3 o=(k&4)?b:a;const q32 f1=(k&1)?w:-w,f2=(k&2)?w:-w;P[k]=V(o.v[0]+QM(s1.v[0],f1)+QM(s2.v[0],f2),o.v[1]+QM(s1.v[1],f1)+QM(s2.v[1],f2),o.v[2]+QM(s1.v[2],f1)+QM(s2.v[2],f2));}
  mbMat=KM_PARQ;
  mbQuadN(mb,P[1],P[3],P[7],P[5],TX_PLANK,col,s1,0);mbQuadN(mb,P[0],P[2],P[6],P[4],TX_PLANK,col,V(-s1.v[0],-s1.v[1],-s1.v[2]),0);
  mbQuadN(mb,P[2],P[3],P[7],P[6],TX_PLANK,col,s2,0);mbQuadN(mb,P[0],P[1],P[5],P[4],TX_PLANK,col,V(-s2.v[0],-s2.v[1],-s2.v[2]),0);
  mbQuadN(mb,P[0],P[1],P[3],P[2],TX_PLANK,col,V(-u.v[0],-u.v[1],-u.v[2]),0);mbQuadN(mb,P[4],P[5],P[7],P[6],TX_PLANK,col,u,0);mbMat=0;}
/* a wall along x (axis 0, z0..z1 thick) or along z (axis 1, x0..x1 thick) from a to b, with openings; a window keeps its collider */
typedef struct{q32 a,b,y0,y1;}MuOp;
static void muWall(MB*mb,int axis,q32 t0,q32 t1,q32 a,q32 b,q32 yb,q32 yt,const MuOp*op,int n,Col3 c,Col3 trim){
  q32 s=a;
  #define MWB(s0,s1,y0,y1,tx,cl,mt,co) do{if(axis==0)muBox(mb,s0,y0,t0,s1,y1,t1,tx,cl,mt,co);else muBox(mb,t0,y0,s0,t1,y1,s1,tx,cl,mt,co);}while(0)
  for(int i=0;i<=n;i++){const q32 e=i<n?op[i].a:b;
    if(e>s+QL(1,100))MWB(s,e,yb,yt,TX_CONC,c,KM_WSTONE,1);
    if(i==n)break;
    const MuOp*o=&op[i];const int win=o->y0>muT+QL(1,10);
    if(win){MWB(o->a,o->b,yb,o->y0,TX_CONC,c,KM_WSTONE,0);if(axis==0)muAddCol(o->a,t0,o->b,t1,yt);else muAddCol(t0,o->a,t1,o->b,yt);
      /* a granite sill that sticks out a little */
      if(axis==0)muBox(mb,o->a-QL(8,100),o->y0-QL(12,100),t0-QL(1,10),o->b+QL(8,100),o->y0,t1+QL(1,10),TX_CONC,trim,KM_WSTONE,0);
      else muBox(mb,t0-QL(1,10),o->y0-QL(12,100),o->a-QL(8,100),t1+QL(1,10),o->y0,o->b+QL(8,100),TX_CONC,trim,KM_WSTONE,0);}
    MWB(o->a,o->b,o->y1,yt,TX_CONC,c,KM_WSTONE,0);
    /* the lintel: a dressed granite block over the opening */
    if(axis==0)muBox(mb,o->a-QL(2,10),o->y1,t0-QL(4,100),o->b+QL(2,10),o->y1+QL(32,100),t1+QL(4,100),TX_CONC,trim,KM_WSTONE,0);
    else muBox(mb,t0-QL(4,100),o->y1,o->a-QL(2,10),t1+QL(4,100),o->y1+QL(32,100),o->b+QL(2,10),TX_CONC,trim,KM_WSTONE,0);
    s=o->b;}
  #undef MWB
}
/* extra glyphs for the blackboard: @ nabla, # partial, * cross, ` dot, % epsilon, ~ mu, $ rho */
static const uint8_t*muGlyph(char ch){
  static const uint8_t G[7][12]={
    {0,0,0xfe,0xc6,0xc6,0x6c,0x6c,0x38,0x38,0x10,0,0},{0,0,0x3c,0x06,0x06,0x3e,0x66,0xc6,0xc6,0x7c,0,0},{0,0,0,0,0xc6,0x6c,0x38,0x6c,0xc6,0,0,0},
    {0,0,0,0,0,0x18,0x18,0,0,0,0,0},{0,0,0,0,0x7c,0xc0,0x78,0xc0,0xc0,0x7c,0,0},{0,0,0,0,0x66,0x66,0x66,0x66,0x7e,0x60,0x60,0},{0,0,0,0,0x3c,0x66,0x66,0x66,0x7c,0x60,0x60,0}};
  static const char*K="@#*`%~$";const char*p=ch?strchr(K,ch):NULL;if(p)return G[p-K];return pfGlyph((uint8_t)ch);}
/* a line of pixel-font text on a wall facing (nx,nz), centred on (cx,cy,cz), p metres a font pixel */
static void muText(MB*mb,const char*s,q32 cx,q32 cy,q32 cz,q32 nx,q32 nz,q32 p,Col3 col,int mat,int glyphs){
  const int n=(int)strlen(s);const q32 rx=-nz,rz=nx,w=n*8*p,ox=cx+QM(nx,QL(12,1000))-QM(rx,w/2),oz=cz+QM(nz,QL(12,1000))-QM(rz,w/2),top=cy+6*p;
  mbMat=mat;
  for(int i=0;i<n;i++){if(s[i]==' ')continue;const uint8_t*g=glyphs?muGlyph(s[i]):pfGlyph((uint8_t)s[i]);
    for(int r=0;r<12;r++){int b=0;while(b<8){if(!(g[r]&(0x80>>b))){b++;continue;}int e=b;while(e<8&&(g[r]&(0x80>>e)))e++;
      const q32 u0=(i*8+b)*p,u1=(i*8+e)*p,y1=top-r*p,y0=y1-p;
      mbQuadN(mb,V(ox+QM(rx,u0),y0,oz+QM(rz,u0)),V(ox+QM(rx,u1),y0,oz+QM(rz,u1)),V(ox+QM(rx,u1),y1,oz+QM(rz,u1)),V(ox+QM(rx,u0),y1,oz+QM(rz,u0)),TX_FLAT,col,V(nx,0,nz),0);b=e;}}}
  mbMat=0;
}
/* the spectrogram picture: their initials, read off the pixel font */
#define MU_SC 48
#define MU_SR 12
static uint8_t muImg[MU_SR][MU_SC];
static void muImgInit(void){const char*s="OH+RDJ";for(int c=0;c<6;c++){const uint8_t*g=pfGlyph((uint8_t)s[c]);for(int r=0;r<MU_SR;r++)for(int b=0;b<8;b++)muImg[r][c*8+b]=(g[r]>>(7-b))&1;}}

/* ---- the building ---- */
static void muBuilding(void){
  const q32 F=muT,WT=MU_WT,E=F+MU_WH,R=F+MU_RH;
  const Col3 GR=kc(TX_CONC,QI(150),QI(148),QI(140)),GRL=kc(TX_CONC,QI(196),QI(192),QI(182)),SL=kc(TX_ROOF,QI(70),QI(76),QI(88)),PLS=kc(TX_CONC,QI(226),QI(220),QI(204)),
    DK=kc(TX_PLANK,QI(84),QI(56),QI(36)),BRK=kc(TX_BRICK,QI(150),QI(76),QI(54));
  MB mb;mbInit(&mb,QI(32));
  /* the granite plinth the floor sits on, with steps up to both doors */
  muBox(&mb,MX0,muLo,MZ0,MX1,F-QL(2,100),MZ1,TX_CONC,GR,KM_WSTONE,0);muAddCol(MX0,MZ0,MX1,MZ1,F);
  static const q32 DX[2]={QL(915,10),QL(1045,10)};
  for(int d=0;d<2;d++){const q32 g=terrainH(DX[d],MZ0-QI(1)),h=F-g;const int n=clampi(QT(qceil(QD(h,QL(28,100)))),0,9);
    for(int k=0;k<n;k++){const q32 top=F-QD(QM(h,QI(k+1)),QI(n+1)),z1=MZ0-QM(QI(k),QL(34,100)),z0=z1-QL(34,100);
      muBox(&mb,DX[d]-QL(17,10)-k*QL(5,100),muLo,z0,DX[d]+QL(17,10)+k*QL(5,100),top,z1,TX_CONC,GRL,KM_WSTONE,1);}}
  muAdd(&mb);mbInit(&mb,QI(32));
  /* floors: oak parquet in Heaviside's hall, black and white tiles in the other */
  mbMat=KM_PARQ;mbBox(&mb,MX0+WT,F-QL(2,100),MZ0+WT,MXP,F,MZ1-WT,TX_PLANK,kc(TX_PLANK,QI(176),QI(126),QI(78)),NULL);mbMat=0;
  mbMat=KM_TILE;for(int i=0;i<24;i++)for(int j=0;j<23;j++){const q32 x0=MXP+i*QL(5,10),z0=MZ0+WT+j*QL(5,10);if(x0>=MX1-WT||z0>=MZ1-WT)continue;
    const Col3 c=((i+j)&1)?kc(TX_FLAT,QI(28),QI(28),QI(32)):kc(TX_FLAT,QI(232),QI(228),QI(220));
    mbQuadN(&mb,V(x0,F,z0),V(qmin(x0+QL(5,10),MX1-WT),F,z0),V(qmin(x0+QL(5,10),MX1-WT),F,qmin(z0+QL(5,10),MZ1-WT)),V(x0,F,qmin(z0+QL(5,10),MZ1-WT)),TX_FLAT,c,V(0,QI(1),0),0);}mbMat=0;
  muAdd(&mb);mbInit(&mb,QI(32));
  /* walls: two doors and four windows on the south front, high windows on the north, blank ends for the board and the screen */
  {const MuOp OS[6]={{QI(87),QI(89),F+QI(2),F+QL(42,10)},{QL(905,10),QL(925,10),F,F+QL(32,10)},{QL(945,10),QI(96),F+QI(2),F+QL(42,10)},
                    {QI(100),QL(1015,10),F+QI(2),F+QL(42,10)},{QL(1035,10),QL(1055,10),F,F+QL(32,10)},{QI(107),QI(109),F+QI(2),F+QL(42,10)}};
   muWall(&mb,0,MZ0,MZ0+WT,MX0,MX1,muLo,E,OS,6,GR,GRL);
   const MuOp ON[4]={{QI(87),QI(89),F+QI(2),F+QL(42,10)},{QI(93),QI(95),F+QI(2),F+QL(42,10)},{QI(101),QI(103),F+QI(2),F+QL(42,10)},{QI(105),QI(107),F+QI(2),F+QL(42,10)}};
   muWall(&mb,0,MZ1-WT,MZ1,MX0,MX1,muLo,E,ON,4,GR,GRL);
   muWall(&mb,1,MX0,MX0+WT,MZ0+WT,MZ1-WT,muLo,E,NULL,0,GR,GRL);muWall(&mb,1,MX1-WT,MX1,MZ0+WT,MZ1-WT,muLo,E,NULL,0,GR,GRL);
   /* the partition, opened in the middle for the vault door */
   const MuOp OP[1]={{QL(1055,10),QL(1075,10),F,F+QL(23,10)}};muWall(&mb,1,MXP-QL(3,10),MXP+QL(3,10),MZ0+WT,MZ1-WT,F,E,OP,1,PLS,GRL);}
  /* lime-washed plaster on the inside faces */
  muBox(&mb,MX0+WT,F,MZ0+WT,MX0+WT+QL(2,100),E,MZ1-WT,TX_CONC,PLS,0,0);muBox(&mb,MX1-WT-QL(2,100),F,MZ0+WT,MX1-WT,E,MZ1-WT,TX_CONC,PLS,0,0);
  /* a cornice and quoins */
  muBox(&mb,MX0-QL(15,100),E-QL(3,10),MZ0-QL(15,100),MX1+QL(15,100),E,MZ0+QL(1,10),TX_CONC,GRL,KM_WSTONE,0);muBox(&mb,MX0-QL(15,100),E-QL(3,10),MZ1-QL(1,10),MX1+QL(15,100),E,MZ1+QL(15,100),TX_CONC,GRL,KM_WSTONE,0);
  for(int c=0;c<4;c++){const q32 x=(c&1)?MX1:MX0,z=(c&2)?MZ1:MZ0;for(int k=0;k<7;k++){const q32 y=F+QM(QI(k),QL(9,10)),l=(k&1)?QL(55,100):QL(35,100);
    muBox(&mb,x-((c&1)?l:QL(6,100)),y,z-((c&2)?l:QL(6,100)),x+((c&1)?QL(6,100):l),y+QL(45,100),z+((c&2)?QL(6,100):l),TX_CONC,GRL,KM_WSTONE,0);}}
  /* gables */
  for(int e=0;e<2;e++){const q32 xo=e?MX1:MX0,xi=e?MX1-WT:MX0+WT;const V3 no=V(e?QI(1):QI(-1),0,0),ni=V(e?QI(-1):QI(1),0,0);mbMat=KM_WSTONE;
    mbTri(&mb,V(xo,E,MZ0),V(xo,E,MZ1),V(xo,R,MZC),TX_CONC,GR,7,0,&no,NULL);mbTri(&mb,V(xi,E,MZ0),V(xi,E,MZ1),V(xi,R,MZC),TX_CONC,PLS,7,0,&ni,NULL);mbMat=0;}
  muAdd(&mb);mbInit(&mb,QI(32));
  /* the slate roof, with four roof lights a side, and the timber trusses under it */
  {const q32 xa=MX0-QL(4,10),xb=MX1+QL(4,10),ye=E-QL(25,100);static const q32 HX[8]={QI(87),QI(91),QI(93),QI(97),QI(99),QI(103),QI(105),QI(109)};
   for(int side=0;side<2;side++){const q32 ze=side?MZ1+QL(4,10):MZ0-QL(4,10);const V3 nr=V(0,QI(1),side?QL(55,100):-QL(55,100));
     #define RP(x,f) V((x),lerp(ye,R,(f)),lerp(ze,MZC,(f)))
     q32 x=xa;mbMat=KM_SLATE;
     for(int h=0;h<=4;h++){const q32 e=h<4?HX[h*2]:xb;mbQuadN(&mb,RP(x,0),RP(e,0),RP(e,QI(1)),RP(x,QI(1)),TX_ROOF,SL,nr,1);if(h==4)break;
       const q32 a=HX[h*2],b=HX[h*2+1];mbQuadN(&mb,RP(a,0),RP(b,0),RP(b,QL(3,10)),RP(a,QL(3,10)),TX_ROOF,SL,nr,1);mbQuadN(&mb,RP(a,QL(75,100)),RP(b,QL(75,100)),RP(b,QI(1)),RP(a,QI(1)),TX_ROOF,SL,nr,1);x=b;}
     mbMat=KM_STEEL;
     for(int h=0;h<4;h++)for(int k=0;k<=4;k++){const q32 bx=HX[h*2]+QM(QI(k),QD(HX[h*2+1]-HX[h*2],QI(4)));const V3 a=RP(bx-QL(4,100),QL(3,10)),b=RP(bx+QL(4,100),QL(3,10)),c=RP(bx+QL(4,100),QL(75,100)),d=RP(bx-QL(4,100),QL(75,100));
       mbQuadN(&mb,V(a.v[0],a.v[1]+QL(5,100),a.v[2]),V(b.v[0],b.v[1]+QL(5,100),b.v[2]),V(c.v[0],c.v[1]+QL(5,100),c.v[2]),V(d.v[0],d.v[1]+QL(5,100),d.v[2]),TX_FLAT,kc(TX_FLAT,QI(40),QI(44),QI(40)),nr,1);}
     mbMat=0;
     #undef RP
   }
   mbMat=KM_SLATE;mbBox(&mb,xa,R-QL(12,100),MZC-QL(18,100),xb,R+QL(12,100),MZC+QL(18,100),TX_CONC,kc(TX_CONC,QI(96),QI(90),QI(86)),NULL);mbMat=0;
   for(int k=0;k<6;k++){const q32 x=QI(88)+QM(QI(k),QL(38,10));
     muBox(&mb,x-QL(12,100),E-QL(35,100),MZ0+WT,x+QL(12,100),E-QL(5,100),MZ1-WT,TX_PLANK,DK,KM_PARQ,0);muBox(&mb,x-QL(1,10),E-QL(5,100),MZC-QL(1,10),x+QL(1,10),R-QL(15,100),MZC+QL(1,10),TX_PLANK,DK,KM_PARQ,0);
     for(int s=0;s<2;s++){const q32 z0=s?MZ1-WT:MZ0+WT;muBeam(&mb,V(x,E-QL(1,10),z0),V(x,R-QL(25,100),MZC),QL(7,100),DK);}}}
  /* the engine-house chimney on the north-east corner: a granite base and a tapering brick stack */
  {const q32 cx=QL(1103,10),cz=QL(1123,10);muBox(&mb,cx-QL(12,10),muLo,cz-QL(12,10),cx+QL(12,10),F+QI(8),cz+QL(12,10),TX_CONC,GR,KM_WSTONE,1);
   muBox(&mb,cx-QL(13,10),F+QI(8),cz-QL(13,10),cx+QL(13,10),F+QL(83,10),cz+QL(13,10),TX_CONC,GRL,KM_WSTONE,0);
   mbCyl(&mb,cx,cz,F+QL(83,10),F+QI(17),QL(95,100),QL(7,10),14,TX_BRICK,BRK,0);mbCyl(&mb,cx,cz,F+QI(17),F+QL(176,10),QL(82,100),QL(82,100),14,TX_CONC,GRL,0);
   mbCyl(&mb,cx,cz,F+QL(1755,100),F+QL(176,10),QL(6,10),QL(6,10),14,TX_FLAT,kc(TX_FLAT,QI(20),QI(18),QI(18)),1);}
  muAdd(&mb);mbInit(&mb,QI(32));
  /* lettering: over the front, and the two names inside */
  {const Col3 GILT=kc(TX_FLAT,QI(232),QI(186),QI(84));
   muText(&mb,"HEAVISIDE & JAMES MUSEUM",MXP,F+QL(505,100),MZ0,0,QI(-1),QL(54,1000),GILT,KM_GILT,0);
   muText(&mb,"OLIVER HEAVISIDE 1850-1925",MX0+WT+QL(25,1000),F+QL(44,10),MZC,QI(1),0,QL(44,1000),GILT,KM_GILT,0);
   muText(&mb,"RICHARD D JAMES - APHEX TWIN",MX1-WT-QL(25,1000),F+QL(44,10),MZC,QI(-1),0,QL(44,1000),GILT,KM_GILT,0);
   muText(&mb,"ELECTROMAGNETISM",QI(918),F+QL(52,10),MZ1-WT-QL(1,100),0,QI(-1),QL(3,100),GILT,KM_GILT,0);
   muText(&mb,"ELECTRONIC MUSIC",QL(1042,10),F+QL(52,10),MZ1-WT-QL(1,100),0,QI(-1),QL(3,100),GILT,KM_GILT,0);}
  muAdd(&mb);
}

/* ---- Heaviside's hall ---- */
static void muHeaviside(void){
  const q32 F=muT;
  const Col3 OAK=kc(TX_PLANK,QI(150),QI(100),QI(58)),DK=kc(TX_PLANK,QI(84),QI(56),QI(36)),BR=kc(TX_FLAT,QI(214),QI(170),QI(82)),CU=kc(TX_FLAT,QI(200),QI(110),QI(64)),
    CH=kc(TX_FLAT,QI(236),QI(236),QI(226)),BB=kc(TX_FLAT,QI(36),QI(56),QI(44)),GRN=kc(TX_CONC,QI(128),QI(124),QI(120)),BLK=kc(TX_FLAT,QI(24),QI(24),QI(26)),
    CRM=kc(TX_FLAT,QI(232),QI(222),QI(184)),GILT=kc(TX_FLAT,QI(236),QI(190),QI(78));
  MB mb;mbInit(&mb,QI(32));
  /* the blackboard on the west wall, his four equations in chalk */
  {const q32 x=MX0+MU_WT+QL(2,100);
   muBox(&mb,x,F+QL(9,10),QL(1024,10),x+QL(1,10),F+QL(37,10),QL(1106,10),TX_PLANK,DK,KM_PARQ,0);
   muBox(&mb,x+QL(1,10),F+QI(1),QL(1025,10),x+QL(12,100),F+QL(36,10),QL(1105,10),TX_FLAT,BB,0,0);
   muBox(&mb,x,F+QL(9,10),QL(1025,10),x+QL(22,100),F+QL(97,100),QL(1105,10),TX_PLANK,DK,KM_PARQ,0);
   const q32 bx=x+QL(12,100);
   muText(&mb,"MAXWELL'S EQUATIONS, AS HEAVISIDE WROTE THEM (1885)",bx,F+QL(336,100),MZC,QI(1),0,QL(19,1000),CH,0,0);
   muText(&mb,"@`E = $/%0",bx,F+QL(285,100),MZC,QI(1),0,QL(34,1000),CH,0,1);
   muText(&mb,"@`B = 0",bx,F+QL(235,100),MZC,QI(1),0,QL(34,1000),CH,0,1);
   muText(&mb,"@*E = -#B/#t",bx,F+QL(185,100),MZC,QI(1),0,QL(34,1000),CH,0,1);
   muText(&mb,"@*B = ~0J + ~0%0 #E/#t",bx,F+QL(135,100),MZC,QI(1),0,QL(34,1000),CH,0,1);}
  /* the telegraph desk: key, sounder, a galvanometer */
  muBox(&mb,QI(87),F+QL(74,100),QL(1113,10),QI(90),F+QL(8,10),QL(1124,10),TX_PLANK,OAK,KM_PARQ,1);
  for(int i=0;i<4;i++)muBox(&mb,QI(87)+(i&1)*QL(29,10),F,QL(1113,10)+(i>>1)*QL(103,100),QI(87)+(i&1)*QL(29,10)+QL(8,100),F+QL(74,100),QL(1113,10)+(i>>1)*QL(103,100)+QL(8,100),TX_PLANK,DK,KM_PARQ,0);
  muBox(&mb,QL(879,10),F+QL(8,10),QL(11162,100),QL(889,10),F+QL(84,100),QL(11178,100),TX_PLANK,DK,KM_PARQ,0);       /* key base */
  muBox(&mb,QL(890,10),F+QL(8,10),QL(11160,100),QL(896,10),F+QL(86,100),QL(11180,100),TX_FLAT,BLK,0,0);             /* sounder base */
  for(int k=0;k<2;k++)mbCyl(&mb,QL(8915,100)+k*QL(3,10),QL(1117,10),F+QL(86,100),F+QL(101,100),QL(4,100),QL(4,100),8,TX_FLAT,CU,1);
  {const int st=mb.n;mbCyl(&mb,0,0,0,QL(6,100),QL(14,100),QL(14,100),14,TX_FLAT,BR,1);mbXf(&mb,st,mC(2,mT(QL(8975,100),F+QL(96,100),QL(11225,100)),mRX(M_PI/2)));}
  /* a chair */
  muBox(&mb,QL(882,10),F+QL(45,100),QL(1092,10),QL(892,10),F+QL(5,10),QL(1102,10),TX_PLANK,OAK,KM_PARQ,0);muBox(&mb,QL(882,10),F+QL(5,10),QL(1089,10),QL(892,10),F+QI(1),QL(1092,10),TX_PLANK,OAK,KM_PARQ,0);
  for(int i=0;i<4;i++)muBox(&mb,QL(882,10)+(i&1)*QL(95,100),F,QL(1092,10)+(i>>1)*QL(95,100),QL(882,10)+(i&1)*QL(95,100)+QL(5,100),F+QL(45,100),QL(1092,10)+(i>>1)*QL(95,100)+QL(5,100),TX_PLANK,OAK,KM_PARQ,0);
  muText(&mb,"TELEGRAPH CLERK, NEWCASTLE 1868-74",QL(885,10),F+QL(165,100),MZ1-MU_WT-QL(1,100),0,QI(-1),QL(17,1000),GILT,KM_GILT,0);
  /* the model line: a long bench, seven little poles, one wire */
  muBox(&mb,QI(91),F,QL(1115,10),QI(97),F+QL(8,10),QL(1123,10),TX_PLANK,OAK,KM_PARQ,1);
  for(int i=0;i<7;i++){const q32 x=QL(914,10)+QM(QI(i),QL(9,10));muBox(&mb,x-QL(2,100),F+QL(8,10),QL(1117,10),x+QL(2,100),F+QL(138,100),QL(1121,10),TX_PLANK,DK,KM_PARQ,0);
    muBox(&mb,x-QL(2,100),F+QL(13,10),QL(1116,10),x+QL(2,100),F+QL(134,100),QL(1122,10),TX_PLANK,DK,KM_PARQ,0);}
  muBox(&mb,QL(914,10),F+QL(1355,1000),QL(11188,100),QL(968,10),F+QL(1365,1000),QL(11192,100),TX_FLAT,CU,0,0);
  muText(&mb,"R/L = G/C",QI(94),F+QL(165,100),MZ1-MU_WT-QL(1,100),0,QI(-1),QL(34,1000),GILT,KM_GILT,0);
  /* the coaxial cable, cut open in steps */
  muBox(&mb,QL(897,10),F,QL(1036,10),QL(923,10),F+QL(7,10),QL(1044,10),TX_PLANK,OAK,KM_PARQ,1);
  kHCyl(&mb,0,QL(899,10),QL(906,10),QI(104),F+QL(115,100),QL(4,10),16,BLK,0);kHCyl(&mb,0,QL(906,10),QL(911,10),QI(104),F+QL(115,100),QL(36,100),16,CU,KM_STEEL);
  kHCyl(&mb,0,QL(911,10),QL(916,10),QI(104),F+QL(115,100),QL(3,10),16,CRM,0);kHCyl(&mb,0,QL(916,10),QL(921,10),QI(104),F+QL(115,100),QL(9,100),10,CU,KM_STEEL);
  for(int k=0;k<2;k++)muBox(&mb,QL(902,10)+k*QL(13,10),F+QL(7,10),QL(1038,10),QL(906,10)+k*QL(13,10),F+QL(78,100),QL(1042,10),TX_FLAT,BR,KM_GILT,0);
  /* the globe's pedestal */
  {const int st=mb.n;mbMat=KM_MARBLE;mbCyl(&mb,0,0,0,QL(11,10),QL(45,100),QL(3,10),12,TX_CONC,kc(TX_CONC,QI(220),QI(214),QI(204)),1);mbMat=0;mbXf(&mb,st,mT(QI(92),F,QI(108)));pCirc(QI(92),QI(108),QL(5,10),F+QL(11,10)-terrainH(QI(92),QI(108)));}
  /* the step function in gilt on a plinth */
  muBox(&mb,QL(942,10),F,QL(1038,10),QL(962,10),F+QL(5,10),QL(1046,10),TX_CONC,GRN,KM_GRANITE,1);
  muBox(&mb,QL(943,10),F+QL(5,10),QL(1039,10),QL(952,10),F+QL(62,100),QL(1045,10),TX_FLAT,GILT,KM_GILT,0);
  muBox(&mb,QL(952,10)-QL(6,100),F+QL(5,10),QL(1039,10),QL(952,10)+QL(6,100),F+QL(15,10),QL(1045,10),TX_FLAT,GILT,KM_GILT,0);
  muBox(&mb,QL(952,10),F+QL(138,100),QL(1039,10),QL(961,10),F+QL(15,10),QL(1045,10),TX_FLAT,GILT,KM_GILT,0);
  muText(&mb,"H(t)",QI(952)/10,F+QL(25,100),QL(1038,10),0,QI(-1),QL(3,100),GILT,KM_GILT,0);
  /* Homefield: granite furniture, a tea pot */
  muBox(&mb,QL(954,10),F,QL(1080,10),QL(962,10),F+QL(74,100),QL(1090,10),TX_CONC,GRN,KM_GRANITE,1);
  muBox(&mb,QL(941,10),F,QL(1081,10),QL(949,10),F+QL(45,100),QL(1089,10),TX_CONC,GRN,KM_GRANITE,1);
  muBox(&mb,QL(967,10),F,QL(1081,10),QL(975,10),F+QL(45,100),QL(1089,10),TX_CONC,GRN,KM_GRANITE,1);
  {const Col3 TP=kc(TX_FLAT,QI(120),QI(62),QI(40));int st=mb.n;mbCyl(&mb,0,0,0,QL(16,100),QL(9,100),QL(11,100),10,TX_FLAT,TP,1);mbCyl(&mb,0,0,QL(16,100),QL(2,10),QL(6,100),QL(2,100),8,TX_FLAT,TP,1);
   mbBox(&mb,QL(9,100),QL(6,100),-QL(1,100),QL(17,100),QL(8,100),QL(1,100),TX_FLAT,TP,NULL);mbXf(&mb,st,mT(QL(956,10),F+QL(74,100),QL(1085,10)));
   for(int c=0;c<2;c++){st=mb.n;mbCyl(&mb,0,0,0,QL(7,100),QL(4,100),QL(45,1000),8,TX_FLAT,CRM,1);mbXf(&mb,st,mT(QL(9595,100)+c*QL(15,100),F+QL(74,100),QL(1083,10)));}}
  /* the Faraday Medal cabinet, with his three volumes */
  muBox(&mb,QL(869,10),F,QL(1013,10),QL(883,10),F+QI(1),QL(1027,10),TX_PLANK,OAK,KM_PARQ,1);
  for(int i=0;i<4;i++){const q32 x=(i&1)?QL(882,10):QL(869,10),z=(i&2)?QL(1026,10):QL(1013,10);muBox(&mb,x,F+QI(1),z,x+QL(1,10),F+QL(18,10),z+QL(1,10),TX_FLAT,BR,KM_GILT,0);}
  muBox(&mb,QL(869,10),F+QL(18,10),QL(1013,10),QL(883,10),F+QL(186,100),QL(1027,10),TX_PLANK,OAK,KM_PARQ,0);
  for(int v=0;v<3;v++){const q32 x=QL(8715,100)+v*QL(9,100);muBox(&mb,x,F+QI(1),QL(1016,10),x+QL(8,100),F+QL(126,100),QL(10184,100),TX_FLAT,kc(TX_FLAT,QI(110),QI(30),QI(34)),0,0);
    muBox(&mb,x+QL(1,100),F+QL(12,10),QL(10157,100),x+QL(7,100),F+QL(122,100),QL(10161,100),TX_FLAT,GILT,KM_GILT,0);}
  muBox(&mb,MXP-QL(32,100),F+QL(13,10),QL(1043,10),MXP-QL(3,10),F+QL(17,10),QL(1049,10),TX_FLAT,GILT,KM_GILT,0);
  muAdd(&mb);
}
/* ---- Richard D James's hall ---- */
static void muJames(void){
  const q32 F=muT;
  const Col3 ST=kc(TX_FLAT,QI(150),QI(154),QI(160)),STD=kc(TX_FLAT,QI(96),QI(100),QI(108)),PB=kc(TX_FLAT,QI(18),QI(18),QI(22)),OAK=kc(TX_PLANK,QI(150),QI(100),QI(58)),
    RUST=kc(TX_FLAT,QI(120),QI(64),QI(40)),TIN=kc(TX_FLAT,QI(200),QI(204),QI(210)),PAS=kc(TX_FLAT,QI(214),QI(150),QI(72)),OLV=kc(TX_CAMO,QI(92),QI(104),QI(62)),BLK=kc(TX_FLAT,QI(30),QI(30),QI(32));
  MB mb;mbInit(&mb,QI(32));
  /* the vault: a steel ring round the opening, the door swung right open on its hinge */
  {const q32 x=MXP+QL(3,10)+QL(1,100),cy=F+QL(132,100),cz=MZC;const int NS=32;mbMat=KM_STEEL;
   for(int i=0;i<NS;i++){const q32 a0=i*TAU/NS,a1=(i+1)*TAU/NS;const q32 y00=cy+QM(qcos(a0),QL(145,100)),y01=cy+QM(qcos(a1),QL(145,100)),y10=cy+QM(qcos(a0),QL(18,10)),y11=cy+QM(qcos(a1),QL(18,10));
     if(qmin(qmin(y00,y01),qmin(y10,y11))<F+QL(2,100))continue;
     mbQuadN(&mb,V(x,y00,cz+QM(qsin(a0),QL(145,100))),V(x,y01,cz+QM(qsin(a1),QL(145,100))),V(x,y11,cz+QM(qsin(a1),QL(18,10))),V(x,y10,cz+QM(qsin(a0),QL(18,10))),TX_FLAT,ST,V(QI(1),0,0),0);}
   mbMat=0;
   kHCyl(&mb,1,QL(1085,10),QI(109),QI(100),cy,QL(13,10),24,ST,KM_STEEL);
   for(int i=0;i<12;i++){const q32 a=i*TAU/12;muBox(&mb,QI(100)+QM(qsin(a),QL(105,100))-QL(5,100),cy+QM(qcos(a),QL(105,100))-QL(5,100),QL(1083,10),QI(100)+QM(qsin(a),QL(105,100))+QL(5,100),cy+QM(qcos(a),QL(105,100))+QL(5,100),QL(1085,10),TX_FLAT,STD,KM_STEEL,0);}
   muBox(&mb,MXP+QL(3,10),F+QL(7,10),QL(1082,10),QL(987,10),F+QL(19,10),QL(1093,10),TX_FLAT,STD,KM_STEEL,0);
   muAddCol(MXP+QL(3,10),QL(1084,10),QL(1013,10),QL(1091,10),F+QL(26,10));}
  /* the self-playing grand piano: case, lid up on its stick, legs, a bench nobody sits on */
  {const q32 x0=QL(1027,10),x1=QL(1043,10),z0=QL(1089,10),z1=QL(1116,10);
   muBox(&mb,x0,F+QL(62,100),z0,x1,F+QL(98,100),z1-QL(6,10),TX_FLAT,PB,KM_PAINT,0);
   muBox(&mb,x0+QL(3,10),F+QL(62,100),z1-QL(6,10),x1,F+QL(98,100),z1,TX_FLAT,PB,KM_PAINT,0);
   muBox(&mb,x0,F+QL(62,100),z0-QL(25,100),x1,F+QL(72,100),z0,TX_FLAT,PB,KM_PAINT,0);   /* key bed */
   muBox(&mb,x0,F+QL(72,100),z0-QL(25,100),x0+QL(5,100),F+QL(88,100),z0,TX_FLAT,PB,KM_PAINT,0);muBox(&mb,x1-QL(5,100),F+QL(72,100),z0-QL(25,100),x1,F+QL(88,100),z0,TX_FLAT,PB,KM_PAINT,0);
   mbMat=KM_PAINT;mbQuadN(&mb,V(x0,F+QL(98,100),z0+QL(3,10)),V(x0,F+QL(98,100),z1),V(x0+QL(113,100),F+QL(211,100),z1-QL(2,10)),V(x0+QL(113,100),F+QL(211,100),z0+QL(4,10)),TX_FLAT,PB,V(QI(-1),QI(1),0),1);mbMat=0;
   muBox(&mb,x0+QL(94,100),F+QL(98,100),z0+QL(14,10),x0+QL(97,100),F+QL(192,100),z0+QL(143,100),TX_FLAT,PB,0,0);
   for(int l=0;l<3;l++){const q32 lx=l==2?(x0+x1)/2:l?x1-QL(15,100):x0+QL(15,100),lz=l==2?z1-QL(3,10):z0+QL(1,10);muBox(&mb,lx-QL(6,100),F,lz-QL(6,100),lx+QL(6,100),F+QL(62,100),lz+QL(6,100),TX_FLAT,PB,KM_PAINT,0);}
   muAddCol(x0,z0-QL(25,100),x1,z1,F+QI(1));
   muBox(&mb,QL(1029,10),F+QL(46,100),QL(1076,10),QL(1041,10),F+QL(52,100),QL(1081,10),TX_FLAT,PB,KM_PAINT,0);
   for(int i=0;i<4;i++)muBox(&mb,QL(1030,10)+(i&1)*QL(1,1),F,QL(1077,10)+(i>>1)*QL(3,10),QL(10306,100)+(i&1)*QL(1,1),F+QL(46,100),QL(1080,10)+(i>>1)*QL(3,10)-QL(26,100),TX_FLAT,PB,0,0);}
  /* the screen on the east wall */
  {const q32 x=MX1-MU_WT-QL(2,100);muBox(&mb,x-QL(14,100),F+QL(9,10),QL(1024,10),x,F+QL(37,10),QL(1106,10),TX_FLAT,BLK,KM_PAINT,0);
   muBox(&mb,x-QL(3,10),F,QL(1050,10),x,F+QL(9,10),QL(1080,10),TX_FLAT,BLK,KM_PAINT,0);}
  /* the tin-mine cart full of tin, on a stretch of rail */
  {const q32 cx=QL(1005,10),cz=QI(102);for(int r=0;r<2;r++)muBox(&mb,cx-QL(16,10),F,cz-QL(3,10)+r*QL(6,10)-QL(2,100),cx+QL(16,10),F+QL(6,100),cz-QL(3,10)+r*QL(6,10)+QL(2,100),TX_FLAT,RUST,KM_IRON,0);
   for(int s=0;s<7;s++)muBox(&mb,cx-QL(15,10)+s*QL(5,10)-QL(6,100),F,cz-QL(5,10),cx-QL(15,10)+s*QL(5,10)+QL(6,100),F+QL(3,100),cz+QL(5,10),TX_PLANK,OAK,KM_PARQ,0);
   muBox(&mb,cx-QL(7,10),F+QL(25,100),cz-QL(45,100),cx+QL(7,10),F+QL(95,100),cz+QL(45,100),TX_FLAT,RUST,KM_IRON,1);
   for(int w=0;w<4;w++)kHCyl(&mb,1,cz+((w&1)?QL(36,100):-QL(42,100)),cz+((w&1)?QL(42,100):-QL(36,100)),cx+((w&2)?QL(45,100):-QL(45,100)),F+QL(16,100),QL(16,100),10,RUST,KM_IRON);
   for(int k=0;k<9;k++){const q32 ix=cx-QL(45,100)+(k%3)*QL(3,10),iz=cz-QL(28,100)+(k/3%3)*QL(26,100);muBox(&mb,ix-QL(12,100),F+QL(95,100),iz-QL(6,100),ix+QL(12,100),F+QL(95,100)+QL(8,100),iz+QL(6,100),TX_FLAT,TIN,KM_STEEL,0);}
   muBox(&mb,cx-QL(2,10),F+QL(103,100),cz-QL(1,10),cx+QL(15,100),F+QL(124,100),cz+QL(14,100),TX_CONC,kc(TX_CONC,QI(44),QI(36),QI(32)),KM_WSTONE,0);}
  /* the pasty counter */
  {muBox(&mb,QL(1084,10),F,QL(1008,10),QL(1102,10),F+QI(1),QL(1021,10),TX_PLANK,OAK,KM_PARQ,1);muBox(&mb,QL(1082,10),F+QI(1),QL(1006,10),QL(1104,10),F+QL(105,100),QL(1023,10),TX_FLAT,kc(TX_FLAT,QI(232),QI(228),QI(220)),KM_MARBLE,0);
   for(int p=0;p<5;p++){const int st=mb.n;mbCyl(&mb,0,0,0,QL(9,100),QL(14,100),QL(1,10),10,TX_FLAT,PAS,1);for(int k=0;k<5;k++)mbBox(&mb,-QL(13,100)+k*QL(6,100),QL(8,100),-QL(15,1000),-QL(10,100)+k*QL(6,100),QL(12,100),QL(15,1000),TX_FLAT,PAS,NULL);
     mbXf(&mb,st,mC(3,mT(QL(1088,10)+QM(QI(p%3),QL(36,100)),F+QL(105,100),QL(1011,10)+QM(QI(p/3),QL(4,10))),mRY(p*QL(7,10)),mS(QI(1),QL(8,10),QL(65,100))));}}
  /* the Ferret scout car on the lawn by the east door */
  {const q32 fx=QL(1075,10),fz=QL(955,10),g=terrainH(fx,fz);const int st=mb.n;
   mbMat=KM_PAINT;mbBox(&mb,-QL(9,10),QL(45,100),-QL(18,10),QL(9,10),QL(14,10),QL(18,10),TX_CAMO,OLV,NULL);
   mbBox(&mb,-QL(8,10),QL(14,10),-QL(7,10),QL(8,10),QL(17,10),QL(9,10),TX_CAMO,OLV,NULL);
   mbCyl(&mb,0,QL(1,10),QL(17,10),QL(22,10),QL(5,10),QL(45,100),10,TX_CAMO,OLV,1);
   mbBox(&mb,-QL(85,100),QL(9,10),QL(16,10),QL(85,100),QL(14,10),QL(22,10),TX_CAMO,OLV,NULL);mbMat=0;
   for(int w=0;w<4;w++){const int s2=mb.n;mbCyl(&mb,0,0,-QL(14,100),QL(14,100),QL(45,100),QL(45,100),12,TX_FLAT,BLK,1);mbXf(&mb,s2,mC(2,mT((w&1)?QL(95,100):-QL(95,100),QL(45,100),(w&2)?QL(115,100):-QL(115,100)),mRZ(M_PI/2)));}
   mbXf(&mb,st,mC(2,mT(fx,g,fz),mRY(QL(35,100))));
   addCol((Coll){.k=1,.pc=1,.x=fx,.z=fz,.hx=QI(1),.hz=QL(23,10),.c=qcos(QL(35,100)),.s=qsin(QL(35,100)),.top=g+QL(22,10)});}
  /* St Piran's flagpole by the east door */
  {const q32 px=QL(1116,10),pz=QL(984,10),g=terrainH(px,pz);mbCyl(&mb,px,pz,g-QL(2,10),g+QL(75,10),QL(7,100),QL(45,1000),8,TX_FLAT,kc(TX_FLAT,QI(230),QI(230),QI(226)),1);pCirc(px,pz,QL(15,100),QI(7));
   muBox(&mb,px-QL(4,10),g-QL(2,10),pz-QL(4,10),px+QL(4,10),g+QL(25,100),pz+QL(4,10),TX_CONC,kc(TX_CONC,QI(150),QI(148),QI(140)),KM_WSTONE,0);}
  muAdd(&mb);
}

/* ---- the new exhibits: an energy-flow table, the moving charge, the word cabinet; the drill machine, the bouncing ball, the tuning bench ---- */
static void muAnnex(void){
  const q32 F=muT;
  const Col3 OAK=kc(TX_PLANK,QI(150),QI(100),QI(58)),DK=kc(TX_PLANK,QI(84),QI(56),QI(36)),CU=kc(TX_FLAT,QI(200),QI(110),QI(64)),BLK=kc(TX_FLAT,QI(26),QI(26),QI(30)),
    GILT=kc(TX_FLAT,QI(236),QI(190),QI(78)),GRN=kc(TX_CONC,QI(128),QI(124),QI(120)),ST=kc(TX_FLAT,QI(150),QI(154),QI(160)),CRM=kc(TX_FLAT,QI(232),QI(222),QI(184)),
    SPK=kc(TX_FLAT,QI(44),QI(40),QI(42)),RED=kc(TX_FLAT,QI(150),QI(32),QI(30));
  MB mb;mbInit(&mb,QI(32));
  #define LEGS(x0,z0,x1,z1,h,c) for(int i_=0;i_<4;i_++){const q32 lx=(i_&1)?(x1)-QL(7,100):(x0),lz=(i_>>1)?(z1)-QL(7,100):(z0);muBox(&mb,lx,F,lz,lx+QL(7,100),F+(h),lz+QL(7,100),TX_PLANK,c,KM_PARQ,0);}
  /* the energy-flow table: a battery, two copper wires, a knife switch, a lamp */
  muBox(&mb,QL(884,10),F+QL(74,100),QL(1057,10),QL(906,10),F+QL(8,10),QL(1069,10),TX_PLANK,OAK,KM_PARQ,0);LEGS(QL(884,10),QL(1057,10),QL(906,10),QL(1069,10),QL(74,100),DK);
  muAddCol(QL(884,10),QL(1057,10),QL(906,10),QL(1069,10),F+QL(8,10));
  muBox(&mb,QL(8855,100),F+QL(8,10),QL(10605,100),QL(8895,100),F+QL(105,100),QL(10655,100),TX_FLAT,BLK,KM_PAINT,0);
  muBox(&mb,QL(8855,100),F+QL(105,100),QL(10605,100),QL(8895,100),F+QL(108,100),QL(10655,100),TX_FLAT,CU,KM_STEEL,0);
  kHCyl(&mb,0,QL(8895,100),QL(9015,100),QL(10615,100),F+QL(95,100),QL(9,1000),6,CU,KM_STEEL);kHCyl(&mb,0,QL(8895,100),QL(9015,100),QL(10645,100),F+QL(95,100),QL(9,1000),6,CU,KM_STEEL);
  for(int k=0;k<4;k++)muBox(&mb,QL(8915,100)+k*QL(33,100)-QL(2,100),F+QL(8,10),QL(10605,100),QL(8915,100)+k*QL(33,100)+QL(2,100),F+QL(95,100),QL(10655,100),TX_FLAT,CRM,0,0);   /* little porcelain posts */
  muBox(&mb,QL(9005,100),F+QL(8,10),QL(10605,100),QL(9045,100),F+QL(86,100),QL(10655,100),TX_FLAT,BLK,0,0);mbCyl(&mb,QL(9025,100),QL(1063,10),F+QL(86,100),F+QL(108,100),QL(12,1000),QL(12,1000),6,TX_FLAT,ST,0);
  muBox(&mb,QL(884,10),F+QL(5,10),QL(1057,10),QL(906,10),F+QL(74,100),QL(10575,100),TX_PLANK,OAK,KM_PARQ,0);
  muText(&mb,"S = E x H",QI(895),F+QL(62,100),QL(1057,10),0,QI(-1),QL(2,100),GILT,KM_GILT,0);
  /* the moving charge: a low bench and a glass-thin rail */
  muBox(&mb,QI(93),F+QL(64,100),QL(1012,10),QL(964,10),F+QL(7,10),QL(1021,10),TX_PLANK,OAK,KM_PARQ,0);LEGS(QI(93),QL(1012,10),QL(964,10),QL(1021,10),QL(64,100),DK);
  muAddCol(QI(93),QL(1012,10),QL(964,10),QL(1021,10),F+QL(7,10));
  for(int e=0;e<2;e++){const q32 x=e?QL(9625,100):QL(9315,100);muBox(&mb,x-QL(3,100),F+QL(7,10),QL(10132,100),x+QL(3,100),F+QL(134,100),QL(10198,100),TX_FLAT,GILT,KM_GILT,0);}
  kHCyl(&mb,0,QL(9315,100),QL(9625,100),QL(10165,100),F+QL(13,10),QL(6,1000),6,ST,KM_STEEL);
  muBox(&mb,QI(93),F+QL(3,10),QL(10205,100),QL(964,10),F+QL(64,100),QL(1021,10),TX_PLANK,OAK,KM_PARQ,0);
  muText(&mb,"THE HEAVISIDE ELLIPSOID 1888",QL(947,10),F+QL(47,100),QL(1021,10),0,QI(1),QL(12,1000),GILT,KM_GILT,0);
  /* the card cabinet of words he coined, against the partition */
  muBox(&mb,QL(969,10),F,QL(1095,10),QL(9765,100),F+QL(125,100),QL(1107,10),TX_PLANK,DK,KM_PARQ,1);
  muBox(&mb,QL(9685,100),F+QL(125,100),QL(1094,10),QL(977,10),F+QL(131,100),QL(1108,10),TX_PLANK,OAK,KM_PARQ,0);
  muText(&mb,"WORDS HE COINED",QL(969,10),F+QL(116,100),QL(1101,10),QI(-1),0,QL(85,10000),GILT,KM_GILT,0);
  /* the drill machine: a table of pads and two speaker stacks */
  muBox(&mb,QL(1064,10),F+QL(8,10),QL(1043,10),QL(1086,10),F+QL(86,100),QL(1055,10),TX_FLAT,SPK,KM_PAINT,0);LEGS(QL(1064,10),QL(1043,10),QL(1086,10),QL(1055,10),QL(8,10),SPK);
  muAddCol(QL(1064,10),QL(1043,10),QL(1086,10),QL(1055,10),F+QL(86,100));
  for(int k=0;k<2;k++){const q32 x0=k?QL(1088,10):QL(1055,10);muBox(&mb,x0,F,QL(1043,10),x0+QL(7,10),F+QL(15,10),QL(1053,10),TX_FLAT,SPK,KM_PAINT,1);}
  muBox(&mb,QL(1064,10),F+QL(45,100),QL(1043,10),QL(1086,10),F+QL(8,10),QL(10435,100),TX_FLAT,SPK,KM_PAINT,0);
  muText(&mb,"DRILL MACHINE",QL(1075,10),F+QL(62,100),QL(1043,10),0,QI(-1),QL(14,1000),kc(TX_FLAT,QI(255),QI(140),QI(60)),0,0);
  /* the bouncing ball under four brass posts */
  muBox(&mb,QL(1012,10),F,QL(1039,10),QL(1022,10),F+QI(1),QL(1049,10),TX_CONC,GRN,KM_GRANITE,1);
  muBox(&mb,QL(1013,10),F+QI(1),QL(1040,10),QL(1021,10),F+QL(102,100),QL(1048,10),TX_FLAT,ST,KM_STEEL,0);
  for(int c=0;c<4;c++){const q32 x=(c&1)?QL(1020,10):QL(1014,10),z=(c&2)?QL(1047,10):QL(1041,10);muBox(&mb,x-QL(15,1000),F+QL(102,100),z-QL(15,1000),x+QL(15,1000),F+QL(25,10),z+QL(15,1000),TX_FLAT,GILT,KM_GILT,0);}
  muBox(&mb,QL(1013,10),F+QL(25,10),QL(1040,10),QL(1021,10),F+QL(254,100),QL(1048,10),TX_FLAT,GILT,KM_GILT,0);
  muText(&mb,"BUCEPHALUS",QL(1017,10),F+QL(7,10),QL(1039,10),0,QI(-1),QL(9,1000),GILT,KM_GILT,0);muText(&mb,"BOUNCING BALL",QL(1017,10),F+QL(57,100),QL(1039,10),0,QI(-1),QL(7,1000),GILT,KM_GILT,0);
  /* the tuning bench: four forks on an oak bench */
  muBox(&mb,QL(1068,10),F+QL(74,100),QL(1077,10),QL(1086,10),F+QL(8,10),QL(1085,10),TX_PLANK,OAK,KM_PARQ,0);LEGS(QL(1068,10),QL(1077,10),QL(1086,10),QL(1085,10),QL(74,100),DK);
  muAddCol(QL(1068,10),QL(1077,10),QL(1086,10),QL(1085,10),F+QL(8,10));
  for(int i=0;i<4;i++){const q32 x=QI(107)+QM(QI(i),QL(45,100));muBox(&mb,x-QL(6,100),F+QL(8,10),QL(1078,10),x+QL(6,100),F+QL(86,100),QL(1084,10),TX_PLANK,DK,KM_PARQ,0);
    mbCyl(&mb,x,QL(1081,10),F+QL(86,100),F+QL(98,100),QL(9,1000),QL(9,1000),6,TX_FLAT,ST,0);}
  muBox(&mb,QL(1068,10),F+QL(5,10),QL(1077,10),QL(1086,10),F+QL(74,100),QL(10775,100),TX_PLANK,OAK,KM_PARQ,0);
  muText(&mb,"TUNINGS",QL(1077,10),F+QL(62,100),QL(1077,10),0,QI(-1),QL(14,1000),GILT,KM_GILT,0);
  (void)RED;
  #undef LEGS
  muAdd(&mb);
}
/* ---- the exhibits you can use ---- */
enum{MI_BOARD,MI_KEY,MI_LINE,MI_COAX,MI_GLOBE,MI_STEP,MI_TEA,MI_SEAT1,MI_SEAT2,MI_BIKE,MI_MEDAL,MI_PLAQUE,MI_VAULT,MI_PIANO,MI_BEAR1,MI_BEAR2,MI_SCREEN,MI_CART,MI_PASTY,MI_FERRET,MI_FLAG,MI_POYNT,MI_ELLIP,MI_WORDS,MI_DRILL,MI_BALL,MI_TUNE,MI_N};
static const struct{q32 x,z,r;int in;const char*p;}MIT[MI_N]={
  {QL(870,10),QL(1065,10),QL(28,10),1,"*F* read the blackboard"},{QL(885,10),QL(1103,10),QL(14,10),1,"*F* tap the Morse key"},{QI(94),QL(1109,10),QL(12,10),1,""},
  {QI(91),QL(1028,10),QL(17,10),1,"*F* look at the coaxial cable"},{QI(92),QL(1077,10),QL(17,10),1,"*F* send a radio signal round the globe"},{QL(952,10),QL(1030,10),QL(15,10),1,"*F* read about the step function"},
  {QL(958,10),QL(1085,10),QL(9,10),1,"*F* pour a cup of tea"},{QL(945,10),QL(1085,10),QL(8,10),1,"*F* sit on the granite block"},{QL(971,10),QL(1085,10),QL(8,10),1,"*F* sit on the granite block"},
  {QL(970,10),QL(1020,10),QL(13,10),1,"*F* spin the bicycle's wheels"},{QL(876,10),QL(1033,10),QL(14,10),1,"*F* look at the Faraday Medal"},{QL(972,10),QL(1045,10),QL(12,10),1,"*F* read the plaque by the vault"},
  {QI(100),QL(1075,10),QL(15,10),1,"*F* spin the vault door's wheel"},{QL(1035,10),QL(1078,10),QL(15,10),1,""},{QL(1006,10),QL(1112,10),QL(16,10),1,"*F* hug the giant teddy bear"},
  {QL(1066,10),QL(1112,10),QL(16,10),1,"*F* hug the giant teddy bear"},{QL(1094,10),MZC,QL(16,10),1,""},{QL(1005,10),QL(1028,10),QL(14,10),1,"*F* look in the tin cart"},
  {QL(1093,10),QL(1028,10),QL(13,10),1,""},{QL(1075,10),QL(955,10),QL(28,10),0,"*F* knock on the Ferret's hatch"},{QL(1116,10),QL(984,10),QL(14,10),0,"*F* look up at the flag"},
  {QL(895,10),QL(1063,10),QL(11,10),1,""},{QL(947,10),QL(1017,10),QL(17,10),1,""},{QL(9725,100),QL(1101,10),QL(7,10),1,"*F* pull a card: a word he coined"},
  {QL(1075,10),QL(1049,10),QL(11,10),1,""},{QL(1017,10),QL(1044,10),QL(9,10),1,""},{QL(1077,10),QL(1081,10),QL(9,10),1,""}};
/* the state of things */
static q32 muKeyOn[64];static int muKeyN=0;static q32 muKeyT=-1,muKeyEnd=0;static int muMsg=0;static char muMorse[48];
static int muCoils=0;static q32 muPulse=0;static int muPulseN=0;
static q32 muRadio=-1,muBikeW=0,muBikeA=0,muWheel=0,muWheelW=0,muHug[2]={0,0},muTeaCd=0,muPastyCd=0,muFlagT=0;
static int muBearLine=0;
/* the piano: generative, on the audio clock (like the acid in the Chambord studio) */
#define MU_BPM QI(92)
static int muPiano=0;static int64_t muPT0=-1;static long muPStep=0;static int64_t muPKey[61];static uint32_t muPSeed=0x5eed1971u;static int muPHand=0;
/* the hidden picture: runs of lit pixels per row, each a held sine */
static int muSpec=0;static int64_t muST0=-1;static int muSRun=0;static q32 muSCol=-1;
typedef struct{int row,c0,c1;}MuRun;static MuRun muRuns[MU_SR*MU_SC];static int muNRun=0;
#define MU_COLT QL(11,100)

static Mesh M_MUSPH;   /* a smoother sphere than the icosahedron, for the globe */
static void muSayf(const char*s,q32 t){snprintf(muSay,sizeof muSay,"%s",s);muSayT=t;}
static void muBuild(void){
  if(muBuilt)return;muBuilt=1;
  q32 lo=QHUGE,hi=-QHUGE;for(q32 z=MZ0-QI(3);z<=MZ1;z+=QI(1))for(q32 x=MX0;x<=MX1;x+=QI(1)){const q32 h=terrainH(x,z);lo=mind(lo,h);hi=maxd(hi,h);}
  muLo=lo-QL(4,10);muT=hi+QL(45,100);
  kWorkMeshes();muImgInit();
  {MB b;mbInit(&b,QI(32));for(int i=0;i<8;i++)for(int j=0;j<14;j++){const q32 a0=QD(QM(QI(i),M_PI),QI(8)),a1=QD(QM(QI(i+1),M_PI),QI(8)),b0=QD(QM(QI(j),TAU),QI(14)),b1=QD(QM(QI(j+1),TAU),QI(14));
     #define SP(a,c) V(QM(qsin(a),qsin(c)),qcos(a),QM(qsin(a),qcos(c)))
     const V3 p0=SP(a0,b0),p1=SP(a0,b1),p2=SP(a1,b1),p3=SP(a1,b0);const q32 am=(a0+a1)/2,bm=(b0+b1)/2;mbQuadN(&b,p0,p1,p2,p3,TX_FLAT,W1,SP(am,bm),0);
     #undef SP
   }M_MUSPH=mbMesh(&b);}
  muBuilding();muHeaviside();muJames();muAnnex();
  /* bears stand where they dance */
  for(int b=0;b<2;b++)pCirc(MIT[MI_BEAR1+b].x,MIT[MI_BEAR1+b].z+QL(3,10),QL(7,10),muT+QL(24,10)-terrainH(MIT[MI_BEAR1+b].x,MIT[MI_BEAR1+b].z+QL(3,10)));
  /* the RT bounce light inside */
  muOn=1;MUX0=MX0+MU_WT;MUX1=MX1-MU_WT;MUZ0=MZ0+MU_WT;MUZ1=MZ1-MU_WT;MUYT=muT+MU_WH;
  /* animals that happened to be grazing on the spot step out of the way */
  for(int i=0;i<nCrit;i++){Critter*c=&crit[i];
    if(c->x>MX0-QI(2)&&c->x<MX1+QI(2)&&c->z>MZ0-QI(5)&&c->z<MZ1+QI(2)){c->x=c->tx=c->x<MXP?MX0-QI(4):MX1+QI(4);c->tz=c->z;c->y=terrainH(c->x,c->z);}
    if(c->hx>MX0-QI(2)&&c->hx<MX1+QI(2)&&c->hz>MZ0-QI(5)&&c->hz<MZ1+QI(2))c->hx=c->hx<MXP?MX0-QI(6):MX1+QI(6);}
  rtStaticsBuilt=-1;
}
static int muInside(q32 x,q32 z){return x>MX0&&x<MX1&&z>MZ0&&z<MZ1;}
/* the museum's footprint and its front steps: nothing grows up through the floor */
static int muFoot(q32 x,q32 z){return x>MX0-QL(5,10)&&x<MX1+QL(5,10)&&z>MZ0-QI(4)&&z<MZ1+QL(5,10);}
static int muCovers(q32 x,q32 z){return muBuilt&&muFoot(x,z);}
static q32 muHz(int midi){return QM(QI(440),qpow(QI(2),QD(QI(midi-69),QI(12))));}
static void muNote(int midi,q32 v,q32 pan){
  const q32 f=muHz(midi);
  sndTone(0,QL(11,10),OSC_SINE,f,f,QM(QL(7,100),v),pan,0);
  sndTone(0,QL(35,100),OSC_SINE,f*2,f*2,QM(QL(22,1000),v),pan,0);
  sndTone(0,QL(14,100),OSC_SQUARE,QM(f,QL(276,100)),QM(f,QL(276,100)),QM(QL(1,100),v),pan,0);   /* the screw between the strings */
  const int k=midi-36;if(k>=0&&k<61)muPKey[k]=sndAt>=0?sndAt:AU.t;}
static uint32_t muR(void){muPSeed=muPSeed*1664525u+1013904223u;return muPSeed>>8;}
static void muPianoStep(long k,q32 g,q32 pan){
  static const int CH[4][4]={{50,57,62,65},{46,53,58,62},{53,60,65,69},{48,55,60,64}};   /* Dm Bb F C */
  static const int SC[10]={62,64,65,67,69,72,74,76,77,79};
  const int st=(int)(k%16),bar=(int)((k/16)%4);
  if(st%2==0){const int n=CH[bar][(st/2)%4];muNote(n-12+(st==0?0:12*((st/2)%2)),QM(g,st==0?QL(9,10):QL(55,100)),QM(pan,QL(5,10))-QL(2,10));}
  if(st==0)muNote(CH[bar][0]-24,QM(g,QL(7,10)),pan);
  /* the right hand wanders the scale, sometimes a quick run */
  if((muR()&255)<(st%4==0?190u:90u)){muPHand=clampi(muPHand+(int)(muR()%5)-2,0,9);muNote(SC[muPHand],QM(g,QL(6,10)+QM(QL(4,10),QI(muR()&255)/256)),QM(pan,QL(5,10))+QL(2,10));}
  if(st==12&&(muR()&3)==0){const int up=(muR()&1)?1:-1;const q32 sd=QD(QI(60),MU_BPM)/4;
    for(int q=1;q<6;q++){const int h=clampi(muPHand+up*q,0,9);const int64_t at=(sndAt>=0?sndAt:AU.t)+QT(QM(QD(sd,QI(3)),QI(q))*SR);const int64_t s=sndAt;sndAt=at;muNote(SC[h],QM(g,QL(45,100)),QM(pan,QL(5,10))+QL(2,10));sndAt=s;}}
}
static void muPianoUpdate(q32 g,q32 pan){
  const q32 sd=QD(QI(60),MU_BPM)/4;
  if(!auLive()||muted||!muPiano||g<QL(4,1000)){muPT0=-1;return;}
  pthread_mutex_lock(&AU.mu);const int64_t now=AU.t;pthread_mutex_unlock(&AU.mu);
  if(muPT0<0){muPT0=now+QT(QL(1,10)*SR);muPStep=0;}
  #define MPAT(k) (muPT0+QT(qfloor(QM((k),sd)*SR+QL(5,10))))
  while(MPAT(QI(muPStep))<now)muPStep++;
  while(MPAT(QI(muPStep))<now+QT(QL(2,10)*SR)){sndAt=MPAT(QI(muPStep));muPianoStep(muPStep,g,pan);sndAt=-1;muPStep++;}
  #undef MPAT
}
static void muSpecStart(void){
  muNRun=0;for(int r=0;r<MU_SR;r++){int c=0;while(c<MU_SC){if(!muImg[r][c]){c++;continue;}int e=c;while(e<MU_SC&&muImg[r][e])e++;muRuns[muNRun++]=(MuRun){r,c,e};c=e;}}
  /* by start time */
  for(int i=1;i<muNRun;i++){MuRun t=muRuns[i];int j=i-1;while(j>=0&&muRuns[j].c0>t.c0){muRuns[j+1]=muRuns[j];j--;}muRuns[j+1]=t;}
  muSpec=1;muST0=-1;muSRun=0;muSCol=0;}
static void muSpecUpdate(q32 g,q32 pan){
  if(!muSpec)return;
  if(!auLive()||muted){muSCol+=QD(lastDt,MU_COLT);if(muSCol>QI(MU_SC+8))muSpec=0;return;}
  pthread_mutex_lock(&AU.mu);const int64_t now=AU.t;pthread_mutex_unlock(&AU.mu);
  if(muST0<0)muST0=now+QT(QL(1,10)*SR);
  muSCol=QD(QI((int)(now-muST0))/SR,MU_COLT);
  while(muSRun<muNRun){const MuRun*u=&muRuns[muSRun];const int64_t at=muST0+QT(QM(QI(u->c0),MU_COLT)*SR);if(at>now+QT(QL(25,100)*SR))break;
    const q32 f=QM(QI(9000),qpow(QL(14,100),QD(QI(u->row),QI(MU_SR-1))));
    sndAt=at;sndTone(0,QM(QI(u->c1-u->c0),MU_COLT),OSC_SINE,f,f,QM(QL(4,100),g),pan,0);sndAt=-1;muSRun++;}
  if(muSCol>QI(MU_SC+8))muSpec=0;
}
/* ---- the new exhibits' state ---- */
static uint32_t muStamp=0;static int muStampAll=0;   /* the curator's stamp card: one stamp an exhibit */
static int muPoy=0;                                   /* the energy-flow lamp */
static int muBeta=0;static q32 muEllP=0;              /* the moving charge: v/c index, its place on the rail */
static const q32 MU_BETA[4]={0,QL(6,10),QL(9,10),QL(99,100)};
static int muWord=-1;static q32 muDrawT=0;            /* the card drawer */
static const char*MU_WORD[7][2]={
  {"INDUCTANCE","(1886) The L in R/L = G/C: a circuit's own magnetic field pushing back against any change in its current."},
  {"IMPEDANCE","(1886) Resistance and reactance together, for alternating current. Speakers, aerials and audio leads are all matched by it."},
  {"CONDUCTANCE","(1885) The opposite of resistance: how easily the current goes through."},
  {"RELUCTANCE","(1888) Resistance for a magnetic circuit: how hard it is to push flux round an iron core."},
  {"ADMITTANCE","(1887) The opposite of impedance."},
  {"PERMEABILITY","(1885) How readily a material carries magnetic flux. The mu on the blackboard."},
  {"ELECTRET","(1885) A material that keeps an electric charge the way a magnet keeps its magnetism. Most phone microphones have one."}};
/* the drill machine: drill'n'bass on the audio clock, a pattern that mutates every two bars */
#define MU_DBPM QI(168)
static int muDrill=0;static int64_t muDT0=-1;static long muDStep=0;static uint8_t muDPat[16],muDRoll[16];static int64_t muDHit[16];static int muDGen=0;
static void muDrillGen(void){
  for(int s=0;s<16;s++){uint8_t p=0;
    if(s==0||(s==10&&(muR()&1))||(muR()&255)<28)p|=1;
    if(s==4||s==12||(muR()&255)<44)p|=2;
    if((muR()&255)<170)p|=4;
    if((p&1)&&(p&2)&&s!=4&&s!=12)p&=(uint8_t)~1;
    muDPat[s]=p;muDRoll[s]=(uint8_t)((muR()&255)<56?2+muR()%3:1);}
  muDPat[0]|=1;muDRoll[0]=1;muDGen++;}
static void muDrillStep(long k,q32 g,q32 pan){
  const int s=(int)(k%16);
  if(s==0&&k>0&&(k/16)%2==0){for(int m=0;m<4;m++){const int t=1+(int)(muR()%15);muDPat[t]^=(uint8_t)(1<<(muR()%3));muDRoll[t]=(uint8_t)((muR()&255)<64?2+muR()%3:1);}}
  const q32 sd=QD(QI(60),MU_DBPM)/4,pc=QM(pan,QL(3,10));const int n=muDRoll[s];const int64_t at0=sndAt;muDHit[s]=at0;
  if(muDPat[s]&1){sndTone(0,QL(2,10),OSC_SINE,QI(165),QI(42),QM(QL(5,10),g),pc,0);sndNoise(0,QL(15,1000),FT_HP,QI(2500),QL(7,10),QM(QL(1,10),g),pc,0);}
  for(int r=0;r<n;r++){sndAt=at0+QT(QM(QD(sd,QI(n)),QI(r))*SR);
    if(muDPat[s]&2)sndNoise(0,QL(12,100),FT_BP,QI(1700+r*260),QL(8,10),QM(n>1?QL(2,10):QL(32,100),g),pc,QI(1000));
    else if(muDPat[s]&4)sndNoise(0,QL(3,100),FT_HP,QI(8500),QL(7,10),QM(QL(6,100),g),clampd(pan+QL(2,10),QI(-1),QI(1)),0);}
  sndAt=at0;
  if(s==0||s==8){static const q32 RB[4]={QL(412,10),QI(49),QL(367,10),QL(436,10)};const q32 r=RB[(k/8)%4];
    sndTone(0,QL(55,100),OSC_SAW,r*2,r*2,QM(QL(45,1000),g),clampd(pan-QL(15,100),QI(-1),QI(1)),0);sndTone(0,QL(55,100),OSC_SAW,QM(r*2,QL(1013,1000)),QM(r*2,QL(1013,1000)),QM(QL(45,1000),g),clampd(pan+QL(15,100),QI(-1),QI(1)),0);
    sndTone(0,QL(6,10),OSC_SINE,r,r,QM(QL(2,10),g),pc,0);}
}
static void muDrillUpdate(q32 g,q32 pan){
  const q32 sd=QD(QI(60),MU_DBPM)/4;
  if(!auLive()||muted||!muDrill||g<QL(4,1000)){muDT0=-1;return;}
  pthread_mutex_lock(&AU.mu);const int64_t now=AU.t;pthread_mutex_unlock(&AU.mu);
  if(muDT0<0){muDT0=now+QT(QL(1,10)*SR);muDStep=0;}
  #define MDAT(k) (muDT0+QT(qfloor(QM((k),sd)*SR+QL(5,10))))
  while(MDAT(QI(muDStep))<now)muDStep++;
  while(MDAT(QI(muDStep))<now+QT(QL(2,10)*SR)){sndAt=MDAT(QI(muDStep));muDrillStep(muDStep,g,pan);sndAt=-1;muDStep++;}
  #undef MDAT
}
/* the bouncing ball: dropped onto a steel plate, each bounce lower and sooner */
static int muBall=0,muBallN=0;static q32 muBallH=0,muBallV=0;
#define MU_BALLX QL(1017,10)
#define MU_BALLZ QL(1044,10)
static void muBallUpdate(q32 dt){
  if(!muBall)return;const int sub=8;const q32 h=dt/sub,G=QL(981,100);
  for(int i=0;i<sub&&muBall;i++){muBallV-=QM(G,h);muBallH+=QM(muBallV,h);
    if(muBallH<0){muBallH=-QM(muBallH,QL(8,10));const q32 v=-muBallV;muBallV=QM(v,QL(8,10));muBallN++;
      const q32 gn=clampd(QM(v,QL(28,1000)),QL(4,1000),QL(12,100)),pan=panOf(MU_BALLX,MU_BALLZ),f=QI(700)+QI(muBallN*28);
      sndTone(0,QL(5,100),OSC_SINE,f,QM(f,QL(85,100)),gn,pan,0);sndNoise(0,QL(15,1000),FT_HP,QI(4500),QL(7,10),gn/2,pan,0);sndTone(0,QL(3,10),OSC_SINE,QI(2350),QI(2350),gn/4,pan,0);
      if(muBallV<QL(14,100)){muBall=0;muBallH=0;muBallV=0;}}}
}
/* the tuning bench: one chord, C E G B-flat, in three tunings */
static int muTune=-1;static q32 muTuneT=-1;
static const q32 MU_TRAT[3][4]={{QI(1),QL(12599,10000),QL(14983,10000),QL(17818,10000)},{QI(1),QL(125,100),QL(15,10),QL(18,10)},{QI(1),QL(125,100),QL(15,10),QL(175,100)}};
static void muTunePlay(int t){
  const q32 c=QL(26163,100),pan=panOf(QL(1077,10),QL(1081,10));
  for(int i=0;i<4;i++){const q32 f=QM(c,MU_TRAT[t][i]),d=QM(QI(i),QL(35,100));
    sndTone(d,QL(9,10),OSC_SINE,f,f,QL(4,100),pan,0);
    sndTone(QL(15,10),QI(3),OSC_SINE,f,f,QL(35,1000),pan,1);sndTone(QL(15,10),QI(3),OSC_SAW,f,f,QL(12,1000),pan,1);}
  muTuneT=0;
}
static const char*MU_MORSE[36]={".-","-...","-.-.","-..",".","..-.","--.","....","..",".---","-.-",".-..","--","-.","---",".--.","--.-",".-.","...","-","..-","...-",".--","-..-","-.--","--..",
  "-----",".----","..---","...--","....-",".....","-....","--...","---..","----."};
static void muSend(const char*msg){
  const q32 u=QL(8,100);q32 t=0;muKeyN=0;muMorse[0]=0;
  for(const char*p=msg;*p;p++){if(*p==' '){t+=u*4;strncat(muMorse,"   ",sizeof muMorse-strlen(muMorse)-1);continue;}
    const int i=*p>='A'&&*p<='Z'?*p-'A':*p>='0'&&*p<='9'?26+*p-'0':-1;if(i<0)continue;
    for(const char*m=MU_MORSE[i];*m;m++){const q32 d=*m=='-'?u*3:u;if(muKeyN<62){muKeyOn[muKeyN++]=t;muKeyOn[muKeyN++]=t+d;}
      sndTone(t,d,OSC_SINE,QI(700),QI(700),QL(7,100),-QL(3,10),0);sndNoise(t,QL(2,100),FT_BP,QI(2400),QI(3),QL(6,100),-QL(3,10),0);sndNoise(t+d,QL(2,100),FT_BP,QI(1500),QI(3),QL(4,100),-QL(3,10),0);t+=d+u;}
    t+=u*2;strncat(muMorse,MU_MORSE[i],sizeof muMorse-strlen(muMorse)-1);strncat(muMorse," ",sizeof muMorse-strlen(muMorse)-1);}
  muKeyT=0;muKeyEnd=t;}
static void muUse(int i){
  char b[260];
  {const int k=i==MI_SEAT2?MI_SEAT1:i;if(!(muStamp&(1u<<k))){muStamp|=1u<<k;sndNoise(QL(1,10),QL(6,100),FT_LP,QI(600),QI(1),QL(5,100),0,0);
     if(__builtin_popcount(muStamp)==MI_N-1&&!muStampAll){muStampAll=1;score+=QI(250);toast("CURATOR'S STAMP CARD COMPLETE \xc2\xb7 +250",0xffffd27a,QI(4));
       for(int n=0;n<4;n++)sndTone(QL(5,10)+QM(QI(n),QL(18,100)),QL(9,10),OSC_SINE,muHz(72+n*4-(n==3?1:0)),muHz(72+n*4-(n==3?1:0)),QL(4,100),0,0);}}}
  switch(i){
  case MI_BOARD:muSayf("In 1884-85 Oliver Heaviside, who left school at 16 and taught himself, cut Maxwell's twenty equations down to these four, written in vectors. Physics has written them his way since.",QI(9));break;
  case MI_KEY:{static const char*M[4]={"WORM","OH","AFX","CQ"};const char*m=M[muMsg++%4];muSend(m);
    snprintf(b,sizeof b,"You tap out %s. Heaviside worked the Anglo-Danish cable at Newcastle for the Great Northern Telegraph Company, 1868-74.%s",m,!strcmp(m,"WORM")?" Late in life he signed his letters W.O.R.M.":"");muSayf(b,QI(8));}break;
  case MI_LINE:muCoils=!muCoils;muPulse=0;
    muSayf(muCoils?"Loading coils fitted. With R/L = G/C the line is distortionless and the pulse arrives as sharp as it left. Heaviside worked it out in 1887 and never patented it.":
                   "Coils off. Every frequency runs at its own speed, and by the far end the dot has smeared into mush.",QI(8));
    sndNoise(0,QL(15,100),FT_BP,QI(1800),QI(4),QL(8,100),0,0);break;
  case MI_COAX:muSayf("Heaviside patented the coaxial cable in 1880: a wire inside a conducting tube, the field trapped between them. Aerial leads and cable internet still work this way.",QI(8));break;
  case MI_GLOBE:muRadio=0;sndTone(0,QL(9,10),OSC_SINE,QI(2200),QI(600),QL(5,100),0,0);sndNoise(0,QL(9,10),FT_BP,QI(1400),QI(2),QL(3,100),0,QI(500));
    muSayf("In 1902, a year after Marconi's signal crossed the Atlantic, Heaviside guessed that a conducting layer high up bends radio waves round the curve of the Earth. The ionosphere's E layer is still called the Heaviside layer.",QI(9));break;
  case MI_STEP:muSayf("H(t): nothing before now, everything after. His step function drove his operational calculus. Mathematicians called it unrigorous. He asked: \"Shall I refuse my dinner because I do not fully understand the process of digestion?\"",QI(10));break;
  case MI_TEA:if(muTeaCd<=0){muTeaCd=QI(20);PL.hp=mind(QI(100),PL.hp+QI(20));PL.stam=QI(100);sndPour();}
    muSayf("At Homefield, his house in Torquay, Heaviside used granite blocks for furniture. There is tea in the pot, and it is still hot.",QI(7));break;
  case MI_SEAT1:case MI_SEAT2:pSit=1;PL.crouch=1;PL.vx=PL.vz=0;PL.x=MIT[i].x;PL.z=MIT[i].z;PL.yaw=i==MI_SEAT1?M_PI/2:-M_PI/2;swingT=0;
    muSayf("You sit on a granite block. It is cold, and it is not going anywhere.",QI(5));break;
  case MI_BIKE:muBikeW=QI(14);sndNoise(0,QL(6,10),FT_HP,QI(5000),QL(7,10),QL(4,100),0,0);muSayf("Heaviside was a keen cyclist on the hills round Paignton and Torquay. The freewheel ticks.",QI(6));break;
  case MI_MEDAL:muSayf("The first Faraday Medal, 1922, went to Oliver Heaviside. Beside it are the three volumes of his Electromagnetic Theory.",QI(7));break;
  case MI_PLAQUE:muSayf("Two self-taught people. One left school at 16 and rewrote electromagnetism. The other was rewiring his own synths as a teenager in Cornwall. Both like an equation.",QI(8));break;
  case MI_VAULT:muWheelW=QI(5);sndNoise(0,QL(4,10),FT_BP,QI(500),QI(2),QL(1,10),0,0);sndTone(QL(35,100),QL(3,10),OSC_SAW,QI(90),QI(60),QL(5,100),0,0);
    muSayf("Richard D James is said to have lived in a former bank in Elephant and Castle, south London. This vault door stays open.",QI(7));break;
  case MI_PIANO:muPiano=!muPiano;muPT0=-1;
    muSayf(muPiano?"The piano plays itself, a computer at the keys, the way the piano pieces on drukqs (2001) were played on a Yamaha Disklavier.":"The keys come to rest.",QI(7));break;
  case MI_BEAR1:case MI_BEAR2:{muHug[i-MI_BEAR1]=QL(12,10);sndTone(0,QL(3,10),OSC_SINE,QI(110),QI(70),QL(1,10),0,1);
    static const char*L[4]={"Giant teddy bears, like the ones in the Donkey Rhubarb video (1995). It hugs you back.","The bear smells faintly of a seaside arcade.",
      "It nods along to the piano.","You hug the bear. The bear has no opinion about drum programming. It is a bear."};muSayf(L[muBearLine++%4],QI(6));}break;
  case MI_SCREEN:if(!muSpec)muSpecStart();
    muSayf("Watch the screen and listen. A spectrogram turns sound into a picture. On a 1999 B-side Richard D James hid his face in a track this way. This one hides their initials.",QI(9));break;
  case MI_CART:muSayf("Tin from Cornwall. Richard D James grew up in Lanner, near Redruth, in old tin-mining country. Engine houses like the one on this museum's chimney pumped the mines dry.",QI(8));break;
  case MI_PASTY:if(muPastyCd<=0){muPastyCd=QI(15);PL.hp=QI(100);PL.stam=QI(100);score+=QI(5);sndNoise(0,QL(12,100),FT_BP,QI(1300),QL(15,10),QL(12,100),0,0);
      muSayf("A Cornish pasty, crimped down the side, still warm. Beef, potato, swede, onion.",QI(6));}
    else muSayf("The next tray is in the oven.",QI(3));break;
  case MI_FERRET:for(int k=0;k<3;k++)sndNoise(k*QL(22,100),QL(1,10),FT_BP,QI(700),QI(6),QL(12,100),0,0);
    muSayf("A Daimler Ferret scout car. Richard D James bought one, and the papers called it his tank. Nobody answers.",QI(7));break;
  case MI_FLAG:muSayf("St Piran's flag, the flag of Cornwall: a white cross on black, said to be white tin running out of the black ore.",QI(7));break;
  case MI_POYNT:muPoy=!muPoy;sndNoise(0,QL(4,100),FT_BP,QI(2600),QI(2),QL(1,10),0,0);if(muPoy)sndTone(QL(3,100),QL(5,10),OSC_SINE,QI(100),QI(100),QL(2,100),0,1);
    muSayf(muPoy?"The lamp lights. The energy does not run inside the copper: it flows through the space beside the wires, along E x H, from the battery to the lamp. Poynting found it in 1884 and Heaviside, on his own, the same year. The wires only steer it.":
                 "Switch off. The field collapses and the flow stops.",QI(10));break;
  case MI_ELLIP:{muBeta=(muBeta+1)%4;sndTone(0,QL(5,10),OSC_SAW,QI(80+muBeta*90),QI(160+muBeta*240),QL(3,100),0,0);
    static const char*E[4]={"The charge stops. At rest its field lines spread out evenly in every direction.",
      "v = 0.6c. In 1888 Heaviside worked out the field of a moving charge: its field lines crowd towards the plane across the motion.",
      "v = 0.9c. The field is squashed flat, like a pancake. FitzGerald took the idea and guessed that moving bodies shrink too, seventeen years before Einstein.",
      "v = 0.99c. Nearly all of the field sits in a thin disc. Heaviside got this right before relativity had a name."};muSayf(E[muBeta],QI(9));}break;
  case MI_WORDS:{muWord=(muWord+1)%7;muDrawT=QL(45,10);sndNoise(0,QL(3,10),FT_LP,QI(900),QI(1),QL(6,100),0,0);
    snprintf(b,sizeof b,"%s %s Heaviside coined it.",MU_WORD[muWord][0],MU_WORD[muWord][1]);muSayf(b,QI(9));}break;
  case MI_DRILL:if(!muDrill){muDrillGen();muDrill=1;muDT0=-1;
      muSayf(muDGen>1?"A new pattern. No two are the same.":"Drill'n'bass: breakbeats cut into 32nd-note shrapnel and reprogrammed by hand, as on the Richard D James Album (1996) and drukqs (2001). The machine writes a new pattern every time you start it.",QI(8));}
    else{muDrill=0;muSayf("The drill machine stops. Your ears ring a little.",QI(4));}break;
  case MI_BALL:if(!muBall){muBall=1;muBallN=0;muBallH=QL(125,100);muBallV=0;}
    muSayf("Bucephalus Bouncing Ball, from the Come to Daddy EP (1997), runs on a ball bouncing faster and faster as it settles. Listen to the gaps shrink: each bounce is 0.8 of the one before.",QI(8));break;
  case MI_TUNE:{muTune=(muTune+1)%3;muTunePlay(muTune);
    static const char*T[3]={"Equal temperament, the piano's tuning. Every semitone is the same size so every key works, but the major third is 14 cents sharp of a pure 5/4. Listen to the chord shimmer.",
      "Just intonation: 5/4, 3/2, 9/5. Whole-number ratios, so the harmonics line up and the chord goes still.",
      "Harmonics 4:5:6:7. The 7/4 seventh is 31 cents flat of the piano's, a note no piano has. Richard D James made microtuning presets for the Korg Monologue (2016) and helped ODDSound make the MTS-ESP tuning plug-in (2021)."};
    muSayf(T[muTune],QI(10));}break;
  }
}
static int muTarget(q32 best){
  muTgt=-1;if(!muBuilt||pSit)return 0;
  if(qabs(PL.x-MXP)>QI(26)||qabs(PL.z-MZC)>QI(22))return 0;
  const int in=muInside(PL.x,PL.z);if(in&&PL.y<muT-QL(3,10))return 0;
  const q32 fx=qsin(PL.yaw),fz=qcos(PL.yaw);q32 bs=best;int bk=-1;
  for(int i=0;i<MI_N;i++){if(MIT[i].in!=in)continue;const q32 dx=MIT[i].x-PL.x,dz=MIT[i].z-PL.z,d=hyp2(dx,dz),e=d-MIT[i].r;if(e>QL(4,10))continue;
    const q32 al=d>QL(1,100)?QD((QM(dx,fx)+QM(dz,fz)),d):QI(1);if(al<QL(1,10)&&e>-QL(6,10))continue;const q32 sc=e-QL(5,10)+(QI(1)-al);if(sc<bs){bs=sc;bk=i;}}
  if(bk<0)return 0;
  muTgt=bk;const char*p=MIT[bk].p;
  if(bk==MI_LINE)p=muCoils?"*F* take the loading coils off":"*F* fit the loading coils";
  else if(bk==MI_PIANO)p=muPiano?"*F* stop the piano":"*F* let the piano play itself";
  else if(bk==MI_SCREEN)p=muSpec?"listen...":"*F* play the hidden picture";
  else if(bk==MI_PASTY)p=muPastyCd>0?"the next tray is in the oven":"*F* eat a Cornish pasty";
  else if(bk==MI_TEA&&muTeaCd>0)p="*F* look at the tea set";
  else if(bk==MI_KEY&&muKeyT>=0)p="dit dah...";
  else if(bk==MI_POYNT)p=muPoy?"*F* open the switch":"*F* close the switch and light the lamp";
  else if(bk==MI_ELLIP){static const char*P[4]={"*F* push the charge to 0.6c","*F* push the charge to 0.9c","*F* push the charge to 0.99c","*F* stop the charge"};p=P[muBeta];}
  else if(bk==MI_DRILL)p=muDrill?"*F* stop the drill machine":"*F* start the drill machine";
  else if(bk==MI_BALL)p=muBall?"bounce... bounce...":"*F* drop the ball";
  else if(bk==MI_TUNE){static const char*P[3]={"*F* strike the forks: equal temperament","*F* strike the forks: just intonation","*F* strike the forks: harmonics 4:5:6:7"};p=P[(muTune+1)%3];}
  snprintf(pPrompt,sizeof pPrompt,"%s",p);
  return 1;
}
static void muUpdate(q32 dt){
  muTgt=-1;if(!muBuilt)return;
  muNow+=dt;muFlagT+=dt;
  muSayT=maxd(0,muSayT-dt);muTeaCd=maxd(0,muTeaCd-dt);muPastyCd=maxd(0,muPastyCd-dt);muHug[0]=maxd(0,muHug[0]-dt);muHug[1]=maxd(0,muHug[1]-dt);
  if(muKeyT>=0){muKeyT+=dt;if(muKeyT>muKeyEnd+QL(5,10))muKeyT=-1;}
  muBikeA+=QM(muBikeW,dt);muBikeW=maxd(0,muBikeW-QM(dt,QI(2)));muWheel+=QM(muWheelW,dt);muWheelW=maxd(0,muWheelW-dt*2);
  if(muRadio>=0){muRadio+=dt;if(muRadio>QI(6))muRadio=-1;}
  const int was=muIn;muIn=muInside(PL.x,PL.z)&&PL.y>muT-QL(5,10);
  if(muIn&&!was&&!muVisited){muVisited=1;score+=QI(50);toast("THE HEAVISIDE AND JAMES MUSEUM \xc2\xb7 +50",0xffffd27a,QL(26,10));toast("Oliver Heaviside to the west \xc2\xb7 Richard D James through the vault \xc2\xb7 F to use things",0xffe8e4d2,QL(36,10));}
  /* the model line: a pulse every 2.5 s, heard where it lands */
  const q32 dm=hyp2(PL.x-QI(94),PL.z-QI(111));
  muPulse+=dt;if(muPulse>QL(25,10)){muPulse=0;muPulseN++;}
  {static int last=-1;if(muPulse>QL(16,10)&&last!=muPulseN&&dm<QI(12)){last=muPulseN;const q32 g=clampd(QI(1)-dm/12,0,QI(1));
    if(muCoils)sndTone(0,QL(4,100),OSC_SINE,QI(1400),QI(1400),QM(QL(6,100),g),panOf(QL(968,10),QI(112)),0);else sndNoise(0,QL(45,100),FT_LP,QI(500),QI(1),QM(QL(6,100),g),panOf(QL(968,10),QI(112)),0);}}
  /* the piano and the picture are heard through the whole east hall, faintly outside */
  const q32 dp=hyp2(PL.x-QL(1035,10),PL.z-QI(110)),dsc=hyp2(PL.x-QL(1098,10),PL.z-MZC);
  q32 gp=clampd(QI(1)-(dp-QI(4))/30,0,QI(1)),gs=clampd(QI(1)-(dsc-QI(4))/26,0,QI(1));if(!muIn){gp=QM(gp,QL(4,10));gs=QM(gs,QL(4,10));}
  muPianoUpdate(gp,panOf(QL(1035,10),QI(110)));muSpecUpdate(gs,panOf(QL(1098,10),MZC));
  /* the new exhibits */
  muDrawT=maxd(0,muDrawT-dt);if(muTuneT>=0){muTuneT+=dt;if(muTuneT>QI(5))muTuneT=-1;}
  muEllP+=QM(dt,QM(MU_BETA[muBeta],QL(16,10)));muBallUpdate(dt);
  {const q32 dd=hyp2(PL.x-QL(1075,10),PL.z-QL(1049,10));q32 gd=clampd(QI(1)-(dd-QI(4))/30,0,QI(1));if(!muIn)gd=QM(gd,QL(4,10));muDrillUpdate(gd,panOf(QL(1075,10),QL(1049,10)));}
  if(auLive()){pthread_mutex_lock(&AU.mu);muNow=QD(QI((int)(AU.t%(int64_t)(SR*600))),QI(SR));pthread_mutex_unlock(&AU.mu);}
}
/* ---- drawing the moving parts ---- */
static void muBear(int b){
  const q32 x=MIT[MI_BEAR1+b].x,z=MIT[MI_BEAR1+b].z+QL(3,10),F=muT,beat=QD(MU_BPM,QI(60));
  const q32 ph=muPiano?QM(muFlagT,QM(beat,TAU))/2+b*M_PI:QM(muFlagT,QL(8,10))+b;const q32 sway=QM(qsin(ph),muPiano?QL(12,100):QL(3,100)),bob=muPiano?QM(qabs(qsin(ph)),QL(12,100)):0,hug=muHug[b];
  const q32 sq=QI(1)-QM(QL(1,10),qsin(QM(clampd(hug,0,QL(12,10)),QL(26,10))));
  const M34 B=mC(4,mT(x,F+bob,z),mRY(M_PI+(b?-QL(25,100):QL(25,100))),mRZ(sway),mS(sq,QI(1),QI(1)));
  static const q32 FUR[2][3]={{QL(72,100),QL(5,10),QL(3,10)},{QL(86,100),QL(78,100),QL(64,100)}},MUZ[3]={QL(92,100),QL(84,100),QL(7,10)},EYE[3]={QL(6,100),QL(5,100),QL(5,100)},BOW[2][3]={{QL(85,100),QL(15,100),QL(2,10)},{QL(2,10),QL(4,10),QL(8,10)}};
  const q32*fu=FUR[b];
  #define SPH(px,py,pz,rx,ry,rz,c) drawMeshO(&M_ICO,mMul(B,mC(2,mT(px,py,pz),mS(rx,ry,rz))),DO(.tint=(c)))
  SPH(0,QL(105,100),0,QL(55,100),QL(65,100),QL(48,100),fu);                 /* body */
  SPH(0,QL(1,1),QL(3,10),QL(34,100),QL(4,10),QL(15,100),MUZ);                  /* tummy */
  SPH(0,QL(196,100),0,QL(42,100),QL(4,10),QL(38,100),fu);                     /* head */
  for(int s=-1;s<=1;s+=2){SPH(s*QL(32,100),QL(232,100),0,QL(14,100),QL(14,100),QL(8,100),fu);SPH(s*QL(32,100),QL(232,100),QL(3,100),QL(8,100),QL(8,100),QL(6,100),MUZ);
    SPH(s*QL(13,100),QL(204,100),QL(33,100),QL(45,1000),QL(5,100),QL(3,100),EYE);
    const q32 arm=muPiano?QM(qsin(ph*2+s),QL(4,10)):QM(qsin(QM(muFlagT,QL(7,10))+s),QL(1,10));const q32 up=hug>0?QL(4,10):0;
    SPH(s*QL(6,10),QL(13,10)+QM(arm,QL(3,10))+up,QL(12,100)+up/2,QL(17,100),QL(42,100),QL(17,100),fu);
    SPH(s*QL(3,10),QL(4,10),QL(1,10),QL(22,100),QL(4,10),QL(24,100),fu);SPH(s*QL(3,10),QL(12,100),QL(22,100),QL(18,100),QL(12,100),QL(2,10),MUZ);}
  SPH(0,QL(188,100),QL(34,100),QL(16,100),QL(12,100),QL(12,100),MUZ);SPH(0,QL(194,100),QL(46,100),QL(6,100),QL(45,1000),QL(4,100),EYE);
  SPH(0,QL(158,100),QL(28,100),QL(16,100),QL(8,100),QL(6,100),BOW[b]);
  #undef SPH
}
static void muDraw(void){
  if(!muBuilt)return;const q32 dc=hyp2(MXP-CX,MZC-CZ);if(dc>QI(75))return;lushFur(0);
  const q32 F=muT;static const q32 BR[3]={QL(9,10),QL(72,100),QL(32,100)},STL[3]={QL(55,100),QL(58,100),QL(62,100)},LAMP[3]={QI(1),QL(88,100),QL(6,10)},
    BLK[3]={QL(1,10),QL(1,10),QL(11,100)},WH[3]={QL(95,100),QL(94,100),QL(9,10)},CU[3]={QL(85,100),QL(48,100),QL(28,100)};
  setWire(QI(255),QI(210),QI(120));
  /* lamps hanging from the tie beams */
  static const q32 LX6[6]={QL(885,10),QL(918,10),QL(952,10),QL(1008,10),QL(1042,10),QL(1076,10)};
  for(int k=0;k<6;k++){const q32 x=LX6[k],z=MZC;kCylP(x,F+QL(5,10)+QI(4),z,x,F+MU_WH-QL(35,100),z,QL(1,100),0,BLK,0);
    glowBox(x,F+QL(445,100),z,QL(3,10),QL(22,100),QL(3,10),I3,LAMP);}
  if(dc<QI(40)){
  /* the Morse key and the sounder's armature */
  {int down=0;if(muKeyT>=0)for(int i=0;i+1<muKeyN;i+=2)if(muKeyT>=muKeyOn[i]&&muKeyT<muKeyOn[i+1])down=1;
   const M34 L=mC(2,mT(QL(884,10),F+QL(87,100),QL(1117,10)),mRX(down?QL(8,100):0));part3(L,0,0,-QL(3,100),QL(3,100),QL(2,100),QL(14,100),TX_FLAT,BR);
   drawMeshO(&M_ICO,mMul(L,mC(2,mT(0,QL(3,100),-QL(1,10)),mS(QL(25,1000),QL(15,1000),QL(25,1000)))),DO(.tint=BLK));
   kBoxD(QL(8910,100),F+QL(102,100)-(down?QL(15,1000):0),QL(11164,100),QL(8950,100),F+QL(104,100)-(down?QL(15,1000):0),QL(11176,100),BR);
   /* the galvanometer needle */
   const q32 a=down?QL(6,10):QM(qsin(QM(muNow,QL(9,10))),QL(5,100));kCylP(QL(8975,100),F+QL(96,100),QL(11217,100),QL(8975,100)+QM(qsin(a),QL(11,100)),F+QL(96,100)+QM(qcos(a),QL(11,100)),QL(11217,100),QL(5,1000),0,BLK,1);}
  /* the line: a travelling pulse, smeared unless the coils are on */
  {const q32 x0=QL(914,10),x1=QL(968,10),t=clampd(QD(muPulse,QL(16,10)),0,QI(1)),pc=lerp(x0,x1,t),sig=muCoils?QL(1,10):QL(1,10)+QM(t,QL(14,10)),amp=muCoils?QI(1):QD(QL(1,10),sig);
   if(muPulse<QL(19,10))for(int k=0;k<40;k++){const q32 x=lerp(x0,x1,QD(QI(k),QI(39))),d=QD(x-pc,sig),e=QM(amp,qexp(-QM(d,d)/2));if(e<QL(4,100))continue;
     const q32 c[3]={QM(QL(4,10),e)+QL(1,10),QM(QL(9,10),e)+QL(1,10),QM(QI(1),e)};glowBox(x,F+QL(136,100),QL(1119,10),QL(14,100),QM(QL(5,100),qmin(QI(1),e*2))+QL(1,100),QL(5,100),I3,c);}
   if(muCoils)for(int k=0;k<6;k++){const q32 x=QL(9185,100)+QM(QI(k),QL(9,10));kCylP(x-QL(12,100),F+QL(136,100),QL(1119,10),x+QL(12,100),F+QL(136,100),QL(1119,10),QL(45,1000),0,CU,0);}}
  /* the globe, the layer above it, and a radio signal skipping between them */
  {const q32 gx=QI(92),gy=F+QL(175,100),gz=QI(108),rg=QL(55,100),rl=QL(78,100),spin=QM(muNow,QL(2,10));static const q32 SEA[3]={QL(2,10),QL(42,100),QL(8,10)},LND[3]={QL(3,10),QL(62,100),QL(28,100)},LAY[3]={QL(55,100),QL(4,10),QI(1)};
   lushFur(LC_VIVID);drawMeshO(&M_MUSPH,mC(2,mT(gx,gy,gz),mS(rg,rg,rg)),DO(.tint=SEA));
   for(int k=0;k<7;k++){const q32 a=spin+k*QL(9,10),la=QM(qsin(k*QL(23,10)),QL(7,10));drawMeshO(&M_ICO,mC(3,mT(gx,gy,gz),mRY(a),mC(2,mT(0,QM(qsin(la),rg),QM(qcos(la),rg)-QL(5,100)),mS(QL(18,100),QL(12,100),QL(1,10)))),DO(.tint=LND));}lushFur(0);
   for(int k=0;k<36;k++){const q32 a=k*TAU/36+spin/3;glowBox(gx+QM(qsin(a),rl),gy+QM(qsin(QM(a,QI(3))),QL(4,100)),gz+QM(qcos(a),rl),QL(3,100),QL(3,100),QL(3,100),I3,LAY);}
   kBoxD(gx-QL(4,100),F+QL(11,10),gz-QL(4,100),gx+QL(4,100),gy-rg+QL(5,100),gz+QL(4,100),BR);
   if(muRadio>=0){const q32 s=QM(muRadio,QL(9,10));for(int tr=0;tr<6;tr++){const q32 u=s-tr*QL(4,100);if(u<0)continue;const q32 hop=QL(45,100),ph2=QD(qmod(u,hop),hop)*2,h=ph2<QI(1)?ph2:QI(2)-ph2,r=lerp(rg+QL(2,100),rl-QL(2,100),h),a=u-QI(1);
       const q32 c[3]={QI(1),QM(QL(8,10),QI(1)-tr*QL(15,100)),QL(3,10)};glowBox(gx+QM(qsin(a),r),gy+QM(qcos(QM(a,QL(3,10))),QL(1,10)),gz+QM(qcos(a),r),QL(5,100),QL(5,100),QL(5,100),I3,c);}}}
  /* the Faraday Medal, turning */
  {const q32 a=QM(muNow,QL(6,10));kCylP(QL(876,10)-QM(qsin(a),QL(1,100)),F+QL(14,10),QI(102)-QM(qcos(a),QL(1,100)),QL(876,10)+QM(qsin(a),QL(1,100)),F+QL(14,10),QI(102)+QM(qcos(a),QL(1,100)),QL(16,100),0,BR,0);
   kBoxD(QL(8745,100),F+QI(1),QL(10195,100),QL(8775,100),F+QL(124,100),QL(10205,100),BR);}
  /* the bicycle by the partition: two wheels, a diamond frame, a saddle */
  {const q32 bx=QL(972,10),by=F,z0=QL(1012,10),z1=QL(1030,10),wr=QL(35,100);static const q32 FRM[3]={QL(2,10),QL(22,100),QL(25,100)};
   for(int w=0;w<2;w++){const q32 wz=w?z1:z0;for(int k=0;k<12;k++){const q32 a=k*TAU/12+muBikeA,a2=(k+1)*TAU/12+muBikeA;kCylP(bx,by+wr+QM(qcos(a),wr),wz+QM(qsin(a),wr),bx,by+wr+QM(qcos(a2),wr),wz+QM(qsin(a2),wr),QL(2,100),0,BLK,0);
       if(k%3==0)kCylP(bx,by+wr,wz,bx,by+wr+QM(qcos(a),wr),wz+QM(qsin(a),wr),QL(5,1000),0,STL,0);}}
   const q32 bb[3]={bx,by+wr,QL(1022,10)},st[3]={bx,by+QL(85,100),QL(1018,10)},hd[3]={bx,by+QL(9,10),QL(1027,10)};
   kCylP(bx,by+wr,z0,st[0],st[1],st[2],QL(15,1000),0,FRM,0);kCylP(bb[0],bb[1],bb[2],st[0],st[1],st[2],QL(15,1000),0,FRM,0);kCylP(bb[0],bb[1],bb[2],hd[0],hd[1]-QL(1,10),hd[2],QL(15,1000),0,FRM,0);
   kCylP(st[0],st[1],st[2],hd[0],hd[1],hd[2],QL(15,1000),0,FRM,0);kCylP(hd[0],hd[1]+QL(1,10),hd[2],bx,by+wr,z1,QL(15,1000),0,FRM,0);kCylP(bx,by+wr,z0,bb[0],bb[1],bb[2],QL(15,1000),0,FRM,0);
   kBoxD(bx-QL(5,100),st[1],st[2]-QL(12,100),bx+QL(5,100),st[1]+QL(5,100),st[2]+QL(8,100),BLK);kBoxD(bx-QL(25,100),hd[1]+QL(1,10),hd[2]-QL(2,100),bx+QL(25,100),hd[1]+QL(13,100),hd[2]+QL(2,100),STL);}
  /* the vault door's handwheel */
  {const q32 cx=QI(100),cy=F+QL(132,100),cz=QL(10825,100),r=QL(45,100);
   for(int k=0;k<4;k++){const q32 a=muWheel+k*M_PI/2;kCylP(cx,cy,cz,cx+QM(qsin(a),r),cy+QM(qcos(a),r),cz,QL(25,1000),0,STL,0);}
   for(int k=0;k<16;k++){const q32 a=muWheel+k*TAU/16,a2=a+TAU/16;kCylP(cx+QM(qsin(a),r),cy+QM(qcos(a),r),cz,cx+QM(qsin(a2),r),cy+QM(qcos(a2),r),cz,QL(3,100),0,STL,0);}
   kCylP(cx,cy,cz-QL(1,10),cx,cy,cz+QL(25,100),QL(7,100),0,STL,0);}
  /* the piano's keys, going down by themselves */
  {pthread_mutex_lock(&AU.mu);const int64_t now=AU.t;pthread_mutex_unlock(&AU.mu);const q32 x0=QL(1028,10),z0=QL(10866,100),z1=QL(10888,100),kw=QD(QL(14,10),QI(36));
   static const int WH7[7]={0,2,4,5,7,9,11};
   for(int w=0;w<36;w++){const int midi=36+(w/7)*12+WH7[w%7],k=midi-36;const int dn=muPiano&&muPKey[k]>0&&now>=muPKey[k]&&now<muPKey[k]+(int64_t)(SR/7);const q32 x=x0+QM(QI(w),kw);
     kBoxD(x+QL(3,1000),F+QL(72,100)-(dn?QL(12,1000):0),z0,x+kw-QL(3,1000),F+QL(745,1000)-(dn?QL(12,1000):0),z1,WH);
     const int bl=w%7;if(bl!=2&&bl!=6&&w<35){const int bk=midi+1-36;const int bd=muPiano&&muPKey[bk]>0&&now>=muPKey[bk]&&now<muPKey[bk]+(int64_t)(SR/7);
       kBoxD(x+kw-QL(9,1000),F+QL(745,1000)-(bd?QL(12,1000):0),z0+QL(9,100),x+kw+QL(9,1000),F+QL(77,100)-(bd?QL(12,1000):0),z1,BLK);}}}
  /* two giant teddy bears */
  setWire(QI(255),QI(180),QI(150));muBear(0);muBear(1);
  /* the spectrogram screen: what has played so far, faint noise everywhere else */
  {const q32 x=MX1-MU_WT-QL(18,100),cw=QD(QI(8),QI(MU_SC)),rh=QD(QL(26,10),QI(MU_SR));const int upto=muSpec?QT(qfloor(muSCol)):-1;
   for(int c=0;c<MU_SC;c++)for(int r=0;r<MU_SR;r++){const int lit=c<=upto&&muImg[r][c];q32 e;
     if(lit)e=QL(75,100)+QM(QL(25,100),qsin(QM(muNow,QI(3))+c));else{e=QM(hash2(c,r,(int)QT(qfloor(QM(muNow,QI(8))))),QL(16,100));if(c==upto)e+=QL(35,100);if(e<QL(12,100))continue;}
     const q32 col[3]={qmin(QI(1),QM(e,QL(13,10))),QM(QM(QM(e,e),e),QI(1)),QM(QM(QI(1)-e,QL(9,10)),e)+QM(QL(15,100),e)};
     glowBox(x,F+QL(36,10)-QM(QI(r)+QL(5,10),rh),QL(1105,10)-QM(QI(c)+QL(5,10),cw),QL(2,100),QM(rh,QL(9,10)),QM(cw,QL(9,10)),I3,col);}}
  /* ---- the new exhibits ---- */
  {static const q32 GOLD[3]={QI(1),QL(82,100),QL(35,100)},LAMPON[3]={QI(1),QL(92,100),QL(6,10)},GLASS[3]={QL(8,10),QL(82,100),QL(78,100)},SWB[3]={QL(7,10),QL(7,10),QL(72,100)};
   /* the energy-flow table: switch, lamp, and the flow in the field beside the wires */
   {const q32 hx=QL(8955,100),hy=F+QL(97,100),hz=QL(10615,100),a=muPoy?0:QL(9,10);kCylP(hx,hy,hz,hx+QM(qcos(a),QL(22,100)),hy+QM(qsin(a),QL(22,100)),hz,QL(7,1000),0,SWB,0);
    if(muPoy)glowBox(QL(9025,100),F+QL(117,100),QL(1063,10),QL(9,100),QL(11,100),QL(9,100),I3,LAMPON);else kBoxD(QL(9007,100),F+QL(108,100),QL(10595,100),QL(9043,100),F+QL(126,100),QL(10665,100),GLASS);
    if(muPoy){static const q32 LZ[5]={QL(1063,10),QL(1063,10),QL(1063,10),QL(10595,100),QL(10665,100)},LY[5]={QL(95,100),QL(104,100),QL(87,100),QL(95,100),QL(95,100)},LW[5]={QI(1),QL(55,100),QL(55,100),QL(4,10),QL(4,10)};
      for(int l=0;l<5;l++)for(int k=0;k<7;k++){const q32 u=qmod(QM(muNow,QL(35,100))+QD(QI(k),QI(7)),QI(1)),x=lerp(QL(8905,100),QL(9005,100),u),e=QM(LW[l],qsin(QM(u,M_PI)));
        const q32 c[3]={QM(GOLD[0],e),QM(GOLD[1],e),QM(GOLD[2],e)};glowBox(x,F+LY[l],LZ[l],QL(4,100),QL(18,1000),QL(18,1000),I3,c);}
      /* the magnetic field circling each wire, the two the opposite way */
      static const q32 BL[3]={QL(3,10),QL(55,100),QI(1)};for(int w=0;w<2;w++)for(int p=0;p<3;p++)for(int k=0;k<8;k++){const q32 a=QD(QM(QI(k),TAU),QI(8))+(w?-muNow:muNow)*2,x=QL(8935,100)+QM(QI(p),QL(4,10));
        glowBox(x,F+QL(95,100)+QM(qsin(a),QL(5,100)),(w?QL(10645,100):QL(10615,100))+QM(qcos(a),QL(5,100)),QL(8,1000),QL(8,1000),QL(8,1000),I3,BL);}}}
   /* the moving charge and its squashed field */
   {const q32 b=MU_BETA[muBeta],gam=QD(QI(1),qsqrt(QI(1)-QM(b,b))),xc=QL(947,10)+QM(QL(14,10),qsin(muEllP)),yc=F+QL(13,10),zc=QL(10165,100);static const q32 CH[3]={QI(1),QL(3,10),QL(25,100)};
    drawMeshO(&M_MUSPH,mC(2,mT(xc,yc,zc),mS(QL(55,1000),QL(55,1000),QL(55,1000))),DO(.lit=1,.tint=CH));
    for(int p=0;p<3;p++){const q32 ph=QD(QM(QI(p),M_PI),QI(3)),cp=qcos(ph),sp=qsin(ph);
      for(int k=0;k<16;k++){const q32 t0=QD(QM(QI(2*k+1),M_PI),QI(16)),c0=qcos(t0),s0=QM(qsin(t0),gam),m=hyp2(c0,s0),dx=QD(c0,m),dp=QD(s0,m);
        for(int j=1;j<=5;j++){const q32 r=QL(7,100)+QM(QI(j),QL(8,100)),e=QM(QI(1)-QM(QI(j),QL(15,100)),QL(55,100)+QM(QL(45,100),qabs(dp)));const q32 c[3]={QM(QL(55,100),e),QM(QL(75,100),e),e};
          glowBox(xc+QM(dx,r),yc+QM(QM(dp,r),cp),zc+QM(QM(dp,r),sp),QL(18,1000),QL(18,1000),QL(18,1000),I3,c);}}}}
   /* the card drawers; the one you pulled slides out with its card up */
   {const q32 o=QM(QL(32,100),clampd(qmin(QI(4)+QL(5,10)-muDrawT,muDrawT)*4,0,QI(1)));static const q32 DF[3]={QL(5,10),QL(34,100),QL(2,10)},HN[3]={QL(93,100),QL(75,100),QL(3,10)},CRD[3]={QL(96,100),QL(94,100),QL(86,100)};
    for(int d=0;d<8;d++){const q32 z0=QL(10955,100)+QM(QI(d&1),QL(56,100)),y0=F+QL(8,100)+QM(QI(d>>1),QL(25,100)),out=d==muWord&&muDrawT>0?o:0;
      kBoxD(QL(969,10)-QL(3,100)-out,y0,z0,QL(969,10)-out+(out>0?QL(4,10):0),y0+QL(22,100),z0+QL(5,10),DF);
      kBoxD(QL(969,10)-QL(5,100)-out,y0+QL(9,100),z0+QL(2,10),QL(969,10)-QL(3,100)-out,y0+QL(13,100),z0+QL(3,10),HN);
      if(out>QL(1,10))kBoxD(QL(969,10)-out+QL(4,100),y0+QL(12,100),z0+QL(8,100),QL(969,10)-out+QL(6,100),y0+QL(34,100),z0+QL(42,100),CRD);}}
   /* the drill machine's pads and speaker cones */
   {pthread_mutex_lock(&AU.mu);const int64_t now=AU.t;pthread_mutex_unlock(&AU.mu);int64_t lk=-1;
    for(int s=0;s<16;s++){const q32 x=QL(1069,10)+QM(QI(s%4),QL(31,100)),z=QL(1045,10)+QM(QI(s/4),QL(22,100));const int p=muDPat[s],hit=muDrill&&muDHit[s]>0&&now>=muDHit[s]&&now<muDHit[s]+(int64_t)(SR/9);
      if(muDrill&&(p&1)&&muDHit[s]>lk&&muDHit[s]<=now)lk=muDHit[s];
      const q32 e=hit?QI(1):muDrill&&p?QL(22,100):QL(8,100);const q32 c[3]={(p&1)?e:QM(e,QL(9,10)),(p&2)?QM(e,QL(85,100)):QM(e,QL(4,10)),(p&4)&&!(p&3)?e:QM(e,QL(2,10))};
      if(hit||(muDrill&&p))glowBox(x+QL(13,100),F+QL(875,1000),z+QL(9,100),QL(25,100),QL(25,1000),QL(16,100),I3,c);else kBoxD(x+QL(1,100),F+QL(86,100),z+QL(1,100),x+QL(25,100),F+QL(88,100),z+QL(17,100),c);}
    const q32 pu=lk>0?clampd(QI(1)-QD(QI((int)(now-lk)),QI(SR/8)),0,QI(1)):0;static const q32 CN[3]={QL(12,100),QL(12,100),QL(13,100)},DC[3]={QL(9,10),QL(45,100),QL(2,10)};
    for(int k=0;k<2;k++)for(int c=0;c<2;c++){const q32 x=k?QL(10915,100):QL(10585,100),y=F+QL(4,10)+QM(QI(c),QL(65,100)),r=c?QL(16,100):QL(26,100),d=QL(2,100)+QM(pu,QL(5,100));
      kCylP(x,y,QL(1043,10)-QL(5,1000),x,y,QL(1043,10)-d,r,0,CN,0);if(muDrill)glowBox(x,y,QL(1043,10)-d-QL(1,100),QM(r,QL(5,10)),QM(r,QL(5,10)),QL(1,100),I3,DC);}}
   /* the bouncing ball */
   {static const q32 BL[3]={QL(88,100),QL(9,10),QL(95,100)};drawMeshO(&M_MUSPH,mC(2,mT(MU_BALLX,F+QL(102,100)+QL(55,1000)+muBallH,MU_BALLZ),mS(QL(55,1000),QL(55,1000),QL(55,1000))),DO(.tint=BL));}
   /* the tuning forks: the tines spread and glow while they ring */
   {static const q32 FK[3]={QL(78,100),QL(8,10),QL(84,100)};
    for(int i=0;i<4;i++){const q32 x=QI(107)+QM(QI(i),QL(45,100)),t=muTuneT,d=QM(QI(i),QL(35,100));const int ring=t>=0&&((t>=d&&t<d+QL(9,10))||(t>=QL(15,10)&&t<QL(45,10)));
      const q32 v=ring?QM(QL(6,1000),qsin(QM(muNow,QI(90))+QI(i))):0;const q32*c=ring?GOLD:FK;
      for(int s=-1;s<=1;s+=2){const q32 tx=x+s*(QL(2,100)+v);if(ring)glowBox(tx,F+QL(117,100),QL(1081,10),QL(1,100),QL(38,100),QL(1,100),I3,c);else kBoxD(tx-QL(5,1000),F+QL(98,100),QL(10805,100),tx+QL(5,1000),F+QL(136,100),QL(10815,100),c);}}}
  }
  }
  /* St Piran's flag, flying */
  {static const q32 PB[3]={QL(6,100),QL(6,100),QL(7,100)},PW[3]={QL(96,100),QL(96,100),QL(94,100)};const q32 px=QL(1116,10),pz=QL(984,10),g=terrainH(px,pz)+QL(74,10);
   for(int k=0;k<8;k++){const q32 u0=QD(QI(k),QI(8)),u1=QD(QI(k+1),QI(8)),w0=QM(qsin(QM(muFlagT,QI(5))-k*QL(6,10)),QM(u0,QL(16,100))),um=(u0+u1)/2;
     const q32 x=px+QM(um,QL(18,10)),z=pz+w0;const int cross=(k==3||k==4);
     kBoxD(x-QL(12,100),g-QL(12,10),z-QL(1,100),x+QL(12,100),g,z+QL(1,100),cross?PW:PB);
     if(!cross){kBoxD(x-QL(12,100),g-QL(68,100),z-QL(12,1000),x+QL(12,100),g-QL(52,100),z+QL(12,1000),PW);}}}
}

/* =====================================================================
 *  RAPTOR FIELD (PEACE, C only). Past the west edge of the map (x < 0,
 *  where the compass reads W) lies an airfield: a 164 m runway (36/18)
 *  with its markings and edge lights, a taxiway, an apron, an arched
 *  hangar, a control tower with a turning radar, a fuel truck and a
 *  windsock. An F-22 Raptor waits on the apron and you can fly it.
 *  Around everything a patchwork of steppe fields runs to the horizon,
 *  so there is a country to fly over. All of it goes in the PEACE list,
 *  so the war frames do not change.
 *
 *  Flying: W/S throttle, SHIFT afterburner, the mouse (or the arrows and
 *  A/D) pitch and roll, Q/E rudder and nosewheel, SPACE brakes on the
 *  ground and the speed brake in the air, V chase / far chase / cockpit,
 *  click or F for flares, F to climb out once stopped. Arcade physics:
 *  above about 60 m/s it goes where the nose points and trades speed for
 *  height, below that it stalls and the nose drops; bank and pull to turn.
 *  Touch down gently with the wheels out (they come down by themselves
 *  when low and slow) or it is a crash, and the ground crew builds another.
 * ===================================================================== */
#define AFX0 QI(-128)       /* airfield west edge; it spans z 0..WORLD */
#define AFY QI(2)           /* airfield level */
#define AFPL QI(-1)         /* the steppe around everything */
#define RWX0 QI(-72)        /* runway: x -72..-58, z 14..178 */
#define RWX1 QI(-58)
#define RWXC QI(-65)
#define RWZ0 QI(14)
#define RWZ1 QI(178)
#define JPX QI(-26)         /* the Raptor's parking spot on the apron, nose west */
#define JPZ QI(96)
#define JGH QL(21,10)       /* jet origin above the bottom of its wheels */
#define JFAR QI(1200)       /* the airspace: past this from the map centre it turns home */
static int afBuilt=0,afSeen=0,afNear=0,jetOn=0,jetGnd=1,jetDead=0,jetView=0,jetTP=0,jetGear=1,jetUp=0,jetOut=0;
static q32 jP[3],jV[3],jF[3],jU[3],jR[3],jThr=0,jAB=0,jBurn=0,jSx=0,jSy=0,jGearA=QI(1),jDeadT=0,jHd=0,jGp=0,jSpd=0,jMy=0,
  jCyw=0,jCpt=0,jCam[5],jG=QI(1),jAGL=0,jRoarT=0,jFlCd=0,jAirT=0,afT=0,jPV[3];
static int jVo[2]={-1,-1};
static Mesh M_F22,M_F22G,M_F22S,M_JFL,M_SOCK;
typedef struct{q32 x0,z0,x1,z1;}AfBox;
static const AfBox AFB[]={{QI(-41),QI(130),QI(-40),QI(152)},{QI(-16),QI(130),QI(-15),QI(152)},{QI(-41),QI(152),QI(-15),QI(153)},  /* hangar walls */
  {QL(-262,10),QL(538,10),QL(-218,10),QL(582,10)},{QL(-232,10),QI(75),QL(-168,10),QL(818,10)}};                                    /* tower, fuel truck */
#define NAFB ((int)(sizeof AFB/sizeof AFB[0]))

/* ---- ground: the map's own west edge, flat airfield, then down to the steppe ---- */
static q32 afH(q32 x,q32 z){
  const q32 e=terrainH(0,clampd(z,0,QI(WORLD)-QL(1,1000)));
  const q32 base=lerp(e,AFY,bSS(0,QI(12),-x)),w=QM(QM(bSS(AFX0,AFX0+QI(10),x),bSS(0,QI(10),z)),bSS(QI(WORLD),QI(WORLD-10),z));
  return lerp(AFPL,base,w);
}
static q32 afXMin(q32 z){return peace&&!inCh&&z>QI(3)&&z<QI(WORLD-3)?AFX0+QI(12):QI(1);}
/* what the jet would hit: the map and the airfield, the beach, the sea, or the steppe */
static q32 jGround(q32 x,q32 z,int*sea){
  *sea=0;
  if(z>=QI(WORLD)){const q32 s=(x<0||x>QI(WORLD))?-QL(32,10):terrainH(x,z);if(s<QL(1,10)){*sea=1;return 0;}return s;}
  if(x>QI(WORLD)||z<0)return AFPL;
  return terrainH(x,z);
}

/* ---- small vector helpers on q32[3] ---- */
static q32 jDot(const q32*a,const q32*b){return QM(a[0],b[0])+QM(a[1],b[1])+QM(a[2],b[2]);}
static void jNorm(q32*a){const q32 l=hyp3(a[0],a[1],a[2]);if(l<QL(1,1000)){a[0]=a[1]=0;a[2]=QI(1);return;}a[0]=QD(a[0],l);a[1]=QD(a[1],l);a[2]=QD(a[2],l);}
static void jCross(const q32*a,const q32*b,q32*o){const q32 x=QM(a[1],b[2])-QM(a[2],b[1]),y=QM(a[2],b[0])-QM(a[0],b[2]),z=QM(a[0],b[1])-QM(a[1],b[0]);o[0]=x;o[1]=y;o[2]=z;}
static void jRot(q32*a,q32*b,q32 an){const q32 c=qcos(an),s=qsin(an);for(int k=0;k<3;k++){const q32 x=a[k],y=b[k];a[k]=QM(x,c)+QM(y,s);b[k]=QM(y,c)-QM(x,s);}}
static void jTurnW(q32*v,q32 an){const q32 c=qcos(an),s=qsin(an),x=v[0],z=v[2];v[0]=QM(x,c)+QM(z,s);v[2]=QM(z,c)-QM(x,s);}
static void jOrtho(void){jNorm(jF);jCross(jU,jF,jR);jNorm(jR);jCross(jF,jR,jU);jNorm(jU);}
static M34 jMat(void){return mRaw(jR[0],jU[0],jF[0],jP[0],jR[1],jU[1],jF[1],jP[1],jR[2],jU[2],jF[2],jP[2]);}
static q32 jHead(void){const q32 x=jF[0]-jU[0]/2,z=jF[2]-jU[2]/2;return hyp2(x,z)>QL(1,100)?qatan2(x,z):jHd;}

/* ---- the F-22: lofted chined fuselage, gold canopy, diamond wings, canted tails, 2D nozzles ---- */
static const q32 JST[][4]={ /* z, chine half width, top, bottom */
  {QL(94,10),0,0,0},{QL(82,10),QL(35,100),QL(30,100),QL(26,100)},{QL(66,10),QL(70,100),QL(52,100),QL(46,100)},{QI(5),QL(95,100),QL(68,100),QL(60,100)},
  {QL(36,10),QL(145,100),QL(76,100),QL(72,100)},{QI(2),QI(2),QL(76,100),QL(78,100)},{QI(-1),QL(225,100),QL(70,100),QL(78,100)},{QI(-4),QL(215,100),QL(62,100),QL(70,100)},
  {QL(-65,10),QL(175,100),QL(52,100),QL(58,100)},{QL(-83,10),QL(145,100),QL(45,100),QL(45,100)},{QI(-9),QL(135,100),QL(42,100),QL(40,100)}};
#define NJST ((int)(sizeof JST/sizeof JST[0]))
static void jRing(const q32*s,V3*o){const q32 w=s[1],t=s[2],b=s[3],z=s[0];
  o[0]=V(0,t,z);o[1]=V(QM(w,QL(55,100)),QM(t,QL(82,100)),z);o[2]=V(w,QM(t,QL(4,100)),z);o[3]=V(QM(w,QL(72,100)),-QM(b,QL(62,100)),z);
  o[4]=V(0,-b,z);o[5]=V(-QM(w,QL(72,100)),-QM(b,QL(62,100)),z);o[6]=V(-w,QM(t,QL(4,100)),z);o[7]=V(-QM(w,QL(55,100)),QM(t,QL(82,100)),z);}
static q32 jTopAt(q32 z){for(int i=0;i+1<NJST;i++)if(z<=JST[i][0]&&z>=JST[i+1][0]){const q32 u=QD(z-JST[i][0],JST[i+1][0]-JST[i][0]);return lerp(JST[i][2],JST[i+1][2],u);}return 0;}
static void jQ(MB*b,V3 a,V3 bb,V3 c,V3 d,Col3 col,V3 n,int two){mbQuadN(b,a,bb,c,d,TX_FLAT,col,n,two);}
static void jMeshes(void){
  const Col3 TOP=CL(QL(56,100),QL(59,100),QL(62,100)),SIDE=CL(QL(5,10),QL(53,100),QL(56,100)),BEL=CL(QL(43,100),QL(45,100),QL(48,100)),
    DARK=CL(QL(1,10),QL(1,10),QL(11,100)),NOZ=CL(QL(3,10),QL(3,10),QL(32,100)),GLASS=CL(QL(66,100),QL(54,100),QL(24,100)),RAD=CL(QL(42,100),QL(44,100),QL(47,100));
  MB b;mbInit(&b,QI(8));
  /* fuselage */
  for(int i=0;i+1<NJST;i++){V3 A[8],B[8];jRing(JST[i],A);jRing(JST[i+1],B);
    for(int k=0;k<8;k++){const int k2=(k+1)&7;const q32 mx=(A[k].v[0]+A[k2].v[0]+B[k].v[0]+B[k2].v[0])/4,my=(A[k].v[1]+A[k2].v[1]+B[k].v[1]+B[k2].v[1])/4;
      const Col3 c=i<2?RAD:(k==7||k==0)?TOP:(k==3||k==4)?BEL:SIDE;jQ(&b,A[k],B[k],B[k2],A[k2],c,V(mx,my,i==0?QL(5,10):0),0);}}
  {V3 A[8];jRing(JST[NJST-1],A);const V3 cc=V(0,0,JST[NJST-1][0]);for(int k=0;k<8;k++)mbTri(&b,cc,A[k],A[(k+1)&7],TX_FLAT,DARK,7,0,&(V3){{0,0,QI(-1)}},NULL);}
  /* canopy: a long bubble on the spine */
  {static const q32 CS[][3]={{QL(64,10),QL(4,100),QL(2,100)},{QL(56,10),QL(40,100),QL(36,100)},{QL(46,10),QL(52,100),QL(56,100)},{QL(35,10),QL(48,100),QL(48,100)},{QL(26,10),QL(30,100),QL(22,100)},{QI(2),QL(4,100),QL(2,100)}};
    for(int i=0;i<5;i++){V3 A[5],B[5];for(int k=0;k<5;k++){const q32 a=QM(QI(k),M_PI/4);
        A[k]=V(QM(qcos(a),CS[i][1]),jTopAt(CS[i][0])-QL(4,100)+QM(qsin(a),CS[i][2]),CS[i][0]);B[k]=V(QM(qcos(a),CS[i+1][1]),jTopAt(CS[i+1][0])-QL(4,100)+QM(qsin(a),CS[i+1][2]),CS[i+1][0]);}
      for(int k=0;k<4;k++){const q32 am=QM(QI(k)+QL(5,10),M_PI/4);jQ(&b,A[k],A[k+1],B[k+1],B[k],GLASS,V(qcos(am),qsin(am),0),0);}}}
  for(int s=-1;s<=1;s+=2){const q32 S=QI(s);
    /* wings: diamond section, 42 degree leading edge */
    {const V3 rl=V(QM(S,QI(2)),-QL(5,100),QI(2)),rt=V(QM(S,QI(2)),-QL(5,100),QL(-56,10)),ru=V(QM(S,QI(2)),QL(17,100),QL(-18,10)),rd=V(QM(S,QI(2)),-QL(23,100),QL(-18,10)),
       tl=V(QM(S,QL(68,10)),-QL(5,100),QL(-22,10)),tt=V(QM(S,QL(68,10)),-QL(5,100),QL(-43,10)),tu=V(QM(S,QL(68,10)),0,QL(-325,100)),td=V(QM(S,QL(68,10)),-QL(9,100),QL(-325,100));
      jQ(&b,rl,tl,tu,ru,TOP,V(0,QI(1),QL(4,10)),0);jQ(&b,ru,tu,tt,rt,TOP,V(0,QI(1),-QL(2,10)),0);
      jQ(&b,rl,tl,td,rd,BEL,V(0,QI(-1),QL(4,10)),0);jQ(&b,rd,td,tt,rt,BEL,V(0,QI(-1),-QL(2,10)),0);
      mbTri(&b,tl,tu,td,TX_FLAT,SIDE,7,0,&(V3){{S,0,0}},NULL);mbTri(&b,tt,tu,td,TX_FLAT,SIDE,7,0,&(V3){{S,0,0}},NULL);}
    /* stabilators */
    {const V3 rl=V(QM(S,QL(15,10)),-QL(5,100),QL(-62,10)),rt=V(QM(S,QL(15,10)),-QL(5,100),QL(-96,10)),ru=V(QM(S,QL(15,10)),QL(5,100),QL(-79,10)),
       tl=V(QM(S,QL(44,10)),-QL(5,100),QL(-83,10)),tt=V(QM(S,QL(44,10)),-QL(5,100),QL(-95,10)),tu=V(QM(S,QL(44,10)),-QL(3,100),QL(-89,10));
      jQ(&b,rl,tl,tu,ru,TOP,V(0,QI(1),QL(3,10)),0);jQ(&b,ru,tu,tt,rt,TOP,V(0,QI(1),-QL(3,10)),0);jQ(&b,rl,tl,tt,rt,BEL,V(0,QI(-1),0),0);}
    /* canted fins, 27 degrees out */
    {const V3 rl=V(QM(S,QL(135,100)),QL(45,100),QL(-44,10)),rt=V(QM(S,QL(135,100)),QL(45,100),QL(-79,10)),tl=V(QM(S,QL(267,100)),QL(303,100),QL(-69,10)),tt=V(QM(S,QL(267,100)),QL(303,100),QL(-875,100));
      jQ(&b,rl,rt,tt,tl,SIDE,V(QM(S,QL(891,1000)),-QL(454,1000),0),1);}
    /* intake: grey lip, black mouth, under the chine */
    {const q32 xi=QM(S,QL(105,100)),xo=QM(S,QL(175,100));
      jQ(&b,V(xo,-QL(5,100),QL(31,10)),V(xo,-QL(8,10),QL(29,10)),V(xo,-QL(8,10),QI(1)),V(xo,-QL(5,100),QI(1)),SIDE,V(S,0,0),0);
      jQ(&b,V(xi,-QL(8,10),QL(29,10)),V(xo,-QL(8,10),QL(29,10)),V(xo,-QL(8,10),QI(1)),V(xi,-QL(8,10),QI(1)),BEL,V(0,QI(-1),0),0);
      jQ(&b,V(xi,-QL(5,100),QL(31,10)),V(xo,-QL(5,100),QL(31,10)),V(xo,-QL(8,10),QL(29,10)),V(xi,-QL(8,10),QL(29,10)),DARK,V(QM(S,QL(3,10)),0,QI(1)),0);}
    /* two-dimensional nozzles */
    {const q32 a=QM(S,QL(12,100)),c=QM(S,QL(112,100)),x0=a<c?a:c,x1=a<c?c:a;const int st=b.n;mbBox(&b,x0,-QL(38,100),QL(-995,100),x1,QL(36,100),QL(-87,10),TX_FLAT,NOZ,NULL);(void)st;
      jQ(&b,V(x0+QL(1,10),-QL(28,100),QL(-996,100)),V(x1-QL(1,10),-QL(28,100),QL(-996,100)),V(x1-QL(1,10),QL(26,100),QL(-996,100)),V(x0+QL(1,10),QL(26,100),QL(-996,100)),DARK,V(0,0,QI(-1)),0);}
  }
  M_F22=mbMesh(&b);
  /* landing gear */
  mbInit(&b,QI(8));
  {const Col3 ST=CL(QL(78,100),QL(79,100),QL(8,10)),TY=CL(QL(12,100),QL(12,100),QL(13,100));
    mbBox(&b,-QL(6,100),-QL(177,100),QL(545,100),QL(6,100),-QL(45,100),QL(56,10),TX_FLAT,ST,NULL);
    int st=b.n;mbCyl(&b,0,0,-QL(1,10),QL(1,10),QL(33,100),QL(33,100),10,TX_FLAT,TY,1);mbXf(&b,st,mC(2,mT(0,-QL(177,100),QL(55,10)),mRZ(M_PI/2)));
    for(int s=-1;s<=1;s+=2){const q32 x=QM(QI(s),QL(155,100));
      mbBox(&b,x-QL(7,100),-QL(17,10),QL(-157,100),x+QL(7,100),-QL(6,10),QL(-143,100),TX_FLAT,ST,NULL);
      mbBox(&b,x+QM(QI(s),QL(15,100))-QL(2,100),-QL(14,10),QL(-24,10),x+QM(QI(s),QL(15,100))+QL(2,100),-QL(5,10),QL(-6,10),TX_FLAT,CL(QL(5,10),QL(53,100),QL(56,100)),NULL);
      st=b.n;mbCyl(&b,0,0,-QL(13,100),QL(13,100),QL(4,10),QL(4,10),12,TX_FLAT,TY,1);mbXf(&b,st,mC(2,mT(x+QM(QI(s),QL(7,100)),-QL(17,10),QL(-15,10)),mRZ(M_PI/2)));}}
  M_F22G=mbMesh(&b);
  /* planform shadow: z bands that never overlap, so the darkening is even */
  mbInit(&b,QI(8));
  {static const q32 OL[][2]={{0,QL(94,10)},{QL(7,10),QL(66,10)},{QL(145,100),QL(36,10)},{QI(2),QI(2)},{QL(68,10),QL(-22,10)},{QL(68,10),QL(-43,10)},{QL(21,10),QL(-56,10)},{QL(18,10),QL(-62,10)},{QL(44,10),QL(-83,10)},{QL(44,10),QL(-95,10)},{QL(14,10),QL(-96,10)},{QL(12,10),QL(-995,100)},{0,QL(-995,100)}};
    for(int s=-1;s<=1;s+=2)for(int i=0;i+1<(int)(sizeof OL/sizeof OL[0]);i++){const q32 S=QI(s);
      jQ(&b,V(0,0,OL[i][1]),V(QM(S,OL[i][0]),0,OL[i][1]),V(QM(S,OL[i+1][0]),0,OL[i+1][1]),V(0,0,OL[i+1][1]),CL(QI(1),QI(1),QI(1)),V(0,QI(1),0),1);}}
  M_F22S=mbMesh(&b);
  /* afterburner plume: a cone from z 0 back to z -1 */
  mbInit(&b,QI(8));{const int st=b.n;mbCyl(&b,0,0,0,QI(1),QI(1),QL(8,100),8,TX_FLAT,CL(QI(1),QI(1),QI(1)),0);mbXf(&b,st,mRX(-M_PI/2));}M_JFL=mbMesh(&b);
  /* windsock: orange and white bands, along +z */
  mbInit(&b,QI(8));
  for(int i=0;i<5;i++){const int st=b.n;const q32 r0=QL(45,100)-QM(QI(i),QL(5,100)),r1=r0-QL(5,100);
    mbCyl(&b,0,0,QM(QI(i),QL(6,10)),QM(QI(i+1),QL(6,10)),r0,r1,8,TX_FLAT,i&1?CL(QL(95,100),QL(95,100),QL(92,100)):CL(QI(1),QL(45,100),QL(12,100)),0);mbXf(&b,st,mRX(M_PI/2));
    for(int t=st;t<b.n;t++)b.d[t]=1;}
  M_SOCK=mbMesh(&b);
}

/* ---- building the field ---- */
static void afRect(MB*mb,q32 x0,q32 z0,q32 x1,q32 z1,q32 y,int tex,Col3 c){mbQuadN(mb,V(x0,y,z0),V(x1,y,z0),V(x1,y,z1),V(x0,y,z1),tex,c,V(0,QI(1),0),0);}
/* a 7-segment runway number, 3 x 6 m; dir 1 reads facing north, -1 facing south */
static void afDigit(MB*mb,int d,q32 cx,q32 cz,int dir,q32 y,Col3 c){
  static const uint8_t SEG[10]={0x3f,0x06,0x5b,0x4f,0x66,0x6d,0x7d,0x07,0x7f,0x6f};
  static const q32 R[7][4]={{0,QL(54,10),QI(3),QI(6)},{QL(24,10),QI(3),QI(3),QI(6)},{QL(24,10),0,QI(3),QI(3)},{0,0,QI(3),QL(6,10)},{0,0,QL(6,10),QI(3)},{0,QI(3),QL(6,10),QI(6)},{0,QL(27,10),QI(3),QL(33,10)}};
  for(int k=0;k<7;k++){if(!((SEG[d]>>k)&1))continue;const q32 u0=R[k][0]-QL(15,10),v0=R[k][1]-QI(3),u1=R[k][2]-QL(15,10),v1=R[k][3]-QI(3);
    if(dir>0)afRect(mb,cx+u0,cz+v0,cx+u1,cz+v1,y,TX_FLAT,c);else afRect(mb,cx-u1,cz-v1,cx-u0,cz-v0,y,TX_FLAT,c);}
}
static void afLamp(MB*mb,q32 x,q32 z,Col3 c){mbBox(mb,x-QL(5,100),AFY,z-QL(5,100),x+QL(5,100),AFY+QL(25,100),z+QL(5,100),TX_FLAT,CL(QL(3,10),QL(3,10),QL(3,10)),NULL);
  mbBox(mb,x-QL(12,100),AFY+QL(25,100),z-QL(12,100),x+QL(12,100),AFY+QL(45,100),z+QL(12,100),TX_FLAT,c,NULL);}
static const Col3 AFSEA={QL(12,100),QL(38,100),QL(58,100)};
static const Col3 AFC[6]={{QL(86,100),QL(74,100),QL(38,100)},{QL(42,100),QL(6,10),QL(28,100)},{QL(32,100),QL(48,100),QL(24,100)},{QL(5,10),QL(38,100),QL(26,100)},{QL(78,100),QL(7,10),QL(22,100)},{QL(68,100),QL(7,10),QL(45,100)}};
/* one steppe tile: two or three fields in stripes */
static void afFieldTile(q32 x0,q32 z0,q32 x1,q32 z1){
  MB mb;mbInit(&mb,QI(1));const int n=2+(RNG()<QL(4,10)),along=RNG()<QL(5,10);
  for(int i=0;i<n;i++){const q32 a=QD(QI(i),QI(n)),bq=QD(QI(i+1),QI(n)),j=QI(1)+rr(-QL(6,100),QL(6,100));const Col3 c=AFC[QT(qfloor(RNG()*6))];const Col3 cj=CL(QM(c.r,j),QM(c.g,j),QM(c.b,j));
    if(along)afRect(&mb,lerp(x0,x1,a),z0,lerp(x0,x1,bq),z1,AFPL,TX_FLAT,cj);else afRect(&mb,x0,lerp(z0,z1,a),x1,lerp(z0,z1,bq),AFPL,TX_FLAT,cj);}
  bAdd(&mb);
}
static int afInside(q32 x0,q32 z0,q32 x1,q32 z1,q32 X0,q32 Z0,q32 X1,q32 Z1){return x0>=X0&&x1<=X1&&z0>=Z0&&z1<=Z1;}
static void afSeaRect(q32 x0,q32 z0,q32 x1,q32 z1){MB mb;mbInit(&mb,QI(1));afRect(&mb,x0,z0,x1,z1,-QL(6,10),TX_FLAT,AFSEA);bAdd(&mb);}
/* one 64 m steppe tile; round the south coast circuit (x 0..192, z -330..0) leave its land alone and lay sea round it */
static void afTile64(q32 x,q32 z){
  const int south=x>=QI(-64)&&x<QI(320)&&z>=QI(-448)&&z<0,onMc=x>=0&&x<QI(MCX1);
  if(south&&onMc){if(z<-QI(MCZ1))afSeaRect(x,z,x+QI(64),mind(z+QI(64),-QI(MCZ1)));}
  else if(south&&(x>=0||z<QI(-256)))afSeaRect(x,z,x+QI(64),z+QI(64));
  else afFieldTile(x,z,x+QI(64),z+QI(64));
}
static void afSteppe(void){
  /* 64 m tiles near the map, 128 m tiles further out, up to the sea at z 200 */
  for(q32 z=QI(-576);z<QI(192);z+=QI(64))for(q32 x=QI(-640);x<QI(768);x+=QI(64))if(!afInside(x,z,x+QI(64),z+QI(64),AFX0,0,QI(WORLD),QI(WORLD)))afTile64(x,z);
  for(q32 z=QI(64);z>QI(-2000);z-=QI(128))for(q32 x=QI(-2176);x<QI(2304);x+=QI(128))if(!afInside(x,z,x+QI(128),z+QI(128),QI(-640),QI(-576),QI(768),QI(192)))afFieldTile(x,z,x+QI(128),z+QI(128));
  for(q32 x=QI(-2176);x<QI(2304);){const int nr=x>=QI(-640)&&x<QI(768);const q32 w=nr?QI(64):QI(128);
    if(x+w<=0||x>=QI(WORLD)){MB mb;mbInit(&mb,QI(1));afRect(&mb,x,QI(WORLD),x+w,QI(200),AFPL,TX_FLAT,AFC[2]);afRect(&mb,x,QI(200),x+w,QI(264),-QL(6,10),TX_FLAT,AFSEA);bAdd(&mb);}x+=w;}
  /* open sea further out than the live sea is drawn: under it (where the water is already opaque) and on to the horizon */
  for(q32 z=QI(264);z<QI(2300);z+=QI(256))for(q32 x=QI(-2176);x<QI(2304);x+=QI(256)){MB mb;mbInit(&mb,QI(1));afRect(&mb,x,z,x+QI(256),z+QI(256),-QL(6,10),TX_FLAT,AFSEA);bAdd(&mb);}
  /* the map's east and south sides go down to the steppe */
  MB mb;mbInit(&mb,QI(4));const Col3 soil=CL(QL(72,100),QL(6,10),QL(48,100));
  for(int i=0;i<WORLD;i+=2){const q32 a=QI(i),b2=QI(i+2),e=QI(WORLD);
    mbQuadN(&mb,V(e,terrainH(e,a),a),V(e,terrainH(e,b2),b2),V(e,AFPL,b2),V(e,AFPL,a),TX_DIRT,soil,V(QI(1),0,0),0);
    if(mb.n>120){bAdd(&mb);mbInit(&mb,QI(4));}}
  /* the south coast's west side, where it stands above the steppe */
  for(q32 a=0;a>-QI(MCZ1);a-=QI(2)){const q32 b2=a-QI(2),ha=mcH(0,a),hb=mcH(0,b2);
    if(maxd(ha,hb)>AFPL)mbQuadN(&mb,V(0,hb,b2),V(0,ha,a),V(0,AFPL,a),V(0,AFPL,b2),TX_DIRT,soil,V(QI(-1),0,0),0);
    if(mb.n>120){bAdd(&mb);mbInit(&mb,QI(4));}}
  bAdd(&mb);
}
static void afGrass(void){
  /* 4 m cells out west, 2 m next to the map so its edge matches the map's own vertices */
  for(q32 cz=0;cz<QI(WORLD);cz+=QI(32))for(q32 cx=AFX0;cx<0;cx+=QI(32)){MB mb;mbInit(&mb,QI(32));
    for(q32 z=cz;z<cz+QI(32);){const q32 st=cx>=QI(-32)?QI(2):QI(4);
      for(q32 x=cx;x<cx+QI(32);x+=st){const q32 x1=x+st,z1=z+st;const q32 h00=afH(x,z),h10=afH(x1,z),h01=afH(x,z1),h11=afH(x1,z1);
        const int band=QT(qfloor(QD(x-AFX0,QI(8))))&1;const q32 j=(band?QL(103,100):QL(95,100))+rr(-QL(3,100),QL(3,100)),k=clampd(QD((h00+h11)/2-AFPL,AFY-AFPL),QL(7,10),QI(1));
        mbQuadN(&mb,V(x,h00,z),V(x1,h10,z),V(x1,h11,z1),V(x,h01,z1),TX_GRASS,CL(QM(j,k),QM(j,k),QM(QM(j,k),QL(95,100))),V(0,QI(1),0),0);}
      z+=cx>=QI(-32)?QI(2):QI(4);}
    bAdd(&mb);}
}
static void afPaving(void){
  const q32 ya=AFY+QL(4,100),ym=AFY+QL(8,100);const Col3 ASP=CL(QL(31,100),QL(32,100),QL(34,100)),CON=CL(QL(84,100),QL(84,100),QL(82,100)),WH=CL(QL(93,100),QL(93,100),QL(9,10)),YE=CL(QL(96,100),QL(78,100),QL(2,10));
  for(q32 z=RWZ0;z<RWZ1;z+=QI(16)){MB mb;mbInit(&mb,QI(32));const q32 j=QI(1)+rr(-QL(4,100),QL(4,100));afRect(&mb,RWX0,z,RWX1,mind(z+QI(16),RWZ1),ya,TX_CONC,CL(QM(ASP.r,j),QM(ASP.g,j),QM(ASP.b,j)));bAdd(&mb);}
  MB mb;mbInit(&mb,QI(32));
  afRect(&mb,QI(-58),QI(92),QI(-38),QI(100),ya,TX_CONC,ASP);                       /* taxiway */
  afRect(&mb,QI(-38),QI(72),QI(-14),QI(152),ya,TX_CONC,CON);                       /* apron and hangar floor */
  bAdd(&mb);mbInit(&mb,QI(32));
  /* runway paint: thresholds, numbers, aiming points, centreline, side stripes */
  for(int e=0;e<2;e++){const q32 z0=e?RWZ1-QI(10):RWZ0+QI(2);
    for(int k=0;k<4;k++){const q32 o=QL(12,10)+QM(QI(k),QL(14,10));afRect(&mb,RWXC+o-QL(5,10),z0,RWXC+o+QL(5,10),z0+QI(8),ym,TX_FLAT,WH);afRect(&mb,RWXC-o-QL(5,10),z0,RWXC-o+QL(5,10),z0+QI(8),ym,TX_FLAT,WH);}
    const q32 za=e?RWZ1-QI(40):RWZ0+QI(30);afRect(&mb,RWXC+QL(22,10),za,RWXC+QL(38,10),za+QI(10),ym,TX_FLAT,WH);afRect(&mb,RWXC-QL(38,10),za,RWXC-QL(22,10),za+QI(10),ym,TX_FLAT,WH);}
  afDigit(&mb,3,RWXC-QL(22,10),RWZ0+QI(17),1,ym,WH);afDigit(&mb,6,RWXC+QL(22,10),RWZ0+QI(17),1,ym,WH);
  afDigit(&mb,1,RWXC+QL(22,10),RWZ1-QI(17),-1,ym,WH);afDigit(&mb,8,RWXC-QL(22,10),RWZ1-QI(17),-1,ym,WH);
  for(q32 z=RWZ0+QI(24);z<RWZ1-QI(28);z+=QI(10))afRect(&mb,RWXC-QL(3,10),z,RWXC+QL(3,10),z+QI(5),ym,TX_FLAT,WH);
  afRect(&mb,RWX0+QL(3,10),RWZ0,RWX0+QL(7,10),RWZ1,ym,TX_FLAT,WH);afRect(&mb,RWX1-QL(7,10),RWZ0,RWX1-QL(3,10),RWZ1,ym,TX_FLAT,WH);
  /* taxi line from the runway centre to the parking spot, and the parking box */
  afRect(&mb,RWXC,QL(958,10),JPX-QI(5),QL(962,10),ym,TX_FLAT,YE);
  afRect(&mb,QI(-37),QI(85),QI(-15),QL(855,10),ym,TX_FLAT,YE);afRect(&mb,QI(-37),QL(1065,10),QI(-15),QI(107),ym,TX_FLAT,YE);
  afRect(&mb,QI(-15),QI(85),QL(-145,10),QI(107),ym,TX_FLAT,YE);
  bAdd(&mb);mbInit(&mb,QI(32));
  /* edge lights, green thresholds, red ends */
  for(q32 z=RWZ0+QI(4);z<RWZ1;z+=QI(12)){afLamp(&mb,RWX0-QL(8,10),z,CL(QI(1),QL(95,100),QL(75,100)));afLamp(&mb,RWX1+QL(8,10),z,CL(QI(1),QL(95,100),QL(75,100)));}
  for(q32 x=RWX0;x<=RWX1;x+=QI(2)){afLamp(&mb,x,RWZ0-QI(1),CL(QL(3,10),QI(1),QL(4,10)));afLamp(&mb,x,RWZ1+QI(1),CL(QI(1),QL(25,100),QL(2,10)));}
  bAdd(&mb);
}
static void afBuildings(void){
  MB mb;mbInit(&mb,QI(32));
  /* the hangar: an arched shed open to the south, x -40..-16, z 130..152 */
  {const Col3 SH=CL(QL(7,10),QL(74,100),QL(72,100));const q32 cx=QI(-28),hw=QI(12),hh=QI(9),z0=QI(130),z1=QI(152);
    for(int i=0;i<14;i++){const q32 a0=QM(QD(QI(i),QI(14)),M_PI),a1=QM(QD(QI(i+1),QI(14)),M_PI),x0=cx+QM(qcos(a0),hw),y0=AFY+QM(qsin(a0),hh),x1=cx+QM(qcos(a1),hw),y1=AFY+QM(qsin(a1),hh);
      const Col3 c=i&1?SH:CL(QM(SH.r,QL(92,100)),QM(SH.g,QL(92,100)),QM(SH.b,QL(92,100)));
      mbQuadN(&mb,V(x0,y0,z0),V(x1,y1,z0),V(x1,y1,z1),V(x0,y0,z1),TX_CONC,c,V(QM(qcos((a0+a1)/2),hh),QM(qsin((a0+a1)/2),hw),0),1);
      mbTri(&mb,V(cx,AFY,z1),V(x0,y0,z1),V(x1,y1,z1),TX_CONC,SH,7,1,&(V3){{0,0,QI(1)}},NULL);
      if(y0>AFY+QL(68,10)||y1>AFY+QL(68,10)){const q32 ya=maxd(y0,AFY+QL(68,10)),yb=maxd(y1,AFY+QL(68,10));mbQuadN(&mb,V(x0,AFY+QL(68,10),z0),V(x1,AFY+QL(68,10),z0),V(x1,yb,z0),V(x0,ya,z0),TX_CONC,SH,V(0,0,QI(-1)),1);}}
    /* inside: tool chests, a ladder, crates */
    mbBox(&mb,QI(-39),AFY,QI(145),QL(-378,10),AFY+QL(11,10),QI(147),TX_FLAT,CL(QL(82,100),QL(14,100),QL(12,100)),NULL);
    mbBox(&mb,QI(-39),AFY,QL(1475,10),QL(-378,10),AFY+QL(11,10),QL(1495,10),TX_FLAT,CL(QL(82,100),QL(14,100),QL(12,100)),NULL);
    mbBox(&mb,QI(-20),AFY,QI(146),QI(-18),AFY+QL(15,10),QI(148),TX_CRATE,CL(QI(1),QI(1),QI(1)),NULL);mbBox(&mb,QL(-195,10),AFY+QL(15,10),QL(1465,10),QL(-185,10),AFY+QL(25,10),QL(1475,10),TX_CRATE,CL(QI(1),QI(1),QI(1)),NULL);
    for(int k=0;k<2;k++)mbBox(&mb,QI(-24)+QM(QI(k),QL(6,10)),AFY,QI(144),QI(-24)+QM(QI(k),QL(6,10))+QL(6,100),AFY+QL(35,10),QL(14406,100),TX_FLAT,CL(QL(9,10),QL(8,10),QL(2,10)),NULL);
    for(int k=0;k<6;k++)mbBox(&mb,QI(-24),AFY+QL(3,10)+QM(QI(k),QL(55,100)),QI(144),QL(-234,10),AFY+QL(35,100)+QM(QI(k),QL(55,100)),QL(14406,100),TX_FLAT,CL(QL(9,10),QL(8,10),QL(2,10)),NULL);}
  bAdd(&mb);mbInit(&mb,QI(32));
  /* control tower */
  {const q32 x=QI(-24),z=QI(56);const Col3 W=CL(QL(95,100),QL(94,100),QL(92,100));
    mbBox(&mb,x-QL(22,10),AFY,z-QL(22,10),x+QL(22,10),AFY+QI(9),z+QL(22,10),TX_PLASTER,W,NULL);
    mbBox(&mb,x+QL(221,100),AFY,z-QL(6,10),x+QL(225,100),AFY+QL(22,10),z+QL(6,10),TX_FLAT,CL(QL(25,100),QL(3,10),QL(35,100)),NULL);
    mbBox(&mb,x-QI(3),AFY+QI(9),z-QI(3),x+QI(3),AFY+QI(12),z+QI(3),TX_FLAT,CL(QL(22,100),QL(34,100),QL(4,10)),NULL);
    for(int i=0;i<4;i++){const q32 px=x+((i&1)?QL(29,10):-QL(29,10)),pz=z+((i&2)?QL(29,10):-QL(29,10));mbBox(&mb,px-QL(12,100),AFY+QI(9),pz-QL(12,100),px+QL(12,100),AFY+QI(12),pz+QL(12,100),TX_FLAT,W,NULL);}
    mbBox(&mb,x-QL(34,10),AFY+QI(12),z-QL(34,10),x+QL(34,10),AFY+QL(126,10),z+QL(34,10),TX_PLASTER,W,NULL);
    mbBox(&mb,x-QL(5,100),AFY+QL(126,10),z-QL(5,100),x+QL(5,100),AFY+QI(16),z+QL(5,100),TX_FLAT,CL(QL(6,10),QL(6,10),QL(6,10)),NULL);}
  /* fuel truck */
  {const q32 x=QI(-20),z=QI(78);const Col3 OL=CL(QL(42,100),QL(48,100),QL(3,10));
    mbBox(&mb,x-QL(12,10),AFY+QL(5,10),QI(80),x+QL(12,10),AFY+QL(25,10),QL(818,10),TX_FLAT,OL,NULL);
    mbBox(&mb,x-QL(12,10),AFY+QL(3,10),z-QL(3,10),x+QL(12,10),AFY+QL(7,10),QI(80),TX_FLAT,CL(QL(25,100),QL(25,100),QL(25,100)),NULL);
    const int st=mb.n;mbCyl(&mb,0,0,-QL(28,10),QL(1,10),QI(1),QI(1),12,TX_FLAT,CL(QL(9,10),QL(9,10),QL(88,100)),1);mbXf(&mb,st,mC(2,mT(x,AFY+QL(17,10),z),mRX(M_PI/2)));
    for(int k=0;k<3;k++){const int s2=mb.n;mbCyl(&mb,0,0,-QL(13,10),QL(13,10),QL(45,100),QL(45,100),8,TX_FLAT,CL(QL(1,10),QL(1,10),QL(1,10)),1);mbXf(&mb,s2,mC(2,mT(x,AFY+QL(45,100),z-QL(16,10)+QM(QI(k),QL(17,10))),mRZ(M_PI/2)));}}
  /* windsock mast and apron floodlights */
  mbCyl(&mb,QI(-52),QI(36),AFY,AFY+QI(6),QL(7,100),QL(5,100),6,TX_FLAT,CL(QL(85,100),QL(85,100),QL(85,100)),1);
  for(int i=0;i<3;i++){const q32 x=QI(-13),z=QI(74)+QM(QI(i),QI(26));mbCyl(&mb,x,z,AFY,AFY+QI(10),QL(12,100),QL(8,100),6,TX_FLAT,CL(QL(55,100),QL(55,100),QL(55,100)),1);
    mbBox(&mb,x-QL(6,10),AFY+QI(10),z-QL(3,10),x+QL(2,10),AFY+QL(105,10),z+QL(3,10),TX_FLAT,CL(QL(95,100),QL(95,100),QL(85,100)),NULL);}
  bAdd(&mb);
}
static void afPark(void){
  jetDead=0;jetGnd=1;jetGear=1;jGearA=QI(1);jThr=0;jAB=0;jBurn=0;jSpd=0;jGp=0;jHd=-M_PI/2;jAirT=0;jetUp=0;
  jP[0]=JPX;jP[1]=AFY+JGH;jP[2]=JPZ;jF[0]=QI(-1);jF[1]=jF[2]=0;jU[0]=jU[2]=0;jU[1]=QI(1);jOrtho();jV[0]=jV[1]=jV[2]=0;memcpy(jPV,jV,sizeof jV);
}
static void afBuild(void){
  if(afBuilt)return;afBuilt=1;afBuilding=1;
  const uint32_t saved=rngState;rngSeed(20261217);
  jMeshes();afSteppe();afGrass();afPaving();afBuildings();afPark();
  afBuilding=0;rngState=saved;
}

/* ---- flying ---- */
static void jGroundAtt(void){const q32 cp=qcos(jGp),sp=qsin(jGp),sh=qsin(jHd),ch=qcos(jHd);
  jF[0]=QM(sh,cp);jF[1]=sp;jF[2]=QM(ch,cp);jU[0]=-QM(sh,sp);jU[1]=cp;jU[2]=-QM(ch,sp);jOrtho();}
static void jStopSound(void){for(int i=0;i<2;i++)if(jVo[i]>=0){stopVoice(jVo[i]);jVo[i]=-1;}}
static void jSound(q32 dt){
  if(!auLive()||muted||jetDead){jStopSound();return;}
  for(int i=0;i<2;i++)if(jVo[i]<0)jVo[i]=makeVoice(i?DT_FPV:DT_HEAVY);
  const q32 sp=jBurn,ab=jAB,ext=jetView<2?QI(1):QL(6,10);
  pthread_mutex_lock(&AU.mu);
  DVoice*v=dvOf(jVo[0]);if(v){v->ft=QI(34)+QM(sp,QI(40))+QM(ab,QI(22));v->lft=QI(240)+QM(sp,QI(900))+QM(ab,QI(1400));v->gt=QM(QL(9,100)+QM(sp,QL(12,100))+QM(ab,QL(1,10)),ext);v->pant=0;}
  v=dvOf(jVo[1]);if(v){v->ft=QI(480)+QM(sp,QI(1100));v->lft=QI(1600)+QM(sp,QI(2600));v->gt=QM(QL(15,1000)+QM(sp,QL(3,100)),ext);v->pant=0;}
  pthread_mutex_unlock(&AU.mu);
  jRoarT-=dt;if(jRoarT<=0){jRoarT=QL(2,10);const q32 wind=clampd(QD(jSpd,QI(250)),0,QI(1));
    sndNoise(0,QL(45,100),FT_LP,QI(380)+QM(sp,QI(1300))+QM(ab,QI(1700)),QL(7,10),QM(QL(4,100)+QM(sp,QL(9,100))+QM(ab,QL(16,100)),ext),0,0);
    if(!jetGnd)sndNoise(0,QL(45,100),FT_BP,QI(900)+QM(wind,QI(2400)),QL(5,10),QM(QM(wind,QL(1,10)),ext),0,0);}
}
static void jetEnter(void){
  if(jetOn||jetDead)return;
  jetOn=1;jetTP=thirdPerson;thirdPerson=0;jetView=0;ruleOut=0;jSx=jSy=0;jMy=PL.yaw;PL.pitch=0;jCyw=jHead();jCpt=0;jRoarT=0;
  score+=QI(10);sndNoise(0,QL(6,10),FT_HP,QI(2500),QL(7,10),QL(1,10),0,0);sndTone(QL(2,10),QL(14,10),OSC_SAW,QI(90),QI(420),QL(5,100),0,1);
  toast("YOU CLIMB INTO THE F-22 RAPTOR",0xff9fd8ff,QL(25,10));
  toast("W/S throttle \xc2\xb7 SHIFT afterburner \xc2\xb7 MOUSE or ARROWS pitch and roll \xc2\xb7 A/D roll \xc2\xb7 Q/E rudder",0xffe8e4d2,QL(6,1));
  toast("SPACE brakes \xc2\xb7 V camera \xc2\xb7 CLICK flares \xc2\xb7 F climb out once stopped",0xffe8e4d2,QL(6,1));
}
static void jetLeave(void){
  if(!jetOn)return;
  jetOn=0;thirdPerson=jetTP;setFar(QI(82),QI(26));stLod=0;jStopSound();
  q32 x=jP[0]-QM(jR[0],QI(4))+QM(jF[0],QI(3)),z=jP[2]-QM(jR[2],QI(4))+QM(jF[2],QI(3));
  if(jetDead){x=JPX+QI(3);z=JPZ-QI(8);}
  PL.x=clampd(x,AFX0+QI(13),QI(WORLD-2));PL.z=clampd(z,QI(4),QI(WORLD-4));PL.y=groundAt(PL.x,PL.z,QHUGE);PL.vx=PL.vy=PL.vz=0;PL.grounded=1;PL.crouch=0;
  PL.yaw=qatan2(jP[0]-PL.x,jP[2]-PL.z);PL.pitch=0;PL.ecam=PL.y+QL(162,100);
}
static void jetCrash(int sea){
  jetDead=1;jDeadT=0;jThr=jAB=jBurn=0;jStopSound();
  const q32 x=jP[0],y=jP[1],z=jP[2],sp=hyp3(jV[0],jV[1],jV[2]);
  if(sea){for(int i=0;i<40;i++){const q32 a=rnd(0,TAU),r=rnd(QI(2),QI(9));
      addPart((Part){.k=0,.x=x+QM(qsin(a),rnd(0,QI(3))),.y=QL(2,10),.z=z+QM(qcos(a),rnd(0,QI(3))),.vx=QM(qsin(a),r)+QM(jV[0],QL(15,100)),.vy=rnd(QI(6),QI(18)),.vz=QM(qcos(a),r)+QM(jV[2],QL(15,100)),.life=rnd(QL(8,10),QL(18,10)),.max=QL(18,10),.size=rnd(QL(15,100),QL(4,10)),.rot=rnd(0,TAU),.rv=rnd(QI(-6),QI(6)),.col={QI(4),QI(4),QI(5)},.hasCol=1});}
    sndNoise(0,QL(18,10),FT_LP,QI(900),QL(6,10),QL(5,10),0,QI(200));}
  else{addPart((Part){.k=2,.x=x,.y=y,.z=z,.vy=QI(2),.life=QL(16,10),.max=QL(16,10),.size=QI(7),.rot=rnd(0,TAU),.rv=rnd(QI(-1),QI(1))});
    for(int i=0;i<36;i++){const q32 a=rnd(0,TAU),r=rnd(QI(3),QI(14));addPart((Part){.k=0,.x=x,.y=y+QL(5,10),.z=z,.vx=QM(qsin(a),r)+QM(jV[0],QL(3,10)),.vy=rnd(QI(4),QI(16)),.vz=QM(qcos(a),r)+QM(jV[2],QL(3,10)),.life=rnd(QL(15,10),QI(3)),.max=QI(3),.size=rnd(QL(2,10),QL(7,10)),.rot=rnd(0,TAU),.rv=rnd(QI(-8),QI(8)),.col={QL(5,10),QL(52,100),QL(55,100)},.hasCol=1});}
    for(int i=0;i<16;i++)addPart((Part){.k=1,.x=x+rnd(QI(-4),QI(4)),.y=y+rnd(QI(1),QI(4)),.z=z+rnd(QI(-4),QI(4)),.vx=rnd(-QL(6,10),QL(6,10)),.vy=rnd(QI(1),QI(3)),.vz=rnd(-QL(6,10),QL(6,10)),.life=rnd(QI(4),QI(8)),.max=QI(8),.size=rnd(QI(2),QI(4)),.rot=rnd(0,TAU),.rv=rnd(-QL(3,10),QL(3,10)),.grow=rnd(QL(5,10),QL(9,10))});
    for(int i=0;i<20;i++)addPart((Part){.k=3,.x=x,.y=y+QI(1),.z=z,.vx=rnd(QI(-14),QI(14)),.vy=rnd(QI(3),QI(16)),.vz=rnd(QI(-14),QI(14)),.life=rnd(QL(5,10),QL(12,10)),.max=QL(12,10),.size=QL(15,100)});
    addPart((Part){.k=5,.x=x,.y=y,.z=z,.life=QL(5,10),.max=QL(5,10),.size=QI(9)});}
  sndExplosion(hyp3(CX-x,CY-y,CZ-z),0,QI(2));shake=QL(14,10);flashT=QL(5,10);
  toast(sea?"SPLASHDOWN. THE RAPTOR SINKS.":sp>QI(60)?"THE RAPTOR IS DOWN":"YOU BENT THE RAPTOR",0xffff8a5c,QI(3));
  toast("THE GROUND CREW WILL BUILD ANOTHER ONE",0xffe8e4d2,QI(3));
}
static void jetFlares(void){
  if(jFlCd>0)return;jFlCd=QL(5,10);
  for(int i=0;i<8;i++){const q32 sd=(i&1)?QI(1):QI(-1),r=rnd(QI(6),QI(14));
    addPart((Part){.k=3,.x=jP[0]-QM(jF[0],QI(5))-QM(jU[0],QL(5,10)),.y=jP[1]-QM(jF[1],QI(5))-QM(jU[1],QL(5,10)),.z=jP[2]-QM(jF[2],QI(5))-QM(jU[2],QL(5,10)),
      .vx=QM(jV[0],QL(55,100))+QM(QM(jR[0],sd),r)+rnd(QI(-2),QI(2)),.vy=QM(jV[1],QL(55,100))+QM(QM(jR[1],sd),r)+rnd(QI(-1),QI(5)),.vz=QM(jV[2],QL(55,100))+QM(QM(jR[2],sd),r)+rnd(QI(-2),QI(2)),
      .life=rnd(QL(16,10),QL(26,10)),.max=QL(26,10),.size=QL(3,10)});}
  sndNoise(0,QL(25,100),FT_HP,QI(1800),QL(7,10),QL(14,100),0,0);
}
static void jetFly(q32 dt){
  const q32 g=QL(98,10);
  /* the mouse moves a stick that springs back; keys add to it */
  const q32 mdx=wrapA(PL.yaw-jMy),mdy=PL.pitch;PL.pitch=0;
  if(thirdPerson){thirdPerson=0;jetView=(jetView+1)%3;toast(jetView==0?"CHASE CAMERA":jetView==1?"FAR CHASE CAMERA":"COCKPIT",0xff9fd8ff,QI(1));}
  jSx=clampd(jSx+QM(mdx,QI(4)),QI(-1),QI(1));jSy=clampd(jSy+QM(mdy,QI(4)),QI(-1),QI(1));
  const q32 dec=mind(QI(1),dt*3);jSx-=QM(jSx,dec);jSy-=QM(jSy,dec);
  const q32 kr=QI((K[KC_D]||K[KC_RIGHT])?1:0)-QI((K[KC_A]||K[KC_LEFT])?1:0),kp=QI(K[KC_UP]?1:0)-QI(K[KC_DOWN]?1:0),ky=QI(K[KC_E]?1:0)-QI(K[KC_Q]?1:0);
  const q32 roll=clampd(jSx+kr,QI(-1),QI(1)),pit=clampd(jSy+kp,QI(-1),QI(1));
  const int ab=K[KC_LSHIFT]||K[KC_RSHIFT],brake=K[KC_SPACE];
  if(K[KC_W]||ab)jThr=mind(QI(1),jThr+QM(dt,QL(7,10)));if(K[KC_S])jThr=maxd(0,jThr-QM(dt,QL(7,10)));
  jAB=clampd(jAB+(ab&&jThr>QL(9,10)?dt*3:-dt*3),0,QI(1));jBurn+=QM(jThr-jBurn,mind(QI(1),QM(dt,QL(9,10))));
  const q32 alt=jP[1],thin=clampd(QD(QI(1300)-alt,QI(500)),0,QI(1));
  const q32 thrust=QM(QM(jBurn,QI(12))+QM(jAB,QI(11)),thin);
  int sea=0;
  if(jetGnd){
    const q32 gnd=jGround(jP[0],jP[2],&sea),onRw=jP[0]>RWX0-QI(1)&&jP[0]<RWX1+QI(1)&&jP[2]>RWZ0&&jP[2]<RWZ1,paved=onRw||(jP[0]>QI(-58)&&jP[0]<QI(-14)&&jP[2]>QI(72)&&jP[2]<QI(152));
    const q32 st=clampd(roll+ky,QI(-1),QI(1)),rate=lerp(QL(8,10),QL(1,10),clampd(QD(jSpd,QI(70)),0,QI(1)));
    jHd=wrapA(jHd+QM(QM(QM(st,rate),dt),clampd(QD(jSpd,QI(3)),0,QI(1))));
    const q32 fr=(paved?QL(4,10):QL(18,10))+QM(QM(jSpd,jSpd),QL(3,10000))+(brake?QI(20):0);
    jSpd=maxd(0,jSpd+QM(thrust-fr,dt));if(jSpd<QL(5,100)&&thrust<QL(5,10))jSpd=0;
    if(jSpd>QI(42)&&pit>QL(15,100))jGp=mind(QL(24,100),jGp+QM(QM(pit,QL(45,100)),dt));else jGp=maxd(0,jGp-QM(dt,QL(3,10)));
    jGroundAtt();
    jP[0]+=QM(QM(qsin(jHd),jSpd),dt);jP[2]+=QM(QM(qcos(jHd),jSpd),dt);
    const q32 g2=jGround(jP[0],jP[2],&sea);
    for(int k=0;k<3;k++)jV[k]=QM(jF[k],jSpd);jV[1]=0;
    if(sea||g2-gnd>QL(6,10)){jetCrash(sea);return;}
    if(jGp>QL(8,100)&&jSpd>QI(50)){jetGnd=0;for(int k=0;k<3;k++)jV[k]=QM(jF[k],jSpd);jAirT=0;
      if(!jetUp){jetUp=1;score+=QI(100);toast("WHEELS UP \xc2\xb7 +100",0xff7dff8a,QL(24,10));}}
    else jP[1]=g2+JGH;
    jAGL=0;jetGear=1;
  }else{
    q32 spd=hyp3(jV[0],jV[1],jV[2]);const q32 L=clampd(QD(spd-QI(26),QI(30)),0,QI(1)),auth=clampd(QD(spd,QI(75)),QL(2,10),QI(1));
    jRot(jF,jU,QM(QM(pit,QL(15,10)),QM(auth,dt)));
    jRot(jU,jR,QM(QM(roll,QL(34,10)),QM(auth,dt)));
    jRot(jF,jR,QM(QM(ky,QL(35,100)),QM(auth,dt)));
    {const q32 an=QM(QM(-QD(QM(g,jR[1]),maxd(spd,QI(35))),L),dt);jTurnW(jF,an);jTurnW(jU,an);jTurnW(jR,an);}
    if(spd>QI(1)&&L<QI(1)){const q32 k=QM(QI(1)-L,mind(QI(1),QM(dt,QL(15,10))));for(int i=0;i<3;i++)jF[i]+=QM(QD(jV[i],spd)-jF[i],k);}
    /* the airspace: past JFAR from the map centre the jet turns for home */
    {const q32 dx=QI(96)-jP[0],dz=QI(96)-jP[2];if(hyp2(dx,dz)>JFAR){const q32 e=wrapA(qatan2(dx,dz)-jHead()),an=clampd(e,-QM(dt,QL(6,10)),QM(dt,QL(6,10)));jTurnW(jF,an);jTurnW(jU,an);jTurnW(jR,an);
        if(!jetOut){jetOut=1;toast("EDGE OF THE AIRSPACE \xc2\xb7 TURNING BACK",0xffffd27a,QI(2));}}else if(hyp2(dx,dz)<JFAR-QI(100))jetOut=0;}
    jOrtho();
    q32 vh[3];for(int k=0;k<3;k++)vh[k]=spd>QL(1,10)?QD(jV[k],spd):jF[k];
    const q32 drag=QM(QM(spd,spd),QL(3,10000)+(brake?QL(9,10000):0)+(jGearA>QL(5,10)?QL(15,100000):0));
    for(int k=0;k<3;k++)jV[k]+=QM(QM(jF[k],thrust)-QM(vh[k],drag)+QM(jU[k],QM(g,L)),dt);
    jV[1]-=QM(g,dt);
    spd=hyp3(jV[0],jV[1],jV[2]);{const q32 a=QM(L,mind(QI(1),dt*8));for(int k=0;k<3;k++)jV[k]+=QM(QM(jF[k],spd)-jV[k],a);}
    for(int k=0;k<3;k++)jP[k]+=QM(jV[k],dt);
    jSpd=hyp3(jV[0],jV[1],jV[2]);jAirT+=dt;
    const q32 gy=jGround(jP[0],jP[2],&sea);jAGL=jP[1]-JGH-gy;
    jetGear=jAGL<QI(35)&&jSpd<QI(120)?1:jAGL>QI(15)?0:jetGear;
    if(jP[1]-(jGearA>QL(5,10)?JGH:QL(9,10))<gy){
      const q32 sink=-jV[1],fl=qabs(jGround(jP[0]+QI(3),jP[2],&sea)-jGround(jP[0]-QI(3),jP[2],&sea))+qabs(jGround(jP[0],jP[2]+QI(3),&sea)-jGround(jP[0],jP[2]-QI(3),&sea));
      if(!sea&&jGearA>QL(9,10)&&sink<QI(8)&&qabs(jR[1])<QL(3,10)&&jF[1]>-QL(12,100)&&jF[1]<QL(4,10)&&fl<QL(12,10)){
        jetGnd=1;jHd=jHead();jGp=maxd(0,qasin(clampd(jF[1],0,QL(9,10))));jSpd=hyp2(jV[0],jV[2]);jP[1]=gy+JGH;jV[1]=0;
        sndNoise(0,QL(3,10),FT_LP,QI(260),QL(7,10),QL(3,10),0,0);sndNoise(QL(5,100),QL(4,10),FT_BP,QI(1400),QL(6,10),QL(8,100),0,QI(700));
        if(jAirT>QI(5)){const int soft=sink<QI(3);score+=QI(soft?60:30);toast(soft?"BUTTER. A GREASER OF A LANDING \xc2\xb7 +60":"FIRM BUT FAIR. YOU ARE DOWN \xc2\xb7 +30",0xff7dff8a,QL(25,10));}}
      else{jetCrash(sea);return;}}
  }
  jGearA=clampd(jGearA+(jetGear?dt:-dt)/2,0,QI(1));
  /* G meter from the change of velocity */
  {q32 a[3];for(int k=0;k<3;k++)a[k]=QD(jV[k]-jPV[k],maxd(dt,QL(1,1000)));a[1]+=g;const q32 gl=QD(jDot(a,jU),g);jG+=QM(clampd(gl,QI(-4),QI(10))-jG,mind(QI(1),dt*4));memcpy(jPV,jV,sizeof jV);}
  /* camera: chase behind, or the cockpit */
  {const q32 hd=jHead(),hp=qasin(clampd(jF[1],-QL(99,100),QL(99,100)));
    jCyw+=QM(wrapA(hd-jCyw),mind(QI(1),dt*4));jCpt+=QM(clampd(QM(hp,QL(8,10)),-QI(1),QI(1))-jCpt,mind(QI(1),dt*3));
    if(jetView==2){for(int k=0;k<3;k++)jCam[k]=jP[k]+QM(jF[k],QL(52,10))+QM(jU[k],QL(95,100));jCam[3]=hd;jCam[4]=hp;}
    else{const q32 dd=jetView?QI(34):QI(19),up=jetView?QI(7):QL(45,10),cp=qcos(jCpt);
      jCam[0]=jP[0]-QM(QM(qsin(jCyw),cp),dd);jCam[2]=jP[2]-QM(QM(qcos(jCyw),cp),dd);jCam[1]=jP[1]-QM(qsin(jCpt),dd)+up;
      int s2;const q32 gc=jGround(jCam[0],jCam[2],&s2)+QI(1);if(jCam[1]<gc)jCam[1]=gc;
      jCam[3]=jCyw;jCam[4]=jCpt-qatan(QD(up,dd))/2;}}
  jHd=jHead();PL.yaw=jMy=jHd;
  {const q32 far=clampd(QI(560)+QM(maxd(0,jAGL),QL(15,10)),QI(560),QI(1400));setFar(far,far/3);stLod=QD(QI(W),QI(2));}
}
/* ---- per-frame, from updatePeace ---- */
static int afHold(void){return jetOn;}
static void afUpdate(q32 dt){
  if(!afBuilt)return;
  afT+=dt;jFlCd=maxd(0,jFlCd-dt);
  if(!afSeen&&PL.x<-QI(6)){afSeen=1;score+=QI(100);toast("RAPTOR FIELD \xc2\xb7 +100",0xff9fd8ff,QL(24,10));toast("AN F-22 RAPTOR WAITS ON THE APRON",0xffe8e4d2,QI(3));}
  if(jetOn){
    if(jetDead){jDeadT+=dt;if(jDeadT>QI(3)){jetLeave();afPark();toast("A NEW RAPTOR IS READY ON THE APRON",0xff9fd8ff,QI(3));}}
    else{jetFly(dt);if(!jetDead)jSound(dt);}
    chGateCD=trGateCD=QI(1);ruleOut=0;
    if(jetOn&&!jetDead){PL.x=jP[0];PL.z=jP[2];PL.y=jP[1]-JGH;}
    PL.vx=PL.vy=PL.vz=0;PL.grounded=1;PL.hp=QI(100);PL.crouch=0;
    return;
  }
  /* walking: keep out of the hangar walls, the tower, the truck and the parked jet */
  if(PL.x<QI(1)){for(int i=0;i<=NAFB;i++){q32 x0,z0,x1,z1;
      if(i<NAFB){x0=AFB[i].x0;z0=AFB[i].z0;x1=AFB[i].x1;z1=AFB[i].z1;}else if(!jetDead){x0=jP[0]-QI(9);x1=jP[0]+QI(9);z0=jP[2]-QL(13,10);z1=jP[2]+QL(13,10);if(PL.y>jP[1]+QI(1))continue;}else continue;
      x0-=PR;z0-=PR;x1+=PR;z1+=PR;if(PL.x>x0&&PL.x<x1&&PL.z>z0&&PL.z<z1){const q32 a=PL.x-x0,b2=x1-PL.x,c=PL.z-z0,d=z1-PL.z,m=mind(mind(a,b2),mind(c,d));
        if(m==a)PL.x=x0;else if(m==b2)PL.x=x1;else if(m==c)PL.z=z0;else PL.z=z1;}}}
}
static int afTarget(void){
  afNear=0;
  if(!afBuilt)return 0;
  if(jetOn){if(!jetDead&&jetGnd&&jSpd<QI(3))snprintf(pPrompt,sizeof pPrompt,"*F* climb out");else pPrompt[0]=0;return 1;}
  if(jetDead||PL.x>QI(1))return 0;
  const q32 dx=jP[0]-PL.x,dz=jP[2]-PL.z;if(hyp2(dx,dz)>QI(10))return 0;
  afNear=1;snprintf(pPrompt,sizeof pPrompt,"*F* climb into the F-22 Raptor");return 1;
}
static int afUse(void){
  if(jetOn){if(jetDead)return 1;if(jetGnd&&jSpd<QI(3))jetLeave();else jetFlares();return 1;}
  if(afNear){jetEnter();return 1;}
  return 0;
}
static int afBusy(void){if(jetOn)toast("LAND THE RAPTOR AND CLIMB OUT FIRST",0xffffd27a,QI(2));return jetOn;}
static void afReset(void){if(jetOn){jStopSound();jetOn=0;thirdPerson=jetTP;setFar(QI(82),QI(26));}stLod=0;if(afBuilt)afPark();afSeen=0;}
static void afCamera(q32*cx,q32*cy,q32*cz,q32*yaw,q32*pit){if(!jetOn||gstate==GS_MENU)return;*cx=jCam[0];*cy=jCam[1];*cz=jCam[2];*yaw=jCam[3];*pit=jCam[4];}
/* ---- drawing, from drawPeace ---- */
static void afDraw(void){
  if(!afBuilt)return;
  /* windsock: the wind comes from the west, so it streams east, fluttering */
  if(hyp2(QI(-52)-CX,QI(36)-CZ)<QI(160)){const q32 fl=QM(qsin(QM(afT,QI(7))),QL(12,100))+QM(qsin(QM(afT,QL(31,10))),QL(8,100));setWire(QI(255),QI(150),QI(60));
    drawMeshO(&M_SOCK,mC(3,mT(QI(-52),AFY+QL(58,10),QI(36)),mRY(M_PI/2+fl),mRX(QL(18,100)+QM(qsin(QM(afT,QI(5))),QL(6,100)))),DO(.two=1));}
  /* radar on the tower */
  if(hyp2(QI(-24)-CX,QI(56)-CZ)<QI(200)){static const q32 RC[3]={QL(85,100),QL(85,100),QL(85,100)};setWire(QI(200),QI(255),QI(200));
    part3(mC(2,mT(QI(-24),AFY+QL(15,10)+QI(12)+QL(6,10),QI(56)),mRY(QM(afT,QL(15,10)))),0,0,0,QL(24,10),QL(5,10),QL(15,100),TX_FLAT,RC);}
  if(jetDead||(jetOn&&jetView==2))return;
  const q32 dc=hyp3(jP[0]-CX,jP[1]-CY,jP[2]-CZ);if(dc>FAR+QI(20))return;
  const M34 M=jMat();
  setWire(QI(160),QI(220),QI(255));drawMesh(&M_F22,M);
  if(jGearA>QL(2,10)){const q32 s=jGearA;drawMesh(&M_F22G,mMul(M,mC(2,mT(0,QM(QI(1)-s,QL(16,10)),0),mS(QI(1),s,QI(1)))));}
  /* afterburner and engine glow */
  if(jAB>QL(5,100)){const q32 fl=QI(1)+QM(QL(15,100),qsin(QM(afT,QI(53))));static const q32 C1[3]={QI(1),QL(55,100),QL(25,100)};
    for(int s=-1;s<=1;s+=2){const q32 len=QM(QM(jAB,QL(62,10)),fl);
      drawMeshO(&M_JFL,mMul(M,mC(2,mT(QM(QI(s),QL(62,100)),-QL(1,100),QL(-997,100)),mS(QL(4,10),QL(3,10),len))),DO(.lit=1,.blend=2,.tint=C1));}}
  /* shadow on the ground (the raytracer casts its own) */
  if(MODE!=RTM){int sea;const q32 gy=jGround(jP[0],jP[2],&sea);if(jP[1]-gy<QI(90)){const q32 y=sea?QL(5,100):gy+QL(12,100);
      drawMeshO(&M_F22S,mRaw(jR[0],jU[0],jF[0],jP[0],0,0,0,y,jR[2],jU[2],jF[2],jP[2]),DO(.blend=1,.two=1,.lit=1));}}
}

static void togglePeace(void){
  if(gstate!=GS_PLAY||!PL.alive)return;
  if(afBusy())return;
  if(inCh){toast("THE SLIPGATE IS THE WAY HOME",0xffc8a0ff,QI(2));return;}
  peace=!peace;rtStaticsBuilt=-1;
  if(peace){
    if(!peaceBuilt){peaceBuild();peaceSettle();muBuild();pMeadows();}beachBuild();mcBuild();afBuild();sgSetup();tgSetup();
    nMunis=0;OBJ.on=0;PL.reload=0;birdT=QL(5,10);pSit=0;
    toast("PEACE. THE DRONES ARE GOING HOME.",0xff7dff8a,QI(3));toast("Visit the dachas and the animals \xc2\xb7 F use \xc2\xb7 R eat \xc2\xb7 P back to war",0xffe8e4d2,QI(4));toast("BEACH PARTY ON THE NORTH SHORE \xc2\xb7 COCONUT FUNWORLD \xc2\xb7 JET SKI RACE \xc2\xb7 THE MAGIC RIVER",0xffff6ad5,QI(4));toast("F1 STREET CIRCUIT ON THE SOUTH COAST \xc2\xb7 SOFT TYRES \xc2\xb7 THE MONACO GRAND PRIX",0xffff3b30,QI(4));toast("A MUSEUM OF OLIVER HEAVISIDE AND RICHARD D JAMES STANDS IN THE MIDDLE OF THE STEPPE",0xffffd27a,QI(4));
    if(sgPlot>=0){char b[96];snprintf(b,sizeof b,"A SLIPGATE HUMS BEHIND %s",plots[sgPlot].n);toast(b,0xffc8a0ff,QI(4));}
    if(tgPlot>=0){char b[96];snprintf(b,sizeof b,"A GREEN SLIPGATE BEHIND %s: THE TALLWOOD",plots[tgPlot].n);toast(b,0xffa8f0b0,QI(4));}
    sndTone(0,QL(5,10),OSC_SINE,QI(523),QI(523),QL(6,100),0,1);sndTone(QL(25,100),QL(5,10),OSC_SINE,QI(659),QI(659),QL(6,100),0,1);sndTone(QL(5,10),QL(9,10),OSC_SINE,QI(784),QI(784),QL(6,100),0,1);
  }else{
    if(pRide>=0){critDismount();}beachOff();mcOff();pSit=0;PL.crouch=0;spawnT=QI(6);fpvT=QI(18);nextObjective();
    toast("WAR. DRONES INBOUND.",0xffff5a3c,QI(3));sndTone(0,QL(4,10),OSC_SQUARE,QI(330),QI(220),QL(6,100),0,0);
  }
}

static void peaceReset(void){trReset();afReset();ruleOut=0;msState=0;if(inCh){inCh=0;setFar(QI(82),QI(26));}chGateCD=0;peace=0;pSit=0;pRide=-1;beachReset();mcReset();for(int i=0;i<nCrit;i++){crit[i].follow=0;crit[i].shorn=0;crit[i].cd=0;}pWater=0;pHarv=0;pGifts=0;memset(basket,0,sizeof basket);for(int i=0;i<nPlots;i++)plots[i].visited=0;
  for(int i=0;i<nGard;i++){gard[i].met=0;gard[i].want=-1;gard[i].lineT=0;}}
static void render3D(void){
  q32 cx,cy,cz,yaw,pit;
  if(gstate==GS_MENU){const q32 a=QM(menuT,QL(45,1000));cx=QI(96)+qsin(a)*46;cz=QI(96)+qcos(a)*46;cy=terrainH(cx,cz)+QI(17);yaw=qatan2(QI(96)-cx,QI(96)-cz);pit=-QL(26,100);}
  else{
    const q32 eye=lerp(QL(162,100),QI(1),PL.ch);
    PL.ecam+=QM((PL.y+eye-PL.ecam),mind(QI(1),lastDt*18));
    if(!PL.alive&&!thirdPerson){const q32 k=mind(QI(1),QM(PL.deathT,QL(14,10)));cx=PL.x;cz=PL.z;cy=lerp(PL.ecam,PL.y+QL(35,100),k);yaw=PL.yaw;pit=lerp(PL.pitch,QL(55,100),k);}
    else if(thirdPerson){
      const q32 head=PL.y+lerp(QL(16,10),QL(105,100),PL.ch),fx=QM(qsin(PL.yaw),qcos(PL.pitch)),fy=qsin(PL.pitch),fz=QM(qcos(PL.yaw),qcos(PL.pitch)),rx=qcos(PL.yaw),rz=-qsin(PL.yaw);
      const q32 dd=PL.alive?QL(36,10):QL(36,10)+PL.deathT;cx=PL.x-QM(fx,dd)+QM(rx,QL(6,10));cz=PL.z-QM(fz,dd)+QM(rz,QL(6,10));cy=head+QL(35,100)-QM(fy,dd);const q32 g=inCh?-QHUGE:surfaceH(cx,cz)+QL(4,10);if(cy<g)cy=g;yaw=PL.yaw;pit=PL.pitch;
    }else{cx=PL.x;cz=PL.z;cy=PL.ecam-QM(QM(qabs(qsin(PL.bob)),QL(5,100)),PL.bobAmt)-QM(PL.landDip,QL(3,10));yaw=PL.yaw;pit=PL.pitch;}
  }
  afCamera(&cx,&cy,&cz,&yaw,&pit);
  if(gstate!=GS_MENU&&peace&&mcIn&&!inCh)mcCam(&cx,&cy,&cz,&yaw,&pit);
  if(shake>0){yaw+=QM(QM(rnd(QI(-1),QI(1)),shake),QL(2,100));pit+=QM(QM(rnd(QI(-1),QI(1)),shake),QL(2,100));cy+=QM(QM(rnd(QI(-1),QI(1)),shake),QL(5,100));}
  setCamera(cx,cy,cz,yaw,pit);
  lcOn=0;
  if(inCh){chRender();return;}
  if(MODE==M_VECTOR){FR=FG=FB=0;}else if(LUSHY){FR=LFOG[0];FG=LFOG[1];FB=LFOG[2];}else{FR=FOGC[0];FG=FOGC[1];FB=FOGC[2];}
  triCount=0;
  if(LUSHY){
    lushInit();if(MODE==M_LUSH)lcPrepare();lcOn=MODE==M_LUSH;drawSky();memset(zb,0,sizeof(q32)*W*H);
    drawTerrainLush();drawStatics(statics,nStatics);if(peace)drawStatics(PSTv,nPST);drawStatics(LSTv,nLST);drawScenery();
    drawDynamic();drawWater();drawBlended();if(MODE==M_LUSH)lushUnderwater();
  }else{
    drawSky();memset(zb,0,sizeof(q32)*W*H);
    setWire(QI(50),QI(230),QI(90));drawTerrain();drawStatics(statics,nStatics);if(peace){setWire(QI(150),QI(255),QI(120));drawStatics(PSTv,nPST);}
    drawDynamic();drawBlended();
  }
  ruleAim();ruleDrawWorld();
  if(gstate!=GS_MENU&&!thirdPerson&&PL.alive){if(ruleOut)drawRuleVM();else if(!peace)drawViewModel();}
  if(MODE==RTM){rtResolve();lushUnderwater();}
  if(LUSHY){lushSplat();drawFlare();}
}

/* =====================================================================
 *  2D: window framebuffer, blending, text
 * ===================================================================== */
static uint32_t*fb=NULL;            /* CW x CH, what gets sent to X */
static int*upX=NULL,*upY=NULL;      /* nearest-neighbour upscale tables */
static q32 gAlpha=QI(1);             /* like ctx.globalAlpha */
static uint16_t*ovMap=NULL;         /* menu backdrop alpha (0..256) per pixel */
static uint8_t*vigMap=NULL;         /* hurt vignette ramp (0..255) per pixel */
static void buildMaps(void){
  free(ovMap);free(vigMap);ovMap=malloc(sizeof(uint16_t)*(size_t)CW*CH);vigMap=malloc((size_t)CW*CH);
  const q32 hx=QD(QI(CW),QI(2)),hy=QD(QI(CH),QI(2)),r0=CH*QL(3,10),r1=CH*QL(85,100);
  for(int y=0;y<CH;y++)for(int x=0;x<CW;x++){const size_t i=(size_t)y*CW+x;
    /* radial-gradient(ellipse at center, rgba(0,0,0,.1), rgba(0,0,0,.62)) */
    const q32 ex=QD((QI(x)+QL(5,10)-hx),hx),ey=QD((QI(y)+QL(5,10)-hy),hy),t=mind(QI(1),qsqrt((QM(ex,ex)+QM(ey,ey))/2));ovMap[i]=QT(((QL(1,10)+QM(QL(52,100),t))*256));
    /* createRadialGradient(w/2,h/2,h*.3, w/2,h/2,h*.85) */
    const q32 dx=QI(x)+QL(5,10)-hx,dy=QI(y)+QL(5,10)-hy,d=qsqrt(QM(dx,dx)+QM(dy,dy));vigMap[i]=QT((d<=r0?0:d>=r1?QI(255):QD((d-r0),(r1-r0))*255));}
}
#define RGBA(r,g,b,a) ((uint32_t)(((uint32_t)QT((QM((a),QI(255))+QL(5,10))))<<24|(uint32_t)(r)<<16|(uint32_t)(g)<<8|(uint32_t)(b)))
#define HEX(h) (0xff000000u|(uint32_t)(h))
static inline void blendPx(uint32_t*d,uint32_t c,int a){ /* a: 0..256 */
  if(a<=0)return;
  if(a>=256){*d=c&0xffffff;return;}
  const uint32_t p=*d;const int ia=256-a;
  const uint32_t rb=((((p&0xff00ff)*ia)+((c&0xff00ff)*a))>>8)&0xff00ff,g=((((p&0x00ff00)*ia)+((c&0x00ff00)*a))>>8)&0x00ff00;*d=rb|g;}
static inline int alphaOf(uint32_t c){return QT((QD(((c>>24)&255)*gAlpha*256,QI(255))+QL(5,10)));}
static void fillRect(q32 x,q32 y,q32 w,q32 h,uint32_t c){
  int x0=QT(jsround(x)),y0=QT(jsround(y)),x1=QT(jsround(x+w)),y1=QT(jsround(y+h));
  if(x0<0)x0=0;
  if(y0<0)y0=0;
  if(x1>CW)x1=CW;
  if(y1>CH)y1=CH;
  const int a=alphaOf(c);if(a<=0)return;
  for(int yy=y0;yy<y1;yy++){uint32_t*r=fb+(size_t)yy*CW;for(int xx=x0;xx<x1;xx++)blendPx(r+xx,c,a);}
}
static void strokeRect(q32 x,q32 y,q32 w,q32 h,q32 lw,uint32_t c){
  fillRect(x-lw/2,y-lw/2,w+lw,lw,c);fillRect(x-lw/2,y+h-lw/2,w+lw,lw,c);
  fillRect(x-lw/2,y+lw/2,lw,h-lw,c);fillRect(x+w-lw/2,y+lw/2,lw,h-lw,c);
}
/* simple scanline polygon fill (non-zero winding not needed: all shapes here are convex) */
static void fillPoly(const q32*pts,int n,uint32_t c){
  q32 y0=QHUGE,y1=-QHUGE;for(int i=0;i<n;i++){if(pts[i*2+1]<y0)y0=pts[i*2+1];if(pts[i*2+1]>y1)y1=pts[i*2+1];}
  int ys=QT(qceil(y0-QL(5,10))),ye=QT(qceil(y1-QL(5,10)));if(ys<0)ys=0;if(ye>CH)ye=CH;const int a=alphaOf(c);if(a<=0)return;
  for(int y=ys;y<ye;y++){const q32 yc=QI(y)+QL(5,10);q32 xs[16];int nx=0;
    for(int i=0;i<n&&nx<16;i++){const q32 ax=pts[i*2],ay=pts[i*2+1],bx=pts[((i+1)%n)*2],by=pts[((i+1)%n)*2+1];
      if((ay<=yc&&by>yc)||(by<=yc&&ay>yc))xs[nx++]=ax+QM(QD((yc-ay),(by-ay)),(bx-ax));}
    for(int i=1;i<nx;i++){q32 v=xs[i];int j=i-1;while(j>=0&&xs[j]>v){xs[j+1]=xs[j];j--;}xs[j+1]=v;}
    for(int i=0;i+1<nx;i+=2){int xa=QT(qceil(xs[i]-QL(5,10))),xb=QT(qceil(xs[i+1]-QL(5,10)));if(xa<0)xa=0;if(xb>CW)xb=CW;uint32_t*r=fb+(size_t)y*CW;for(int x=xa;x<xb;x++)blendPx(r+x,c,a);}
  }
}
static void thickLine(q32 x0,q32 y0,q32 x1,q32 y1,q32 w,uint32_t c){
  q32 dx=x1-x0,dy=y1-y0,l=hyp2(dx,dy);if(l<QL(1,1000000))return;const q32 nx=QM(QD(-dy,l),w)/2,ny=QM(QD(dx,l),w)/2;
  const q32 ex=QM(QD(dx,l),w)/2,ey=QM(QD(dy,l),w)/2; /* square caps so polyline corners close */
  const q32 p[8]={x0-ex+nx,y0-ey+ny,x1+ex+nx,y1+ey+ny,x1+ex-nx,y1+ey-ny,x0-ex-nx,y0-ey-ny};fillPoly(p,4,c);}

/* ---- the pixel font: nsachat's 8x12 bitmap font (github.com/oneman/nsachat, c/gui_font.h) ----
 * One byte per row, top bit = leftmost pixel, baseline after row 9. Printable ASCII is cut pixel for
 * pixel from the 8x12 strip; the few other characters the game prints come from the same header's
 * X11 misc-fixed fallback ("Public domain font. Share and enjoy."). It is monospaced and drawn at
 * whole-number scales only: every font pixel becomes an s x s block, so text stays crisp at any size. */
#define PF_W 8
#define PF_H 12
#define PF_BASE 10   /* rows above the baseline */
static const uint8_t PF_ASCII[95][PF_H]={
  {0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00}, /*   */
  {0x00,0x18,0x3c,0x3c,0x3c,0x18,0x18,0x00,0x18,0x18,0x00,0x00}, /* ! */
  {0x66,0x66,0x66,0x24,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00}, /* " */
  {0x00,0x6c,0x6c,0xfe,0x6c,0x6c,0x6c,0xfe,0x6c,0x6c,0x00,0x00}, /* # */
  {0x18,0x18,0x7c,0xc6,0xc0,0x7c,0x06,0xc6,0x7c,0x18,0x18,0x00}, /* $ */
  {0x00,0x00,0x00,0xc2,0xc6,0x0c,0x18,0x30,0x66,0xc6,0x00,0x00}, /* % */
  {0x00,0x38,0x6c,0x6c,0x38,0x76,0xdc,0xcc,0xcc,0x76,0x00,0x00}, /* & */
  {0x30,0x30,0x30,0x60,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00}, /* ' */
  {0x00,0x0c,0x18,0x30,0x30,0x30,0x30,0x30,0x18,0x0c,0x00,0x00}, /* ( */
  {0x00,0x30,0x18,0x0c,0x0c,0x0c,0x0c,0x0c,0x18,0x30,0x00,0x00}, /* ) */
  {0x00,0x00,0x00,0x66,0x3c,0xff,0x3c,0x66,0x00,0x00,0x00,0x00}, /* star */
  {0x00,0x00,0x00,0x18,0x18,0x7e,0x18,0x18,0x00,0x00,0x00,0x00}, /* + */
  {0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x18,0x18,0x18,0x30,0x00}, /* , */
  {0x00,0x00,0x00,0x00,0x00,0xfe,0x00,0x00,0x00,0x00,0x00,0x00}, /* - */
  {0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x18,0x18,0x00,0x00}, /* . */
  {0x00,0x02,0x06,0x0c,0x18,0x30,0x60,0xc0,0x80,0x00,0x00,0x00}, /* slash */
  {0x00,0x38,0x6c,0xc6,0xc6,0xd6,0xc6,0xc6,0x6c,0x38,0x00,0x00}, /* 0 */
  {0x00,0x18,0x38,0x78,0x18,0x18,0x18,0x18,0x18,0x7e,0x00,0x00}, /* 1 */
  {0x00,0x7c,0xc6,0x06,0x0c,0x18,0x30,0x60,0xc6,0xfe,0x00,0x00}, /* 2 */
  {0x00,0x7c,0xc6,0x06,0x06,0x3c,0x06,0x06,0xc6,0x7c,0x00,0x00}, /* 3 */
  {0x00,0x0c,0x1c,0x3c,0x6c,0xcc,0xfe,0x0c,0x0c,0x1e,0x00,0x00}, /* 4 */
  {0x00,0xfe,0xc0,0xc0,0xc0,0xfc,0x06,0x06,0xc6,0x7c,0x00,0x00}, /* 5 */
  {0x00,0x38,0x60,0xc0,0xc0,0xfc,0xc6,0xc6,0xc6,0x7c,0x00,0x00}, /* 6 */
  {0x00,0xfe,0xc6,0x06,0x0c,0x18,0x30,0x30,0x30,0x30,0x00,0x00}, /* 7 */
  {0x00,0x7c,0xc6,0xc6,0xc6,0x7c,0xc6,0xc6,0xc6,0x7c,0x00,0x00}, /* 8 */
  {0x00,0x7c,0xc6,0xc6,0xc6,0x7e,0x06,0x06,0x0c,0x78,0x00,0x00}, /* 9 */
  {0x00,0x00,0x18,0x18,0x00,0x00,0x00,0x18,0x18,0x00,0x00,0x00}, /* : */
  {0x00,0x00,0x18,0x18,0x00,0x00,0x00,0x18,0x18,0x30,0x00,0x00}, /* ; */
  {0x00,0x0c,0x18,0x30,0x60,0xc0,0x60,0x30,0x18,0x0c,0x00,0x00}, /* < */
  {0x00,0x00,0x00,0x00,0x7e,0x00,0x00,0x7e,0x00,0x00,0x00,0x00}, /* = */
  {0x00,0x60,0x30,0x18,0x0c,0x06,0x0c,0x18,0x30,0x60,0x00,0x00}, /* > */
  {0x00,0x7c,0xc6,0xc6,0x0c,0x18,0x18,0x00,0x18,0x18,0x00,0x00}, /* ? */
  {0x00,0x7c,0xc6,0xc6,0xde,0xde,0xde,0xdc,0xc0,0x7c,0x00,0x00}, /* @ */
  {0x00,0x10,0x38,0x6c,0xc6,0xc6,0xfe,0xc6,0xc6,0xc6,0x00,0x00}, /* A */
  {0x00,0xfc,0x66,0x66,0x66,0x7c,0x66,0x66,0x66,0xfc,0x00,0x00}, /* B */
  {0x00,0x3c,0x66,0xc2,0xc0,0xc0,0xc0,0xc2,0x66,0x3c,0x00,0x00}, /* C */
  {0x00,0xf8,0x6c,0x66,0x66,0x66,0x66,0x66,0x6c,0xf8,0x00,0x00}, /* D */
  {0x00,0xfe,0x66,0x62,0x68,0x78,0x68,0x62,0x66,0xfe,0x00,0x00}, /* E */
  {0x00,0xfe,0x66,0x62,0x68,0x78,0x68,0x60,0x60,0xf0,0x00,0x00}, /* F */
  {0x00,0x3c,0x66,0xc2,0xc0,0xc0,0xde,0xc6,0x66,0x3a,0x00,0x00}, /* G */
  {0x00,0xc6,0xc6,0xc6,0xc6,0xfe,0xc6,0xc6,0xc6,0xc6,0x00,0x00}, /* H */
  {0x00,0x3c,0x18,0x18,0x18,0x18,0x18,0x18,0x18,0x3c,0x00,0x00}, /* I */
  {0x00,0x1e,0x0c,0x0c,0x0c,0x0c,0x0c,0xcc,0xcc,0x78,0x00,0x00}, /* J */
  {0x00,0xe6,0x66,0x6c,0x6c,0x78,0x6c,0x6c,0x66,0xe6,0x00,0x00}, /* K */
  {0x00,0xf0,0x60,0x60,0x60,0x60,0x60,0x62,0x66,0xfe,0x00,0x00}, /* L */
  {0x00,0xc6,0xee,0xfe,0xfe,0xd6,0xc6,0xc6,0xc6,0xc6,0x00,0x00}, /* M */
  {0x00,0xc6,0xe6,0xf6,0xfe,0xde,0xce,0xc6,0xc6,0xc6,0x00,0x00}, /* N */
  {0x00,0x38,0x6c,0xc6,0xc6,0xc6,0xc6,0xc6,0x6c,0x38,0x00,0x00}, /* O */
  {0x00,0xfc,0x66,0x66,0x66,0x7c,0x60,0x60,0x60,0xf0,0x00,0x00}, /* P */
  {0x00,0x7c,0xc6,0xc6,0xc6,0xc6,0xd6,0xde,0x7c,0x0c,0x0e,0x00}, /* Q */
  {0x00,0xfc,0x66,0x66,0x66,0x7c,0x6c,0x66,0x66,0xe6,0x00,0x00}, /* R */
  {0x00,0x7c,0xc6,0xc6,0x60,0x38,0x0c,0xc6,0xc6,0x7c,0x00,0x00}, /* S */
  {0x00,0x7e,0x7e,0x5a,0x18,0x18,0x18,0x18,0x18,0x3c,0x00,0x00}, /* T */
  {0x00,0xc6,0xc6,0xc6,0xc6,0xc6,0xc6,0xc6,0xc6,0x7c,0x00,0x00}, /* U */
  {0x00,0xc6,0xc6,0xc6,0xc6,0xc6,0xc6,0x6c,0x38,0x10,0x00,0x00}, /* V */
  {0x00,0xc6,0xc6,0xc6,0xc6,0xd6,0xd6,0xfe,0x7c,0x6c,0x00,0x00}, /* W */
  {0x00,0xc6,0xc6,0x6c,0x38,0x38,0x38,0x6c,0xc6,0xc6,0x00,0x00}, /* X */
  {0x00,0x66,0x66,0x66,0x66,0x3c,0x18,0x18,0x18,0x3c,0x00,0x00}, /* Y */
  {0x00,0xfe,0xc6,0x8c,0x18,0x30,0x60,0xc2,0xc6,0xfe,0x00,0x00}, /* Z */
  {0x00,0x3c,0x30,0x30,0x30,0x30,0x30,0x30,0x30,0x3c,0x00,0x00}, /* [ */
  {0x00,0x80,0xc0,0xe0,0x70,0x38,0x1c,0x0e,0x06,0x02,0x00,0x00}, /* backslash */
  {0x00,0x3c,0x0c,0x0c,0x0c,0x0c,0x0c,0x0c,0x0c,0x3c,0x00,0x00}, /* ] */
  {0x10,0x38,0x6c,0xc6,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00}, /* ^ */
  {0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0xfe}, /* _ */
  {0x30,0x30,0x18,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00}, /* ` */
  {0x00,0x00,0x00,0x00,0x78,0x0c,0x7c,0xcc,0xcc,0x76,0x00,0x00}, /* a */
  {0x00,0xe0,0x60,0x60,0x78,0x6c,0x66,0x66,0x66,0x7c,0x00,0x00}, /* b */
  {0x00,0x00,0x00,0x00,0x7c,0xc6,0xc0,0xc0,0xc6,0x7c,0x00,0x00}, /* c */
  {0x00,0x1c,0x0c,0x0c,0x3c,0x6c,0xcc,0xcc,0xcc,0x76,0x00,0x00}, /* d */
  {0x00,0x00,0x00,0x00,0x7c,0xc6,0xfe,0xc0,0xc6,0x7c,0x00,0x00}, /* e */
  {0x00,0x38,0x6c,0x64,0x60,0xf0,0x60,0x60,0x60,0xf0,0x00,0x00}, /* f */
  {0x00,0x00,0x00,0x00,0x76,0xcc,0xcc,0xcc,0x7c,0x0c,0xcc,0x78}, /* g */
  {0x00,0xe0,0x60,0x60,0x6c,0x76,0x66,0x66,0x66,0xe6,0x00,0x00}, /* h */
  {0x00,0x18,0x18,0x00,0x38,0x18,0x18,0x18,0x18,0x3c,0x00,0x00}, /* i */
  {0x00,0x06,0x06,0x00,0x0e,0x06,0x06,0x06,0x06,0x66,0x66,0x3c}, /* j */
  {0x00,0xe0,0x60,0x60,0x66,0x6c,0x78,0x6c,0x66,0xe6,0x00,0x00}, /* k */
  {0x00,0x38,0x18,0x18,0x18,0x18,0x18,0x18,0x18,0x3c,0x00,0x00}, /* l */
  {0x00,0x00,0x00,0x00,0xec,0xfe,0xd6,0xd6,0xd6,0xc6,0x00,0x00}, /* m */
  {0x00,0x00,0x00,0x00,0xdc,0x66,0x66,0x66,0x66,0x66,0x00,0x00}, /* n */
  {0x00,0x00,0x00,0x00,0x7c,0xc6,0xc6,0xc6,0xc6,0x7c,0x00,0x00}, /* o */
  {0x00,0x00,0x00,0x00,0xdc,0x66,0x66,0x66,0x7c,0x60,0x60,0xf0}, /* p */
  {0x00,0x00,0x00,0x00,0x76,0xcc,0xcc,0xcc,0x7c,0x0c,0x0c,0x1e}, /* q */
  {0x00,0x00,0x00,0x00,0xdc,0x76,0x66,0x60,0x60,0xf0,0x00,0x00}, /* r */
  {0x00,0x00,0x00,0x00,0x7c,0xc6,0x70,0x1c,0xc6,0x7c,0x00,0x00}, /* s */
  {0x00,0x10,0x30,0x30,0xfc,0x30,0x30,0x30,0x36,0x1c,0x00,0x00}, /* t */
  {0x00,0x00,0x00,0x00,0xcc,0xcc,0xcc,0xcc,0xcc,0x76,0x00,0x00}, /* u */
  {0x00,0x00,0x00,0x00,0x66,0x66,0x66,0x66,0x3c,0x18,0x00,0x00}, /* v */
  {0x00,0x00,0x00,0x00,0xc6,0xc6,0xd6,0xd6,0xfe,0x6c,0x00,0x00}, /* w */
  {0x00,0x00,0x00,0x00,0xc6,0x6c,0x38,0x38,0x6c,0xc6,0x00,0x00}, /* x */
  {0x00,0x00,0x00,0x00,0xc6,0xc6,0xc6,0xc6,0x7e,0x06,0x0c,0xf8}, /* y */
  {0x00,0x00,0x00,0x00,0xfe,0xcc,0x18,0x30,0x66,0xfe,0x00,0x00}, /* z */
  {0x00,0x0e,0x18,0x18,0x18,0x70,0x18,0x18,0x18,0x0e,0x00,0x00}, /* { */
  {0x00,0x18,0x18,0x18,0x18,0x00,0x18,0x18,0x18,0x18,0x00,0x00}, /* | */
  {0x00,0x70,0x18,0x18,0x18,0x0e,0x18,0x18,0x18,0x70,0x00,0x00}, /* } */
  {0x00,0x76,0xdc,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00}, /* ~ */
};
static const struct{uint16_t cp;uint8_t rows[PF_H];}PF_EXTRA[]={
  {0x00b2,{0x30,0x48,0x08,0x30,0x40,0x78,0x00,0x00,0x00,0x00,0x00,0x00}},
  {0x00b5,{0x00,0x00,0x00,0x00,0x42,0x42,0x42,0x42,0x66,0x5a,0x40,0x00}},
  {0x00b7,{0x00,0x00,0x00,0x00,0x00,0x18,0x00,0x00,0x00,0x00,0x00,0x00}},
  {0x00d7,{0x00,0x00,0x00,0x42,0x24,0x18,0x18,0x24,0x42,0x00,0x00,0x00}},
  {0x2013,{0x00,0x00,0x00,0x00,0x00,0x7e,0x00,0x00,0x00,0x00,0x00,0x00}},
  {0x2014,{0x00,0x00,0x00,0x00,0x00,0xff,0x00,0x00,0x00,0x00,0x00,0x00}},
  {0x2026,{0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x54,0x00,0x00}},
  {0x25b6,{0x60,0x70,0x78,0x7c,0x7e,0x7c,0x78,0x70,0x60,0x40,0x00,0x00}},
  {0x25bc,{0x00,0x00,0xff,0xff,0x7e,0x7e,0x3c,0x3c,0x18,0x18,0x00,0x00}},
  {0xfffd,{0x00,0x7c,0xc6,0xba,0xf6,0xee,0xee,0xfe,0xee,0x7c,0x00,0x00}},
};
static const uint8_t*pfGlyph(uint32_t cp){
  if(cp==0x2212)cp='-';   /* minus sign */
  if(cp>=0x20&&cp<0x7f)return PF_ASCII[cp-0x20];
  for(size_t i=0;i<sizeof PF_EXTRA/sizeof PF_EXTRA[0];i++)if(PF_EXTRA[i].cp==cp)return PF_EXTRA[i].rows;
  return PF_EXTRA[sizeof PF_EXTRA/sizeof PF_EXTRA[0]-1].rows;   /* U+FFFD */
}
static void fontInit(void){}
static int utf8Next(const char**s,uint32_t*cp){const unsigned char*p=(const unsigned char*)*s;if(!*p)return 0;
  if(p[0]<0x80){*cp=p[0];*s+=1;}else if((p[0]&0xE0)==0xC0&&p[1]){*cp=(uint32_t)(p[0]&0x1F)<<6|(p[1]&0x3F);*s+=2;}
  else if((p[0]&0xF0)==0xE0&&p[1]&&p[2]){*cp=(uint32_t)(p[0]&0x0F)<<12|(uint32_t)(p[1]&0x3F)<<6|(p[2]&0x3F);*s+=3;}
  else{*cp='?';*s+=1;}return 1;}
static int u8len(const char*s){int n=0;uint32_t cp;while(utf8Next(&s,&cp))n++;return n;}
/* the callers still think in font sizes (px per em, as with the old outline font): pick the whole
 * scale whose 8 px advance comes closest to 0.6 em */
static int pfScale(q32 size){const int s=(int)QT(qround(size*3/40));return s<1?1:s;}
static q32 pfAdv(q32 size){return QI(PF_W*pfScale(size));}
static q32 textW(const char*s,q32 size,q32 ls){return u8len(s)*(pfAdv(size)+ls);}
static int textBold=1; /* the pixel font has one weight: kept so callers can still switch it */
static void drawText(const char*s,q32 x,q32 y,uint32_t c,q32 size,q32 ls){
  const int sc=pfScale(size),ca=alphaOf(c);if(ca<=0)return;const q32 adv=pfAdv(size)+ls;
  const int top=(int)QT(jsround(y))-PF_BASE*sc;uint32_t cp;int i=0;
  while(utf8Next(&s,&cp)){const int gx=(int)QT(jsround(x+i*adv));i++;if(cp==' ')continue;const uint8_t*g=pfGlyph(cp);
    for(int r=0;r<PF_H;r++){if(!g[r])continue;
      for(int yy=0;yy<sc;yy++){const int py=top+r*sc+yy;if(py<0||py>=CH)continue;uint32_t*row=fb+(size_t)py*CW;
        for(int b=0;b<PF_W;b++)if(g[r]&(0x80>>b))for(int xx=0;xx<sc;xx++){const int px=gx+b*sc+xx;if(px>=0&&px<CW)blendPx(row+px,c,ca);}}}}
}
enum{AL_LEFT,AL_CENTER,AL_RIGHT};
static void txt(const char*s,q32 x,q32 y,uint32_t col,q32 size,int align){
  const q32 w=textW(s,size,0);if(align==AL_CENTER)x-=w/2;else if(align==AL_RIGHT)x-=w;
  const q32 o=QI(pfScale(size));drawText(s,x+o,y+o,RGBA(0,0,0,QL(8,10)),size,0);drawText(s,x,y,col,size,0);
}

/* ---------------- HUD ---------------- */
static void bar(q32 x,q32 y,q32 w,q32 h,q32 f,uint32_t col){fillRect(x-QI(2),y-QI(2),w+QI(4),h+QI(4),RGBA(0,0,0,QL(55,100)));fillRect(x,y,QM(w,clampd(f,0,QI(1))),h,col);strokeRect(x-QL(25,10),y-QL(25,10),w+QI(5),h+QI(5),QI(1),RGBA(255,255,255,QL(35,100)));}
static void bracket(q32 x,q32 y,q32 r,uint32_t col){const q32 l=QM(r,QL(5,10)),lw=maxd(QL(15,10),2*UI);
  thickLine(x-r,y-r+l,x-r,y-r,lw,col);thickLine(x-r+lw/2,y-r,x-r+l,y-r,lw,col);thickLine(x+r-l,y-r,x+r-lw/2,y-r,lw,col);thickLine(x+r,y-r,x+r,y-r+l,lw,col);
  thickLine(x+r,y+r-l,x+r,y+r,lw,col);thickLine(x+r-lw/2,y+r,x+r-l,y+r,lw,col);thickLine(x-r+l,y+r,x-r+lw/2,y+r,lw,col);thickLine(x-r,y+r,x-r,y+r-l,lw,col);}
static void tri2(q32 x,q32 y,q32 s,q32 a,uint32_t col){const q32 c=qcos(a),sn=qsin(a),P[3][2]={{0,-s},{QM(s,QL(8,10)),QM(s,QL(7,10))},{QM(-s,QL(8,10)),QM(s,QL(7,10))}};q32 q[6];
  for(int i=0;i<3;i++){q[i*2]=x+QM(P[i][0],c)-QM(P[i][1],sn);q[i*2+1]=y+QM(P[i][0],sn)+QM(P[i][1],c);}fillPoly(q,3,col);}
static int projectPt(q32 x,q32 y,q32 z,q32*o){const q32 dx=x-CX,dy=y-CY,dz=z-CZ,px=QM(dx,M00)+QM(dz,M02),py=QM(dx,M10)+QM(dy,M11)+QM(dz,M12),pz=QM(dx,M20)+QM(dy,M21)+QM(dz,M22);
  if(pz<QL(3,10))return 0;
  o[0]=HW+QD(QM(px,FOC),pz);o[1]=HH-QD(QM(py,FOC),pz);o[2]=pz;return 1;}
/* a world label or speech bubble whose anchor sits behind something solid (a wall, a hill) is hidden:
   all three depth samples round the anchor must be nearer than the anchor by more than a metre and a half */
static int ptHidden(const q32*pp){
  const int ix=QT(qfloor(pp[0])),iy=QT(qfloor(pp[1]));if(iy<0||iy>=H||ix<2||ix>=W-2)return 0;
  const q32 iz=QD(QI(1),maxd(QL(3,10),pp[2]-QL(15,10)));
  for(int k=-2;k<=2;k+=2)if(zb[iy*W+ix+k]<=iz)return 0;
  return 1;}
/* HUD */
static void chHUD(q32 c0,q32 y0,q32 cw,q32 span){
  if(chWorld){trHUD(c0,y0,cw,span);return;}
  const q32 s=UI,w=QI(CW),h=QI(CH);char b[200];
  {const q32 an=wrapA(qatan2(0-PL.x,KGZ-PL.z)-PL.yaw),x=c0+QM(clampd(QD(an,(span/2)),QI(-1),QI(1)),cw)/2;tri2(x,y0-18*s,7*s,M_PI,HEX(0xc8a0ff));
    snprintf(b,sizeof b,"\xe2\x96\xb6 SLIPGATE HOME  %dm",(int)QT(jsround(hyp2(PL.x,PL.z-KGZ))));txt(b,c0,y0+44*s,HEX(0xc8a0ff),14*s,AL_CENTER);}
  txt("CHATEAU DE CHAMBORD",16*s,30*s,HEX(0xffd78a),20*s,AL_LEFT);
  txt(chWhere,16*s,52*s,HEX(0xf2efe4),14*s,AL_LEFT);
  snprintf(b,sizeof b,"SCORE %d \xc2\xb7 PLACES %d",(int)QT(qfloor(score)),chSeen);txt(b,16*s,72*s,HEX(0xb9b39a),12*s,AL_LEFT);
  bar(16*s,h-38*s,220*s,8*s,PL.stam/100,HEX(0xffd400));
  if(chT<QL(55,10)){const q32 a=clampd(mind(QD(chT,QL(8,10)),QD((QL(55,10)-chT),QL(12,10))),0,QI(1));gAlpha=a;
    txt("CHATEAU DE CHAMBORD",w/2,QM(h,QL(3,10)),HEX(0xffd78a),44*s,AL_CENTER);txt("1519 \xc2\xb7 enchanted \xc2\xb7 walk anywhere, F to use things, the slipgate behind you goes home",w/2,QM(h,QL(3,10))+30*s,HEX(0xe8e4d2),15*s,AL_CENTER);gAlpha=QI(1);}
  if(chFlash>QL(1,100))fillRect(0,0,w,h,RGBA(220,190,255,mind(QL(85,100),chFlash)));
  /* speech */
  if(chSayT>0){gAlpha=mind(QI(1),QD(chSayT,QL(5,10)));
    q32 X=w/2,Y=QM(h,QL(78,100));if(chSayI>=0){q32 pp[3];const KArm*a=&karm[chSayI];if(projectPt(a->x,a->y+QL(23,10),a->z,pp)&&pp[2]<QI(20)){X=QM(pp[0]/W,w);Y=QM(pp[1]/H,h);}}
    const q32 fs=14*s,tw=textW(chSay,fs,0)+20*s;fillRect(X-tw/2,Y-34*s,tw,30*s,RGBA(20,16,30,QL(8,10)));strokeRect(X-tw/2,Y-34*s,tw,30*s,QI(1),RGBA(200,160,255,QL(6,10)));
    txt(chSay,X,Y-13*s,HEX(0xf2efe4),fs,AL_CENTER);gAlpha=QI(1);}
  if(chPrompt[0]){const q32 fs=17*s,y=QM(h,QL(58,100));const char*p=chPrompt;int key=0;if(!strncmp(p,"*F* ",4)){p+=4;key=1;}
    const q32 tw=textW(p,fs,0),kw=key?QM(fs,QL(14,10))+8*s:0,x0=w/2-(tw+kw)/2;
    fillRect(x0-10*s,y-fs-6*s,tw+kw+20*s,fs+16*s,RGBA(0,0,0,QL(45,100)));
    if(key){fillRect(x0,y-fs-1*s,QM(fs,QL(14,10)),fs+6*s,HEX(0xffd400));txt("F",x0+QM(fs,QL(7,10)),y,HEX(0x1a1a12),fs,AL_CENTER);}
    txt(p,x0+kw,y,HEX(0xf2efe4),fs,AL_LEFT);}
}

/* the Tallwood HUD and its synth panel */
static void trPanelDraw(void){
  const q32 s=UI,w=QI(CW),h=QI(CH);const MSyn*m=&MS[trPanel];char b[120];
  const q32 PW=mind(w-20*s,720*s),PH=mind(h-20*s,470*s),X=w/2-PW/2,Y=h/2-PH/2;
  fillRect(X,Y,PW,PH,RGBA(14,20,16,QL(9,10)));strokeRect(X,Y,PW,PH,2*s,RGBA(150,240,160,QL(7,10)));
  snprintf(b,sizeof b,"%s \xc2\xb7 MODULAR SYNTH",trAreaName(trPanel));txt(b,X+16*s,Y+28*s,HEX(0xa8f0b0),18*s,AL_LEFT);
  /* the modules and their cables */
  static const char*MN[8]={"SEQ","OSC","VCF","VCA","LFO","ECHO","DRONE","KNOCK"};
  const q32 mx[8]={0,QI(1),QI(2),QI(3),QL(155,100),QI(4),QL(275,100),QL(36,10)},my[8]={0,0,0,0,QI(1),0,QI(1),QI(1)};q32 bx[8],by[8];const q32 mw=70*s,mh=26*s,gx=QD((PW-32*s-mw),QL(45,10)),gy=34*s;
  for(int i=0;i<8;i++){bx[i]=X+16*s+QM(mx[i],gx);by[i]=Y+44*s+QM(my[i],gy);}
  const int dst=(int[]){2,1,5,3,5}[clampi(QT((m->p[MP_LDEST]*ML_N)),0,ML_N-1)];
  static const int AP[6][2]={{0,1},{1,2},{2,3},{3,5},{6,5},{7,5}};
  for(int k=0;k<6;k++){const int a=AP[k][0],c=AP[k][1];thickLine(bx[a]+mw,by[a]+mh/2,bx[c],by[c]+mh/2,2*s,RGBA(240,200,80,QL(8,10)));}
  {const q32 x0=bx[4]+mw/2,y0=by[4],x1=bx[dst]+mw/2,y1=by[dst]+mh;q32 px=x0,py=y0;
    for(int i=1;i<=12;i++){const q32 u=QD(QI(i),QI(12)),x=lerp(x0,x1,u),y=lerp(y0,y1,u)+QM(14*s,qsin(QM(M_PI,u)));thickLine(px,py,x,y,3*s,RGBA(200,90,230,QL(95,100)));px=x;py=y;}}
  for(int i=0;i<8;i++){fillRect(bx[i],by[i],mw,mh,RGBA(40,52,44,QI(1)));strokeRect(bx[i],by[i],mw,mh,1*s,RGBA(170,230,180,QL(6,10)));txt(MN[i],bx[i]+mw/2,by[i]+18*s,HEX(0xe8f4e0),12*s,AL_CENTER);}
  txt("OUT",bx[5]+mw+18*s,by[5]+18*s,HEX(0xffd27a),12*s,AL_LEFT);thickLine(bx[5]+mw,by[5]+mh/2,bx[5]+mw+14*s,by[5]+mh/2,2*s,RGBA(240,200,80,QL(8,10)));
  /* the knobs */
  const q32 ly=Y+44*s+QM(QL(26,10),gy),rh=mind(17*s,(Y+PH-34*s-ly)/TPROWS),cw=QM(PW,QL(5,10));
  for(int i=0;i<TPROWS;i++){const q32 yy=ly+i*rh;const int sel=i==trSel;if(sel)fillRect(X+10*s,yy-rh+3*s,cw,rh,RGBA(80,140,90,QL(55,100)));
    const char*nm=i<MP_N?MPNAME[i]:i==MP_N?"NEW PATTERN":"RESET PATCH";txt(nm,X+18*s,yy,sel?HEX(0xffffff):HEX(0xc8d8c4),12*s,AL_LEFT);
    if(i<MP_N){msValStr(m,i,b,sizeof b);txt(b,X+18*s+QM(cw,QL(42,100)),yy,sel?HEX(0xffd27a):HEX(0xa8c0a4),12*s,AL_LEFT);
      if(!msSteps(i)){fillRect(X+QM(cw,QL(78,100)),yy-8*s,QM(cw,QL(2,10)),6*s,RGBA(0,0,0,QL(5,10)));fillRect(X+QM(cw,QL(78,100)),yy-8*s,QM(QM(cw,QL(2,10)),m->p[i]),6*s,RGBA(150,240,160,QL(9,10)));}}
    else txt(sel?"A / D \xe2\x96\xb6":"",X+18*s+QM(cw,QL(42,100)),yy,HEX(0xffd27a),12*s,AL_LEFT);}
  /* the sequencer: notes that play are lit, the step now is bright; knocks underneath */
  {const q32 sx=X+cw+30*s,sw=PW-cw-46*s,cwid=sw/16,top=ly-8*s,hh=110*s;txt("SEQUENCE",sx,top-6*s,HEX(0xa8f0b0),12*s,AL_LEFT);
    for(int st=0;st<16;st++){const int pl=m->prob[st]<m->p[MP_DENS],on=st==m->shown;const q32 bh=QM(hh,(QL(15,100)+QD(QL(85,100)*m->deg[st],QI(13))));
      fillRect(sx+st*cwid+QI(1),top+hh-bh,cwid-QI(2),bh,on?RGBA(255,120,90,QI(1)):pl?RGBA(150,240,160,QL(85,100)):RGBA(80,90,84,QL(5,10)));
      if(m->kprob[st]<QM(m->p[MP_KNOCK],QL(9,10)))fillRect(sx+st*cwid+QM(cwid,QL(3,10)),top+hh+6*s,QM(cwid,QL(4,10)),6*s,on?RGBA(255,210,120,QI(1)):RGBA(220,170,90,QL(8,10)));}
    const q32 sy=top+hh+40*s,sh=mind(110*s,Y+PH-40*s-sy);txt("SCOPE",sx,sy-6*s,HEX(0xa8f0b0),12*s,AL_LEFT);fillRect(sx,sy,sw,sh,RGBA(0,0,0,QL(6,10)));
    q32 px=sx,py=sy+sh/2;for(int i=0;i<128;i++){const q32 v=clampd(m->scope[(m->sw+128+i)&255],QI(-1),QI(1)),x=sx+QD(sw*i,QI(127)),y=sy+sh/2-QM(QM(v,sh),QL(45,100));if(i)thickLine(px,py,x,y,QM(QL(15,10),s),RGBA(120,255,150,QL(95,100)));px=x;py=y;}}
  txt("W / S choose \xc2\xb7 A / D turn \xc2\xb7 F close",X+PW/2,Y+PH-12*s,HEX(0xc8d8c4),12*s,AL_CENTER);
}
static void trHUD(q32 c0,q32 y0,q32 cw,q32 span){
  const q32 s=UI,w=QI(CW),h=QI(CH);char b[200];
  {const q32 an=wrapA(qatan2(0-PL.x,TGZ-PL.z)-PL.yaw),x=c0+QM(clampd(QD(an,(span/2)),QI(-1),QI(1)),cw)/2;tri2(x,y0-18*s,7*s,M_PI,HEX(0xa8f0b0));
    snprintf(b,sizeof b,"\xe2\x96\xb6 SLIPGATE HOME  %dm",(int)QT(jsround(hyp2(PL.x,PL.z-TGZ))));txt(b,c0,y0+44*s,HEX(0xa8f0b0),14*s,AL_CENTER);}
  txt("THE TALLWOOD",16*s,30*s,HEX(0xa8f0b0),20*s,AL_LEFT);
  txt(trWhere,16*s,52*s,HEX(0xf2efe4),14*s,AL_LEFT);
  snprintf(b,sizeof b,"SCORE %d \xc2\xb7 PLACES %d \xc2\xb7 TRADES SEEN %d \xc2\xb7 GIFTS %d \xc2\xb7 HEIGHT %dm",(int)QT(qfloor(score)),trSeenN,tTrades,trGifts,(int)QT(jsround(maxd(0,PL.y))));txt(b,16*s,72*s,HEX(0xb9b39a),12*s,AL_LEFT);
  {int a=TRN;q32 bw=QI(-1);for(int i=0;i<nMS;i++)if(MS[i].gainT>bw){bw=MS[i].gainT;a=i;}const MSyn*m=&MS[a];
    snprintf(b,sizeof b,"PLAYING: %s SYNTH",a<TRN?TSN[a]:"MOSSY FLOOR");txt(b,16*s,94*s,HEX(0xffd27a),12*s,AL_LEFT);
    const q32 x0=16*s+textW(b,12*s,0)+10*s;for(int st=0;st<16;st++){const int on=st==m->shown,pl=m->prob[st]<m->p[MP_DENS];fillRect(x0+st*9*s,86*s,7*s,8*s,on?HEX(0xff7a5a):pl?RGBA(150,240,160,QL(8,10)):RGBA(255,255,255,QL(18,100)));}}
  bar(16*s,h-38*s,220*s,8*s,PL.stam/100,HEX(0xffd400));
  if(trT<QI(6)){const q32 a=clampd(mind(QD(trT,QL(8,10)),QD((QI(6)-trT),QL(12,10))),0,QI(1));gAlpha=a;
    txt("THE TALLWOOD",w/2,QM(h,QL(3,10)),HEX(0xa8f0b0),44*s,AL_CENTER);txt("trees 300 m tall \xc2\xb7 treehouse folk trading all day \xc2\xb7 every tree has a synth you can play",w/2,QM(h,QL(3,10))+30*s,HEX(0xe8e4d2),15*s,AL_CENTER);gAlpha=QI(1);}
  if(trFlash>QL(1,100))fillRect(0,0,w,h,RGBA(170,255,190,mind(QL(85,100),trFlash)));
  /* the folk chatting near you */
  for(int i=0;i<nTC;i++){const TCrit*c=&tcr[i];if(c->state==0||c->sayT<=0||i==trSayI)continue;q32 pp[3];if(!projectPt(c->x,c->y+QL(26,10),c->z,pp)||pp[2]>QI(22)||ptHidden(pp))continue;
    gAlpha=mind(QI(1),QD(c->sayT,QL(5,10)));const q32 X=QM(pp[0]/W,w),Y=QM(pp[1]/H,h),fs=12*s,tw=textW(c->say,fs,0)+14*s;fillRect(X-tw/2,Y-22*s,tw,20*s,RGBA(20,30,22,QL(7,10)));txt(c->say,X,Y-7*s,HEX(0xe8f4e0),fs,AL_CENTER);gAlpha=QI(1);}
  if(trSayT>0){gAlpha=mind(QI(1),QD(trSayT,QL(5,10)));q32 X=w/2,Y=QM(h,QL(78,100));
    if(trSayI>=0){q32 pp[3];const TCrit*c=&tcr[trSayI];if(projectPt(c->x,c->y+QL(27,10),c->z,pp)&&pp[2]<QI(20)){X=QM(pp[0]/W,w);Y=QM(pp[1]/H,h);}}
    const q32 fs=14*s,tw=textW(trSayS,fs,0)+20*s;X=clampd(X,tw/2+QI(4),w-tw/2-QI(4));fillRect(X-tw/2,Y-34*s,tw,30*s,RGBA(16,28,20,QL(85,100)));strokeRect(X-tw/2,Y-34*s,tw,30*s,QI(1),RGBA(150,240,160,QL(6,10)));
    txt(trSayS,X,Y-13*s,HEX(0xf2efe4),fs,AL_CENTER);gAlpha=QI(1);}
  if(trPrompt[0]){const q32 fs=17*s,y=QM(h,QL(58,100));const char*p=trPrompt;int key=0;if(!strncmp(p,"*F* ",4)){p+=4;key=1;}
    const q32 tw=textW(p,fs,0),kw=key?QM(fs,QL(14,10))+8*s:0,x0=w/2-(tw+kw)/2;
    fillRect(x0-10*s,y-fs-6*s,tw+kw+20*s,fs+16*s,RGBA(0,0,0,QL(45,100)));
    if(key){fillRect(x0,y-fs-1*s,QM(fs,QL(14,10)),fs+6*s,HEX(0xffd400));txt("F",x0+QM(fs,QL(7,10)),y,HEX(0x1a1a12),fs,AL_CENTER);}
    txt(p,x0+kw,y,HEX(0xf2efe4),fs,AL_LEFT);}
  if(trPanel>=0)trPanelDraw();
}

/* PEACE HUD: harvest stats, basket, prompt, speech bubbles, the nearest dacha on the compass */
static int hudPtr=0;   /* compass pointer lines under the dacha line (beach, airfield, circuit) stack, one row each */
static void beachLabel(const char*str,q32 x,q32 y,q32 z,q32 far,uint32_t col,q32 fs){
  q32 pp[3];if(!projectPt(x,y,z,pp)||pp[2]>far||ptHidden(pp))return;const q32 X=pp[0]/W*CW,Y=pp[1]/H*CH,sz=QM(QM(UI,fs),clampd(QD(QI(36),pp[2]),QL(55,100),QL(13,10)));
  txt(str,X+QM(QL(15,10),UI),Y+QM(QL(15,10),UI),RGBA(0,0,0,QL(6,10)),sz,AL_CENTER);txt(str,X,Y,col,sz,AL_CENTER);}
static void beachHUD(q32 c0,q32 y0,q32 cw,q32 span){
  const q32 s=UI,w=QI(CW),h=QI(CH);char b[160];
  if(PL.z>QI(WORLD-90)){
    beachLabel("COCONUT FUNWORLD",BFX0-QL(5,10),BFLEV+QL(56,10),QI(200),QI(100),HEX(0xff6ad5),QI(22));
    beachLabel("BEACH PARTY \xc2\xb7 DJ KOKOS",QI(96),BPLEV+QL(65,10),QL(1963,10),QI(100),HEX(0x2fe6ff),QI(18));
    for(int i=0;i<nDnc;i++){const Dancer*d=&dnc[i];if(d->lineT<=0)continue;q32 pp[3];if(!projectPt(d->x,d->y+QL(21,10),d->z,pp)||pp[2]>QI(22)||ptHidden(pp))continue;
      const q32 X=QM(pp[0]/W,w),Y=QM(pp[1]/H,h),fs=13*s,tw=textW(d->line,fs,0)+16*s;gAlpha=mind(QI(1),QD(d->lineT,QL(5,10)));
      fillRect(X-tw/2,Y-44*s,tw,40*s,RGBA(30,12,28,QL(8,10)));strokeRect(X-tw/2,Y-44*s,tw,40*s,QI(1),RGBA(255,106,213,QL(6,10)));tri2(X,Y-2*s,6*s,M_PI,RGBA(30,12,28,QL(8,10)));
      txt(DNAME[d->name],X-tw/2+8*s,Y-28*s,HEX(0xff6ad5),11*s,AL_LEFT);txt(d->line,X-tw/2+8*s,Y-11*s,HEX(0xf2efe4),fs,AL_LEFT);gAlpha=QI(1);}}
  if(!bSeen&&!bRace&&PL.z<QI(WORLD-25)){const q32 bx=QI(96),bz=QI(WORLD+8),an=wrapA(qatan2(bx-PL.x,bz-PL.z)-PL.yaw),x=c0+QM(clampd(QD(an,(span/2)),QI(-1),QI(1)),cw)/2;
    tri2(x,y0-18*s,6*s,M_PI,HEX(0xff6ad5));snprintf(b,sizeof b,"\xe2\x96\xb6 BEACH PARTY  %dm",(int)QT(jsround(hyp2(bx-PL.x,bz-PL.z))));txt(b,c0,y0+(62+18*hudPtr++)*s,HEX(0xff6ad5),13*s,AL_CENTER);}
  if(bRace==1){snprintf(b,sizeof b,"%d",(int)QT(qceil(bCount)));txt(b,w/2,QM(h,QL(42,100)),HEX(0xff6ad5),72*s,AL_CENTER);txt("JET SKI RACE \xc2\xb7 2 LAPS \xc2\xb7 UP THE MAGIC RIVER",w/2,QM(h,QL(42,100))+34*s,HEX(0x2fe6ff),16*s,AL_CENTER);}
  if(bRace>=2&&nSki){const Ski*p=&sk[0];char t[16];fmtRace(t,sizeof t,p->fin?p->finT:bRaceT);
    if(!p->fin&&p->gate<NJGT){const int gi=p->gate%NJG;q32 gx,gy,gz,gyaw,ghw;jgPos(gi,&gx,&gy,&gz,&gyaw,&ghw);const q32 an=wrapA(qatan2(gx-PL.x,gz-PL.z)-PL.yaw),x=c0+QM(clampd(QD(an,(span/2)),QI(-1),QI(1)),cw)/2;
      tri2(x,y0-18*s,8*s,M_PI,HEX(0xff6ad5));
      snprintf(b,sizeof b,"JET SKI RACE  %s  \xc2\xb7  LAP %d/%d  \xc2\xb7  GATE %d/%d  \xc2\xb7  %s OF %d",t,p->gate/NJG+1,NLAP,gi+1,NJG,ORD[skiRank(0)-1],nSki);txt(b,c0,y0+44*s,HEX(0xff6ad5),15*s,AL_CENTER);
      snprintf(b,sizeof b,p->gate==NJGT-1?"FINISH":gi==NJG-1?"LAP":gi==6?"THE FALLS":"GATE %d",gi+1);beachLabel(b,gx,gy+QL(54,10),gz,QI(120),HEX(0xffffff),QI(18));}
    if(bBest>0){fmtRace(t,sizeof t,bBest);snprintf(b,sizeof b,"BEST %s",t);txt(b,c0,y0+62*s,HEX(0x2fe6ff),12*s,AL_CENTER);}
    for(int i=1;i<nSki;i++){const Ski*k=&sk[i];if(hyp2(k->x-PL.x,k->z-PL.z)<QI(45))beachLabel(DNAME[dnc[k->dn].name],k->x,k->y+QL(23,10),k->z,QI(45),RGBA(QT((SKC[i][0]*255)),QT((SKC[i][1]*255)),QT((SKC[i][2]*255)),QI(1)),QI(12));}
    snprintf(b,sizeof b,"%d KM/H",(int)QT(jsround(QM(hyp2(p->spd,0),QL(36,10))+(p->riv?QM(RV_FLOW,QL(36,10)):0))));txt(b,16*s,h-128*s,p->air?HEX(0x2fe6ff):HEX(0xf2efe4),22*s,AL_LEFT);
    txt("BOOST",16*s,h-100*s,HEX(0xe8e4d2),12*s,AL_LEFT);bar(70*s,h-109*s,166*s,8*s,p->en/100,HEX(0x3aa0ff));
    if(bRace==3){int ord[NSKI];for(int i=0;i<nSki;i++)ord[i]=i;for(int i=0;i<nSki;i++)for(int j=i+1;j<nSki;j++)if(skiProgress(&sk[ord[j]])>skiProgress(&sk[ord[i]])){const int q=ord[i];ord[i]=ord[j];ord[j]=q;}
      const q32 bw=300*s,bh=(40+nSki*22)*s,bx=w/2-bw/2,by=QM(h,QL(2,10));fillRect(bx,by,bw,bh,RGBA(30,12,28,QL(82,100)));strokeRect(bx,by,bw,bh,QI(1),RGBA(255,106,213,QL(6,10)));
      txt("RESULTS",w/2,by+26*s,HEX(0xff6ad5),18*s,AL_CENTER);
      for(int r=0;r<nSki;r++){const Ski*k=&sk[ord[r]];char tt[16];if(k->fin)fmtRace(tt,sizeof tt,k->finT);else snprintf(tt,sizeof tt,"racing");
        snprintf(b,sizeof b,"%s  %s",ORD[r],ord[r]?DNAME[dnc[k->dn].name]:"YOU");txt(b,bx+20*s,by+(52+r*22)*s,ord[r]?HEX(0xf2efe4):HEX(0xffd400),14*s,AL_LEFT);txt(tt,bx+bw-20*s,by+(52+r*22)*s,HEX(0xcfc8a8),14*s,AL_RIGHT);}}}
}
/* RAPTOR FIELD HUD: labels and a compass marker on foot; in the jet a fighter HUD (returns 1 then) */
static void afCircle(q32 x,q32 y,q32 r,q32 lw,uint32_t c){q32 px=x+r,py=y;for(int i=1;i<=12;i++){const q32 a=QM(QD(QI(i),QI(12)),TAU),nx=x+QM(qcos(a),r),ny=y+QM(qsin(a),r);thickLine(px,py,nx,ny,lw,c);px=nx;py=ny;}}
static int afHUD(q32 c0,q32 y0,q32 cw,q32 span){
  if(!afBuilt)return 0;
  const q32 s=UI,w=QI(CW),h=QI(CH);char b[160];
  if(!jetOn){
    if(PL.x<QI(70)){beachLabel("RAPTOR FIELD",QI(-28),AFY+QL(115,10),QI(141),QI(160),HEX(0x9fd8ff),QI(20));
      if(!jetDead&&hyp2(jP[0]-PL.x,jP[2]-PL.z)<QI(50))beachLabel("F-22 RAPTOR",jP[0],jP[1]+QL(42,10),jP[2],QI(50),HEX(0xe8e4d2),QI(14));}
    if(!afSeen&&!bRace&&PL.x>-QI(4)){const q32 bx=QI(-30),bz=clampd(PL.z,QI(20),QI(172)),an=wrapA(qatan2(bx-PL.x,bz-PL.z)-PL.yaw),x=c0+QM(clampd(QD(an,(span/2)),QI(-1),QI(1)),cw)/2;
      tri2(x,y0-18*s,6*s,M_PI,HEX(0x9fd8ff));snprintf(b,sizeof b,"\xe2\x96\xb6 RAPTOR FIELD  %dm",(int)QT(jsround(hyp2(bx-PL.x,bz-PL.z))));txt(b,c0,y0+(62+18*hudPtr++)*s,HEX(0x9fd8ff),13*s,AL_CENTER);}
    return 0;
  }
  const uint32_t G=RGBA(120,255,150,QL(92,100)),GD=RGBA(120,255,150,QL(5,10)),RD=HEX(0xff5a3c);const q32 lw=maxd(QL(15,10),QM(QL(15,10),s));
  /* boresight and flight path marker */
  if(!jetDead){q32 pp[3];
    if(projectPt(jP[0]+QM(jF[0],QI(400)),jP[1]+QM(jF[1],QI(400)),jP[2]+QM(jF[2],QI(400)),pp)){const q32 X=QM(pp[0]/W,w),Y=QM(pp[1]/H,h);
      thickLine(X-12*s,Y,X-5*s,Y+6*s,lw,G);thickLine(X-5*s,Y+6*s,X,Y,lw,G);thickLine(X,Y,X+5*s,Y+6*s,lw,G);thickLine(X+5*s,Y+6*s,X+12*s,Y,lw,G);}
    const q32 sp=hyp3(jV[0],jV[1],jV[2]);
    if(sp>QI(5)&&projectPt(jP[0]+QM(QD(jV[0],sp),QI(400)),jP[1]+QM(QD(jV[1],sp),QI(400)),jP[2]+QM(QD(jV[2],sp),QI(400)),pp)){const q32 X=QM(pp[0]/W,w),Y=QM(pp[1]/H,h);
      afCircle(X,Y,6*s,lw,G);thickLine(X-18*s,Y,X-6*s,Y,lw,G);thickLine(X+6*s,Y,X+18*s,Y,lw,G);thickLine(X,Y-6*s,X,Y-13*s,lw,G);}}
  /* speed and altitude boxes */
  {const q32 by=QM(h,QL(5,10)),bw=96*s,bh=30*s,lx=QM(w,QL(27,100))-bw/2,rx=QM(w,QL(73,100))-bw/2;
    fillRect(lx,by-bh/2,bw,bh,RGBA(0,20,8,QL(35,100)));strokeRect(lx,by-bh/2,bw,bh,lw,G);snprintf(b,sizeof b,"%d",(int)QT(jsround(QM(jSpd,QL(1944,1000)))));txt(b,lx+bw/2,by+8*s,G,20*s,AL_CENTER);
    txt("KT",lx+bw/2,by+bh/2+16*s,GD,12*s,AL_CENTER);snprintf(b,sizeof b,"M %s",qstr(QD(jSpd,QI(340)),2));txt(b,lx+bw/2,by+bh/2+32*s,G,13*s,AL_CENTER);
    fillRect(rx,by-bh/2,bw,bh,RGBA(0,20,8,QL(35,100)));strokeRect(rx,by-bh/2,bw,bh,lw,G);snprintf(b,sizeof b,"%d",(int)QT(jsround(QM(jP[1]-JGH,QL(328,100)))));txt(b,rx+bw/2,by+8*s,G,20*s,AL_CENTER);
    txt("FT",rx+bw/2,by+bh/2+16*s,GD,12*s,AL_CENTER);snprintf(b,sizeof b,"R %d",(int)QT(jsround(QM(maxd(0,jAGL),QL(328,100)))));txt(b,rx+bw/2,by+bh/2+32*s,G,13*s,AL_CENTER);
    snprintf(b,sizeof b,"G %s",qstr(jG,1));txt(b,lx+bw/2,by-bh/2-12*s,G,13*s,AL_CENTER);
    snprintf(b,sizeof b,"VS %d",(int)QT(jsround(QM(jV[1],QI(197)))));txt(b,rx+bw/2,by-bh/2-12*s,G,13*s,AL_CENTER);}
  /* attitude ball */
  {const q32 ax=w/2,ay=h-86*s,R=40*s,bank=qatan2(-jR[1],jU[1]),pa=qasin(clampd(jF[1],-QL(99,100),QL(99,100))),c=qcos(bank),sn=qsin(bank),off=clampd(QM(pa,QM(R,QL(9,10))),-R,R);
    afCircle(ax,ay,R,lw,G);const q32 hx=ax+QM(sn,off),hy=ay+QM(c,off),hl=qsqrt(maxd(QM(R,R)-QM(off,off),QI(4)));
    thickLine(hx-QM(c,hl),hy+QM(sn,hl),hx+QM(c,hl),hy-QM(sn,hl),lw*2,G);
    thickLine(ax-22*s,ay,ax-8*s,ay,lw,HEX(0xffd400));thickLine(ax+8*s,ay,ax+22*s,ay,lw,HEX(0xffd400));thickLine(ax-8*s,ay,ax,ay+5*s,lw,HEX(0xffd400));thickLine(ax,ay+5*s,ax+8*s,ay,lw,HEX(0xffd400));}
  /* throttle, gear, brakes */
  {const q32 x=16*s,y=h-96*s;txt("F-22 RAPTOR",x,30*s,HEX(0x9fd8ff),20*s,AL_LEFT);snprintf(b,sizeof b,"SCORE %d",(int)QT(qfloor(score)));txt(b,x,52*s,HEX(0xffd400),14*s,AL_LEFT);
    txt(jetView==2?"V chase camera":"V next camera",x,70*s,HEX(0xb9b39a),12*s,AL_LEFT);
    snprintf(b,sizeof b,"THR %d%%",(int)QT(jsround(jThr*100)));txt(b,x,y,G,15*s,AL_LEFT);bar(x+86*s,y-10*s,150*s,10*s,jThr,jAB>QL(2,10)?HEX(0xff9a1f):HEX(0x6dff8a));
    if(jAB>QL(2,10))txt("AFTERBURNER",x+86*s,y+16*s,HEX(0xff9a1f),12*s,AL_LEFT);
    txt(jGearA>QL(95,100)?"GEAR DOWN":jGearA<QL(5,100)?"GEAR UP":"GEAR \xe2\x80\xa6",x,y+36*s,jGearA>QL(95,100)?G:GD,14*s,AL_LEFT);
    if(K[KC_SPACE])txt(jetGnd?"BRAKES":"SPEED BRAKE",x,y+56*s,HEX(0xffd400),14*s,AL_LEFT);}
  /* warnings */
  if(!jetDead&&!jetGnd){const int blink=QT(qfloor(afT*4))&1;const q32 L=clampd(QD(jSpd-QI(26),QI(30)),0,QI(1));
    if(L<QL(7,10)&&blink)txt("STALL",w/2,QM(h,QL(3,10)),RD,26*s,AL_CENTER);
    else if(jV[1]<QI(-6)&&jAGL<QM(-jV[1],QL(45,10))&&blink)txt("PULL UP",w/2,QM(h,QL(3,10)),RD,26*s,AL_CENTER);
    if(jetOut)txt("EDGE OF THE AIRSPACE",w/2,QM(h,QL(3,10))+28*s,HEX(0xffd27a),14*s,AL_CENTER);}
  else if(jetGnd&&!jetDead&&jSpd<QI(3)&&jThr<QL(1,10))txt("W throttle up \xc2\xb7 SHIFT afterburner \xc2\xb7 pull back at 80 knots",w/2,QM(h,QL(3,10)),G,14*s,AL_CENTER);
  /* prompt */
  if(pPrompt[0]){const q32 fs=17*s,y=QM(h,QL(74,100));const char*p=pPrompt+4;const q32 tw=textW(p,fs,0),kw=QM(fs,QL(14,10))+8*s,x0=w/2-(tw+kw)/2;
    fillRect(x0-10*s,y-fs-6*s,tw+kw+20*s,fs+16*s,RGBA(0,0,0,QL(45,100)));fillRect(x0,y-fs-1*s,QM(fs,QL(14,10)),fs+6*s,HEX(0xffd400));txt("F",x0+QM(fs,QL(7,10)),y,HEX(0x1a1a12),fs,AL_CENTER);txt(p,x0+kw,y,HEX(0xf2efe4),fs,AL_LEFT);}
  return 1;
}
/* the south coast's HUD: the way there, labels, and the dashboard when you drive */
static void mcHUD(q32 c0,q32 y0,q32 cw,q32 span){
  if(!mcBuilt)return;
  const q32 s=UI,w=QI(CW),h=QI(CH);char b[160],t[16],t2[16];
  if(!mcSeen&&!bRace&&!mcIn&&PL.z>QI(4)){const q32 bx=QI(123),bz=QI(-8),an=wrapA(qatan2(bx-PL.x,bz-PL.z)-PL.yaw),x=c0+QM(clampd(QD(an,(span/2)),QI(-1),QI(1)),cw)/2;
    tri2(x,y0-18*s,6*s,M_PI,HEX(0xff3b30));snprintf(b,sizeof b,"\xe2\x96\xb6 F1 STREET CIRCUIT  %dm",(int)QT(jsround(hyp2(bx-PL.x,bz-PL.z))));txt(b,c0,y0+(62+18*hudPtr++)*s,HEX(0xff3b30),13*s,AL_CENTER);}
  if(PL.z<QI(30)){
    beachLabel("CASINO",QI(136),terrainH(QI(136),QI(-27))+QI(22),QI(-27),QI(140),HEX(0xffd27a),QI(20));
    beachLabel("GRAND HOTEL",QI(182),mcY[mcN/2]+QI(30),QI(-145),QI(140),HEX(0xf2efe4),QI(16));
    beachLabel("PIT LANE",QI(30),terrainH(QI(30),QI(-200))+QI(5),QI(-200),QI(60),HEX(0xe8e4d2),QI(13));
    if(!mcIn){if(!mcRace)beachLabel("RACE CONTROL",mcMX,mcMY+QL(24,10),mcMZ,QI(40),HEX(0x7dff8a),QI(13));
      beachLabel("YOUR F1 CAR",mcc[0].x,mcc[0].y+QL(18,10),mcc[0].z,QI(50),HEX(0xffd400),QI(13));}
    for(int i=1;i<MCNC;i++){const F1*c=&mcc[i];if(hyp2(c->x-CX,c->z-CZ)<QI(45))beachLabel(MCDN[i],c->x,c->y+QL(17,10),c->z,QI(45),RGBA(QT(MCLIV[i][0]*200)+55,QT(MCLIV[i][1]*200)+55,QT(MCLIV[i][2]*200)+55,QI(1)),QI(11));}}
  if(!mcIn)return;
  const F1*p=&mcc[0];
  txt("(S) SOFT",16*s,h-176*s,HEX(0xff3b30),14*s,AL_LEFT);
  snprintf(b,sizeof b,"TYRES %d%%  %s",(int)QT(jsround(QM(QI(1)-p->tw,QI(100)))),p->tt<QL(55,100)?"COLD":p->tt>QL(85,100)?"HOT":"IN THE WINDOW");txt(b,96*s,h-176*s,HEX(0xe8e4d2),12*s,AL_LEFT);
  snprintf(b,sizeof b,"%d KM/H",(int)QT(jsround(QM(qabs(p->v),QL(36,10)))));txt(b,16*s,h-146*s,p->skid>QL(15,100)?HEX(0xff9a1f):HEX(0xf2efe4),26*s,AL_LEFT);
  if(p->v<-QL(5,10))snprintf(b,sizeof b,"R");else snprintf(b,sizeof b,"%d",p->gear);txt(b,16*s,h-112*s,HEX(0xffd400),22*s,AL_LEFT);
  bar(46*s,h-124*s,190*s,9*s,clampd(QD(p->rpm-QI(4000),QI(8400)),0,QI(1)),p->rpm>QI(11600)?HEX(0xff3b30):p->rpm>QI(10000)?HEX(0xffd400):HEX(0x7dff8a));
  if(mcRace==0){fmtRace(t,sizeof t,p->lapT);
    if(mcLapOn){char l[16]="-",bb[16]="-";if(p->last>0)fmtRace(l,sizeof l,p->last);if(mcBest>0)fmtRace(bb,sizeof bb,mcBest);snprintf(b,sizeof b,"PRACTICE \xc2\xb7 LAP %s \xc2\xb7 LAST %s \xc2\xb7 BEST %s",t,l,bb);}
    else snprintf(b,sizeof b,"PRACTICE \xc2\xb7 CROSS THE LINE TO START A TIMED LAP");
    txt(b,c0,y0+44*s,HEX(0xff3b30),15*s,AL_CENTER);}
  else if(mcRace>=2){fmtRace(t,sizeof t,p->fin?p->finT:mcRaceT);snprintf(b,sizeof b,"MONACO GRAND PRIX \xc2\xb7 %s \xc2\xb7 LAP %d/%d \xc2\xb7 %s OF %d",t,clampi(p->lap,1,MCLAPS),MCLAPS,ORD[mcRank(0)-1],MCNC);txt(b,c0,y0+44*s,HEX(0xff3b30),15*s,AL_CENTER);}
  txt(MCSN[mcSec[p->hint]],c0,y0+80*s,HEX(0xe8e4d2),12*s,AL_CENTER);
  if(mcRace==1){const q32 bw=34*s,gap=12*s,x0=w/2-(5*bw+4*gap)/2,y=QM(h,QL(26,100));fillRect(x0-gap,y-gap,5*bw+6*gap,bw+2*gap,RGBA(10,10,12,QL(8,10)));
    for(int i=0;i<5;i++)fillRect(x0+i*(bw+gap),y,bw,bw,i<mcLit?HEX(0xff2a1a):HEX(0x3a1010));}
  if(mcRace==3){int ord[MCNC];for(int i=0;i<MCNC;i++)ord[i]=i;for(int i=0;i<MCNC;i++)for(int j=i+1;j<MCNC;j++)if(mcProg(&mcc[ord[j]])>mcProg(&mcc[ord[i]])){const int q=ord[i];ord[i]=ord[j];ord[j]=q;}
    const q32 bw=320*s,bh=(40+MCNC*22)*s,bx=w/2-bw/2,by=QM(h,QL(2,10));fillRect(bx,by,bw,bh,RGBA(24,10,10,QL(84,100)));strokeRect(bx,by,bw,bh,QI(1),RGBA(255,59,48,QL(6,10)));
    txt("MONACO GRAND PRIX \xc2\xb7 RESULT",w/2,by+26*s,HEX(0xff3b30),17*s,AL_CENTER);
    for(int r=0;r<MCNC;r++){const F1*c=&mcc[ord[r]];if(c->fin)fmtRace(t2,sizeof t2,c->finT);else snprintf(t2,sizeof t2,"RUNNING");
      snprintf(b,sizeof b,"%s  %s",ORD[r],MCDN[ord[r]]);txt(b,bx+20*s,by+(52+r*22)*s,ord[r]?HEX(0xf2efe4):HEX(0xffd400),14*s,AL_LEFT);txt(t2,bx+bw-20*s,by+(52+r*22)*s,HEX(0xcfc8a8),14*s,AL_RIGHT);}}
}
/* the museum on the compass, which hall you are in, and what the exhibit says */
static void muHUD(q32 c0,q32 y0,q32 cw,q32 span){
  if(!muBuilt||bRace)return;
  const q32 s=UI,w=QI(CW),h=QI(CH);char b[128];
  if(!muIn){const q32 an=wrapA(qatan2(MXP-PL.x,MZC-PL.z)-PL.yaw),x=c0+QM(clampd(QD(an,(span/2)),QI(-1),QI(1)),cw)/2;tri2(x,y0-18*s,6*s,M_PI,HEX(0xffd27a));
    const q32 d=hyp2(MXP-PL.x,MZC-PL.z);if(d<QI(90)){snprintf(b,sizeof b,"MUSEUM %dm",(int)QT(jsround(d)));txt(b,x,y0-28*s,HEX(0xffd27a),11*s,AL_CENTER);}}
  else{txt("THE HEAVISIDE AND JAMES MUSEUM",16*s,90*s,HEX(0xffd27a),14*s,AL_LEFT);txt(PL.x<MXP?"Oliver Heaviside's hall":"Richard D James's hall",16*s,108*s,HEX(0xe8e4d2),12*s,AL_LEFT);
    if(muStampAll)txt("STAMP CARD COMPLETE \xc2\xb7 CURATOR",16*s,126*s,HEX(0xffd27a),12*s,AL_LEFT);
    else{snprintf(b,sizeof b,"STAMPS %d/%d",__builtin_popcount(muStamp),MI_N-1);txt(b,16*s,126*s,HEX(0xc8c4b2),12*s,AL_LEFT);}}
  if(muKeyT>=0&&muMorse[0]){txt(muMorse,w/2,QM(h,QL(5,10)),HEX(0xffd27a),20*s,AL_CENTER);}
  if(muSayT>0){
    /* wrap at about 64 characters a line */
    char ln[6][80];int n=0;const char*p=muSay;
    while(*p&&n<6){while(*p==' ')p++;int l=(int)strlen(p),cut=l;if(l>64){cut=64;while(cut>0&&p[cut]!=' ')cut--;if(cut==0)cut=64;}
      snprintf(ln[n],sizeof ln[n],"%.*s",cut,p);n++;p+=cut;}
    const q32 fs=14*s,lh=18*s;q32 tw=0;for(int i=0;i<n;i++)tw=qmax(tw,textW(ln[i],fs,0));tw+=24*s;
    const q32 ph=n*lh+14*s,Y=QM(h,QL(83,100))-ph;gAlpha=mind(QI(1),QD(muSayT,QL(5,10)));
    fillRect(w/2-tw/2,Y,tw,ph,RGBA(26,20,12,QL(82,100)));strokeRect(w/2-tw/2,Y,tw,ph,QI(1),RGBA(255,210,122,QL(6,10)));
    for(int i=0;i<n;i++)txt(ln[i],w/2,Y+8*s+(i+1)*lh-4*s,HEX(0xf2efe4),fs,AL_CENTER);
    gAlpha=QI(1);}
}
static void drawPeaceHUD(q32 c0,q32 y0,q32 cw,q32 span){
  const q32 s=UI,w=QI(CW),h=QI(CH);char b[160];
  hudPtr=0;
  if(afHUD(c0,y0,cw,span))return;
  beachHUD(c0,y0,cw,span);mcHUD(c0,y0,cw,span);
  muHUD(c0,y0,cw,span);
  /* nearest dacha you haven't visited (or the nearest one once you've seen them all) */
  if(!bRace&&!mcIn){int bi=-1;q32 bd=QHUGE;for(int pass=0;pass<2&&bi<0;pass++)for(int i=0;i<nPlots;i++){if(!pass&&plots[i].visited)continue;const q32 d=hyp2(plots[i].x-PL.x,plots[i].z-PL.z);if(d<bd&&d>QI(9)){bd=d;bi=i;}}
    if(bi>=0){const Plot*p=&plots[bi];const q32 an=wrapA(qatan2(p->x-PL.x,p->z-PL.z)-PL.yaw),x=c0+QM(clampd(QD(an,(span/2)),QI(-1),QI(1)),cw)/2;tri2(x,y0-18*s,7*s,M_PI,HEX(0x7dff8a));
      snprintf(b,sizeof b,"\xe2\x96\xb6 %s  %dm",p->n,(int)QT(jsround(bd)));txt(b,c0,y0+44*s,HEX(0x7dff8a),14*s,AL_CENTER);}}
  if(sgPlot>=0){const q32 an=wrapA(qatan2(sgX-PL.x,sgZ-PL.z)-PL.yaw),x=c0+QM(clampd(QD(an,(span/2)),QI(-1),QI(1)),cw)/2;tri2(x,y0-18*s,6*s,M_PI,HEX(0xc8a0ff));
    const q32 d=hyp2(sgX-PL.x,sgZ-PL.z);if(d<QI(60)){snprintf(b,sizeof b,"SLIPGATE %dm",(int)QT(jsround(d)));txt(b,x,y0-28*s,HEX(0xc8a0ff),11*s,AL_CENTER);}}
  /* speech bubbles over the gardeners */
  for(int i=0;i<nGard;i++){const Gard*g=&gard[i];if(g->lineT<=0)continue;q32 pp[3];if(!projectPt(g->x,terrainH(g->x,g->z)+QL(22,10),g->z,pp)||pp[2]>QI(22)||ptHidden(pp))continue;
    const q32 X=QM(pp[0]/W,w),Y=QM(pp[1]/H,h),fs=13*s,tw=textW(g->line,fs,0)+16*s;gAlpha=mind(QI(1),QD(g->lineT,QL(5,10)));
    fillRect(X-tw/2,Y-44*s,tw,40*s,RGBA(16,22,14,QL(78,100)));strokeRect(X-tw/2,Y-44*s,tw,40*s,QI(1),RGBA(125,255,138,QL(5,10)));tri2(X,Y-2*s,6*s,M_PI,RGBA(16,22,14,QL(78,100)));
    snprintf(b,sizeof b,"\"%s\"",GNAME[g->name]);txt(b,X-tw/2+8*s,Y-28*s,HEX(0x7dff8a),11*s,AL_LEFT);txt(g->line,X-tw/2+8*s,Y-11*s,HEX(0xf2efe4),fs,AL_LEFT);
    if(g->want>=0){snprintf(b,sizeof b,"wants %d %s",g->wantN,g->wantN>1?ITM[g->want].many:ITM[g->want].one);txt(b,X+tw/2-8*s,Y-28*s,HEX(0xffd400),11*s,AL_RIGHT);}
    gAlpha=QI(1);}
  /* stats */
  txt("PEACE",16*s,30*s,HEX(0x7dff8a),22*s,AL_LEFT);
  snprintf(b,sizeof b,"SCORE %d",(int)QT(qfloor(score)));txt(b,110*s,30*s,HEX(0xffd400),16*s,AL_LEFT);
  int nv=0;for(int i=0;i<nPlots;i++)nv+=plots[i].visited;
  snprintf(b,sizeof b,"HARVEST %d \xc2\xb7 GIFTS %d \xc2\xb7 DACHAS %d/%d",pHarv,pGifts,nv,nPlots);txt(b,16*s,52*s,HEX(0xe8e4d2),13*s,AL_LEFT);
  txt("P back to war",16*s,70*s,HEX(0xb9b39a),12*s,AL_LEFT);
  /* bars */
  txt(bRace?"JET SKI":mcIn?"F1 CAR":bDance?"DANCING":pRide>=0?(crit[pRide].sp==SP_HORSE?"ON A HORSE":"ON A MAMMOTH"):pSit?"RESTING":"PEACEFUL",16*s,h-78*s,HEX(0x7dff8a),16*s,AL_LEFT);
  bar(16*s,h-62*s,220*s,14*s,PL.hp/100,HEX(0x5fd35f));snprintf(b,sizeof b,"%d",(int)QT(qceil(PL.hp)));txt(b,246*s,h-50*s,HEX(0xe8e4d2),14*s,AL_LEFT);
  bar(16*s,h-38*s,220*s,8*s,PL.stam/100,HEX(0xffd400));
  /* basket */
  {const q32 ax=w-20*s;q32 y=h-24*s;
    snprintf(b,sizeof b,"WATERING CAN %d/8",pWater);txt(b,ax,y,pWater?HEX(0x9fd8ff):HEX(0x8a8f96),13*s,AL_RIGHT);y-=20*s;
    int shown=0;for(int i=IT_COUNT-1;i>=0;i--){if(!basket[i])continue;if(shown==9){txt("\xe2\x80\xa6",ax,y,HEX(0xe8e4d2),13*s,AL_RIGHT);y-=18*s;break;}
      snprintf(b,sizeof b,"%d %s",basket[i],basket[i]>1?ITM[i].many:ITM[i].one);txt(b,ax,y,HEX(0xf2efe4),13*s,AL_RIGHT);
      const q32 tw=textW(b,13*s,0);fillRect(ax-tw-16*s,y-10*s,10*s,10*s,RGBA(QT((ITM[i].c[0]*255)),QT((ITM[i].c[1]*255)),QT((ITM[i].c[2]*255)),QI(1)));y-=18*s;shown++;}
    txt(basketTotal()?"BASKET \xc2\xb7 R eat":"BASKET (empty)",ax,y-4*s,HEX(0xffd400),14*s,AL_RIGHT);}
  /* the action prompt: "*F* pick ..." -> a key chip and the text */
  if(pPrompt[0]){const q32 fs=17*s,y=QM(h,QL(58,100));const char*p=pPrompt;int key=0;if(!strncmp(p,"*F* ",4)){p+=4;key=1;}
    const q32 tw=textW(p,fs,0),kw=key?QM(fs,QL(14,10))+8*s:0,x0=w/2-(tw+kw)/2;
    fillRect(x0-10*s,y-fs-6*s,tw+kw+20*s,fs+16*s,RGBA(0,0,0,QL(45,100)));
    if(key){fillRect(x0,y-fs-1*s,QM(fs,QL(14,10)),fs+6*s,HEX(0xffd400));txt("F",x0+QM(fs,QL(7,10)),y,HEX(0x1a1a12),fs,AL_CENTER);}
    txt(p,x0+kw,y,HEX(0xf2efe4),fs,AL_LEFT);}
}
/* the rule's face, drawn at screen resolution: zero end at x0, ppi pixels per inch; only the part between c0 and c1 */
static void ruleInk(const char*s,q32 x,q32 y,q32 size,uint32_t c){drawText(s,x-textW(s,size,0)/2,y,c,size,0);}
static int rIn(q32 yb,q32 sz,q32 yc0,q32 yc1){return yb-QM(sz,QL(8,10))>=yc0&&yb+QM(sz,QL(12,100))<=yc1;}
static void ruleFace(q32 x0,q32 y0,q32 ppi,q32 ht,q32 c0,q32 c1,q32 yc0,q32 yc1){
  char b[8];const uint32_t ink=RGBA(16,16,18,QI(1));const q32 lw=maxd(QI(1),QM(QL(62,10000),ppi)),mmp=QD(ht,QL(1905,100));
  #define RVIS(x) ((x)>=c0+lw&&(x)<=c1-lw)
  #define RRECT(x,y,w,h) do{const q32 ya_=maxd(y,yc0),yb_=mind((y)+(h),yc1);if(yb_>ya_)fillRect(x,ya_,w,yb_-ya_,ink);}while(0)
  for(int i=1;i<192;i++){const q32 x=x0+i*ppi/32,l=QM(rLen32(i),mmp);if(!RVIS(x))continue;RRECT(x-lw/2,y0,lw,l);
    if(i%8==0&&i%32&&rIn(y0+l+QM(QL(185,100),mmp),QM(QL(16,10),mmp),yc0,yc1)){snprintf(b,sizeof b,"%d",i%32);ruleInk(b,x,y0+l+QM(QL(185,100),mmp),QM(QL(16,10),mmp),ink);}}
  for(int j=1;j<384;j++){const q32 x=x0+j*ppi/64,l=QM(rLen64(j),mmp);if(!RVIS(x))continue;RRECT(x-lw/2,y0+ht-l,lw,l);
    if(j%16==0&&j%64&&rIn(y0+ht-l-QM(QL(35,100),mmp),QM(QL(16,10),mmp),yc0,yc1)){snprintf(b,sizeof b,"%d",j%64);ruleInk(b,x,y0+ht-l-QM(QL(35,100),mmp),QM(QL(16,10),mmp),ink);}}
  for(int k=1;k<6;k++){const q32 x=x0+k*ppi+QM(QL(7,100),ppi)+QM(QL(14,10),mmp);if(!RVIS(x)||!RVIS(x+2*mmp))continue;snprintf(b,sizeof b,"%d",k);
    if(rIn(y0+QM(ht,QL(5,10))+QM(QL(22,10),mmp),6*mmp,yc0,yc1))ruleInk(b,x,y0+QM(ht,QL(5,10))+QM(QL(22,10),mmp),6*mmp,ink);}
  if(c0<=x0&&c1>=x0+ppi&&yc0<=y0&&yc1>=y0+ht){ruleInk("THE L.S. STARRETT CO.",x0+QM(QL(5,10),ppi),y0+QM(ht,QL(5,10))-QM(QL(2,10),mmp),QM(QL(115,100),mmp),ink);ruleInk("ATHOL, MASS. U.S.A.",x0+QM(QL(5,10),ppi),y0+QM(ht,QL(5,10))+QM(QL(16,10),mmp),QM(QI(1),mmp),ink);}
  if(c0<=x0+5*ppi&&c1>=x0+6*ppi&&yc0<=y0&&yc1>=y0+ht){ruleInk("No. C604R",x0+QM(QL(55,10),ppi),y0+QM(ht,QL(5,10))-QM(QL(2,10),mmp),QM(QL(13,10),mmp),ink);ruleInk("4R",x0+QM(QL(55,10),ppi),y0+QM(ht,QL(5,10))+QM(QL(18,10),mmp),QM(QL(13,10),mmp),ink);}
  #undef RVIS
  #undef RRECT
}
static void ruleBlade(q32 x,q32 y,q32 w,q32 h,q32 sy0,q32 sh){
  for(int r=0;r<QT(qceil(h));r++){const q32 t=QD((y+QI(r)-sy0),sh),k=QL(8,10)+QM(QL(1,10),qsin(QM(t,M_PI)))+QM(QL(9,100),qexp(QD(QM(-(t-QL(32,100)),(t-QL(32,100))),QL(6,1000))));
    fillRect(x,y+QI(r),w,QI(1),RGBA(QT(mind(QI(255),214*k)),QT(mind(QI(255),217*k)),QT(mind(QI(255),222*k)),QL(96,100)));}
}
static void drawRuleHUD(void){
  if(!ruleOut||gstate!=GS_PLAY||!PL.alive)return;
  const q32 s=UI,w=QI(CW),h=QI(CH);char b[160],r[64];
  if(!msState){txt(aimOK?"F or click: zero end here":"aim at something to measure",w/2,QM(h,QL(52,100))+26*s,RGBA(232,238,244,QL(85,100)),13*s,AL_CENTER);
    txt("G: put the rule away",w/2,QM(h,QL(52,100))+44*s,RGBA(232,238,244,QL(6,10)),11*s,AL_CENTER);return;}
  const q32 len=mind(QM(w,QL(62,100)),780*s),ppi=len/6,ht=QM(ppi,QL(75,100)),x0=w/2-len/2,y0=h-ht-46*s;
  /* the blade */
  fillRect(x0-QI(3),y0-QI(3),len+QI(6),ht+QI(6),RGBA(0,0,0,QL(35,100)));ruleBlade(x0,y0,len,ht,y0,ht);strokeRect(x0,y0,len,ht,QI(1),RGBA(110,112,118,QL(9,10)));
  ruleFace(x0,y0,ppi,ht,x0,x0+len,y0,y0+ht);
  const q32 d=ruleDist(),q=QD(d,RULE_IN),walk=qfloor(q/6-QL(1,1000000000)),pos=q-walk*6,hx=x0+QM(pos,ppi);
  fillRect(hx-QI(1),y0-6*s,QI(2),ht+12*s,RGBA(235,40,30,QL(95,100)));
  /* the loupe: x3 over the 64ths edge around the reading, the reading beside it */
  {const q32 Z=QI(3),lw=mind(280*s,QM(len,QL(4,10))),lh=QM(ht,QL(115,100)),lx=clampd(hx-lw/2,x0,x0+len-lw),ly=y0-lh-14*s;
    const q32 zx0=lx+lw/2-QM(QM(pos,ppi),Z),zy0=ly+lh-3*s-QM(ht,Z);
    fillRect(lx-QI(3),ly-QI(3),lw+QI(6),lh+QI(6),RGBA(0,0,0,QL(45,100)));ruleBlade(lx,ly,lw,lh,zy0,QM(ht,Z));
    ruleFace(zx0,zy0,QM(ppi,Z),QM(ht,Z),lx,lx+lw,ly,ly+lh);
    fillRect(lx+lw/2-QI(1),ly,QI(2),lh,RGBA(235,40,30,QL(95,100)));strokeRect(lx,ly,lw,lh,QI(1),RGBA(200,204,210,QL(8,10)));
    ruleFmt(d,r,sizeof r);const int right=lx+lw/2<w/2;const q32 tx=right?lx+lw+18*s:lx-18*s;
    snprintf(b,sizeof b,"%s",r);txt(b,tx,ly+QM(lh,QL(42,100)),msState==2?HEX(0xffe066):HEX(0xe8eef4),24*s,right?AL_LEFT:AL_RIGHT);
    snprintf(b,sizeof b,"%s mm",qstr(d*1000,1));txt(b,tx,ly+QM(lh,QL(42,100))+22*s,RGBA(232,238,244,QL(85,100)),15*s,right?AL_LEFT:AL_RIGHT);
    if(walk>=QI(1)){snprintf(b,sizeof b,"laid %d\xc3\x97 end to end + %s in",(int)QT(walk),qstr(pos,3));txt(b,tx,ly+QM(lh,QL(42,100))+42*s,RGBA(232,238,244,QL(7,10)),11*s,right?AL_LEFT:AL_RIGHT);}}
  txt(msState==1?"aim at the far end \xc2\xb7 F or click: read it":"F or click: measure again \xc2\xb7 G: put the rule away",w/2,y0+ht+19*s,RGBA(232,238,244,QL(75,100)),12*s,AL_CENTER);
}
static void drawHUD(void){
  const q32 s=UI,w=QI(CW),h=QI(CH);char b[160];
  if(gstate==GS_MENU){snprintf(b,sizeof b,"%s \xc2\xb7 %d\xc3\x97%d \xc2\xb7 %d fps \xc2\xb7 %d tris",MODES[MODE],W,H,fps,triCount);txt(b,w/2,h-12*s,RGBA(230,226,200,QL(6,10)),12*s,AL_CENTER);return;}
  const q32 hv=PL.hurt+(PL.alive&&PL.hp<QI(30)?QL(25,100)+QM(QL(15,100),qsin(gameT*7)):0);
  if(hv>QL(2,100)){const int A=QT((mind(QL(75,100),QM(hv,QL(7,10)))*256));
    for(size_t i=0,n=(size_t)CW*CH;i<n;i++){const int t=vigMap[i];if(t)blendPx(fb+i,(uint32_t)(150+t*10/255)<<16,(A*t)/255);}}
  if(flashT>QL(1,100))fillRect(0,0,w,h,RGBA(255,238,205,mind(QL(8,10),flashT)));
  if(gstate==GS_DEAD){fillRect(0,0,w,h,RGBA(0,0,0,PL.deathT<QL(15,10)?mind(QL(5,10),QM(PL.deathT,QL(4,10))):mind(QI(1),QL(5,10)+QM((PL.deathT-QL(15,10)),QL(75,100)))));
    if(PL.deathT>QL(5,10))txt("DRONED.",w/2,QM(h,QL(42,100)),HEX(0xff5a3c),40*s,AL_CENTER);
    if(PL.deathT>QL(13,10))txt("signal lost\xe2\x80\xa6",w/2,QM(h,QL(42,100))+30*s,HEX(0x9fd8ff),16*s,AL_CENTER);
    return;}
  /* drone detector brackets */
  if(!peace)for(int i=0;i<nDrones;i++){const Drone*d=&drones[i];if(d->dead||d->state==DS_FALL)continue;const q32 dist=hyp3(d->x-CX,d->y-CY,d->z-CZ);if(dist>QI(80))continue;q32 pp[3];if(!projectPt(d->x,d->y,d->z,pp))continue;
    const q32 X=QM(pp[0]/W,w),Y=QM(pp[1]/H,h);if(X<0||X>w||Y<0||Y>h)continue;const q32 r=maxd(9*s,QM(QD(QM(QM(QM(d->cfg->rad,d->cfg->scale),QL(16,10)),FOC),pp[2]),(w/W)));
    const uint32_t col=d->type==DT_FPV?HEX(0xff9a1f):d->type==DT_HEAVY?HEX(0xff2d55):HEX(0xff3b30);bracket(X,Y,r,col);snprintf(b,sizeof b,"%s%dm",d->type==DT_FPV?"FPV ":"",(int)QT(jsround(dist)));txt(b,X,Y+r+13*s,col,11*s,AL_CENTER);}
  /* crosshair */
  const q32 cx=w/2,cy=h/2,a=6*s,bb=maxd(QL(15,10),2*s),gp=5*s;const uint32_t wc=RGBA(255,255,255,QL(85,100));
  fillRect(cx-gp-a,cy-bb/2,a,bb,wc);fillRect(cx+gp,cy-bb/2,a,bb,wc);fillRect(cx-bb/2,cy-gp-a,bb,a,wc);fillRect(cx-bb/2,cy+gp,bb,a,wc);
  if(PL.hitT>0){const uint32_t hc=RGBA(255,90,60,mind(QI(1),PL.hitT*4));const q32 q=7*s,o=13*s,lw=QM(QL(25,10),s);
    thickLine(cx-o,cy-o,cx-o+q,cy-o+q,lw,hc);thickLine(cx+o,cy-o,cx+o-q,cy-o+q,lw,hc);thickLine(cx-o,cy+o,cx-o+q,cy+o-q,lw,hc);thickLine(cx+o,cy+o,cx+o-q,cy+o-q,lw,hc);}
  /* compass */
  const int narrow=QD(QI(CW),UI)<QI(760);const q32 cw=mind(QM(w,(narrow?QL(9,10):QL(52,100))),560*s),c0=w/2,y0=(narrow?104:28)*s,span=QM(M_PI,QL(75,100));
  fillRect(c0-cw/2,y0-14*s,cw,26*s,RGBA(0,0,0,QL(38,100)));
  static const char*CP[8]={"N","NE","E","SE","S","SW","W","NW"};
  for(int deg=0;deg<360;deg+=15){const q32 an=wrapA(deg*M_PI/180-PL.yaw);if(qabs(an)>span/2)continue;const q32 x=c0+QM(QD(an,(span/2)),cw)/2;const int maj=deg%45==0;
    fillRect(x-s,y0-(maj?12:6)*s,2*s,(maj?10:5)*s,maj?HEX(0xffffff):RGBA(255,255,255,QL(45,100)));if(maj)txt(CP[deg/45],x,y0+10*s,deg==0?HEX(0xffd400):HEX(0xdddddd),11*s,AL_CENTER);}
  if(!peace)for(int i=0;i<nDrones;i++){const Drone*d=&drones[i];if(d->dead)continue;const q32 dist=hyp2(d->x-PL.x,d->z-PL.z);if(dist>QI(95))continue;
    const q32 an=wrapA(qatan2(d->x-PL.x,d->z-PL.z)-PL.yaw),x=c0+QM(clampd(QD(an,(span/2)),QI(-1),QI(1)),cw)/2;tri2(x,y0+20*s,5*s,0,d->type==DT_FPV?HEX(0xff9a1f):HEX(0xff3b30));}
  if(OBJ.on){const q32 an=wrapA(qatan2(OBJ.x-PL.x,OBJ.z-PL.z)-PL.yaw),x=c0+QM(clampd(QD(an,(span/2)),QI(-1),QI(1)),cw)/2;tri2(x,y0-18*s,7*s,M_PI,HEX(0x7dff8a));
    snprintf(b,sizeof b,"\xe2\x96\xb6 %s  %dm",OBJ.n,(int)QT(jsround(hyp2(OBJ.x-PL.x,OBJ.z-PL.z))));txt(b,c0,y0+44*s,HEX(0x7dff8a),14*s,AL_CENTER);}
  if(inCh){chHUD(c0,y0,cw,span);goto toasts;}
  if(peace){drawPeaceHUD(c0,y0,cw,span);goto toasts;}
  /* stats */
  snprintf(b,sizeof b,"SCORE %d",(int)QT(qfloor(score)));txt(b,16*s,30*s,HEX(0xffd400),20*s,AL_LEFT);
  {char t[16];fmtTime(t,sizeof t,gameT);snprintf(b,sizeof b,"WAVE %d   %s",wave,t);txt(b,16*s,52*s,HEX(0xe8e4d2),14*s,AL_LEFT);}
  snprintf(b,sizeof b,"DRONES DOWN %d \xc2\xb7 CHECKPOINTS %d",kills,cps);txt(b,16*s,70*s,HEX(0xb9b39a),12*s,AL_LEFT);
  /* status + bars */
  int tracked=0;for(int i=0;i<nDrones;i++){const Drone*d=&drones[i];if(!d->dead&&d->track&&d->state!=DS_FALL&&d->state!=DS_LEAVE)tracked=1;}
  const char*stt=PL.hidden?"HIDDEN":tracked?"SPOTTED":"UNSEEN";const uint32_t stc=PL.hidden?HEX(0x7dff8a):tracked?HEX(0xff3b30):HEX(0xb9b39a);
  b[0]=0;if(PL.inTrench)strcat(b,"TRENCH");if(PL.crouch){if(b[0])strcat(b," \xc2\xb7 ");strcat(b,"CROUCH");}if(PL.exhausted){if(b[0])strcat(b," \xc2\xb7 ");strcat(b,"WINDED");}
  txt(stt,16*s,h-78*s,stc,16*s,AL_LEFT);txt(b,110*s,h-78*s,HEX(0xcfc8a8),12*s,AL_LEFT);
  bar(16*s,h-62*s,220*s,14*s,PL.hp/100,PL.hp>QI(35)?HEX(0x5fd35f):HEX(0xff4433));snprintf(b,sizeof b,"%d",(int)QT(qceil(PL.hp)));txt(b,246*s,h-50*s,HEX(0xe8e4d2),14*s,AL_LEFT);
  bar(16*s,h-38*s,220*s,8*s,PL.stam/100,PL.exhausted?HEX(0x9a7d22):HEX(0xffd400));
  /* ammo */
  const q32 ax=w-20*s,ay=h-24*s;
  for(int i=0;i<6;i++){const q32 x=ax-(6-i)*16*s;fillRect(x,ay-24*s,11*s,24*s,i<PL.ammo?HEX(0xd8382a):RGBA(255,255,255,QL(15,100)));if(i<PL.ammo)fillRect(x,ay-6*s,11*s,6*s,HEX(0xd9b45a));}
  snprintf(b,sizeof b,"+%d",PL.reserve);txt(b,ax,ay-32*s,HEX(0xe8e4d2),16*s,AL_RIGHT);if(PL.reload>0)txt("RELOADING",ax,ay-54*s,HEX(0xffd400),14*s,AL_RIGHT);
  /* warnings */
  int over=0,inc=0;const Drone*fpv=NULL;q32 fd=QHUGE;
  for(int i=0;i<nDrones;i++){const Drone*d=&drones[i];if(d->dead||d->state==DS_FALL)continue;if(d->type!=DT_FPV&&d->aimT>QL(12,100)&&hyp2(d->x-PL.x,d->z-PL.z)<QI(5))over=1;
    if(d->type==DT_FPV&&d->state==DS_ATTACK){const q32 dd=hyp3(d->x-PL.x,d->y-PL.y,d->z-PL.z);if(dd<fd&&dd<QI(70)){fd=dd;fpv=d;}}}
  for(int i=0;i<nMunis;i++){const Muni*m=&munis[i];if(m->hasPred&&hyp2(m->pred[0]-PL.x,m->pred[2]-PL.z)<EXP[m->kind].r)inc=1;}
  const int blink=(QT((gameT*6)))%2;
  if(inc)txt("\xe2\x96\xbc INCOMING \xe2\x80\x94 MOVE! \xe2\x96\xbc",w/2,QM(h,QL(3,10)),blink?HEX(0xff3b30):HEX(0xffffff),26*s,AL_CENTER);else if(over)txt("DRONE OVERHEAD",w/2,QM(h,QL(3,10)),HEX(0xff9a1f),22*s,AL_CENTER);
  if(fpv){snprintf(b,sizeof b,"FPV INBOUND %dm",(int)QT(jsround(fd)));txt(b,w/2,QM(h,QL(3,10))+30*s,blink?HEX(0xff9a1f):HEX(0xffd400),20*s,AL_CENTER);
    const q32 an=wrapA(qatan2(fpv->x-PL.x,fpv->z-PL.z)-PL.yaw);tri2(cx+QM(qsin(an)*80,s),cy-QM(qcos(an)*80,s),12*s,an,HEX(0xff9a1f));}
  toasts:
  drawRuleHUD();
  /* toasts */
  for(int i=0;i<nToasts;i++){gAlpha=mind(QI(1),QD(toasts[i].t,QL(4,10)));txt(toasts[i].s,w/2,QM(h,QL(64,100))+i*24*s,toasts[i].c,17*s,AL_CENTER);gAlpha=QI(1);}
  if(gameT<QI(14)&&PL.inTrench)txt("In a trench: SPACE against the wall to climb out",w/2,QM(h,QL(78,100)),HEX(0xe8e4d2),14*s,AL_CENTER);
  snprintf(b,sizeof b,"%s %d\xc3\x97%d \xc2\xb7 %dfps \xc2\xb7 %d tris \xc2\xb7 [1-5] renderer  [ ] res  V cam  P peace  M mute",MODES[MODE],W,H,fps,triCount);
  txt(b,w/2,h-8*s,RGBA(230,226,200,QL(5,10)),11*s,AL_CENTER);
}

/* ---------------- menu / pause / death card (the HTML overlay) ---------------- */
static int ovVisible=1,ovKind=OV_MENU;
enum{B_MODE0,B_MODE1,B_MODE2,B_MODE3,B_MODE4,B_RESM,B_RESP,B_GO,B_COUNT};
static struct{q32 x,y,w,h;int on;}btn[B_COUNT];
static int mouseX=-1,mouseY=-1;
static int btnHover(int i){return btn[i].on&&QI(mouseX)>=btn[i].x&&QI(mouseX)<btn[i].x+btn[i].w&&QI(mouseY)>=btn[i].y&&QI(mouseY)<btn[i].y+btn[i].h;}
/* rich text: '*' toggles the highlight colour; wraps on spaces at maxW and centres each line */
static q32 richText(const char*src,q32 cx,q32 y,q32 size,q32 lh,q32 maxW,uint32_t col,uint32_t hi,int draw){
  char words[64][48];int wcol[64],nw=0;int on=0;const char*p=src;
  while(*p&&nw<64){while(*p==' ')p++;if(!*p)break;int n=0,c=on;while(*p&&*p!=' '){if(*p=='*'){on=!on;if(!n)c=on;p++;continue;}if(n<47)words[nw][n++]=*p;p++;}
    words[nw][n]=0;wcol[nw]=c;if(n)nw++;}
  const q32 adv=pfAdv(size);int i=0;q32 yy=y;
  while(i<nw){int j=i;q32 lw=u8len(words[i])*adv;while(j+1<nw&&lw+(1+u8len(words[j+1]))*adv<=maxW){lw+=(1+u8len(words[j+1]))*adv;j++;}
    if(draw){q32 x=cx-lw/2;for(int k=i;k<=j;k++){textBold=wcol[k];drawText(words[k],x,yy+lh/2+QM(size,QL(32,100)),wcol[k]?hi:col,size,0);x+=(u8len(words[k])+1)*adv;}textBold=1;}
    yy+=lh;i=j+1;}
  return yy-y;
}
static q32 buttonW(const char*s,q32 fs,q32 padx,q32 m){return textW(s,fs,0)+QM(padx*2,m)+4*m;}
static void drawButton(int id,q32 x,q32 y,q32 w,q32 h,const char*label,q32 fs,int sel,q32 m){
  btn[id].x=x;btn[id].y=y;btn[id].w=w;btn[id].h=h;btn[id].on=1;const int hv=btnHover(id);
  uint32_t bg=HEX(0x232821),fg=HEX(0xe8e4d2),bd=HEX(0x4a523c);
  if(sel){bg=HEX(0xffd400);fg=HEX(0x111111);bd=HEX(0xffd400);}else if(hv){bd=HEX(0xffd400);fg=HEX(0xffd400);}
  if(id==B_GO){bg=hv?HEX(0xffd400):HEX(0x0057b7);bd=HEX(0xffd400);fg=hv?HEX(0x0b0d0e):HEX(0xffffff);}
  fillRect(x,y,w,h,bg);strokeRect(x+m,y+m,w-2*m,h-2*m,2*m,bd);
  drawText(label,x+(w-textW(label,fs,0))/2,y+h/2+QM(fs,QL(32,100)),fg,fs,0);
}
static q32 menuLayout(q32 m,int draw){
  const q32 boxW=mind(660*m,QI(CW)-24*m),innerW=boxW-48*m,bx=(QI(CW)-boxW)/2;q32 y=0;char b[160];
  static q32 boxH=0;const q32 by=(QI(CH)-boxH)/2;const q32 cx=QD(QI(CW),QI(2));
  if(draw){
    /* box-shadow: 0 0 0 2px #000, 8px 8px 0 rgba(0,0,0,.5) -- both only outside the card */
    fillRect(bx+boxW,by+8*m,8*m,boxH,RGBA(0,0,0,QL(5,10)));fillRect(bx+8*m,by+boxH,boxW-8*m,8*m,RGBA(0,0,0,QL(5,10)));
    fillRect(bx-2*m,by-2*m,boxW+4*m,2*m,HEX(0x000000));fillRect(bx-2*m,by+boxH,boxW+4*m,2*m,HEX(0x000000));
    fillRect(bx-2*m,by,2*m,boxH,HEX(0x000000));fillRect(bx+boxW,by,2*m,boxH,HEX(0x000000));
    fillRect(bx,by,boxW,boxH,RGBA(12,15,14,QL(88,100)));strokeRect(bx+m,by+m,boxW-2*m,boxH-2*m,2*m,HEX(0x3a3f2e));
  }
  y+=20*m;
  {const q32 hs=QM(clampd(QM(QD(QI(CW),m),QL(1,10)),QI(40),QI(78)),m),ls=4*m,tw=textW("BADABOOM",hs,ls),x=cx-tw/2+ls/2,base=by+y+QM(hs,QL(78,100));
    if(draw){drawText("BADABOOM",x+8*m,base+8*m,HEX(0x000000),hs,ls);drawText("BADABOOM",x+4*m,base+4*m,HEX(0x0057b7),hs,ls);drawText("BADABOOM",x,base,HEX(0xffd400),hs,ls);}
    y+=hs;}
  y+=12*m;
  {const q32 fs=14*m,ls=1*m;const char*sub="STEPPE RUN \xc2\xb7 a software-rendered drone dodger";const q32 tw=textW(sub,fs,ls);
    if(draw){textBold=0;drawText(sub,cx-tw/2+ls/2,by+y+QM(fs,QL(95,100)),HEX(0xcfc8a8),fs,ls);textBold=1;}y+=QM(fs,QL(115,100));}
  if(ovKind==OV_MENU)y+=14*m;
  else{
    y+=14*m;const q32 big=QM(clampd(QM(QD(QI(CW),m),QL(7,100)),QI(32),QI(46)),m),lh=QM(big,QL(17,10)),ls=3*m;const char*t=ovKind==OV_PAUSE?"PAUSED":"DRONED.";const uint32_t c=ovKind==OV_PAUSE?HEX(0xffd400):HEX(0xff5a3c);
    if(draw){const q32 tw=textW(t,big,ls),x=cx-tw/2+ls/2,base=by+y+lh/2+QM(big,QL(32,100));drawText(t,x+3*m,base+3*m,HEX(0x000000),big,ls);drawText(t,x,base,c,big,ls);}
    y+=lh;
    if(ovKind==OV_DEAD){const q32 fs=16*m,lh2=QM(fs,QL(17,10));char t1[16];fmtTime(t1,sizeof t1,gameT);
      snprintf(b,sizeof b,"Survived *%s* \xc2\xb7 Checkpoints *%d* \xc2\xb7 Drones downed *%d*",t1,cps,kills);y+=richText(b,cx,by+y,fs,lh2,innerW,HEX(0xf2efe4),HEX(0xffd400),draw);
      snprintf(b,sizeof b,"Score *%d* \xc2\xb7 Best *%d*",(int)QT(qfloor(score)),best);y+=richText(b,cx,by+y,fs,lh2,innerW,HEX(0xf2efe4),HEX(0xffd400),draw);
}
    y+=8*m;
  }
  /* renderer row */
  {const q32 fs=13*m,bh=40*m,gap=6*m;const char*lab[NMODES]={"1 VIRTUA","2 QUAKE","3 VECTOR","4 LUSH","5 RAYTRACE"};q32 tw=textW("Renderer",fs,0)+6*m;
    for(int i=0;i<NMODES;i++)tw+=gap+buttonW(lab[i],fs,QI(11),m);
    q32 x=cx-tw/2;
    if(draw){textBold=0;drawText("Renderer",x,by+y+bh/2+QM(fs,QL(32,100)),HEX(0x8f9a7a),fs,0);textBold=1;}x+=textW("Renderer",fs,0)+6*m;
    for(int i=0;i<NMODES;i++){x+=gap;const q32 bw=buttonW(lab[i],fs,QI(11),m);if(draw)drawButton(B_MODE0+i,x,by+y,bw,bh,lab[i],fs,MODE==i,m);else{btn[B_MODE0+i].on=0;}x+=bw;}
    y+=bh+8*m;}
  /* resolution row */
  {const q32 fs=13*m,bh=40*m,gap=6*m,mb=buttonW("\xe2\x88\x92",fs,QI(11),m),spanW=96*m;snprintf(b,sizeof b,"%d\xc3\x97%d",W,H);
    const q32 tw=textW("Resolution",fs,0)+6*m+gap+mb+gap+maxd(spanW,textW(b,fs,0))+gap+mb;q32 x=cx-tw/2;
    if(draw){textBold=0;drawText("Resolution",x,by+y+bh/2+QM(fs,QL(32,100)),HEX(0x8f9a7a),fs,0);textBold=1;}x+=textW("Resolution",fs,0)+6*m+gap;
    if(draw)drawButton(B_RESM,x,by+y,mb,bh,"\xe2\x88\x92",fs,0,m);
    x+=mb+gap;
    const q32 sw=maxd(spanW,textW(b,fs,0));if(draw){textBold=0;drawText(b,x+(sw-textW(b,fs,0))/2,by+y+bh/2+QM(fs,QL(32,100)),HEX(0xf2efe4),fs,0);textBold=1;}x+=sw+gap;
    if(draw)drawButton(B_RESP,x,by+y,mb,bh,"+",fs,0,m);
    y+=bh;}
  y+=14*m;
  {const q32 fs=22*m;const char*t=ovKind==OV_MENU?"\xe2\x96\xb6 DEPLOY":ovKind==OV_PAUSE?"\xe2\x96\xb6 RESUME":"\xe2\x96\xb6 REDEPLOY";const q32 bw=buttonW(t,fs,QI(34),m),bh=QM(fs,QL(115,100))+28*m;
    if(draw)drawButton(B_GO,cx-bw/2,by+y,bw,bh,t,fs,0,m);
    y+=bh+6*m;}
  y+=10*m;
  {const q32 fs=QM(QL(125,10),m),lh=QM(fs,QL(175,100));
    y+=richText("*WASD* move \xc2\xb7 *MOUSE* look \xc2\xb7 *SHIFT* sprint \xc2\xb7 *SPACE* jump / climb out \xc2\xb7 *C* crouch",cx,by+y,fs,lh,innerW,HEX(0xb9b39a),HEX(0xffd400),draw);
    y+=richText("*CLICK* or *F* shotgun \xc2\xb7 *R* reload \xc2\xb7 *V* 1st/3rd person \xc2\xb7 *1\xe2\x80\x93" "5* renderer \xc2\xb7 *[ ]* resolution \xc2\xb7 *M* mute",cx,by+y,fs,lh,innerW,HEX(0xb9b39a),HEX(0xffd400),draw);
    y+=richText("*P* peace mode: the drones leave, the dachas bloom \xc2\xb7 *F* use \xc2\xb7 *R* eat",cx,by+y,fs,lh,innerW,HEX(0xb9b39a),HEX(0xffd400),draw);
    y+=richText("*ESC* pause \xc2\xb7 *F11* fullscreen \xc2\xb7 *F12* screenshot \xc2\xb7 *CTRL+Q* quit",cx,by+y,fs,lh,innerW,HEX(0xb9b39a),HEX(0xffd400),draw);}
  y+=10*m;
  {const q32 fs=13*m,lh=QM(fs,QL(16,10));
    y+=richText("Listen for the buzz. When a drone parks overhead and a red ring hits the dirt, *change direction* \xe2\x80\x94 it leads your run.",cx,by+y,fs,lh,innerW,HEX(0x9aa585),HEX(0xffd400),draw);
    y+=richText("Tree lines and dugouts hide you. Trenches stop shrapnel. Reach the green smoke.",cx,by+y,fs,lh,innerW,HEX(0x9aa585),HEX(0xffd400),draw);}
  y+=20*m;
  boxH=y;return y;
}
static void drawOverlay(void){
  /* radial-gradient(ellipse at center, rgba(0,0,0,.1), rgba(0,0,0,.62)) */
  for(size_t i=0,n=(size_t)CW*CH;i<n;i++)blendPx(fb+i,0,ovMap[i]);
  q32 m=maxd(QL(6,10),UI);
  for(int it=0;it<3;it++){const q32 hgt_=menuLayout(m,0);if(hgt_<=CH*QL(96,100))break;m=QM(m,QD(CH*QL(96,100),hgt_));}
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
static q32 fpsCap=QI(60);
#define SENS QL(22,10000)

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
#define XK_F12 0xffc9
static int shotReq;   /* 1: F12 pressed, 2: Shift+F12 (no HUD); shotSave below */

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
  CW=w;CH=h;UI=maxd(QL(78,100),mind(QD(QI(CW),QI(1280)),QD(QI(CH),QI(720))));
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
static void setMode(int m){MODE=m;rtHistOK=0;char b[48];toastDrop(NULL," RENDERER");snprintf(b,sizeof b,"%s RENDERER",MODES[m]);toast(b,0xff9fd8ff,QL(14,10));}
static void changeRes(int d){resIdx=clampi(resIdx+d,0,(int)(sizeof RES/sizeof RES[0])-1);setRes();rebuildUpscale();char b[48];snprintf(b,sizeof b,"RESOLUTION %d\xc3\x97%d",W,H);toastDrop("RESOLUTION ",NULL);toast(b,0xff9fd8ff,QL(12,10));}
static void showOverlay(int kind){ovKind=kind;ovVisible=1;}
static void hideOverlay(void){ovVisible=0;for(int i=0;i<B_COUNT;i++)btn[i].on=0;}
static void pauseGame(void){if(gstate!=GS_PLAY)return;gstate=GS_PAUSE;showOverlay(OV_PAUSE);mouseHeld=0;audioSuspend(1);releaseMouse();}
static void goAction(void){
  audioInit();
  if(ovKind==OV_PAUSE){gstate=GS_PLAY;audioSuspend(0);}
  else{resetGame();gstate=GS_PLAY;char b[96];snprintf(b,sizeof b,"OBJECTIVE: %s \xe2\x80\x94 follow the green smoke",OBJ.n);toast(b,0xff7dff8a,QI(4));}
  hideOverlay();grabMouse();
}
static void clickMenu(int x,int y){
  mouseX=x;mouseY=y;
  for(int i=0;i<B_COUNT;i++)if(btnHover(i)){
    if(i<=B_MODE4)setMode(i-B_MODE0);else if(i==B_RESM)changeRes(-1);else if(i==B_RESP)changeRes(1);else if(i==B_GO)goAction();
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
    case '1':case '2':case '3':case '4':case '5':setMode((int)(ks-'1'));break;
    case '[':changeRes(-1);break;case ']':changeRes(1);break;
    case 'v':if(!rep)thirdPerson=!thirdPerson;break;
    case 'm':if(!rep)toggleMute();break;
    case 'c':if(!rep&&gstate==GS_PLAY)PL.crouch=!PL.crouch;break;
    case 'r':if(gstate==GS_PLAY){if(peace){if(!rep)peaceEat();}else startReload();}break;
    case ' ':if(!rep)PL.jumpBuf=QL(18,100);break;
    case XK_Return:case XK_KP_Enter:if(gstate!=GS_PLAY&&ovVisible)goAction();break;
    case 'p':if(!rep&&gstate==GS_PLAY)togglePeace();break;
    case 'g':if(!rep&&gstate==GS_PLAY&&PL.alive)ruleToggle();break;
    case XK_Escape:if(gstate==GS_PLAY)pauseGame();break;
    case XK_F11:if(!rep)toggleFullscreen();break;
    case XK_F12:if(!rep)shotReq=(K[KC_LSHIFT]||K[KC_RSHIFT])?2:1;break;   /* screenshot: F12 as you see it, Shift+F12 without the HUD */
  }
}
static void mouseMotion(int x,int y,uint16_t seq){
  if(gstate!=GS_PLAY||!grabbed){mouseX=x;mouseY=y;return;}
  if(warpPending){/* events generated after the server ran our warp carry its sequence number or later */
    if((int16_t)(uint16_t)(seq-warpSeq)>=0){warpPending=0;lastMX=CW/2;lastMY=CH/2;}}
  const int dx=x-lastMX,dy=y-lastMY;lastMX=x;lastMY=y;
  PL.yaw+=dx*SENS;PL.pitch-=dy*SENS;PL.pitch=clampd(PL.pitch,-QL(145,100),QL(145,100));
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
/* ---- screenshots (F12): an uncompressed PNG of the window, written with no library ----
 * stored deflate blocks, so the file is about 3 bytes a pixel; ~/Pictures if it exists, else the current directory */
static uint32_t shotCrcT[256];
static uint32_t shotCrc(uint32_t c,const uint8_t*b,size_t n){
  if(!shotCrcT[1])for(uint32_t i=0;i<256;i++){uint32_t v=i;for(int k=0;k<8;k++)v=v&1?0xedb88320u^(v>>1):v>>1;shotCrcT[i]=v;}
  c=~c;for(size_t i=0;i<n;i++)c=shotCrcT[(c^b[i])&255]^(c>>8);return ~c;}
static void shotBE(uint8_t*o,uint32_t v){o[0]=(uint8_t)(v>>24);o[1]=(uint8_t)(v>>16);o[2]=(uint8_t)(v>>8);o[3]=(uint8_t)v;}
static int shotChunk(FILE*f,const char*type,const uint8_t*d,uint32_t n){
  uint8_t h[8];shotBE(h,n);memcpy(h+4,type,4);uint32_t c=shotCrc(0,h+4,4);if(n)c=shotCrc(c,d,n);uint8_t t[4];shotBE(t,c);
  return fwrite(h,1,8,f)==8&&(!n||fwrite(d,1,n,f)==n)&&fwrite(t,1,4,f)==4;}
static int shotPNG(const char*path,const uint32_t*px,int w,int h){
  const size_t row=(size_t)w*3+1,raw=row*(size_t)h,nb=(raw+65534)/65535,zn=2+raw+nb*5+4;
  uint8_t*z=malloc(zn);if(!z)return 0;
  size_t o=0;z[o++]=0x78;z[o++]=0x01;uint32_t s1=1,s2=0;size_t left=raw,blk=0;int y=0,x=-1;   /* x=-1: the row's filter byte (0, none) */
  while(left){const size_t n=left<65535?left:65535;left-=n;
    z[o++]=left?0:1;z[o++]=(uint8_t)n;z[o++]=(uint8_t)(n>>8);z[o++]=(uint8_t)~n;z[o++]=(uint8_t)(~n>>8);
    for(size_t i=0;i<n;i++){uint8_t b;
      if(x<0){b=0;x=0;blk=0;}
      else{const uint32_t p=px[(size_t)y*w+x];b=(uint8_t)(blk==0?p>>16:blk==1?p>>8:p);if(++blk==3){blk=0;if(++x==w){x=-1;y++;}}}
      z[o++]=b;s1=(s1+b)%65521;s2=(s2+s1)%65521;}}
  shotBE(z+o,(s2<<16)|s1);o+=4;
  FILE*f=fopen(path,"wb");if(!f){free(z);return 0;}
  static const uint8_t sig[8]={137,80,78,71,13,10,26,10};uint8_t ih[13];shotBE(ih,(uint32_t)w);shotBE(ih+4,(uint32_t)h);ih[8]=8;ih[9]=2;ih[10]=ih[11]=ih[12]=0;
  int ok=fwrite(sig,1,8,f)==8&&shotChunk(f,"IHDR",ih,13)&&shotChunk(f,"IDAT",z,(uint32_t)o)&&shotChunk(f,"IEND",NULL,0);
  ok=fclose(f)==0&&ok;free(z);return ok;}
static void shotSave(void){
  const int clean=shotReq==2;shotReq=0;
  const char*home=getenv("HOME");char dir[400];snprintf(dir,sizeof dir,"%s/Pictures",home?home:".");if(!home||access(dir,W_OK))snprintf(dir,sizeof dir,".");
  const time_t now=time(NULL);struct tm tm;localtime_r(&now,&tm);char stamp[32];strftime(stamp,sizeof stamp,"%Y-%m-%d-%H%M%S",&tm);
  char path[512];snprintf(path,sizeof path,"%s/badaboom-%s.png",dir,stamp);
  for(int i=2;i<100&&!access(path,F_OK);i++)snprintf(path,sizeof path,"%s/badaboom-%s-%d.png",dir,stamp,i);
  char b[600];
  if(shotPNG(path,fb,CW,CH)){const size_t hl=home?strlen(home):0;const int tilde=hl&&!strncmp(path,home,hl);snprintf(b,sizeof b,"%s SAVED: %s%s",clean?"SCREENSHOT (NO HUD)":"SCREENSHOT",tilde?"~":"",path+(tilde?hl:0));toast(b,0xffe8e4d2,QI(3));}
  else{snprintf(b,sizeof b,"COULDN'T SAVE THE SCREENSHOT: %s",strerror(errno));toast(b,0xffff6a5a,QI(3));}}

static void bestPath(char*o,size_t n,int alt){
  const char*home=getenv("HOME");if(!home)home=".";const char*xdg=getenv("XDG_DATA_HOME");
  if(alt)snprintf(o,n,"%s/.badaboom_best",home);
  else if(xdg&&*xdg)snprintf(o,n,"%s/badaboom_best",xdg);else snprintf(o,n,"%s/.local/share/badaboom_best",home);
}
static void loadBest(void){for(int alt=0;alt<2;alt++){char p[512];bestPath(p,sizeof p,alt);FILE*f=fopen(p,"r");if(f){int v=0;if(fscanf(f,"%d",&v)==1&&v>best)best=v;fclose(f);}}}
static void saveBest(void){for(int alt=0;alt<2;alt++){char p[512];bestPath(p,sizeof p,alt);FILE*f=fopen(p,"w");if(f){fprintf(f,"%d\n",best);fclose(f);return;}}}

static void update(q32 dt){
  if(gstate==GS_PAUSE)return;
  if(gstate==GS_PLAY){
    gameT+=dt;if(!inCh)updateConceal();updatePlayer(dt);weapon(dt);if(inCh)chUpdate(dt);else if(peace){updatePeace(dt);sgUpdate(dt);tgUpdate(dt);}else director(dt);
    if(PL.alive&&!peace)score+=dt*wave;
    if(PL.alive&&PL.hp<QI(30)){hbT-=dt;if(hbT<=0){hbT=QL(85,100);sndTone(0,QL(12,100),OSC_SINE,QI(60),QI(45),QL(2,10),0,0);sndTone(QL(18,100),QL(12,100),OSC_SINE,QI(55),QI(40),QL(14,100),0,0);}}
    ambT-=dt;if(ambT<=0&&!peace){ambT=rnd(QI(5),QI(13));sndExplosion(rnd(QI(300),QI(900)),rnd(QI(-1),QI(1)),rnd(QL(8,10),QL(16,10)));}
  }else if(gstate==GS_DEAD){PL.deathT+=dt;if(PL.deathT>QL(22,10)&&!deadShown)droneToPeace();}
  else if(gstate==GS_MENU){menuT+=dt;menuDemo(dt);}
  updateDrones(dt);updateMunis(dt);updateParts(dt);updateObjective(dt);
  shake=maxd(0,shake-QM(dt,QL(22,10)));flashT=maxd(0,flashT-QM(dt,QL(25,10)));PL.hurt=maxd(0,PL.hurt-QM(dt,QL(9,10)));PL.hitT=maxd(0,PL.hitT-dt);PL.landDip=maxd(0,PL.landDip-QM(dt,QL(15,10)));
  int j=0;for(int i=0;i<nToasts;i++){toasts[i].t-=dt;if(toasts[i].t>0)toasts[j++]=toasts[i];}nToasts=j;
  updateVoices();
}
static q32 nowS(void){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return QI(t.tv_sec)+(((q32)t.tv_nsec<<32)/1000000000);}
static void usage(void){
  puts("usage: badaboom [--fullscreen] [--size WxH] [--res 160|240|320|400|480|640|800] [--renderer 1-5] [--fps N (0 = uncapped)]");
}
int main(int argc,char**argv){
  for(int i=1;i<argc;i++){
    if(!strcmp(argv[i],"--fullscreen")||!strcmp(argv[i],"-f"))wantFullscreen=1;
    else if(!strcmp(argv[i],"--size")&&i+1<argc){int w,h;if(sscanf(argv[++i],"%dx%d",&w,&h)==2&&w>=160&&h>=120){CW=w;CH=h;}}
    else if(!strcmp(argv[i],"--res")&&i+1<argc){const int v=atoi(argv[++i]);for(int k=0;k<(int)(sizeof RES/sizeof RES[0]);k++)if(RES[k]==v)resIdx=k;}
    else if(!strcmp(argv[i],"--renderer")&&i+1<argc){MODE=clampi(atoi(argv[++i])-1,0,NMODES-1);}
    else if(!strcmp(argv[i],"--fps")&&i+1<argc){fpsCap=qatof(argv[++i]);}
    else{usage();return strcmp(argv[i],"--help")&&strcmp(argv[i],"-h")?2:0;}
  }
  {struct timespec t;clock_gettime(CLOCK_REALTIME,&t);rndState^=(uint64_t)t.tv_nsec*0x9E3779B97F4A7C15ull^(uint64_t)t.tv_sec;if(!rndState)rndState=1;for(int i=0;i<8;i++)frand();}
  qInit();genTextures();fontInit();
  if(!initX())return 1;
  genSky();buildMeshes();genWorld();genLushWater();memcpy(hgt0,hgt,sizeof hgt);memcpy(ctype0,ctype,sizeof ctype);resetGame();gstate=GS_MENU;showOverlay(OV_MENU);
  loadBest();
  q32 last=nowS(),fpsAcc=0,next=last;int fpsN=0;
  while(running){
    pollEvents();processEvents();if(!running)break;
    const q32 t=nowS();q32 dt=t-last;last=t;if(!(dt>0))dt=QL(16,1000);if(dt>QL(5,100))dt=QL(5,100);lastDt=dt;
    fpsAcc+=dt;fpsN++;if(fpsAcc>QL(5,10)){fps=QT(jsround(QD(QI(fpsN),fpsAcc)));fpsAcc=0;fpsN=0;}
    if(gstate!=GS_PAUSE)lushT+=dt;
    update(dt);
    render3D();
    waitShm();
    for(int y=0;y<CH;y++){const uint32_t*src=pix+(size_t)upY[y]*W;uint32_t*dst=fb+(size_t)y*CW;for(int x=0;x<CW;x++)dst[x]=src[upX[x]];}
    if(shotReq==2)shotSave();
    drawHUD();
    if(ovVisible)drawOverlay();
    if(shotReq)shotSave();
    present();
    if(fpsCap>0){next+=QD(QI(1),fpsCap);const q32 now=nowS();if(next<now-QL(1,10))next=now;
      if(next>now){struct timespec ts;q32 d=next-now;ts.tv_sec=QT(d);ts.tv_nsec=QT((QM((d-QI(ts.tv_sec)),QHUGE)));nanosleep(&ts,NULL);}}
  }
  releaseMouse();waitShm();shmFree();audioShutdown();
  xcb_disconnect(xc);
  return 0;
}
