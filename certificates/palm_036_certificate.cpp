// Integer interval certificate for the triple-pattern score.
// Build with g++ -std=c++17 -O3 -fsanitize=undefined -fno-sanitize-recover=all
// Keep assertions enabled. No floating-point functions are used.
#ifdef NDEBUG
#error Keep assertions enabled
#endif
#include <algorithm>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <climits>
#include <vector>
using namespace std;
using I=long long;
using Wide=__int128;
constexpr I U=1000000000000LL, MILLI=U/1000, cap=800*MILLI;
constexpr int K=2000, T=10000, sub=2;
constexpr I dt=U/T;
constexpr int A=2*K, B=A+6*500, C=B+32*40, N=C+88*10;
static_assert(U%T==0&&T%1000==0&&U%K==0&&K%100==0);
// Codegree nodes have spacings 1/K, 1/500, 1/40, 1/10.
// Indices A, B, C, N correspond to codegrees 2, 8, 40, 128.
I x[N+1],step[N+1],ph[N+1];
inline I ceildiv(I a,I b){assert(a>=0&&b>0);return (a+b-1)/b;}
inline I down(I a,I b){assert(a>=0&&b>=0);Wide r=Wide(a)*b/U;assert(r<=LLONG_MAX);return (I)r;}
inline I up(I a,I b){assert(a>=0&&b>=0);Wide r=(Wide(a)*b+U-1)/U;assert(r<=LLONG_MAX);return (I)r;}
inline I du(I a,I b){assert(a>=0&&b>0);Wide r=(Wide(a)*U+b-1)/b;assert(r<=LLONG_MAX);return (I)r;}
inline I dl(I a,I b){assert(a>=0&&b>0);return (I)(Wide(a)*U/b);}
inline I nz(I v){return max(0LL,v);}
inline int ceilindex(I z){
 assert(z>=0);
 if(z<=2*U)return ceildiv(z,U/K);
 if(z<=8*U)return A+ceildiv(z-2*U,U/500);
 if(z<=40*U)return B+ceildiv(z-8*U,U/40);
 if(z<=128*U)return C+ceildiv(z-40*U,U/10);
 return N+1;
}
// e^(-z) enclosure. Taylor polynomials of degrees three and four on [0,1].
I ex(I z,bool upper){
 assert(z>=0&&z<=512*U);
 I y=upper?z/512:ceildiv(z,512);
 I v=upper ? U-y+ceildiv(up(y,y),2)-down(y,down(y,y))/6+ceildiv(up(up(y,y),up(y,y)),24)
           : U-y+down(y,y)/2-ceildiv(up(y,up(y,y)),6);
 assert(v>=0);
 for(int i=0;i<9;i++)v=upper?up(v,v):down(v,v);
 return v;
}
// right endpoint, g, y, c, b0, d, B_w, tau, all in thousandths
constexpr int par[][8]={
{100,521,877,1017,889,363,3300,1480},
{150,456,860,1022,680,350,3349,1140},
{200,398,835,1018,525,326,3402,1040},
{250,336,805,1002,480,297,3454,990},
{300,280,780,981,467,280,3500,980},
{350,228,748,945,464,246,3541,1000},
{400,182,730,932,464,237,3581,1000},
{450,143,712,922,465,227,3618,1000},
{500,111,697,920,463,221,3646,1000},
{550,86,680,911,448,209,3664,1000},
{600,66,666,910,428,204,3678,1000},
{650,51,653,910,398,200,3692,1000},
{700,39,635,900,351,188,3710,1000},
{800,26,618,902,288,183,3726,1000},
{950,13,593,916,190,178,3726,1000},
{1100,0,560,927,96,168,3716,1000},
{1300,0,530,947,0,161,3709,1000},
{1550,0,505,967,0,151,3708,1000},
{1900,0,496,986,0,136,3710,1000}};
constexpr int P=sizeof(par)/sizeof(par[0]);
const I knots[]={0,100,200,300,400,500,600,700,800,1000,1500,2000,3000,4000};
const I phi[]={0,0,29,642,988,1000,803,572,483,738,681,549,275,0};
// Two subintervals per time block. keep[] bounds exp(-t A) from below.
// bl[] bounds exp(-4 t l/5) from above. vl and vu enclose the integral
// of the matching prefactor times the tangent intercept, cu bounds the
// integral with twice the absolute slope in place of the intercept.
struct Match{
 I vl=0,vu=0,cu=0,d=0,y=0;
 I keep[N+2]={},bl[N+1]={};
} ma[P*sub];
// plus and minus enclose the coefficients in the wedge credit before
// the positive part. The argument is the sum of the three codegrees.
struct Wedge{
 I tau,sy;
 I plus[N+2]={},minus[N+2]={};
} we[P];
// Factor a pair weight as F(k) times f[r] in the current block.
// r=0 for k<=2, F=min(k,0.8), f[0]=1. On the large side F=1, f[1]=tau.
// a,b,c are the integrated gain coefficients of 1,L,max(l,m)^2.
struct Dterm{
 I a[N+2]={},b[N+2]={},c[N+2]={},cost[N+1]={},unary=0,pair[2]={};
} rr[2];
I base[N+1],starcost[N+1],tail[N+1],tailinf=0,offset=0;
// The last array entry N+1 in gain tables stays zero. This allows a
// positive contribution to be discarded at very large exponent arguments.
void build(){
 const I s=30*MILLI;
 I sw=down(s,ex(up(s,s)/2,false));
 for(int i=0;i<=N;i++){
   if(i){step[i]=i<=A?U/K:i<=B?U/500:i<=C?U/40:U/10;x[i]=x[i-1]+step[i];}
   assert(i==ceilindex(x[i]));
   base[i]=U-du(ex(down(sw,x[i]),true),U-up(s,s));
   if(x[i]<4*U){
     int j=1;while(knots[j]*MILLI<x[i])++j;
     I l=knots[j-1]*MILLI,h=knots[j]*MILLI;
     ph[i]=(I)((Wide(h-x[i])*phi[j-1]*MILLI+Wide(x[i]-l)*phi[j]*MILLI)/(h-l));
   }
 }
 int start=T*3/100;
 for(int m=0;m<P;m++){
   int end=par[m][0]*T/1000;
   assert((end-start)%sub==0);
   I g=par[m][1]*MILLI,y=par[m][2]*MILLI,c=par[m][3]*MILLI,sy=par[m][4]*MILLI,d=par[m][5]*MILLI,Bw=par[m][6]*MILLI,tau=par[m][7]*MILLI;
   assert(tau>=cap&&tau<2*U&&12*up(up(end*dt,g),tau)<=U&&2*up(up(end*dt,g),c)<U&&Bw>=3*U&&sy<=U);
   auto &w=we[m];w.tau=tau;w.sy=sy;
   I f[2]={U,tau};
   for(int si=0;si<sub;si++){
     auto &a=ma[m*sub+si];a.d=d;a.y=y;
     int left=start+(end-start)*si/sub,right=start+(end-start)*(si+1)/sub;
     for(int i=0;i<=N;i++){
       a.keep[i]=ex(up(right*dt,x[i]),false);
       a.bl[i]=ex(down(4*left*dt/5,x[i]),true);
     }
     for(int j=left;j<right;j++){
       I l=j*dt,h=l+dt,ll=down(l,l),hh=up(h,h);
       I prelo=down(l,ex(ceildiv(7*hh,3)+up(h,c),false))/2;
       I prehi=ceildiv(up(h,ex(7*ll/3+down(l,c),true)),2);
       I ch=up(c,h),cl=down(c,l);
       I al=U+cl-up(2*g,up(ch,ch)),ah=U+ch-down(2*g,down(cl,cl));
       I bh=up(h,U+2*g-down(2*g,cl));
       assert(0<=al&&al<=ah);
       a.vl+=down(prelo,al)/T;a.vu+=ceildiv(up(prehi,ah),T);
       a.cu+=ceildiv(up(prehi,2*bh),T);
       if(!g&&!sy)continue;
       I gg=up(4*g,g);
       offset+=ceildiv(up(gg,up(h,hh)),T);
       for(int r=0;r<2;r++){
         auto &u=rr[r];u.unary+=ceildiv(up(up(gg,3*hh),f[r]),2*T);
         for(int e=0;e<2;e++)u.pair[e]+=ceildiv(up(up(gg,h),up(f[r],f[e])),T);
       }
       I swl=down(l,ex(ceildiv(hh,2),false));
       I pp=down(4*g,ex(ceildiv(3*hh,2),false)),cc=gg;
       I h0l=U-4*up(up(h,g),tau),h0u=U-4*down(down(l,g),tau);
       I wp=down(h0l,ex(2*hh+up(h,Bw),false));
       I wn=up(h0u,ex(2*ll+down(l,Bw),true));
       I wm=up(up(8*g,h),ex(2*ll+down(l,Bw),true));
       I te=up(h0u,ex(2*ll,true)),tb=ex(down(l,Bw),true);
       if(sy)tailinf+=ceildiv(up(te,tb),T);
       I slo=0,shi=0,sco=0,ek=U;
       for(int i=0;i<=N;i++){
         if(i){
           if(step[i]!=step[i-1]){
             slo=ex(up(h,step[i]),false);shi=ex(down(l,step[i]),true);sco=ex(down(swl,step[i]),true);
           }
           pp=down(pp,slo);cc=up(cc,sco);
           wp=down(wp,slo);wm=up(wm,shi);wn=up(wn,shi);ek=down(ek,slo);
         }
         if(g)for(int r=0;r<2;r++){
           auto &u=rr[r];I z=down(pp,f[r]);
           u.a[i]+=z/T;u.b[i]+=down(z,l)/T;u.c[i]+=down(z,ll)/(2*T);
           u.cost[i]+=ceildiv(up(cc+up(gg,2*hh),up(f[r],f[r])),T);
         }
         if(sy){
           w.plus[i]+=wp/T;w.minus[i]+=ceildiv(wm,T);
           if(x[i]<=4*U)starcost[i]+=ceildiv(up(wn,up(sy,sy)),T);
           if(x[i]>Bw)tail[i]+=ceildiv(up(te,nz(tb-ek)),T);
         }
       }
     }
     offset+=up(a.vu,up(y,y));
   }
   start=end;
 }
}

struct Box{int l,h;bool big;}; // [N,N] at the top represents [128,infinity).
struct Point{
 int a,b,r; I lo,hi,fl,fh,cost,pl,phigh;
 explicit Point(Box v){
   a=v.l;b=v.h;r=v.big;lo=x[a];hi=x[b];
   assert((r&&a>=A)||(!r&&b<=A));
   fl=r?U:min(cap,lo);fh=r?U:min(cap,hi);
   cost=r?du(U,lo):(lo<=cap?fh:du(up(cap,cap),lo));
   pl=min(ph[a],ph[b]);phigh=max(ph[a],ph[b]);
   for(int j=0;j<14;j++)if(lo<=knots[j]*MILLI&&hi>=knots[j]*MILLI){
     pl=min(pl,phi[j]*MILLI);phigh=max(phigh,phi[j]*MILLI);
   }
   phigh=lo>=4*U?0:min(U,phigh+1);
 }
};
// Lower bound on three times the symmetrized score, scaled by U.
// The unbounded region uses only the initial lower bound and all costs.
I value(const Box *xx){
 Point p[]={Point(xx[0]),Point(xx[1]),Point(xx[2])};
 bool finite=p[2].a!=N;
 I sumhi=p[0].hi+p[1].hi+p[2].hi;
 int s=finite?ceilindex(sumhi):N+1;
 I v=-3*offset;
 for(int i=0;i<3;i++){
   const auto &k=p[i],&l=p[(i+1)%3],&m=p[(i+2)%3];
   auto &u=rr[k.r];I L=l.hi+m.hi;
   v+=base[k.a]-up(k.cost,u.cost[k.a])-up(u.unary,k.fh)
     -up(k.fh,up(u.pair[l.r],l.fh)+up(u.pair[m.r],m.fh));
   v-=up(starcost[k.a],up(min(k.hi,4*U),up(k.phigh,k.phigh)));
   if(k.hi>3*U)v-=du(k.a==N?tailinf:tail[k.b],max(k.lo,3*U));
   if(!finite)continue;
   I mx=max(l.hi,m.hi),mn=max(l.lo,m.lo);
   int si=ceilindex(sumhi-mn/4);
   v+=down(k.fl,u.a[s]+down(u.b[s],l.lo+m.lo)+down(u.c[si],down(mn,mn)));
   if(k.pl&&s<=N){
     I x0=down(2*k.lo,k.pl),cost=ceildiv(2*L,3);
     for(auto &w:we)if(w.sy&&down(x0,w.sy)>cost){
       I mxF=(l.r||m.r)?w.tau:max(l.fh,m.fh);
       v+=down(nz(w.plus[s]-up(w.minus[s],mxF)),down(x0,w.sy)-cost);
     }
   }
   int ei=ceilindex(k.hi+ceildiv(4*L,5));
   if(ei>N)continue;
   for(auto &a:ma){
     I bl=min(a.d,up(l.hi,a.bl[l.a])),bm=min(a.d,up(m.hi,a.bl[m.a]));
     I neg=up(4*a.d,k.hi)+ceildiv(up(bl,l.hi)+up(bm,m.hi),2);
     if(neg>=2*a.y)continue;
     I z=nz(down(a.vl,2*a.y-neg)-up(a.cu,bl+bm));
     if(z==0)continue;
     I ret=a.keep[ei];if(mx>a.d)ret=min(ret,dl(a.d,mx));
     v+=down(ret,z);
   }
 }
 return v;
}
I leaves=0,worst=3*U;
constexpr I goal=3*U/40;
void verify(Box a,Box b,Box c){
 if(a.l>b.h||b.l>c.h||a.l>c.h)return;
 Box p[3]={a,b,c};
 I v=value(p);
 if(v>=3*goal){leaves++;worst=min(worst,v);return;}
 int i=0;
 for(int j=1;j<3;j++)if(p[j].h-p[j].l>p[i].h-p[i].l)i=j;
 if(p[i].h-p[i].l<=1){
    printf("UNRESOLVED %d %d %d to %d %d %d: %lld / 3e12 after %lld leaves\n",a.l,b.l,c.l,a.h,b.h,c.h,v,leaves);
    exit(1);
 }
 Box t=p[i];int mid=(t.l+t.h)/2;
 p[i].h=mid;verify(p[0],p[1],p[2]);p[i]=t;p[i].l=mid;verify(p[0],p[1],p[2]);
}
int main(){
 build();
 Box b[3]={{0,A,false},{A,N,true},{N,N,true}};
 for(int k=2;k>=0;k--)for(int j=k;j>=0;j--)for(int i=j;i>=0;i--){
   verify(b[i],b[j],b[k]);
   fprintf(stderr,"passed %d %d %d, cumulative %lld leaves\n",i,j,k,leaves);
 }
 printf("PASS %lld leaves. Minimum leaf bound %lld / 3000000000000.\n",leaves,worst);
}

