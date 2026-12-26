/* Error of the scheme for C2 profiles, largest over the first 20 steps and at time 0.1. L = D = 1, tau = h^2/2.
   Long double arithmetic, so this measures the method, not rounding. Build: gcc -O3 measure_rate.c -o measure_rate -lm */
#include <stdio.h>
#include <math.h>
#include <stdlib.h>
typedef long double R; static R PI;
int main(){PI=acosl(-1);
for(int kind=0;kind<2;kind++)for(int n=25;n<=400;n*=2){R h=1.0L/n,r=0.5L,dt=r*h*h;R*u=malloc(n*sizeof(R)),*a=malloc(n*sizeof(R)),*b=malloc(n*sizeof(R));
 for(int i=0;i<n;i++){R x=(i+.5L)*h;u[i]=kind?x*x:x;}
 R sup=0,at=0;long K=(long)ceill(0.1L/dt);R end=0;
 for(long s=1;s<=K;s++){
  #define ST(p,q) for(int i=0;i<n;i++){R l=p[i?i-1:0],c=p[i],rr=p[i<n-1?i+1:n-1];q[i]=c+r*(rr-2*c+l);}
  ST(u,a) ST(a,b) for(int i=0;i<n;i++)u[i]=(u[i]+b[i])/2;
  if(s<=20||s==K){R t=s*dt,m=0;int M=(int)(12/sqrtl(t))+3;
   for(int i=0;i<n;i++){R x=(i+.5L)*h,v=kind?1.0L/3:0.5L;for(int k=1;k<M;k++){R w=k*PI;R c=kind?4*(k%2?-1:1)/(w*w):(k%2?-4/(w*w):0);v+=c*expl(-w*w*t)*cosl(w*x);}
    R e=fabsl(v-u[i]);if(e>m)m=e;}
   if(m>sup){sup=m;at=s;} if(s==K)end=m;}}
 R rough=kind?4:2;printf("f=%s n=%d  sup over first 20 steps %.3Le (step %.0Lf) sup/h=%.4Lf   at T=0.1 %.3Le   bound %.3Le\n",kind?"x^2":"x",n,sup,at,sup/h,end,sqrtl(2)*rough*h);
 free(u);free(a);free(b);}
}
