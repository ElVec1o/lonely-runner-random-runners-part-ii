// Independent check of the 3-adic count in Corollary 18(c): B_3(N) - 3N^2/16 for N = 500,...,8000.
#include <stdio.h>
#include <stdlib.h>
static int g(int a,int b){while(b){int t=a%b;a=b;b=t;}return a;}
static int v3(long x){int k=0;while(x%3==0){x/=3;k++;}return k;}
int main(){int Ns[]={500,1000,2000,4000,8000};
for(int i=0;i<5;i++){int N=Ns[i];long B=0;
 for(int x=1;x<N;x++)for(int y=x+1;x+y<=N;y++){int gg=g(x,y);if(v3(y-x)==v3(gg))B++;}
 double main_=3.0*N*(double)N/16.0;
 printf("N=%d B3=%ld 3N^2/16=%.1f diff=%.1f diff/N=%.4f\n",N,B,main_,B-main_,(B-main_)/N);}
return 0;}
