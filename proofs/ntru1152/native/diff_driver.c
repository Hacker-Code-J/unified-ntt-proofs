/* M22 H3 finite differential test: NOT a formal proof.
   Jasmin translation (h3_ntt, h3_basemul, h3_invntt) vs the official NTRU+1152 C
   reference (poly_ntt, poly_basemul, poly_invntt), word-exact, and the NTT product
   vs exact multiplication modulo X^1152 - X^576 + 1 and q = 3457. */
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "params.h"
#include "poly.h"
#define Q 3457LL
#define N 1152
extern void h3_ntt(int16_t*);
extern void h3_invntt(int16_t*);
extern void h3_basemul(int16_t*, const int16_t*, const int16_t*);
static uint64_t s=0x243f6a8885a308d3ULL;
static uint64_t rnd(void){s^=s<<13;s^=s>>7;s^=s<<17;return s;}
static int64_t md(int64_t x){x%=Q;return x<0?x+Q:x;}
int main(void){
  long n_eq=0,n_d=0,b_eq=0,b_d=0,i_eq=0,i_d=0,p_ok=0,p_d=0,vec=0;
  static poly a,b,ca,cb,cr,cx; static int16_t ja[N],jb[N],jr[N],x[N];
  static int64_t full[2*N];
  for(int v=0; v<60; v++){
    for(int i=0;i<N;i++){ int64_t u=(int64_t)(rnd()%(2*Q-1))-(Q-1), w=(int64_t)(rnd()%(2*Q-1))-(Q-1);
      if(v==0){u=(i==0);w=(i==1);} if(v==1){u=Q-1;w=-(Q-1);} if(v==2){u=-(Q-1);w=-(Q-1);}
      a.coeffs[i]=(int16_t)u; b.coeffs[i]=(int16_t)w; }
    ca=a; cb=b; memcpy(ja,a.coeffs,sizeof ja); memcpy(jb,b.coeffs,sizeof jb);
    poly_ntt(&ca); h3_ntt(ja); poly_ntt(&cb); h3_ntt(jb);
    for(int i=0;i<N;i++){n_eq+=(ja[i]==ca.coeffs[i])+(jb[i]==cb.coeffs[i]); n_d+=(ja[i]!=ca.coeffs[i])+(jb[i]!=cb.coeffs[i]);}
    poly_basemul(&cr,&ca,&cb); h3_basemul(jr,ja,jb);
    for(int i=0;i<N;i++){b_eq+=jr[i]==cr.coeffs[i]; b_d+=jr[i]!=cr.coeffs[i];}
    cx=cr; memcpy(x,jr,sizeof x); poly_invntt(&cx); h3_invntt(x);
    for(int i=0;i<N;i++){i_eq+=x[i]==cx.coeffs[i]; i_d+=x[i]!=cx.coeffs[i];}
    memset(full,0,sizeof full);
    for(int i=0;i<N;i++) for(int j=0;j<N;j++) full[i+j]=md(full[i+j]+md(a.coeffs[i])*md(b.coeffs[j]));
    for(int k=2*N-1;k>=N;k--){ int64_t c=full[k]; full[k]=0; full[k-N+N/2]=md(full[k-N+N/2]+c); full[k-N]=md(full[k-N]-c); }
    for(int k=0;k<N;k++){ p_ok+= md(x[k])==full[k]; p_d+= md(x[k])!=full[k]; }
    vec++;
  }
  printf("{\"vectors\":%ld,\"ntt_word_eq\":%ld,\"ntt_diff\":%ld,\"basemul_word_eq\":%ld,\"basemul_diff\":%ld,"
         "\"invntt_word_eq\":%ld,\"invntt_diff\":%ld,\"product_exact_ok\":%ld,\"product_diff\":%ld}\n",
         vec,n_eq,n_d,b_eq,b_d,i_eq,i_d,p_ok,p_d);
  return (n_d||b_d||i_d||p_d)?1:0;
}
