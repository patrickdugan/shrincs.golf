#include <gmpxx.h>
#include <vector>
#include <cassert>
#include <cstdint>
#include <algorithm>
using namespace std;
constexpr int CELLS=32768, B=327, SHIFT=200;
using Z=mpz_class;
static void powers(vector<Z>&v,unsigned long no, unsigned long yes,int n, int cap){
    int m=min(n,cap);
    Z x,y;
    for(int i=0;i<=m;i++){
        mpz_ui_pow_ui(x.get_mpz_t(),no,n-i);
        mpz_ui_pow_ui(y.get_mpz_t(),yes,i);
        uint64_t c=1;
        for(int k=1;k<=i;k++) c=c*(n-k+1)/k;
        v[i]=x*y*c;
    }
    if(n>cap){
        mpz_ui_pow_ui(x.get_mpz_t(),no+yes,n);
        for(int i=0;i<cap;i++) x-=v[i];
        v[cap]=x;
    }
}
extern "C" void dist(const long *x,const long *bins,const long *which,int n,int m,int rows,
                      unsigned long ed,unsigned long fd,unsigned long zd, int lanes,unsigned char *out){
    // Matrix rows indexed by coarse outgoing count. Each integer
    // polynomial coefficient stays exact up to the final ceiling.
    const int cap=rows==1?0:which[rows-2]+1;
    vector<Z> a(n+1),b(m+1),mat(rows*CELLS),h(lanes*B);
    assert(lanes==1 || lanes==6);
    int row[66]={0};
    for(int k=1;k<=cap;k++)row[k]=row[k-1]+(k>which[row[k-1]]);
    Z den, y;
    mpz_ui_pow_ui(den.get_mpz_t(),ed,n);
    mpz_ui_pow_ui(y.get_mpz_t(),fd,m);
    den*=y; den*=zd;
    for(int j=0;j<CELLS;j++,x+=5){
        if(x[4]==0)continue;
        powers(a,x[0],x[1],n,cap);
        powers(b,x[2],x[3],m,cap);
        for(int i=0;i<=min(n,cap);i++)for(int k=0;k<=min(m,cap);k++){
           auto& v=mat[CELLS*row[min(cap,i+k)]+j];
           mpz_addmul(v.get_mpz_t(),a[i].get_mpz_t(),b[k].get_mpz_t());
        }
        for(int i=0;i<rows;i++)mat[i*CELLS+j]*=x[4];
    }
    for(int r=0;r<rows;r++){
        auto p=&mat[r*CELLS];
        for(int j=1;j<CELLS;j*=8)
            for(int i=CELLS-1;i>=j;i--)if((i/j)%8)p[i]-=p[i-j];
        fill(h.begin(),h.end(),0);
        for(int i=0;i<CELLS;i++){
           assert(p[i]>=0);
           if(bins[i]>=B || p[i]==0)continue;
           h[bins[i]]+=p[i];
           for(int l=1;l<lanes;l++)
               if(((i>>(3*(5-l)))&7)==7)h[l*B+bins[i]]+=p[i];
        }
        for(auto& v:h){
           v<<=SHIFT;
           mpz_cdiv_q(v.get_mpz_t(),v.get_mpz_t(),den.get_mpz_t());
           assert(mpz_sizeinbase(v.get_mpz_t(),2)<=256);
           mpz_export(out,nullptr,-1,1,0,0,v.get_mpz_t()); out+=32;
        }
    }
}

// Kronecker substitution. The caller bounds each input coefficient
// by 2^230. At most 327 products reach any 480-bit output digit.
extern "C" void convolution(const unsigned char *a, int n, const unsigned char *b,
                            int m, unsigned char *out){
    assert(n>0 && n<=3271 && m>0 && m<=327);
    Z x,y;
    mpz_import(x.get_mpz_t(),60*n,-1,1,0,0,a);
    mpz_import(y.get_mpz_t(),60*m,-1,1,0,0,b);
    x*=y;
    assert(mpz_sizeinbase(x.get_mpz_t(),2)<=480u*(n+m-1));
    mpz_export(out,nullptr,-1,1,0,0,x.get_mpz_t());
}
