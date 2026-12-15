// Signed five-coordinate CDF integral, with the on-count variable
// retained through the penultimate block. All values are integers.
#include <gmpxx.h>
#include <cassert>
#include <iostream>
#include <vector>
using namespace std;
using Z=mpz_class;
using W=unsigned long;
struct Row {
    int n,j,slot;
    vector<Z> coeff;
    Row(int n,int j,int slot,int k):n(n),j(j),slot(slot),coeff(k+1){}
};

void advance_poly(vector<Z>& out, const vector<Z>& in, W a,W b,int count) {
    for(int k=count;k>=0;k--) {
        auto v=out[k].get_mpz_t();
        if(k==count)out[k]=0;
        else mpz_mul_ui(v,in[k].get_mpz_t(),a);
        if(k)mpz_addmul_ui(v,in[k-1].get_mpz_t(),b);
    }
}

#ifndef MEAN_RANK_LIBRARY
int main(){
    int t,N;
    cin>>t>>N;
    assert((t==4 || t==5) && N>=1 && N<=80);
    vector<Row> rows;
    for(int m=0;m<=N;m++)for(int j=0;j<=m;j++){
        rows.emplace_back(m-j,j,-1,t==5?m:0);
        if(j==1 || (j>1 && j<=4 && m<=8))
            for(int u=0;u<t;u++)rows.emplace_back(m-j,j,u,t==5?m:0);
    }
    vector<vector<Z>> polys(N+1,vector<Z>(N+1));
    vector<Z> tmp(N+1);
    long mult;
    while(cin>>mult){
        W a,b,c,d,f[5],g[5];
        cin>>a>>b>>c>>d;
        for(int u=0;u<t;u++)cin>>f[u]>>g[u];
        assert(cin);
        polys[0][0]=mult;
        if(t==4) {a+=b;c+=d;for(int u=0;u<t;u++)f[u]+=g[u];}
        // Descend j within each total degree so the off factor
        // always reads the previous degree at index j-1.
        size_t offset=0;
        for(int m=0;m<=N;m++){
            size_t first=offset;
            while(offset<rows.size() && rows[offset].n+rows[offset].j==m)offset++;
            for(size_t i=offset;i>first;){
                auto& r=rows[--i];
                auto& v=polys[r.j];
                int u=r.slot;
                if(u>=0){
                    if(t==4)tmp[0]=polys[r.j-1][0]*f[u];
                    else advance_poly(tmp,polys[r.j-1],f[u],g[u],m);
                } else if(m){
                    if(t==4){
                        if(r.j)v[0]=polys[r.j-1][0]*c;
                        else v[0]*=a;
                    } else if(r.j)advance_poly(v,polys[r.j-1],c,d,m);
                    else advance_poly(v,v,a,b,m);
                }
                auto& w=u<0?v:tmp;
                for(size_t k=0;k<r.coeff.size();k++)r.coeff[k]+=w[k];
            }
        }
    }
    for(const auto& r:rows){
        cout<<r.n<<" "<<r.j<<" "<<r.slot;
        for(const auto& x:r.coeff)cout<<" "<<x;
        cout<<"\n";
    }
}
#endif
