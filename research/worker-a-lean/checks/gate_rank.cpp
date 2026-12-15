// One output row for every exact set of activation slots and failed tests.
// Reuse the on-count polynomial and GMP operations from the direct kernel.
#define MEAN_RANK_LIBRARY
#include "mean_rank.cpp"

struct Entry {
    int n,j,u;
    vector<Z> a;
    Entry(int n,int j,int u,int w):n(n),j(j),u(u),a(w){}
};
struct Corner {
    int tests;
    long mult;
    W a,b,off[5][2];
};
int main(){
    int t,N;
    cin>>t>>N;
    assert((t==4||t==5) && N>=2 && N<=8);
    const int A=1<<t,F=t==4?8:32;
    vector<Corner> terms;
    Corner c;
    while(cin>>c.tests>>c.mult>>c.a>>c.b){
        for(int u=0;u<t;u++)cin>>c.off[u][0]>>c.off[u][1];
        assert(cin && c.tests>=0 && c.tests<F);
        terms.push_back(c);
    }
    assert(!terms.empty());
    vector<Entry> rows;
    for(int m=2;m<=N;m++)for(int j=2;j<=m;j++){
        int w=t==4?1:m+1;
        if(j>4)rows.emplace_back(m-j,j,-1,F*A*w);
        else for(int u=0;u<t;u++)rows.emplace_back(m-j,j,u,F*A*w);
    }
    vector<vector<Z>> p(N+1,vector<Z>(N+1));
    vector<Z> tmp(N+1);
    for(int mask=1;mask<A;mask++)for(const auto& x:terms){
        W a=x.a,b=x.b,l=0,r=0;
        for(int u=0;u<t;u++)if(mask>>u&1){
            l+=x.off[u][0]; r+=x.off[u][1];
        }
        if(!(l+r))continue;
        if(t==4){a+=b;l+=r;}
        p[0][0]=x.mult;
        size_t offset=0;
        for(int m=1;m<=N;m++){
            size_t first=offset;
            while(offset<rows.size() && rows[offset].n+rows[offset].j==m)offset++;
            for(size_t i=offset;i>first;){
                auto& z=rows[--i];
                if(z.u>=0 && !(mask>>z.u&1))continue;
                W f=z.u<0?l:x.off[z.u][0],g=z.u<0?r:x.off[z.u][1];
                if(t==4)tmp[0]=p[z.j-1][0]*(z.u<0?l:f+g);
                else advance_poly(tmp,p[z.j-1],f,g,m);
                int w=t==4?1:m+1;
                for(int k=0;k<w;k++)z.a[(mask*F+x.tests)*w+k]+=tmp[k];
            }
            if(m==N)break;
            for(int j=m;j>=0;j--){
                auto& prev=p[j?j-1:0];
                if(t==4)p[j][0]=prev[0]*(j?l:a);
                else advance_poly(p[j],prev,j?l:a,j?r:b,m);
            }
        }
    }
    for(auto& z:rows){
        int w=t==4?1:z.n+z.j+1;
        // The signed corner with tests T occurs in C(S) iff T misses S.
        // Sum over submasks of complement(S), then invert both axes.
        for(int bit=1;bit<F;bit*=2)
            for(int i=0;i<A*F;i++)if(i&bit)
                for(int k=0;k<w;k++)z.a[i*w+k]+=z.a[(i^bit)*w+k];
        for(int i=0;i<A*F;i+=F)
            for(int j=0;j<F/2;j++)for(int k=0;k<w;k++)
                swap(z.a[(i+j)*w+k],z.a[(i+F-1-j)*w+k]);
        for(int bit=1;bit<A*F;bit*=2)
            for(int i=0;i<A*F;i++)if(i&bit)
                for(int k=0;k<w;k++)z.a[i*w+k]-=z.a[(i^bit)*w+k];
        for(int mask=1;mask<A;mask++){
            if(__builtin_popcount(mask)>z.j || (z.u>=0 && !(mask>>z.u&1))){
                for(int i=0;i<F*w;i++)assert(z.a[mask*F*w+i]==0);
                continue;
            }
            cout<<z.n<<" "<<z.j<<" "<<z.u<<" "<<mask;
            for(int k=0;k<w;k++)for(int i=0;i<F;i++){
                auto& v=z.a[(mask*F+i)*w+k];
                assert(v>=0);
                cout<<" "<<v;
            }
            cout<<"\n";
        }
    }
}
