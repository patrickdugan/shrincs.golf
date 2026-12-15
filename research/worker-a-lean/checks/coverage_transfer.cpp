// Saturated polynomial in the number of virtually covered slots.
// Reuse the direct recursion, including all three age cohorts.
#define MEAN_PINNED_LIBRARY
#include "mean_pinned.cpp"
#include <array>

struct Classes {
    array<V,4> v{};
    Classes operator+(const Classes& b)const{
        Classes z;
        for(int i=0;i<4;i++)z.v[i]=v[i]+b.v[i];
        return z;
    }
    Classes operator*(V b)const{
        Classes z;
        for(int i=0;i<4;i++)z.v[i]=v[i]*b;
        return z;
    }
    Classes operator*(const Classes& b)const{
        Classes z;
        for(int i=0;i<4;i++)if(v[i].x)for(int j=0;j<4;j++){
            auto& x=z.v[min(i+j,3)];
            x=x+v[i]*b.v[j];
        }
        return z;
    }
    void maximize(const Classes& b){
        for(int i=0;i<4;i++)v[i].maximize(b.v[i]);
    }
};

using Coeff=array<V,6>;
struct Kernels {
    vector<Coeff> data[Q][Q][6];
    void read(int t,int limit){
        auto& block=blocks[t==4];
        for(auto& group:block.rate)for(auto& s:group)for(int u=0;u<t;u++)cin>>s[u];
        int n,j,u;
        while(cin>>n && n>=0){
            cin>>j>>u;
            assert(j>=0 && n+j<=limit && u>=-1 && u<t);
            auto& a=data[n][j][u+1];
            assert(a.empty());
            a.resize(t==5?n+j+1:1);
            for(auto& c:a)for(int m=0;m<=(t==4?3:5);m++){
                auto& z=c[m];
                cin>>z.x>>z.e;
                assert(!z.x || ((1u<<29)<=z.x && z.x<=(1u<<30)));
            }
        }
        assert(cin);
    }
} raw[2];

struct Table {
    vector<Classes> data[Q][Q][6];
    void prepare(int q,int t,V w){
        V powers[6]={V::integer(1)};
        for(int m=1;m<6;m++)powers[m]=powers[m-1]*w;
        for(int n=0;n<=q;n++)for(int j=0;j<=q-n;j++)for(int u=0;u<6;u++){
            auto& b=data[n][j][u];
            auto& a=raw[t==4].data[n][j][u];
            b.assign(a.size(),Classes{});
            for(size_t k=0;k<a.size();k++)for(int m=0;m<=(t==4?3:5);m++){
                auto& z=b[k].v[min(3,m)];
                z=z+a[k][m]*powers[m];
            }
        }
    }
} tables[10];

int main(){
    Classes one;
    one.v[0]=V::integer(1);
    for(int i=0;i<4;i++)for(int j=0;j<4;j++){
        Classes a,b;
        a.v[i]=b.v[j]=one.v[0];
        auto c=a*b;
        for(int k=0;k<4;k++)assert(c.v[k].x==(k==min(i+j,3)?one.v[0].x:0));
    }
    int limit,q;
    cin>>limit;
    assert(limit>0 && limit<Q);
    raw[0].read(5,limit);
    raw[1].read(4,limit);
    while(cin>>q){
        assert(q>0 && q<=limit);
        for(int l=0;l<10;l++){
            V w;
            cin>>w.x>>w.e;
            assert(cin && (!w.x || ((1u<<29)<=w.x && w.x<=(1u<<30))));
            tables[l].prepare(q,l==9?4:5,w);
        }
        auto out=transfer(q,[](int l,int n,int j,int u)->const vector<Classes>&{
            return tables[l].data[n][j][u];
        },one);
        cout<<q;
        for(auto z:out.v)cout<<" "<<z.x<<" "<<z.e;
        cout<<endl;
    }
}
