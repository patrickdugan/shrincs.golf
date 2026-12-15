// Scalar positive transfer. Each value is an upper dyadic endpoint.
#include <cassert>
#include <cstdint>
#include <algorithm>
#include <iostream>
#include <vector>
#include <type_traits>
using namespace std;
constexpr int Q=81;
using W=uint64_t;
struct V {
    unsigned x=0;
    int e=0;
    static V up(W a,int b) {
        // Mantissas have 31 significant bits (including a possible
        // carry). Products fit in 62 bits and addition fits in 32.
        if(!a)return {};
        int d=max(0,64-__builtin_clzll(a)-30);
        return {unsigned((a+((W(1)<<d)-1))>>d),b+d};
    }
    V operator*(V v) const {return up(W(x)*v.x,e+v.e);}
    V operator+(V v) const {
        if(!x)return v;
        if(!v.x)return *this;
        if(v.e>e)return v+*this;
        int d=min(e-v.e,31);
        return up(W(x)+((W(v.x)+(W(1)<<d)-1)>>d),e);
    }
    void maximize(V v) {
        if(!x || (v.x && (e<v.e || (e==v.e && x<v.x))))*this=v;
    }
    static V integer(unsigned n,int shift=0){
        if(!n)return {};
        int d=__builtin_clz(n)-2;
        assert(d>=0);
        return {n<<d,shift-d};
    }
};
struct Block {
    vector<V> law[Q][Q][6];
    int rate[3][5][5]={};
    void read(int t,int q){
        for(auto& group:rate)for(auto& s:group)for(int u=0;u<t;u++)cin>>s[u];
        int n,j,u;
        while(cin>>n && n>=0){
            cin>>j>>u;
            assert(n+j<=q && u>=-1 && u<t);
            auto& a=law[n][j][u+1];
            a.resize(t==5?n+j+1:1);
            for(auto& z:a) {
                cin>>z.x>>z.e;
                assert(!z.x || ((1u<<29)<=z.x && z.x<=(1u<<30)));
            }
        }
        assert(cin);
    }
} blocks[2];

int pos(int n,int a,int d,int c){
    int h=n+a+d+c,r=n+a+d,s=n+a;
    return int(int64_t(h)*(h+1)*(h+2)*(h+3)/24)+r*(r+1)*(r+2)/6+s*(s+1)/2+n;
}
int tri(int m,int d,int c){return m*(m+1)*(m+2)/6+(c+d)*(c+d+1)/2+d;}
struct Weights {
    V base[Q],first[3][5];
};
vector<Weights> polynomial(int q,int t,bool shared){
    // Add the youngest label last. When selected it becomes the pin.
    vector<Weights> v(tri(q+1,0,0));
    v[0].base[0]=V::integer(1);
    for(int m=1;m<=q;m++)for(int d=0;d<=m;d++)for(int c=0;c<=m-d;c++){
        int g=d?2:c?1:0;
        auto& w=v[tri(m,d,c)];
        auto& b=v[tri(m-1,d-(g==2),c-(g==1))];
        V atom=V::integer(3*t*(g==0?15:(g==2 && shared?64:32)),-16);
        w.base[0]=b.base[0];
        for(int j=1;j<=m;j++)w.base[j]=b.base[j]+b.base[j-1]*atom;
        for(int r=0;r<3;r++)for(int j=1;j<=min(4,m);j++)
            w.first[r][j]=r==g?b.first[r][j]+b.base[j-1]:b.first[r][j];
    }
    return v;
}

// The same age recursion also applies to nonnegative coefficients
// with saturated multiplication and componentwise maxima.
template<class Cost, class Law>
Cost transfer(int q, Law law, Cost unit){
    int size=pos(0,0,0,q+1);
    vector<Cost> a(size),b(size);
    vector<Weights> weights;
    for(int layer=9;layer>=0;layer--){
        int t=layer==9?4:5;
        auto& block=blocks[layer==9];
        if(layer==9 || layer==8 || layer==3)weights=polynomial(q,t,layer>=4);
        for(int n=0;n<=q;n++)for(int s=0;s<=q-n;s++){
            int m=layer<2?0:q-n-s;
            if(layer==0 && n+s!=q)continue;
            for(int d=0;d<=q-n-s;d++){
                if(layer==1 && n+s+d!=q)continue;
                Cost sums[Q],rates[3][5];
                int cap=min(m,max(1,min(4,8-n)));
                for(int j=0;j<=m;j++){
                    int last=layer<2?min(d,q-n-s):min(d,m-j);
                    bool pin=j>0 && j<=cap;
                    Cost slot[5];
                    for(int u=0;u<(pin?t:1);u++){
                        // Some conditioned laws also use the sleeping cohort.
                        const auto& row=[&]() -> decltype(auto) {
                            if constexpr(is_invocable_v<Law,int,int,int,int,int>)
                                return law(layer,n,j,pin?u+1:0,s);
                            else return law(layer,n,j,pin?u+1:0);
                        }();
                        assert(!row.empty());
                        Cost& z=pin?slot[u]:sums[j];
                        for(int k=0;k<int(row.size());k++)
                            z=z+row[k]*(layer==9?unit:b[pos(k,n+j-k,s,last)]);
                    }
                    if(!pin)continue;
                    for(int u=0;u<t;u++)rates[0][j]=rates[0][j]+slot[u]*V::integer(45,-16);
                    rates[1][j]=rates[0][j];
                    for(int r:{int(layer>=4),2})for(auto& schedule:block.rate[r]){
                        Cost z;
                        for(int u=0;u<t;u++)z=z+slot[u]*V::integer(3*schedule[u],-16);
                        rates[r==2?1:2][j].maximize(z);
                    }
                }
                for(int c=layer==2?m-d:0;c<=(layer<2?0:m-d);c++){
                    Cost z=sums[0];
                    if(m){
                        auto& w=weights[tri(m,d,c)];
                        for(int j=1;j<=cap;j++)for(int g=0;g<3;g++)
                            z=z+rates[g][j]*w.first[g][j];
                        for(int j=cap+1;j<=m;j++)z=z+sums[j]*w.base[j];
                    }
                    a[pos(n,s,d,c)]=z;
                }
            }
        }
        b.swap(a);
    }
    V choose[Q];choose[0]=V::integer(1,-q);
    for(int i=0;i<q;i++)for(int j=i+1;j;j--)choose[j]=choose[j]+choose[j-1];
    Cost sum;
    for(int n=0;n<=q;n++)sum=sum+b[pos(n,q-n,0,0)]*choose[n];
    return sum;
}
#ifndef MEAN_PINNED_LIBRARY
V run(int q){
    return transfer(q,[](int layer,int n,int j,int u) -> const vector<V>& {
        return blocks[layer==9].law[n][j][u];
    },V::integer(1));
}
int main(){
    int limit,q;
    cin>>limit;
    assert(limit<Q);
    blocks[0].read(5,limit);
    blocks[1].read(4,limit);
    while(cin>>q){
        assert(0<q && q<=limit);
        auto z=run(q);
        cout<<q<<" "<<z.x<<" "<<z.e<<endl;
    }
}
#endif
