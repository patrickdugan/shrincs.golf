// Backwards two-state transfer. An incoming 1 requires an off action at
// the first slot. An outgoing 1 purchases that requirement in the suffix.
#define MEAN_PINNED_LIBRARY
#include "mean_pinned.cpp"
#include <array>

V minimum(V x,V y){
    if(!x.x || !y.x)return {};
    return x.e<y.e || (x.e==y.e && x.x<y.x)?x:y;
}
const V one=V::integer(1);

struct Mass {
    V direct,all[2][2],marked[2];
    Mass operator+(const Mass& b)const{
        Mass c;
        c.direct=direct+b.direct;
        for(int i=0;i<2;i++){
            c.marked[i]=marked[i]+b.marked[i];
            for(int j=0;j<2;j++)c.all[i][j]=all[i][j]+b.all[i][j];
        }
        return c;
    }
    Mass operator*(V b)const{
        Mass c;
        c.direct=direct*b;
        for(int i=0;i<2;i++){
            c.marked[i]=marked[i]*b;
            for(int j=0;j<2;j++)c.all[i][j]=all[i][j]*b;
        }
        return c;
    }
    // Only column zero survives after composition with the suffix.
    Mass operator*(const Mass& b)const{
        Mass c;
        c.direct=direct*b.direct;
        for(int i=0;i<2;i++)
            c.all[i][0]=all[i][0]*b.all[0][0]+all[i][1]*b.all[1][0];
        c.marked[0]=marked[0]*b.all[0][0]+marked[1]*b.all[1][0]+direct*b.marked[0];
        return c;
    }
    void maximize(const Mass& b){
        direct.maximize(b.direct);
        marked[0].maximize(b.marked[0]);
        for(int i=0;i<2;i++)all[i][0].maximize(b.all[i][0]);
    }
};

V read_endpoint(){
    V v;
    cin>>v.x>>v.e;
    assert(cin && (!v.x || ((1u<<29)<=v.x && v.x<=(1u<<30))));
    return v;
}

struct Slice {
    int mask;
    vector<V> p;
};
struct Kernels {
    vector<Slice> data[Q][Q][6];
    V cap[Q][6];
    void read(int t,int limit){
        auto& block=blocks[t==4];
        for(auto& group:block.rate)for(auto& s:group)for(int u=0;u<t;u++)cin>>s[u];
        for(int j=0;j<=limit;j++)for(int r=0;r<=t;r++)cap[j][r]=read_endpoint();
        int n,j,u;
        while(cin>>n && n>=0){
            cin>>j>>u;
            assert(j>=0 && n+j<=limit && u>=-1 && u<t);
            auto& a=data[n][j][u+1];
            assert(a.empty());
            int width=t==4?8:32;
            int size=(t==5?n+j+1:1)*width;
            int count;
            cin>>count;
            // Slice 0 is the original law, used for the direct baseline.
            // Subsequent slices resolve the action mask when available.
            for(int i=0;i<=count;i++){
                int mask;
                cin>>mask;
                assert(mask>=-1 && mask<(1<<t));
                assert(i || mask==(j==0?0:j==1 && u>=0?1<<u:-1));
                a.push_back({mask,vector<V>(size)});
                for(auto& x:a.back().p)x=read_endpoint();
            }
        }
        assert(cin);
    }
} raw[2];

// Positive expansion by the number of distinct required internal slots.
// The boundary requirement is independent of this count.
struct Terms {
    V x[2][6];
};
struct Table {
    vector<Mass> data[Q][Q][6];
    void prepare(int q,int t,int start=-1,int active=-1,int total=-1){
        int slots=t==4?3:5,width=1<<slots;
        V off[5],delta[5];
        for(int i=0;i<slots;i++){
            off[i]=read_endpoint();
            delta[i]=read_endpoint();
        }
        // Index t-bit actions by mask+1. Index zero is the coarse
        // expansion used only for multiple activations above degree 8.
        Terms w[33][33];
        for(int g=-1;g<(1<<t);g++){
            auto& price=w[g+1];
            price[0].x[0][0]=one;
            auto& mark=price[width];
            for(int i=0;i<slots;i++){
                bool edge=i==4;
                int r=g<0 && !edge;
                V x=off[i],y=delta[i];
                if(!edge && g>=0){
                    if(g>>(i+1)&1)x=x+y;
                    y={};
                }
                mark.x[0][0]=minimum(one,mark.x[0][0]+x);
                mark.x[edge][r]=mark.x[edge][r]+y;
                for(int s=0;s<(1<<i);s++){
                    auto& p=price[s+(1<<i)];
                    for(int k=0;k<=i;k++){
                        auto v=price[s].x[0][k];
                        p.x[0][k]=p.x[0][k]+v*x;
                        p.x[edge][k+r]=p.x[edge][k+r]+v*y;
                    }
                }
            }
        }
        auto& kernel=raw[t==4];
        // A conditioned price table applies only to the indicated word.
        for(int n=start<0?0:start;n<=(start<0?q:start);n++)
        for(int j=active<0?0:active;j<=(active<0?q-n:active);j++)
        for(int u=0;u<6;u++){
            if(total>=0 && n+j!=total)continue;
            auto& a=kernel.data[n][j][u];
            if(a.empty())continue;
            auto& b=data[n][j][u];
            b.assign(a[0].p.size()/width,Mass{});
            for(size_t k=0;k<b.size();k++){
                auto& z=b[k];
                z.direct=a[0].p[k*width];
                for(size_t l=a.size()>1;l<a.size();l++){
                    int g=a[l].mask;
                    auto p=a[l].p.data()+k*width;
                    auto& price=w[g+1];
                    assert(g>=0 || (u==0 && n+j>8 && j>=2));
                    for(int s=0;s<=width;s++){
                        V mass=p[s%width];
                        if(!mass.x)continue;
                        for(int h=0;h<=(t==5 && (s>=16));h++)
                        for(int r=0;r<=(g<0?t-1:0);r++){
                            auto v=price[s].x[h][r];
                            if(!v.x)continue;
                            for(int i=0;i<=(s!=width && (g<0 || (g&1)));i++){
                                V joint=g<0?minimum(mass,kernel.cap[j][r+i]):mass;
                                V extra=joint*v;
                                if(s!=width)z.all[i][h]=z.all[i][h]+extra;
                                if(!i && s)z.marked[h]=z.marked[h]+extra;
                            }
                        }
                    }
                }
            }
        }
    }
} tables[10];

#ifndef COVERAGE_LIBRARY
int main(){
    int limit,q;
    cin>>limit;
    assert(limit>0 && limit<Q);
    raw[0].read(5,limit);
    raw[1].read(4,limit);
    Mass unit;
    unit.direct=unit.all[0][0]=one;
    while(cin>>q){
        assert(q>0 && q<=limit);
        for(int l=0;l<10;l++)tables[l].prepare(q,l==9?4:5);
        auto out=transfer(q,[](int l,int n,int j,int u)->const vector<Mass>&{
            return tables[l].data[n][j][u];
        },unit);
        cout<<q;
        for(auto z:{out.direct,out.all[0][0],out.marked[0]})cout<<" "<<z.x<<" "<<z.e;
        cout<<endl;
    }
}
#endif
