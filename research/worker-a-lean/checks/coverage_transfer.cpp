// Evaluate the multilinear word polynomial before the pinned age transfer.
#define MEAN_PINNED_LIBRARY
#include "mean_pinned.cpp"
#include <array>

// Direct histories, all histories, and those with at least one virtual
// sibling. The third coordinate splits at the FIRST block with one.
// These are separate upper bounds and need not add to the second.
struct Mass {
    V direct, all, marked;
    Mass operator+(Mass b)const{
        return {direct+b.direct,all+b.all,marked+b.marked};
    }
    Mass operator*(V b)const{
        return {direct*b,all*b,marked*b};
    }
    Mass operator*(Mass b)const{
        return {direct*b.direct,all*b.all,marked*b.all+direct*b.marked};
    }
    void maximize(Mass b){
        direct.maximize(b.direct);
        all.maximize(b.all);
        marked.maximize(b.marked);
    }
};

V read_endpoint(){
    V v;
    cin>>v.x>>v.e;
    assert(cin && (!v.x || ((1u<<29)<=v.x && v.x<=(1u<<30))));
    return v;
}

struct Kernels {
    vector<V> data[Q][Q][6];
    void read(int t,int limit,int exact){
        auto& block=blocks[t==4];
        for(auto& group:block.rate)for(auto& s:group)for(int u=0;u<t;u++)cin>>s[u];
        int n,j,u;
        while(cin>>n && n>=0){
            cin>>j>>u;
            assert(j>=0 && n+j<=limit && u>=-1 && u<t);
            auto& a=data[n][j][u+1];
            assert(a.empty());
            int width=n+j<=exact?(t==4?8:32):1;
            a.resize((t==5?n+j+1:1)*width);
            for(auto& x:a)x=read_endpoint();
        }
        assert(cin);
    }
} raw[2];

struct Table {
    vector<Mass> data[Q][Q][6];
    void prepare(int q,int t,int exact){
        int slots=t==4?3:5;
        V w[32]={V::integer(1)},any;
        for(int i=0;i<slots;i++){
            V x=read_endpoint();
            any=any+x;
            // Every required subset gets the product over ALL its slots.
            for(int s=0;s<(1<<i);s++)w[s+(1<<i)]=w[s]*x;
        }
        if(any.x && any.e>=-29)any=V::integer(1);
        for(int n=0;n<=q;n++)for(int j=0;j<=q-n;j++)for(int u=0;u<6;u++){
            const auto& a=raw[t==4].data[n][j][u];
            auto& b=data[n][j][u];
            int width=n+j<=exact?1<<slots:1;
            b.resize(a.size()/width);
            for(size_t k=0;k<b.size();k++){
                auto p=a.data()+k*width;
                V extra;
                for(int s=1;s<width;s++)extra=extra+p[s]*w[s];
                // A directly covered word can still occur in a marked
                // history. Union-bound the first such mark in this block.
                b[k]={p[0],p[0]+extra,p[0]*any+extra};
            }
        }
    }
} tables[10];

int main(){
    int limit,exact,q;
    cin>>limit>>exact;
    assert(limit>0 && limit<Q && exact>0);
    raw[0].read(5,limit,exact);
    raw[1].read(4,limit,exact);
    const Mass one{V::integer(1),V::integer(1),{}};
    while(cin>>q){
        assert(q>0 && q<=limit);
        for(int l=0;l<10;l++)tables[l].prepare(q,l==9?4:5,exact);
        auto out=transfer(q,[](int l,int n,int j,int u)->const vector<Mass>&{
            return tables[l].data[n][j][u];
        },one);
        cout<<q;
        for(auto z:{out.direct,out.all,out.marked})cout<<" "<<z.x<<" "<<z.e;
        cout<<endl;
    }
}
