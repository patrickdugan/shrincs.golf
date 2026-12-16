// Coarsen the adjacent-block transfer to two nonempty indicators.
// Bit 0 is the first block of this suffix, bit 1 is its strict tail.
#define COVERAGE_LIBRARY
#include "coverage_transfer.cpp"
#include <array>

struct Buckets {
    array<Mass,4> part;
    V control;
    Buckets operator+(const Buckets& b) const {
        Buckets z;
        z.control=control+b.control;
        for(int i=0;i<4;i++)z.part[i]=part[i]+b.part[i];
        return z;
    }
    Buckets operator*(V v) const {
        Buckets z;
        z.control=control*v;
        for(int i=0;i<4;i++)z.part[i]=part[i]*v;
        return z;
    }
    void maximize(const Buckets& b){
        control.maximize(b.control);
        for(int i=0;i<4;i++)part[i].maximize(b.part[i]);
    }
};

Table prices[10][4];
struct Row {
    int layer,n,j,u,k=0;
    const vector<Mass>& data(int i) const {
        return prices[layer][i].data[n][j][u];
    }
    bool empty() const {return data(0).empty();}
    size_t size() const {return data(0).size();}
    Row operator[](int i) const {return {layer,n,j,u,i};}
    Buckets operator*(const Buckets& suffix) const {
        Buckets z;
        z.control=data(0)[k].direct*suffix.control;
        for(int i=0;i<4;i++){
            int dest=(j!=0)+2*(i!=0);
            z.part[dest]=z.part[dest]+data(i)[k]*suffix.part[i];
        }
        return z;
    }
};

int main(){
    int limit,q;
    cin>>limit;
    assert(limit>0 && limit<Q);
    raw[0].read(5,limit);
    raw[1].read(4,limit);
    Buckets unit;
    unit.control=unit.part[0].direct=unit.part[0].all[0][0]=one;
    while(cin>>q){
        assert(1<q && q<=limit);
        for(int l=0;l<10;l++)for(int d=0;d<=q;d++)
            for(auto& tab:prices[l])tab.prepare(q,l==9?4:5,-1,-1,d);
        auto out=transfer(q,[](int l,int n,int j,int u){return Row{l,n,j,u};},unit);
        cout<<q<<" "<<out.control.x<<" "<<out.control.e;
        // Neither of the first two blocks can contain an off action.
        for(int i=0;i<4;i++){
            auto& p=out.part[i];
            if(i&1)assert(!p.direct.x && !p.all[0][0].x && !p.marked[0].x);
            else for(auto z:{p.direct,p.all[0][0],p.marked[0]})cout<<" "<<z.x<<" "<<z.e;
        }
        cout<<endl;
    }
    assert(cin.eof());
}
