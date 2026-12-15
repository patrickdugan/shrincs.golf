// At every load distinguish a silent suffix from one still owing
// positive off actions. The transfer retains its cross-word gate.
#define COVERAGE_LIBRARY
#include "coverage_transfer.cpp"
Table future[10];

struct Pair {
    Mass quiet,busy;
    V control;
    Pair operator+(const Pair& b) const {return {quiet+b.quiet,busy+b.busy,control+b.control};}
    Pair operator*(V b) const {return {quiet*b,busy*b,control*b};}
    void maximize(const Pair& b){
        quiet.maximize(b.quiet);
        busy.maximize(b.busy);
        control.maximize(b.control);
    }
};
struct Price {
    const Mass &silent,&active;
    bool starts;
    Pair operator*(const Pair& b) const {
        auto x=silent*b.quiet, y=active*b.busy;
        V direct=silent.direct*b.control;
        if(starts)return {{},x+y,direct};
        return {x,y,direct};
    }
};
struct Law {
    const vector<Mass> &silent,&active;
    bool starts;
    bool empty() const {return silent.empty();}
    size_t size() const {return silent.size();}
    Price operator[](int k) const {return {silent[k],active[k],starts};}
};

int main(){
    int limit,q;
    cin>>limit;
    assert(limit>0 && limit<Q);
    raw[0].read(5,limit);
    raw[1].read(4,limit);
    Pair unit;
    unit.control=unit.quiet.direct=unit.quiet.all[0][0]=one;
    while(cin>>q){
        assert(1<q && q<=limit);
        for(int l=0;l<10;l++)for(int d=0;d<=q;d++){
            tables[l].prepare(q,l==9?4:5,-1,-1,d);
            future[l].prepare(q,l==9?4:5,-1,-1,d);
        }
        auto out=transfer(q,[](int l,int n,int j,int u){
            return Law{tables[l].data[n][j][u],future[l].data[n][j][u],j>0};
        },unit);
        cout<<q<<" "<<out.control.x<<" "<<out.control.e;
        for(const auto& p:{out.quiet,out.busy})
            for(auto z:{p.direct,p.all[0][0],p.marked[0]})cout<<" "<<z.x<<" "<<z.e;
        cout<<endl;
    }
}
