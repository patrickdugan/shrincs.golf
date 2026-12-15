// Same pinned age and block-boundary transfer, partitioned by number
// of off activations. The last coefficient includes every higher count.
#define COVERAGE_LIBRARY
#include "coverage_transfer.cpp"

constexpr int MaxCount=16;
int limitCount;
struct Counts {
    Mass h[MaxCount+1];
    Counts operator+(const Counts& b) const {
        Counts z;
        for(int i=0;i<=limitCount;i++)z.h[i]=h[i]+b.h[i];
        return z;
    }
    Counts operator*(V b) const {
        Counts z;
        for(int i=0;i<=limitCount;i++)z.h[i]=h[i]*b;
        return z;
    }
    void maximize(const Counts& b){
        for(int i=0;i<=limitCount;i++)h[i].maximize(b.h[i]);
    }
};

struct Activated {
    const Mass& mass;
    int count;
    Counts operator*(const Counts& b) const {
        Counts z;
        for(int i=0;i<=limitCount;i++){
            int k=min(limitCount,i+count);
            z.h[k]=z.h[k]+mass*b.h[i];
        }
        return z;
    }
};

struct Row {
    const vector<Mass>& coeff;
    int count;
    bool empty()const{return coeff.empty();}
    size_t size()const{return coeff.size();}
    Activated operator[](int k)const{return {coeff[k],count};}
};

int main(){
    int limit,q;
    cin>>limit;
    assert(0<limit && limit<Q);
    raw[0].read(5,limit);
    raw[1].read(4,limit);
    Counts unit;
    unit.h[0].direct=unit.h[0].all[0][0]=one;
    int count;
    while(cin>>q>>limitCount>>count){
        assert(0<q && q<=limit && 0<=count && count<=limitCount && limitCount<=MaxCount);
        int conditioned;
        cin>>conditioned;
        assert(conditioned==0 || conditioned==1);
        for(int l=0;l<10;l++){
            int t=l==9?4:5;
            if(conditioned){
                for(int n=0;n<=q;n++)for(int j=0;j<=q-n;j++)
                    tables[l].prepare(q,t,n,j);
            }else tables[l].prepare(q,t);
        }
        auto all=transfer(q,[](int l,int n,int j,int u){
            return Row{tables[l].data[n][j][u],j};
        },unit);
        const auto& out=all.h[count];
        cout<<q<<" "<<count;
        for(auto z:{out.direct,out.all[0][0],out.marked[0]})cout<<" "<<z.x<<" "<<z.e;
        cout<<endl;
    }
}
