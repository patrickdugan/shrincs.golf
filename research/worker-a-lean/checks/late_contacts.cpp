// Price one distinguished endpoint by the direct pinned transfer.
// The terminal word must leave a reader at that endpoint. Charge
// possible other terminal residues among all other labels.
#define MEAN_PINNED_LIBRARY
#include "mean_pinned.cpp"

int main(){
    int limit;
    cin>>limit;
    assert(limit==32);
    blocks[0].read(5,limit);
    blocks[1].read(4,limit);
    for(int q=2;q<=limit;q++){
        auto out=transfer(q,[q](int layer,int n,int j,int u){
            const auto& a=blocks[layer==9].law[n][j][u];
            if(layer!=9)return a;
            assert(a.size()==1 && (n+j || !a[0].x));
            int active=max(0,n+j-1);
            int units=min(15*1024,active*1024+15*(q-n-j));
            return vector<V>{a[0]*V::integer(units,-10)};
        },V::integer(1));
        cout<<q<<" "<<out.x<<" "<<out.e<<endl;
    }
}
