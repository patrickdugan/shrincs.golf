// Retain the next block's activation count and the total suffix count.
// q=8. The last total (16) collects all higher counts.
#define COVERAGE_LIBRARY
#include "coverage_transfer.cpp"

constexpr int L=8, Tail=2*L, Sleep=2;
int goal;
struct Counts {
    Mass h[Tail+1][L+1];
    Counts operator+(const Counts& b)const{
        Counts z;
        for(int i=0;i<=goal;i++)for(int r=0;r<=min(i,L);r++)
            z.h[i][r]=h[i][r]+b.h[i][r];
        return z;
    }
    Counts operator*(V v)const{
        Counts z;
        for(int i=0;i<=goal;i++)for(int r=0;r<=min(i,L);r++)
            z.h[i][r]=h[i][r]*v;
        return z;
    }
    void maximize(const Counts& b){
        for(int i=0;i<=goal;i++)for(int r=0;r<=min(i,L);r++)
            h[i][r].maximize(b.h[i][r]);
    }
};

struct Cell {vector<Mass> data[L+1][6];};
Cell cells[10][L+1][L+1][L+1][L+1][Sleep+1];
struct Row {
    int l,n,j,u,a,k=0;
    const vector<Mass>& coeff(int r,int i=0)const{
        int s=goal==Tail ? L-r : min(L-r,i-r);
        int c=goal==Tail ? s : min(s,max(0,goal-i-j));
        // At most r next activations can overlap a sleeping label.
        int sleep=min({Sleep,L-r-n-j,max(0,a-r)});
        return cells[l][n+j][r][s][c][sleep].data[j][u];
    }
    bool empty()const{return coeff(0).empty();}
    size_t size()const{return coeff(0).size();}
    Row operator[](int i)const{return {l,n,j,u,a,i};}
    Counts operator*(const Counts& b)const{
        Counts z;
        for(int i=0;i<=goal;i++){
            int t=min(Tail,i+j);
            if(t>goal)continue;
            for(int r=0;r<=min(i,L-n-j);r++)
                z.h[t][j]=z.h[t][j]+coeff(r,i)[k]*b.h[i][r];
        }
        return z;
    }
};

int main(){
    int cap;
    cin>>cap;
    assert(cap>=L && cap<Q);
    raw[0].read(5,cap);
    raw[1].read(4,cap);
    Counts unit;
    unit.h[0][0].direct=unit.h[0][0].all[0][0]=one;
    auto& tab=tables[0];
    for(int l=0;l<10;l++)
    for(int d=0;d<=L;d++)
    for(int r=0;r<=L-d;r++)
    for(int s=0;s<=L-r;s++)
    for(int c=0;c<=s;c++)
    for(int a=0;a<=min(Sleep,L-r-d);a++){
        tab.prepare(L,l==9?4:5,-1,-1,d);
        for(int j=0;j<=d;j++)for(int u=0;u<6;u++)
            cells[l][d][r][s][c][a].data[j][u]=tab.data[d-j][j][u];
    }
    cin>>ws;
    assert(cin.eof());
    for(goal=0;goal<=Tail;goal++){
        auto out=transfer(L,[](int l,int n,int j,int u,int a){
            return Row{l,n,j,u,a};
        },unit);
        // No off activation is possible before the ring.
        const auto& m=out.h[goal][0];
        cout<<goal;
        for(auto z:{m.direct,m.all[0][0],m.marked[0]})cout<<" "<<z.x<<" "<<z.e;
        cout<<endl;
    }
}
