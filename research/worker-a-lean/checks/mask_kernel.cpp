// Positive contact expansion for one fixed target and one random donor.
// All masses use a common dyadic scale. Wider products round upward.
#include <array>
#include <cassert>
#include <cstdint>
#include <deque>
#include <iostream>
#include <vector>
using namespace std;
using U=uint64_t;
using W=__uint128_t;
constexpr int M=2203,B=50;
constexpr U S=U(1)<<B;
using Row=array<U,M>;

U ceil2(W a,int b){
    W z=(a+((W(1)<<b)-1))>>b;
    assert(z<=UINT64_MAX);
    return U(z);
}
void add(U& x,U y){
    assert(UINT64_MAX-x>=y);
    x+=y;
}
U sum(const Row& v){
    U a=0;
    for(U x:v)add(a,x);
    return a;
}

// Orient the final target bit to zero. For a gap of g bits, n=2^g,
// target suffix z is even. The allowed previous positions in coordinates
// multiplied by n form a cyclic interval ending at t+z or n-1-t-z.
Row step(const Row& v,int g){
    int n=1<<g;
    assert(g>=1 && g<=10);
    Row src{},out{},mx{};
    for(int i=0;i<M;i++)src[n*i%M]=v[i];
    vector<U> window(M+n);
    U a=0;
    for(int j=1;j<n;j++)add(a,src[M-j]);
    for(int i=0;i<M+n;i++){
        add(a,src[i%M]);
        window[i]=a;
        a-=src[(M+i+1-n)%M];
    }
    for(int parity=0;parity<2;parity++){
        deque<int> q;
        for(int i=parity;i<M+n-2;i+=2){
            while(!q.empty() && q.front()<=i-n)q.pop_front();
            while(!q.empty() && window[q.back()]<=window[i])q.pop_back();
            q.push_back(i);
            if(i>=n-2)mx[i-n+2]=window[q.front()];
        }
    }
    for(int i=0;i<M;i++)out[i]=ceil2(max(mx[i],mx[(M+1-i)%M]),g);
    return out;
}

int main(int argc,char** argv){
    bool blocks=argc==2 && string(argv[1])=="--blocks";
    bool joint=argc==2 && string(argv[1])=="--joint";
    assert(argc==1 || joint || blocks);
    int b;
    while(cin>>b){
        if(b<0){
            Row v{};
            for(auto &x:v)cin>>x;
            for(auto x:step(v,-b))cout<<x<<" ";
            cout<<"\n";
            continue;
        }
        Row reward{},early{},end{};
        for(U& x:reward)cin>>x;
        cin>>early[1];
        end[1]=early[1];
        if(joint){
            cin>>early[0]>>end[0]>>end[2];
            assert(reward[1]>=early[1]);
        }
        Row boundary=reward,first{};
        if(blocks){
            assert(10<=b && b<=45 && b%5==0);
            cin>>boundary[0]>>first[M/2];
            first[0]=boundary[0];
            first[M/2+1]=first[M/2];
        }
        assert(cin && b<49);
        vector<Row> last;
        vector<U> mass;
        U total=S,terminal=0;
        for(int j=b+!blocks;j<=49;j++){
            Row w{};
            U base=ceil2(W(S)*(((U(1)<<(j+1))+M-1)/M),j+1);
            for(int g=11;g<=int(last.size());g++)
                add(base,ceil2(W(mass[last.size()-g])*(((U(1)<<g)+M-1)/M),g));
            w.fill(base);
            for(int g=1;g<=10 && g<=int(last.size());g++){
                if(!mass[last.size()-g])continue;
                Row c=step(last[last.size()-g],g);
                for(int i=0;i<M;i++)add(w[i],c[i]);
            }
            const Row& inc=j==49?end:blocks && j==b?first:
                blocks && j%5==0?boundary:j>=10?reward:early;
            // A terminal label can also read the preceding sibling.
            if(j==49)terminal=ceil2(W(w[0])*((W(1)<<24)+inc[0]),24);
            for(int i=0;i<M;i++)w[i]=ceil2(W(w[i])*inc[i],24);
            last.push_back(w);
            mass.push_back(sum(w));
            add(total,mass.back());
        }
        cout<<total<<" "<<terminal<<"\n";
    }
}
