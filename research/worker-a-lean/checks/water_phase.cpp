// Nonnegative dyadic convolution. Every division rounds upward.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using W=uint64_t;
using U=uint32_t;
constexpr int P=96, Q=33, B=24;
constexpr W M=W(1)<<B;
W ceil_shift(W x,int n) {
    return n<=0 ? x<<(-n) : n>=64 ? W(x!=0) : (x>>n)+((x&((W(1)<<n)-1))!=0);
}
struct Value {
    int e=0;
    U hi=0;
    bool flat=true;
    U a[P]={};
    void set(W n,int exp) {
        if(!n) {hi=0;return;}
        int d=64-__builtin_clzll(n)-B;
        e=exp+d;hi=ceil_shift(n,d);flat=true;
    }
    void read() {
        cin>>e;
        for(U &x:a) {cin>>x;hi=max(hi,x);}
        assert(cin && hi<=M && hi); flat=false;
    }
    W get(int h) const {return flat?hi:a[h];}
    void add(const Value& y,bool take_max=false) {
        if(!y.hi)return;
        if(!hi) {*this=y;return;}
        int z=max(e,y.e);
        auto combine=[&](W x,W v) {
            x=ceil_shift(x,z-e);v=ceil_shift(v,z-y.e);
            return take_max?max(x,v):x+v;
        };
        W m=combine(hi,y.hi);
        int d=(m>M);
        bool f=flat && y.flat;
        if(!f) for(int i=0;i<P;i++)
            a[i]=ceil_shift(combine(get(i),y.get(i)),d);
        flat=f;hi=ceil_shift(m,d);e=z+d;
        assert(hi<=M);
    }
    Value scale(W k,int exp=0) const {
        Value v;
        if(!k || !hi)return v;
        assert(k<=(W(1)<<32));
        v.set(hi*k,e+exp);
        v.flat=flat;
        if(!flat)for(int i=0;i<P;i++)v.a[i]=ceil_shift(W(a[i])*k,v.e-e-exp);
        return v;
    }
};

struct Entry {
    int k;
    Value p;
    W sum=0;
    int lo=0,hi=P;
    Value apply(const Value& v,bool simple) const {
        Value out;
        if(!v.hi)return out;
        // At most 96 products of two 24-bit values in each sum.
        if(simple||v.flat) {out.set(sum*v.hi,v.e+p.e);return out;}
        W x[P]={};
        U dup[2*P];
        copy(v.a,v.a+P,dup);copy(v.a,v.a+P,dup+P);
        for(int j=lo;j<hi;j++)if(p.a[j]){
            W w=p.a[j];
            for(int i=0;i<P;i++)x[i]+=w*dup[i+j];
        }
        W m=*max_element(x,x+P);
        if(!m)return out;
        out.set(m,v.e+p.e);
        out.flat=false;
        for(int i=0;i<P;i++)out.a[i]=ceil_shift(x[i],out.e-v.e-p.e);
        return out;
    }
};
struct Block {
    vector<Entry> law[Q][Q][5];
    int rates[3][5][5]={};
    void read(int t){
        for(auto &r:rates)for(auto &s:r)for(int i=0;i<t;i++)cin>>s[i];
        int n,j,l,k;
        while(cin>>n && n>=0){
            cin>>j>>l>>k;
            assert(0<=j && n+j<Q && 0<=k && k<=n+j && 0<=l && l<t);
            Entry x;x.k=k;x.p.read();
            for(auto a:x.p.a)x.sum+=a;
            while(!x.p.a[x.lo])++x.lo;
            while(!x.p.a[x.hi-1])--x.hi;
            law[n][j][l].push_back(x);
        }
        assert(cin);
    }
};
int pin_total,pin_count;
Value payoff[2];
Block block[2];

int index4(int n,int a,int b,int c,int q){
    // Enumerate compositions by cumulative sums.
    int h=n+a+b+c,m=n+a+b,r=n+a;
    assert(n>=0 && a>=0 && b>=0 && c>=0 && h<=q);
    return h*(h+1)*(h+2)*(h+3)/24+m*(m+1)*(m+2)/6+r*(r+1)/2+n;
}
Value solve(int q,int which,int limit){
    int count=(q+1)*(q+2)*(q+3)*(q+4)/24;
    vector<Value> prev(count),next(count);
    for(int b=9;b>=0;b--){
        auto& law=block[b==9];
        int t=(b==9?4:5);
        // Dependence on the oldest departures enters only in the mixing
        // coefficients. Reuse the same conditional continuation for all.
        for(int n=0;n<=q;n++)
        for(int a=0;a<=q-n;a++)
        for(int d=0;d<=q-n-a;d++){
            if((b==0 && (n+a!=q || d)) || (b==1 && n+a+d!=q))continue;
            int maxj=b<2?0:q-n-a;
            int cap=min(maxj,max(1,min(pin_count,pin_total-n)));
            Value sums[Q],rates[3][Q];
            for(int j=0;j<=maxj;j++){
                int last=min(d,q-n-a-j);
                bool simple=b>=2 && (n+j>limit || a>limit || (b>=3 && d>limit));
                Value slot[5];
                bool pin=j && j<=cap;
                for(int u=0;u<(pin?t:1);u++){
                    Value& s=pin?slot[u]:sums[j];
                    for(auto &e:law.law[n][j][u]){
                        auto& v=b==9?payoff[which]:next[index4(e.k,n+j-e.k,a,last,q)];
                        s.add(e.apply(v,simple));
                    }
                }
                if(!pin)continue;
                for(int u=0;u<t;u++)rates[0][j].add(slot[u].scale(45,-16));
                rates[1][j]=rates[0][j];
                for(int g:{b>=4?1:0,2})for(auto &schedule:law.rates[g]){
                    Value s;
                    for(int u=0;u<t;u++)s.add(slot[u].scale(3*schedule[u],-16));
                    rates[g==2?1:2][j].add(s,true);
                }
            }
            for(int c=0;c<=(b<2?0:q-n-a-d);c++){
                Value out=sums[0];
                // Order selected sets by first label, with the youngest
                // first. On that label use the full slot schedule. Only
                // the rest of the set uses a uniform maximum.
                Value base[Q],coeff[3][Q];
                base[0].set(1,0);
                for(int i=0;i<maxj;i++){
                    int g=i<maxj-d-c?0:(i<maxj-d?1:2);
                    int h=g==0?15:(g==2 && b>=4?64:32);
                    for(int j=i+1;j>0;j--){
                        if(j<=cap)coeff[g][j].add(base[j-1]);
                        base[j].add(base[j-1].scale(3*t*h,-16));
                    }
                }
                for(int j=1;j<=cap;j++)for(int g=0;g<3;g++){
                    auto &w=coeff[g][j];
                    if(w.hi)out.add(rates[g][j].scale(w.hi,w.e));
                }
                for(int j=cap+1;j<=maxj;j++)
                    out.add(sums[j].scale(base[j].hi,base[j].e));
                prev[index4(n,a,d,c,q)]=out;
            }
        }
        next.swap(prev);
    }
    W w=1;
    Value total;
    for(int n=0;n<=q;n++){
        total.add(next[index4(n,q-n,0,0,q)].scale(w,-q));
        w=w*(q-n)/(n+1);
    }
    return total;
}
int main(int argc,char **argv){
    assert(argc==4);
    int lo=stoi(argv[1]),hi=stoi(argv[2]),limit=stoi(argv[3]);
    assert(2<=lo && lo<=hi && hi<Q);
    int size;cin>>size>>pin_total>>pin_count;assert(size==P);
    for(auto &f:payoff)f.read();
    block[0].read(5);block[1].read(4);
    for(int q=lo;q<=hi;q++){
        cout<<q;
        for(int h=0;h<2;h++){
            auto z=solve(q,h,limit);
            cout<<" "<<z.get(0)<<" "<<z.e;
        }
        cout<<endl;
    }
}
