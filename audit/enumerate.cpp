// Independent isomorph-free SET of max degree <=4 graphs by adding a
// minimum-degree vertex and canonizing each output. C++20. See run.py.
#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using U = uint64_t;
constexpr int CAP = 12;
using G = array<int,CAP>;
using C = array<int,6>;
using Stats = array<int,7>; // k,Delta,twin,a3,a4,p,q
int n;
int wt(int x){return popcount((unsigned)x);}
int low(int x){return countr_zero((unsigned)x);}
int choose(int x){return x*(x-1)/2;}
void check(bool condition, const char* msg){
    if(!condition) throw runtime_error(msg);
}
int enc[2048],unpack[2048];
// Upper triangle in row-major order. For n=12, pack the first two
// rows (11 and 10 bits with weight<=4) into 10+9 bits by increasing rank.
U encode(const G &h,const G &ord){
    U code=0;
    for(int i=0;i<n-1;i++){
        int row=0;
        for(int j=i+1;j<n;j++) row=(row<<1)|((h[ord[i]]>>ord[j])&1);
        if(n==12 && i<2) code=(code<<(n-i-2))|enc[row];
        else code=(code<<(n-i-1))|row;
    }
    return code;
}
G decode(U code){
    G h{};
    for(int i=n-2;i>=0;i--){
        bool packed=n==12 && i<2;
        int bits=n-1-i-int(packed);
        int row=int(code&((1<<bits)-1));
        code>>=bits;
        if(packed) row=unpack[row];
        for(int j=n-1;j>i;j--,row>>=1) if(row&1){
            h[i]|=1<<j; h[j]|=1<<i;
        }
    }
    return h;
}
string bits(U code){
    G h=decode(code);
    string out;
    for(int i=0;i<n;i++) for(int j=i+1;j<n;j++)
        out.push_back(char('0'+((h[i]>>j)&1)));
    return out;
}
struct Lab {
    U code;
    int aut;
};
// Start with an ordered partition represented by cell bitsets. Each
// refinement splits cells in deterministic order by neighbor counts.
Lab canonize(const G &h,G part,int len){
    while(len<n){
        U unit[CAP], sig[CAP];
        for(int j=0;j<len;j++)
            for(int b=part[j];b;b&=b-1) unit[low(b)]=U(1)<<(3*j);
        for(int v=0;v<n;v++){
            U s=0;
            for(int b=h[v];b;b&=b-1) s+=unit[low(b)];
            sig[v]=s;
        }
        G next{};
        int m=0;
        for(int i=0;i<len;i++){
            const int first=m;
            for(int b=part[i];b;b&=b-1){
                U v=sig[low(b)];
                int j=first;
                while(j<m && sig[low(next[j])]<v) j++;
                if(j==m || sig[low(next[j])]!=v){
                    for(int t=m;t>j;t--) next[t]=next[t-1];
                    next[j]=0;
                    m++;
                }
                next[j]|=b&-b;
            }
        }
        if(m==len) break;
        part=next;
        len=m;
    }
    if(len==n){
        G ord;
        for(int j=0;j<n;j++) ord[j]=low(part[j]);
        return {encode(h,ord),1};
    }
    int a=-1;
    for(int j=0;j<len;j++) if(wt(part[j])>1 && (a==-1||wt(part[j])<wt(part[a]))) a=j;
    int rest=part[a];
    for(int i=len;i>a;i--) part[i]=part[i-1];
    Lab best{~U(0),0};
    for(int b=rest;b;){
        const int v=low(b), mark=1<<v;
        b-=mark;
        int mult=1;
        // Exactly equivalent branches under transpositions of twins.
        for(int t=b;t;t&=t-1){
            int w=low(t);
            if(!((h[v]^h[w])&~(mark|(1<<w)))){
                mult++; b^=1<<w;
            }
        }
        part[a]=mark; part[a+1]=rest^mark;
        Lab z=canonize(h,part,len+1);
        z.aut*=mult;
        if(z.code<best.code) best=z;
        else if(z.code==best.code) best.aut+=z.aut;
    }
    return best;
}
Lab label(const G &h){
    G part{};
    part[0]=(1<<n)-1;
    return canonize(h,part,1);
}
struct Row {
    int aut=0, hits=0;
};
using Table=unordered_map<U,Row>;
Table layer;
// Every graph arises by deleting a vertex of minimum degree. Once
// re-added this vertex has degree <=4 and all older degrees are >= its.
void augment(){
    Table next;
    next.reserve(layer.size()*5);
    int full=(1<<(n-1))-1;
    U trials=0;
    for(const auto &[code,z] : layer){
        n--; G h=decode(code); n++;
        int free=0, mind=4, smallest=0;
        for(int v=0;v<n-1;v++){
            int d=wt(h[v]);
            if(d<4) free|=1<<v;
            if(d<mind) {mind=d; smallest=0;}
            if(d==mind) smallest|=1<<v;
        }
        for(int b=free;;b=(b-1)&free){
            int d=wt(b);
            if(d<=4 && (d<=mind || (d==mind+1 && (smallest&b)==smallest))){
                trials++;
                h[n-1]=b;
                for(int t=b;t;t&=t-1) h[low(t)]|=1<<(n-1);
                Lab a=label(h);
                Row &r=next[a.code];
                check(!r.aut || r.aut==a.aut,"inconsistent group order");
                r.aut=a.aut;
                for(int t=b;t;t&=t-1) h[low(t)]&=full;
            }
            if(!b) break;
        }
    }
    layer.swap(next);
    cout<<" n="<<n<<" augmentations="<<trials<<" all="<<layer.size()<<flush;
}
struct Data {
    C a{},b{},direct{};
    int delta=0,iso=0;
    bool connected=false;
    C at(int m) const {
        if(m==0 && n==5) return direct;
        C r=a;
        r[1]=n+m;
        r[2]=choose(n+m)-(choose(n)-a[2]-choose(iso))-choose(iso+m%2)-m/2;
        for(int j=3;j<=5;j++) r[j]+=m*b[j-1];
        return r;
    }
};
// Start with all singletons as valid (allow one remaining white). For
// each successful nonempty subset of a neighborhood, extend by each
// vertex outside the closed neighborhood. Marks deduplicate all steps.
Data inspect_graph(const G &h){
    Data r;
    int full=(1<<n)-1;
    int seen=1;
    for(int rem=seen;rem;){
        int i=low(rem);
        rem=(rem&(rem-1))|(h[i]&~seen);
        seen|=h[i];
    }
    r.connected=(seen==full);
    unsigned char state[1<<CAP];
    fill(state,state+full+1,static_cast<unsigned char>(0));
    int candidates[5][CAP*16]{}, size[5]{};
    r.a[0]=1;
    for(int i=0;i<n;i++){
        r.iso+=!h[i];
        r.delta=max(r.delta,wt(h[i]));
        state[size_t(1)<<i]=1; r.a[1]++;
        for(int w=h[i];w;w=(w-1)&h[i]){
            int d=wt(w);
            candidates[d][size[d]++]=(w<<4)|i;
        }
    }
    for(int d=1;d<=4;d++)
        for(int j=0;j<size[d];j++){
            int w=candidates[d][j]>>4, i=candidates[d][j]&15;
            if(!state[w]) continue;
            if(state[w]==1) {r.b[d]++;state[w]=2;}
            for(int b=full^(h[i]|(1<<i));b;b&=b-1){
                auto &s=state[w|(b&-b)];
                if(!s) {s=1;r.a[d+1]++;}
            }
        }
    if(n==5){
        for(int mask=0;mask<=full;mask++){
            int w=mask;
            while(w){
                int t=0;
                for(int b=full^w;b;b&=b-1){
                    t=w&~h[low(b)];
                    if(wt(t)==1) break;
                    t=0;
                }
                if(!t) break;
                w^=t;
            }
            r.direct[wt(mask)]+=!w;
        }
    }
    return r;
}

// Verify every record of original/zf4/search.cpp by injecting only two
// observers into a temporary include file (no change to branch rules).
Data current;
U active=0;
U audited=0;
void before_row(int k,const int *adj){
    check(k==n,"order mismatch");
    G h{};
    copy(adj,adj+k,h.begin());
    Lab a=label(h);
    active=a.code;
    auto iter=layer.find(a.code);
    if(iter==layer.end()){
        cerr<<"extra graph "<<n<<" "<<bits(active)<<endl;
        throw runtime_error("extra graph");
    }
    check(a.aut==iter->second.aut,"group mismatch");
    iter->second.hits++;
    current=inspect_graph(decode(active));
    check(current.delta==4,"wrong maximum degree");
}
void after_row(int m,const C& c){
    if(current.at(m)!=c){
        cerr<<"count mismatch "<<n<<" "<<bits(active)<<" m="<<m<<endl;
        throw runtime_error("count mismatch");
    }
    audited++;
}
namespace submission {
#include "instrumented.inc"
}

using Hist=array<int,5>;
bool bad(const C &r){
    for(int j=1;j<=5;j++) for(int l=j+1;l<=5;l++)
        if(r[j]<r[j-1] && r[l]>r[l-1]) return true;
    return false;
}
void report(int verify_to){
    int unique4=0,con=0,con4=0,positive=0;
    int closest=-1000000;
    U rising=0;
    U t=1;
    for(int d=2;d<=n;d++) t*=d;
    if(n>=5 && n<=verify_to){
        submission::k=n;
        submission::best=submission::UP+1;
        submission::tested=submission::hits=0;
        submission::degs[0]=4;
        audited=0;
        submission::lists(1,4);
        cout<<" original="<<submission::tested<<" rows_checked="<<audited
            <<" raw_positive="<<submission::hits<<flush;
    }
    map<Stats,pair<int,U>> distinct;
    map<Hist,pair<U,U>> labelled;
    ofstream out("classes"+to_string(n)+".txt");
    ofstream hist("hist"+to_string(n)+".txt");
    ofstream witnesses("witnesses"+to_string(n)+".txt");
    ofstream cert;
    if(n>=5 && n<=verify_to) cert.open("audit"+to_string(n)+".txt");
    vector<U> ordered;
    ordered.reserve(layer.size());
    for(const auto &[code,z] : layer) ordered.push_back(code);
    sort(ordered.begin(),ordered.end());
    for(U code:ordered){
        Row z=layer.at(code);
        G h=decode(code);
        Hist a{};
        for(int j=0;j<n;j++) a[wt(h[j])]++;
        auto &num=labelled[a];
        num.first++;
        check(z.aut>0 && t%z.aut==0,"invalid orbit");
        num.second+=t/z.aut;
        Data r=inspect_graph(h);
        if(r.connected){
            con++;
            con4+=r.delta==4;
            // Component contributions in an ambient graph of order N>=8.
            // If A<B, the entire c3 must be at least binom(N,2).
            for(int N=max(n,8);N<=44;N++){
                int A=r.a[3]+(N-n)*r.b[2];
                int B=r.a[4]+(N-n)*r.b[3];
                if(A<B){
                    rising++;
                    closest=max(closest,choose(N)-A);
                    check(choose(N)<=A,"small component requires investigation");
                }
            }
            Stats s{n,r.delta,choose(n)-r.a[2],r.a[3],r.a[4],r.b[2],r.b[3]};
            auto &p=distinct[s];
            if(!p.first++) p.second=code;
        }
        if(r.delta<4){check(!z.hits,"unexpected low degree");continue;}
        unique4++;
        if(n<=verify_to){
            if(!z.hits){
                cerr<<"missing graph "<<n<<" "<<bits(code)<<endl;
                throw runtime_error("missing graph");
            }
            cert<<bits(code)<<" "<<z.aut<<" "<<z.hits<<" "<<r.iso;
            for(int j=2;j<=5;j++) cert<<" "<<r.a[j];
            for(int j=2;j<=4;j++) cert<<" "<<r.b[j];
            cert<<"\n";
        }
        for(int m=0;m<=52-n;m++){
            C values=r.at(m);
            bool valley=values[2]>values[3] && values[4]>values[3];
            check(bad(values)==valley && values[5]<=values[4],"valley mismatch");
            if(valley){
                positive++;
                witnesses<<bits(code)<<" "<<m;
                for(int v:values) witnesses<<" "<<v;
                witnesses<<"\n";
            }
        }
    }
    for(auto &[s,z]:distinct){
        for(int a:s) out<<a<<" ";
        out<<z.first<<" "<<bits(z.second)<<"\n";
    }
    for(auto &[s,z]:labelled){
        for(int a:s) hist<<a<<" ";
        hist<<z.first<<" "<<z.second<<"\n";
    }
    cout<<" d4="<<unique4<<" connected="<<con<<" connected4="<<con4
        <<" profiles="<<distinct.size()<<" unique_positive_pairs="<<positive
        <<" local_rises="<<rising;
    if(rising) cout<<" max_pairs_minus_A="<<closest;
}
int main(int argc,char **argv){
    int limit=argc>1?atoi(argv[1]):11,verify_to=argc>2?atoi(argv[2]):10;
    check(limit>=1 && limit<=CAP && verify_to<=limit,"unsupported bounds");
    int idx=0;
    for(int x=0;x<2048;x++) if(wt(x)<=4){
        if(x==1024) check(idx<=512,"bad rank length");
        unpack[idx]=x;enc[x]=idx++;
    }
    check(idx<=1024,"bad rank length");
    layer[0].aut=1;
    for(n=1;n<=limit;n++){
        auto begin=chrono::steady_clock::now();
        augment();
        report(verify_to);
        cout<<" seconds="<<chrono::duration<double>(chrono::steady_clock::now()-begin).count()<<endl;
    }
}
