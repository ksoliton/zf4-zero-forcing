#include <bit>
#ifdef _MSC_VER
#define __builtin_popcount std::popcount
#define __builtin_ctz std::countr_zero
#endif
// g++ -std=c++17 -O3 search.cpp -o search
// ./search 9    (core orders 5..9, total orders up to 52)
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
using namespace std;
constexpr int MAXK=12, UP=52;
int k, degs[MAXK], h[MAXK];
int best; uint64_t tested, hits;
using Counts=array<int,6>;
int pop(int x) {return __builtin_popcount((unsigned)x);}
int choose2(int x){return x*(x-1)/2;}
bool valley(const Counts& c){
    bool fell=false;
    for(int j=1;j<=5;++j){
        if(c[j]<c[j-1]) fell=true;
        if(fell && c[j]>c[j-1]) return true;
    }
    return false;
}
void evaluate(int query=-1){
    ++tested;
    const int full=(1<<k)-1;
    int g[MAXK], isolates=0;
    for(int i=0;i<k;++i){
        g[i]=full ^ h[i] ^ (1<<i);
        isolates+=(h[i]==0);
    }
    // ok[W] means reducible to at most one white inside the core.
    // An external blue vertex can finish a last singleton.
    bool ok[1<<MAXK]; ok[0]=true;
    Counts a={1,0,0,0,0,0}, b={};
    for(int w=1;w<=full;++w){
        const int j=pop(w);
        if(j>5) continue;
        bool good=(j==1), helper=false;
        for(int blue=full^w;blue;blue&=blue-1){
            int targets=g[__builtin_ctz((unsigned)blue)]&w;
            if(!targets) helper=true;
            else if(!(targets&(targets-1)) && ok[w^targets]) good=true;
            if(good && helper) break;
        }
        ok[w]=good;
        a[j]+=good;
        b[j]+=good && helper;
    }
    for(int m=0;m<=UP-k;++m){
        Counts c=a;
        c[1]=k+m;
        if(!m){
            // Only k=5 can the core graph G have isolated vertices.
            int isoG=0;
            for(int i=0;i<k;++i) isoG+=g[i]==0;
            if(isoG){
                c={1,0,0,0,0,0};
                bool direct[1<<MAXK]; direct[0]=true;
                for(int w=1;w<=full;++w){
                    bool good=false;
                    for(int i=0;i<k;++i) if(!(w>>i&1)){
                        int t=g[i]&w;
                        if(t && !(t&(t-1)) && direct[w^t]) good=true;
                    }
                    direct[w]=good; c[pop(w)]+=good;
                }
            }
        }else{
            c[2]+=m*k-(m%2)*isolates+choose2(m)-m/2;
            for(int j=3;j<=5;++j) c[j]+=m*b[j-1];
        }
        if(query>=0){
            if(m==query){
                for(int x:c) cout<<x<<' ';
                cout<<'\n';
                return;
            }
            continue;
        }
        if(!valley(c)) continue;
        ++hits;
        if(k+m<best){
            best=k+m;
            cout<<"  witness n="<<best<<" c=";
            for(int x:c) cout<<x<<' ';
            cout<<" H_core=";
            for(int i=0;i<k;++i) for(int j=i+1;j<k;++j)
                if(h[i]>>j&1) cout<<i<<'-'<<j<<' ';
            cout<<endl;
        }
        break;
    }
}
// Fix a nonincreasing degree list. Among future vertices of equal degree
// and equal adjacency to previous rows, place this row's neighbors first.
void row(int i);
void select_edges(int i,int j,int need,int forbidden){
    if(need<0 || need>k-j) return;
    if(!need){row(i+1);return;}
    int group=0;
    for(int q=j;q<k;++q)
        if(degs[q]==degs[j] && !((h[q]^h[j])&((1<<i)-1))) group|=1<<q;
    if(!(forbidden>>j&1) && pop(h[j])<degs[j]){
        h[i]|=1<<j; h[j]|=1<<i;
        select_edges(i,j+1,need-1,forbidden);
        h[i]^=1<<j; h[j]^=1<<i;
    }
    select_edges(i,j+1,need,forbidden|group);
}
void row(int i){
    if(i==k){evaluate();return;}
    for(int j=i;j<k;++j){
        int d=degs[j]-pop(h[j]);
        if(d<0 || d>k-i-1) return;
    }
    select_edges(i,i+1,degs[i]-pop(h[i]),0);
}
void lists(int i,int sum){
    if(i==k){if(sum%2==0)row(0);return;}
    for(int d=degs[i-1];d>=0;--d){degs[i]=d;lists(i+1,sum+d);}
}
int main(int argc,char** argv){
    // For a test case read k, m, then an upper-triangular adjacency string of H_core.
    if(argc==2 && string(argv[1])=="--counts"){
        string bits; int m;
        while(cin>>k>>m>>bits){
            if(k<5 || k>MAXK || m<0 || m>UP-k ||
               int(bits.size())!=choose2(k) || bits.find_first_not_of("01")!=string::npos) return 2;
            fill(h,h+MAXK,0);
            int pos=0, delta=0;
            for(int i=0;i<k;++i) for(int j=i+1;j<k;++j)
                if(bits[pos++]=='1'){h[i]|=1<<j; h[j]|=1<<i;}
            for(int i=0;i<k;++i) delta=max(delta,pop(h[i]));
            if(delta!=4) return 2;
            evaluate(m);
        }
        return 0;
    }
    int limit=argc>1?atoi(argv[1]):9;
    if(limit<5 || limit>MAXK) return 2;
    for(k=5;k<=limit;++k){
        best=UP+1;tested=hits=0;degs[0]=4;
        lists(1,4);
        cout<<"k="<<k<<" generated="<<tested<<" with_witness="<<hits
            <<" min_order="<<(best>UP?"none_through_52":to_string(best))<<endl;
    }
}
