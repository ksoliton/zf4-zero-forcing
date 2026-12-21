// Connected bipartite H components, orders 14 and 15, maximum degree <=4.
// Enumerate columns by size then by decreasing support. Coordinates with
// identical earlier entries are freely exchangeable. See README.md.
#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using U=unsigned;
constexpr int M=16;
constexpr U bit(int i){return 1u<<i;}
constexpr U low(U w){return w&(U(0)-w);}
int pc(U w){return popcount(w);}
int idx(U w){return countr_zero(w);}
int pairs(int x){return x*(x-1)/2;}
int k,x,y,minimum_edges;
U h[M],full;
vector<U> by_degree[5];
uint64_t nodes,complete,connected,passp,passq,positive;
int maxq[4];
ofstream accepted;
bool passes_connectivity(){
    U seen=1,live=1;
    while(live){
        U add=h[idx(live)]&~seen;
        seen|=add;
        live=(live&(live-1))|add;
    }
    return seen==full;
}
string encode(){
    string code;
    for(int i=0;i<k;i++)for(int j=i+1;j<k;j++)
        code+=char('0'+int(!!(h[i]&bit(j))));
    return code;
}
void inspect(){
    ++complete;
    if(!passes_connectivity())return;
    ++connected;
    int p=0,q=0,aa=0,bb=0;
    // State arrays are reusable since each complete matrix gets its own id.
    static uint64_t epoch=0, pair_seen[1<<M],triple_seen[1<<M],a[1<<M],b[1<<M];
    ++epoch;
    for(int u=0;u<k;u++){
        for(U i=h[u];i;i&=i-1)for(U j=i&(i-1);j;j&=j-1){
            U e=low(i)|low(j);
            if(pair_seen[e]!=epoch && h[idx(i)]!=h[idx(j)]){
                pair_seen[e]=epoch;
                if(++p>28)return;
            }
        }
    }
    if(p<25)return;
    ++passp;
    // Three vertices on one side of a bipartition admit a first move
    // iff some opposite vertex sees exactly two of them in H.
    for(int u=0;u<k;u++){
        for(U i=h[u];i;i&=i-1)for(U j=i&(i-1);j;j&=j-1)
            for(U r=j&(j-1);r;r&=r-1){
                U t=low(i)|low(j)|low(r);
                if(triple_seen[t]==epoch)continue;
                U f=h[idx(i)],g=h[idx(j)],l=h[idx(r)];
                if(f!=g && f!=l && g!=l && ((f&g&~l)|(f&l&~g)|(g&l&~f))){
                    triple_seen[t]=epoch;++q;
                }
            }
    }
    maxq[p-25]=max(maxq[p-25],q);
    if(q<max(25,p-1))return;
    ++passq;
    for(int u=0;u<k;u++){
        U ext=full^(h[u]|bit(u));
        for(U w=h[u];w;w=(w-1)&h[u]){
            if(pair_seen[w]==epoch){
                for(U t=ext;t;t&=t-1){
                    U z=w|low(t);
                    if(a[z]!=epoch){++aa;a[z]=epoch;}
                }
            }else if(triple_seen[w]==epoch){
                for(U t=ext;t;t&=t-1){
                    U z=w|low(t);
                    if(b[z]!=epoch){++bb;b[z]=epoch;}
                }
            }
        }
    }
    accepted<<k<<" "<<x<<" "<<y<<" "<<p<<" "<<q<<" "<<aa<<" "<<bb<<" "<<encode();
    for(int n=46;n<=51;n++){
        int A=aa+(n-k)*p, B=bb+(n-k)*q;
        int cap=pairs(n)-(n-30)-(n-k+1)/3;
        if(A<B && A<cap){
            ++positive;
            accepted<<" n="<<n<<" A="<<A<<" B="<<B<<" cap="<<cap;
        }
    }
    accepted<<"\n";
}
void generate(int j,int maximum,U previous,int e,U free_rows){
    ++nodes;
    if(j==y){
        if(e>=minimum_edges)inspect();
        return;
    }
    // Even assigning maximum to every unfilled column must be enough.
    const int permitted=min(maximum,pc(free_rows));
    const int least=max(1,(minimum_edges-e+(y-j)-1)/(y-j));
    if(least>permitted)return;
    U eq[8]{};
    for(int v=0;v<x;v++)
        for(int w=v+1;w<x;w++)if(h[v]==h[w])eq[v]|=bit(w);
    for(int deg=permitted;deg>=least;deg--){
        for(U support:by_degree[deg]){
            if(deg==maximum && support>previous)continue;
            if(support&~free_rows)continue;
            bool good=true;
            for(U i=support;i;i&=i-1)if(eq[idx(i)]&~support){good=false;break;}
            if(!good)continue;
            U next=free_rows;
            h[x+j]=support;
            for(U b=support;b;b&=b-1){
                int v=idx(b);
                h[v]|=bit(x+j);
                if(pc(h[v])==4)next^=bit(v);
            }
            generate(j+1,deg,support,e+deg,next);
            for(U b=support;b;b&=b-1)h[idx(b)]^=bit(x+j);
            h[x+j]=0;
        }
    }
}
// Upper bound for sum of triples of individual neighborhoods on one side,
// given nonzero degrees <=4 and a known edge total.
int capacity(int edges,int s){
    int excess=edges-s;
    return 4*(excess/3)+int(excess%3==2);
}
int main(){
    bool unexpected=false;
    accepted.open("bipartite_candidates.txt");
    if(!accepted)return 2;
    for(k=14;k<=15;k++){
        full=bit(k)-1;
        for(x=1;x<=k/2;x++){
            auto t=chrono::steady_clock::now();
            y=k-x;
            minimum_edges=k-1;
            while(minimum_edges<=4*x && capacity(minimum_edges,x)+capacity(minimum_edges,y)<25)
                ++minimum_edges;
            if(minimum_edges>4*x){
                cout<<"k="<<k<<" x="<<x<<" eliminated_by_edge_or_triple_bound"<<endl;
                continue;
            }
            for(auto &v:by_degree)v.clear();
            for(U s=bit(x)-1;s;s--)if(pc(s)<=4)by_degree[pc(s)].push_back(s);
            nodes=complete=connected=passp=passq=positive=0;
            fill(maxq,maxq+4,-1);
            generate(0,4,bit(x)-1,0,bit(x)-1);
            if(passq)unexpected=true;
            cout<<"k="<<k<<" x="<<x<<" y="<<y<<" emin="<<minimum_edges<<" calls="<<nodes
                <<" leaves="<<complete<<" connected="<<connected<<" eligible_p="<<passp
                <<" max_q_by_p=";
            for(auto a:maxq)cout<<" "<<a;
            cout<<" eligible_q="<<passq<<" surviving="<<positive
                <<" seconds="<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
        }
    }
    accepted.close();
    return !accepted||unexpected;
}
