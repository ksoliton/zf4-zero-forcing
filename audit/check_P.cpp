// Canonize both P lists, compare all codes and recheck obstructions
// on each distinct graph. No degree-sequence or generator code included.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <tuple>
using namespace std;
constexpr int N=16;
using Mask=unsigned;
using Code=array<Mask,N>;
struct Graph {
    int n,p,q,t;
    Code adj{};
    bool edge(int a,int b)const{return (adj[a]>>b)&1;}
    bool triangle(int a,int b,int c)const{return edge(a,b)&&edge(a,c)&&edge(b,c);}
};
using Item=tuple<int,int,int,int,Code>;
int choose2(int d){return d*(d-1)/2;}
Mask bit(int i){return Mask(1)<<i;}
int low(Mask z){return countr_zero(z);}
int size_of(Mask z){return int(popcount(z));}
void require(bool ok,const char* explanation){
    if(!ok)throw runtime_error(explanation);
}
// Select a vertex by its ordered list of neighbors already selected,
// then by its degree. Branch on ties, modulo exact transposition twins.
Code canonical(const Graph &g,Mask available,Code ord,int i){
    if(!available){
        Code c{};
        for(int a=0;a<i;a++)for(int b=0;b<a;b++)
            if(g.edge(ord[a],ord[b])) c[a]|=bit(b);
        return c;
    }
    Mask ties=0;
    int optimum=-1;
    for(Mask w=available;w;w&=w-1){
        int v=low(w), value=size_of(g.adj[v]);
        for(int j=0;j<i;j++)value=2*value+int(g.edge(v,ord[j]));
        if(value>optimum){optimum=value;ties=0;}
        if(value==optimum)ties|=bit(v);
    }
    Code best;best.fill(~0u);
    while(ties){
        int v=low(ties);
        ties-=bit(v);
        for(Mask z=ties;z;z&=z-1){
            int u=low(z);
            if(!((g.adj[v]^g.adj[u])&~(bit(v)|bit(u))))ties-=bit(u);
        }
        ord[i]=v;
        best=min(best,canonical(g,available^bit(v),ord,i+1));
    }
    return best;
}

// Independent exclusion: count unions of triples/quadruples literally.
void inspect(const Graph &g){
    int k=g.n, edges=0, touched=0,tri=0;
    Mask active=0, in4=0;
    int incident[N]{};
    int comp[N]{};
    for(int i=0;i<k;i++){
        comp[i]=i;
        for(int j=0;j<i;j++){
            edges+=int(g.edge(i,j));
            if(g.edge(i,j)){
                int z=comp[j];
                for(int u=0;u<=i;u++)if(comp[u]==z)comp[u]=comp[i];
            }
            for(int l=0;l<j;l++){
                if(g.edge(i,j)||g.edge(i,l)||g.edge(j,l))++touched;
                if(g.triangle(i,j,l)){
                    ++tri;
                    ++incident[i];++incident[j];++incident[l];
                    active|=bit(i)|bit(j)|bit(l);
                    if(g.adj[i]&g.adj[j]&g.adj[l])
                        in4|=bit(i)|bit(j)|bit(l);
                }
            }
        }
    }
    require(edges==g.p && tri==g.t,"wrong graph metadata");
    int classes=int(set<int>(comp,comp+k).size());
    require(classes==1 || classes==2,"too many components");
    int cnt[2]{},quads=0;
    int hsum[2]{}, high[2]{}, centers[2]{};
    for(int i=0;i<k;i++){
        int j=int(comp[i]!=comp[0]);
        ++cnt[j];
        centers[j]+=!!(in4&bit(i));
        int empty=0;
        for(int u=0;u<k;u++)
            if(g.edge(i,u)&&!(g.adj[i]&g.adj[u])) ++empty;
        int limit=min(incident[i],3*(4-(empty+2)/3));
        hsum[j]+=limit;
        high[j]+=limit>=10;
        if(!(active&bit(i)))continue;
        for(int a=0;a<i;a++)if(active&bit(a))
            for(int b=0;b<a;b++)if(active&bit(b))
                for(int c=0;c<b;c++)if(active&bit(c))
                    quads+=g.triangle(i,a,b)||g.triangle(i,a,c)||
                           g.triangle(i,b,c)||g.triangle(a,b,c);
    }
    int upper=tri;
    if(classes==2){
        // Each side separately obeys its own integer incidence bound.
        upper=0;
        for(int j=0;j<2;j++){
            int sum=hsum[j]-max(0,high[j]-centers[1-j]);
            upper+=min(4*cnt[1-j],sum/3);
        }
    }else upper=min(upper,hsum[0]/3);
    for(int n=k;n<=44;n++){
        for(int q=g.q;q<=upper;q++){
            int lowerA=touched+(n-k)*g.p-(2*g.p-q);
            int upperB=quads+(n-size_of(active))*q;
            require(lowerA>=choose2(n)||lowerA>=upperB,"potential P not excluded");
        }
    }
}
set<Item> load(const string &path){
    ifstream in(path);
    require(bool(in),"cannot open P list");
    set<Item> unique;
    int rows=0;
    int n,p,q,t;
    string s;
    while(in>>n>>p>>q>>t>>s){
        require(n>=13 && n<N && (int)s.size()==choose2(n) &&
                s.find_first_not_of("01")==string::npos,"invalid graph encoding");
        Graph g{n,p,q,t};
        int at=0;
        for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)
            if(s[at++]=='1'){g.adj[i]|=bit(j);g.adj[j]|=bit(i);}
        if(unique.emplace(n,p,q,t,canonical(g,bit(n)-1,{},0)).second)
            inspect(g);
        ++rows;
    }
    require(in.eof() && rows,"empty or truncated input");
    cout<<path<<" records="<<rows<<" distinct="<<unique.size()<<endl;
    return unique;
}
int main(int argc,char **argv){
    auto a=load("independent_P.txt");
    auto b=load(argc>=2?argv[1]:"../proof/fastP.txt");
    require(a==b,"different isomorphism classes");
    map<int,int> counts;
    for(auto &[k,p,q,t,c]:a)counts[k]++;
    for(auto &[k,x]:counts)cout<<"k="<<k<<" distinct="<<x<<endl;
    cout<<"Canonical graph sets identical. No surviving P."<<endl;
}
