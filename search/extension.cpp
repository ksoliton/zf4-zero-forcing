// Supplement for the maximum at n=46..51.  P connected, 14<=k<=15.
// Compile as C++20. In the candidate output p,q0,t refer to the pair graph.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <stdexcept>
using namespace std;
using M=unsigned;
constexpr int K=16;
int pc(M x){return popcount(x);}
int first(M x){return countr_zero(x);}
M bit(int i){return M(1)<<i;}
M low(M x){return x&(M(0)-x);}
int c2(int x){return x*(x-1)/2;}
int KK(int m){int z=1;while(c2(z+1)<=m)z++;return c2(z)*(z-2)/3+c2(m-c2(z));}
int L(int q,int p){return p*c2(3*q/p)+3*q%p*(3*q/p);}
int k,p,q0,d[K],W;
M h[K];
uint64_t nodes,graphs,candidates,seqs,eligible;
ofstream out;
int deficit(int n){return n-30;}
bool feasible(int q,int tri,int loss,int limit=1000000){
    for(int n=46;n<=51;n++){
        int A=(n-4)*p-W+tri+q;
        int B=min((n-3)*q-(loss+1)/2,limit+(n-k)*q);
        if(A+(n-k+1)/3+deficit(n)<c2(n)&&A+deficit(n)<B)return true;
    }
    return false;
}
void test(int t){
    if(t<q0)return;
    ++graphs;
    M reached=1,todo=1;
    while(todo){
        M fresh=h[first(todo)]&~reached;
        todo=(todo&(todo-1))|fresh;
        reached|=fresh;
    }
    if(pc(reached)!=k)return;
    int cap=0,edges=0;
    M support=0;
    for(int i=0;i<k;i++){
        int links=0,loose=0;
        for(M b=h[i];b;b&=b-1){
            int a=pc(h[i]&h[first(b)]);
            links+=min(a,6);
            loose+=!a;
            edges+=a>0;
        }
        if(links)support|=bit(i);
        cap+=min(links/2,12-3*((loose+2)/3));
    }
    if(cap<3*q0)return;
    ++eligible;
    static uint64_t tags[1<<K];
    int quads=0;
    for(int i=0;i<k;i++)for(M x=h[i]&(bit(i)-1);x;x&=x-1)
        for(M z=h[i]&h[first(x)]&(bit(first(x))-1);z;z&=z-1){
            M tr=bit(i)|low(x)|low(z);
            for(M v=support^tr;v;v&=v-1){
                uint64_t &stamp=tags[tr|low(v)];
                if(stamp!=eligible)stamp=eligible,++quads;
            }
        }
    for(int q=q0;q<=cap/3;q++)
        if(feasible(q,t,L(q,edges/2),quads+(k-pc(support))*q)){
            ++candidates;
            out<<k<<" "<<p<<" "<<q<<" "<<t<<" ";
            for(int i=0;i<k;i++)for(int j=i+1;j<k;j++)out<<((h[i]>>j)&1);
            out<<"\n";
            return;
        }
}
// Eliminate a vertex of largest residual degree, merging indistinguishable
// choices among vertices with the same degree and same previous neighbours.
void row(M active,int tri);
void choose(M active,int v,M rest,int need,M take,int tri){
    if(!need){
        for(M b=take;b;b&=b-1)tri+=pc(h[first(b)]&h[v]),h[first(b)]|=bit(v);
        h[v]|=take;
        row(active^bit(v),tri);
        h[v]^=take;
        for(M b=take;b;b&=b-1)h[first(b)]^=bit(v);
        return;
    }
    if(need>pc(rest))return;
    int j=first(rest);
    M cell=0;
    for(M b=rest;b;b&=b-1)if(d[first(b)]==d[j]&&h[first(b)]==h[j])cell|=low(b);
    rest^=cell;
    choose(active,v,rest,need,take,tri);
    while(need&&cell){
        take|=low(cell);cell&=cell-1;
        choose(active,v,rest,--need,take,tri);
    }
}
void row(M active,int tri){
    ++nodes;
    int mx=0,v=-1,rem[K]{},w=0,sum=0;
    M unsat=0;
    for(M b=active;b;b&=b-1){
        int j=first(b);
        int a=rem[j]=d[j]-pc(h[j]);
        if(a>mx)mx=a,v=j;
        if(a)unsat|=bit(j);
        sum+=a; w+=c2(a);
    }
    if(!mx){test(tri);return;}
    if(mx>=pc(unsat))return;
    int ub=tri+min(w/3,KK(sum/2));
    if(ub<q0){
        int extra=0;
        for(M b=unsat;b;b&=b-1){
            int i=first(b),s[K]{};
            for(M g=unsat^bit(i);g;g&=g-1)++s[pc(h[i]&h[first(g)])];
            int need=rem[i];
            for(int j=pc(h[i]);j>0&&need;j--){
                int a=min(s[j],need);extra+=j*a;need-=a;
            }
        }
        if(ub+extra/2<q0)return;
    }
    choose(active,v,unsat^bit(v),mx,0,tri);
}
void evaluate(){
    const int leaves=int(count(d,d+k,1));
    int ub=0,prefix=0,edges=0;
    W=0;
    for(int i=0;i<k;i++){
        int a=d[i];
        prefix+=a;
        int rhs=i*(i+1);
        for(int j=i+1;j<k;j++)rhs+=min(i+1,d[j]);
        if(prefix>rhs)return;
        int link=0;
        for(int j=0;j<a+(i<a);j++)if(i!=j)link+=min({6,d[i]-1,d[j]-1});
        int loose=max(0,a+1-k+leaves);
        ub+=min(link/2,12-3*((loose+2)/3));
        W+=c2(a);
    }
    for(int j=2;j<=7;j++){
        int z=0,s=0;
        while(z<k&&d[z]>=j)s+=d[z++];
        edges+=min({c2(z),p-k+z,s/2});
    }
    int r=p-k+1;
    int upper=min({ub/3,edges/3,r+KK(r),30});
    for(q0=max(p-1,25);q0<=upper;q0++)
        if(feasible(q0,q0,L(q0,p-leaves))){
            ++seqs;
            row(bit(k)-1,0);
            break;
        }
}
void rec(int i,int left,int cap){
    if(i==k){if(!left)evaluate();return;}
    for(int a=min(cap,left-(k-i-1));a*(k-i)>=left;--a){
        d[i]=a;
        rec(i+1,left-a,a);
    }
}
int main(int argc,char**argv){
    if(argc!=2)return 2;
    out.open(argv[1]);if(!out)return 3;
    for(k=14;k<=15;k++)for(p=25;p<=28;p++){
        rec(0,2*p,12);
        cout<<"k="<<k<<" p="<<p<<" cumulative sequences="<<seqs<<" nodes="<<nodes<<" graphs="<<graphs<<" eligible="<<eligible<<" left="<<candidates<<endl;
    }
    out.close();return !out;
}
