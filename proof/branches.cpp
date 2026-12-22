/*
 * Global certificate for connected H-components with k >= 14.
 * No precomputed data. C++17. All bounds and loop limits are proved in the manuscript.
 *
 * Threshold convention (Section 5 of the manuscript):
 *   d(G) = min(c_2 - c_3, c_4 - c_3) > mu_n, where
 *     mu_n = 0        for 14 <= n <= 44 (excluding any non-unimodal graph),
 *     mu_45 = 5       for n = 45        (proving the extremal bound M(45) <= 5),
 *     mu_n = n - 30   for 46 <= n <= 51 (proving M(n) <= n - 30).
 * For the complete classification of all minimal counterexamples at n = 45
 * (valley depth >= 1, i.e., mu = 0), see search/minimal.cpp and audit/degree_audit.cpp.
 *
 * With --through-51, check that all remaining cases are covered by the
 * separate bipartite and connected-P verifiers for orders 46..51.
 */
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
using namespace std;
namespace {
constexpr int N=51, P=36;
int pairs(int a){return a*(a-1)/2;}
int triangle_bound(int r){
    int z=1;
    while(pairs(z+1)<=r) ++z;
    return r+pairs(z)*(z-2)/3+pairs(r-pairs(z));
}
int loss(int q,int m){
    if(!q)return 0;
    if(m<=0) throw logic_error("triangle without a supporting edge");
    int a=3*q/m, b=(3*q)%m;
    return m*pairs(a)+b*a;
}
struct State {
    int wedge=-1, net=-10000;
    void include(int w,int j) {wedge=max(wedge,w); net=max(net,j);}
    bool present()const {return wedge>=0;}
};
State table[N+1][P+1][2*P+1];   // connected branch: vertices, edges, triples
int d[N+1],edge_count;
uint64_t lists=0,accepted=0;
void check(int s){
    ++lists;
    if(s<2 || d[0]>=s)return;
    int w=0,total=0,prefix=0;
    const int leaves=int(count(d,d+s,1));
    for(int i=0;i<s;i++){
        const int a=d[i];
        prefix+=a;
        // Necessary incidence bounds at the ends of constant runs.
        if(i+1==s || a!=d[i+1]){
            int rhs=i*(i+1);
            for(int j=i+1;j<s;j++)rhs+=min(d[j],i+1);
            if(prefix>rhs)return;
        }
        w+=pairs(a);
        int adjacent_leaves=a>=2 ? max(0,a+1-s+leaves) : 0;
        total+=min(pairs(a),12-3*((adjacent_leaves+2)/3));
    }
    ++accepted;
    const int cap=min(triangle_bound(edge_count-s+1),total/3);
    if(cap>2*edge_count)throw logic_error("triple bound");
    for(int q=0;q<=cap;q++)
        table[s][edge_count][q].include(w,2*w-loss(q,edge_count-leaves));
}
void partitions(int rem,int cap,int s){
    if(!rem){check(s);return;}
    if(s==edge_count+1)return;
    for(int a=min(cap,rem);a>0;--a){
        d[s]=a;
        partitions(rem-a,a,s+1);
    }
}
// If P has two branches, H is bipartite with those two parts.
// Combine maxima independently, a relaxation of simultaneous feasibility.
State two_branches(int k,int p,int q){
    State out;
    for(int x=2;x<=k/2;x++){
        int y=k-x;
        if(4*x<k-1)continue;
        for(int e=x-1;e<=p-y+1;e++)
            for(int f=max(0,q-4*x);f<=min(q,4*y);f++){
                auto a=table[x][e][f], b=table[y][p-e][q-f];
                if(a.present()&&b.present())out.include(a.wedge+b.wedge,a.net+b.net);
            }
    }
    return out;
}
}
int main(int argc,char**argv){
    const bool extended=argc==2 && string(argv[1])=="--through-51";
    if(argc>1&&!extended)return 2;
    const int end=extended?51:45;
    int pmax=0;
    for(int n=14;n<=end;n++){
        int coef=max({n-5,2*n-21,3*(n-16)});
        pmax=max(pmax,(3*pairs(n)-1)/coef);
    }
    if(pmax>P)return 3;
    for(edge_count=1;edge_count<=pmax;++edge_count)partitions(2*edge_count,12,0);
    cout<<"p_max="<<pmax<<" degree_lists="<<lists<<" retained="<<accepted<<endl;
    uint64_t checked=0,failed=0;
    for(int n=14;n<=end;n++){
        int coef=max({n-5,2*n-21,3*(n-16)});
        int threshold=(n<=44?0:(n==45?5:n-30));
        int surviving=0, max_k=0;
        for(int p=1;coef*p<3*pairs(n);p++){
            for(int k=14;k<=min(n,p+2);k++){
                for(int q=1;q<=2*p;q++){
                    for(State b:{table[k][p][q],two_branches(k,p,q)}){
                        if(!b.present())continue;
                        ++checked;
                        int A=max((coef*p+2)/3,(n-4)*p+2*q-b.wedge);
                        int twice_diff=2*((n-5)*q-(n-4)*p)+b.net;
                        if(twice_diff<=0 || A+(n-k+1)/3>=pairs(n)-threshold)continue;
                        ++surviving;
                        max_k=max(max_k,k);
                        if(extended)cout<<"state "<<n<<" "<<k<<" "<<p<<" "<<q<<" "<<A<<" "<<twice_diff/2<<endl;
                        if(n<=45 || k>15 || p<25 || p>28 || q<max(25,p-1) || q>30 || A<1000) {
                            ++failed;
                            cout<<"unexpected state "<<n<<" "<<k<<" "<<p<<" "<<q<<endl;
                        }
                    }
                }
            }
        }
        if(n>=45 || surviving)cout<<"n="<<n<<" surviving="<<surviving<<" max_k="<<max_k<<endl;
    }
    cout<<"checked_states="<<checked<<" unexpected_states="<<failed<<endl;
    return (failed || !checked)?1:0;
}
