// Independent frequency enumeration. Intended for 13 <= k <= n <= 44.
// No graph isomorphism code, no shared source with proof/bounds.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <tuple>
#include <vector>
using namespace std;
constexpr int start=13,last=44;
int bi(int x){return x*(x-1)/2;}
int tri(int x){return x*(x-1)*(x-2)/6;}
int even_cost(int total,int cells){
    int floor=total/cells, up=total%cells;
    return bi(floor)*(cells-up)+bi(floor+1)*up;
}
using Item=tuple<int,int,int,string>;
set<Item> valid;
int hist[13]{};
int trmax[100]{}, emax=0;
int nlb[45][100]{}, low[100]{}, high[100]{};
uint64_t visited=0,possible=0;
int feasible[45]{};

void examine(int p,int k){
    ++visited;
    // Materialize positive degrees in ASCENDING order.
    int x[45], c=0, twos=k-hist[1], slots=0;
    for(int a=1;a<=12;a++){
        if(hist[a] && a>=k)return;
        slots+=hist[a]*bi(a);
        for(int j=0;j<hist[a];j++) x[c++]=a;
    }
    if(twos<3 || p<k-2)return;
    // For a prefix consisting of the smallest k-r vertices, count
    // their stubs. Bound internal edges in the remaining r vertices.
    int top[45]{}, outside=0, guaranteed=0;
    for(int r=k;r>0;--r){
        const int remaining=2*p-outside;
        const int inside=p-outside;
        const int omit=k-r;
        int supply=0;
        for(int a=1;a<=min(r-1,12);a++) supply+=(r-a)*hist[a];
        if(omit && x[omit-1]>=r){
            // Some of the small degrees >=r. Then every degree among
            // the largest r is >=r, so all deficits are outside.
            if(remaining>r*(r-1)+r*omit-supply)return;
        }else if(remaining>r*(r-1)+outside) return;
        top[r]=min({p-(outside+1)/2,bi(r),inside+bi(omit),p-max(0,omit-1)});
        if(top[r]<0)return;
        if(inside>0 && 4*inside>=r*r){
            int w=2*even_cost(2*inside,r)+2*inside-r*inside;
            guaranteed=max(guaranteed,(w+2)/3);
        }
        outside+=x[k-r];
    }
    int support=top[twos];
    if(support==0)return;
    int sum=0, active=twos;
    for(int degree=2;degree<8;degree++){
        sum+=top[active];
        active-=hist[degree];
    }
    int upper=sum/3, local=0;
    // For each degree take the highest a entries other than itself.
    for(int a=1,r=k;a<=12;a++)if(hist[a]){
        int need=a, incidences=0;
        for(int d=12;d>=1 && need;d--){
            int t=min(need,hist[d]-int(d==a));
            need-=t;
            incidences+=t*min({6,d-1,a-1});
        }
        int capacity=min(incidences/2,12);
        for(int j=0;j<hist[a];j++,r--){
            upper=min(upper,trmax[top[r]]+local);
            local+=capacity;
        }
    }
    upper=min(upper,local/3);
    if(upper<1)return;
    ++possible;
    // Try every candidate q, n. No rearranging the inequalities into
    // a linear interval for n, hence no sign or division conventions.
    for(int q=1;q<=upper;q++){
        const int adj=slots-max(q,guaranteed)+2*p-q;
        const int overlap=(even_cost(3*q,support)+1)/2;
        for(int n=max(k,low[p]);n<=high[p];n++){
            int A=max(nlb[n][p],(n-2)*p-adj);
            int B=(n-3)*q-overlap;
            if(A<bi(n) && A<B){
                string digits;
                for(int d=12;d>=1;d--)digits+=string(hist[d],"0123456789abc"[d]);
                valid.emplace(k,p,q,digits);
                feasible[k]++;
                return;
            }
        }
    }
}
void freq(int p,int degree,int remaining,int used){
    if(degree==1){
        hist[1]=remaining;
        if(used+remaining>=start && used+remaining<=min(p+2,high[p])) examine(p,used+remaining);
        return;
    }
    if(used+remaining<start || used+(remaining+degree-1)/degree>min(p+2,high[p]))return;
    for(int z=0;z<=remaining/degree;z++){
        hist[degree]=z;
        freq(p,degree-1,remaining-degree*z,used+z);
    }
}
int main(){
    for(int m=0;m<100;m++){
        int maxval=0;
        for(int v=2;v<=14;v++)if(bi(v)<=m && bi(v+1)>m)
            maxval=tri(v)+bi(m-bi(v));
        trmax[m]=maxval;
    }
    for(int n=start;n<=last;n++){
        int coefficient=max({n-5,2*n-21,3*n-48});
        int cap=(3*bi(n)-1)/coefficient;
        emax=max(emax,cap);
        for(int p=1;p<=cap;p++){
            if(!low[p])low[p]=n;
            high[p]=n;
        }
        for(int p=1;p<100;p++) nlb[n][p]=(coefficient*p+2)/3;
    }
    cout<<"n="<<start<<".."<<last<<" k>="<<start<<" p_max="<<emax<<endl;
    for(int p=start-2;p<=emax;p++)freq(p,12,2*p,0);
    cout<<"tested="<<visited<<" positive_cap="<<possible<<" accepted="<<valid.size()<<endl;
    for(int k=start;k<=last;k++) if(feasible[k])cout<<"k="<<k<<" sequences="<<feasible[k]<<endl;
    ofstream out("independent_large.txt");
    if(!out) return 2;
    for(const auto &[k,p,q,d]:valid) out<<k<<" "<<p<<" "<<q<<" "<<d<<"\n";
    out.close();
    if(!out) return 3;
}
