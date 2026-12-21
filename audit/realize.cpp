// Dynamic residual-degree graph generation, independent of proof/shadow.cpp.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
using namespace std;
constexpr int M=16;
using U=unsigned;
using G=array<U,M>;
int k,p,q,floor_k=14;
int original[M], bysize[M][M];
uint64_t seqs=0,nodes=0,leaves=0,admitted=0;
ofstream report;
int colex[128];
int two(int x){return x*(x-1)/2;}
int count_of(U s){return int(popcount(s));}
int begin_bit(U s){return int(countr_zero(s));}
U one(int i){return U(1)<<i;}
U bit(U s){return s&(U(0)-s);}

void emit(const G &a,int triangles){
    leaves++;
    if(triangles<q) return;
    int sum=0,check_t=0;
    for(int v=0;v<k;v++){
        if(count_of(a[v])!=original[v])throw runtime_error("degree mismatch");
        int h=0;
        for(U b=a[v];b;b-=bit(b)){
            int shared=count_of(a[v]&a[begin_bit(b)]);
            h+=min(6,shared);
            check_t+=shared;
        }
        sum+=min(12,h/2);
    }
    if(check_t!=6*triangles) throw runtime_error("triangle mismatch");
    if(sum<3*q)return;
    U component=1;
    for(int j=0;j<k;j++) for(U b=component;b;b-=bit(b)) component|=a[begin_bit(b)];
    U other=one(k)-1-component;
    U part=bit(other);
    for(int j=0;j<k;j++) for(U b=part;b;b-=bit(b))part|=a[begin_bit(b)];
    if(part!=other)return;
    const int small=min(count_of(part),count_of(component));
    ++bysize[k][small];
    ++admitted;
    report<<k<<" "<<p<<" "<<q<<" "<<triangles<<" ";
    for(int i=0;i<k;i++)for(int j=i+1;j<k;j++)report<<!!(a[i]&one(j));
    report<<"\n";
    if(k>=14 && (!small || 4*small+small*(small-1)*(small-2)/6>=q))
        throw runtime_error("survivor");
}

void run(G &a,U active,int known);

// A future neighbor may be selected only from an unsaturated class.
// Each class has equal target degree and equal settled adjacency.
void choose(G &a,U active,int v,U rest,int need,int known,U take){
    if(!need){
        for(U b=take;b;b-=bit(b)){
            int j=begin_bit(b);
            known+=count_of(a[v]&a[j]);
            a[j]|=one(v);
        }
        a[v]|=take;
        run(a,active^one(v),known);
        a[v]^=take;
        for(U b=take;b;b-=bit(b))a[begin_bit(b)]^=one(v);
        return;
    }
    if(need>count_of(rest))return;
    int j=begin_bit(rest);
    U cell=0;
    for(U b=rest;b;b-=bit(b)){
        int i=begin_bit(b);
        if(a[i]==a[j] && original[i]==original[j])cell|=one(i);
    }
    rest^=cell;
    choose(a,active,v,rest,need,known,take);
    while(need && cell){
        take|=bit(cell);
        cell-=bit(cell);
        --need;
        choose(a,active,v,rest,need,known,take);
    }
}

void run(G &a,U active,int known){
    ++nodes;
    int v=-1,max_d=0,left=0,wedge=0;
    U unsat=0;
    int d[M]{};
    for(U b=active;b;b-=bit(b)){
        int i=begin_bit(b);
        d[i]=original[i]-count_of(a[i]);
        if(d[i]){
            unsat|=one(i);
            if(d[i]>=max_d) {max_d=d[i];v=i;}
            left+=d[i]; wedge+=two(d[i]);
        }
    }
    if(!max_d){emit(a,known);return;}
    if(max_d>=count_of(unsat))return;
    // Triangles with all three endpoints unsettled satisfy both bounds.
    int upper=known+min(wedge/3,colex[left/2]);
    if(upper<q){
        // One settled vertex: for each unsettled i pick the d[i] largest
        // numbers of settled common neighbors with any other free j.
        int total=0;
        for(U b=unsat;b;b-=bit(b)){
            int i=begin_bit(b),hist[M]{};
            for(U c=unsat^one(i);c;c-=bit(c)){
                ++hist[count_of(a[i]&a[begin_bit(c)])];
            }
            int rem=d[i];
            for(int s=count_of(a[i]);s>0 && rem;s--){
                int f=min(rem,hist[s]);
                total+=s*f;rem-=f;
            }
        }
        if(upper+total/2<q)return;
    }
    choose(a,unsat,v,unsat^one(v),max_d,known,0);
}

int main(int argc,char **argv){
    if(argc>1) floor_k=atoi(argv[1]);
    ifstream in("independent_large.txt");
    report.open("independent_P.txt");
    if(!in || !report)return 1;
    for(int x=0;x<128;x++){
        int r=1;
        while(two(r+1)<=x)++r;
        colex[x]=r*(r-1)*(r-2)/6+two(x-two(r));
    }
    string digits;
    while(in>>k>>p>>q>>digits){
        if(k<floor_k) continue;
        if(k>=M || digits.size()!=size_t(k))return 2;
        int total=0;
        for(int i=0;i<k;i++){
            char ch=digits[k-1-i];
            original[i]=ch>='a'?ch-'a'+10:ch-'0';
            total+=original[i];
        }
        if(total!=2*p)return 3;
        G adj{};
        run(adj,one(k)-1,0);
        ++seqs;
    }
    report.close();
    cout<<"k>="<<floor_k<<" sequences="<<seqs<<" calls="<<nodes<<" finished="<<leaves
        <<" admitted="<<admitted<<"\n";
    for(int i=floor_k;i<M;i++)for(int side=0;side<=i/2;side++)
        if(bysize[i][side])cout<<"k="<<i<<" small_side="<<side<<" records="<<bysize[i][side]<<"\n";
    return (!report || !in.eof() || !seqs) ? 4 : 0;
}
