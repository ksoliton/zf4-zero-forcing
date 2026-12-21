// Stage II: generate all potential pair graphs P from the surviving degree sequences.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
using namespace std;
using M = uint64_t;
constexpr int K=45;
constexpr M bit(int i){return M(1)<<i;}
int pc(M x){return popcount(x);}
int first(M x){return countr_zero(x);}
int c2(int x){return x*(x-1)/2;}
int k,p,q0,deg[K];
M adj[K];
uint64_t nodes=0,complete=0,possible=0,seqs=0;
ofstream out;
int components(){
    M rest=bit(k)-1;
    int c=0;
    while(rest){
        c++;
        M todo=rest&(M(0)-rest);
        rest^=todo;
        while(todo){
            M z=adj[first(todo)]&rest;
            todo=(todo&(todo-1))|z; rest^=z;
        }
    }
    return c;
}
void test(int tri){
    ++complete;
    if(tri<q0||components()>2)return;
    int sum=0;
    for(int i=0;i<k;i++){
        int cap=0;
        for(M j=adj[i];j;j&=j-1)cap+=min(6,pc(adj[i]&adj[first(j)]));
        sum+=min(12,cap/2);
    }
    if(sum<3*q0)return;
    ++possible;
    out<<k<<" "<<p<<" "<<q0<<" "<<tri<<" ";
    for(int i=0;i<k;i++)for(int j=i+1;j<k;j++)out<<((adj[i]>>j)&1);
    out<<"\n";
}
void row(int i,int tri);
void select_neighbours(int i,int j,int left,int tri){
    if(!left){
        M future=adj[i]&~(bit(i+1)-1);
        // Triangles are counted when their middle numbered vertex is processed.
        for(M r=adj[i]&(bit(i)-1);r;r&=r-1)tri+=pc(future&adj[first(r)]);
        row(i+1,tri);
        return;
    }
    if(k-j<left)return;
    int r=j;
    while(r<k&&deg[r]==deg[j]&&adj[r]==adj[j])++r;
    int lim=pc(adj[j])<deg[j]?min(r-j,left):0;
    for(int num=0;num<=lim;num++){
        if(num)adj[j+num-1]|=bit(i),adj[i]|=bit(j+num-1);
        select_neighbours(i,r,left-num,tri);
    }
    for(int num=0;num<lim;num++)adj[j+num]^=bit(i),adj[i]^=bit(j+num);
}
void row(int i,int tri){
    ++nodes;
    if(i==k){test(tri);return;}
    int remw=0,extra=0;
    int rem[K];
    for(int j=i;j<k;j++){
        int d=rem[j]=deg[j]-pc(adj[j]);
        if(d>k-i-1)return;
        remw+=c2(d);
    }
    M z=~(bit(i)-1);
    for(int j=0;j<i;j++){
        M f=adj[j]&z;
        int x=pc(f)-1,b=0;
        for(;f;f&=f-1)b+=min(x,rem[first(f)]);
        extra+=b/2;
    }
    if(tri+extra+remw/3<q0)return;
    select_neighbours(i,i+1,deg[i]-pc(adj[i]),tri);
}
int main(int argc,char**argv){
    if(argc!=3)return 2;
    ifstream in(argv[1]); out.open(argv[2]);
    if(!in||!out)return 2;
    string s;
    while(in>>k>>p>>q0>>s){
        if(k>=K||(int)s.size()!=k)return 3;
        for(int i=0;i<k;i++)deg[i]=s[i]<='9'?s[i]-'0':s[i]-'a'+10;
        ++seqs;
        row(0,0);
    }
    out.close();
    cout<<"sequences="<<seqs<<" nodes="<<nodes<<" complete="<<complete<<" potential_P="<<possible<<endl;
    return !in.eof()||!out||seqs==0;
}
