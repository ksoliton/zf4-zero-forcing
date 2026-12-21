// Independent bipartite verification by prescribing both degree lists.
// Orders 14 and 15, all possible edge totals of a connected graph.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using Mask=unsigned;
using Arr=array<int,16>;
int x,y,k;
Arr rx,cy;
Mask rows[16],cols[16];
int result[4];
uint64_t complete,connected,hits;
ofstream samples;
int degree(Mask x){return popcount(x);}
Mask bit(int d){return 1u<<d;}
int edge_count(const Mask *r,int m){
    int p=0;
    for(int i=0;i<m;i++)for(int j=0;j<i;j++)p+=int(r[i]!=r[j] && (r[i]&r[j]));
    return p;
}
// Literal same-side triples, tested by a common center and a legal
// first force leaving a distinguishable pair.
int triple_count(const Mask *r,int m){
    int q=0;
    for(int i=0;i<m;i++)for(int j=0;j<i;j++)for(int l=0;l<j;l++){
        Mask a=r[i],b=r[j],c=r[l];
        if(a&b&c){
            if((a!=b && (a&b&~c)) || (a!=c && (a&c&~b)) ||
               (b!=c && (b&c&~a)))++q;
        }
    }
    return q;
}
string matrix(){
    string s;
    for(int i=0;i<x;i++)for(int j=0;j<y;j++)s+=(cols[j]&bit(i))?'1':'0';
    return s;
}
void finish(){
    ++complete;
    // All columns have positive degree. Connectivity is equivalent to
    // connectivity of the row intersection graph.
    Mask seen=0, columns=rows[0];
    while(true){
        Mask before=columns;
        for(int i=0;i<x;i++)if(rows[i]&columns){
            seen|=bit(i);
            columns|=rows[i];
        }
        if(before==columns) break;
    }
    if(seen!=bit(x)-1)return;
    ++connected;
    int p=edge_count(rows,x)+edge_count(cols,y);
    if(p<25 || p>28)return;
    ++hits;
    int q=triple_count(rows,x)+triple_count(cols,y);
    if(q>result[p-25]){
        samples<<k<<" "<<x<<" "<<y<<" "<<p<<" "<<q<<" "<<matrix()<<"\n";
        result[p-25]=q;
    }
}
void row(int i);
void fill_row(int i,int j,int left,Mask support){
    if(left>y-j || left<0)return;
    if(j==y){
        if(i && rx[i]==rx[i-1] && support>rows[i-1])return;
        rows[i]=support;
        for(int a=0;a<y;a++) if(support&bit(y-1-a))cols[a]|=bit(i);
        row(i+1);
        for(int a=0;a<y;a++)cols[a]&=~bit(i);
        return;
    }
    int z=j+1;
    while(z<y && cy[z]==cy[j] && cols[z]==cols[j])z++;
    int d=cy[j]-degree(cols[j]);
    if(d<0 || d>x-i)return;
    int lo=d==x-i?z-j:max(0,left-y+z);
    int hi=d?min(z-j,left):0;
    for(int t=lo;t<=hi;t++)
        fill_row(i,z,left-t,support|((bit(t)-1)<<(y-j-t)));
}
void row(int i){
    if(i==x){finish();return;}
    fill_row(i,0,rx[i],0);
}
void lists(int at,int max_degree,int total,Arr &a,int n,vector<Arr> &out){
    if(at==n){
        if(!total)out.push_back(a);
        return;
    }
    for(int u=1;u<=max_degree;u++){
        if(total<u+n-at-1 || total>u*(n-at))continue;
        a[at]=u;
        lists(at+1,u,total-u,a,n,out);
    }
}
int main(){
    samples.open("bip_extrema.txt");
    if(!samples)return 3;
    bool fail=false;
    for(k=14;k<=15;k++) for(x=1;x<=k/2;x++){
        y=k-x;
        fill(result,result+4,-1);
        complete=connected=hits=0;
        for(int total=k-1;total<=4*x;total++){
            Arr a{};
            vector<Arr> r,c;
            lists(0,4,total,a,x,r);
            lists(0,min(x,4),total,a,y,c);
            for(auto &u:r)for(auto &v:c){
                rx=u;cy=v;
                row(0);
            }
        }
        cout<<k<<" "<<x<<" "<<y<<" records="<<complete<<" connected="<<connected
            <<" eligible_p="<<hits<<" max_q_by_p=";
        for(int j=0;j<4;j++){
            cout<<" "<<result[j];
            if(result[j]>=max(25,24+j))fail=true;
        }
        cout<<endl;
    }
    samples.close();
    return fail || !samples;
}
