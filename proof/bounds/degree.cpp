#include <algorithm>
#include <cstdio>
#include <cstdint>
#include <fstream>
using namespace std;
// degree-sequence relaxation for 13<=n<=44
constexpr int MAX=51;
int d[MAX],p;
long long leaves=0, candidates=0;
ofstream sequences("sequences.txt"),large("large.txt");
int worst[MAX][MAX]={},qmin[MAX][MAX]={},qmax[MAX][MAX]={},min_k[MAX][MAX]={};
int max_nonisolated[MAX][MAX]={};
int bestdeg[MAX][MAX][MAX];
int pairs(int x){return x*(x-1)/2;}
int minpairs(int x,int r){return r*pairs(x/r)+x%r*(x/r);}
int ceildiv(int x,int y){return x<=0 ? 0 : (x+y-1)/y;}
int maxtriangles(int m) {
    int r=1;
    while(pairs(r+1)<=m)r++;
    return r*(r-1)*(r-2)/6+pairs(m-pairs(r));
}
void eval(int k) {
    ++leaves;
    if(k<=d[0]) return;
    int tsum=0,hmax=0,wedge=0,cap[MAX]={},edges[MAX]={};
    for(int i=0;i<k;i++){
        int x=d[i];
        tsum+=x;
        if(i==0 || i==k-1 || d[i+1]!=x) {
            int rem=i*(i+1);
            for(int j=i+1;j<k;j++)rem+=min(i+1,d[j]);
            if(tsum>rem)return;
        }
        wedge+=pairs(x);
        int link=0;
        for(int j=0;j<(i<x ? x+1 : x);j++)if(j!=i) {
            link+=min({x-1,d[j]-1,6});
        }
        cap[i]=min(12,link/2);
        hmax+=cap[i];
        int r=i+1;
        edges[r]=min({pairs(r),tsum/2,p-max(k-r-1,0),tsum-p+pairs(k-r)});
        if(edges[r]<0)return;
    }
    int tmin=0;
    tsum=0;
    for(int i=0;i<k;i++){
        int r=i+1;
        tsum+=d[i];
        int e=tsum-p;
        if(4*e>=r*r) tmin=max(tmin,ceildiv(2*minpairs(2*e,r)+2*e-r*e,3));
    }
    int qcap=hmax/3,outer=hmax;
    for(int r=1;r<=k;r++){
        outer-=cap[r-1];
        qcap=min(qcap,maxtriangles(edges[r])+outer);
    }
    int ecap=0,acap=0;
    for(int t=2;t<=7;t++){
        int r=0;
        while(r<k && d[r]>=t)r++;
        ecap+=edges[r];
        if(t==2) acap=edges[r];
    }
    qcap=min(qcap,ecap/3);
    if(qcap<=0)return;
    ++candidates;
    int smallest=0;
    for(int q=qcap;q>=1;q--){
        int fmax=2*p-q;
        int deficit=wedge-max(q,tmin)+fmax;
        int loss4=ceildiv(minpairs(3*q,acap),2);
        int lo=max(k,13);
        int hi=44;
        int diff=deficit-loss4+2*p-3*q;
        if(p>q) hi=min(hi,(diff-1)/(p-q));
        else if(p==q && diff<=0)continue;
        else if(p<q) lo=max(lo,ceildiv(1-diff,q-p));
        for(int n=lo;n<=hi;n++) {
            if(max({(n-5)*p,(2*n-21)*p,3*(n-16)*p,3*((n-2)*p-deficit)})>=3*pairs(n))continue;
            if(max({(n-5)*p,(2*n-21)*p,3*(n-16)*p})>=3*((n-3)*q-loss4))continue;
            smallest=q;
            if(!qmin[n][p] || q<qmin[n][p]) qmin[n][p]=q;
            if(q>qmax[n][p]) qmax[n][p]=q;
            if(!min_k[n][p] || k<min_k[n][p]) min_k[n][p]=k;
            max_nonisolated[n][p]=max(max_nonisolated[n][p],k);
            if(deficit>worst[n][p]){
                worst[n][p]=deficit;
                fill_n(bestdeg[n][p],MAX,0);
                copy_n(d,k,bestdeg[n][p]);
            }
        }
    }
    if(smallest){
        auto save=[&](ofstream& out){
            out<<k<<" "<<p<<" "<<smallest<<" ";
            for(int i=0;i<k;i++)out<<"0123456789abc"[d[i]];
            out<<'\n';
        };
        save(sequences);
        if(k>=13)save(large);
    }
}
void rec(int sum,int cap,int k){
    if(!sum) {eval(k);return;}
    int lo=ceildiv(sum,44-k);
    for(int x=min(sum,cap);x>=lo;x--){
        d[k]=x;
        if(sum==x || k+1<44)rec(sum-x,x,k+1);
    }
}
int main(){
    if(!sequences || !large)return 2;
    for(int n=13;n<=44;n++){
        if(37*max({n-5,2*n-21,3*(n-16)}) < 3*pairs(n))return 3;
    }
    for(p=1;p<=36;p++){
        rec(p*2,12,0);
    }
    printf("n p qmin qmax kmin kmax deficit degree_sequence\n");
    for(int n=13;n<=44;n++){
        for(p=1;p<=36;p++) if(qmin[n][p]){
            printf("%d %d %d %d %d %d %d ",n,p,qmin[n][p],qmax[n][p],min_k[n][p],max_nonisolated[n][p],worst[n][p]);
            for(int i=0;i<MAX && bestdeg[n][p][i];i++)printf("%x",bestdeg[n][p][i]);
            puts("");
        }
    }
    sequences.close();
    large.close();
    fprintf(stderr,"leaves %lld positive_qcap %lld\n",leaves,candidates);
    return (!sequences || !large) ? 4 : 0;
}
