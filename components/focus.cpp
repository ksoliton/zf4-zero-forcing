// Optional large-order search with explicit restrictions on p and q.
#define ZF_FOCUS
#include "catalog.cpp"
namespace {
int job, jobs;
uint64_t splits, reached[K+1], kept[K+1], candidates;
constexpr int upper=28;
constexpr int lower=25;
bool possible(int i, int seen) {
    static Mask same[1<<K];
    Mask by_degree[5]={};
    int qmax=(k-seen)*4;
    for(int j=0;j<seen;++j) {
        by_degree[degree_[j]] |= bit(j);
        qmax += degree_[j]==4?4:degree_[j]==3;
    }
    if(qmax<lower)return false;
    Mask past=bit(i)-1, future=full^past;
    // Each future vertex has only its already decided neighbours.
    Mask residual[4]={};
    for (int j=0; j<i; ++j) {
        same[h[j]&past]=0;
        same[(h[j]&past)|bit(j)]=0;
    }
    for (int j=i; j<seen; ++j) {
        same[h[j]]=0;
        residual[degree_[j]-size_of(h[j])] |= bit(j);
    }
    for (int j=i; j<seen; ++j) same[h[j]] |= bit(j);
    const Mask later=bit(seen)-bit(i);
    const Mask active=residual[1]|residual[2]|residual[3];
    int p=0;
    for(int v=0;v<i;++v) {
        Mask reach=0;
        for(Mask j=h[v];j;j&=j-1)reach|=h[first(j)];
        // Exact edges with both endpoints fixed.
        for(Mask j=reach&(bit(v)-1);j;j&=j-1)
            p += ((h[first(j)]^h[v])&~(bit(v)|low(j)))!=0;
        // A future twin has equal target degree and equal open or closed
        // signature on all past vertices.
        Mask maybe_twins=(same[h[v]&past]|same[(h[v]&past)|bit(v)])&later&by_degree[degree_[v]];
        p+=size_of(reach&later&~maybe_twins);
        // For each unfinished neighbour u of v there must be rem[u] new
        // neighbours among the future vertices. Except for possible twins
        // or existing neighbours of v in P, these force new cross edges.
        int delta=h[v]&residual[3]?3:h[v]&residual[2]?2:h[v]&residual[1]?1:0;
        p+=max(0,delta-size_of((reach|maybe_twins)&active));
    }
    if(p>upper)return false;
    for(int v=i;v<seen;++v) {
        Mask reach=0;
        for(Mask j=h[v];j;j&=j-1)reach|=h[first(j)];
        p+=size_of(reach&future&(bit(v)-1)&~(same[h[v]]&by_degree[degree_[v]]));
    }
    return p<=upper;
}

bool focus_row(int i,int seen) {
    if(i==4 && int(splits++%jobs)!=job)return false;
    ++reached[i];
    if(i==k) {
        record();
        return false;
    }
    if(i>=5 && i<=k-3 && (i%2==1) && !possible(i,seen))return false;
    ++kept[i];
    return true;
}

void focus_record(int twin,int a3,int a4,int p,int q) {
    if(p<lower || p>upper || q<max(lower,p-1))return;
    ++candidates;
    cout<<"candidate "<<k<<" "<<D<<" "<<twin<<" "<<a3<<" "<<a4<<" "<<p<<" "<<q<<" ";
    for(int i=0;i<k;++i)for(int j=i+1;j<k;++j)cout<<((h[i]>>j)&1);
    cout<<"\n";
}
}

int main(int argc,char**argv) {
    if(argc!=4)return 2;
    k=atoi(argv[1]);job=atoi(argv[2]);jobs=atoi(argv[3]);
    if(k<8 || k>K || job<0 || job>=jobs)return 2;
    full=bit(k)-1;
    D=4; // D<=3 implies q<=k<25
    degree_[0]=D;
    row(0,1);
    cout<<"summary "<<job<<" "<<splits<<" "<<reached[k]<<" "<<candidates;
    for(int i=4;i<k;++i)cout<<" "<<reached[i]<<"/"<<kept[i];
    cout<<endl;
    return 0;
}
