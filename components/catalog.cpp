// Connected components of maximum degree <= 4, including P3 and K2.
// C++20. Duplicates of an isomorphism class are allowed.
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
#include <unordered_map>
#include <vector>

using namespace std;
namespace {
constexpr int K = 16;
using Mask = unsigned;
inline int size_of(Mask x) { return int(popcount(x)); }
inline int first(Mask x) { return int(countr_zero(x)); }
inline Mask bit(int i) { return Mask(1) << i; }
inline Mask low(Mask x) { return x & (Mask(0) - x); }
int k, D, degree_[K];
Mask full, h[K];
uint64_t generated;

struct Profile {
    uint64_t count = 0;
    array<uint16_t,K> rows{};
};
unordered_map<uint64_t, Profile> catalog;

#ifdef ZF_FOCUS
bool focus_row(int i, int seen);
void focus_record(int twin, int a3, int a4, int p, int q);
#endif

#ifdef ZF_SCAN
// Additional mode for larger orders. This does not affect the default catalogue.
int job, jobs, p_limit, n_limit;
uint64_t splits, visited, small, cheap;
// In a connected component with k>=3, every pair of twins (including adjacent
// twins) has a common neighbour: equal open or equal closed neighbourhoods.
int count_pairs() {
    static unsigned char mult[1 << K];
    int directed=0, twin=0;
    for(int i=0; i<k; ++i) {
        Mask reach=0;
        for(Mask x=h[i]; x; x &= x-1) reach|=h[first(x)];
        directed += size_of(reach)-1;
        twin += mult[h[i]]++;
    }
    for(int i=0; i<k; ++i) mult[h[i]]=0;
    for(int i=0; i<k; ++i) twin += mult[h[i]|bit(i)]++;
    for(int i=0; i<k; ++i) mult[h[i]|bit(i)]=0;
    return directed/2 - twin;
}
int choose_pairs(int n) { return n*(n-1)/2; }
#endif

// A successful W of size >=3 is exactly U+{x} where U is a successful
// neighbourhood subset and x is outside some witnessing closed neighbourhood.
// Explicitly mark the unions. Count the same set only once.
void record() {
    static Mask extend[1 << K];
    static uint64_t good[1 << K];
    Mask pairs[6*K], triples[4*K];
    int twin = 0, p = 0, q = 0, a3 = 0, a4 = 0;
    ++generated;
    for (int v=0; v<k; ++v) {
        for (int w=0; w<v; ++w) {
            if (!((h[v]^h[w]) & ~(bit(v)|bit(w)))) ++twin;
        }
    }
    // Even when F is complete inside its component, a nonempty outside
    // can always finish the last singleton. Thus a pair needs only one step.
    for (int u=0; u<k; ++u) {
        Mask outside = full ^ (bit(u)|h[u]);
        for (Mask i=h[u]; i; i &= i-1) {
            for (Mask j=i&(i-1); j; j &= j-1) {
                Mask e = low(i)|low(j);
                if (!((h[first(i)]^h[first(j)]) & ~e)) continue;
                if (!extend[e]) pairs[p++] = e;
                extend[e] |= outside | bit(k); // nonzero even if outside is empty
            }
        }
    }
    for (int i=0; i<p; ++i) {
        const Mask e = pairs[i];
        for (Mask x=extend[e]&full; x; x &= x-1) {
            uint64_t& tag = good[e|low(x)];
            if (tag != generated) ++a3, tag = generated;
        }
        extend[e] = 0;
    }
#ifdef ZF_SCAN
    if (p>p_limit) throw runtime_error("unexpected pair count");
    if (a3>=choose_pairs(k) && a3+(n_limit-k)*p>=choose_pairs(n_limit)) return;
    ++cheap;
#endif
    for (int u=0; u<k; ++u) {
        if (degree_[u] < 3) continue;
        Mask outside = full ^ (bit(u)|h[u]);
        Mask remove = degree_[u]==4 ? h[u] : bit(k);
        for (; remove; remove &= remove-1) {
            Mask t = h[u] & ~low(remove);
            if (good[t] != generated) continue;
            if (!extend[t]) triples[q++] = t;
            extend[t] |= outside | bit(k);
        }
    }
    for (int i=0; i<q; ++i) {
        const Mask t = triples[i];
        for (Mask x=extend[t]&full; x; x &= x-1) {
            uint64_t& tag = good[t|low(x)];
            if (tag != generated) ++a4, tag = generated;
        }
        extend[t] = 0;
    }
#ifdef ZF_FOCUS
    focus_record(twin,a3,a4,p,q);
    return;
#endif
#ifdef ZF_SCAN
    for (int n=k; n<=n_limit; ++n) {
        if (a3+(n-k)*p<choose_pairs(n) && a4-a3+(n-k)*(q-p)>0) {
            cout<<"exception "<<n<<" "<<k<<" "<<D<<" "<<twin<<" "<<a3<<" "<<a4
                <<" "<<p<<" "<<q<<" ";
            for(int i=0;i<k;++i) for(int j=i+1;j<k;++j)
                cout<<((h[i]>>j)&1);
            cout<<endl;
            break;
        }
    }
    return;
#endif
    // k<=16: twin<=120, a3<=560, a4<=1820, p<=96, q<=64.
    uint64_t key = (uint64_t(D)<<48) | (uint64_t(twin)<<40)
                 | (uint64_t(a3)<<28) | (uint64_t(a4)<<16) | (p<<8) | q;
    Profile& pr = catalog[key];
    if (!pr.count++) for (int i=0;i<k;++i) pr.rows[i]=uint16_t(h[i]);
}

int signature(int i) {
    // Lexicographic counts of neighbours of degrees D, D-1, ..., 1.
    int z=0;
    for (Mask x=h[i]; x; x &= x-1)
        z += 1 << (3*degree_[first(x)]);
    return z;
}

void row(int i, int seen);

// Fresh vertices, first seen from i, get their final degrees in descending order.
void discover(int i, int seen, int need, int bound) {
    if (!need) {
        if (degree_[i]==D && i && signature(i)>signature(0)) return;
        row(i+1,seen);
        return;
    }
    h[i] |= bit(seen);
    h[seen] = bit(i);
    // Only i and vertices with labels greater than i can be neighbours.
    for (int d=min(bound,k-1-i); d>=1; --d) {
        degree_[seen]=d;
        discover(i,seen+1,need-1,d);
    }
    h[i] ^= bit(seen);
    h[seen] = 0;
}

// Vertices [0,i) are finished, [i,seen) discovered, [seen,k) unseen.
void choose_old(int i,int j,int seen,int need) {
    if (need>k-j) return;
    if (j==seen || !need) {
        discover(i,seen,need,D);
        return;
    }
    // Within a consecutive group of equal target degree and equal adjacency
    // to all earlier rows, only prefixes need be tried.
    int end=j+1;
    while (end<seen && degree_[end]==degree_[j] && h[end]==h[j]) ++end;
    int min_take=max(0,need-(k-end));
    int max_take=size_of(h[j])==degree_[j] ? 0 : min(need,end-j);
    for (int t=0; t<=max_take; ++t) {
        if (t) h[i]|=bit(j+t-1), h[j+t-1]|=bit(i);
        if (t>=min_take) choose_old(i,end,seen,need-t);
    }
    for (int t=0; t<max_take; ++t) h[i]^=bit(j+t), h[j+t]^=bit(i);
}

void row(int i, int seen) {
#ifdef ZF_FOCUS
    if (!focus_row(i,seen)) return;
#elif defined(ZF_SCAN)
    if (i==4 && int(splits++ % uint64_t(jobs))!=job) return;
    if (i==k) {
        ++visited;
        if (count_pairs()<=p_limit) { ++small; record(); }
        return;
    }
#else
    if (i==k) { record(); return; }
#endif
    if (i==seen) return;
    int rem=0;
    for (int j=i; j<seen; ++j) {
        int need=degree_[j]-size_of(h[j]);
        if (need<0 || need>k-1-i) return;
        rem+=need;
    }
    if (seen==k ? rem%2 : rem==0) return;
    choose_old(i,i+1,seen,degree_[i]-size_of(h[i]));
}

void save() {
    vector<uint64_t> keys;
    for (auto& item: catalog) keys.push_back(item.first);
    sort(keys.begin(),keys.end());
    ofstream f("profiles"+to_string(k)+".txt");
    if (!f) throw runtime_error("cannot open output");
    uint64_t count=0;
    for (auto key: keys) {
        const auto& item=catalog.at(key);
        f<<k<<' '<<(key>>48)<<' '<<((key>>40)&255)<<' '<<((key>>28)&4095)
         <<' '<<((key>>16)&4095)<<' '<<((key>>8)&255)<<' '<<(key&255)
         <<' '<<item.count<<' ';
        for(int i=0;i<k;++i) for(int j=i+1;j<k;++j)
            f<<((item.rows[i]>>j)&1);
        f<<'\n';
        count+=item.count;
    }
    f.close();
    if(!f) throw runtime_error("incomplete write");
    cout<<"k="<<k<<" records="<<count<<" profiles="<<catalog.size();
}
}

#ifndef ZF_FOCUS
int main(int argc, char** argv) {
#ifdef ZF_SCAN
    if(argc!=5) return 2;
    k=atoi(argv[1]); n_limit=atoi(argv[2]); job=atoi(argv[3]); jobs=atoi(argv[4]);
    if(k<8 || k>K || n_limit<k || n_limit>52 || job<0 || job>=jobs) return 2;
    p_limit=max((3*choose_pairs(k)-1)/(k-5),(3*choose_pairs(n_limit)-1)/(3*n_limit-2*k-5));
    full=bit(k)-1;
    for (D=1;D<=4;++D) {
        degree_[0]=D;
        row(0,1);
    }
    cout<<"summary "<<job<<" "<<p_limit<<" "<<splits<<" "<<visited<<" "<<small<<" "<<cheap<<endl;
    return 0;
#else
    int begin=argc>1?atoi(argv[1]):2;
    int end=argc>2?atoi(argv[2]):10;
    if(begin<2 || begin>end || end>K) return 2;
    for (k=begin; k<=end; ++k) {
        catalog.clear();
        auto start=chrono::steady_clock::now();
        full=bit(k)-1;
        for (D=1;D<=min(k-1,4);++D) {
            degree_[0]=D;
            row(0,1);
        }
        save();
        cout<<" time_s="<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
    }
#endif
}
#endif
