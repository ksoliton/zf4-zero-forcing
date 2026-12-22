// Reuse all degree bounds from proof/branches.cpp, but test order n = 45
// against the classification threshold mu = 0 (valley depth d(G) > 0) rather
// than the extremal threshold mu_45 = 5 used in proof/branches.cpp.
// Under mu = 0, the unique surviving k >= 14 state is (k, p, q) = (14, 25, 25),
// which is refined to bipartite (7, 7) split (19, 25) / (6, 0) by
// audit/degree_audit.cpp and excluded analytically by the Opposite-Side Clique Lemma
// (and cross-checked computationally by components/focus.cpp).
#define main certificate_main
#include "../proof/branches.cpp"
#undef main
int main(){
    int n=45;
    int coef=3*(n-16), count=0;
    for(edge_count=1;coef*edge_count<3*pairs(n);++edge_count)
        partitions(2*edge_count,12,0);
    for(int p=1;coef*p<3*pairs(n);++p)for(int k=14;k<=p+2;k++)
        for(int q=1;q<=2*p;q++){
            for(State b:{table[k][p][q],two_branches(k,p,q)}){
                if(!b.present())continue;
                int A=max((coef*p+2)/3,(n-4)*p+2*q-b.wedge);
                int diff=2*((n-5)*q-(n-4)*p)+b.net;
                if(diff<=0 || A+(n-k+1)/3>=pairs(n))continue;
                cout<<"k="<<k<<" p="<<p<<" q="<<q<<" A_min="<<A<<" max_diff="<<diff/2<<endl;
                if(k!=14||p!=25||q!=25)return 2;
                ++count;
            }
        }
    cout<<"remaining="<<count<<endl;
    return count!=1;
}
