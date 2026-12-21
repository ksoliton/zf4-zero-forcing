// Reuse all degree bounds. Check order 45 against the strict threshold 0.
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
