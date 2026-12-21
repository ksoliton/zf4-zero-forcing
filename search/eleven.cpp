// The unpruned catalogue generator with every qualifying core printed.
#define ZF_FOCUS
#include "../components/catalog.cpp"
namespace {
int hits=0;
bool focus_row(int i,int){
    if (i!=k)return true;
    record();
    return false;
}
void focus_record(int twin,int a3,int a4,int p,int q){
    if(a4+34*q<=a3+34*p || twin+a3+34*p+11>=990)return;
    if(twin||a3!=158||a4!=139||p!=24||q!=25)
        throw runtime_error("another core type");
    ++hits;
    for(int i=0;i<k;i++)for(int j=i+1;j<k;j++)cout<<((h[i]>>j)&1);
    cout<<"\n";
}
}
int main(){
    k=11; full=bit(k)-1;
    for(D=1;D<=4;D++){degree_[0]=D;row(0,1);}
    return generated!=5164310 || hits!=36;
}
