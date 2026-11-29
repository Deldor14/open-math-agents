// Verify an upper bound for all displacements p in [0,1/2] in every state bin.
#include <algorithm>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <vector>
using I = long long;
using Wide = __int128_t;
constexpr I den = 1000000;
struct Check {
    I n, threshold, peak, boxes=0, passed=0, failures=0, worst=0;
    bool initial=false;
    I witness_peak=0;
    std::vector<I> v, witness, pref;
    I integral(I x) const {
        x=std::clamp(x,0LL,400*n);
        I j=x/400;
        return 400*pref[j]+(j<n ? (x%400)*v[j] : 0);
    }
    I mass(I x,I y) const {
        return std::max(0LL,integral(y)-integral(x));
    }
    void test(I i,I a,I b) {
        ++boxes;
        I z=i-3*n/8, zz=z+1;
        I top=std::min({n,3*n/4+b,n/2+zz});
        I end=std::min(n/2,n/2+zz);
        I low=end>a?mass(60*n+540*a-68*zz,60*n+540*end-68*z):0;
        I high=top>n/2+a?mass(870*n-1080*top+136*z,870*n-1080*(n/2+a)+136*zz):0;
        I free=std::min(b,std::max(0LL,zz));
        I total=20*low+10*high+10800*free*peak;
        Wide numerator=Wide(total)*den;
        Wide scale=10800*n*witness[i];
        if(initial){
            numerator*=witness_peak;
            scale*=3*n;
        }
        I ceilrate=static_cast<I>((numerator+scale-1)/scale);
        if(ceilrate<=threshold || b-a<=1) {
            ++passed;
            failures+=(ceilrate>threshold);
            worst=std::max(worst,ceilrate);
        } else {
            I mid=(a+b)/2;
            test(i,a,mid); test(i,mid,b);
        }
    }
};
int main(int argc,char** argv) {
    if(argc!=2)return 2;
    Check c{};

    std::ifstream in(argv[1]); I x;
    while(in>>x){if(x<1 || x>10000000)return 2;c.witness.push_back(x);}
    c.n=c.witness.size();
    if(c.n<8 || c.n>1048576 || c.n%8)return 2;
    c.witness_peak=*std::max_element(c.witness.begin(),c.witness.end());
    for(bool initial : {true,false}){
    c.initial=initial;
    c.threshold=initial ? 195000 : 580550;
    c.v=c.witness;
    if(initial) for(I i=0;i<c.n;++i)c.v[i]=std::min(3*c.n/4,c.n/8+i+1);
    c.peak=*std::max_element(c.v.begin(),c.v.end());
    c.pref.clear();c.boxes=c.passed=c.worst=c.failures=0;
    c.pref.push_back(0);
    for(I y:c.v)c.pref.push_back(c.pref.back()+y);
    for(I i=0;i<c.n;++i)c.test(i,0,c.n/2);
    std::cout<<(initial?"depth three":"all later depths")<<" rows "<<c.n<<" boxes "<<c.boxes<<" leaves "<<c.passed
             <<" failures "<<c.failures<<" upper "<<c.worst<<"/"<<den<<"\n";
    if(c.failures)return 1;
    }
    return 0;
}
