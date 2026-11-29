// Independent corner enclosure, with the physical kinks aligned to a different grid.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
using I=std::int64_t;using W=__int128;
constexpr I n=3*(1<<19),D=200;
std::array<I,4> raw(I z){
    I p=std::max<I>(0,z-15*n/64); // 4n times the physical displacement
    I split=2*n+p;
    I top=std::min({3*n+p,2*n+4*z,4*n});
    I l=p,r=std::max(l,std::min(split,top));
    I a=split,b=std::max(a,top);
    // Update state from the two original chart times, with offset +3/8 for integer indexing.
    auto update=[&](I physical,bool high){I four_phi=high?12*n-4*physical:2*physical;
        return 75*n+11*(3*four_phi-4*n)-(high?-2:1)*25*z;};
    return {update(l,false),update(r,false),update(b,true),update(a,true)};
}
int main(){
    static_assert(n%192==0);std::vector<std::array<I,4>> span(n);std::vector<I> v(n,10000000),pre(n+1),next(n);
    for(I i=0;i<n;++i){auto l=raw(i-3*n/8),r=raw(i+1-3*n/8);
        for(int h:{0,2}){I j=std::clamp((std::max(l[h],r[h])+D-1)/D,I(0),n);
            I k=std::clamp(std::min(l[h+1],r[h+1])/D,I(0),n);span[i][h]=j;span[i][h+1]=std::max(j,k);}}
    for(int t=0;t<10;++t){
        for(I i=0;i<n;++i)pre[i+1]=pre[i]+v[i];
        I lambda=100000000;
        for(I i=0;i<n;++i){auto a=span[i];next[i]=2*(pre[a[1]]-pre[a[0]])+pre[a[3]]-pre[a[2]];
            lambda=std::min<I>(lambda,W(5000000000LL)*next[i]/(W(132)*n*v[i]));}
        if(lambda>=58036903){std::cout<<"independent aligned grid "<<n<<" round "<<t<<" lower rate "<<lambda<<" / 100000000\n";return 0;}
        I peak=*std::max_element(next.begin(),next.end());for(I i=0;i<n;++i)v[i]=std::max<I>(1,W(10000000)*next[i]/peak);
    }
    throw std::runtime_error("rate not certified");
}
