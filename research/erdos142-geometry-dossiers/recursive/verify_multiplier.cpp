// Independently verify rational sub/supersolution inequalities on every primary bin.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
using I=std::int64_t;
using W=__int128;
constexpr I n=393216, size=3*n/4, scale=100000000;
void verify(bool upper){
    std::vector<I> stops(size),v(size,scale),sum(size+1);
    for(I i=0;i<size;++i){
        // An entire previous cell j is allowed exactly when its right edge is
        // below both threshold endpoints. For the exterior test use its left edge.
        auto admitted=[&](I j){
            I edge=upper?j:j+1;
            I left,right;
            if(i<n/2){left=61*n+264*i;right=left+264;}
            else{left=457*n-528*i;right=left-528;}
            return upper?210*edge<std::max(left,right):210*edge<=std::min(left,right);
        };
        I lo=0,hi=size;
        while(lo<hi){I mid=(lo+hi)/2;if(admitted(mid))lo=mid+1;else hi=mid;}
        stops[i]=lo;
    }
    auto prefix=[&](){
        sum[0]=0;
        for(I i=0;i<size;++i){
            if(v[i]<=0 || v[i]>10000000000LL)throw std::runtime_error("invalid vector");
            sum[i+1]=sum[i]+v[i];
        }
    };
    for(int j=0;j<36;++j){
        prefix();
        for(I i=0;i<size;++i)v[i]=I(W(50)*sum[stops[i]]/(29*n));
    }
    prefix();I num=upper?58004554:58004029;
    for(I i=0;i<size;++i){
        W left=W(scale)*sum[stops[i]],right=W(num)*n*v[i];
        if(upper?left>right:left<right)throw std::runtime_error("row inequality");
    }
    auto extrema=std::minmax_element(v.begin(),v.end());
    if(upper){
        if(W(sum.back())*15851039490048LL != W(14824157237341LL)*2*n*(*extrema.first))throw std::runtime_error("upper prefactor");
    }else{
        if(W(17)*sum.back()*4292205149159424LL != W(100771627083319LL)*420*n*(*extrema.second))throw std::runtime_error("lower prefactor");
    }
    std::cout<<(upper?"upper":"lower")<<" verified "<<size<<" row inequalities\n";
}
int main(){verify(false);verify(true);}
