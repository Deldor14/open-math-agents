#include <array>
#include <vector>
#include <iostream>
#include <algorithm>
#include <stdexcept>
#include <cstdint>
using I=std::int64_t;using W=__int128;
constexpr I n=1048576,m=3*n/4,D=36000;
// Return D*n times (new state plus 1/4) from the state and time numerators.
I coord(I p,I time,bool high){I phi=high?3*n-4*time:2*time;return 9000*n+7625*(3*phi-n)-1152*(high?-2:1)*p;}
int main(){
    std::vector<std::array<I,4>> spans(m);std::vector<I> v(m,10000000),P(m+1),out(m);
    for(I i=0;i<m;++i){
        for(int h=0;h<2;++h){I l=0,r=m;
            for(I p:{i-n/4,i+1-n/4}){
                I end=std::min<I>(3*n/4,n/2+p),y0=h?n/2:0,y1=h?std::max<I>(n/2,end):std::min<I>(n/2,end);
                I a=coord(p,y0,h),b=coord(p,y1,h);l=std::max(l,(std::min(a,b)+D-1)/D);r=std::min(r,std::max(a,b)/D);
            }
            spans[i][2*h]=l;spans[i][2*h+1]=std::max(l,r);
        }
    }
    for(int t=0;t<=5;++t){
        for(I i=0;i<m;++i)P[i+1]=P[i]+v[i];
        for(I i=0;i<m;++i){auto a=spans[i];out[i]=2*(P[a[1]]-P[a[0]])+P[a[3]]-P[a[2]];
            if(t==5 && W(2400000000LL)*out[i]<W(58012985)*61*n*v[i])throw std::runtime_error("comparison failed");}
        I peak=*std::max_element(out.begin(),out.end());for(I i=0;i<m;++i)v[i]=std::max<I>(1,W(10000000)*out[i]/peak);
    }
    std::cout<<"direct endpoint calculation verified "<<m<<" positive row comparisons at 58012985/100000000\n";
}
