// Positive lower matrix for the two-coordinate correlated return.
#include <algorithm>
#include <cstdlib>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
using I=std::int64_t;using W=__int128;
I flo(I x,I q){return x>=0?x/q:-((-x+q-1)/q);}
I clamp(I v,I m){return std::max<I>(0,std::min(v,m));}
struct Sums{
    I m;std::vector<I> p,acc;
    explicit Sums(const std::vector<I>&v):m(v.size()),p(m+1),acc(m+6){
        for(I i=0;i<m;++i)p[i+1]=p[i]+v[i];
        for(I i=0;i<=m;++i)acc[i+5]=acc[i]+p[i];
    }
    I series(I first,I count,I delta)const{
        if(count<=0)return 0;
        if(delta<0)first-=5*(count-1);
        I lo=clamp(-flo(first,5),count),hi=clamp(flo(m-first,5)+1,count);
        I val=(count-hi)*p[m];if(lo<hi)val+=acc[first+5*(hi-1)+5]-acc[first+5*lo];return val;
    }
};
I row(I n,I i,const Sums&sum,bool brute){
    I m=3*n/4,ua=i<n/2?2*i:3*n-4*i,ub=i<n/2?2*(i+1):3*n-4*(i+1);
    I umin=std::min(ua,ub),umax=std::max(ua,ub);
    I stop=clamp(flo(33*n+14*(3*umin-n),66),m),total=0;
    for(bool high:{false,true}){
        I start=high?n/2:0,end=high?stop:std::min(stop,n/2);
        auto cut=[&](I j){I ph=high?3*n-4*(j+1):2*j;I h=high?-2:1;I un=high?umin:umax;return flo(300*n+125*(3*ph-n)-4*h*(3*un-n),600);};
        if(brute){for(I j=start;j<end;++j)total+=sum.p[clamp(cut(j),m)];continue;}
        I period=high?2:4;
        for(I j=start;j<std::min(end,start+period);++j)total+=sum.series(cut(j),1+(end-1-j)/period,high?-5:5);
    }
    return total;
}
int main(int argc,char**argv){
    if(argc!=3)return 2;I n=std::atoll(argv[1]),target=std::atoll(argv[2]);if(n<=0||n%4||n>524288||target<=0||target>100000000)return 2;
    I m=3*n/4;std::vector<I> v(m,10000000),w(m);
    for(int step=0;step<40;++step){
        Sums sums(v);I lowest=100000000;
        for(I i=0;i<m;++i){
            w[i]=row(n,i,sums,false);if(n<=512&&w[i]!=row(n,i,sums,true))throw std::runtime_error("range sum mismatch");
            lowest=std::min<I>(lowest,W(100000000)*w[i]/(W(n)*n*v[i]));
        }
        if(lowest>=target){std::cout<<"n "<<n<<" step "<<step<<" rows "<<m<<" block rate >= "<<lowest<<"/100000000; vector min/max "<<*std::min_element(v.begin(),v.end())<<'/'<<*std::max_element(v.begin(),v.end())<<'\n';return 0;}
        I peak=*std::max_element(w.begin(),w.end());for(I i=0;i<m;++i)v[i]=std::max<I>(1,W(10000000)*w[i]/peak);
        if(step==39)std::cout<<"last lower ratio "<<lowest<<"/100000000\n";
    }return 1;
}
