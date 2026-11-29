// A floating point iteration supplies a witness. All acceptance checks are integer comparisons.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <vector>

using I = std::int64_t;
using Wide = __int128_t;
constexpr I n=37696, m=64, D=24000, W=16170, G=-4068, K=2*n;
constexpr I scale=10000000000LL;
constexpr I unit=1000000000000LL;
constexpr std::size_t size=(n+1)*(m+1);

void require(bool valid) {
    if (!valid) throw std::runtime_error("certificate comparison failed");
}
std::size_t index(I i,I j) { return (m+1)*i+j; }
struct Feedback { I E; bool taper; I t_bound; };
std::array<I,4> ends(I i,I j,Feedback policy) {
    I z=i-3*n/8, nt=-5*n/4+2*n*j/m;
    I v=(4*z<=n ? G*z : std::min<I>(0,(G+2*W)*z-W*n/2))+policy.E*nt;
    if(policy.taper) {
        constexpr I start=3*n/8+2695*(n/9424), width=n/16;
        require((policy.E*nt)%width==0);
        v-=(policy.E*nt/width)*std::clamp<I>(i-start,0,width);
    }
    I shift=v-G*z-policy.E*nt;
    require(shift>=0 && shift <= 2*W*std::max<I>(0,z-n/4) && shift<W*n/2);
    I a=3*D*n/8-W*n/3+v, b=a+2*W*(n/2+std::min<I>(0,z));
    I d=3*D*n/8+2*W*n/3-2*v, c=d-4*W*std::clamp<I>(z,0,n/4);
    require(0<=a && a<=b && b<n*D && 0<=c && c<=d && d<n*D);
    return {a,b,c,d};
}
struct Target { I j,r; };
Target target(I i,I h) {
    I u=(h*(i-3*n/8)+5*n/4)*m;
    require(0<=u && u<=K*m);
    I j=std::min<I>(m-1,u/K);
    return {j,u-K*j};
}
template<class T>
void prefix_sums(const std::vector<T>& v, std::vector<T>& prefix) {
    for(I i=0;i<n;++i) for(I j=0;j<=m;++j) {
        auto k=index(i,j), k1=index(i+1,j);
        prefix[k1]=prefix[k]+v[k]+v[k1];
    }
}
template<class Number,class T>
Number primitive(I u, I j, const std::vector<T>& f,const std::vector<T>& prefix) {
    I i=u/D, r=u%D;
    auto k=index(i,j);
    return Number(D)*D*prefix[k]+Number(2*D*r)*f[k]+Number(r)*r*(f[index(i+1,j)]-f[k]);
}
template<class Number,class T>
Number integrate(I a,I b,Target t,const std::vector<T>& f,const std::vector<T>& prefix) {
    auto diff=[&](I j) { return primitive<Number>(b,j,f,prefix)-primitive<Number>(a,j,f,prefix); };
    return Number(K-t.r)*diff(t.j)+Number(t.r)*diff(t.j+1);
}
I lower_ratio(Wide num,Wide den) {
    // Four long-division steps prevent overflow from a product with 10^12.
    I ans=I(num/den);
    for(int k=0;k<4;++k) {
        num=(num%den)*1000;
        ans=ans*1000+I(num/den);
    }
    return ans;
}
I ceil_ratio(Wide num,Wide den) { return I((num+den-1)/den); }
std::array<I,2> certify(Feedback policy) {
    static_assert(n%9424==0 && n%8==0 && n%m==0 && (n/8)*m%(2*n)==0);
    static_assert(W*800==539*D && G*2000==-339*D);
    std::vector<double> v(size,1), p(size), next(size);
    for(int it=0;it<14;++it) {
        prefix_sums(v,p);
        double peak=0;
        for(I i=0;i<=n;++i) {
            auto tl=target(i,1), th=target(i,-2);
            for(I j=0;j<=m;++j) {
                auto e=ends(i,j,policy);
                double val=2*integrate<double>(e[0],e[1],tl,v,p)+integrate<double>(e[2],e[3],th,v,p);
                next[index(i,j)]=val;
                peak=std::max(peak,val);
            }
        }
        for(std::size_t k=0;k<size;++k) v[k]=next[k]/peak;
    }
    std::vector<I> f(size), pre(size);
    for(std::size_t k=0;k<size;++k) {
        f[k]=std::llround(scale*v[k]);
        require(0<f[k] && f[k]<=scale);
    }
    prefix_sums(f,pre);
    I js=0,jt=0,lo=unit,hi=0,minimum=*std::min_element(f.begin(),f.end());
    Wide den=Wide(8)*W*n*D*K;
    for(I i=0;i<=n;++i) {
        auto tl=target(i,1), th=target(i,-2);
        if(i<n) {
            for(I j:{I(0),m}) {
            auto a=ends(i,j,policy), b=ends(i+1,j,policy);
            std::array<I,4> t{};
            for(int k=0;k<4;++k) t[k]=b[k]-a[k];
            require(2*(t[0]*t[0]+t[1]*t[1])+t[2]*t[2]+t[3]*t[3] <= 32*W*D);
            require(std::abs(t[0])+std::abs(t[1])+std::abs(t[2])+std::abs(t[3]) <= 20*W);
            }
            for(I h:{1,-2}) {
                auto u=target(i,h),v1=target(i+1,h);
                require(u.j==v1.j || u.r==0 || v1.r==0 || u.r==K || v1.r==K);
            }
        }
        for(I j=0;j<=m;++j) {
            auto k=index(i,j);
            if(i<n) js=std::max<I>(js,std::abs(f[index(i+1,j)]-f[k]));
            if(j<m) jt=std::max<I>(jt,std::abs(f[index(i,j+1)]-f[k]));
            auto e=ends(i,j,policy);
            Wide val=2*integrate<Wide>(e[0],e[1],tl,f,pre)+integrate<Wide>(e[2],e[3],th,f,pre);
            I ratio=lower_ratio(val,den*f[k]);
            lo=std::min(lo,ratio);
            hi=std::max(hi,ratio+1);
        }
    }
    require(3*policy.E*policy.E*1000000LL <= policy.t_bound*W*D);
    I err_s=ceil_ratio(Wide(unit)*(8*n*js+10*m*jt),Wide(8)*n*n*minimum);
    I err_t=ceil_ratio(Wide(unit)*policy.t_bound*n*js,Wide(2000000)*m*m*minimum);
    I lower=lo-err_s-err_t;
    std::cout<<size<<" nodes, min entry "<<minimum<<", jumps "<<js<<" "<<jt
             <<", nodal rate "<<lo<<", allowances "<<err_s<<" "<<err_t
             <<", continuous lower per trillion "<<lower<<", upper "<<hi+err_s+err_t<<std::endl;
    return {lower,hi+err_s+err_t};
}
int main() {
    static_assert(21*8000==7*D && 36*2000==3*D);
    auto first=certify({-21,false,4});
    require(first[0]>=580509496000LL);
    auto same_windows=certify({-36,false,11});
    auto memory_shift=certify({-36,true,11});
    require(memory_shift[0]>same_windows[1] && memory_shift[0]>first[1]);
    require(memory_shift[0]>=580509532000LL);
}
