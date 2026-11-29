// Verify coverage of slopes and a positive comparison vector on each closed interval.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>
using I=std::int64_t;using W=__int128;
constexpr I den=1<<20;
void verify(I l,I r,I n){
    I size=3*n/4;
    std::vector<I> cut(size),v(size,100000000),sum(size+1),look(size);
    for(I i=0;i<size;++i){
        I p=0,q=size;
        while(p<q){
            I j=(p+q)/2;
            bool reaches=false;
            for(I b:std::array<I,2>{i,i+1})for(I w:std::array<I,2>{l,r}){
                I phi_n=i<n/2?2*b:3*n-4*b;
                reaches|=W(6*den)*j < W(3*den)*n+W(2*w)*(3*phi_n-n);
            }
            if(reaches)p=j+1;else q=j;
        }
        cut[i]=p;
    }
    for(int step=0;step<32;++step){
        for(I i=0;i<size;++i)sum[i+1]=sum[i]+v[i];
        bool good=true;
        for(I i=0;i<size;++i){
            look[i]=sum[cut[i]];
            good&=W(100000)*look[i]<=W(58006)*n*v[i];
        }
        if(good)return;
        I div=std::max<I>(1,(*std::max_element(look.begin(),look.end())+99999999)/100000000);
        for(I i=0;i<size;++i)v[i]=std::max<I>(1,look[i]/div);
    }
    throw std::runtime_error("failed positive vector");
}
int main(int argc,char**argv){
    if(argc!=2)throw std::runtime_error("expected frozen intervals file");
    std::ifstream f(argv[1]);I prev=-2*den,l,r,n,total=0,count=0;
    while(f>>l>>r>>n){
        if(prev!=l||l>=r||r>5*den||(n!=1536&&n!=12288&&n!=98304))throw std::runtime_error("invalid interval");
        verify(l,r,n);prev=r;total+=3*n/4;++count;
    }
    if(!f.eof()||prev!=5*den||count!=384)throw std::runtime_error("incomplete cover");
    std::cout<<"verified "<<count<<" closed parameter intervals and "<<total<<" row bounds\n";
}
