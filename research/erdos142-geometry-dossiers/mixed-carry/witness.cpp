// Direct witnesses on every grid target. No Fourier or modular transforms.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <random>
#include <stdexcept>
#include <vector>
int main(int argc,char**argv){
    constexpr int n=32,w=96,N=w*n*n*n;
    if(argc!=2)return 2;
    std::ifstream f(argv[1],std::ios::binary);std::vector<unsigned char> mask(N);
    f.read(reinterpret_cast<char*>(mask.data()),N);if(f.gcount()!=N || f.peek()!=EOF)return 2;
    using Cell=std::array<int,4>;std::vector<Cell> a;
    for(int k=0;k<N;++k)if(mask[k]){
        a.push_back({(2*(k/32768))%w,2*(k/1024)%n,2*(k/32)%n,2*k%n});
    }
    if(a.size()!=118982)return 2;
    std::mt19937 rng(41);std::shuffle(a.begin(),a.end(),rng);
    auto other=[&](const Cell& s,const Cell& target){
        const int x=(s[0]-target[0]+w)%w;
        const int y=(s[1]-target[1]+n)%n;
        const int z=(s[2]-target[2]+n)%n;
        const int v=(s[3]-target[3]+n)%n;
        return mask[((x*n+y)*n+z)*n+v];
    };
    std::uint64_t probes=0;
    for(int k=0;k<N;++k){
        Cell target={k/32768,k/1024%n,k/32%n,k%n};
        bool seen=false;
        for(const auto& s:a){++probes;if(other(s,target)){seen=true;break;}}
        if(!seen)throw std::runtime_error("uncovered target");
    }
    int minCount=0;for(const auto& s:a)minCount+=other(s,{85,23,26,30});
    if(minCount!=297)return 3;
    std::cout<<"Direct witnesses for "<<N<<" targets in "<<probes
             <<" trials; 297 representations at the reported minimizer.\n";
}
