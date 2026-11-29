// Integer sweep of angular interval sums in the reflected four-dimensional clip.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <future>
#include <iostream>
#include <stdexcept>
#include <vector>

#ifndef GRID_N
#define GRID_N 1024
#endif
#ifndef GRID_M
#define GRID_M 256
#endif
#ifndef OUTER_BANDS
#define OUTER_BANDS 48
#endif
constexpr int m=GRID_M,n=GRID_N,k=OUTER_BANDS;
struct Arc {int lo,hi;};
using Row=std::vector<Arc>;
int mod(int a,int b){int r=a%b;return r<0?r+b:r;}
void require(bool b,const char* msg){if(!b)throw std::runtime_error(msg);}
int main(int argc,char**argv){
    require(argc==6,"expected seed.bin shifts.tsv cuts.txt free.bits upper.bits");
    std::vector<unsigned char> freebits(m*n*n/8), upperbits(m*n*n/8);
    std::array<int,k> cuts; std::ifstream cutfile(argv[3]);
    for(int &x:cuts) require(bool(cutfile>>x) && x>=0 && x<=m,"bad cut");
    require(std::is_sorted(cuts.begin(),cuts.end()),"cuts not sorted");
    std::ifstream file(argv[1],std::ios::binary), shifts(argv[2]);
    std::vector<unsigned char> seed(m*n*n);
    file.read(reinterpret_cast<char*>(seed.data()),seed.size());
    require(file.gcount()==static_cast<long>(seed.size()) && file.peek()==EOF,"bad seed size");
    auto at=[&](int z,int s,int t){return seed[(z*n+s)*n+t];};
    std::array<std::array<int,3>,k> J;
    for(auto& v:J)require(bool(shifts>>v[0]>>v[1]>>v[2]) && v[0]>=0 && v[0]<m &&
        v[1]>=0 && v[1]<n && v[2]>=0 && v[2]<n,"bad shift");
    int extra;require(!(shifts>>extra),"excess shifts");
    std::array<int,m> birth{};
    std::vector<Row> rows(m*n);
    for(int i=0;i<m;++i){
        int h=0;
        while(h<k && cuts[h]<=i)++h;
        birth[i]=h;
        for(int s=0;s<n;++s){
            auto& row=rows[i*n+s];int t=0;
            while(t<n){if(!at(i,s,t)){++t;continue;}
                require(i<3*m/4,"seed above declared support");
                int a=t;while(t<n && at(i,s,t)){require(at(i,s,t)==1,"nonbinary seed");++t;}
                row.push_back({a,t});
            }
        }
    }
    std::array<int,m> upperz{};
    struct Pair {int i,j;};
    auto sweep = [&](int parity) {
    for(int z=parity;z<m;z+=2){
        std::vector<Pair> options;
        for(int i=0;i<3*m/4;++i)for(int carry=0;carry<2;++carry){
            int j=mod(z-i-carry,m),h=birth[i]+birth[j];
            if(j>=i && j<3*m/4 && h<k)options.push_back({i,j});
        }
        for(int s=0;s<n;++s){
            int diff[n+1]={};
            for(auto [i,j]:options){
                int* delta=diff;auto a0=&rows[i*n],b0=&rows[j*n];
                for(int u=0;u<n;++u){
                    if(a0[u].empty())continue;
                    for(int carry=0;carry<2;++carry){
                        int v=(s-u-carry)&(n-1);
                        if((i==j && u>v) || b0[v].empty())continue;
                        for(auto A:a0[u])for(auto B:b0[v]){
                            int left=(A.lo+B.lo)&(n-1),len=A.hi-A.lo+B.hi-B.lo;
                            if(len>=n){++delta[0];--delta[n];}
                            else if(left+len<=n){++delta[left];--delta[left+len];}
                            else{++delta[left];--delta[n];++delta[0];--delta[left+len-n];}
                        }
                    }
                }
            }
            int active=0;
            auto key=J[k-1];
            auto src=&seed[(mod(key[0]-z,m)*n+mod(key[1]-s,n))*n];
            for(int t=0;t<n;++t){
                active+=diff[t];
                require(active>=0,"unbalanced start");
                if(active) continue;
                int offset=(z*n+s)*n+t;
                unsigned char bit=1u<<(t%8);
                freebits[offset/8]|=bit;
                if(src[(key[2]-t)&(n-1)]){
                    upperbits[offset/8]|=bit;
                    ++upperz[z];
                }
            }
            require(active+diff[n]==0,"unbalanced end");
        }
    }
    };
    auto even=std::async(std::launch::async,sweep,0);
    sweep(1);even.get();
    for(int z=0;z<m;++z) std::cout<<upperz[z]<<" ";
    std::cout<<"\n";
    for(int j=0;j<2;j++){
        const auto& bits=j?upperbits:freebits;
        std::ofstream out(argv[4+j],std::ios::binary);
        out.write(reinterpret_cast<const char*>(bits.data()),bits.size());
        out.close();
        require(bool(out),"failed to write masks");
    }
}
