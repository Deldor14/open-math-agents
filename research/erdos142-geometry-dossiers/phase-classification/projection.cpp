// Integer sweep of angular interval sums in the reflected four-dimensional clip.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>

constexpr int m=128,n=256,k=24;
struct Arc {int lo,hi;};
using Row=std::vector<Arc>;
int mod(int a,int b){int r=a%b;return r<0?r+b:r;}
void require(bool b,const char* msg){if(!b)throw std::runtime_error(msg);}
int main(int argc,char**argv){
    require(argc==5,"expected seed.bin, translations.tsv, joint counts and angular counts outputs");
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
    std::int64_t low=0;
    std::vector<std::uint32_t> lowst(n*n,0), highst(n*n,0);
    for(int i=0;i<m;++i){
        int h=0;
        while(h<k && 1000*(k-1)*(i+1)>m*(300*(k-1)+560*h))++h;
        birth[i]=h;
        for(int s=0;s<n;++s){
            auto& row=rows[i*n+s];int t=0;
            while(t<n){if(!at(i,s,t)){++t;continue;}
                require(i<3*m/4,"seed above declared support");
                int a=t;while(t<n && at(i,s,t)){require(at(i,s,t)==1,"nonbinary seed");++t;}
                for(int pixel=a;pixel<t;++pixel) lowst[s*n+pixel]+=k-h;
                row.push_back({a,t});low+=std::int64_t(t-a)*(k-h);
            }
        }
    }
    std::array<std::int64_t,k> upper{};
    int upperz[k][m]={};
    std::vector<std::uint16_t> counts(k*m*n,0);
    struct Pair {int i,j,h;};
    for(int z=0;z<m;++z){
        std::vector<Pair> options;
        for(int i=0;i<3*m/4;++i)for(int carry=0;carry<2;++carry){
            int j=mod(z-i-carry,m),h=birth[i]+birth[j];
            if(j>=i && j<3*m/4 && h<k)options.push_back({i,j,h});
        }
        for(int s=0;s<n;++s){
            int diff[k][n+1]={};
            for(auto [i,j,h]:options){
                int* delta=diff[h];auto a0=&rows[i*n],b0=&rows[j*n];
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
            std::array<bool,n> blocked{};
            for(int h=0;h<k;++h){
                int active=0;auto key=J[h];
                auto src=&seed[(mod(key[0]-z,m)*n+mod(key[1]-s,n))*n];
                for(int t=0;t<n;++t){
                    active+=diff[h][t];require(active>=0,"invalid interval sweep");
                    blocked[t]=blocked[t] || active!=0;
                    if(!blocked[t] && src[(key[2]-t)&(n-1)]){++highst[s*n+t];++upper[h];++upperz[h][z];++counts[(h*m+z)*n+s];}
                }
                require(active+diff[h][n]==0,"unbalanced sweep");
            }
        }
    }
    for(int h=0;h<k;++h){for(int z=0;z<m;++z) std::cout<<upperz[h][z]<<" ";std::cout<<"\n";}
    std::ofstream projected(argv[3],std::ios::binary);
    for (auto count : counts) { projected.put(char(count & 255)); projected.put(char(count >> 8)); }
    require(bool(projected),"failed writing joint counts");
    std::ofstream angular(argv[4],std::ios::binary);
    for(int s=0;s<2*n;++s) for(int t=0;t<2*n;++t){
        const auto weight=2*lowst[(s/2)*n+(t/2)]+highst[(s%n)*n+(t%n)];
        for(int b=0;b<4;++b) angular.put(char((weight>>(8*b)) & 255));
    }
    require(bool(angular),"failed writing angular counts");
    std::int64_t total=0;for(int h=0;h<k;++h){total+=upper[h];std::cout<<h<<" "<<upper[h]<<"\n";}
    std::cout<<"lower "<<low<<" upper "<<total<<" numerator "<<2*low+total<<" denominator "<<4LL*k*m*n*n<<"\n";
    require(low==26251602 && total==25651934,"totals disagree with the proposed bound");
}
