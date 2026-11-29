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
    require(argc==5,"expected seed.bin, translations.tsv, cuts.txt and exclusion.bin");
    std::vector<unsigned char> exclusion(m*n*n,k);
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
    std::int64_t low=0;
    for(int i=0;i<m;++i){
        int h=0;
        while(h<k && cuts[h]<=i)++h;
        birth[i]=h;
        for(int s=0;s<n;++s){
            auto& row=rows[i*n+s];int t=0;
            while(t<n){if(!at(i,s,t)){++t;continue;}
                require(i<3*m/4,"seed above declared support");
                int a=t;while(t<n && at(i,s,t)){require(at(i,s,t)==1,"nonbinary seed");++t;}
                row.push_back({a,t});low+=std::int64_t(t-a)*(k-h);
            }
        }
    }
    std::array<std::int64_t,k> upper{};
    int upperz[k][m]={};
    struct Pair {int i,j,h;};
    auto sweep = [&](int parity) {
    for(int z=parity;z<m;z+=2){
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
                    if(!blocked[t] && active) exclusion[(z*n+s)*n+t]=h;
                    blocked[t]=blocked[t] || active!=0;
                    if(!blocked[t] && src[(key[2]-t)&(n-1)])++upperz[h][z];
                }
                require(active+diff[h][n]==0,"unbalanced sweep");
            }
        }
    }
    };
    auto even=std::async(std::launch::async,sweep,0);
    sweep(1);even.get();
    for(int h=0;h<k;++h){
        for(int z=0;z<m;++z){upper[h]+=upperz[h][z];std::cout<<upperz[h][z]<<" ";}
        std::cout<<"\n";
    }
    std::int64_t total=0;for(int h=0;h<k;++h){total+=upper[h];std::cout<<h<<" "<<upper[h]<<"\n";}
    std::cout<<"lower "<<low<<" upper "<<total<<" numerator "<<2*low+total<<" denominator "<<4LL*k*m*n*n<<"\n";
    require(low>0 && total>0,"empty block");
    std::ofstream out(argv[4],std::ios::binary);
    out.write(reinterpret_cast<const char*>(exclusion.data()),exclusion.size());
    out.close();require(bool(out),"failed to write exclusion grid");
}
