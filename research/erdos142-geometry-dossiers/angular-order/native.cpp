// Integrate periodic semicircles by updating their overlap at every boundary event.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <future>
#include <iostream>
#include <stdexcept>
#include <vector>
constexpr int n=1024, bands=48, nz=256;
using Counts=std::array<int,bands>;
using Plane=std::array<Counts,n>;
void add(Counts& v,int onset,int length){
    for(int h=0;h<onset;++h)v[h]+=length;
}
void row(const std::array<int,n>& a,Counts& best){
    std::vector<int> edges;
    for(int t=0;t<n;++t)if(a[t]!=a[(t+n-1)%n])edges.push_back(t);
    if(edges.empty()){add(best,a[0],n/2);return;}
    for(int freq : {1,2,4,8}){
        int period=n/freq,half=period/2;
        std::vector<int> events={0,period};
        for(int t:edges){
            events.push_back(t%period);
            events.push_back((t+half)%period);
        }
        std::sort(events.begin(),events.end());
        events.erase(std::unique(events.begin(),events.end()),events.end());
        Counts mass{};
        for(int k=0;k<freq;++k){
            int t=k*period,end=t+half;
            auto p=std::upper_bound(edges.begin(),edges.end(),t);
            while(t<end){
                int next=p==edges.end()?end:std::min(*p,end);
                add(mass,a[t],next-t);t=next;if(p!=edges.end())++p;
            }
        }
        for(unsigned e=0;e+1<events.size();++e){
            int x=events[e],dx=events[e+1]-x;
            for(int h=0;h<bands;++h)best[h]=std::max(best[h],mass[h]);
            for(int k=0;k<freq;++k){
                int l=a[x+k*period],r=a[(x+k*period+half)%n];
                if(l==r)continue;
                int sign=r>l?dx:-dx;
                for(int h=std::min(l,r);h<std::max(l,r);++h)mass[h]+=sign;
            }
        }
    }
}
Counts halfwindow(const Plane& rows){
    Counts v{};for(int s=0;s<n/2;++s)for(int h=0;h<bands;++h)v[h]+=rows[s][h];
    Counts best=v;
    for(int s=0;s<n;++s){
        for(int h=0;h<bands;++h){
            v[h]+=rows[(s+n/2)%n][h]-rows[s][h];
            best[h]=std::max(best[h],v[h]);
        }
    }
    return best;
}
int main(int argc,char**argv){
    if(argc!=3)throw std::runtime_error("expected onset grid and output table");
    std::ifstream f(argv[1],std::ios::binary);std::ofstream out(argv[2]);
    std::vector<unsigned char> grid(n*n);
    for(int z=0;z<nz;++z){
        f.read(reinterpret_cast<char*>(grid.data()),grid.size());
        if(!f||*std::max_element(grid.begin(),grid.end())>bands)throw std::runtime_error("invalid onset plane");
        auto run=[&](bool swap){
            Plane result{};
            std::array<int,n> a{};
            for(int s=0;s<n;++s){
                for(int t=0;t<n;++t)a[t]=grid[swap?t*n+s:s*n+t];
                row(a,result[s]);
            }
            return halfwindow(result);
        };
        auto rev=std::async(std::launch::async,run,true);
        auto u=run(false),v=rev.get();
        for(int h=0;h<bands;++h)out<<z<<" "<<h<<" "<<u[h]<<" "<<v[h]<<"\n";
    }
    if(f.peek()!=EOF||!out)throw std::runtime_error("invalid grid or output");
}
