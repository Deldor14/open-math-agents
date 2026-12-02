#include <array>
#include <cstdint>
#include <iostream>
#include <unordered_set>
#include <vector>
#include <algorithm>
using Word = std::uint64_t;
struct Prefix {Word state; std::uint32_t c,d;};
int main(){
    constexpr int last=19;
    std::array<int,22> g{};
    for(int i=0;i<6;++i) {g[i]=1;g[21-i]=-1;}
    g[10]=1;
    Word trim=1;
    for(int i=0;i<20;++i) trim*=3;
    Word zero=(3*trim-1)/2;
    auto edges=[&](Word state,auto visit){
        Word history=state/2, cursor=history;
        int previous=state%2, tail=0, delay=0;
        for(int i=1;i<=21;++i){
            int symbol=int(cursor%3)-1;cursor/=3;
            tail+=g[i]*symbol;
            if(i==10) delay=symbol;
        }
        for(int x=-1;x<=1;++x) for(int c=0;c<=1;++c){
            int d=c-delay;
            if(d<0 || d>1 || (x+tail-previous-c)%5!=0) continue;
            visit(2*((history%trim)*3+(x+1))+c,c,d);
        }
    };
    std::vector<Prefix> prefixes={{2*(zero+1)+1,1,1}};
    for(int k=1;k<=last;++k){
        std::vector<Prefix> next;
        for(auto p:prefixes) edges(p.state,[&](Word state,int c,int d){
            auto cm=p.c|(std::uint32_t(c)<<k),dm=p.d|(std::uint32_t(d)<<k);
            if(k==last){
                int gap=0;
                for(int i=0;i<=k;++i)
                    if(((cm>>i)&1) && ((dm>>(k-i))&1)) gap+=g[(21-k)/2+i];
                if(gap==-1) return;
            }
            next.push_back({state,cm,dm});
        });
        prefixes.swap(next);
    }
    std::unordered_set<Word> seen;
    std::vector<Word> queue;
    for(auto p:prefixes) if(seen.insert(p.state).second) queue.push_back(p.state);
    for(std::size_t j=0;j<queue.size();++j){
        if(queue[j]==2*zero){
            std::cout<<"return reachable; prefixes "<<prefixes.size()<<" visited "<<seen.size()<<"\n";
            return 1;
        }
        edges(queue[j],[&](Word s,int,int){
            if(seen.insert(s).second) queue.push_back(s);
        });
    }
    if(prefixes.size()!=934 || seen.size()!=379266) return 2;
    std::cout<<"no return; prefixes "<<prefixes.size()<<" states "<<seen.size()<<"\n";
}
