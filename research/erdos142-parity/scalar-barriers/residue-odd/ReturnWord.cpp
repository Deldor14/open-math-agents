#include <algorithm>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>

// Bidirectional search for a finite nonempty word with zero boundary history.
using W=std::uint64_t;
struct Link {W other;int x,p;};
using Map=std::unordered_map<W,Link>;
int main(int argc,char** argv) {
    if(argc!=6) return 1;
    const int a=std::stoi(argv[1]),w=std::stoi(argv[2]),c=std::stoi(argv[3]),M=std::stoi(argv[4]);
    const size_t cap=std::stoul(argv[5]); if(a<1 || a>16 || w<1||w>a||M<5) return 1;
    std::vector<int> g(2*a+2);
    for(int i=0;i<w;++i){g[i]=1;g[2*a+1-i]=-1;}
    g[a]=c;g[a+1]=1-c;
    W trim=1;for(int i=0;i<2*a;++i) trim*=3;
    W zero=(3*trim-1)/2;
    W start=2*(zero+1)+1, end=2*zero;
    auto append=[&](W H,int x){return H%trim*3+(x+1);};
    auto terms=[&](W H){
        int sum=0,F=0;
        for(int i=1;i<=2*a+1;++i){
            int d=static_cast<int>(H%3)-1;H/=3;
            sum+=d*g[i];if(i==a) F=d;
        }
        return std::pair<int,int>(sum,F);
    };
    Map fw={{start,{end,1,1}}},bw={{end,{end,0,0}}};
    std::vector<W> left={start},right={end};
    W meet=0;bool found=false;
    while(!left.empty()&&!right.empty()&&!found&&fw.size()+bw.size()<cap) {
        bool forward=left.size()<=right.size();
        auto& frontier=forward?left:right;
        auto& own=forward?fw:bw;
        auto& other=forward?bw:fw;
        std::vector<W> next;
        auto add=[&](W child,W parent,int x,int p){
            if(!own.emplace(child,Link{parent,x,p}).second) return;
            if(other.count(child)){found=true;meet=child;}
            next.push_back(child);
        };
        for(W k:frontier) {
            W H=k/2;int p=k%2;
            if(forward){
                auto t=terms(H);
                for(int x=-1;x<=1;++x) for(int v=0;v<=1;++v)
                    if(v-t.second>=0&&v-t.second<=1 && (x+t.first-p-v)%M==0)
                        add(2*append(H,x)+v,k,x,v);
            } else {
                int x=static_cast<int>(H%3)-1;
                for(int last=-1;last<=1;++last) {
                    W old=H/3+(last+1)*trim;auto t=terms(old);
                    if(p-t.second<0 || p-t.second>1) continue;
                    for(int prev=0;prev<=1;++prev)
                        if((x+t.first-p-prev)%M==0) add(2*old+prev,k,x,p);
                }
            }
            if(found) break;
        }
        frontier.swap(next);
    }
    if(!found){std::cout<<"unmet "<<fw.size()<<' '<<bw.size()<<' '<<left.size()<<' '<<right.size()<<std::endl;return 0;}
    std::vector<Link> word;
    for(W i=meet;;){auto l=fw.at(i);word.push_back(l);if(i==start) break;i=l.other;}
    std::reverse(word.begin(),word.end());
    for(W i=meet;i!=end;){auto l=bw.at(i);word.push_back(l);i=l.other;}
    std::cout<<word.size()<<std::endl;
    for(auto l:word) std::cout<<l.x<<' '<<l.p<<'\n';
}
