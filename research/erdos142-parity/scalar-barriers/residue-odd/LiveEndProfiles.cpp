#include <algorithm>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>
#include <string>
using Word=std::uint64_t;

int main(int argc,char** argv){
    if(argc!=3) return 1;
    const int a=std::stoi(argv[1]), id=std::stoi(argv[2]), n=2*a+1;
    if(a<10 || a>16) return 1;
    std::vector<int> g(n+1);g[0]=1;g[n]=-1;int code=id/2;
    for(int i=1;i<a;++i){g[i]=code%3-1;code/=3;g[n-i]=-g[i];}
    g[a]=id%2;g[a+1]=1-g[a];
    Word trim=1;for(int i=1;i<n;++i)trim*=3;
    auto digit=[](Word h,int i){while(i--)h/=3;return int(h%3)-1;};
    auto append=[&](Word h,int v){return h%trim*3+(v+1);};
    auto tail=[&](Word h){int t=0;for(int i=1;i<=n;++i){t+=(int(h%3)-1)*g[i];h/=3;}return t;};
    auto edges=[&](Word w,auto visit){Word h=w/2;int t=tail(h),f=digit(h,a-1);
        for(int x=-1;x<=1;++x)for(int p=0;p<=1;++p)
            if(p-f>=0 && p-f<=1 && (x+t-int(w%2)-p)%5==0)
                visit(2*append(h,x)+p,p,p-f);
    };
    struct Pref {Word w;unsigned c,d;};
    std::vector<Pref> pref={{2*((3*trim-1)/2+1)+1,1,1}};
    for(int k=1;k<20;++k){std::vector<Pref> next;
        for(auto p:pref)edges(p.w,[&](Word w,int c,int d){next.push_back({w,p.c|(unsigned(c)<<k),p.d|(unsigned(d)<<k)});});
        pref.swap(next);
    }
    std::unordered_map<Word,bool> seen;
    std::vector<Word> queue,good;
    auto add=[&](Word w){if(seen.emplace(w,false).second)queue.push_back(w);};
    for(auto p:pref)add(p.w);
    for(std::size_t j=0;j<queue.size();++j){Word w=queue[j];
        for(int mid=0;mid<=1;++mid){
            Word h=w/2;int prev=w%2;bool ok=true;
            for(int t=0;t<=a;++t){
                int f=t==0?mid:t==1?1-mid:-digit(w/2,t-2);
                int p=(f+tail(h)-prev+100)%5, F=digit(h,a-1),G=g[t],high=p-F-G+(t==a);
                if(p>1 || high<0 || high>1 || p-F<0 || p-F>1 || p-G<0 || p-G>1){ok=false;break;}
                h=append(h,f);prev=p;
                if(t==a && (-digit(w/2,a-1)+tail(h)-p-high+1)%5)ok=false;
            }
            if(!ok)continue;
            good.push_back(w);seen[w]=true;break;
        }
        edges(w,[&](Word s,int,int){add(s);});
    }
    for(std::size_t i=0;i<good.size();++i){
        Word w=good[i],h=w/2;int x=int(h%3)-1,low=w%2;
        for(int old=0;old<3;++old){
            Word prev=h/3+old*trim;
            int d=low-digit(prev,a-1), p=(x+tail(prev)-low+100)%5;
            if(d<0 || d>1 || p>1)continue;
            Word v=2*prev+p;
            auto hit=seen.find(v);
            if(hit!=seen.end() && !hit->second){hit->second=true;good.push_back(v);}
        }
    }
    int viable=0;
    for(auto p:pref){
        if(!seen.at(p.w))continue;
        ++viable;std::cout<<p.c<<' '<<p.d;
        for(int k=1;k<=19;k+=2){
            int gap=0;for(int i=0;i<=k;++i)
                if((p.c>>i&1)&&(p.d>>(k-i)&1))gap+=g[a-k/2+i];
            std::cout<<' '<<gap;
        }
        std::cout<<'\n';
    }
    std::cerr<<id<<" viable "<<viable<<" of "<<pref.size()<<" states "<<seen.size()<<" live "<<good.size()<<'\n';
}
