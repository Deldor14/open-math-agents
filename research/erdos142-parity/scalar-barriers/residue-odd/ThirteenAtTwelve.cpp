#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <unordered_set>
#include <vector>

// The two bit planes store positive and negative past coefficients of f.
using Word=std::uint64_t;
struct Kernel {
    static constexpr int a=12, n=25;
    static constexpr unsigned mask=(1u<<n)-1;
    int g[n+1]{};
    unsigned plus=0,minus=0;
    explicit Kernel(int id){
        int code=id/2;g[0]=1;g[n]=-1;
        for(int i=1;i<a;++i){g[i]=code%3-1;code/=3;g[n-i]=-g[i];}
        g[a]=id%2;g[a+1]=1-g[a];
        for(int i=1;i<=n;++i){
            if(g[i]>0)plus|=1u<<(i-1);
            if(g[i]<0)minus|=1u<<(i-1);
        }
    }
    static int digit(Word w,int i){return int(w>>i&1)-int(w>>(n+i)&1);}
    static int previous(Word w){return w>>(2*n);}
    static Word next(Word w,int x,int p){
        return ((w<<1)&((Word(mask)<<n|mask)&~((Word(1)<<n)|1))) |
            Word(x>0) | (Word(x<0)<<n) | (Word(p)<<(2*n));
    }
    int tail(Word w) const{
        unsigned pos=w&mask,neg=(w>>n)&mask;
        return __builtin_popcount(pos&plus)+__builtin_popcount(neg&minus)
              -__builtin_popcount(pos&minus)-__builtin_popcount(neg&plus);
    }
    template<class Visit> void edges(Word w,Visit visit) const{
        int base=tail(w)-previous(w), f=digit(w,a-1);
        for(int x=-1;x<=1;++x){
            int p=(base+x+100)%5, d=p-f;
            if(p<=1 && d>=0 && d<=1)visit(next(w,x,p),p,d);
        }
    }
    bool closes(Word w,int c) const{
        Word h=w;
        for(int t=0;t<=a;++t){
            int x=t==0?c:t==1?1-c:-digit(w,t-2);
            int p=(x+tail(h)-previous(h)+100)%5,F=digit(h,a-1),G=g[t];
            int hi=p-F-G+(t==a);
            if(p>1 || hi<0 || hi>1 || p-F<0 || p-F>1 || p-G<0 || p-G>1)return false;
            h=next(h,x,p);
            if(t==a && (-digit(w,a-1)+tail(h)-p-hi+1)%5)return false;
        }
        return true;
    }
    int gap(unsigned c,unsigned d,int k) const{
        int sum=0;
        for(int i=0;i<=k;++i)
            if((c>>i&1)&&(d>>(k-i)&1))sum+=g[a-k/2+i];
        return sum;
    }
};

struct Prefix{Word w; unsigned c,d;};
int main(){
    size_t totalStates=0, prefixCount=0, survivingKernels=0;
    for(int id=0;id<354294;++id){
        Kernel k(id);
        std::vector<Prefix> p={{Kernel::next(0,1,1),1,1}},q;
        for(int i=1;i<26 && !p.empty();++i){
            q.clear();
            for(auto v:p)k.edges(v.w,[&](Word w,int l,int r){
                unsigned c=v.c|(unsigned(l)<<i),d=v.d|(unsigned(r)<<i);
                if(i%2 && k.gap(c,d,i)%5!=0)return;
                q.push_back({w,c,d});
                if(i+1>12 && i+1<26 && (k.closes(w,0)||k.closes(w,1)))
                    throw std::logic_error("short prefix can close");
            });
            p.swap(q);
        }
        prefixCount+=p.size();survivingKernels+=!p.empty();
        std::unordered_set<Word> seen;
        std::vector<Word> queue;
        auto add=[&](Word v){if(seen.insert(v).second)queue.push_back(v);};
        for(auto v:p)add(v.w);
        for(std::size_t j=0;j<queue.size();++j){
            Word w=queue[j];
            if(k.closes(w,0)||k.closes(w,1))throw std::logic_error("reachable closure");
            k.edges(w,[&](Word v,int,int){add(v);});
        }
        totalStates+=seen.size();
    }
    std::cout<<"kernels with eligible prefixes "<<survivingKernels
        <<", prefixes "<<prefixCount<<", continuation states "<<totalStates<<"\n";
    return totalStates==463388?0:1;
}
