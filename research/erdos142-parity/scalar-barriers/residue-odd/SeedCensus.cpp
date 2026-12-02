#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <deque>
#include <iostream>
#include <numeric>
#include <unordered_set>
#include <vector>

// The latest coefficient occupies the least significant ternary digit; zero is encoded by 1.
class Automaton {
    using Word=std::uint64_t;
    struct State { Word word; int previous, divisor, age, depth; };
    int a, threshold;
    std::vector<int> g;
    Word trim=1, initial=0;
    std::uint64_t visited=0, stepCount=0;
    bool accepted=false; bool needGap=false; bool allThirteen=false;
    int fixed=0;
    size_t cap=0;
    bool capped=false;

    Word append(Word word,int v) const { return (word%trim)*3+(v+1); }
    int digit(Word word,int position) const {
        while(position--) word/=3;
        return static_cast<int>(word%3)-1;
    }
    int convolutionTail(Word word) const {
        int value=0;
        for(size_t i=1;i<g.size();++i) {
            value+=(static_cast<int>(word%3)-1)*g[i];
            word/=3;
        }
        return value;
    }
    bool allowed(int d) const { return fixed ? d%fixed==0 : d==0 || d>=threshold; }
    static bool bit(int x) { return x==0 || x==1; }

    int close(const State& st,int mid) const {
        Word word=st.word;
        int previous=st.previous, d=st.divisor;
        // Once the history and midpoint orientation are fixed, P is unique modulo
        // a specified modulus. With an unknown modulus keep both binary branches.
        std::vector<std::pair<int,int>> branches={{previous,d}};
        for(int t=0;t<=a;++t) {
            int v=t==0 ? mid : t==1 ? 1-mid : -digit(st.word,t-2);
            int raw=v+convolutionTail(word);
            int F=digit(word,a-1), G=g[t];
            word=append(word,v);
            std::vector<std::pair<int,int>> next;
            for(auto old:branches) for(int low=0;low<=1;++low) {
                int high=low-F-G+(t==a);
                if(!bit(high)||!bit(low-F)||!bit(low-G)) continue;
                int nd=std::gcd(old.second,raw-old.first-low);
                if(!allowed(nd)) continue;
                if(t==a) {
                    int last=a==0 ? 1-mid : -digit(st.word,a-1);
                    // At offset a+1 the reflected f coefficient uses index a-1.
                    int final=std::gcd(nd,last+convolutionTail(word)-low-high+1);
                    if(allowed(final)) return threshold;
                } else next.emplace_back(low,nd);
            }
            branches.swap(next);
            if(branches.empty()) break;
        }
        return 0;
    }
    void traverse() {
        std::deque<State> todo;
        std::unordered_set<Word> seen;
        auto add=[&](State s) {
            Word key=((s.word*2+s.previous)*(2*a+4)+s.divisor)*(a+2)+s.age;
            if(fixed) key=(s.word*2+s.previous)*(a+2)+s.age;
            if(seen.insert(key).second) todo.push_back(s);
        };
        if(!needGap) add({initial,1,0,1,1});
        else {
            struct Prefix{Word w;int old;unsigned left,right;};
            std::vector<Prefix> prefixes={{initial,1,1,1}};
            const int last=allThirteen ? 25 : 19;
            for(int j=1;j<=last;++j){
                std::vector<Prefix> next;
                for(auto p:prefixes){
                    int tail=convolutionTail(p.w),delay=digit(p.w,a-1);
                    for(int x=-1;x<=1;++x) for(int low=0;low<=1;++low){
                        int high=low-delay;
                        if(!bit(high) || (x+tail-low-p.old)%5)continue;
                        Prefix v={append(p.w,x),low,p.left|(unsigned(low)<<j),
                                  p.right|(unsigned(high)<<j)};
                        if(allThirteen && j%2){
                            int diff=0;
                            for(int i=0;i<=j;++i)if((v.left>>i&1)&&(v.right>>(j-i)&1))
                                diff+=g[a-j/2+i];
                            if(diff%5)continue;
                        }
                        if(allThirteen && j+1>a && j<last){
                            State tailState={v.w,low,0,a+1,j+1};
                            if(close(tailState,0)||close(tailState,1))throw std::logic_error("short closure");
                        }
                        next.push_back(v);
                    }
                }
                prefixes.swap(next);
            }
            for(auto p:prefixes){
                int gap=0;
                for(int i=0;i<20;++i)
                    if(((p.left>>i)&1) && ((p.right>>(19-i))&1))gap+=g[a-9+i];
                if(allThirteen || gap==0) add({p.w,p.old,0,a+1,last+1});
            }
        }
        while(!todo.empty() && !accepted) {
            if(cap && seen.size()>cap) { capped=true; break; }
            State s=todo.front(); todo.pop_front();
            if(s.age==a+1) for(int c=0;c<=1;++c) {
                int modulus=close(s,c);
                if(modulus) {
                    std::cout<<"accept "<<a<<' '<<s.depth<<' '<<modulus<<" g"; for(int z:g) std::cout<<' '<<z; std::cout<<std::endl;
                    accepted=true;return;
                }
            }
            int F=digit(s.word,a-1), tail=convolutionTail(s.word);
            for(int x=-1;x<=1;++x) for(int low=0;low<=1;++low) {
                if(!bit(low-F)) continue;
                int d=std::gcd(s.divisor,x+tail-s.previous-low);
                if(allowed(d)) {
                    ++stepCount;
                    add({append(s.word,x),low,d,std::min(a+1,s.age+1),s.depth+1});
                }
            }
        }
        visited+=seen.size();
    }
public:
    Automaton(int k,int t):a(k),threshold(t),g(2*a+2) {
        for(int i=0;i<2*a;++i) trim*=3;
        initial=(3*trim-1)/2+1;
        g.front()=1;g.back()=-1;
    }
    std::uint64_t census(int id,bool gap,bool thirteen) {
        fixed=5;needGap=gap;allThirteen=thirteen;
        int code=id/2;
        for(int i=1;i<a;++i){g[i]=code%3-1;code/=3;g[2*a+1-i]=-g[i];}
        g[a]=id%2;g[a+1]=1-g[a];traverse();
        if(thirteen && accepted)throw std::logic_error("unexpected closure");
        if(accepted) std::cout<<"id "<<id<<std::endl; else if(gap && !thirteen) std::cout<<"no closure "<<id<<" states "<<visited<<std::endl;
        return visited;
    }
};
int main(int argc,char** argv){
    if(argc!=4 && argc!=5) return 1;
    int a=std::stoi(argv[1]);
    if(a<10 || a>16) return 1;
    bool thirteen=argc==5 && std::string(argv[4])=="thirteen";
    if(thirteen && a!=12)return 1;
    std::uint64_t states=0;
    for(int id=std::stoi(argv[2]);id<std::stoi(argv[3]);++id)
        states+=Automaton(a,5).census(id,argc>4,thirteen);
    if(thirteen)std::cout<<"ternary states "<<states<<std::endl;
}
