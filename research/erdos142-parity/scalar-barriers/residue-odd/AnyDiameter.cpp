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
    bool accepted=false;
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
                    if(final>=threshold && allowed(final)) return final;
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
        add({initial,1,0,1,1});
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
    void generate(int i) {
        if(accepted) return;
        if(i==a) {
            for(int c=0;c<=1 && !accepted;++c) {
                g[a]=c;g[a+1]=1-c;traverse();
            }
        } else for(int x=-1;x<=1;++x) {
            g[i]=x; g[2*a+1-i]=-x;generate(i+1);
        }
    }
public:
    Automaton(int k,int t):a(k),threshold(t),g(2*a+2) {
        for(int i=0;i<2*a;++i) trim*=3;
        initial=(3*trim-1)/2+1;
        g.front()=1;g.back()=-1;
    }
    void templateRun(int width,int mid,size_t bound) {
        fixed=threshold;cap=bound;
        for(int i=0;i<a;++i) {
            g[i]=(i<width);g[2*a+1-i]=-g[i];
        }
        g[a]=mid;g[a+1]=1-mid;traverse();
        if(!accepted) std::cout<<(capped?"cap ":"empty-template ")<<a<<' '<<fixed<<' '<<width<<' '<<mid<<' '<<visited<<std::endl;
    }
    void run() {
        generate(1);
        if(!accepted) std::cout<<"empty "<<a<<' '<<threshold<<' '<<visited<<' '<<stepCount<<std::endl;
    }
};
int main(int argc,char** argv) {
    if(argc==6) {
        int a=std::atoi(argv[1]), modulus=std::atoi(argv[2]), width=std::atoi(argv[3]), mid=std::atoi(argv[4]);
        if(a<1 || a>16 || modulus<3 || width<1 || width>a || (mid!=0 && mid!=1)) return 1;
        Automaton(a,modulus).templateRun(width,mid,std::stoul(argv[5]));
        return 0;
    }
    if(argc!=4) return 1;
    int first=std::atoi(argv[1]),last=std::atoi(argv[2]),threshold=std::atoi(argv[3]);
    if(first<1||last>12||last<first||threshold<3) return 1;
    for(int a=first;a<=last;++a) Automaton(a,threshold).run();
}
