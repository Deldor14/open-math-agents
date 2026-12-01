#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <queue>
#include <stdexcept>
#include <unordered_set>
#include <vector>

// Relax reversal and the closing constraints. Only *exact* prefixes can precede
// the first nonzero multiple of the modulus. The result is a necessary bound.
int main(int argc,char** argv) {
    if(argc!=4) return 1;
    int a=std::atoi(argv[1]),w=std::atoi(argv[2]),c=std::atoi(argv[3]);
    if(a<1 || a>16 || w<1 || w>a || (c!=0 && c!=1)) return 1;
    std::vector<int> g(2*a+2);
    for(int i=0;i<w;++i) {g[i]=1;g[2*a+1-i]=-1;}
    g[a]=c;g[a+1]=1-c;
    using Word=std::uint64_t;
    Word trim=1;
    for(int i=0;i<2*a;++i) trim*=3;
    Word initial=(3*trim-1)/2+1;
    std::queue<Word> todo;
    std::unordered_set<Word> seen;
    auto enqueue=[&](Word h,int p) {
        Word k=2*h+p;
        if(seen.insert(k).second) todo.push(k);
    };
    enqueue(initial,1);
    int peak=0;
    while(!todo.empty()) {
        Word state=todo.front();todo.pop();
        Word hist=state/2, cursor=hist;
        int previous=state%2;
        int tail=0,F=0;
        for(int i=1;i<=2*a+1;++i) {
            int v=static_cast<int>(cursor%3)-1;
            tail+=g[i]*v;
            if(i==a) F=v;
            cursor/=3;
        }
        for(int x=-1;x<=1;++x) for(int p=0;p<=1;++p) {
            if(p-F<0 || p-F>1) continue;
            int error=x+tail-p-previous;
            peak=std::max(peak,std::abs(error));
            if(!error) enqueue((hist%trim)*3+(x+1),p);
        }
    }
    std::cout<<a<<' '<<w<<' '<<c<<' '<<seen.size()<<' '<<peak<<std::endl;
}
