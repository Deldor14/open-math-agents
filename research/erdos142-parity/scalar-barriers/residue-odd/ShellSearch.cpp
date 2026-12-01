#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

// Search pairs of reflected difference polynomials, never pairs of arbitrary hosts.
class Search {
    int m,a,b,minimum;
    std::vector<int> f,g,p;
    std::uint64_t nodes=0,leaves=0,hits=0,wraps=0;
    int deepest=0;

    static bool bit(int x) { return x==0 || x==1; }

    static int options(int j,int half,const std::vector<int>& v,std::array<int,3>& vals) {
        if(j==0) { vals[0]=1; return 1; }
        if(j<half) { vals={-1,0,1}; return 3; }
        if(j==half) { vals={0,1,0}; return 2; }
        vals[0]=j<int(v.size()) ? v[j] : 0;
        return 1;
    }

    static void setPair(int j,int half,int x,std::vector<int>& v) {
        if(j>half) return;
        v[j]=x;
        v[2*half+1-j]=(j==half ? 1-x : -x);
    }

    int product(int j) const {
        int s=0;
        for(int i=std::max(0,j-int(g.size())+1); i<=std::min(j,int(f.size())-1); ++i)
            s+=f[i]*g[j-i];
        return s;
    }

    void finish(int divisor) {
        ++leaves;
        int L=2*m+1;
        divisor=std::gcd(divisor,product(m+1)-p[m]-p[m+1]+1);
        if(divisor<minimum) return;
        // Independent, direct distance check guards the central and reversal identities.
        std::vector<int> u=p;
        for(int j=0;j<int(f.size());++j) u[a+j]-=f[j];
        int actual=0;
        for(int k=1;k<=L;++k) {
            int diff=0;
            for(int j=0;j+k<=L;++j) diff+=p[j]*p[j+k]-u[j]*u[j+k];
            actual=std::gcd(actual,diff);
        }
        if(actual!=divisor) throw std::logic_error("distance gcd mismatch");
        ++hits;
        std::cout<<"hit L="<<L<<" gcd="<<actual<<" a="<<a<<" b="<<b<<" P=";
        for(int i=0;i<=L;++i) if(p[i]) std::cout<<i<<',';
        std::cout<<" U=";
        for(int i=0;i<=L;++i) if(u[i]) std::cout<<i<<',';
        std::cout<<'\n';
    }

    void visit(int j,int divisor) {
        ++nodes;
        deepest=std::max(deepest,j);
        if(j>m) { finish(divisor); return; }
        std::array<int,3> xs{},ys{};
        int nx=options(j,b,f,xs), ny=options(j,a,g,ys);
        for(int i=0;i<nx;++i) for(int h=0;h<ny;++h) {
            setPair(j,b,xs[i],f);
            setPair(j,a,ys[h],g);
            int F=j>=a ? f[j-a] : 0;
            int G=j>=b ? g[j-b] : 0;
            int v=product(j);
            for(int low=(j==0 ? 1 : 0);low<=1;++low) {
                int high=low-F-G+(j==m);
                if(!bit(high) || !bit(low-F) || !bit(low-G)) continue;
                int next=std::gcd(divisor,v-low-(j ? p[j-1] : 0));
                if(next!=0 && next<minimum) continue;
                if(divisor==0 && next!=0) ++wraps;
                p[j]=low; p[2*m+1-j]=high;
                visit(j+1,next);
            }
        }
    }

public:
    Search(int half,int first,int threshold):m(half),a(first),b(m-a),minimum(threshold),
        f(2*b+2),g(2*a+2),p(2*m+2) {}
    void run() {
        visit(0,0);
        std::cout<<2*m+1<<' '<<a<<' '<<b<<' '<<nodes<<' '<<leaves<<' '<<hits<<' '<<deepest<<' '<<wraps<<std::endl;
    }
};

int main(int argc,char** argv) {
    if(argc!=4 && argc!=5) return 1;
    int L=std::atoi(argv[1]), last=std::atoi(argv[2]), minimum=std::atoi(argv[3]);
    if(L<7 || !(L%2) || last<L || minimum<3) return 1;
    for(;L<=last;L+=2) for(int a=1;2*a<L/2;++a) {
        if(argc==5 && a!=std::atoi(argv[4])) continue;
        Search(L/2,a,minimum).run();
    }
}
