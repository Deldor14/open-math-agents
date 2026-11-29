// Exact branch search in the relaxation with arbitrary real aligned-row levels.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <unordered_set>
#include <vector>
using Mask=uint64_t;
struct Edge {int x,z,y;};
struct Arc {int v,delta,witness;};
struct Model {
    int n,minScore;std::vector<Edge> edges;
    std::unordered_set<Mask> cached;
    unsigned long long visited=0,conflicts=0;
    bool possible(Mask occ,Mask aligned){
        ++visited;
        if(__builtin_popcountll(occ)+__builtin_popcountll(aligned)<minScore)return false;
        Mask state=occ|(aligned<<n);
        if(!cached.insert(state).second)return false;
        std::vector<std::vector<Arc>> graph(n);
        auto add=[&](int u,int v,int d,int w){
            if(u==v || !(aligned>>u&1) || !(aligned>>v&1) || !(occ>>w&1))return;
            graph[u].push_back({v,d,w});graph[v].push_back({u,-d,w});
        };
        for(auto [x,z,y]:edges){add(x,z,0,y);add(x,y,1,z);add(z,y,1,x);}
        std::vector<int> level(n,-999),parent(n,-1),reason(n,-1),depth(n);
        Mask A=0,O=0;
        auto bit=[](int a){return Mask(1)<<a;};
        for(int s=0;s<n && !A;++s)if(level[s]==-999){
            std::vector<int> q={s};level[s]=0;
            for(size_t i=0;i<q.size() && !A;++i)for(auto e:graph[q[i]]){
                int u=q[i],v=e.v;
                if(level[v]==-999){
                    level[v]=level[u]+e.delta;parent[v]=u;reason[v]=e.witness;depth[v]=depth[u]+1;q.push_back(v);
                }else if(level[v]!=level[u]+e.delta){
                    A=bit(u)|bit(v);O=bit(e.witness);
                    while(u!=v){
                        if(depth[u]<depth[v])std::swap(u,v);
                        O|=bit(reason[u]);u=parent[u];A|=bit(u);
                    }
                    break;
                }
            }
        }
        if(!A)return true;
        ++conflicts;
        for(Mask m=A;m;m&=m-1){
            Mask b=m&(-m);
            if(possible(occ,aligned&~b))return true;
        }
        // If a witness is also an aligned cycle vertex, deleting that row
        // is already among the descendants of its unalignment branch.
        for(Mask m=O&~A;m;m&=m-1){
            Mask b=m&(-m);
            if(possible(occ&~b,aligned&~b))return true;
        }
        return false;
    }
};
int main(int argc,char**argv){
    if(argc!=3)return 2;Model m{};m.n=std::atoi(argv[1]);m.minScore=std::atoi(argv[2]);
    if(m.n<2||m.n>31||m.minScore<=0||m.minScore>2*m.n)return 2;
    for(int x=0;x<m.n;x++)for(int z=x;z<m.n;z++){
        int s=x+z+m.n;if(s%2==0&&s/2<m.n)m.edges.push_back({x,z,s/2});
    }
    Mask full=(Mask(1)<<m.n)-1;
    bool ok=m.possible(full,full);
    std::cout<<m.n<<" rows, score "<<m.minScore<<" feasible "<<ok<<" visits "<<m.visited<<" conflicts "<<m.conflicts<<"\n";
    return ok?1:0;
}
