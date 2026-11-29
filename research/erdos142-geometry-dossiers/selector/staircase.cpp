// Cover every monotone staircase majorant by integer interval branching.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <vector>
using I=std::int64_t; using Wide=__int128; using V=std::vector<I>;
I q,m,num,den;std::int64_t nodes=0, leaves=0;
bool bound(const V &h){
    V v(q,100000),w(q);const I target=q*m;
    for(int iter=0;iter<10;++iter){
        I sum=0;for(I x:v)sum+=x; I weighted=0,peak=0;bool fine=true;
        for(I i=0;i<q;++i){
            w[i]=weighted+h[i]*sum;sum-=v[i];weighted+=h[i]*v[i];peak=std::max(peak,w[i]);
            fine &= Wide(9)*den*den*w[i]<=Wide(16)*num*num*target*v[i];
        }
        if(fine)return true;
        for(I i=0;i<q;++i)v[i]=std::max<I>(1,w[i]*100000/peak);
    }
    return false;
}
void visit(V lo,V hi){
    ++nodes;
    for(I i=1;i<q;++i)lo[i]=std::max(lo[i],lo[i-1]);
    for(I i=0;i<q;++i)for(I j=i;i+j+3<=q;++j){
        I k=q-3-i-j;if(k<j)break;
        const I budget=2*m+3;
        if(lo[i]+lo[j]+lo[k]>budget)return;
        for(I a:{i,j,k}){int count=(i==a)+(j==a)+(k==a);I slack=budget-lo[i]-lo[j]-lo[k];hi[a]=std::min(hi[a],lo[a]+slack/count);}
    }
    for(I i=q-1;i>0;--i)hi[i-1]=std::min(hi[i-1],hi[i]);
    I best=-1,index=0;
    for(I i=0;i<q;++i){if(lo[i]>hi[i])return; I width=hi[i]-lo[i];if(width>best){best=width;index=i;}}
    if(bound(hi)){++leaves;return;}
    if(!best){for(I a:hi)std::cerr<<a<<' ';std::cerr<<'\n';throw std::runtime_error("unresolved grid profile");}
    // Split a middle index of the longest equal-range plateau, to propagate the bound.
    I last=index;while(last+1<q && lo[last+1]==lo[index] && hi[last+1]==hi[index])++last;
    index=(index+last)/2;I mid=(lo[index]+hi[index])/2;V old=hi;hi[index]=mid;visit(lo,hi);lo[index]=mid+1;visit(lo,old);
}
int main(int argc,char**argv){if(argc!=5)return 2;q=std::atoi(argv[1]);m=std::atoi(argv[2]);num=std::atoi(argv[3]);den=std::atoi(argv[4]);if(q<=0||q>512||m<=0||m>4096||num<=0||den<=0||den>100000)return 2; visit(V(q,0),V(q,m));std::cout<<q<<' '<<m<<" radius <= "<<num<<'/'<<den<<" visited "<<nodes<<" certified "<<leaves<<'\n';}
