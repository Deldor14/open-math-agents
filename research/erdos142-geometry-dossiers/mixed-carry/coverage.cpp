// Exact convolution on Z/96 x (Z/32)^3. Coefficients never exceed the core size.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>
using u32=uint32_t;
constexpr u32 p=998244353;
constexpr int n=32,w=96,line=n*n*n;
u32 mul(u32 a,u32 b){return uint64_t(a)*b%p;}
u32 power(u32 a,u32 k){u32 v=1;while(k){if(k&1)v=mul(v,a);a=mul(a,a);k>>=1;}return v;}
void require(bool a,const char* msg){if(!a)throw std::runtime_error(msg);}
void axis(std::vector<u32>& a,int length,int stride,bool inv){
    std::vector<int> perm(length);std::vector<u32> roots(length);
    for(int i=1;i<length;++i)perm[i]=(perm[i>>1]>>1)+(i&1)*(length>>1);
    for(int h=1;h<length;h*=2){
        u32 omega=power(3,(p-1)/(2*h));if(inv)omega=power(omega,p-2);
        roots[h]=1;for(int j=1;j<h;++j)roots[h+j]=mul(roots[h+j-1],omega);
    }
    std::array<u32,256> row{};
    for(int base=0;base<int(a.size());base+=length*stride)for(int off=0;off<stride;++off){
        u32* start=a.data()+base+off;
        for(int i=0;i<length;++i)row[perm[i]]=start[i*stride];
        for(int h=1;h<length;h*=2)for(int i=0;i<length;i+=2*h)for(int j=0;j<h;++j){
            u32 l=row[i+j],r=mul(row[i+j+h],roots[h+j]);
            row[i+j]=l+r>=p?l+r-p:l+r;
            row[i+j+h]=l>=r?l-r:l+p-r;
        }
        for(int i=0;i<length;++i)start[i*stride]=row[i];
    }
}
void transform(std::vector<u32>& v,bool inv){
    for(int s:{1,n,n*n})axis(v,n,s,inv);
    axis(v,256,line,inv);
    if(inv){u32 f=power(v.size(),p-2);for(auto& x:v)x=mul(x,f);}
}
int id(int i,int j,int k,int t){return ((i*n+j)*n+k)*n+t;}
int main(int argc,char**argv){
    require(argc==2,"pass core-32.bin");std::ifstream file(argv[1],std::ios::binary);
    std::vector<unsigned char> mask(w*line);file.read(reinterpret_cast<char*>(mask.data()),mask.size());
    require(file.gcount()==int(mask.size())&&file.peek()==EOF,"incorrect mask size");
    std::vector<u32> a(256*line),b(256*line);
    u32 mass=0;
    for(int i=0;i<w;++i)for(int j=0;j<n;++j)for(int k=0;k<n;++k)for(int t=0;t<n;++t){
        auto val=mask[id(i,j,k,t)];require(val<=1,"nonbinary mask");if(!val)continue;
        ++mass;++a[id(2*i%w,2*j%n,2*k%n,2*t%n)];
        ++b[id((w-i)%w,(n-j)%n,(n-k)%n,(n-t)%n)];
    }
    require(mass==118982,"incorrect core");
    transform(a,false);transform(b,false);
    for(size_t i=0;i<a.size();++i)a[i]=mul(a[i],b[i]);
    transform(a,true);
    u32 least=mass,greatest=0;uint64_t total=0;int leastIndex=0;
    for(int i=0;i<w*line;++i){
        u32 val=a[i]+a[i+w*line];require(val<=mass,"coefficient exceeds count bound");
        if(val<least){least=val;leastIndex=i;}
        greatest=std::max(greatest,val);total+=val;
    }
    require(total==uint64_t(mass)*mass,"total representation count disagrees");
    require(least==297 && greatest==15314,"extreme count differs from diagnostic");
    int i=leastIndex;
    std::cout<<"occupied "<<mass<<" of "<<w*line<<"; min "<<least<<" max "<<greatest
             <<"; first minimizer "<<i/line<<" "<<i/(n*n)%n<<" "<<i/n%n<<" "<<i%n
             <<"; sum "<<total<<"\n";
}
