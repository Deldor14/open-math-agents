// Exact cyclic convolution of the occupied lower coarse boxes, with an explicit no-wrap bound.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <vector>
constexpr int p=998244353,depth=256;
int mul(int a,int b){return int(std::int64_t(a)*b%p);}
int power(int a,int k){int v=1;for(;k;k/=2,a=mul(a,a))if(k&1)v=mul(v,a);return v;}
struct Plan{
    int n;std::vector<int> rev,roots;
    Plan(int n,bool inverse):n(n),rev(n),roots(n){
        for(int i=1;i<n;++i)rev[i]=rev[i/2]/2+(i%2)*(n/2);
        for(int len=2;len<=n;len*=2){
            int w=power(3,(p-1)/len);if(inverse)w=power(w,p-2);
            roots[len/2]=1;for(int j=1;j<len/2;++j)roots[len/2+j]=mul(roots[len/2+j-1],w);
        }
    }
    void operator()(int* a) const{
        for(int i=0;i<n;++i)if(rev[i]>i)std::swap(a[i],a[rev[i]]);
        for(int half=1;half<n;half*=2)for(int start=0;start<n;start+=2*half){
            for(int j=0;j<half;++j){
                int x=a[start+j],y=mul(a[start+half+j],roots[half+j]);
                int s=x+y,d=x-y;a[start+j]=s<p?s:s-p;a[start+half+j]=d<0?d+p:d;
            }
        }
    }
};
void transform(std::vector<int>& a,int n,bool inv){
    Plan ps(n,inv),pz(depth,inv);
    for(size_t j=0;j<a.size();j+=n)ps(a.data()+j);
    std::vector<int> buf(std::max(n,depth));
    for(int z=0;z<depth;++z)for(int x=0;x<n;++x){
        for(int y=0;y<n;++y)buf[y]=a[(z*n+y)*n+x];
        ps(buf.data());
        for(int y=0;y<n;++y)a[(z*n+y)*n+x]=buf[y];
    }
    for(int y=0;y<n*n;++y){
        for(int z=0;z<depth;++z)buf[z]=a[z*n*n+y];
        pz(buf.data());
        for(int z=0;z<depth;++z)a[z*n*n+y]=buf[z];
    }
}
int main(int argc,char**argv){
    if(argc!=2)throw std::runtime_error("expected angular resolution");
    int n=std::atoi(argv[1]);
    if(n<2||n>512||(n&(n-1)))throw std::runtime_error("invalid resolution");
    std::vector<unsigned char> low(128*n*n);
    std::cin.read(reinterpret_cast<char*>(low.data()),low.size());
    if(std::cin.gcount()!=int(low.size())||std::cin.peek()!=EOF||*std::max_element(low.begin(),low.end())>1)
        throw std::runtime_error("invalid input");
    std::vector<int> a(depth*n*n);
    std::copy(low.begin(),low.end(),a.begin());
    int population=int(std::count(low.begin(),low.end(),1));
    transform(a,n,false);for(int& x:a)x=mul(x,x);transform(a,n,true);
    int normalize=power(int(a.size()),p-2);
    for(int& x:a){
        x=mul(x,normalize);
        if(x>population)throw std::runtime_error("coefficient exceeds population");
    }
    std::vector<unsigned char> out(64*n*n,1);
    for(int i=0;i<64;++i)for(int s=0;s<n;++s)for(int t=0;t<n;++t){
        // The target 2 b_z - 1 meets raw sum planes 2i-1, 2i, 2i+1.
        bool ok=true;
        for(int dz=-1;dz<=1&&ok;++dz)for(int ds=0;ds<2&&ok;++ds)for(int dt=0;dt<2;++dt){
            int z=(2*i+dz+depth)%depth,y=(s-ds+n)%n,x=(t-dt+n)%n;
            if(a[(z*n+y)*n+x]){ok=false;break;}
        }
        out[(i*n+s)*n+t]=ok;
    }
    std::cout.write(reinterpret_cast<const char*>(out.data()),out.size());
}
