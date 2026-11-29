// Integer integration of a bilinear cover over a piecewise constant density.
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using I=std::int64_t;
using Wide=__int128_t;
void check(bool ok,const char* note){ if(!ok) throw std::runtime_error(note); }
std::string digits(Wide x){
    if(x<0) return "-"+digits(-x);
    if(x<10) return std::to_string(static_cast<int>(x));
    return digits(x/10)+static_cast<char>('0'+x%10);
}
int main(int argc,char** argv){
    check(argc==6 || argc==8 || argc==10 || argc==11 || argc==12,"expected scores, marginal, M, N, D and optional shift and cover shape");
    std::ifstream scores(argv[1]), weights(argv[2]);
    const int M=std::stoi(argv[3]), N=std::stoi(argv[4]), D=std::stoi(argv[5]);
    const int nx=argc>=10?std::stoi(argv[8]):48, ny=argc>=10?std::stoi(argv[9]):32;
    const int triangle=argc>=11?std::stoi(argv[10]):0;
    check(triangle>=-1 && triangle<=1,"triangle orientation");
    check(!triangle || M/nx==N/ny,"triangle microgrid must refine coarse diagonals");
    check(nx>0 && ny>0 && nx%8==0 && ny%32==0,"bad cover shape");
    int rows=0,cols=0; weights>>rows>>cols;
    check(rows>0 && cols>0 && M%nx==0 && N%ny==0 && M%rows==0 && N%cols==0,"unaligned grid");
    const int shiftX=argc>=8?std::stoi(argv[6]):0, shiftY=argc>=8?std::stoi(argv[7]):0;
    check(-M<shiftX && shiftX<M && -N<shiftY && shiftY<N,"bad shift");
    const I dx=M/nx,dy=N/ny,den=30000*dx*dy;
    check(D>0 && den<(I(1)<<60)/(8*D),"grid too large");
    std::vector<I> P(rows*cols), C(nx*ny);
    for(I& v:P)check(bool(weights>>v) && v>=0 && v<=4194304,"bad weight");
    for(I& v:C)check(bool(scores>>v) && v>=0 && v<=30000,"bad score");
    std::vector<int> orient(nx*ny,triangle);
    if(argc==12){
        check(triangle!=0,"mixed cover needs triangles");
        std::ifstream masks(argv[11]);
        for(int& o:orient)check(bool(masks>>o) && (o==1 || o==-1),"invalid diagonal");
        int trailing;check(!(masks>>trailing),"extra diagonal");
    }
    I extra;check(!(scores>>extra) && !(weights>>extra),"extra input");
    for(int i=0;i<nx;++i)for(int j=0;j<ny;++j)
        for(int u=0;u<nx;++u)for(int v=0;v<ny;++v){
            I sum=C[ny*i+j]+C[ny*u+v]+C[ny*((2*nx+5*nx/8-i-u)%nx)+(2*ny+15*ny/32-j-v)%ny];
            check(sum>=30000,"cover violation");
            if(orient[ny*i+j]!=orient[ny*u+v]){
                auto middle=[&](int x,int y){
                    int a=(x+1)%nx,b=(y+1)%ny;
                    return orient[ny*x+y]>0?C[ny*x+y]+C[ny*a+b]:C[ny*a+y]+C[ny*x+b];
                };
                I vertex=C[ny*((2*nx+5*nx/8-i-u-1)%nx)+(2*ny+15*ny/32-j-v-1)%ny];
                check(middle(i,j)+middle(u,v)+2*vertex>=60000,"mixed midpoint violation");
            }
        }
    auto line=[&](int x){
        int i=(x%M)/dx,r=x%dx;
        std::vector<I> out(N+1);
        for(int j=0;j<ny;++j){
            int next=(j+1)%ny;
            I a=(dx-r)*C[ny*i+j]+r*C[ny*((i+1)%nx)+j];
            I b=(dx-r)*C[ny*i+next]+r*C[ny*((i+1)%nx)+next];
            for(int t=0;t<dy;++t){
                if(!triangle){out[j*dy+t]=(dy-t)*a+t*b;continue;}
                I x=r*dy,y=t*dx,size=dx*dy;
                I common=orient[ny*i+j]>0?std::min(x,y):std::max(I(0),x+y-size);
                out[j*dy+t]=(size-x-y+common)*C[ny*i+j]+(x-common)*C[ny*((i+1)%nx)+j]
                      +(y-common)*C[ny*i+next]+common*C[ny*((i+1)%nx)+next];
            }
        }
        out[N]=out[0];return out;
    };
    std::vector<Wide> upper(D+1),lower(D+1),moment(D+1);
    auto first=line(0);
    for(int x=0;x<M;++x){
        auto second=line(x+1);
        for(int y=0;y<N;++y){
            I mass=P[(((x+shiftX+M)%M)/(M/rows))*cols+((y+shiftY+N)%N)/(N/cols)];
            if(!mass) continue;
            auto section=[&](std::initializer_list<I> vertices){
                I sum=0,scale=den*vertices.size();
                for(I v:vertices){
                    I val=v*D,bin=val/den,rem=val%den;
                    upper[bin]+=Wide(mass)*(den-rem);
                    if(rem) upper[bin+1]+=Wide(mass)*rem;
                    sum+=val;
                }
                I label=(sum+scale/2)/scale;
                lower[label]+=mass; moment[label]+=Wide(mass)*sum;
            };
            I v00=first[y],v01=first[y+1],v10=second[y],v11=second[y+1];
            if(!triangle)section({v00,v01,v10,v11});
            else if(orient[ny*(x/dx)+y/dy]>0){section({v00,v01,v11});section({v00,v10,v11});}
            else {section({v00,v01,v10});section({v01,v10,v11});}
        }
        first.swap(second);
    }
    std::cout<<(triangle?3*den/4:den)<<" "<<D<<"\n";
    for(int i=0;i<=D;++i) std::cout<<digits(upper[i])<<" "<<digits(lower[i])<<" "<<digits(moment[i])<<"\n";
}
