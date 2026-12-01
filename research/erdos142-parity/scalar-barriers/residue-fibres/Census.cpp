#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <tuple>
#include <vector>

using Mask = std::uint32_t;
using Entry = std::pair<std::uint64_t, Mask>;

Mask reverseSites(Mask x, int length) {
    Mask y = 0;
    for (int j = 0; j < length; ++j) {
        y = 2*y + (x & 1);
        x >>= 1;
    }
    return y;
}

int tailCoefficient(Mask x, Mask y, int depth) {
    int count = 0;
    for (int h = 0; 2*h <= depth; ++h) {
        if ((y >> h) & 1)
            for (int i = 0; i <= depth-2*h; ++i)
                count += ((x >> i) & (x >> (depth-2*h-i)) & 1);
    }
    return count;
}

int rankOnHost(Mask available, int L) {
    std::vector<Mask> obstructions;
    for (int step=1; 2*step<=L; ++step) {
        Mask starts=available & (available>>step) & (available>>(2*step));
        while (starts) {
            Mask bit=starts & -starts;
            obstructions.push_back(bit | (bit<<step) | (bit<<(2*step)));
            starts ^= bit;
        }
    }
    int best=0;
    for (Mask sub=available; sub; sub=(sub-1)&available) {
        int n=__builtin_popcount(sub);
        if (n>best && std::none_of(obstructions.begin(),obstructions.end(),
                [sub](Mask edge){return (sub&edge)==edge;})) best=n;
    }
    return best;
}

void census(int L, int modulus) {
    std::vector<Entry> rows;
    for (Mask x = (1u << L) + 1; x < (1u << (L+1)); x += 2) {
        if (x > reverseSites(x,L+1)) continue;
        std::uint64_t key = 0;
        for (int k = 1; k < L; ++k)
            key = modulus*key + __builtin_popcount(x & (x >> k))%modulus;
        rows.emplace_back(key,x);
    }
    std::sort(rows.begin(),rows.end());
    unsigned long collisions[3] = {};
    for (size_t i = 0; i < rows.size();) {
        size_t end = i+1;
        while (end < rows.size() && rows[end].first == rows[i].first) ++end;
        for (size_t a = i; a < end; ++a) for (size_t b = a+1; b < end; ++b) {
            Mask x=rows[a].second, u=rows[b].second;
            Mask y=reverseSites(x,L+1), v=reverseSites(u,L+1);
            bool same = true;
            for (int j = 1; j < L/2 && same; ++j) {
                int delta = tailCoefficient(x,y,j)+tailCoefficient(y,x,j)
                          - tailCoefficient(u,v,j)-tailCoefficient(v,u,j);
                same = delta%modulus == 0;
            }
            if (!same) continue;
            int gap = std::abs(__builtin_popcount(x)-__builtin_popcount(u));
            if (gap>2 || gap==0) std::abort();
            ++collisions[gap];
                std::cout << "witness " << L << " " << gap << " " << x << " " << u << " ranks " << rankOnHost(x,L) << " " << rankOnHost(u,L) << "\n";
        }
        i=end;
    }
    std::cout << L << " " << rows.size() << " " << collisions[1] << " " << collisions[2] << std::endl;
}
int main(int argc,char** argv) {
    if (argc!=3) return 1;
    int limit=std::atoi(argv[1]);
    int modulus=std::atoi(argv[2]);
    if(limit<2 || limit>25 || (modulus!=3 && modulus!=5)) return 1;
    for(int l=2;l<=limit;++l) census(l,modulus);
}
