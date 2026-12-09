#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

using Mask = uint32_t;
using Count = uint64_t;
constexpr int size = 23;
constexpr Mask full = (1U << size)-1;
Mask bit(int x) { return 1U << x; }
template<typename F> void each(Mask m, F f) {
    while (m) { int x=std::countr_zero(m); m &= m-1; f(x); }
}
struct Poset {
    std::array<Mask,size> before{}, after{};
    void add(int x, int y) {
        auto a=before[x]|bit(x), b=after[y]|bit(y);
        assert(!(a&b));
        each(a,[&](int i){after[i]|=b;});
        each(b,[&](int i){before[i]|=a;});
    }
};
struct Ideal {Mask set, available; Count prefix, suffix;};
std::vector<Ideal> lattice;
std::vector<int> at(1<<size);
struct Move { Count heavy; int first,second; };
Count choices(const Poset& p, Count cap, std::vector<Move>& moves){
    Mask start=0;
    for(int i=0;i<size;++i)if(!p.before[i])start|=bit(i);
    lattice.clear();lattice.push_back({0,start,1,0});at[0]=1;
    for(size_t i=0;i<lattice.size();++i){
        auto a=lattice[i];
        each(a.available,[&](int j){
            auto next=a.set|bit(j);
            if(!at[next]){
                Mask avail=a.available^bit(j);
                each(p.after[j],[&](int t){if(!(p.before[t]&~next)) avail|=bit(t);});
                lattice.push_back({next,avail,0,0});at[next]=lattice.size();
            }
            lattice[at[next]-1].prefix+=a.prefix;
        });
    }
    auto total=lattice.back().prefix;
    assert(lattice.back().set==full);
    std::array<std::array<Count,size>,size> weights{};
    lattice.back().suffix=1;
    for(size_t i=lattice.size();i-- > 0;){
        auto& a=lattice[i];
        each(a.available,[&](int j){
            auto next=a.set|bit(j);
            Count s=lattice[at[next]-1].suffix;
            a.suffix+=s;
            each(full&~(next|p.after[j]),[&](int t){weights[j][t]+=a.prefix*s;});
        });
    }
    assert(total==lattice.front().suffix);
    for(const auto& a:lattice)at[a.set]=0;
    for(int i=0;i<size;++i)each((bit(i)-1)&~(p.before[i]|p.after[i]),[&](int j){
        Count a=weights[i][j],b=weights[j][i];
        assert(a+b==total);
        if(std::max(a,b)<=cap)moves.push_back({std::max(a,b),a>=b?i:j,a>=b?j:i});
    });
    return total;
}
bool might_fit(const Poset& p,int budget,int look,Count expected){
    if(expected>(Count(1)<<budget))return false;
    if(!look || expected<=1)return true;
    std::vector<Move> moves;
    auto total=choices(p,Count(1)<<(budget-1),moves);
    assert(total==expected);
    if(look==1)return !moves.empty();
    std::sort(moves.begin(),moves.end(),[](auto a,auto b){return a.heavy<b.heavy;});
    for(auto [w,i,j]:moves){
        auto a=p;a.add(i,j);
        if(!might_fit(a,budget-1,look-1,w))continue;
        auto b=p;b.add(j,i);
        if(might_fit(b,budget-1,look-1,expected-w))return true;
    }
    return false;
}
int main(int argc,char** argv){
    if(argc!=4)return 2;
    int k=std::atoi(argv[1]),m=size-k,depth=std::atoi(argv[2]),limit=std::atoi(argv[3]);
    for(int id,h;std::cin>>id>>h && id<limit;){
        Poset p;for(int j=1;j<m;++j)p.add(j-1,j);
        Count e=1;
        for(int j=0;j<k;++j){int d;std::cin>>d;p.add(m+j,d-1);e*=d+j;}
        if(!might_fit(p,h,depth,e))std::cout<<id<<" "<<h<<" "<<e<<"\n";
    }
    return 0;
}
