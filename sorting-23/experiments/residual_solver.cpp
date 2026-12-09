#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <unordered_map>
#include <utility>
#include <vector>

using Mask = std::uint32_t;
using Count = std::uint32_t;
constexpr int limit = 23;
Mask bit(int i) { return Mask(1) << i; }
template<typename Fn> void each(Mask set, Fn f) {
    while (set) {
        f(std::countr_zero(set));
        set &= set - 1;
    }
}
struct Order {
    int n = 0;
    std::array<Mask, limit> pred{}, succ{};
    Mask full() const { return bit(n)-1; }
    Mask incomparable(int x) const { return full() & ~(pred[x] | succ[x] | bit(x)); }
    void compare(int x, int y) {
        const Mask lo = pred[x] | bit(x), hi = succ[y] | bit(y);
        if (lo & hi) throw std::logic_error("cycle");
        each(lo, [&](int i){ succ[i] |= hi; });
        each(hi, [&](int i){ pred[i] |= lo; });
    }
};
struct Key {
    std::array<Mask,limit> pred{};
    int n = 0;
    bool operator==(const Key&) const = default;
};
struct Hash {
    size_t operator()(const Key& k) const {
        std::uint64_t h = k.n + 1;
        for(int i = 0; i < k.n; ++i)
            h = (h ^ k.pred[i])*0x9e3779b185ebca87ULL;
        return h ^ (h>>31);
    }
};
Order relabel(const Order& p, Mask keep, Key& key) {
    // Delete fixed positions; then use an isomorphism-invariant primary
    // ordering for the remainder. Ties may miss cache hits, never add false hits.
    std::array<std::pair<int,int>,limit> sort_keys;
    std::array<int,limit> idx;
    int n = 0;
    each(keep, [&](int i) {
        Mask down=p.pred[i]&keep, up=p.succ[i]&keep;
        int ranks=0;
        each(down,[&](int j){ranks+=std::popcount(p.pred[j]&keep);});
        int t=(std::popcount(down)*32+23-std::popcount(up))*512+ranks;
        sort_keys[n++]={t,i};
    });
    std::sort(sort_keys.begin(),sort_keys.begin()+n);
    for(int i=0;i<n;++i)idx[sort_keys[i].second]=i;
    Order out; out.n=n; key.n=n;
    for(int i=0;i<n;++i){
        each(p.pred[sort_keys[i].second]&keep,[&](int j){
            out.pred[i]|=bit(idx[j]);out.succ[idx[j]]|=bit(i);
        });
        key.pred[i]=out.pred[i];
    }
    return out;
}
struct Option{Count heavy; int x,y;};
struct Ideal{Mask set, avail; Count down,up;};
std::vector<Ideal> ideals;
std::vector<int> index_of(bit(limit));
Count extensions(const Order& p,int r,std::vector<Option>& options) {
    auto& v=ideals;
    v.clear(); Mask start=0;
    for(int i=0;i<p.n;++i) if(!p.pred[i])start |= bit(i);
    v.push_back({0,start,1,0});
    index_of[0]=1;
    for(size_t i=0;i<v.size();++i){
        auto node=v[i];
        each(node.avail,[&](int j){
            auto next=node.set|bit(j);
            int& loc=index_of[next];
            if(!loc){
                Mask avail=node.avail ^ bit(j);
                each(p.succ[j],[&](int t){if(!(p.pred[t]&~next))avail|=bit(t);});
                v.push_back({next,avail,0,0});
                loc=static_cast<int>(v.size());
            }
            v[loc-1].down+=node.down;
        });
    }
    if (v.back().set!=p.full())throw std::logic_error("terminal ideal");
    Count total=v.back().down, half=Count(1)<<(r-1);
    if(total<=2*half){
        std::array<std::array<Count,limit>,limit> sides{};
        v.back().up=1;
        for(size_t t=v.size(); t-- > 0;){
            auto &node=v[t];
            each(node.avail,[&](int i){
                Mask next=node.set|bit(i);
                Count tail=v[index_of[next]-1].up;
                node.up+=tail;
                Count paths=node.down*tail;
                each(p.incomparable(i)&~next,[&](int j){sides[i][j]+=paths;});
            });
        }
        if(v.front().up!=total)throw std::logic_error("count mismatch");
        for(int i=0;i<p.n;++i)each(p.incomparable(i)&(bit(i)-1),[&](int j){
            Count a=sides[i][j],b=sides[j][i];
            if(a+b!=total)throw std::logic_error("split mismatch");
            if(std::max(a,b)<=half)options.push_back({std::max(a,b),a<b?j:i,a<b?i:j});
        });
    }
    for(auto &node:v)index_of[node.set]=0;
    return total;
}
struct Bounds{int lower=1,upper=100;};
std::unordered_map<Key,Bounds,Hash> table;
bool can_sort(const Order& raw,int r,Count expected=0) {
    if(expected && expected>(Count(1)<<r))return false;
    if(expected==1)return true;
    Mask active=0;
    for(int i=0;i<raw.n;++i)if(raw.incomparable(i))active|=bit(i);
    if(!active)return true;
    if(r==0)return false;
    Key key;auto p=relabel(raw,active,key);
    auto hit=table.find(key);
    if(hit!=table.end()){
        if(r<hit->second.lower)return false;
        if(r>=hit->second.upper)return true;
    }
    // Disconnected incomparability components are in fixed relative order.
    // Each comparison affects only one of them, so their depths add.
    std::vector<Mask> pieces;
    Mask rest=p.full();
    while(rest){
        Mask part=0, todo=rest&-rest;
        while(todo){
            int v=std::countr_zero(todo);
            part|=bit(v);
            todo=(todo|p.incomparable(v)) & ~part;
        }
        pieces.push_back(part);rest &= ~part;
    }
    auto test=[&](){
        if(pieces.size()>1){
            int budget=r;
            for(size_t i=0;i<pieces.size();++i){
                Key subkey;auto sub=relabel(p,pieces[i],subkey);
                if(i+1==pieces.size())return can_sort(sub,budget);
                int depth=1;
                while(depth<=budget && !can_sort(sub,depth))++depth;
                if(depth>budget)return false;
                budget-=depth;
            }
        }
        std::vector<Option> choices;
        Count total=extensions(p,r,choices);
        if(expected && total!=expected)throw std::logic_error("unexpected extension count");
        if(total>(Count(1)<<r))return false;
        if(total<=2 || r>=int(total)-1)return true;
        std::sort(choices.begin(),choices.end(),[](auto a,auto b){return a.heavy<b.heavy;});
        for(auto [heavy,x,y]:choices){
            auto a=p;a.compare(x,y);
            if(!can_sort(a,r-1,heavy))continue;
            auto b=p;b.compare(y,x);
            if(can_sort(b,r-1,total-heavy))return true;
        }
        return false;
    };
    bool result=test();
    auto& bounds=table[key];
    if(result)bounds.upper=std::min(bounds.upper,r);
    else bounds.lower=std::max(bounds.lower,r+1);
    return result;
}
int main(){
    std::ios::sync_with_stdio(false);
    int id,r,n;Count expected;
    while(std::cin>>id>>r>>n>>expected){
        if(n<1 || n>limit || r<0 || r>20 || expected>1000000)return 2;
        Order p;p.n=n;
        for(int i=0;i<n;++i){Mask row;std::cin>>row;each(row,[&](int j){p.compare(j,i);});}
        bool yes=can_sort(p,r,expected);
        std::cout<<id<<" "<<int(yes)<<"\n";
    }
    std::cerr<<"memoized residual orders: "<<table.size()<<"\n";
    return 0;
}
