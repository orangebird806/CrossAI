#define main standalone_jobs
#include "residual_solver.cpp"
#undef main
#include <cmath>
#include <chrono>
#include <string>
#include <unordered_set>

// Natural input labels form a linear extension. Compute old extension counts
// by adding the labels one at a time to the ideal lattice, not by bitset tests.
Count old_count(const Order& p){
    struct Node{Mask set,maximum;Count paths;};
    static std::vector<Node> nodes;
    nodes.clear();nodes.push_back({0,0,1});index_of[0]=0;
    for(int i=0;i<p.n;++i){
        auto end=nodes.size();
        for(size_t j=0;j<end;++j){
            auto [set,maximum,paths]=nodes[j];
            if(p.pred[i]&~set)continue;
            set|=bit(i);
            maximum &= ~p.pred[i];
            each(maximum,[&](int t){paths+=nodes[index_of[set^bit(t)]].paths;});
            index_of[set]=nodes.size();
            nodes.push_back({set,maximum|bit(i),paths});
        }
    }
    Count ans=nodes.back().paths;
    for(const auto& node:nodes)index_of[node.set]=0;
    return ans;
}

int main(int argc,char**argv){
    if(argc!=3)return 2;
    int n=std::stoi(argv[1]),h=std::stoi(argv[2]);
    if(n>21 || n<1 || h<8 || h>18)return 2;
    int multiplier=(n+1)*(n+2);
    Order chain;chain.n=n;
    for(int i=1;i<n;++i)chain.compare(i-1,i);
    std::vector<Order> stack{chain};
    std::unordered_set<Key,Hash> seen;
    std::vector<int> density((1<<h)/multiplier+1);
    Count record=0; uint64_t accepted=0;
    auto tic=std::chrono::steady_clock::now();
    while(!stack.empty()){
        auto raw=stack.back();stack.pop_back();
        Key key;auto p=relabel(raw,raw.full(),key);
        if(!seen.insert(key).second)continue;
        auto e=old_count(p);
        if(e*multiplier>(Count(1)<<h))continue;
        Order with_new=p;with_new.n+=2;
        if(!can_sort(with_new,h,e*multiplier))continue;
        ++accepted;++density[e];
        if(e>record){
            record=e;
            std::cout<<"new max "<<e<<" at visited "<<seen.size()<<"; rows";
            for(int i=0;i<p.n;++i)std::cout<<" "<<p.pred[i];
            std::cout<<std::endl;
        }
        for(int y=0;y<n;++y)each(p.pred[y],[&](int x){
            if(p.succ[x]&p.pred[y])return;
            auto child=p;
            child.pred[y]^=bit(x);child.succ[x]^=bit(y);
            stack.push_back(child);
        });
    }
    std::cout<<"old "<<n<<" fresh 2 budget "<<h<<" max "<<record
             <<" tested "<<seen.size()<<" accepted "<<accepted<<" cached "<<table.size()
             <<" seconds "<<std::chrono::duration<double>(std::chrono::steady_clock::now()-tic).count()<<"\n";
    for(size_t e=1;e<density.size();++e)if(density[e])std::cout<<e<<":"<<density[e]<<" ";
    std::cout<<std::endl;
}
