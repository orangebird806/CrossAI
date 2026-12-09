// Independent verifier for the 40 profiles. Build from this file alone.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <string>
#include <vector>
using Mask=uint32_t;
using Count=uint64_t;
using Large=__uint128_t;
using Signed=__int128_t;
constexpr int N=23;
constexpr Mask all=(1u<<N)-1;
Mask bit(int i){return Mask(1)<<i;}
struct Facts {
    std::array<Mask,N> pre{};
    void insert(int x,int y){
        assert(x!=y && !(pre[x]&bit(y)));
        Mask ancestors=pre[x]|bit(x);
        for(int j=0;j<N;++j)if(j==y || (pre[j]&bit(y)))pre[j]|=ancestors;
    }
};
struct Node {Mask used,available;Count ways_up,ways_down;};
struct Query {int x,y;Count left;};
class Check {
    int k,m;
    std::vector<int> index;
    std::vector<Node> nodes;
    int key(Mask used)const {
        return int((used>>m)*(m+1)+std::popcount(used&(bit(m)-1)));
    }
    Mask available(const Facts& p,Mask used)const {
        Mask candidates=(all & ~(bit(m)-1) & ~used);
        int i=std::popcount(used&(bit(m)-1));
        if(i<m)candidates|=bit(i);
        Mask answer=0;
        while(candidates){
            int x=std::countr_zero(candidates);
            candidates&=candidates-1;
            if(!(p.pre[x]&~used))answer|=bit(x);
        }
        return answer;
    }
    Count options(const Facts& p,std::vector<Query>& queries,Count half){
        nodes.clear();nodes.push_back({0,available(p,0),1,0});index[0]=1;
        for(size_t j=0;j<nodes.size();++j){
            auto n=nodes[j];Mask todo=n.available;
            while(todo){
                int x=std::countr_zero(todo);todo&=todo-1;
                Mask child=n.used|bit(x);int id=key(child);
                if(!index[id]){
                    index[id]=nodes.size()+1;
                    nodes.push_back({child,available(p,child),0,0});
                }
                nodes[index[id]-1].ways_up+=n.ways_up;
            }
        }
        assert(nodes.back().used==all);
        Count total=nodes.back().ways_up;
        nodes.back().ways_down=1;
        Count before[N][N]{};
        for(size_t j=nodes.size();j-- >0;){
            auto& n=nodes[j];Mask todo=n.available;
            while(todo){
                int y=std::countr_zero(todo);todo&=todo-1;
                const auto tail=nodes[index[key(n.used|bit(y))]-1].ways_down;
                n.ways_down+=tail;
                // Count x<y at the step when y, the later key, is appended.
                Mask previous=n.used&~p.pre[y];
                while(previous){
                    int x=std::countr_zero(previous);previous&=previous-1;
                    before[x][y]+=n.ways_up*tail;
                }
            }
        }
        assert(nodes[0].ways_down==total);
        for(auto& n:nodes)index[key(n.used)]=0;
        for(int i=0;i<N;++i)for(int j=0;j<i;++j){
            if((p.pre[i]&bit(j)) || (p.pre[j]&bit(i)))continue;
            Count a=before[i][j],b=before[j][i];assert(a+b==total);
            if(std::max(a,b)<=half)queries.push_back({a>=b?i:j,a>=b?j:i,std::max(a,b)});
        }
        return total;
    }
public:
    explicit Check(int missing):k(missing),m(N-k),index((m+1)*bit(k),0){}
    bool refutes(const Facts& p,int h,int look,Count e){
        if(e>bit64(h))return true;
        if(look==0 || e<=1)return false;
        std::vector<Query> queries;
        auto got=options(p,queries,bit64(h-1));assert(got==e);
        for(auto [x,y,left]:queries){
            Facts a=p;a.insert(x,y);
            if(refutes(a,h-1,look-1,left))continue;
            Facts b=p;b.insert(y,x);
            if(!refutes(b,h-1,look-1,e-left))return false;
        }
        return true;
    }
    std::array<std::array<Count,N>,N> comparisonCounts(const Facts& p){
        std::vector<Query> q;
        Count n=options(p,q,Count(1)<<61);
        std::array<std::array<Count,N>,N> ans{};
        for(int i=0;i<N;++i)for(int j=0;j<N;++j)if(p.pre[j]&bit(i))ans[i][j]=n;
        for(auto [i,j,a]:q){ans[i][j]=a;ans[j][i]=n-a;}
        return ans;
    }
    static Count bit64(int h){return Count(1)<<h;}
};
using Poly=std::array<Signed,24>;
struct Cert{Count e;int h;};
struct Audit {
    int k,u,m,look;Large base=0,bonus=0,volume=0;
    int types=0,confirmed=0;
    std::array<Large,24> fac{1};
    std::map<std::pair<Mask,Mask>,Cert> witnesses;
    Check checker;
    Audit(int count,int above,int steps):k(count),u(above),m(N-k),look(steps),checker(k){
        for(int i=1;i<=23;++i)fac[i]=fac[i-1]*i;
        std::ifstream input("mixed-"+std::to_string(k)+"-"+std::to_string(u)+".witnesses");
        assert(input.is_open());
        Mask d,a;Count e;int h;
        while(input>>d>>a>>e>>h){
            auto ins=witnesses.emplace(std::make_pair(d,a),Cert{e,h});assert(ins.second);
        }
        assert(input.eof());
    }
    void visit(int rank,int d,int a,int s,Mask down,Mask up,const Poly& poly,int degree){
        if(rank==m){
            Signed e=0;
            for(int j=0;j<=degree;++j)e+=poly[j]*Signed(fac[23]/fac[j]);
            assert(e>0 && e<(Signed(1)<<61));
            int h=std::bit_width(Count(e)-1);Count w=Check::bit64(h);
            ++types;base+=w;volume+=Large(e);
            auto it=witnesses.find({down,up});if(it==witnesses.end())return;
            assert(it->second.e==e && it->second.h==h);
            Facts p;for(int i=1;i<m;++i)p.insert(i-1,i);
            int idx=m;
            for(int i=0;i<m;++i)if(down&bit(i))p.insert(idx++,i);
            for(int i=0;i<m;++i)if(up&bit(i))p.insert(i,idx++);
            assert(idx==N && checker.refutes(p,h,look,e));
            ++confirmed;bonus+=w;return;
        }
        // Integrate poly(t), t*poly(t) or (1-t)*poly(t). The coefficient of
        // t^j is stored multiplied by j!, which keeps this recurrence integral.
        if(s){Poly b{};for(int j=0;j<=degree;++j)b[j+1]=poly[j];
            visit(rank+1,d,a,s-1,down,up,b,degree+1);}
        if(d){Poly b{};for(int j=0;j<=degree;++j)b[j+2]=(j+1)*poly[j];
            visit(rank+1,d-1,a,s,down|bit(rank),up,b,degree+2);}
        if(a){Poly b{};for(int j=0;j<=degree;++j){b[j+1]+=poly[j];b[j+2]-=(j+1)*poly[j];}
            visit(rank+1,d,a-1,s,down,up|bit(rank),b,degree+2);}
    }
    void verify(){
        Poly one{};one[0]=1;visit(0,k-u,u,N-2*k,0,0,one,0);
        Large coeff=fac[k-u]*fac[u]*fac[N-2*k];
        assert(volume*coeff==fac[N]/bit(k));
        assert(Large(types)==fac[m]/coeff && confirmed==int(witnesses.size()));
        assert((base+bonus)*coeff>(Large(1)<<(75-k)));
        std::cout<<"verified "<<k<<" "<<u<<" types "<<types<<" witnesses "<<confirmed<<std::endl;
    }
};
int main(int argc,char**argv){
    if(argc!=3)return 2;
    int k=std::stoi(argv[1]),u=std::stoi(argv[2]);
    if(k<2 || k>11 || u<0 || u>k/2)return 2;
    Audit(k,u,(k==11 && (u==2 || u==3))?5:3).verify();
    return 0;
}
