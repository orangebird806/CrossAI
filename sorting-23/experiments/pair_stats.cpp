// Exact joint counts for two early probes. The top chain is fixed and
// each of the 11 other keys has one inclusive upper bound (an anchor rank).
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
#include <cassert>
using Bounds=std::array<int,11>;
using C=int64_t;
struct Q{int x,y;};
C base(const Bounds& d){
    auto s=d;std::sort(s.begin(),s.end());
    C p=1;for(int j=0;j<11;++j)p*=s[j]+j;
    return p;
}
C pairVol(Bounds d,Q a){
    int x=a.x-12,y=a.y-12,u=std::min(d[x],d[y]);
    d[x]=u;C v=base(d);d[y]=u;
    return v-base(d)/2;
}
C joint(const std::array<int,12>& rank,Q a,Q b,int extra,int anchor){
    Bounds d;std::copy_n(rank.begin(),11,d.begin());
    if(extra>=0)d[extra]=std::min(d[extra],rank[anchor]);
    std::vector<Q> constraints;
    auto add=[&](Q q){
        if(q.y<12)d[q.x-12]=std::min(d[q.x-12],rank[q.y]);
        else constraints.push_back(q);
    };
    add(a);if(a.x!=b.x || a.y!=b.y)add(b);
    if(constraints.empty())return base(d);
    if(constraints.size()==1)return pairVol(d,constraints[0]);
    a=constraints[0];b=constraints[1];
    int x=a.x-12,y=a.y-12;
    if(x!=b.x-12 && x!=b.y-12 && y!=b.x-12 && y!=b.y-12){
        d[x]=std::min(d[x],d[y]);C v=pairVol(d,b);
        d[y]=d[x];C t=pairVol(d,b);assert(t%2==0);
        return v-t/2;
    }
    std::vector<int> v{x,y,b.x-12,b.y-12};
    std::sort(v.begin(),v.end());v.erase(std::unique(v.begin(),v.end()),v.end());
    assert(v.size()==3);
    C result=0;
    do{
        auto where=[&](int i){return std::find(v.begin(),v.end(),i-12)-v.begin();};
        if(where(a.x)>where(a.y) || where(b.x)>where(b.y))continue;
        int i=v[0],j=v[1],k=v[2];
        Bounds t=d;t[j]=std::min(t[j],t[k]);t[i]=std::min(t[i],t[j]);
        C term=6*base(t);auto q=t;
        q[k]=q[j];term-=3*base(q);q=t;
        q[j]=q[i];term-=3*base(q);q[k]=q[i];term+=base(q);
        assert(term>=0 && term%6==0);result+=term/6;
    }while(std::next_permutation(v.begin(),v.end()));
    return result;
}
int main(int argc,char**argv){
    if(argc!=1 && argc!=3)return 2;
    int extra=argc==3?std::stoi(argv[1])-12:-1;
    int anchor=argc==3?std::stoi(argv[2]):0;
    if(extra>=11 || anchor<0 || anchor>=12)return 2;
    int nq;std::cin>>nq;std::vector<Q> probe(nq);
    for(auto& q:probe)std::cin>>q.x>>q.y;
    std::vector<C> answer(nq*nq);
    for(int w=0;w<11;++w)for(int s=0;s<12;++s){
        std::vector<int> o(10);std::iota(o.begin(),o.end(),0);o.insert(o.begin()+w,10);o.insert(o.begin()+s,11);
        std::array<int,12> rank;for(int i=0;i<12;++i)rank[o[i]]=i+1;
        for(int i=0;i<nq;++i)for(int j=0;j<=i;++j)
            answer[i*nq+j]=answer[j*nq+i]=joint(rank,probe[i],probe[j],extra,anchor);
        std::cout.write(reinterpret_cast<const char*>(answer.data()),answer.size()*sizeof(C));
    }
}
