#define main test_one_tail
#include "tail.cpp"
#undef main
#include <fstream>
#include <string>

using Wide=__uint128_t;
std::string decimal(Wide x){
    return x<10?std::to_string((int)x):decimal(x/10)+char('0'+x%10);
}
struct Case{Mask down,up;Count extensions;int h;};
int main(int argc,char**argv){
    if(argc!=4)return 2;
    int k=std::atoi(argv[1]),up=std::atoi(argv[2]),look=std::atoi(argv[3]),m=size-k;
    if(k<2 || k>11 || up<0 || 2*up>k)return 2;
    Wide fac[24]{1};for(int i=1;i<24;++i)fac[i]=i*fac[i-1];
    Wide multiplicity=fac[up]*fac[k-up]*fac[m-k],base=0,volume=0,target=(Wide(1)<<(75-k));
    std::vector<Case> cases;std::array<Count,2048> f;
    // Compute the complete exact-orientation distribution for each set of anchors.
    for(Mask anchored=0;anchored<bit(m);++anchored){
        if(std::popcount(anchored)!=k)continue;
        std::array<int,11> pos;int j=0;
        each(anchored,[&](int i){pos[j++]=i;});
        for(Mask a=0;a<bit(k);++a){
            int t=0;Count count=1;
            each(a,[&](int i){count*=pos[i]+1+t++;});
            f[a]=Count(Wide(count)*fac[size]/fac[m+t]);
        }
        for(int i=0;i<k;++i)for(Mask a=0;a<bit(k);++a)if(!(a&bit(i))){
            assert(f[a]>=f[a|bit(i)]);f[a]-=f[a|bit(i)];
        }
        for(Mask a=0;a<bit(k);++a){
            if(std::popcount(a)!=k-up)continue;
            Mask down=0;each(a,[&](int i){down|=bit(pos[i]);});
            Count e=f[a];int h=std::bit_width(e-1);base+=Count(1)<<h;volume+=e;
            cases.push_back({down,anchored^down,e,h});
        }
    }
    assert(volume*multiplicity==fac[23]/bit(k));
    std::cout<<"k "<<k<<" above "<<up<<" types "<<cases.size()<<" base "<<decimal(base*multiplicity)
             <<" cap "<<decimal(target)<<std::endl;
    // Select the most promising cases first. All inequalities used for the conclusion are exact.
    std::sort(cases.begin(),cases.end(),[](const Case&a,const Case&b){
        auto score=[](const Case& x){
            auto fill=x.extensions<<(62-x.h);
            return std::make_tuple(fill>>56,x.h,fill,x.down,x.up);
        };
        return score(a)>score(b);
    });
    std::ofstream witnesses("mixed-"+std::to_string(k)+"-"+std::to_string(up)+".witnesses");
    Wide corrected=base;int tested=0,refuted=0;
    for(const auto& c:cases){
        if(corrected*multiplicity>target)break;
        Poset p;for(int i=1;i<m;++i)p.add(i-1,i);
        int j=m;each(c.down,[&](int i){p.add(j++,i);});each(c.up,[&](int i){p.add(i,j++);});
        ++tested;
        if(!might_fit(p,c.h,look,c.extensions)){
            witnesses<<c.down<<" "<<c.up<<" "<<c.extensions<<" "<<c.h<<"\n";
            ++refuted;corrected+=Count(1)<<c.h;
        }
    }
    std::cout<<"tested "<<tested<<" refuted "<<refuted<<" weighted "<<decimal(corrected*multiplicity)
             <<" "<<(corrected*multiplicity>target?"EXCLUDED":"inconclusive")<<std::endl;
    return 0;
}
