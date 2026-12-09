#define main profile_verifier
#include "recheck.cpp"
#undef main
#include <numeric>
// Input list follows the same label order as the Python probe scheduler.
int main(int argc,char** argv){
    if(argc!=2)return 2;
    std::ifstream input(argv[1],std::ios::binary);assert(input);
    int nq;std::cin>>nq;
    std::vector<std::pair<int,int>> probes(nq);
    for(auto& [x,y]:probes)std::cin>>x>>y;
    Check checker(11);std::vector<Count> expected(nq*nq);
    uint64_t checks=0;
    for(int w=0;w<11;++w)for(int s=0;s<12;++s){
        std::vector<int> order(10);std::iota(order.begin(),order.end(),0);
        order.insert(order.begin()+w,10);order.insert(order.begin()+s,11);
        std::array<int,N> tr;std::iota(tr.begin(),tr.end(),0);
        for(int i=0;i<12;++i)tr[order[i]]=i;
        Facts base;
        for(int i=1;i<12;++i)base.insert(i-1,i);
        for(int i=0;i<11;++i)base.insert(12+i,tr[i]);
        input.read(reinterpret_cast<char*>(expected.data()),expected.size()*sizeof(Count));assert(input);
        for(int i=0;i<nq;++i){
            auto [x,y]=probes[i];x=tr[x];y=tr[y];
            std::array<std::array<Count,N>,N> matrix{};
            if(!(base.pre[x]&bit(y))){
                auto child=base;
                if(!(base.pre[y]&bit(x)))child.insert(x,y);
                matrix=checker.comparisonCounts(child);
            }
            for(int j=0;j<nq;++j){
                auto [v,z]=probes[j];
                assert(matrix[tr[v]][tr[z]]==expected[i*nq+j]);++checks;
            }
        }
    }
    assert(input.peek()==std::char_traits<char>::eof());
    std::cout<<"Independently checked "<<checks<<" joint outcome counts."<<std::endl;
}
