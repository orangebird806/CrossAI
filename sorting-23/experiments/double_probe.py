"""Two early comparisons, with independently optimistic (counting) tail costs."""
import numpy as np
import early_probe as ep
from functools import cache,lru_cache
from time import monotonic
import sys
from pathlib import Path
qs=[q for q,h in ep.trial];N=len(qs);S=ep.cnt
joint=np.fromfile(__file__.replace('double_probe.py','double_counts.bin'),dtype=np.int64).reshape(S,N,N)
total=np.array(ep.vol)
yes=np.array([[a for a,b in ep.byprobe[q]] for q in qs])
assert np.array_equal(yes,np.diagonal(joint,axis1=1,axis2=2).T)
budget=42
if len(sys.argv)==5 and sys.argv[1]=='--given':
    a,b,answer=map(int,sys.argv[2:])
    fixed=qs.index((a,b))
    restricted=np.fromfile(Path(__file__).with_name(f'conditional-{a}-{b}.bin'),dtype=np.int64).reshape(S,N,N)
    if answer: joint=restricted;total=yes[fixed].copy()
    else: joint=joint-restricted;total=total-yes[fixed]
    yes=joint.diagonal(axis1=1,axis2=2).T
    budget=41

def ceiling(v):
    raw=v.copy()
    assert np.all(v>=0)
    v=np.maximum(v-1,0)
    for t in (1,2,4,8,16,32): v=v|(v>>t)
    return np.where(raw>0,v+1,0)
def mask(row):
    return int.from_bytes(np.packbits(row>0,bitorder='little').tobytes(),'little')
@cache
def ix(A):return np.fromiter(ep.bits(A),dtype=int)
class Context:
    def __init__(self,i,s):
        # rows 2*j and 2*j+1 are the two outcomes of the next early comparison j.
        first=yes[i] if s==0 else total-yes[i]
        yy=joint[:,i,:].T
        both=yy if s==0 else yes-yy
        children=np.stack((both,first[None,:]-both),axis=1)
        self.leaves=ceiling(children).reshape(2*N,S)
        self.minimum=np.minimum(ceiling(first),np.min(self.leaves.reshape(N,2,S).sum(axis=1),axis=0))
        self.live=mask(first)
        self.postlive=tuple(map(mask,self.leaves))
        self.first=first
contexts=[Context(i,s) for i in range(N) for s in (0,1)]
first_min=np.array([c.minimum for c in contexts])
root_min=np.minimum(ceiling(total),first_min.reshape(N,2,S).sum(axis=1).min(axis=0))
@lru_cache(120000)
def sums(A,j):
    a=first_min if j==-1 else contexts[j].leaves
    return a[:,ix(A)].sum(axis=1)
@lru_cache(300000)
def scalar(A,j):
    arr=root_min if j==-1 else contexts[j].minimum
    return int(arr[ix(A)].sum())
@cache
def final(A,r,j,k):
    if sums(A,j)[k]>1<<r:return False
    if A.bit_count()==1:return True
    moves=[]
    for q,m in ep.spine:
        L=A&m;R=A^L
        if L and R:
            a,b=sums(L,j)[k],sums(R,j)[k]
            if max(a,b)<=1<<(r-1):moves.append((max(a,b),L,R))
    for _,L,R in sorted(moves):
        if final(L,r-1,j,k) and final(R,r-1,j,k):return True
    return False
witness={}
@cache
def can(A,r,j):
    if scalar(A,j)>1<<r:return False
    if A.bit_count()==1:
        leaf=(total if j==-1 else contexts[j].first)[A.bit_length()-1]
        return bool(leaf<=1<<r)
    cap=1<<(r-1);moves=[]
    for q,m in ep.spine:
        L=A&m;R=A^L
        if L and R:
            a,b=scalar(L,j),scalar(R,j)
            if max(a,b)<=cap:moves.append((max(a,b),q,L,R))
    for _,q,L,R in sorted(moves):
        if can(L,r-1,j) and can(R,r-1,j):
            witness[A,r,j]=('spine',q,L,R);return True
    vals=sums(A,j).reshape(N,2)
    ok=np.flatnonzero((vals.max(axis=1)<=cap)&(vals.min(axis=1)>0))
    for idx in sorted(map(int,ok),key=lambda q:max(vals[q])):
        l=2*idx;rr=l+1
        if j==-1:
            L=A&contexts[l].live;R=A&contexts[rr].live
            if can(L,r-1,l) and can(R,r-1,rr):
                witness[A,r,j]=('first',qs[idx],L,R,l,rr);return True
        else:
            L=A&contexts[j].postlive[l];R=A&contexts[j].postlive[rr]
            if final(L,r-1,j,l) and final(R,r-1,j,rr):
                witness[A,r,j]=('second',qs[idx],L,R,l,rr);return True
    return False
if __name__=='__main__':
 start=monotonic();result=can(mask(total),budget,-1)
 print('two-probe counting relaxation',result,'root bound',root_min.sum(),'pre states',can.cache_info(),'post states',final.cache_info(),'seconds',round(monotonic()-start,3))
 if result:
    from collections import Counter
    stats=Counter();examples=[]
    def visit(A,r,j):
        if A.bit_count()==1:return
        typ,q,L,R,*cond=witness[A,r,j]
        stats[typ,budget-r]+=1
        if typ=='spine':visit(L,r-1,j);visit(R,r-1,j)
        if typ=='first':visit(L,r-1,cond[0]);visit(R,r-1,cond[1])
        if typ=='second':examples.append((A,r,j,q))
    visit(mask(total),budget,-1)
    print('first query',witness[mask(total),budget,-1][:2],'prefix statistics',sorted(stats.items()))
