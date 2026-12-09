"""Independent scheduler check. It even grants arbitrary representative-order
questions after the second early probe. Uses raw completion counts until then."""
from functools import cache
from pathlib import Path
import numpy as np

words=[]
for i in range(11):
    a=list(range(10));a.insert(i,10)
    for j in range(12):
        b=a.copy();b.insert(j,11);words.append(b)
def mask(data):return sum(1<<i for i,a in enumerate(data) if a)
def powers(v):
    ans=np.empty_like(v);ans.fill(1)
    ans[v==0]=0
    # r <= 37 throughout; array loop avoids floating point even when v is a power of two.
    for h in range(1,39):ans[v>(1<<(h-1))]=1<<h
    return ans
size=len(words);full=(1<<size)-1
cost=np.array([np.prod([j+t+1 for j,t in enumerate([r for r,a in enumerate(w) if a!=11])],dtype=np.int64) for w in words])
q_count=131
yy=np.fromfile(Path(__file__).with_name('double_counts.bin'),dtype=np.int64).reshape(size,q_count,q_count)
ay=yy.diagonal(axis1=1,axis2=2).T
replies=np.stack((ay,cost[None,:]-ay),axis=1).reshape(-1,size)
alive=list(map(mask,replies))
round2=[]
for i,v in enumerate(replies):
    yes2=yy[:,i//2,:].T if i%2==0 else ay-yy[:,i//2,:].T
    round2.append(powers(np.stack((yes2,v-yes2),axis=1)))
top_moves=[]
for a in range(12):
 for b in range(a):
    f=mask([w.index(a)<w.index(b) for w in words])
    if f and f!=full:top_moves.append(f)
@cache
def indices(A):return np.array([i for i in range(size) if A>>i&1],dtype=int)
@cache
def test(A,r,state):
    ix=indices(A);v=cost if state<0 else replies[state]
    n=int(v[ix].sum())
    if n>1<<r:return False
    if len(ix)==1:return True
    half=1<<(r-1)
    if state>=0:
        # Only the two Kraft sums remain after this second early query.
        both=round2[state][:,:,ix].sum(axis=2)
        if np.any(np.max(both,axis=1)<=half):return True
    for f in top_moves:
        a=A&f;b=A^a
        if a and b and test(a,r-1,state) and test(b,r-1,state):return True
    if state<0:
        masses=replies[:,ix].sum(axis=1).reshape(-1,2)
        for i in np.flatnonzero(np.max(masses,axis=1)<=half):
            j=int(2*i)
            if test(A&alive[j],r-1,j) and test(A&alive[j+1],r-1,j+1):return True
    return False
if __name__=='__main__':
    result=test(full,42,-1)
    print('Relaxed two-probe certificate, raw-count recursion:',result,'states:',test.cache_info().currsize)
    assert not result
