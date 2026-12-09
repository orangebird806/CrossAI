"""Can one adaptive pending-key probe suffice after sorting ten of the eleven winners?
Every final insertion subproblem is granted its information bound; a negative
answer in this relaxation excludes the corresponding real strategies.
"""
from itertools import combinations
from math import prod
from functools import cache
from fractions import Fraction
from time import monotonic
import sys
def rounded(n): return 1<<(n-1).bit_length() if n else 0
def bits(mask):
    while mask:
        b=mask&-mask;yield b.bit_length()-1;mask^=b
def volume(slots):return prod(d+i for i,d in enumerate(sorted(slots)))
profiles=[]
for w in range(11):
    chain=list(range(10));chain.insert(w,10)
    for s in range(12):
        tops=chain.copy();tops.insert(s,11);profiles.append(tops)
cnt=len(profiles);all_masks=(1<<cnt)-1
spine=[]
for x,y in combinations(range(12),2):
    mask=sum(1<<i for i,o in enumerate(profiles) if o.index(x)<o.index(y))
    if mask not in (0,all_masks):spine.append(((x,y),mask))
vol=[volume([o.index(i)+1 for i in range(11)]) for o in profiles]
probe_pairs=[(x,y) for x in range(12,23) for y in list(range(12))+list(range(12,x))]
byprobe={q:[] for q in probe_pairs}
for os,e in zip(profiles,vol):
    d=[os.index(i)+1 for i in range(11)]
    sorted_d=sorted(d);ds=[s+i for i,s in enumerate(sorted_d)]
    for x,y in probe_pairs:
        i=x-12;di=d[i]
        if y<12:
            bound=min(di,os.index(y)+1);slots=d.copy();slots[i]=bound;yes=volume(slots)
        else:
            j=y-12;a,b=sorted((sorted_d.index(di),sorted_d.index(d[j])))
            p=Fraction(ds[a]+1,2*ds[b])*prod(Fraction(z+1,z) for z in ds[a+1:b])
            if di<d[j]:p=1-p
            v=p*e;assert v.denominator==1;yes=v.numerator
        byprobe[x,y].append((yes,e-yes))
weights=[];trial=[]
for q,v in byprobe.items():
    if all(a==0 for a,b in v) or all(b==0 for a,b in v):continue
    h=len(weights)
    weights.extend([tuple(rounded(row[s]) for row in v) for s in (0,1)])
    trial.append((q,h))
mins=tuple(min([rounded(v)]+[weights[j][i]+weights[j+1][i] for q,j in trial]) for i,v in enumerate(vol))
weights.append(mins);m_id=len(weights)-1
live=[sum(1<<i for i,x in enumerate(w) if x) for w in weights]
@cache
def mass(A,j):return sum(weights[j][i] for i in bits(A))
@cache
def by_spine(A,r,j):
    if mass(A,j)>1<<r:return False
    if A.bit_count()<=1:return True
    cap=1<<(r-1);moves=[]
    for q,M in spine:
        L=A&M;R=A^L
        if not L or not R:continue
        a,b=mass(L,j),mass(R,j)
        if max(a,b)<=cap:
            if a<b:L,R=R,L
            moves.append((max(a,b),L,R))
    for _,L,R in sorted(set(moves)):
        if by_spine(L,r-1,j) and by_spine(R,r-1,j):return True
    return False
policy={}
@cache
def solve(A,r):
    if mass(A,m_id)>1<<r:return False
    if A.bit_count()==1:return rounded(vol[A.bit_length()-1])<=1<<r
    cap=1<<(r-1);moves=[]
    for q,M in spine:
        L=A&M;R=A^L
        if not L or not R:continue
        a,b=mass(L,m_id),mass(R,m_id)
        if max(a,b)<=cap:moves.append((max(a,b),q,L,R))
    for _,q,L,R in sorted(moves):
        if solve(L,r-1) and solve(R,r-1):
            policy[A,r]=('top',q,L,R);return True
    opts=[]
    for q,j in trial:
        a,b=mass(A,j),mass(A,j+1)
        if max(a,b)<=cap and min(a,b)>0:opts.append((max(a,b),q,j))
    for _,q,j in sorted(opts):
        if by_spine(A&live[j],r-1,j) and by_spine(A&live[j+1],r-1,j+1):
            policy[A,r]=('early',q,j);return True
    return False
if __name__=='__main__':
 start=monotonic();res=solve(all_masks,42)
 print('spine profiles',cnt,'candidate early comparisons',len(trial),'raw mass',sum(vol),'optimistic terminal weight sum',sum(mins),'capacity',2**42)
 print('relaxation',res,'pre',solve.cache_info(),'post',by_spine.cache_info(),'seconds',monotonic()-start)
 if res:
    from collections import Counter
    uses=Counter()
    def extract(A,r):
        if A.bit_count()==1:uses['done',r]+=1;return
        kind,q,*rest=policy[A,r]
        if kind=='top':
            L,R=rest;extract(L,r-1);extract(R,r-1)
        else:uses['early',42-r]+=1
    extract(all_masks,42);print('root',policy[all_masks,42][:2],'early-depth counts',uses)
