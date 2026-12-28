"""Check the signed total-length rows on nested cuts, and the two-block test.
The direct computation of the residual enumerates all ordered deletions.
The second computation uses only the contributions of individual sides.
"""
from collections import defaultdict,Counter
from functools import lru_cache
from itertools import permutations
from math import comb,factorial
from fractions import Fraction as Q
from screen import trees,cuts

def rows(n,edges,j):
    full=(1<<n)-1
    sides=[(e,s) for a,s in edges for e in (a,full^a) if 2*e.bit_count()<n]
    @lru_cache(None)
    def costs(mask):
        raw=sum(s for e,s in sides if e.bit_count()<j and e&mask==e)
        actual=sum(s for e,s in edges if not e&(full^mask) or not (full^e)&(full^mask))
        return raw,actual
    def reverse(order):
        m=0
        r=[]
        prev=0
        for i in order:
            m|=1<<i
            w,u=costs(m)
            r.append(w-prev)
            prev=w
        return tuple(r[:-1]),w,u
    G=defaultdict(Counter)
    for seq in permutations(range(n),j):
        r,w,u=reverse(seq)
        if w!=u:
            G[w][r]-=1
            G[u][r]+=1
    starts=Counter()
    ends=Counter()
    truth=defaultdict(Counter)
    for E,s in sides:
        if E.bit_count()!=j:continue
        for seq in permutations(i for i in range(n) if E>>i&1):
            r,w,u=reverse(seq)
            assert w+s==u
            truth[w,u][r]+=1
        starts[w]+=s
        ends[u]+=s
    direct=defaultdict(Counter)
    for (w,u),h in truth.items():
        direct[w].subtract(h)
        direct[u].update(h)
    assert direct==G
    # Recover interval labels in each orientation whenever the endpoints
    # on that side are distinct. No use of the truth table in the loop.
    count=0
    N=sum(sum(v.values()) for v in truth.values())//factorial(j)
    for ori,weights in [(1,starts),(-1,ends)]:
        if len(weights)!=N:continue
        residual={v:h.copy() for v,h in G.items()}
        ans={}
        for x in sorted(weights,reverse=ori<0):
            y=x+ori*weights[x]
            row=Counter({r:-ori*t for r,t in residual[x].items()})
            assert min(row.values())>=0 and sum(row.values())==factorial(j)
            ans[min(x,y),max(x,y)]=row
            residual[y].update(residual[x])
        assert ans==truth
        count+=1
    return count,truth


def two_blocks(y,num):
    # One nested y-side with one or two x=2 stars, a y-star of identical
    # total length and stem, and one outside group. Two x-stars in all.
    n=2*y+(2 if num==1 else 1)
    p=[1]*n
    p[y]=2
    if num==2:p[y+1]=3
    first=(1<<y)-1
    second=first<<y
    edges=[(1<<i,v) for i,v in enumerate(p)]
    edges+=[(first,2),(second,2),(3,1),(3<<(2 if num==2 else 2*y),2)]
    _,truth=rows(n,edges,y)
    assert len(truth)==1
    (w,u),h=next(iter(truth.items()))
    assert sum(h.values())==2*factorial(y)
    single=double=0
    tail=Counter()
    for r,v in h.items():
        t=r+(w-sum(r),)
        one=t[1]-t[0]
        two=one*(t[3]-t[2]) if y>=4 else 0
        single+=v*one
        double+=v*two
        tail[t[2*num:]]+=v*(one if num==1 else two)
    assert Q(single*comb(y,2),factorial(y))==(1 if num==1 else 3)
    assert (double>0)==(num==2)
    assert {k for k,v in tail.items() if v}=={(1,)*(y-2*num)}

if __name__=='__main__':
    checked=passes=0
    for n in range(5,10):
        for k,tr in enumerate(trees(n)):
            if n>=8 and k%(31 if n==8 else 407):continue
            ed=list(cuts(tr))
            for j in {e.bit_count() for e,_ in ed if 1<e.bit_count()<n/2}:
                passes+=rows(n,ed,j)[0]
                checked+=1
    print(checked,'side-size layers checked,',passes,'directed recoveries passed.',flush=True)
    for y,num in [(3,1),(4,1),(5,1),(4,2),(5,2)]:
        two_blocks(y,num)
    print('Five coincident-interval tests with one or two nested children passed.')

