"""All reduced, unrooted, {1,2}-weighted trees up to a specified leaf count.
Enumerate at the leaf centroid. Compare exact joint distributions, pruning
only by necessary invariants. Standard library, no floating point.
"""
from functools import lru_cache
from itertools import combinations,combinations_with_replacement
from collections import Counter,defaultdict
import sys

@lru_cache(None)
def children(k,cap):
    # Unordered arms. An arm is (number of leaves, weight, list of child arms).
    if k==0:return ((),)
    ans=[]
    for j in range(1,min(k,cap)+1):
        tails=children(k-j,j)
        for a in (children(j,j-1) if j>1 else [()]):
            for w in (1,2):
                arm=(j,w,a)
                for t in tails:
                    if not t or arm>=t[0]:ans.append((arm,)+t)
    return tuple(ans)

def trees(n):
    for c in children(n,(n-1)//2):
        yield 0,c,()
    if n%2==0:
        m=n//2
        for a,b in combinations_with_replacement(children(m,m-1),2):
            for w in (1,2):yield w,a,b

def cuts(tree):
    # Leaf masks and weights. Consecutive subtree leaf labels.
    w,a,b=tree
    def go(branches,offset):
        for k,z,sub in branches:
            yield ((1<<k)-1)<<offset,z
            yield from go(sub,offset)
            offset+=k
    yield from go(a,0)
    if w:
        m=sum(x[0] for x in a)
        yield (1<<m)-1,w
        yield from go(b,m)

def simple(tree,n):
    sides=list(cuts(tree))
    # W_n, pendant multiset from final loss, and distances from W_2.
    pendant=sum(w for s,w in sides if s.bit_count()==1)
    dist=[0]*(4*n)
    for i,j in combinations(range(n),2):
        t=sum(w for s,w in sides if ((s>>i)^(s>>j))&1)
        dist[t]+=1
    return sum(w for _,w in sides),pendant,tuple(dist)

def prefix(tree,n,k):
    sides=list(cuts(tree))
    @lru_cache(None)
    def span(b):
        return sum(w for s,w in sides if b&s and b&~s)
    hist=Counter()
    def go(b,h):
        if len(h)==k-1:
            hist[h]+=1
            return
        z=(1<<n)-1-b
        while z:
            p=z&-z
            go(b|p,h+(span(b|p),))
            z-=p
    for i,j in combinations(range(n),2):
        b=(1<<i)|(1<<j)
        go(b,(span(b),))
    return tuple(sorted(hist.items()))

def screen(n):
    seen=defaultdict(list)
    count=odd=0
    for tr in trees(n):
        count+=1
        w,a,b=tr
        if any(s.bit_count()%2==0 for s,_ in cuts(tr)) or n%2:odd+=1
        seen[simple(tr,n)].append(tr)
    todo=[v for v in seen.values() if len(v)>1]
    print(n,'leaves:',count,'classes,',odd,'with odd internal degrees.',sum(map(len,todo)),'survive initial filters.',flush=True)
    for k in range(3,n):
        if not todo: break
        new=[]
        for grp in todo:
            hist=defaultdict(list)
            for tr in grp:hist[prefix(tr,n,k)].append(tr)
            new.extend(v for v in hist.values() if len(v)>1)
        todo=new
        print('  W_2 through W_'+str(k),sum(map(len,todo)),'remaining candidates',flush=True)
    if todo:
        print('Collision candidates:',todo[:2],flush=True)
        raise RuntimeError('inspect full laws and isomorphism classes')

if __name__=='__main__':
    for n in range(3,int(sys.argv[1]) + 1 if len(sys.argv)>1 else 9):screen(n)

