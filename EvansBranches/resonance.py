"""Direct search in the exceptional family. Joint-prefix comparisons are
exact. No inference from a collision of an intermediate signal alone."""
from itertools import product,combinations,combinations_with_replacement
from collections import defaultdict,Counter
from functools import lru_cache
import sys

@lru_cache(None)
def decks(k):
    if not k:return ((),)
    return tuple((part,)+rest for n in range(1,k+1)
                 for part in combinations_with_replacement([1,2],n)
                 for rest in decks(k-n))

def cases(n):
    # Left group 1,1 with stem 2 and right group 1,2 with stem 1.
    for parts in decks(n-4):
        for internal in product((1,2),repeat=len(parts)-1):
            z=2
            ans=[(0,1),(0,1)]
            for group,t in zip(parts,internal+(1,)):
                ans.extend((z,p) for p in group)
                z+=t
            yield tuple(ans+[(z,1),(z,2)])

def span(a):
    return a[-1][0]-a[0][0]+sum(p for x,p in a)

def pre(a):
    pair=[0]*(2*len(a)+6)
    for (x,p),(y,q) in combinations(a,2):
        pair[y-x+p+q]+=1
    return span(a),sum(p for x,p in a),tuple(pair)

def triples(a):
    out=Counter()
    for (x,p),(y,q),(z,r) in combinations(a,3):
        t=z-x+p+q+r
        out[y-x+p+q,t]+=1
        out[z-x+p+r,t]+=1
        out[z-y+q+r,t]+=1
    return tuple(sorted(out.items()))

def test(n):
    bins=defaultdict(list)
    for a in cases(n):bins[pre(a)].append(a)
    first=sum(len(v) for v in bins.values() if len(v)>1)
    num=sum(map(len,bins.values()))
    last=0
    for v in bins.values():
        if len(v)<2:continue
        hist=defaultdict(list)
        for a in v:hist[triples(a)].append(a)
        for w in hist.values():
            if len(w)>1:
                last+=len(w)
                print('Check longer prefixes:',w[:2])
    print(n,num,'classes,',first,'remaining after pair/total/pendant,',last,'after triples',flush=True)

if __name__=='__main__':
    assert Counter([(1,3),(1,3)])==Counter({(1,3):2})
    # Antisymmetric coordinate at (1,3), both with the same total 4.
    def signal(p,q,s):
        x=[(p,q+s),(q,p+s)]
        return x.count((1,3))-x.count((3,1))
    assert signal(1,1,2)==2*signal(1,2,1)
    for n in range(7,1+(int(sys.argv[1]) if len(sys.argv)>1 else 11)):test(n)

