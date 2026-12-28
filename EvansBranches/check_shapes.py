"""Exhaustive structural checks on unweighted shapes. This does not
enumerate real lengths or test all consequences of equality of laws.
The generator uses a leaf centroid, with no degree-two vertices.
"""
from functools import lru_cache
from collections import Counter
from itertools import combinations_with_replacement
from screen import cuts

@lru_cache(None)
def parts(k,cap):
    if not k:return ((),)
    ans=[]
    for j in range(1,1+min(k,cap)):
        for u in (parts(j,j-1) if j>1 else [()]):
            a=j,1,u
            for rest in parts(k-j,j):
                if not rest or a>=rest[0]:ans.append((a,)+rest)
    return tuple(ans)

def shapes(n):
    for group in parts(n,(n-1)//2):yield (0,group,())
    if n%2==0:
        halves=parts(n//2,n//2-1)
        for x,y in combinations_with_replacement(halves,2):
            yield 1,x,y

def classify(n,tree):
    sides=[s for s,v in cuts(tree)]
    assert all(2*s.bit_count()<=n for s in sides)
    assert len(sides)<=2*n-3
    X,Y,R=([s for s in sides if s.bit_count()==j and 2*j<n] for j in [2,3,4])
    z=sum(2*s.bit_count()==n for s in sides)
    rem=[x for x in X if not any(x&y for y in Y)]
    for a in X+Y+R:
        for b in X+Y+R:
            assert a&b in (0,a,b)
    if n<=7:return 'at most five internal vertices'
    if not Y:return 'no triples'
    if n==8:assert len(X)<=3
    if n==9 and len(X)==4:
        assert len(Y)==1
        return 'four cherries, unique triple'
    if n==10:assert len(X)<=4
    if not R:return 'triples largest'
    assert 1<=len(Y)<=3
    if n==9:assert len(Y)<=2
    if len(Y)==1:return 'unique triple'
    if len(Y)==2:
        if n==9 or any(y&r for y in Y for r in R):
            assert len(rem)<=1
            return 'two triples, at most one outside cherry'
        assert n==10 and len(R)==1 and not z
        assert sum(Y)+R[0]==(1<<10)-1
        return 'partition 3+3+4'
    assert n==10 and len(R)==1 and not rem
    assert sum(bool(y&R[0]) for y in Y)==1
    assert sum(bool(x&R[0]) for x in X)<=1
    return 'three triples, unique four-side'

if __name__=='__main__':
    total=0
    for n in range(3,11):
        branches=Counter(classify(n,t) for t in shapes(n))
        print(n,sum(branches.values()),dict(branches))
        total+=sum(branches.values())
    print('Total unweighted shapes checked:',total)
