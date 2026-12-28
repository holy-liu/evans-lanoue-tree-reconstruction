"""Independent check of the cubic and marked-pendant identities.
Uses the joint laws indexed by prefixes and the forced last leaf.
The comparison values on the right sides are taken directly from edges.
"""
from screen import trees,cuts
from collections import Counter
from itertools import combinations
from math import comb
from fractions import Fraction as F
from functools import lru_cache

def test(tree,n):
    both=[]
    full=(1<<n)-1
    tips=[0]*n
    for x,l in cuts(tree):
        both.extend([(x,l),(full^x,l)])
        if x.bit_count()==1:tips[x.bit_length()-1]=l
    assert min(tips)>0
    L=sum(w for x,w in both)//2
    @lru_cache(None)
    def W(a):
        return sum(l for x,l in both if a&x and a&~x)//2
    # t are the number of arrivals among the n-1 leaves before the forced last.
    # The coefficients below are expanded from (1-q)^t q^(n-1-t).
    coef=Counter()
    for i in range(n):
        for a in range(full+1):
            if a>>i&1:continue
            t=a.bit_count()
            missing=L-W(a) if a else 2*L
            for r in range(t+1):
                coef[n-1-t+r]+=tips[i]**2*missing*comb(t,r)*(-1)**r
    B=[0]
    P=sum(p*p for p in tips)
    for j in range(n):
        Sj=sum(w for x,w in both if x.bit_count()==j)
        B.append(coef[j]-P*Sj+B[j])
        exact=sum(w*sum(tips[i]**2 for i in range(n) if x>>i&1) for x,w in both
                  if x.bit_count()==j+1)
        assert B[-1]==exact
    sizes=[x.bit_count() for x,w in both if 1<x.bit_count()<n-1]
    if not sizes:return None
    b=min(sizes)
    # Given the omitted b-set, average the first and final deletion losses over
    # the possible leaves removed first and last, including ordinary b-sets.
    K=F(0)
    for ids in combinations(range(n),b):
        q=sum(1<<i for i in ids)
        c=full^q
        for i in ids:
            K+=F((W(c|(1<<i))-W(c))**3-(L-W(full^(1<<i)))**3,b)
    sides=[(x,w) for x,w in both if x.bit_count()==b]
    delta=sum(w*((L-W(full^x))**2-W(x)**2) for x,w in sides)
    M3=(2*b*K-6*B[b]-3*delta)/(2*b-3)
    assert M3==sum(w**3 for x,w in sides)
    M1=sum(w for x,w in sides)
    M2=sum(w*w for x,w in sides)
    assert (M1**3-3*M1*M2+2*M3==0)==(len(sides)<=2)
    assert (M1*M3==M2**2)==(len({w for x,w in sides})==1)
    W.cache_clear()
    return b

if __name__=='__main__':
    totals=Counter()
    for n in range(4,8):
        for tr in trees(n):totals[test(tr,n)]+=1
    print('Exact marks passed for',sum(totals.values()),'trees. Minimum internal side sizes:',dict(totals))

