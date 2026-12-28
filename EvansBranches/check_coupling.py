"""Exact checks for the asymmetric and proportional two-cherry case.
No enumeration result in this file is a proof for arbitrary edge lengths.
"""
from collections import Counter, defaultdict
from itertools import combinations, permutations
from random import Random
from fractions import Fraction as Q


def run(p,h,gaps,middle):
    q=p+h
    z0=0
    pts=[(0,p),(0,p)]
    for s,group in zip([2*h]+gaps,middle):
        z0+=s
        pts.extend((z0,r) for r in group)
    I=z0+h
    pts.extend([(I,p),(I,q)])
    n=len(pts)
    ids=set(range(n))
    A=(0,1)
    B=(n-2,n-1)
    def span(sub):
        coords=[pts[i][0] for i in sub]
        return max(coords)-min(coords)+sum(pts[i][1] for i in sub)
    full=span(ids)
    suffix={}
    for i,j in permutations(range(n),2):
        s=span(ids-{i})
        suffix[i,j]=(full-s,s-span(ids-{i,j}))
    vals={r for _,r in pts}|{x for row in suffix.values() for x in row}
    mark={x:x**2+3*x+2 for x in vals}
    E1=sum(mark[r] for _,r in pts)
    E2=sum(mark[r]*mark[s] for (_,r),(_,s) in combinations(pts,2))
    HA,HB,P,raw,sign=(Counter() for _ in range(5))
    mix=defaultdict(Counter)
    for i,j in combinations(range(n),2):
        w=span([i,j])
        rest=ids-{i,j}
        HA[w]+=set(A)<=rest
        HB[w]+=set(B)<=rest
        P[w]+=mark[pts[i][1]]*mark[pts[j][1]]
        mix[w][tuple(sorted([pts[i][1],pts[j][1]]))]+=1
        y1=sum(mark[suffix[l,i][0]] for l in rest)
        sq=sum(mark[suffix[l,i][0]]**2 for l in rest)
        obs=Counter(suffix[l,m] for l,m in permutations(rest,2))
        raw[w]+=E2-E1*y1+sq+sum(Q(v,2)*mark[a]*mark[b] for (a,b),v in obs.items())
        sign[w]+=obs[p,p+2*h]-obs[p+2*h,p]
    a,b,c=mark[p],mark[q],mark[p+2*h]
    for w in P:
        assert sign[w]==2*HA[w]+HB[w]
        assert P[w]==raw[w]+HA[w]*(a*a-a*c)+HB[w]*(a*b-Q(a*c+b*b,2))
        assert P[w]==raw[w]+sign[w]*(a*b-Q(a*c+b*b,2))+HA[w]*(a-b)**2
    assert mix[I+p+q][p,p]==0 and mix[I+p+q][p,q]==2
    for t in [Q(2),Q(1,2),Q(3)]:
        C=sum(t**(r-p+x) for x,r in pts)
        D=sum(t**(r-p+I-x) for x,r in pts)
        e=t**h
        def evaluate(tag,z):
            return sum(v*z**(w-2*p)*tag[a]*tag[b] for w,row in mix.items() for (a,b),v in row.items())
        plain=evaluate({r:1 for _,r in pts},t)
        rev=evaluate({r:t**(2*(r-p)) for _,r in pts},1/t)
        diag=sum(t**(2*(r-p)) for _,r in pts)
        assert C*D==t**I*(diag+plain+rev)
        def poly(hist):
            return sum(t**(w-2*p)*v for w,v in hist.items())
        assert poly(HA)==plain-1-2*(C-2)
        assert poly(HB)==plain-e-(1+e)*(D-1-e)
        assert poly(sign)==2*poly(HA)+poly(HB)
        L={r:sum(t**x for x,s in pts if s==r) for _,r in pts}
        R={r:sum(t**(I-x) for x,s in pts if s==r) for _,r in pts}
        M=sum(v*mark[r] for r,v in L.items())*sum(v*mark[r] for r,v in R.items())
        check=t**I*sum(mark[r]**2 for _,r in pts)
        for w,row in mix.items():
            for (r,s),v in row.items():
                u=w-r-s
                check+=v*mark[r]*mark[s]*(t**(I+u)+t**(I-u))
        assert M==check
    return len(P)


if __name__=='__main__':
    rng=Random(219)
    rows=0
    for i in range(120):
        p,h=rng.randint(1,4),rng.randint(1,4)
        k=rng.randint(3,6)
        pool=[p,p+h,p+2*h,1,3,5,7,9,14]
        mid=[[rng.choice(pool) for _ in range(rng.randint(1,2))] for _ in range(k)]
        rows+=run(p,h,[rng.randint(1,4) for _ in range(k-1)],mid)
    print('120 resonant caterpillars,',rows,'distance rows. Suffix corrections, pair products and endpoint identities passed.')
