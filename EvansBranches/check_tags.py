"""Check the three-loss tagging formula with two identical cherries.
Recover the true ordered three pendant weights among the last three leaves
by using ONLY reversed losses and the initial recorded history in each row.
Also check the saturated-triple and autocorrelation polynomial identities.
"""
from collections import defaultdict, Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from random import Random
from functools import lru_cache

def recover_rows(obs,a,b,s):
    # obs normalizes by the 6 possible orders of each omitted triple.
    U=a+b+s
    out=Counter()
    # First-two antisymmetry at the least endpoint length is a nonzero pivot.
    c=next(iter(obs))
    cost=sum(c)-U
    pivot=Q(1+(a==b),6)
    total=(obs[a,b+s,cost]-obs[b+s,a,cost])/pivot
    if not total:return obs.copy()
    assert total>0 and cost>0
    def kernel(p):
        q=cost-p
        assert q>=0
        return Counter([(a,b+s,cost),(b,a+s,cost),
                        (a,p,b+s+q),(p,a,b+s+q),
                        (b,p,a+s+q),(p,b,a+s+q)])
    def deduct(h,p,count):
        for k,v in kernel(p).items():h[k]-=count*v/6
    residual=obs.copy()
    deduct(residual,cost,total)
    # K = R(X) - X. R reflects about the two known sums. Solve
    # by endpoint-ordered elimination on the signed measure.
    phi=Counter()
    for (i,j,k),v in residual.items():
        phi[k]+=3*v
        phi[i]-=3*v
    # Unknown p is the observed first loss in at least one order, or cost.
    vals=sorted({i for (i,j,k) in obs if i<=cost}|{cost})
    images=[a+s+cost,b+s+cost]
    from itertools import chain
    support=set(chain(vals,phi,(z-p for z in images for p in vals)))
    mat=[[Q(sum(z-p==y for z in images)-int(p==y)) for p in vals]+[Q(phi[y])]
         for y in sorted(support)]
    for i in range(len(vals)):
        j=next(j for j in range(i,len(mat)) if mat[j][i])
        mat[i],mat[j]=mat[j],mat[i]
        mat[i]=[v/mat[i][i] for v in mat[i]]
        for j in range(len(mat)):
            if i!=j and mat[j][i]:
                mat[j]=[x-mat[j][i]*y for x,y in zip(mat[j],mat[i])]
    assert all(not r[-1] for r in mat[len(vals):])
    sol={p:mat[i][-1]+total*(p==cost) for i,p in enumerate(vals)}
    assert all(v>=0 for v in sol.values()) and sum(sol.values())==total
    out=obs.copy()
    for p,v in sol.items():
        deduct(out,p,v)
        for t in permutations([a,b,p]):out[t]+=v/6
    return out

def check(pal,spacings,mid):
    a,b=sorted(pal)
    s=spacings[0]
    coords=[0]
    for d in spacings:coords.append(coords[-1]+d)
    I=coords[-1]
    left=[(0,a),(0,b)]
    right=[(I,a),(I,b)]
    interior=[(x,p) for x,group in zip(coords[1:-1],mid) for p in group]
    leaves=left+interior+right
    n=len(leaves)
    assert s==spacings[-1] and n>=7
    def w(X):
        z=[leaves[i][0] for i in X]
        return sum(leaves[i][1] for i in X)+max(z)-min(z)
    obs=defaultdict(Counter)
    truth=defaultdict(Counter)
    for rem in combinations(range(n),3):
        xs=set(range(n))-set(rem)
        # Rows indexed by (initial pair length, triple span, total loss).
        prefix=Counter()
        for i,j,k in permutations(xs,3):
            prefix[w([i,j]),w([i,j,k]),w(range(n))-w(xs)]+=1
        for order in permutations(rem):
            cur=set(range(n))
            drops=[]
            for i in order:
                u=w(cur)
                cur.remove(i)
                drops.append(u-w(cur))
            for r,m in prefix.items():
                obs[r][tuple(drops)]+=Q(m,6)
                truth[r][tuple(leaves[i][1] for i in order)]+=Q(m,6)
    for r in obs:
        sol=recover_rows(obs[r],a,b,s)
        assert sol==truth[r], (pal,spacings,mid,r,sol,truth[r])
    # Exact evaluations of two polynomial identities, using independent sums.
    for z,t in [(2,3),(3,2)]:
        E=z**a+z**b
        Ef=(z*t)**a+(z*t)**b
        M=sum(z**p for _,p in interior)
        A=sum((z*t)**p*t**x for x,p in interior)
        B=sum((z*t)**p*t**(I-x) for x,p in interior)
        H=sum(z**sum(leaves[l][1] for l in ids)*sum(t**w(pair) for pair in combinations(ids,2))
              for ids in combinations(range(n),3)
              if w(ids)-sum(leaves[l][1] for l in ids)==I)
        ends=left+right
        C=sum(z**sum(ends[i][1] for i in ids)*sum(t**(ends[i][1]+ends[j][1]+abs(ends[i][0]-ends[j][0])) for i,j in combinations(ids,2)) for ids in combinations(range(4),3))
        assert H-C-t**I*Ef**2*M==Ef*E*(A+B)
        X=A+Ef*(1+t**I)
        Y=B+Ef*(1+t**I)
        prod=sum(t**I*(z*t)**(2*p) for _,p in leaves)
        prod+=sum((z*t)**(p+q)*(t**(I+abs(x-y))+t**(I-abs(x-y))) for (x,p),(y,q) in combinations(leaves,2))
        assert X*Y==prod
    return len(obs)

if __name__=='__main__':
    rng=Random(910)
    count=0
    for i in range(36):
        pal=[rng.randrange(1,5),rng.randrange(1,5)]
        s=rng.randrange(1,4)
        d=[s,rng.randrange(1,4),rng.randrange(1,4),s]
        mid=[[rng.randrange(1,5)] for _ in range(3)]
        if i%3:mid[0].append(rng.randrange(1,5))
        count+=check(pal,d,mid)
    print('36 caterpillars,',count,'exact conditional rows. All three-loss and spine identities passed.')

