"""Centroid inversion with a selected set and an ordered disjoint deletion tail.
Exact arithmetic. The solver never accesses shape or hidden weights after observation.
"""
from mixed import *
from math import comb, prod

def tailwords(mask,limit,loss):
    out=Counter()
    def visit(chosen,w):
        out[w]+=1
        if len(w)==limit:return
        rem=mask^chosen
        while rem:
            b=rem&-rem
            rem-=b
            visit(chosen|b,w+(loss[chosen|b]-loss[chosen],))
    visit(0,())
    return out

def lift(n,ed,z,K,rooted,fixed_words=False):
    # j = number omitted including the ordered tail, ed oriented outwards.
    full=(1<<n)-1
    if rooted:
        loss=[sum(s for a,s in ed if a&q==a) for q in range(1<<n)]
    else:
        loss=[sum(s for a,s in ed if a&q==a or (full^a)&q==full^a) for q in range(1<<n)]
    tail_loss=loss if not fixed_words else [sum(s for a,s in ed if a&q==a) for q in range(1<<n)]
    ans=[{} for _ in range(n+1)]
    for q in range(1<<n):
        if not rooted and q==full:continue
        h=z**loss[q]
        plus(ans[q.bit_count()],tailwords(q,K,tail_loss),h)
    return ans

def series_product(a,b,m,K):
    c=[{} for _ in range(m+1)]
    for i,u in enumerate(a[:m+1]):
        for j,v in enumerate(b[:m+1-i]):
            if u and v:plus(c[i+j],mul(u,v,K))
    return c

def series_log(a,m,K):
    # Euler derivative of log, using division with leading coefficient one.
    assert a[0]=={():1}
    c=[{} for _ in range(m+1)]
    for i in range(1,m+1):
        if i<len(a):plus(c[i],a[i],i)
        for j in range(1,min(i,len(a))):
            plus(c[i],mul(c[i-j],a[j],K),-1)
    return c

def ordinary(a):
    return tuple(x.get((),0) for x in a)

def add_series(a,b,mult=1):
    for x,y in zip(a,b):plus(x,y,mult)
    return a

def flatten(a,z):
    return {(z,i,w):v for i,row in enumerate(a) for w,v in row.items()}

def observed(n,ed,z,K):
    # Only the unrooted word law is required. Convert the records into Q.
    dist=unrooted(n,ed,n-1)
    return project(n,dist,z,K)

def project(n,dist,z,K):
    a=[Counter() for i in range(n)]
    for w,c in dist.items():
        j=len(w)
        for t in range(min(j,K)+1):
            a[j][w[:t]]+=Q(c,factorial(j-t))*z**sum(w)
    return [dict(w) for w in a]

def prepare(n,L,a,z,K):
    assert K*2<n and len(a)==n
    # The marginal ordered deletion series through K
    V={w:Q(v,z**sum(w)) for j in range(K+1) for w,v in a[j].items() if len(w)==j}
    E=series_log(a,n-1,K)
    rhs=flatten([{w:j*v for w,v in q.items() if j} for j,q in enumerate(a)],z)
    def make(t):
        k=size(t)
        assert k*2<=n
        ee=tuple(masks((t,)))
        b=lift(k,ee,z,K,True)
        free=lift(k,ee,z,K,False,True)
        # r on the arm is evaluated with the same directed length normalization.
        # Both series are only needed for nonempty selected sets here.
        totaloutside=z**(L-total(t))
        ex=quotient(V,words(t),K)
        d=[{} for _ in range(n)]
        for j in range(k):
            diff=plus(dict(b[j]),free[j],-1)
            plus(d[n-k+j],mul(diff,ex,K),totaloutside)
        log=series_log(b,n-1,K)
        # Q * logder(b) + D * logder(Q) - Euler(D)
        v=series_product(a,log,n-1,K)
        add_series(v,series_product(d,E,n-1,K))
        for i in range(1,n):plus(v[i],d[i],-i)
        return flatten(v,z),flatten(d,z)
    return rhs,make

def solve_rank(block,obs):
    return solve(block,obs)

def centered_from_solution(a,sol,z,n):
    return add_series([dict(u) for u in a],[{w:v for (zz,j,w),v in sol.items() if zz==z and j==i} for i in range(n)])

def from_masks(n,ed):
    # A six-line generation of the observations for synthetic tests.
    # Split a balanced edge into two half edges for the centroid target.
    full=(1<<n)-1
    return tuple((v,s if 2*v.bit_count()<n else s//2) for a,s in ed for v in (a,full^a) if 2*v.bit_count()<=n)

def exact_equation(n,arms,z,K):
    assert sum(size(t) for t in arms)==n
    ed=tuple(masks(arms))
    L=sum(s for a,s in ed)
    a=lift(n,ed,z,K,False)[:n]
    b=lift(n,ed,z,K,True)[:n]
    rhs,make=prepare(n,L,a,z,K)
    corr=flatten(b,z)
    plus(corr,flatten(a,z),-1)
    for t in arms:
        v,d=make(t)
        plus(rhs,v,-1)
        plus(corr,d,-1)
    assert not rhs and not corr

