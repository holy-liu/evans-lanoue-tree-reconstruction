"""Independent finite checks of the surviving-branch formulas.
Python 3.10+. No external packages. Trees are sorted tuples of (stem, children).
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from math import comb, factorial, prod
from random import Random
from sys import argv

def tip(p): return p,()
def node(p,*args):return p,tuple(sorted(args))
@lru_cache(None)
def size(t):return max(1,sum(map(size,t[1])))
def count(f):return sum(map(size,f))
@lru_cache(None)
def weight(t):return t[0]+sum(map(weight,t[1]))
def cuts(f,start=0):
    for t in f:
        yield ((1<<size(t))-1)<<start,t[0]
        yield from cuts(t[1],start)
        start+=size(t)
def plus(d,k,v):
    if v:
        d[k]+=v
        if not d[k]:del d[k]
def acc(d,w,g):
    for x,c in g.items():plus(d,x,c*w)
    return d
def times(w,d):return acc(Counter(),w,d)
def total(d):return sum(d.values())
def norm(d):
    if not d:return d
    return times(Q(1,total(d)),d)
def spans(f,root=False):
    edges=tuple(cuts(f))
    return [sum(w for v,w in edges if v&b and (root or b&~v)) for b in range(1<<count(f))]
def marginal(f,root=False):
    return Counter((k.bit_count(),d) for k,d in enumerate(spans(f,root)))
def evaltree(f,x,z,root=False):
    return sum(x**k*z**d*v for (k,d),v in marginal(f,root).items())

@lru_cache(160)
def reverse(f):
    """From the edge cuts, enumerate the full law by subsets.
    Inputs with one arm and the empty forest are allowed. Output has mass n!.
    """
    n=count(f)
    if n<=1:return Counter({():1})
    L=spans(f)
    dp={0:Counter({():1})}
    for _ in range(n):
        nd=defaultdict(Counter)
        for b,w in dp.items():
            m=((1<<n)-1)^b
            while m:
                v=m&-m
                m^=v
                d=L[b|v]-L[b]
                dest=nd[b|v]
                if b:
                    for h,c in w.items():dest[(d,)+h]+=c
                else:dest[()]+=1
        dp=nd
    d=dp[(1<<n)-1]
    assert total(d)==factorial(n)
    return d

def observe(law,k,keep=lambda u:True):
    """D_k from permutation histories only. Includes a factor k!.
    The input has a factor n!. Keep is evaluated on the total loss.
    """
    d=Counter()
    for w,c in law.items():
        n=len(w)+1
        j=n-k
        assert 0<j<n
        a=0
        t=0
        for i,m in enumerate(w[:j],1):
            a+=m
            t+=a*comb(j,i)*(-1)**(j-i)
        if keep(a):plus(d,w[j:],Q(c*t,factorial(j)))
    return d

def induced(law):
    """Recover the polynomial of the ordinary marginal laws by suffix sums."""
    q=Counter()
    for w,c in law.items():
        n=len(w)+1
        plus(q,(0,0),Q(c,factorial(n)))
        for k in range(1,n+1):
            plus(q,(k,sum(w[n-k:])),Q(c,factorial(k)*factorial(n-k)))
    return q

def peel(law,n,m,k,u=None):
    for j in range(k):
        assert n>2*m
        n-=m
        law=observe(law,n,lambda t:u is None or t==u)
    return times(Q(1,factorial(k)),law)

def sets(n,k):return combinations(range(n),k)
def forest(A,R,K):return tuple(sorted(R+tuple(A[i] for i in K)))
def predicted(A,R,k,u=None):
    q=Counter()
    for J in sets(len(A),k):
        if u is None or all(weight(A[i])==u for i in J):
            remain=forest(A,R,[i for i in range(len(A)) if i not in J])
            acc(q,prod(A[i][0] for i in J),reverse(remain))
    return q

def samples(f,stats):
    f=tuple(sorted(f))
    n=count(f)
    m=max(map(size,f))
    assert 2*m<n and m>=2
    A=tuple(t for t in f if size(t)==m)
    R=tuple(t for t in f if size(t)<m)
    r=len(A)
    l=count(R)
    stem=[t[0] for t in A]
    U=set(map(weight,A))
    inv=[Q(1,s) for s in stem]
    P=prod(stem)
    data=reverse(f)
    assert induced(data)==marginal(f)
    # The side laws for individual whole lengths and for all removals.
    M={}
    for k in range(r+1):
        if n-k*m<=m:break
        q=peel(data,n,m,k)
        assert q==predicted(A,R,k)
        M[r-k]=times(Q(1,P),q)
        stats['peeling layers']+=1
        if k and len(U)>1:
            for u in U:
                assert peel(data,n,m,k,u)==predicted(A,R,k,u)
                stats['marked layers']+=1
    if l==0:
        M[0]=Counter({():1})
        M[1]=Counter()
        if len(U)==1:
            # Read the inverse-weighted mixture using the distinct start bins.
            u=next(iter(U))
            for w,c in observe(data,m).items():
                plus(M[1],w,Q(c,(u-sum(w))**2))
            expect=Counter()
            for c,t in zip(inv,A):acc(expect,c,reverse((t,)))
            assert M[1]==expect
        else:
            for c,t in zip(inv,A):acc(M[1],c,reverse((t,)))
    s0=next((s for s in stem if stem.count(s)>1),None)
    if 0<l<=m:
        if r==2 and len(U)>1:
            obs=Counter()
            for u in U: acc(obs,1,observe(times(factorial(m+l),norm(peel(data,n,m,1,u))),l))
            acc(obs,-1,observe(data,l))
            assert norm(obs)==norm(reverse(R))
            stats['two marked arms']+=1
        if s0 is not None:
            ans=Counter()
            for k in range(1,r+1):acc(ans,(-s0)**k,observe(M[k],l))
            rho=R[0][0] if len(R)==1 else 0
            assert ans==times(-rho-r*s0,reverse(R))
            M[0]=times(factorial(l),norm(ans))
            stats['last residuals by repeated stem']+=1
        else:
            M[0]=reverse(R)
    for x,z in [(1,2),(2,3),(-2,2)]:
        def val(law):
            return sum(x**j*z**d*e for (j,d),e in induced(law).items())
        H=[val(M[k]) if k or l else 1 for k in range(r+1)]
        F=[evaltree((a,),x,z,True) for a in A]
        V=[evaltree((a,),x,z) for a in A]
        B=evaltree(R,x,z,True)
        W=evaltree(R,x,z)
        assert H[0]==W
        assert H[1]==sum(c*(W+v-1+(B-1)*(a-1)) for c,v,a in zip(inv,V,F))
        for v in {0,2,-3,*(-Q(1,s) for s in stem)}:
            Z=P*sum(H[k]*v**(r-k) for k in range(r+1))
            val1=B*prod(a+v*s for a,s in zip(F,stem))
            val2=(W-B)*prod(1+v*s for s in stem)
            val3=sum((V[i]-F[i])*prod(1+v*stem[j] for j in range(r) if i!=j) for i in range(r))
            assert Z==val1+val2+val3
            if s0 and v==-Q(1,s0):assert Z==val1
            stats['product evaluations']+=1
    stats['unbalanced trees']+=1

def check_bal(f,g,e):
    A=((e,f),(0,g))
    h=count(f)
    assert h==count(g)
    data=reverse(A)
    d=observe(data,h)
    assert d==times(e,reverse(f)+reverse(g))
    for x,z in product([1,-1,2],[2,3]):
        lhs=evaltree(A,x,z)-evaltree(f,x,z)-evaltree(g,x,z)+1
        rhs=z**e*(evaltree(f,x,z,True)-1)*(evaltree(g,x,z,True)-1)
        assert lhs==rhs

def named_tests():
    def branch(a):
        if type(a)==int:return tip(a)
        return node(1,*map(branch,a))
    def pairs(f):
        h=Counter()
        for w,c in reverse(f).items():h[sum(w[-1:]),sum(w[-2:])]+=c
        return h
    f=(node(2,tip(1),tip(2)),node(1,tip(2),tip(3)),tip(1))
    g=(node(2,tip(1),tip(3)),node(1,tip(1),tip(2)),tip(2))
    assert marginal(f)==marginal(g)
    assert (pairs(f)[3,8],pairs(g)[3,8])==(4,0)
    print('Five leaves. Counts for W2 = 3 and W3 = 8 out of 120:',4,0)
    f=(branch((((2,2),1),2)),branch(((3,2,1),1)))
    g=(branch((((3,1),2),1)),branch(((2,2,1),2)))
    for i in range(2):
        assert reverse((f[i],))==reverse((g[i],))
        assert marginal((f[i],),True)!=marginal((g[i],),True)
    assert marginal(f)==marginal(g)
    assert (pairs(f)[3,8],pairs(g)[3,8])==(480,0)
    print('Eight leaves. Counts for W2 = 3 and W3 = 8 out of 40320:',480,0)
    check_bal(f[0][1],f[1][1],2)
    check_bal(g[0][1],g[1][1],2)
    # A highly symmetric three-arm tree and a repeated-length class of two
    # with one stem of a different length at equal whole length.
    a=node(1,tip(1),tip(2))
    b=node(2,tip(1),tip(1))
    t=node(1,tip(1),tip(1),tip(1))
    s=Counter()
    for F in [(a,b,a),(a,b,a,tip(2)),(a,b,a,tip(1),tip(1)),(t,t,t),
              (t,t,tip(2),tip(2)),(t,t,node(2,tip(1),tip(1))),
              (t,node(2,tip(1),tip(2),tip(1)),tip(1),tip(1)),
              (t,node(1,a,tip(2)),tip(2)),(t,tip(3),tip(4),tip(1),tip(2))]:
        samples(F,s)
    print('Selected cases',dict(s))

@lru_cache(None)
def shapes(n,cap):
    if not n:return ((),)
    out=[]
    for j in range(1,min(n,cap)+1):
        for forest0 in shapes(j,j-1) if j>1 else [()]:
            a=1,forest0
            for rem in shapes(n-j,j):
                if not rem or j>size(rem[0]) or a>=rem[0]:out.append((a,)+rem)
    return tuple(out)
def sweep(mx):
    rng=Random(77601)
    def paint(t):return node(rng.choice([1,1,2,3]),*map(paint,t[1]))
    s=Counter()
    for n in range(5,mx+1):
        for f in shapes(n,(n-1)//2):
            if max(map(size,f))==1:continue
            samples(f,s)
            samples(tuple(map(paint,f)),s)
        if n%2==0:
            for f,g in combinations(shapes(n//2,n//2-1),2):
                check_bal(tuple(map(paint,f)),tuple(map(paint,g)),2)
                s['balanced tests']+=1
        print(n,dict(s),flush=True)
if __name__=='__main__':
    named_tests()
    if len(argv)>1:sweep(int(argv[1]))

