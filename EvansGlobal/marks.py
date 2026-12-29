"""Checks on joint observations for equal-size arms and balanced pairs.
The recovering functions receive only complete record counts and specified marks.
The expected answers are computed independently from cut masks and subsets.
"""
from check import *
from itertools import combinations_with_replacement
from collections import defaultdict

def tagged_deletion(w,n,m,a,u,s,k):
    # First k losses of the whole tree. Then detect a surviving side
    # of size m and inside length a in the remaining record.
    rem=n-k-m
    assert rem>m and k<m
    bins=Counter()
    outside=Counter()
    for rec,p in w.items():
        loss=sum(rec[:k])
        plus(bins,loss,Q(p,factorial(n-k)*factorial(k)))
        if sum(rec[k+rem:])!=a:continue
        term=sum((-1)**(rem-j)*comb(rem,j)*sum(rec[k:k+j]) for j in range(1,rem+1))
        plus(outside,loss,Q(p*term,s*factorial(k)*factorial(m)*factorial(rem)))
    return bins,outside

def check_untouched(f,d,stats):
    m=max(map(size,f))
    A=[t for t in f if size(t)==m]
    n=count(f)
    if 2*m>=n:return
    for i,t in enumerate(A):
        a=weight(t)-t[0]
        if sum(weight(t0)-t0[0]==a for t0 in A)>1:continue
        qr=[]
        qo=[]
        for k in range(min(m,n-2*m)):
            T,O=tagged_deletion(d,n,m,a,weight(t),t[0],k)
            assert total(T)==comb(n,k) and total(O)==comb(n-m,k)
            qo.append(O)
            q=T.copy()
            for j in range(k):
                for x,y in product(qr[j],qo[k-j]):
                    plus(q,x+y,-qr[j][x]*qo[k-j][y])
            qr.append(q)
            expected=Counter(weight(t)-v for b,v in enumerate(spans((t,),True)) if b.bit_count()==m-k)
            assert q==expected,(t,k,q,expected)
            stats['untouched coefficients']+=1

def anchor_block(d,n,m,M,x,z,derivative=False):
    ans=Counter()
    assert n>2*m
    for w,v in d.items():
        if w[m-1]!=M:continue
        if not derivative:
            f=sum(comb(m-1,k)*x**k*z**sum(w[m-k-1:m-1]) for k in range(m))
        else:
            f=sum(comb(m-1,k)*k*x**(k-1)*z**sum(w[m-k-1:m-1]) for k in range(1,m))
        plus(ans,w[m:],Q(v*f,factorial(m-1)))
    return ans

def anchored(d,n,j,M,x,z):
    # Coordinates are in deletion order. The last j-1 losses add to W_j.
    y=0
    for w,v in d.items():
        if sum(w[n-j:])==j*M:
            for k in range(n-j+1):
                y+=Q(v*comb(n-j,k)*x**k*z**sum(w[n-j-k:n-j]),factorial(j)*factorial(n-j))
    return y

def individual(t,M,x,z,derivative=False):
    V=spans((t,),True)
    res=0
    for i in range(size(t)):
        if V[1<<i]!=M:continue
        for b,l in enumerate(V):
            if b&(1<<i):
                k=b.bit_count()-1
                if derivative:
                    if k:res+=k*x**(k-1)*z**(l-M)
                else:res+=x**k*z**(l-M)
    return res

def value(d,x,z):
    return sum(c*x**k*z**w for (k,w),c in induced(d).items())

def height(t):
    return t[0]+max((height(u) for u in t[1]),default=0)

def deep(f,d,stats):
    m=max(map(size,f))
    n=count(f)
    r=sum(size(t)==m for t in f)
    if r<3:return
    A=tuple(t for t in f if size(t)==m)
    R=tuple(t for t in f if size(t)<m)
    M=max(map(height,f))
    assert M==max(max(w[:m]) for w in d)
    if any(height(t)==M for t in R):return
    assert max(max(w[:m-1]) for w in d)<M
    u=sum(height(t)==M for t in A)
    stats['deep cases']+=1
    for x,z in [(1,2),(3,2)]:
        G=[individual(t,M,x,z) for t in A]
        GO=anchor_block(d,n,m,M,x,z)
        assert total(GO)==sum(G)*factorial(n-m)
        expected=Counter()
        for i in range(r):
            acc(expected,G[i],reverse(tuple(sorted(R+A[:i]+A[i+1:]))))
        assert expected==GO
        F=[evaltree((t,),x,z,True) for t in A]
        B=evaltree(R,x,z,True)
        if u>=2:
            dto=peel(d,n,m,r-u)
            C=prod(t[0] for t in A if height(t)<M)
            P=prod(v for v in G if v)
            assert anchored(dto,n-(r-u)*m,u,M,x,z)==C*B*P
            stats['active products']+=1
        if u==r:
            g1=anchor_block(d,n,m,M,x,z,True)
            P1=sum(individual(t,M,x,z,True)*prod(G[a] for a in range(r) if a!=i)
                   for i,t in enumerate(A))
            assert anchored(g1,n-m,r-1,M,x,z)==B*P1
            stats['derivative products']+=1
        if R:continue
        if len({weight(t)-t[0] for t in A})==r:
            q=observe(GO,m)
            for i,t in enumerate(A):
                val=sum(c for w,c in q.items() if sum(w)==weight(t)-t[0])/factorial(m)
                exp=sum(G[j]*(t[0]+(sum(a[0] for a in A)-t[0]-A[j][0] if r==3 else 0))
                        for j in range(r) if i!=j)
                assert val==exp
                stats['labeled deep rows']+=1
        s=A[0][0]
        if any(t[0]!=s for t in A):continue
        for k in range(2,r+1):
            law=times(Q(1,s**(r-k)),peel(d,n,m,r-k))
            assert anchored(law,k*m,k,M,x,z)==sum(prod(G[i] for i in K) for K in sets(r,k))
            if k==3:
                q=sum(G[i]*G[j]*F[t] for i,j in sets(r,2) for t in range(r) if t!=i and t!=j)
                assert anchored(law,3*m,2,M,x,z)==q
            stats['elementary anchor rows']+=1
        # Eq. (14). Apply k markers G then remove further unmarked arms.
        marked=d
        for k in range(r-1):
            row={}
            for j in range(2,r-k+1):
                law=peel(marked,n-k*m,m,r-k-j)
                law=times(Q(1,s**(r-k-j)),law)
                pure=times(Q(1,s*(2 if j==2 else 1)),observe(law,m))
                v=value(law,x,z)-value(pure,x,z)+(j-1)*total(law)/factorial(j*m)
                for j0 in range(2,j):v-=comb(r-k-j0,j-j0)*row[j0]
                row[j]=v
            expected=sum(prod(G[i] if i in J else F[i]-1 for i in range(r)) for J in sets(r,k))
            assert row[r-k]==expected
            stats['interpolation rows']+=1
            if k<r-2:marked=times(Q(1,k+1),anchor_block(marked,n-k*m,m,M,x,z))

def high(f,g,e,stats):
    h=count(f)
    assert h==count(g)
    n=2*h
    full=((e,f),(0,g))
    d=reverse(full)
    halves=times(Q(1,e),observe(d,h))
    assert halves==reverse(f)+reverse(g)
    depth=[]
    for a in [f,g]:
        L=spans(a,True)
        depth.append(Counter(L[2**j] for j in range(h)))
    H=max(map(max,depth))
    lhs=Counter()
    for w,c in d.items():
        for i in range(h):
            plus(lhs,(w[i],w[h:]),Q(c*(-1)**(h-1-i)*comb(h-1,i),factorial(h-1)))
    rhs=Counter()
    for j,t in enumerate([f,g]):
        for w,c in reverse(t).items():
            for u,mul in depth[1-j].items():
                plus(rhs,(u+e,w),c*mul)
                plus(rhs,(u,w),-c*mul)
    assert lhs==rhs
    stats['balanced depth records']+=1
    def calc(d,n):
        a=Counter()
        for w,c in d.items():
            for k in range(1,min(h+1,n)):
                if w[n-k-1]>H:plus(a,(k,sum(w[n-k:]),w[n-k-1]),Q(c,factorial(n-k-1)*factorial(k)))
        return a
    obs=acc(calc(d,n),-1,calc(halves,h))
    truth=Counter()
    goal=Counter()
    for j,t in enumerate([f,g]):
        R,U=spans(t,True),spans(t)
        for b in range(1,1<<h):
            for a,v in depth[1-j].items():
                i=e+a+R[b]-U[b]
                if i>H:plus(truth,(b.bit_count(),U[b],i),v)
            plus(goal,(b.bit_count(),U[b],R[b]-U[b]),1)
    assert obs==truth
    if depth[0]==depth[1]:
        diff=Counter()
        while obs:
            k,v,r=max(obs)
            x=r-e-H
            assert x>=0
            c=obs[k,v,r]/depth[0][H]
            plus(diff,(k,v,x),c)
            for u,t in depth[0].items():
                if e+u+x>H:plus(obs,(k,v,e+u+x),-c*t)
        assert diff==goal
        stats['equal depth inversions']+=1

def main(mx):
    s=Counter()
    rng=Random(963)
    def paint(t):return node(rng.choice((1,1,2,3)),*map(paint,t[1]))
    a=node(1,tip(1),tip(2))
    b=node(2,tip(1),tip(1))
    c=node(3,tip(1),tip(1))
    d=node(1,tip(1),tip(1))
    e=node(1,tip(2),tip(2))
    for f in [(a,a,e),(a,b,c),(a,a,a,a),(e,a,d,a),(d,d,a,a,tip(1)),
              (a,a,a,tip(1)),(a,a,a,d,d),(a,b,c,tip(1),tip(1)),(a,b,node(3,tip(1),tip(2))),
              (node(1,a,tip(1)),node(2,tip(1),tip(1),tip(2)),tip(1),tip(1))]:
        f=tuple(sorted(f))
        deep(f,reverse(f),s)
        check_untouched(f,reverse(f),s)
    h=(node(1,tip(2),tip(3)),tip(3),tip(2))
    g=(node(1,tip(1),tip(2)),tip(4),tip(3))
    high(h,g,1,s)
    print('Selected cases',dict(s),flush=True)
    for n in range(4,mx+1):
        for f0 in shapes(n,(n-1)//2):
            if max(map(size,f0))<2:continue
            for f in (f0,tuple(sorted(map(paint,f0)))):
                w=reverse(f)
                check_untouched(f,w,s)
                deep(f,w,s)
        if n%2==0:
            for f,g in combinations_with_replacement(shapes(n//2,n//2-1),2):
                high(f,g,1,s)
                high(tuple(map(paint,f)),tuple(map(paint,g)),rng.randint(1,3),s)
        print(n,dict(s),flush=True)
if __name__=='__main__':
    main(int(argv[1]))
