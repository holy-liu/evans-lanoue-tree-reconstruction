"""Exact tests of the two-stage cut and balanced-pair formulas, Sections 15-17.
Run with Python >= 3.10. No use of floating point or external dependencies.
"""
from check import *
from functools import lru_cache
from itertools import combinations_with_replacement
from math import factorial as fac

def join(f,g,e):return ((e,tuple(f)),(0,tuple(g)))

@lru_cache(256)
def rooted(f,k):
    """Truth from edge masks, scaled by binom(n,k), leaving n-k leaves."""
    n=count(f)
    V=spans(f,True)
    dp={(1<<n)-1:Counter({():1})}
    for _ in range(k):
        nextdp=defaultdict(Counter)
        for b,w in dp.items():
            a=b
            while a:
                m=a&-a
                a-=m
                d=V[b]-V[b-m]
                q=nextdp[b-m]
                for word,c in w.items():q[word+(d,)]+=c
        dp=nextdp
    y=Counter()
    for w in dp.values():acc(y,Q(1,fac(k)),w)
    assert total(y)==comb(n,k)
    return y

def split(w,k,after=None):
    """A sum over k-fold deletions, split into a prefix and a suffix law.
    Input is weighted by n! as in check.reverse, output suffix by (n-k)!.
    """
    groups=defaultdict(Counter)
    for r,v in w.items():
        groups[r[:k]][r[k:]]+=Q(v,fac(k))
    if after is None:
        return Counter({u:total(p)/fac(len(next(iter(p)))+1) for u,p in groups.items()})
    ans=Counter()
    for u,p in groups.items():
        q=after(p)
        for t,v in q.items():plus(ans,(u,t),v)
    return ans

def shuffle(f,g):
    y=Counter()
    for (u,c),(v,d) in product(f.items(),g.items()):
        for p in sets(len(u)+len(v),len(u)):
            it=iter(u)
            jt=iter(v)
            w=tuple(next(it) if j in p else next(jt) for j in range(len(u)+len(v)))
            plus(y,w,Q(c*d,comb(len(w),len(u))))
    return y

def delta(w,e):
    q=w.copy()
    for r,v in w.items():plus(q,r[:-1]+(r[-1]+e,),-v)
    return q

def tensor(u,v):return Counter({(a,b):c*d for a,c in u.items() for b,d in v.items()})

def recover(d,f,g,a,e):
    """Inputs visible from the record only. d, f and g are the ordinary
    histograms on the full tree and the two halves, scaled by n!, h!, h!.
    """
    h=len(next(iter(f)))+1
    b=h-a
    S=split(d,b)
    for k in range(b+1):
        acc(S,-1,shuffle(split(f,k),split(g,b-k)))
    R=split(d,b,lambda v:observe(v,h))
    acc(R,-1,split(observe(d,h+b),b,lambda v:v))
    for m,k in [(f,g),(g,f)]:
        acc(R,-e,tensor(split(m,b),k))
    Z=Counter()
    for (u,_),v in R.items():plus(Z,u,Q(v,fac(h)))
    acc(Z,-e,S)
    partial=Counter()
    while Z:
        u=min(Z,key=sum)
        v=Z.pop(u)
        assert v>0,(u,v)
        partial[u]=v
        plus(Z,u[:-1]+(u[-1]+e,),v)
    return S,R,partial

def marked(d,a):
    """Alternating marked-leaf selector, output weighted by (n-a)!."""
    assert a>1
    y=Counter()
    for w,c in d.items():
        for j in range(a):
            plus(y,(w[j],w[a:]),Q(c*(-1)**(a-j-1)*comb(a-1,j),fac(a-1)))
    return y

def heightlaw(t):
    v=spans(t,True)
    return Counter(v[2**j] for j in range(count(t)))

def readX(w,f,u,b):
    prev=[]
    for k in range(b):
        y=split(w,k)
        for j in range(k):
            acc(y,-1,shuffle(prev[j],split(f,k-j)))
        prev.append(y)
    return Counter({w+(u-sum(w),):Q(c,b) for w,c in prev[-1].items()})

def examine(F,G,e,cnt):
    h=count(F)
    assert h==count(G)
    a=max(map(size,F+G))
    b=h-a
    if a<b:return
    d=reverse(join(F,G,e))
    f,g=reverse(F),reverse(G)
    S,R,Ts=recover(d,f,g,a,e)
    cnt['balanced pairs']+=1
    if a==b:cnt['median edge']+=1
    if f==g:cnt['identical ordinary halves']+=1
    if f==g and heightlaw(F)!=heightlaw(G):cnt['same law distinct depths']+=1
    ans=Counter()
    trace=Counter()
    weighted=Counter()
    tag=Counter()
    parts=[]
    for L,K in [(F,G),(G,F)]:
        for j,(t,C) in enumerate(L):
            if size(L[j])!=a:continue
            X=L[:j]+L[j+1:]
            H=join(X,K,e)
            u=sum(map(weight,X))
            P=rooted(X,b)
            z=delta(P,t)
            acc(ans,1,z)
            acc(trace,1,tensor(acc(times(e,z),t,delta(P,e)),reverse(K)))
            acc(weighted,t,P)
            parts.append((t,X))
            if a>=2:
                w=heightlaw(C)
                w1=Counter({s+t:v for s,v in w.items()})
                acc(tag,1,tensor(acc(w1,-1,w),reverse(H)))
                cnt['marked sides']+=1
            assert readX(reverse(H),reverse(K),u,b)==P
            cnt['prefix inferences']+=1
    assert S==ans,(F,G,S,ans)
    assert R==trace,(F,G,R,trace)
    assert Ts==weighted
    if a>=2:assert marked(d,a)==tag
    if a<=b or len(parts)!=2:return
    (t,X),(s,Y)=parts
    if t!=s:return
    J=join(X,Y,e)
    law=observe(times(Q(1,t),observe(d,h+b)),2*b)
    acc(law,-1,observe(d,2*b))
    assert law==times(2*t,reverse(J))
    pure=times(2*fac(b),norm(observe(law,b)))
    assert pure==reverse(X)+reverse(Y)
    cnt['second cuts']+=1
    cnt[f'2b {">" if a<2*b else "=" if a==2*b else "<"} a']+=1
    if X!=Y:cnt['distinct small parts']+=1
    for xx,zz in [(1,2),(2,3)]:
        value=lambda tree,root=False:evaltree(tree,xx,zz,root)
        assert value(J)-value(X)-value(Y)+1==zz**e*(value(X,True)-1)*(value(Y,True)-1)

def main(mx):
    stats=Counter()
    rng=Random(2319)
    def paint(p):return node(rng.choice((1,1,2,3)),*map(paint,p[1]))
    a,b,c=tip(1),tip(2),tip(3)
    I=node(1,a,b)
    J=node(2,a,a)
    K=node(1,a,a,a)
    # Same unrooted laws, distinct profiles, also two different small parts,
    # the equality a=2b, and the median-edge case with a movable point.
    for f,g,e in [
         ((I,a),(I,b),2),((I,b),(J,a),1),
         ((K,a,b),(K,J),1),
         ((node(1,a,a,a,a),a,b),(node(1,a,a,a,a),node(1,a,a)),1),
         ((node(1,a,a),node(2,b,b)),(node(2,a,a),node(1,b,b)),1),
         ((node(2,a,b),node(1,c,c)),(node(3,a,b),c,c),2),
         ((node(1,a,b),a,b),(node(1,a,b),a,b),2),
         ((node(2,a,b,c),a),(node(1,a,a,c),b),1)]:
        examine(f,g,e,stats)
    print('targets',dict(stats),flush=True)
    for h in range(2,mx+1):
        for f,g in combinations_with_replacement(shapes(h,h-1),2):
            examine(f,g,1,stats)
            examine(tuple(map(paint,f)),tuple(map(paint,g)),rng.randrange(1,4),stats)
        print('through',2*h,'leaves',dict(stats),flush=True)

if __name__=='__main__':main(int(argv[1]) if len(argv)>1 else 4)

