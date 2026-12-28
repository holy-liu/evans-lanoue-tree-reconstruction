"""Exact shuffle log derivative of complete and partial deletion records.
A side is (stem length, tuple of child sides). All coefficients are integers.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from math import factorial
from itertools import permutations, combinations, combinations_with_replacement
from fractions import Fraction as Q

def plus(dst,src,scale=1):
    for k,v in src.items():
        t=dst.get(k,0)+scale*v
        if t:dst[k]=t
        else:dst.pop(k,None)
    return dst

@lru_cache(None)
def slots(a,b):
    return list(combinations(range(a+b),a))

@lru_cache(maxsize=120000)
def shuf(u,v):
    if not u:return {v:1}
    if not v:return {u:1}
    ans=Counter()
    for p in slots(len(u),len(v)):
        a,b=iter(u),iter(v)
        ans[tuple(next(a) if i in p else next(b) for i in range(len(u)+len(v)))]+=1
    return dict(ans)

def mul(x,y,m,skip=False):
    out={}
    bylen=defaultdict(list)
    for v,d in y.items():
        if not skip or v:bylen[len(v)].append((v,d))
    for u,c in x.items():
        for j in range(m+1-len(u)):
            for v,d in bylen[j]:
                plus(out,shuf(u,v),c*d)
    return out

def quotient(x,y,m):
    # y has constant term one
    assert y.get(())==1
    a={k:v for k,v in x.items() if len(k)<=m}
    for j in range(m):
        block={k:v for k,v in a.items() if len(k)==j}
        if block:plus(a,mul(block,y,m,True),-1)
    return a

def elog(b,m):
    return quotient({w:len(w)*v for w,v in b.items() if w and len(w)<=m},b,m)

@lru_cache(None)
def size(t):return sum(map(size,t[1])) or 1
@lru_cache(None)
def total(t):return t[0]+sum(map(total,t[1]))

@lru_cache(None)
def words(t):
    s,children=t
    if not children:return {():1,(s,):1}
    out={():1}
    for u in children:out=mul(out,words(u),size(t))
    return {w if len(w)<size(t) else w[:-1]+(w[-1]+s,):v for w,v in out.items()}

@lru_cache(maxsize=12000)
def column(t,m):
    if size(t)>m:return {}
    a=elog(words(t),m)
    for child in t[1]:plus(a,elog(words(child),m),-1)
    return a

def sides(f):
    for t in f:
        yield t
        yield from sides(t[1])

def masks(f,ofs=0):
    for t in f:
        yield ((1<<size(t))-1)<<ofs,t[0]
        yield from masks(t[1],ofs)
        ofs+=size(t)

def unrooted(n,ed,m):
    """All prefix histories by subset DP, merging equal records at each step."""
    full=(1<<n)-1
    span=[sum(s for a,s in ed if a&q and q&~a) for q in range(full+1)]
    levels={full:{():1}}
    out=Counter({():1})
    for _ in range(m):
        nxt=defaultdict(Counter)
        for q,records in levels.items():
            rem=q
            while rem:
                b=rem&-rem
                rem-=b
                k=q^b
                cost=span[q]-span[k]
                for w,c in records.items():nxt[k][w+(cost,)]+=c
        levels=nxt
        for a in levels.values():out.update(a)
    return dict(out)

@lru_cache(maxsize=12000)
def target(t):
    # (z^s-1)(F_t-1), recording the cardinality and exponent.
    j=size(t)
    out={}
    for w,v in words(t).items():
        if len(w)!=j:continue
        for k in range(1,j+1):
            z=sum(w[-k:])
            plus(out,{(k,z):v,(k,z-t[0]):-v})
    for (k,z),co in out.items():
        r=factorial(k)*factorial(j-k)
        assert co%r==0
        out[k,z]=co//r
    return out

def printed(t):
    return str(t[0])+('('+','.join(map(printed,t[1]))+')' if t[1] else '')

@lru_cache(None)
def forests(n,cap,alphabet):
    if not n:return ((),)
    a=[]
    for k in range(1,min(cap,n)+1):
        for f in (forests(k,k-1,alphabet) if k>1 else [()]):
            for s in alphabet:
                for v in forests(n-k,k,alphabet):
                    if not v or size(v[0])<k or (s,f)>=v[0]:
                        a.append(((s,f),)+v)
    return tuple(a)

@lru_cache(maxsize=12000)
def local(t):
    s,children=t
    j=size(t)
    return {w:v for w,v in unrooted(j,tuple(masks(children)),j-1).items() if len(w)==j-1}

def features(t,m,extra=2):
    s,ch=t
    j=size(t)
    v={(0,w):c for w,c in column(t,m).items()}
    if extra:
        for w,c in local(t).items():v[(1,j,w)]=c*s
        v[(2,j,total(t))]=s
        v[(3,j)]=s*s
        for u in sides(ch):
            key=(4,j,size(u),u[0] if size(u)==1 else 0)
            v[key]=v.get(key,0)+s*u[0]
    if extra>=2:
        # Pair statistic of disjoint and nested sides integrated over
        # a stricter cutoff is handled separately in the tests.
        if j==2:v[(5,j)]=s**3
    return v

def eliminate(rows,stop=True,relations=False):
    """Exact column elimination. ker(inputs) subset ker(outputs) iff
    every dependency reduces to zero also in the target block."""
    table={}
    failures=[]
    nc=0
    for ident,v,goal in rows:
        nc+=1
        v=dict(v); goal=dict(goal)
        rel={ident:Q(1)} if relations else {}
        while v:
            k=max(v)
            if k not in table:
                table[k]=(v,goal,rel)
                break
            w,h,p=table[k]
            c=-Q(v[k],w[k])
            for a,b in ((v,w),(goal,h),(rel,p)):
                if b:plus(a,b,c)
        if not v and goal:
            failures.append((rel,goal))
            if stop:break
    return nc,table,failures

def solve(block,obs):
    v=dict(obs)
    out={}
    while v:
        i=max(v)
        a,b,_=block[i]
        r=Q(v[i],a[i])
        plus(v,a,-r)
        plus(out,b,r)
    return out

