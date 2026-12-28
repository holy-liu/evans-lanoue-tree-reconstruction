"""Exact synthetic observation, candidate catalogue, linear dual, and reconstruction.
Integer lengths for execution, doubled when a central edge is bisected.
"""
from centered import *

def law(n,ed):
    """Counts of all complete deletion words under permutations, without labels."""
    full=(1<<n)-1
    loss=[sum(s for a,s in ed if a&q==a or ((full^a)&q)==(full^a)) for q in range(full)]
    levels={0:{():1}}
    for _ in range(n-1):
        nxt=defaultdict(Counter)
        for q,records in levels.items():
            rem=full^q
            while rem:
                b=rem&-rem
                rem-=b
                k=q|b
                cost=loss[k]-loss[q]
                for w,c in records.items():nxt[k][w+(cost,)]+=c
        levels=nxt
    out=Counter()
    for a in levels.values():out.update(a)
    assert sum(out.values())==factorial(n)
    return out

def read_law(records):
    n=len(next(iter(records)))+1
    L=sum(next(iter(records)))
    # D[j] is weighted by j!, with the history written in reverse.
    D=defaultdict(Counter)
    prefixes=Counter()
    for w,c in records.items():
        assert len(w)==n-1 and sum(w)==L
        loss=[0]
        for a in w:loss.append(loss[-1]+a)
        for r in range(n):
            prefixes[w[:r]]+=Q(c,factorial(n-r))
            if r:
                hi=sum((-1)**k*comb(r,k)*loss[r-k] for k in range(r+1))
                D[n-r][w[r:]]+=Q(c*hi,factorial(r))
    D={i:dict(+d) for i,d in D.items() if any(d.values())}
    assert all(v.denominator==1 for v in prefixes.values())
    tips=Counter({w[0]:int(c) for w,c in prefixes.items() if len(w)==1})
    assert sum(tips.values())==n
    return n,L,D,tips,dict(prefixes)

def matches(t,D):
    return all(t[0]*m<=D.get(w,0) for w,m in local(t).items())

def canonical(items):
    return tuple(sorted(items,key=lambda t:(size(t),t),reverse=True))

def catalogue(n,L,D,tips):
    """No hidden shape used. Generate all possible sides from the dual supports."""
    options=[]
    allarms=[]
    info={}
    top=n//2 if n%2==0 and n//2 in D else (n-1)//2
    balanced=(2*top==n)
    for p,c in tips.items():
        t=(p,())
        options.append(t)
        info[t]=Counter({p:1})
    if not balanced:allarms=list(options)
    for k in range(2,top+1):
        if k not in D:continue
        assert n-k in D
        starts=set(map(sum,D[k]))
        ends=set(L-sum(u) for u in D[n-k])
        new=[]
        available=sorted(options,key=lambda t:(size(t),t),reverse=True)
        def extend(rest,items,cost,counts,j):
            if rest==0:
                if cost not in starts:return
                for u in sorted(ends):
                    s=u-cost
                    if s<=0:continue
                    if 2*k==n and 2*s*factorial(k)!=sum(D[k].values()):continue
                    typ=(s,tuple(items))
                    if not matches(typ,D[k]):continue
                    if 2*k==n:
                        if s%2:raise ValueError('Double the edge scale')
                        typ=(s//2,tuple(items))
                    new.append(typ)
                    info[typ]=counts.copy()
                return
            if cost>=max(starts):return
            for l in range(j,len(available)):
                u=available[l]
                if size(u)>rest:continue
                more=counts+info[u]
                if not more<=tips:continue
                extend(rest-size(u),items+[u],cost+total(u),more,l)
        extend(k,[],0,Counter(),0)
        assert new
        options.extend(new)
        if not balanced or k==top:allarms.extend(new)
    return tuple(allarms)

def catalogue_features(t,n):
    out=Counter()
    for f in sides((t,)):
        i=size(f)
        s=f[0]*(2 if 2*i==n else 1)
        for w,c in local(f).items():
            out['D',i,w]+=s*c
        out['E',i,total(f)-f[0]+s]+=s
        if not f[1]:out['p',s]+=1
    return dict(out)

def read_features(n,L,D,tips):
    v=Counter()
    for j in D:
        if 2*j>n:continue
        for w,c in D[j].items():v['D',j,w]=c
        for w,c in D[n-j].items():v['E',j,L-sum(w)]+=Q(c,factorial(n-j))
    for p,c in tips.items():v['p',p]=c
    return dict(v)

def columns(data,z,K,extra=True):
    n,L,D,tips,pre=data
    arms=catalogue(n,L,D,tips)
    a=project(n,pre,z,K)
    rhs,make=prepare(n,L,a,z,K)
    if extra:rhs.update({(-1,key):v for key,v in read_features(n,L,D,tips).items()})
    cols=[]
    for t in arms:
        m,r=make(t)
        if extra:m.update({(-1,key):v for key,v in catalogue_features(t,n).items()})
        # target for every positive z. Unknown constant 1 is common.
        cols.append((t,m,{(size(t),t):1}))
    return cols,rhs

def run(data,z,K,extra=True,verify=True):
    cols,rhs=columns(data,z,K,extra)
    count,pivot,bad=eliminate(cols,False)
    if bad:return count,len(pivot),None
    solved=solve(pivot,rhs)
    answer={t:int(v) for (k,t),v in solved.items()}
    if verify:
        assert all(r.denominator==1 and r>0 for r in solved.values())
        assert sum(v*size(t) for t,v in answer.items())==data[0]
        assert sum(v*total(t) for t,v in answer.items())==data[1]
    return count,len(pivot),answer

def simulate(arms):
    arms=canonical(arms)
    n=sum(map(size,arms))
    ed=tuple(masks(arms))
    data=read_law(law(n,ed))
    n,L,D,tips,pre=data
    tb,known=columns(data,2,0)
    for t in arms:
        col=next(y for u,y,r in tb if u==t)
        plus(known,col,-1)
    assert not known
    return data

