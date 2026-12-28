from protocol import *
from random import Random
def leaf(p=1):return p,()
def pair(a,b,s=1):return s,canonical([leaf(a),leaf(b)])
def chain(t,h):
    while size(t)<h:t=1,canonical([t,leaf()])
    return t
def random_arm(n,rng):
    w=[leaf(rng.choice([1,1,2,2,3])) for _ in range(n)]
    while len(w)>1:
        rng.shuffle(w)
        count=min(len(w),rng.choice([2,2,2,2,3]))
        p=canonical(w[:count])
        w=w[count:]+[(rng.choice([1,1,2]),p)]
    return w[0]

def measured(arr):
    # Direct synthetic values of the observable j-side measures.
    # Above half, only the final length is used. For a bisected central
    # edge collect the two orientations with their common full weight.
    D=defaultdict(Counter)
    tips=Counter()
    n=sum(map(size,arr));L=sum(map(total,arr))
    for t in sides(arr):
        s=t[0];j=size(t)
        if j==1:tips[s]+=1
        if 2*j==n:
            s*=2
        else:
            D[n-j][(L-total(t),)]+=factorial(n-j)*s
        for w,c in local(t).items():D[j][w]+=s*c
    return n,L,D,tips

def observed_window(arr,z,K):
    n=sum(map(size,arr))
    return lift(n,tuple(masks(arr)),z,K,False)[:n]

def fit(data,a,z,K,mode=2):
    n,L,D,tips=data
    arms=catalogue(n,L,D,tips)
    rhs,make=prepare(n,L,a,z,K)
    aux=read_features(n,L,D,tips)
    if mode==0:rhs={}
    rhs.update({(-1,key):v for key,v in aux.items()})
    def gen():
        for t in arms:
            v=make(t)[0] if mode else {}
            v.update({(-1,key):h for key,h in catalogue_features(t,n).items()})
            yield t,v,{(size(t),t):1}
    count,table,bad=eliminate(gen(),False)
    sol=None
    if not bad:sol={t:v for (j,t),v in solve(table,rhs).items()}
    return count,len(table),sol

def audit(arr,K=2,rec=False,detail=True):
    arr=canonical(arr)
    data=measured(arr)
    n,L,D,tips=data
    z=2
    a0=observed_window(arr,z,0)
    ncol,r,sol=fit(data,a0,z,0,0)
    if sol:assert sol==Counter(arr)
    sig=[ncol,r]
    if rec:
        read=read_law(law(n,tuple(masks(arr))))
        assert read[:2]==data[:2]
        assert read_features(*read[:4])==read_features(*data)
        assert catalogue(*read[:4])==catalogue(*data)
    for k in range(1+min((n-1)//2,K)):
        a=a0 if not k else observed_window(arr,z,k)
        if rec:
            assert project(n,read[-1],z,k)==a
            count,r2,sol2=run(read,z,k)
            if sol2:assert sol2==Counter(arr)
        _,r,ans=fit(data,a,z,k)
        sig.append(r)
        if ans:assert ans==Counter(arr)
        if r==ncol:break
    if detail:print(n,sig,[printed(t) for t in arr],flush=True)
    return sig

def projected_fast(arr,z,K):
    # Direct rooted child enumeration and a separation by whether the
    # selected sample meets one arm or two or more. No use of Euler equations.
    n=sum(map(size,arr))
    branch=[lift(size(t),tuple(masks((t,))),z,K,True) for t in arr]
    # State counts by number of arms hit by selected leaves (capped at two).
    ways=[[{():1}]+[{} for _ in range(n-1)]]+[[{} for _ in range(n)] for _ in range(2)]
    free=[{} for _ in range(n)]
    for t,b in zip(arr,branch):
        j=size(t)
        freepart=lift(j,tuple(masks((t,))),z,K,False,True)[:j]
        blank=[{} for _ in range(j)]+[b[j]]
        hit=b[:j]
        a=series_product(ways[0],blank,n-1,K)
        c=series_product(ways[1],blank,n-1,K)
        add_series(c,series_product(ways[0],hit,n-1,K))
        h=series_product(ways[2],b,n-1,K)
        add_series(h,series_product(ways[1],hit,n-1,K))
        free=add_series(series_product(free,blank,n-1,K),series_product(ways[0],freepart,n-1,K))
        ways=[a,c,h]
    return add_series(ways[2],free)

def benchmark(arr,depth=2,full=False):
    arr=canonical(arr)
    data=measured(arr)
    z=2;n=data[0]
    a=projected_fast(arr,z,0)
    ncol,r,sol=fit(data,a,z,0,0)
    sig=[ncol,r]
    if sol:assert sol==Counter(arr)
    for k in range(depth+1):
        a=projected_fast(arr,z,k)
        if n<=12 and k<=2:assert a==observed_window(arr,z,k)
        c,r,ans=fit(data,a,z,k)
        sig.append(r)
        if ans:assert ans==Counter(arr)
        if c==r and not full:break
    print(n,sig,flush=True)
    return sig

