"""Exact checks for the adjacent windows. No external packages.
Run with python -B check_windows.py. A labels-only decoder, given the actual
pendant inventory, observable block sizes and the windows of deletion losses.
"""
from collections import Counter, defaultdict
from itertools import combinations_with_replacement,permutations
from math import factorial,prod
from random import Random

def graph(groups,singles):
    # Split masks for one hub with a pendant bundle on each of its neighbours.
    pend=list(singles)
    stems=[]
    for w,b in groups:
        m=((1<<len(b))-1)<<len(pend)
        pend.extend(b)
        stems.append((m,w))
    return pend,stems

def observations(groups,singles,k):
    # Generate the window independently by exact span differences.
    p,s=graph(groups,singles)
    n=len(p)
    full=(1<<n)-1
    cuts=[(1<<i,w) for i,w in enumerate(p)]+s
    W={full:sum(w for b,w in cuts)}
    def span(a):
        if a not in W:W[a]=sum(w for b,w in cuts if a&b and a&~b)
        return W[a]
    hist=Counter()
    for order in permutations(range(n),k):
        rec=[]
        a=full
        for v in order:
            b=a^(1<<v)
            rec.append(span(a)-span(b))
            a=b
        hist[tuple(rec)]+=1
    return hist

def baseline(known,inventory,k):
    missing=inventory.copy()
    for w,b in known: missing.subtract(b)
    assert min(missing.values())>=0
    p,s=graph(known,list(missing.elements()))
    hist=Counter()
    for order in permutations(range(len(p)),k):
        rec=[]
        a=0
        for v in order:
            a|=1<<v
            rec.append(p[v]+sum(w for b,w in s if b&(1<<v) and a&b==b))
        hist[tuple(rec)]+=1
    return hist

def recover(k,inventory,short,long):
    # R is the first k-1 losses. x is the announced last mark, y the outsider.
    def residual(R,x,y):
        return (inventory[y]-R.count(y))*short[R+(x,)]-long[R+(x,y)]
    def contrast(R,x,y):
        return residual(R,x,y)-residual((x,)+R[1:],R[0],y)
    choices=sorted(inventory)
    signals={h[-1] for h in short if short[h]>0}
    # A positive jump can cancel in the short window. All individual
    # shifted values still occur in the actual k-window. Caller retains
    # these keys, including coefficients that became zero or negative.
    signals.update(h[-1] for h in short)
    found=Counter()
    def add(B,s,c):
        factor=prod(factorial(z) for z in Counter(B).values())
        assert c>=0 and c%factor==0
        if c: found[s,B]=c//factor
    for B in combinations_with_replacement(choices,k):
        if B[0]==B[-1]:continue
        y=B[-1]
        for x in signals:
            if x>y:add(B,x-y,contrast(B[:-1],x,y))
    for y in choices:
        for x in signals:
            if x<=y:continue
            # The swapped entry is the negative baseline coefficient.
            off=(y,)*(k-1)+(x,)
            diag=-factorial(k-1)*sum(c for (_,b),c in found.items() if b==off)
            add((y,)*k,x-y,contrast((y,)*(k-1),x,y)+diag)
    return found

def check(groups,singles):
    groups=[(s,tuple(sorted(b))) for s,b in groups]
    n=sum(len(b) for s,b in groups)+len(singles)
    inventory=Counter(graph(groups,singles)[0])
    known=[]
    sizes=sorted(set(len(b) for s,b in groups))
    for k in sizes:
        assert 2*k+2<=n
        def diff(r):
            obs=observations(groups,singles,r)
            obs.subtract(baseline(known,inventory,r))
            return obs
        result=recover(k,inventory,diff(k),diff(k+1))
        truth=Counter((s,b) for s,b in groups if len(b)==k)
        assert result==truth,(groups,singles,result,truth)
        known.extend(result.elements())
    return len(sizes)

if __name__=='__main__':
    rng=Random(1993)
    examples=[
        ([(1,[1,2]),(1,[1,2]),(1,[1,1])],[]),
        ([(2,[1,1]),(1,[1,3]),(3,[2,2])],[2,2]),
        ([(1,[1,1,1]),(1,[1,1,2]),(2,[1,2])],[]),
        ([(3,[2,3]),(1,[1,1,1]),(3,[1,1,1])],[1]),
        ([(1,[1,2,2,3]),(1,[1,1,1,1]),(2,[2,2])],[])]
    for _ in range(35):
        lens=rng.choice(([2,2,2],[2,2,2,2],[2,3,3],[3,3,3],[2,2,3]))
        arr=[(rng.randint(1,4),[rng.randint(1,3) for i in range(k)]) for k in lens]
        singles=[rng.randint(1,4) for i in range(max(0,2*max(lens)+2-sum(lens)))]
        examples.append((arr,singles))
    print(len(examples),'trees,',sum(check(a,b) for a,b in examples),'block-size layers recovered exactly')

