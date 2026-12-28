"""Order law -> certificate for the centroid polynomial, using exact arithmetic.
The input is a dictionary mapping reverse loss tuples to multiplicities.
All lengths in the input are integers. The mathematical identity is real-weighted.
"""
from protocol import *
from math import factorial

def aggregate(t):
    """Sum of telescoping corrections in an arm, including every pendant."""
    result={}
    for part in sides((t,)):
        plus(result,target(part))
    return result

def recover(records,depth=1,bases=(2,)):
    # Double the coordinates so a balanced central edge can be bisected.
    if not records or not all(all(type(x)==int and x>0 for x in w) for w in records):
        raise ValueError('Use positive integral losses. Scale rational data first.')
    data=read_law({tuple(2*x for x in w):c for w,c in records.items()})
    n,L,D,tips,prefixes=data
    if sum(records.values())!=factorial(n) or n<3:
        raise ValueError('Expected permutation counts for n >= 3.')
    if not 0<=depth<n/2:raise ValueError('Tail length must be smaller than n/2.')
    byarm={}
    obs={}
    for z in bases:
        if type(z)!=int or z<2:raise ValueError('Use integer evaluations at least two.')
        block,facts=columns(data,z,depth)
        obs.update(facts)
        for t,col,_ in block:byarm.setdefault(t,{}).update(col)
    if not byarm:raise ValueError('At least one test value is needed.')
    count,pivots,failures=eliminate(((t,v,aggregate(t)) for t,v in byarm.items()),False)
    report={'leaves':n,'columns':count,'rank':len(pivots),'unresolved':len(failures)}
    if failures:return report,None
    correction=solve(pivots,obs)
    # Construct U directly from marginal counts. Exponents use the original scale.
    poly=Counter({(0,0):1})
    for w,c in prefixes.items():
        j=len(w)
        poly[n-j,L-sum(w)]+=Q(c,factorial(j))
    plus(poly,correction)
    assert all(q>0 and q.denominator==1 for q in poly.values())
    for k in range(n+1):assert sum(q for (j,length),q in poly.items() if j==k)==comb(n,k)
    return report,{(k,Q(a,2)):int(q) for (k,a),q in poly.items()}

def direct(arr):
    n=sum(map(size,arr))
    edges=tuple(masks(arr))
    ret=Counter()
    for selected in range(1<<n):
        ret[selected.bit_count(),sum(s for a,s in edges if a&selected)]+=1
    return ret

if __name__=='__main__':
    from bench import pair,leaf,chain,canonical
    from verify import examples
    from random import Random
    from verify import paint
    rng=Random(672)
    checked=0
    for n in range(3,9):
        for arr in examples(n):
            if len(arr)==2:
                arr=[(1,paint(t,rng)[1]) for t in arr]
            else:arr=[paint(t,rng) for t in arr]
            words0=law(n,tuple(masks(arr)))
            report,reconstructed=recover(words0)
            assert reconstructed==direct(arr),report
            checked+=1
    print(checked,'full coefficient tables recovered from the deletion law and verified by independent subset sums.')
    arr=[chain(pair(1,3),3),chain(pair(2,2),3),pair(1,2)]
    report,reconstructed=recover(law(8,tuple(masks(arr))))
    assert reconstructed==direct(arr)
    print('Example:',report,'nonzero coefficients',len(reconstructed))

