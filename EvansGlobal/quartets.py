"""Independent permutation check of the two quartet mixtures in Section 8.3.

All first and second laws use integer counts. The second experiment draws
two independent orders on the same sampled tree.
"""
from collections import Counter
from fractions import Fraction
from itertools import permutations, product
from math import factorial

LEFT = [(2,2), (3,3), (1,4)]
RIGHT = [(2,3), (1,3), (2,4)]
TREES = LEFT + RIGHT
ORDERS = tuple(permutations(range(4)))

def edges(p):
    x,y = p
    pendants = (1,1,x,y)
    assert 0 < x <= y and x+y < 7
    return [(a,{i}) for i,a in enumerate(pendants)]+[(7-x-y,{0,1})]

def span(T,S):
    return sum(length for length,side in T if S & side and S-side)

def records(p):
    T = edges(p)
    result = Counter(tuple(span(T,set(order[:k])) for k in (2,3,4))
                     for order in ORDERS)
    assert sum(result.values())==factorial(4)
    return result

def table(p):
    x,y = p
    cells = [(x+y,1)]*2
    for z in (x,y):
        cells += [(2,z),(8-z,1),(8-z,z),(8-z,1),(8-z,z)]
    return Counter((w,9-u,9) for w,u in cells)

def correction(p):
    x,y = p
    lengths = [1,1,x,y]
    half = Fraction(7-x-y,2)
    return sum((a+half==2)-(a==2) for a in lengths)

def doubled(L):
    return Counter({(u,v): L[u]*L[v] for u,v in product(L,repeat=2)})

def rank(columns):
    basis = {}
    for C in columns:
        v = {k:Fraction(x) for k,x in C.items() if x}
        while v:
            k = min(v)
            if k not in basis:
                basis[k] = v
                break
            w = basis[k]
            c = v[k]/w[k]
            for j,b in w.items():
                v[j] = v.get(j,0)-c*b
                if not v[j]:
                    del v[j]
    return len(basis)

def main():
    assert len(set(TREES))==6
    raw = {p:records(p) for p in TREES}
    for p,L in raw.items():
        assert L == table(p)+table(p)
    mixtures = [sum((raw[p] for p in A), Counter()) for A in (LEFT,RIGHT)]
    assert mixtures[0]==mixtures[1] and sum(mixtures[0].values())==72
    target = [sum(map(correction,A)) for A in (LEFT,RIGHT)]
    assert target==[1,0]
    print("Complete records counted on each side:", sum(mixtures[0].values()))
    print("Common histogram:", sorted(mixtures[0].items()))
    print("Sums of the x z^2 corrections:", target)
    first = rank(raw.values())
    second = rank([doubled(v) for v in raw.values()])
    print("One-order and two-order column ranks:",first,second)
    assert first==5 and second==6
    print("All quartet checks passed.")

if __name__=="__main__":
    main()

