"""Compare the rooted centroid coefficients from the mixed interval formula
with direct subset enumeration. Use squares for z so that half-edge
exponents remain exact. Also check the narrow range extension on words.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations,permutations
from math import factorial,perm
from functools import lru_cache
from screen import trees,cuts

def test(n,edges):
    full=(1<<n)-1
    oriented=[(s,v) for mask,v in edges for s in (mask,full^mask)]
    sds=[(s,v) for s,v in oriented if 2*s.bit_count()<n]
    half=[(s,v) for s,v in oriented if 2*s.bit_count()==n]
    assert len(half) in (0,2)
    levels=sorted({s.bit_count() for s,v in sds if s.bit_count()>=2})
    if not levels:return (0,0)
    b,m=levels[0],levels[-1]
    uniform=len({v for s,v in sds if s.bit_count()==1})==1
    low=next((i for i in levels if m-i<b),m) if uniform else m
    @lru_cache(None)
    def loss(q,j):
        return sum(v for s,v in sds if s.bit_count()<=j and q&s==s)
    def word(seq,j):
        q=w=0
        ans=[]
        for i in seq:
            q|=1<<i
            new=loss(q,j)
            ans.append(new-w)
            w=new
        return tuple(ans)
    def span(q):
        return sum(v for s,v in edges if q&s and q&~s)
    L=sum(v for s,v in edges)
    stored={}
    for j in levels:
        raw=Counter()
        direct=Counter()
        for seq in permutations(range(n),j):
            mask=sum(1<<i for i in seq)
            obs=word(seq,j)
            assert sum(obs)==L-span(full^mask)
            raw[obs]+=1
            raw[word(seq,low-1 if j>=low else j-1)]-=1
            direct[obs]+=1
            direct[word(seq,j-1)]-=1
        if j>low:
            p=next(v for s,v in sds if s.bit_count()==1)
            for i,g in stored.items():
                if i<low:continue
                for r,val in g.items():
                    for slots in combinations(range(j),i):
                        it=iter(r)
                        key=tuple(next(it) if l in slots else p for l in range(j))
                        raw[key]-=val*perm(n-i,j-i)
        assert raw==direct
        stored[j]={r:v for r,v in raw.items() if v}
    for t in (2,3):
        z=t*t
        corr=Counter()
        corr[1]=sum(z**v-1 for s,v in sds if s.bit_count()==1)
        for j,g in stored.items():
            for r,v in g.items():
                for k in range(1,j+1):
                    corr[k]+=Q(v*z**sum(r[-k:]),factorial(k)*factorial(j-k))
        U=Counter()
        halves=Counter()
        root=Counter()
        for q in range(1,full+1):
            k=q.bit_count()
            U[k]+=z**span(q)
            halves[k]+=sum(z**span(q) for mask,w in half if mask&q==q)
            root[k]+=t**(sum(2*w for mask,w in sds if mask&q)+sum(w for mask,w in half if mask&q))
        for k in range(1,n+1):
            got=U[k]+corr[k]
            if half:got+=(t**half[0][1]-1)*(halves[k]+corr[k])
            assert got==root[k],(n,edges,t,k,got,root[k])
    return (1,int(low<m))

if __name__=='__main__':
    total=multi=0
    for n in range(5,10):
        for k,tree in enumerate(trees(n)):
            if k%({5:1,6:1,7:8,8:75,9:1750}[n]):continue
            ed=list(cuts(tree))
            for weights in [ed,[(s,1 if s.bit_count()==1 else v) for s,v in ed]]:
                a,b=test(n,weights)
                total+=a
                multi+=b
    # j=3,4,5 internal levels, with a common pendant length and a
    # balanced edge. The chain of nested sizes gives overlapping charges.
    ed=[(1<<i,2) for i in range(12)]
    ed.extend([(7,2),(15,1),(31,2),(63,1),(7<<6,1),(7<<9,1)])
    a,b=test(12,ed)
    assert a==b==1
    print(total+a,'tree tests with strict cuts,',multi+b,'multi-level tests. All word lifts and centroid coefficients passed at z=4,9.')
