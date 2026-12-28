"""An obstruction to padding all outside positions with pendants.
Both competing word computations below refer to the same tree.
"""
from collections import Counter
from itertools import permutations,combinations
from math import perm
from bench import canonical,pair,leaf
from protocol import masks,law
from recover import recover,direct

def run():
    two=pair(1,1)
    t=(1,(two,two))
    arms=[t]+[leaf()]*5
    ed=tuple(masks(arms))
    def loss(q,cap):
        return sum(v for s,v in ed if s.bit_count()<=cap and s&q==s)
    def collect(k,cap):
        out=Counter()
        for seq in permutations(range(9),k):
            q=0
            word=[]
            for a in seq:
                new=q|(1<<a)
                word.append(loss(new,cap)-loss(q,cap))
                q=new
            out[tuple(word)]+=1
        return out
    g2=collect(2,2)
    g2.subtract(collect(2,1))
    residual=collect(4,4)
    residual.subtract(collect(4,1))
    g4=collect(4,4)
    g4.subtract(collect(4,2))
    for w,v in g2.items():
        for pos in combinations(range(4),2):
            r=iter(w)
            key=tuple(next(r) if i in pos else 1 for i in range(4))
            residual[key]-=perm(9-2,4-2)*v
    residual.subtract(g4)
    totals=Counter()
    for w,c in residual.items():totals[sum(w)]+=c
    assert totals==Counter({4:24,5:-48,6:24})
    print('Naive lift minus true size-four contribution, by total drop:',{k:v for k,v in sorted(totals.items()) if v})
    cert,table=recover(law(9,ed))
    assert table==direct(arms)
    print('Two-window recovery agrees with direct subset spans.',cert)
if __name__=='__main__':run()
