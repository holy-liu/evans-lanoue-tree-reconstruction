"""Independent small examples from complete deletion histories, and
larger center tests from the same observable summaries without factorial lists.
"""
from bench import *
from sys import argv

@lru_cache(None)
def shapes(k,cap):
    if not k:return ((),)
    out=[]
    for j in range(1,min(k,cap)+1):
        for entry in shapes(j,j-1) if j>1 else [()]:
            a=(1,entry)
            for rem in shapes(k-j,j):
                if not rem or j>size(rem[0]) or a>=rem[0]:
                    out.append((a,)+rem)
    return tuple(out)

def examples(n):
    yield from shapes(n,(n-1)//2)
    if n%2==0:
        for x,y in combinations_with_replacement(shapes(n//2,n//2-1),2):
            yield ((1,x),(1,y))

def paint(t,rng):
    s,kids=t
    return (rng.choice([1,1,2,3]),canonical([paint(u,rng) for u in kids]))

def test_small(top):
    rng=Random(411)
    total,successes,improved,checks=0,0,0,0
    for n in range(3,top+1):
        ns=0
        for arms in examples(n):
            ns+=1
            for idx in range(2):
                if idx:
                    arr=[paint(t,rng) for t in arms]
                    if len(arms)==2:arr=[(1,t[1]) for t in arr]
                else:arr=list(arms)
                arr=canonical(arr)
                records=law(n,tuple(masks(arr)))
                read=read_law(records)
                ref=measured(arr)
                assert read_features(*read[:4])==read_features(*ref)
                assert set(catalogue(*read[:4]))==set(catalogue(*ref))
                # Three independent ways to obtain the marked coefficient arrays.
                K=min(2,(n-1)//2)
                for z in (2,3):
                    exact_equation(n,arr,z,K)
                    from_record=project(n,read[-1],z,K)
                    assert projected_fast(arr,z,K)==from_record==observed_window(arr,z,K)
                    checks+=1
                total+=1
                k=min(K,1)
                c,r,sol=run(read,2,k)
                if sol:
                    successes+=1
                    assert Counter(arr)==sol
                base=read_features(*read[:4])
                _,rank0,_=eliminate(((t,catalogue_features(t,n),{}) for t in catalogue(*read[:4])),False)
                if sol and len(rank0)<c:improved+=1
        print('n',n,'shapes',ns,'cumulative instances',total,'full rank',successes,'rank improved to full',improved,flush=True)
    print('exact equation and window checks',checks,'at z = 2 and 3')
    print('No assertion failed. Only full-rank solutions were reported as recovered.')

def deep(h):
    a=chain(pair(1,3),h)
    b=chain(pair(2,2),h)
    return [a,b,a,b]

def test_deep(top):
    print('h, n, [candidate count, side-only rank, scalar rank, one-loss rank if needed, two-loss rank if needed]')
    for h in range(2,top+1):
        print('h',h,end=' ')
        sig=benchmark(deep(h),2)
        assert sig[-1]==sig[0]
if __name__=='__main__':
    if argv[1]=='small':test_small(int(argv[2]))
    elif argv[1]=='deep':test_deep(int(argv[2]))
    else:raise ValueError('Use small or deep, followed by a bound.')

