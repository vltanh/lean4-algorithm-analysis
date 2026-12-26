"""Interpret Lean-exported program trees. Cross-check with exhaustive cuts/thresholds."""
from itertools import combinations
from random import Random
import sys, json
from collections import defaultdict, Counter

def expr(node,real=False):
    if node == 'zero': return lambda m: 0
    if node == 'one': return lambda m: 1
    (op,d), = node.items()
    if op == 'reg':
        key=real,d['x']
        return lambda m: m[key]
    if op == 'get':
        a,i=d['a'],expr(d['i'])
        return lambda m: m[real,a,i(m)]
    e=expr(d['e'],real)
    if op == 'pred': return lambda m:max(0,e(m)-1)
    if op == 'succ': return lambda m:e(m)+1
    assert op=='add'
    f=expr(d["e'"],real)
    return lambda m:e(m)+f(m)

def test(node):
    (op,d), = node.items()
    real=op=='realLt'
    e,f=expr(d['e'],real),expr(d["e'"],real)
    if op=='natEq': return lambda m:e(m)==f(m)
    assert op in ('realLt','natLt')
    return lambda m:e(m)<f(m)

def compile_tree(node):
    if node=='skip': return lambda m:1
    (op,d), = node.items()
    if op=='seq':
        p,q=compile_tree(d['P']),compile_tree(d['Q'])
        return lambda m:p(m)+q(m)
    if op=='cond':
        b,p,q=test(d['b']),compile_tree(d['P']),compile_tree(d['Q'])
        return lambda m:1+(p if b(m) else q)(m)
    if op=='loop':
        b,p=test(d['b']),compile_tree(d['P'])
        def loop(m):
            k=1
            while b(m):
                k+=p(m)+1
                if k>10000000: raise RuntimeError('step guard')
            return k
        return loop
    assert op in ('setNat','setReal','setNatArray','setRealArray')
    real='Real' in op
    e=expr(d['e'],real)
    if 'Array' in op:
        a,i=d['a'],expr(d['i'])
        def write(m):
            m[real,a,i(m)]=e(m)
            return 1
    else:
        key=real,d['x']
        def write(m):
            m[key]=e(m)
            return 1
    return write

pr,cap,fast,check,gprim,seeded,dij,sw,propagate=map(compile_tree,json.load(open(sys.argv[1],encoding='utf8')))
rng=Random(1992)
tot=Counter()
def memory():
    return defaultdict(lambda:rng.randrange(9,10**6))
def components(n,E,a):
    groups=[1<<i for i in range(n)]
    for x,y,w in E:
        if w>=a:
            z=groups[x]|groups[y]
            groups=[z if c&z else c for c in groups]
    return groups
def test_prim(n,E):
    m=memory()
    M=2*len(E)
    m[False,'M']=M
    m[False,'N']=n
    low=min([0]+[w for _,_,w in E])-1
    m[True,'low']=low
    for x in range(n): m[False,'head',x]=0
    for j,(x,y,w) in enumerate(E):
        for h,u,v in [(2*j,x,y),(2*j+1,y,x)]:
            m[False,'next',h]=m[False,'head',u]
            m[False,'head',u]=h+1
            m[False,'dst',h]=v
            m[True,'wt',h]=w
    k=pr(m)
    limit=293*M+250*n+92*n*max(0,n.bit_length()-1)+24
    assert k<=limit
    chosen=[]
    for v in range(n):
        r=m[True,'r',v]
        if r==low: continue
        u=m[False,'par',v]
        assert (u,v,r) in E or (v,u,r) in E
        chosen.append((u,v,r))
    assert len(chosen)==n-len(set(components(n,E,low)))
    for a in {w for _,_,w in E}|{low}:
        assert components(n,chosen,a)==components(n,E,a)
        tot['thresholds']+=1
    tot['prim']+=1
    tot['prim_steps']+=k
def test_graph(n,E):
    test_prim(n,[(x,y,w-4) for x,y,w in E])
    cuts={frozenset(i for i,(x,y,_) in enumerate(E) if ((S>>x)^(S>>y))&1)
          for S in range(1,1<<(n-1))}
    weight=lambda F:sum(E[i][2] for i in F)
    lam=min(map(len,cuts))
    for alg,t in [(cap,0),(fast,0)]+[(check,v) for v in sorted({1,max(lam-1,1),max(lam,1),lam+1})]:
        m=memory()
        m[False,'n']=n
        m[False,'m']=len(E)
        m[False,'k']=t
        for i,(u,v,c) in enumerate(E):
            m[False,'u',i]=u
            m[False,'v',i]=v
            m[True,'c',i]=c
        k=alg(m)
        F=frozenset(i for i in range(len(E)) if m[False,'F',i]==1)
        if alg==cap:
            assert F in cuts and m[True,'k']==weight(F)==min(map(weight,cuts))
            tot['capacitated']+=1
        elif alg==fast:
            assert F in cuts and m[False,'k']==len(F)==lam
            tot['fast']+=1
        else:
            assert (m[False,'answer']==1)==(t<=lam)
            if lam<=t: assert F in cuts and len(F)==lam
            tot['check']+=1
            if lam==t: tot['equality']+=1
        tot['cut_steps']+=k
    tot['inputs']+=1

test_prim(0,[])
test_prim(1,[(0,0,1)])
for n in range(2,6):
    pairs=list(combinations(range(n),2))
    for mask in range(1<<len(pairs)):
        E=[(x,y,rng.randint(1,7)) for j,(x,y) in enumerate(pairs) if mask>>j&1]
        test_graph(n,E)
for _ in range(400):
    n=rng.randint(2,9)
    E=[(*rng.sample(range(n),2),rng.randint(1,7)) for _ in range(rng.randint(0,5*n))]
    test_graph(n,E)

# Independent oracles for shortest paths, propagation, global cuts and generic Prim.
# The initial random cell values continue the same deterministic stream.
from fractions import Fraction
from math import inf

def flat(n,E):
    m=memory()
    m[False,'n']=n
    m[False,'M']=len(E)
    for i,(x,y,w) in enumerate(E):
        m[False,'U',i]=x
        m[False,'V',i]=y
        m[True,'wt',i]=w
    return m

def linked(n,E,seed):
    m=flat(n,E)
    m[False,'N']=n
    for i in range(n):
        m[False,'head',i]=0
        m[True,'seed',i]=seed[i]
    for i,(x,y,w) in enumerate(E):
        m[False,'next',i]=m[False,'head',x]
        m[False,'head',x]=i+1
        m[False,'dst',i]=y
    return m

def lg(n):
    return max(0,n.bit_length()-1)

def test_paths(n,E,S):
    m=flat(n,E)
    for i in range(n): m[False,'start',i]=int(i in S)
    k=dij(m)
    assert k<=303*len(E)+265*n+92*n*lg(n)+39
    W=max([0]+[w for _,_,w in E])
    D=1+(n+1)*W
    assert m[True,'D']==D
    # Floyd-Warshall. Minimize across all permitted starts only at the end.
    dist=[[0 if i==j else inf for j in range(n)] for i in range(n)]
    for u,v,w in E: dist[u][v]=min(dist[u][v],w)
    for z in range(n):
        for u in range(n):
            for v in range(n):
                dist[u][v]=min(dist[u][v],dist[u][z]+dist[z][v])
    for v in range(n):
        truth=min([D]+[dist[u][v] for u in S])
        assert m[True,'r',v]==truth
        if truth==D:
            tot['unreachable']+=1
            continue
        seen=set()
        while v not in S:
            assert v not in seen
            seen.add(v)
            u=m[False,'par',v]
            assert (u,v,m[True,'r',v]-m[True,'r',u]) in E
            v=u
    tot['dijkstra']+=1
    tot['dijkstra_steps']+=k
    starts=[rng.randint(-6,6) for _ in range(n)]
    z=linked(n,E,starts)
    assert seeded(z)<=293*len(E)+251*n+92*n*lg(n)+24
    for v in range(n):
        assert z[True,'r',v]==min(starts[u]+dist[u][v] for u in range(n))
    tot['seeded']+=1

    # Every arc offers the source key, independent of its weight.
    env=linked(n,E,starts)
    env.default_factory=lambda: 701
    assert propagate(env)<=293*len(E)+251*n+92*n*lg(n)+24
    for v in range(n):
        assert env[True,'r',v]==max(starts[u] for u in range(n) if dist[u][v]<inf)
    tot['maximum_seed']+=1

def test_sw(n,E):
    m=flat(n,E)
    k=sw(m)
    M=len(E)
    assert k<=3*n+4+sum(299*M+255*i+10*n+92*i*lg(i)+37 for i in range(2,n+1))
    assert k<=3*n+4+(n-1)*(299*M+265*n+92*n*lg(n)+37)
    assert all(m[False,'side',i] in (0,1) for i in range(n))
    side=sum(m[False,'side',i]<<i for i in range(n))
    assert 0<side<(1<<n)-1
    def cut(mask):
        return sum(w for u,v,w in E if mask>>v&1 and not mask>>u&1)
    assert cut(side)==m[True,'opt']==min(cut(z) for z in range(1,1<<(n-1)))
    tot['stoer_wagner']+=1
    tot['stoer_wagner_steps']+=k

def test_prim_generic(n,edges):
    low=min([0]+[w for x,y,w in edges])-1
    t=linked(n,edges,[low]*n)
    assert gprim(t)<=293*len(edges)+251*n+92*n*lg(n)+24
    forest=[]
    for y in range(n):
        w=t[True,'r',y]
        if w>low:
            edge=(t[False,'par',y],y,w)
            assert edge in edges
            forest.append(edge)
    assert len(forest)==n-len(set(components(n,edges,low)))
    for a in {w for _,_,w in edges}|{low}:
        assert components(n,edges,a)==components(n,forest,a)
    tot['generic_prim']+=1

for n in range(5):
    arcs=[(i,j) for i in range(n) for j in range(n) if i!=j]
    for b in range(1<<len(arcs)):
        E=[(i,j,(3*i+2*j+b)%5) for a,(i,j) in enumerate(arcs) if b>>a&1]
        masks=range(1<<n) if n<=3 else [(b^(b>>3))%16]
        for mask in masks:
            test_paths(n,E,{i for i in range(n) if mask>>i&1})

for n in range(2,6):
    pairs=list(combinations(range(n),2))
    for b in range(1<<len(pairs)):
        E=[]
        for a,(i,j) in enumerate(pairs):
            if b>>a&1:
                w=(3*i+2*j+b)%7
                E.extend([(i,j,w),(j,i,w)])
        test_sw(n,E)
        test_prim_generic(n,[(x,y,w-4) for x,y,w in E])

# Exact fractional lengths, self loops and parallel arcs. Each capacity in
# one direction can be split into two capacities on the reverse route.
for _ in range(250):
    n=rng.randint(2,8)
    E=[]
    for i in range(rng.randint(0,4*n)):
        u,v=rng.randrange(n),rng.randrange(n)
        w=Fraction(rng.randrange(9),3)
        E.extend([(u,v,w),(v,u,w/3),(v,u,2*w/3)])
    rng.shuffle(E)
    test_sw(n,E)
    test_paths(n,E[:len(E)//2],{v for v in range(n) if rng.randrange(3)==0})
print(json.dumps(dict(tot),indent=2,sort_keys=True))
