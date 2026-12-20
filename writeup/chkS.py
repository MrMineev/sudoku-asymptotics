# Exact Taylor coefficients of H = N log phi - log psi at theta=0:  c_B = N*kappa_phi(B) - kappa_psi(B)
# for every type of multiset B of k cells; prints the m-order of  (number of B containing a fixed cell) * c_B.
import sympy as sp, itertools, sys
from sympy.utilities.iterables import multiset_partitions
from sympy.functions.combinatorial.numbers import stirling
m=sp.symbols('m',positive=True); N=m**2; n=m**3
def ff(x,r):
    e=sp.Integer(1)
    for t in range(r): e*= (x-t)
    return e
def mom_phi(cells):       # E prod Y over multiset (indicators)
    D=set(cells)
    if len({a for a,_ in D})<len(D) or len({b for _,b in D})<len(D): return sp.Integer(0)
    return 1/ff(m,len(D))
def mom_psi(cells):
    cnt={}
    for c in cells: cnt[c]=cnt.get(c,0)+1
    keys=list(cnt); tot=sp.Integer(0)
    for js in itertools.product(*[range(1,cnt[k]+1) for k in keys]):
        coef=1
        for k,j in zip(keys,js): coef*=stirling(cnt[k],j,kind=2)
        rows={};cols={}
        for (a,b),j in zip(keys,js):
            rows[a]=rows.get(a,0)+j; cols[b]=cols.get(b,0)+j
        t=sp.Integer(coef)
        for v in rows.values(): t*=ff(N,v)
        for v in cols.values(): t*=ff(N,v)
        tot+=t/ff(n,sum(js))
    return tot
def cum(cells,mom):
    k=len(cells); tot=sp.Integer(0)
    for p in multiset_partitions(list(range(k))):
        t=sp.Integer((-1)**(len(p)-1)*sp.factorial(len(p)-1))
        for blk in p: t*=mom(tuple(cells[i] for i in blk))
        tot+=t
    return tot
def canon(cells):
    best=None
    R=sorted({a for a,_ in cells}); C=sorted({b for _,b in cells})
    for pr in itertools.permutations(range(len(R))):
        for pc in itertools.permutations(range(len(C))):
            t=tuple(sorted((pr[R.index(a)],pc[C.index(b)]) for a,b in cells))
            if best is None or t<best: best=t
    return best
def order(e):
    e=sp.cancel(sp.together(e))
    if e==0: return None
    nu,de=sp.fraction(e)
    return sp.degree(nu,m)-sp.degree(de,m)
K=int(sys.argv[1])
for k in range(2,K+1):
    types=set()
    grid=[(a,b) for a in range(k) for b in range(k)]
    for B in itertools.combinations_with_replacement(grid,k):
        types.add(canon(B))
    worst=-99; rows_=[]
    for B in sorted(types):
        r=len({a for a,_ in B}); c=len({b for _,b in B})
        kphi=cum(B,mom_phi); kpsi=cum(B,mom_psi)
        o1=order(N*kphi); o=order(N*kphi-kpsi)
        tot=None if o is None else o+r+c-2
        rows_.append((tot,o,o1,r,c,B))
        if tot is not None: worst=max(worst,tot)
    print('k=',k,'types',len(types),'worst order of sum_{B ni j}|c_B| : m^',worst)
    for t in sorted(rows_,key=lambda x:-(x[0] if x[0] is not None else -99))[:6]:
        print('   total',t[0],' c_B order',t[1],' N*kappa_phi order',t[2],' rows,cols',t[3],t[4],t[5])
