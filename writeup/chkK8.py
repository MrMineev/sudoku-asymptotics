# Rigorous version of chkK.py: Laurent series in x=1/m with exact rational coefficients and tracked truncation order.
# Computes  sum_{r<=4} kappa_r(H)/r!  restricted to all terms of total degree <= DMAX in E (H = N log phi - log psi in the
# variables E=e^{i theta}-1, independent entries with moments e_j = E_p E^j), split by total degree.
import sys, itertools
from math import comb, factorial
from flint import fmpq_poly, fmpq
P0=70
X=fmpq_poly([0,1])
def trunc(p,n):
    c=p.coeffs()
    return p if len(c)<=n else fmpq_poly(c[:n])
class L:  # x^v * (p + O(x^prec))
    __slots__=('v','p','prec')
    def __init__(s,v,p,prec=P0): s.v=v; s.p=trunc(p,prec); s.prec=prec
    def __mul__(a,b):
        if not isinstance(b,L): return L(a.v,a.p*b,a.prec)
        pr=min(a.prec,b.prec); return L(a.v+b.v,a.p*b.p,pr)
    __rmul__=__mul__
    def __add__(a,b):
        v=min(a.v,b.v); da=a.v-v; db=b.v-v
        pr=min(a.prec+da,b.prec+db)
        return L(v,a.p*X**da+b.p*X**db,pr)
    def __sub__(a,b): return a+b*fmpq(-1)
    def iszero(s): return s.p==0
    def absprec(s): return s.v+s.prec
    def coeff(s,k):  # coefficient of x^k, must be below truncation
        assert k<s.absprec(), (k,s.v,s.prec)
        i=k-s.v; c=s.p.coeffs()
        return c[i] if 0<=i<len(c) else fmpq(0)
    def val(s):
        c=s.p.coeffs()
        for i,a in enumerate(c):
            if a!=0: return s.v+i
        return None
def inv(p,n):  # 1/p mod x^n, p(0)=1
    q=fmpq_poly([1])
    k=1
    while k<n:
        k=min(2*k,n); q=trunc(q*(2-trunc(p*q,k)),k)
    return q
ZERO=L(0,fmpq_poly([0])); ONE=L(0,fmpq_poly([1]))
from functools import lru_cache
@lru_cache(None)
def ffm(r):     # (m)_r
    p=fmpq_poly([1])
    for i in range(r): p*=fmpq_poly([1,-i])
    return L(-r,p)
@lru_cache(None)
def iffm(r):    # 1/(m)_r
    return L(r,inv(ffm(r).p,P0))
@lru_cache(None)
def ffN(r):     # (N)_r, N=m^2
    p=fmpq_poly([1])
    for i in range(r): p*=fmpq_poly([1,0,-i])
    return L(-2*r,p)
@lru_cache(None)
def iffn(r):    # 1/(n)_r, n=m^3
    p=fmpq_poly([1])
    for i in range(r): p*=fmpq_poly([1,0,0,-i])
    return L(3*r,inv(p,P0))
@lru_cache(None)
def emom(j):    # E_p E^j = sum_r C(j,r)(-1)^(j-r) (m)_r/m^r
    p=fmpq_poly([0])
    for r in range(j+1):
        q=fmpq_poly([comb(j,r)*(-1)**(j-r)])
        for i in range(r): q*=fmpq_poly([1,-i])
        p+=q
    return L(0,p)
NN=L(-2,fmpq_poly([1]))
def canon(t):
    R=sorted({a for a,_ in t}); C=sorted({b for _,b in t}); best=None
    for pr in itertools.permutations(range(len(R))):
        ra={R[i]:pr[i] for i in range(len(R))}
        for pc in itertools.permutations(range(len(C))):
            ca={C[i]:pc[i] for i in range(len(C))}
            s=tuple(sorted((ra[a],ca[b]) for a,b in t))
            if best is None or s<best: best=s
    return best
def wphi(S):
    if len(set(S))<len(S) or len({a for a,_ in S})<len(S) or len({b for _,b in S})<len(S): return None
    return iffm(len(S))
def wpsi(S):
    rows={};cols={}
    for a,b in S: rows[a]=rows.get(a,0)+1; cols[b]=cols.get(b,0)+1
    x=iffn(len(S))
    for v in rows.values(): x=x*ffN(v)
    for v in cols.values(): x=x*ffN(v)
    return x
def cumul(t,w):   # sum over set partitions (-1)^(b-1)(b-1)! prod w(block), by the moment-cumulant recursion
    k=len(t); full=(1<<k)-1; W={}; Cm={}
    for S in range(1,full+1):
        if not S&1: continue
        Cm[S]=None
    def wv(S):
        if S not in W: W[S]=w(tuple(t[i] for i in range(k) if S>>i&1))
        return W[S]
    for S in sorted(Cm,key=lambda s:bin(s).count('1')):
        acc=wv(S); acc=ZERO if acc is None else acc
        sub=(S-1)&S
        while sub:
            if sub&1 and sub!=S:
                c=Cm[sub]; ww=wv(S^sub)
                if ww is not None and not c.iszero(): acc=acc-c*ww
            sub=(sub-1)&S
        Cm[S]=acc
    return Cm[full]
cache={}
def chat(t):
    if len(t)==1: return ZERO
    key=canon(t)
    if key not in cache: cache[key]=NN*cumul(key,wphi)-cumul(key,wpsi)
    return cache[key]
def setparts(lst):
    if not lst: yield []; return
    a=lst[0]
    for p in setparts(lst[1:]):
        yield [[a]]+p
        for i in range(len(p)): yield p[:i]+[[a]+p[i]]+p[i+1:]
def patterns(D):
    for cp in setparts(list(range(D))):
        if any(len(b)<2 for b in cp): continue
        c=len(cp)
        for rp in setparts(list(range(c))):
            for qp in setparts(list(range(c))):
                rid={x:i for i,b in enumerate(rp) for x in b}; cid={x:i for i,b in enumerate(qp) for x in b}
                cells=[(rid[x],cid[x]) for x in range(c)]
                if len(set(cells))<c: continue
                pos=[None]*D
                for x,b in enumerate(cp):
                    for i in b: pos[i]=cells[x]
                yield tuple(pos), ffm(len(rp))*ffm(len(qp))
def mom(t):
    cnt={}
    for d in t: cnt[d]=cnt.get(d,0)+1
    x=ONE
    for v in cnt.values(): x=x*emom(v)
    return x
def comps(D,r):
    if r==1:
        if D>=2: yield (D,)
        return
    for a in range(2,D-2*(r-1)+1):
        for rest in comps(D-a,r-1): yield (a,)+rest
PARTS={r:list(setparts(list(range(r)))) for r in range(1,5)}
DMAX=int(sys.argv[1])
tot={}   # by (D,r)
for D in range(2,DMAX+1):
    cl=[(r,c) for r in range(1,5) for c in comps(D,r)]
    acc={r:ZERO for r in range(1,5)}
    for pos,w in patterns(D):
        for r,c in cl:
            segs=[];o=0
            for a in c: segs.append(pos[o:o+a]); o+=a
            # joint cumulant of the monomials
            jc=ZERO
            for p in PARTS[r]:
                t=ONE*fmpq((-1)**(len(p)-1)*factorial(len(p)-1))
                for blk in p: t=t*mom(tuple(itertools.chain(*[segs[i] for i in blk])))
                jc=jc+t
            if jc.iszero(): continue
            term=w*jc
            den=factorial(r)
            for s in segs:
                term=term*chat(s); den*=factorial(len(s))
            acc[r]=acc[r]+term*fmpq(1,den)
    for r in range(1,5):
        tot[(D,r)]=acc[r]
        a=acc[r]
        print('D',D,'r',r,'val',a.val(),'absprec',a.absprec(),'coeffs x^-1..x^1:',[str(a.coeff(k)) for k in (-1,0,1)],flush=True)
S=ZERO
for a in tot.values(): S=S+a
print('TOTAL val',S.val(),'absprec',S.absprec(),' coefficients of m^1,m^0,m^-1:',[str(S.coeff(k)) for k in (-1,0,1)],' lower powers of x present:',[str(S.coeff(k)) for k in range(S.v,-1)])
S67=ZERO
for (D,r),a in tot.items():
    if D>=7: S67=S67+a
print('part with D>=7: val',S67.val(),'coeffs x^-1,0,1',[str(S67.coeff(k)) for k in (-1,0,1)])
