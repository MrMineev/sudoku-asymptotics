"""Exact sixth-order correction for a stack. Python 3 + python-flint."""
from collections import Counter
from functools import cache
from itertools import permutations, product
from math import comb, factorial, prod
from flint import fmpq_mpoly_ctx, fmpq

R = fmpq_mpoly_ctx.get(("m","d","t"))
m,d,t = R.gens()
one = R.constant(1)
r = d+t
k = m-r
h = t*m
N = m*m
n = m*(N-h)

def ff(x,a):
    return prod((x-j for j in range(a)), start=one)

B = prod(ff(x,6) for x in (m,m-1,n))
scale = [B**j for j in range(7)]
def canonical(L):
    rows = sorted({i for i,j in L if i >= 0})
    cols = sorted({j for i,j in L})
    return min(tuple(sorted((a.get(i,-1),b[j]) for i,j in L))
               for p in permutations(range(len(rows))) for q in permutations(range(len(cols)))
               for a,b in [(dict(zip(rows,p)),dict(zip(cols,q)))])

def split(L):
    c = Counter(L)
    for counts in product(*(range(v+1) for v in c.values())):
        A,B1 = [],[]
        mult = 1
        for (e,v),u in zip(c.items(),counts):
            A.extend([e]*u)
            B1.extend([e]*(v-u))
            mult *= comb(v,u)
        yield tuple(A), tuple(B1), mult

@cache
def jet(L,model):
    # Derivative of a single normalized permanent, times B^len(L).
    if not L:
        return one
    a = len(L)
    rows = Counter(i for i,j in L)
    cols = Counter(j for i,j in L)
    if model == 'table':
        num = prod(ff(N if i>=0 else m*m*d,v) for i,v in rows.items())
        num *= prod(ff(N-h,v) for v in cols.values())
        den = ff(n,a)
    else:
        if max(cols.values())>1 or any(i>=0 and v>1 for i,v in rows.items()):
            return R.constant(0)
        num = ff(r-model,rows[-1])
        den = ff(m-model,a)
    return (B/den)*scale[a-1]*num

@cache
def logjet(L,model):
    z = jet(L,model)
    for A,C,u in split(L[1:]):
        if C:
            z -= u * logjet(canonical(L[:1]+A),model)*jet(C,model)
    return z

@cache
def H(L):
    if len(L)==1:
        return R.constant(0)
    cols = len({j for i,j in L})
    return ((N-m*h)*logjet(L,0) + h*(m-cols)*logjet(L,1)
            - logjet(L,'table'))

@cache
def ratio(L):
    if not L:
        return one
    return sum(u*H(canonical(L[:1]+A))*ratio(canonical(C))
               for A,C,u in split(L[1:]) if A)

def parts(xs):
    if not xs:
        yield []
        return
    for p in parts(xs[1:]):
        yield [[xs[0]]]+p
        for j in range(len(p)):
            yield p[:j]+[[xs[0]]+p[j]]+p[j+1:]

@cache
def moment(a,dummy):
    x = m*d if dummy else m
    return sum(comb(a,j)*(-x)**(a-j)*ff(x,j) for j in range(a+1))

def expected(a):
    # Multiply by (Bmd)^a to clear all denominators.
    z = R.constant(0)
    for b in range(1,a//2+1):
        for counts in product(range(2,a+1),repeat=b):
            if sum(counts)!=a:
                continue
            den = factorial(b)*prod(factorial(v) for v in counts)
            for P,Q in product(parts(list(range(b))),repeat=2):
                for dummy in range(-1,len(P)):
                    rows = {x:(-1 if i==dummy else i) for i,S in enumerate(P) for x in S}
                    cols = {x:j for j,S in enumerate(Q) for x in S}
                    cells = [(rows[x],cols[x]) for x in range(b)]
                    if len(set(cells))<b:
                        continue
                    L = canonical([e for e,v in zip(cells,counts) for _ in range(v)])
                    u = ff(m,len(Q))*ff(k,len(P)-(dummy!=-1))
                    for (i,j),v in zip(cells,counts):
                        u *= moment(v,i==-1)*(1 if i==-1 else d**v)
                    z += (u*fmpq(1,den))*ratio(L)
    return z

def main():
    a = [one,R.constant(0)]+[expected(i) for i in range(2,7)]
    log = [R.constant(0)]
    for i in range(1,7):
        log.append(a[i]-sum(fmpq(j,i)*log[j]*a[i-j] for j in range(1,i)))
    U = B*m*d
    num = sum(log[i]*U**(6-i) for i in range(2,7))
    den = U**6
    z = t*(1-t)
    # The claimed exponent, multiplied by 12 m^2 d^2.
    target = k*d**2*(-6*m**2+3*m+2)+6*m*k*d*z+3*m*z*z
    residual = num-target*(den/(12*m**2*d**2))
    assert den.degrees()[0]==186
    assert all(i+max(j-6,0)<=184 for (i,j,l),c in residual.terms())
    print("Verified: residual is uniformly O(m^-2).")
    # Leading denominator m^186 d^6. Expand in descending m powers;
    # d >= 1 and d <= m, so d^a/m^b = O(m^(max(a,0)-b)).
    deg = den.degrees()[0]
    q = R.constant(0)
    while True:
        terms = [(I,c) for I,c in num.terms() if I[0]+max(I[1]-6,0) >= deg-1]
        if not terms:
            break
        top = max(i for (i,j,l),c in terms)
        part = R.from_dict({(i-deg+10,j,l):c for (i,j,l),c in terms if i==top})
        q += part
        num -= part*(den/d**6)/m**10
    print("Correction times m^10*d^6:",q)
    print("d=1, t=0:",q.subs({'d':1,'t':0}))
    print("t=0:",q.subs({'t':0}))

if __name__=="__main__":
    main()
