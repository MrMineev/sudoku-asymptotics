"""Small exact checks and numerical evaluation of the rectangle formula. Python 3."""
from collections import Counter
from itertools import permutations
from math import factorial as f, exp, prod
from fractions import Fraction

def falling(n, a):
    return f(n)//f(n-a)

def words(m):
    return f(m*m)//f(m)**m

def square_skeleton(m):
    return Fraction(f(m*m)**(2*m), f(m**3)), Fraction(-m,2)+Fraction(3,4)-Fraction(1,12*m)

def stack(m, k, h):
    """Return an exact rational prefactor and exponent, not their floating product."""
    N, r = m*m, m-k
    if not k:
        return Fraction(1), Fraction(0)
    if r <= 1:
        p, q = square_skeleton(m)
        return p*Fraction(falling(m,h)**m,falling(N,m*h)), q
    t = Fraction(h,m)
    d = r-t
    z = t*(1-t)
    dummy = m*r-h
    c = Fraction(f(N)**k * f(m*dummy) * f(N-h)**m,
                 f(m*(N-h))*f(m)**(m*k)*f(dummy)**m)
    p = falling(m,k)**(N-m*h) * falling(m-1,k)**(m*h) * c
    q = k*(Fraction(-1,2)+Fraction(1,4*m)+Fraction(1,6*m*m))
    return p, q + k*z/(2*m*d) + z*z/(4*m*d*d)

def rectangle(m, height):
    k,h = divmod(height,m)
    B,b = square_skeleton(m)
    T,t = stack(m,h,0)
    U,u = stack(m,k,h)
    return ((B*f(m)**(m*m))**k * T*f(m)**(m*h) * (U/words(m)**k)**m,
            k*b+t+m*u)

def exact_stack(m,k,h):
    """Count k balanced injections with specified exclusions, by remaining capacities."""
    states = Counter({(m,)*(m*k):1})
    for s in range(m*m):
        choices = list(permutations([y for y in range(m) if not h or y!=s//h],k))
        nex = Counter()
        for state,w in states.items():
            for pi in choices:
                a = list(state)
                for i,y in enumerate(pi):
                    a[i*m+y] -= 1
                    if a[i*m+y]<0:
                        break
                else:
                    nex[tuple(a)] += w
        states = nex
    return states[(0,)*(m*k)]

def brute_two():
    counts = [0]*5
    def visit(rows):
        a = len(rows)
        counts[a] += 1
        if a<4:
            for row in permutations(range(4)):
                if any(row[j]==prev[j] for prev in rows for j in range(4)):
                    continue
                if a%2 and any(row[j]==rows[-1][j^1] for j in range(4)):
                    continue
                visit(rows+[row])
    visit([])
    return counts

if __name__=="__main__":
    brute = brute_two()
    assert brute == [1,24,96,288,288]
    print("m=2 exact row enumeration:",brute)
    print("m k h  exact stack   estimated/exact")
    for m in (2,3):
        N = m*m
        T = [exact_stack(m,k,0) for k in range(m+1)]
        assert T[1]==words(m) and T[-1]==T[-2]
        for k in range(m):
            assert exact_stack(m,k,m)*words(m)==T[k+1]
            for h in range(m):
                U = exact_stack(m,k,h)
                if k==m-1:
                    assert U*falling(N,m*h)==T[m]*falling(m,h)**m
                p,q = stack(m,k,h)
                print(m,k,h,U,format(float(p/U)*exp(q),'.8f'))
                if m==2:
                    independent = (T[m]*f(m)**N)**k*T[h]*f(m)**(m*h)*Fraction(U,words(m)**k)**m
                    Q = Fraction(brute[m*k+h],independent)
                    assert Q == [1,1,1,Fraction(9,8)][m*k+h]
        p,q = rectangle(m,N)
        T0,E0 = square_skeleton(m)
        assert (p,q)==((T0*f(m)**N)**(2*m)/f(N)**N,2*m*E0)
    print("m     full-square estimate / exact")
    for m,real in [(2,288),(3,6670903752021072936960)]:
        p,q = rectangle(m,m*m)
        print(m,format(float(p/real)*exp(q),'.8f'))
