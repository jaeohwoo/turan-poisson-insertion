"""Run with Python 3.10+ without -O. No dependencies. Supplemental checks."""
from fractions import Fraction as F
from math import factorial
from itertools import combinations
if not __debug__:
    raise RuntimeError("Enable assertions")

def exp_sum(x,n):
    return sum(x**a/factorial(a) for a in range(n+1))

# Odd/even Maclaurin sums bound exp(-x) from below/above for x>=0.
zeta=F('0.415')
L,U=exp_sum(-2*zeta,17),exp_sum(-2*zeta,18)
assert 0<L<U<1
a_hi=zeta/L
t_hi=F('1.379658')
assert 2*zeta/U>1 and 2*a_hi<t_hi*t_hi
rho=2*a_hi*exp_sum(F(-1),18)
assert 0<rho<F('.701')
C=a_hi*(1-L)*((1+4*t_hi)/(1-rho)+2*rho*(1+2*t_hi)/(1-rho)**2)
assert C < F('43.121')
w=exp_sum(-zeta-F('43.121')/10000,17)
assert 0<w<1 and zeta*w*w/(3*U*(1-w))>F('.40042')
print('PASS capped cavity constants')

# Check the combined local inequality for all six-position link graphs.
# The worst weights are endpoints of [0,1] after normalizing by tau.
# At 12 eta tau=1, multiply the desired inequality by 6.
pairs=list(combinations(range(6),2))
inc=[sum(1<<j for j,p in enumerate(pairs) if i in p) for i in range(6)]
mid={e:i for i,e in enumerate(pairs)}
for G in range(1<<15):
    deficit=2*int(bool(G))-sum(bool(G) and not G&~a for a in inc)
    small=sum(bool(G&a) for a in inc)<=3
    coeff=[]
    for k,(i,j) in enumerate(pairs):
        a,b=inc[i],inc[j]
        diff=int(not G)-int(not(G&~a))-int(not(G&~b))+int(not(G&~(a|b)))
        coeff.append(2*(diff+int(small and (G>>k)&1)))
    assert 6*deficit>=sum(max(0,z) for z in coeff)
    edges=[p for i,p in enumerate(pairs) if (G>>i)&1]
    if small and len(edges)>=2:
        # At eta=0 adjacent pairs count once, triangles count 3*(2/3).
        assert deficit>=(1 if len(edges)==2 else 2)
    for e,h in combinations(edges,2):
        if set(e)&set(h): continue
        assert deficit==2
        co=coeff.copy()
        for i in e:
            for j in h:
                co[mid[tuple(sorted((i,j)))]]-=2
        assert 6*deficit>=12+sum(max(0,z) for z in co)
print('PASS combined local inequalities on all 32768 six-position graphs')
