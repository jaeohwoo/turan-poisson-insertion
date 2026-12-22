"""Check the adjoint with h*f instead of f. All comparisons are rational.
The physical cutoff B plays the role of d*h and can vary across tests."""
from fractions import Fraction as Q
from itertools import product,combinations,combinations_with_replacement
from math import factorial,prod
from functools import lru_cache
assert __debug__
def test(n,E):
 X=range(n)
 def W(*e):return tuple(sorted(e)) in E
 K={(a,b):Q(sum(W(a,b,c) for c in X),n) for a,b in product(X,repeat=2)}
 P=sum(K.values())/n**2
 assert all(sum(K[i,j] for j in X)==P*n for i in X)
 @lru_cache(None)
 def ok(L):return not any(W(*e) for e in combinations(L,3))
 def add(L,*args):return tuple(sorted(L+args))
 states={}
 for c in product(range(3),repeat=n):
  L=tuple(i for i in X for _ in range(c[i]))
  if ok(L):states[L]=Q(1,n**len(L)*prod(factorial(i) for i in c))
 U={L:Q(sum(ok(add(L,i)) for i in X),n) for L in states}
 tests=active=cover=split=0
 for B in sorted(set(K.values())-{0}):
  f={e:min(k,B) for e,k in K.items()}
  q2=sum(f[a,b]*f[b,c] for a,b,c in product(X,repeat=3) if W(a,b,c))/n**3/P
  lam=sum(f[e]*K[e] for e in f)/n**2
  assert sum(v*v for v in f.values())/n**2<=lam
  lamV=sum((K[a,b] for a,b,c in product(X,repeat=3) if W(a,b,c)
    and max(K[a,b],K[b,c],K[c,a])<=B),Q(0))/n**3
  assert 0<=lamV<=lam
  for z in (Q(1,3),Q(1),Q(4)):
   tests+=1;split+=0<lamV<lam
   weights={L:m*z**len(L) for L,m in states.items()}
   Z=sum(weights.values())
   def mean(F):return sum(m*F(L) for L,m in weights.items())/Z
   S={}
   tiny=neg=pos=delta=0
   for L,m in weights.items():
    S[L]=2*sum((f[e] for e in combinations(L,2)),Q(0))-2*z/n*sum(f[i,c] for i in L for c in X if ok(add(L,c)))+z*z/n**2*sum(f[e] for e in f if ok(add(L,*e)))
    for r in X:
     edges=[{i,j} for i,j in combinations(range(len(L)),2) if W(L[i],L[j],r)]
     if not edges:continue
     if len(set.union(*edges))<=3:
      tiny+=m*2*sum(f[L[i],L[j]] for i,j in edges)/n
     common=set.intersection(*edges)
     delta+=m*(2-len(common))/n
     if len(edges)==1:
      i,j=edges[0];neg+=m*2*f[L[i],L[j]]/n
     for i,j in combinations(range(len(L)),2):
      if i not in common and j not in common and all(e&{i,j} for e in edges):
       pos+=m*2*f[L[i],L[j]]/n
   assert mean(lambda L:S[L])==mean(lambda L:S[L]*len(L))==0
   assert pos<=4*B*delta
   assert mean(lambda L:S[L]*U[L])==(pos-neg)/Z
   # Direct expansion of the two-insertion difference on every feasible state.
   for F in (U,S):
    def forward(L):
     return sum(f[a,b]*(F[add(L,a,b)]-F[add(L,a)]-F[add(L,b)]+F[L])
      for a,b in f if ok(add(L,a,b)))
    assert mean(lambda L:S[L]*F[L])==z**2/n**2*mean(forward)
   assert mean(lambda L:S[L]**2)<=2*z*z*((1+Q(7,2)*P*z*z)*lam+2*z*P*q2+z**3*P**3)
   diagonal=mean(lambda L:sum((f[e]**2 for e in f if ok(add(L,*e))),Q(0)))/n**2
   l2=sum(v*v for v in f.values())/n**2
   assert mean(lambda L:S[L]**2)<=2*z*z*(diagonal+2*P*z*z*l2+Q(3,2)*P*z*z*lam+2*z*P*q2+z**3*P**3)
   # Stronger than a rounded check of neg >= z^2 lamV exp(-X).
   # This tests the slightly larger reciprocal Taylor polynomial instead.
   Y=Q(3,2)*P*z*z+3*B*z
   assert neg*sum(Y**i/factorial(i) for i in range(41))>=Z*z*z*lamV
   extra=target=Q(0)
   for a,b,c in product(X,repeat=3):
    if W(a,b,c) and f[a,b]:
     e=Q(3,2)*P*z*z+z*(K[a,b]+K[b,c]+K[c,a])
     extra+=(1+z*(K[b,c]+K[c,a]))*f[a,b]/sum(e**i/factorial(i) for i in range(30))/n**3
     target+=f[a,b]/sum(e**i/factorial(i) for i in range(30))/n**3
   assert tiny>=Z*z*z*extra
   assert neg>=Z*z*z*target
   active+=lamV>0;cover+=pos>0
 return tests,active,cover,split
total=[0]*4
for n in range(1,6):
 orbits=set()
 for e in combinations_with_replacement(range(n),3):
  if len(set(e))>1:orbits.add(tuple(sorted({tuple(sorted((a+j)%n for a in e)) for j in range(n)})))
 orbits=sorted(orbits)
 for i in range(1<<len(orbits)):
  E={(a,a,a) for a in range(n)}
  for j,orbit in enumerate(orbits):
   if i>>j&1:E.update(orbit)
  total=[x+y for x,y in zip(total,test(n,E))]
 print('through n =',n,'cases, fully light mass positive, positive cover term, strict pair/edge split:',total,flush=True)
