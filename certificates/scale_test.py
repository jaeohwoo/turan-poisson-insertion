"""Regression checks for Section 4. The all-r proof is in the paper."""
from fractions import Fraction as Q
from math import comb, factorial
assert __debug__
for r in range(3,101):
 l=r-1
 t=Q(1,(4*r)**6)
 assert (2*l+1)*t**l/factorial(l)<=Q(1,16)
 assert sum(Q(comb(2*l+1,k),(4*r)**k) for k in range(2,r+1))<=Q(1,4)
 for j in range(2,r):
  m=r-j
  assert t**(j-1)<=Q(1,96*r**(j+2)*(4*r)**j)
  assert Q(1,4*r*comb(r,j)*(4*r)**j)*t**m/(12*factorial(m))>=2*l*t**l/factorial(l)
  assert m*t<1
print('All scale inequalities passed for 3 <= r <= 100.')
