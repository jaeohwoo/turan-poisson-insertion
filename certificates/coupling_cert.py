from fractions import Fraction as Q
from math import factorial
assert __debug__
def poly(y,n):return sum(y**i/factorial(i) for i in range(n+1))
z=Q('.415')
a=z*poly(2*z,20)
A=z/poly(-2*z,21)
t=Q('1.38')
assert t*t>2*A and A>a
rho=2*A/poly(Q(1),20)
C=A*(1-poly(-2*z,21))*((1+4*t)/(1-rho)+2*rho*(1+2*t)/(1-rho)**2)
assert rho<Q('.701') and C<Q('43.2')
w=poly(-z-Q('.00432'),21)
print('alpha lower, rho upper, error upper, w lower, bound lower:',*[float(x) for x in (a,rho,C,w,a*w*w/(3*(1-w)))])
assert a*w*w/(3*(1-w))>Q('.4003')
c=Q('.694')
assert (1-c/8)**2/(3*c)>Q('.4005')
print('second condition bound lower:',float((1-c/8)**2/(3*c)))
