"""Exact rational certificate for the mixture. No numerical optimizer needed."""
from fractions import Fraction as Q
from math import factorial
assert __debug__
s,T,b,c0,U=map(Q,[".0281",".61646",".75104",".76787","2.5"])
rows=[list(map(Q,r.split())) for r in [".28346 .07917 .35931 .10092",".47499 .17547 .51740 .11642",".65957 .24432 .66524 .34190",".75104 .29380 .79277 .44076"]]
v=1-s*s/2
def mul(a,b):
 out=[Q(0)]*(len(a)+len(b)-1)
 for j,x in enumerate(a):
  for k,y in enumerate(b):out[j+k]+=x*y
 return out
def integ(P,l,h):
 return sum(x*(h**(j+1)-l**(j+1))/(j+1) for j,x in enumerate(P))
def series(b,a,n):
 # E_n(-bt-at^2) via nested multiplication
 P=[Q(1)]
 for i in range(n,0,-1):
  P=mul(P,[0,-b/i,-a/i]); P[0]+=1
 return P
k=Q(46,5);a=Q(7,3)
g=[c0*T,-c0];weight=[1]+[-8*b*x for x in g]
assert b*c0*T*T<1 and 3*b*T<=2 and sum(r[-1] for r in rows)==1
def expT(y,n):return sum(y**i/factorial(i) for i in range(n+1))
def marked(r):
 c=k*r
 def quad(P,n):
  A=mul(P,series(c,a,n))
  return integ(mul(A,weight),s,T)+integ(A,T,U)
 I=quad([0,Q(1,2),c/2],125)
 J=quad([0,0,k/2],126)+k/2*(U**2/c+2*U/c**2+2/c**3)/expT(a*U**2+c*U,60)
 return I,J
D0=4*integ(mul(mul(g,g),[1,0,Q(7,2)]),s,T)
D1=4*integ(mul(mul(g,g),[0,Q(2,3)]),s,T)
C=1/v**2-1+4*integ(mul(mul(g,g),[0,0,0,1]),s,T)
base=-C
rows2=[]
for d,r,y,w in rows:
 I,J=marked(r)
 assert I>0
 print('d, I lower, J upper',*[float(z) for z in (d,I,J)])
 base-=w*I*y*y
 rows2.append((2*w*I*y,w*(5*d*I+J)))
def B(z):return (1-expT(-s*v*z,20))/v**2
# The degree-17 lower polynomial is positive throughout this interval.
assert 1-Q(3,2)*T*T>0
F=mul(g,series(Q(0),Q(3,2),17))
from functools import lru_cache
assert 3*b*c0*T*T<=1
Da=4*integ(mul(mul(g,g),[1,0,2]),s,T)
V=0
P=mul(g,g)
for j in range(1,5):
 P=mul(P,[0,1,0,Q(-1,2)])
 V+=4*(-b)**(j-1)*integ(P,s,T)/factorial(j)
R=V+3*D1/2
assert 0<V<=3*D1/2 and Da>b*V
cs=[[4*integ([0]*(i+j)+F,s,T)*(-1)**i/factorial(i) for i in range(56)] for j in (0,1)]
@lru_cache(None)
def G(z,j):
 r=Q(0)
 for c in reversed(cs[j]):r=r*z+c
 return max(0,r)
eps=Q('.04248')
def lower(i,l,h):
 g0,g1=G(h,0),G(h,1)
 if i<4:
  d=rows[i][0]
  n=l//d
  def f(z):
   u=z*z/3 if R>=g1 else n*d*d+(z-n*d)**2
   return base+sum(x-c*z/3 for x,c in rows2[i:])+(B(l)+z*(g0-D0-D1*z)+g1*(z*z-u)+V*z*z/3+R*(u-z*z/3))/3
  # Bernstein coefficients
  return min(f(l),f(h),2*f((l+h)/2)-(f(l)+f(h))/2)
 y=min(h,3*b)
 if y-l>=b:return -1
 def f(z):
  return base+(B(l)+z*(g0-D0-D1*z)+g1*l*(z-b)+V*z*z/3+R*(3*b-z)**2/6+(Da-b*V)*b*(l-z)/(b+l-z))/3
 return min(f(b),f(y))
def test(i,l,h,dep=0):
 val=lower(i,l,h)
 if val>eps:return 1,dep
 assert dep<22,(i,float(l),float(h),float(val))
 m=(l+h)/2
 a,d=test(i,l,m,dep+1);p,q=test(i,m,h,dep+1)
 return a+p,max(d,q)
for i,(d,*_) in enumerate(rows):
 cuts=[rows[i-1][0] if i else Q(0),d,2*d,3*d]
 print(i,[float(lower(i,x,x)) for x in cuts])
 print([test(i,l,h) for l,h in zip(cuts,cuts[1:])])
print('high',test(4,b,Q(45)))
assert base+(B(45)-3*b*(D0+D1*3*b))/3>eps
print('bound',1/(3*(1-eps)),float(1/(3*(1-eps))))
