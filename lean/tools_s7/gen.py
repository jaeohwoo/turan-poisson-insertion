from fractions import Fraction as Q
from math import factorial, floor, ceil
s,T,b,c0,U=map(Q,[".0281",".61646",".75104",".76787","2.5"])
rows=[list(map(Q,r.split())) for r in [".28346 .07917 .35931 .10092",".47499 .17547 .51740 .11642",".65957 .24432 .66524 .34190",".75104 .29380 .79277 .44076"]]
v=1-s*s/2
k=Q(46,5)
def padd(p,q):
  n=max(len(p),len(q)); return [(p[i] if i<len(p) else 0)+(q[i] if i<len(q) else 0) for i in range(n)]
def pmul(a,b):
 if not a: return []
 out=[Q(0)]*(len(a)+len(b)-1)
 for j,x in enumerate(a):
  for kk,y in enumerate(b):out[j+kk]+=x*y
 return out
def integ(P,l,h): return sum(x*(h**(j+1)-l**(j+1))/(j+1) for j,x in enumerate(P))
def pexp(q,n):
  tm=[Q(1)]; sm=[Q(1)]
  for i in range(n):
    tm=[c/(i+1) for c in pmul(tm,q)]; sm=padd(sm,tm)
  return sm
g=[c0*T,-c0]
weight=[Q(1),-8*b*c0*T,8*b*c0]
def IJ(i):
  c=k*rows[i][1]
  E=pexp([Q(0),-c,Q(-7,3)],125)
  A=pmul([Q(0),Q(1,2),c/2],E)
  I=integ(pmul(A,weight),s,T)+integ(A,T,U)
  E2=pexp([Q(0),-c,Q(-7,3)],126)
  A2=pmul([Q(0),Q(0),k/2],E2)
  J=integ(pmul(A2,weight),s,T)+integ(A2,T,U)
  return I,J
gg=pmul(g,g)
D0=4*integ(pmul(gg,[1,0,Q(7,2)]),s,T)
D1=4*integ(pmul(gg,[0,Q(2,3)]),s,T)
Da=4*integ(pmul(gg,[1,0,2]),s,T)
P0=4*integ(pmul(gg,[0,0,0,1]),s,T)
# vpoly: sum_{j<4} (-tau)^j ut^{j+1}/(j+1)!
ut=[Q(0),Q(1),Q(0),Q(-1,2)]
vp=[]; P=[Q(1)]
for j in range(4):
  P=pmul(P,ut); vp=padd(vp,[(-b)**j/factorial(j+1)*c for c in P])
V0=4*integ(pmul(gg,vp),s,T)
F=pmul(g,pexp([Q(0),Q(0),Q(-3,2)],17))
cs=[[4*integ([Q(0)]*(i+j)+F,s,T)*(-1)**i/factorial(i) for i in range(56)] for j in (0,1)]
K=360
csl=[[Q(floor(c*2**K),2**K) for c in cs[j]] for j in (0,1)]
IJs=[IJ(i) for i in range(4)]
Ilo=[Q(floor(I*10**15),10**15) for I,J in IJs]
Jhi=[Q(ceil(J*10**15),10**15) for I,J in IJs]
import pickle
pickle.dump(dict(D0=D0,D1=D1,Da=Da,P0=P0,V0=V0,cs=cs,csl=csl,Ilo=Ilo,Jhi=Jhi,IJ=IJs),open('data.pkl','wb'))
print([float(x) for x in Ilo],[float(x) for x in Jhi])
