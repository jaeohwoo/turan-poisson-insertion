from fractions import Fraction as Q
from math import factorial
import pickle
D=pickle.load(open('data2.pkl','rb'))
s,tau=Q(281,10000),Q(75104,100000)
v=1-s*s/2
d=[Q(28346,100000),Q(47499,100000),Q(65957,100000),Q(75104,100000)]
y=[Q(35931,100000),Q(51740,100000),Q(66524,100000),Q(79277,100000)]
pi=[Q(10092,100000),Q(11642,100000),Q(34190,100000),Q(44076,100000)]
D0,D1,Da,V0,P0=D['D0'],D['D1'],D['Da'],D['V0'],D['P0']
Rf=V0+Q(3,2)*D1
Cc=1/v**2-1
Ilo,Jhi=D['Ilo'],D['Jhi']
base=-(Cc+P0)-sum(pi[i]*Ilo[i]*y[i]**2 for i in range(4))
rowA=[2*pi[i]*Ilo[i]*y[i] for i in range(4)]
rowB=[pi[i]*(5*d[i]*Ilo[i]+Jhi[i]) for i in range(4)]
def etaQ(n,x):
  r=Q(1); 
  for j in range(1,n+1): r+=x**j/factorial(j)
  return r
def Blow(z): return (1-etaQ(20,-(s*v*z)))/v**2
def horner(p,z):
  r=Q(0)
  for c in reversed(p): r=c+z*r
  return r
def Glow(j,z): return max(Q(0),horner(D['csl'][j],z))
eps=Q(4248,100000)
def tail(i,z): return sum(rowA[j]-rowB[j]*z/3 for j in range(i,4))
def lowok(i,n,l,h):
  dd=d[i]
  if not (0<=l and n*dd<=l and h<=(n+1)*dd and l<=h): return False
  g0,g1=Glow(0,h),Glow(1,h)
  def P(z):
    u=z*z/3 if g1<=Rf else n*dd*dd+(z-n*dd)**2
    return base+tail(i,z)+(Blow(l)+z*(g0-D0-D1*z)+g1*(z*z-u)+V0*z*z/3+Rf*(u-z*z/3))/3
  a,bb,m=P(l),P(h),P((l+h)/2)
  return min(a,bb,2*m-(a+bb)/2)>eps
def highok(l,h):
  yp=min(h,3*tau)
  if not (0<=l and tau<=h and yp-l<tau): return False
  g0,g1=Glow(0,h),Glow(1,h)
  def f(Y):
    return base+(Blow(l)+Y*(g0-D0-D1*Y)+g1*l*(Y-tau)+V0*Y*Y/3+Rf*(3*tau-Y)**2/6+(Da-tau*V0)*tau*(l-Y)/(tau+l-Y))/3
  return min(f(tau),f(yp))>eps
cnt=[0]
def test(ok,dep,l,h):
  cnt[0]+=1
  if ok(l,h): return True
  if dep==0: return False
  m=(l+h)/2
  return test(ok,dep-1,l,m) and test(ok,dep-1,m,h)
res=[]
for i in range(4):
  lo=d[i-1] if i else Q(0)
  for n,(l,h) in enumerate([(lo,d[i]),(d[i],2*d[i]),(2*d[i],3*d[i])]):
    res.append(test(lambda a,b_: lowok(i,n,a,b_),22,l,h))
res.append(test(highok,22,tau,Q(45)))
res.append(base+(Blow(45)-3*tau*(D0+3*tau*D1))/3>eps)
glob=[0<=V0, V0<=Q(3,2)*D1, tau*V0<=Da, 0<=D0, 0<=D1]
print(res,glob,cnt)
