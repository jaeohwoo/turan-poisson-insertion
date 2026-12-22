"""Supplementary finite tests. Run with Python 3.10+ without -O."""
from itertools import combinations as choose, combinations_with_replacement as cwr, product, permutations
from math import factorial, comb, prod
from fractions import Fraction as Q
from random import Random
assert __debug__
rng=Random(221)
def flow(r,n,F):
 l=r-1
 def feasible(L):return all(tuple(sorted(a)) not in F for a in choose(L,r))
 x=[Q(2*i+2,n*(n+1)) for i in range(n)]
 data=[]
 for c in product(range(r),repeat=n):
  L=tuple(i for i,k in enumerate(c) for _ in range(k))
  if not feasible(L):continue
  mass=prod(y**k/factorial(k) for k,y in zip(c,x))
  U=P=D=Q(0)
  for i,y in enumerate(x):
   if feasible(L+(i,)):U+=y;continue
   P+=y*sum(feasible(L[:j]+L[j+1:]+(i,)) for j in range(len(L)))
   link=[set(J) for J in choose(range(len(L)),l) if tuple(sorted([L[j] for j in J]+[i])) in F]
   if any(a.isdisjoint(b) for a,b in choose(link,2)):D+=y
  N=len(L)
  data.append((mass,N,(N,N*N,U,U**2,N*U,P,D)))
 for z in [Q(2,5),Q(11,3)]:
  norm=sum(a*z**N for a,N,_ in data)
  m,m2,w,w2,nw,P,D=[sum(a*z**N*row[j] for a,N,row in data)/norm for j in range(7)]
  u=m*w-nw; q=1-w
  assert m==z*w and m2-m*m==z*(w-u)
  residual=w2-w*w-u*u/(m2-m*m)
  assert residual>=0 and P==u+z*(w2-w*w)
  left=l*q-u*(1+l*q/w)
  assert left==(w-u)/w*(l*q-P+z*residual)
  assert left>=l*D*w**l
 return D>0
for r in range(3,7):
 cases=hit=0
 for n in [2,3]:
  base={(i,)*r for i in range(n)}
  optional=sorted(set(cwr(range(n),r))-base)
  for mask in (range(2**len(optional)) if n==2 else [0]+[rng.getrandbits(len(optional)) for _ in range(12)]):
   F=base|{e for j,e in enumerate(optional) if mask>>j&1}
   hit+=flow(r,n,F);cases+=1
 assert flow(r,3,{(i,)*r for i in range(3)} | {(0,)+(i,)*(r-1) for i in [1,2]})
 hit+=1;cases+=1
 print('r',r,'patterns',cases,'activities 2 each, positive D patterns',hit,flush=True)
# Exact ordered tuple overlap histogram, including complete overlaps
for m in range(1,6):
 hist=[0]*(m+1)
 for J in permutations(range(2*m),m):hist[sum(j<m for j in J)]+=1
 assert hist==[comb(m,i)**2*factorial(i)*factorial(m)//factorial(i) for i in range(m+1)]
print('ordered overlap multiplicities m=1..5 passed')
# Every link graph on an ordered set of six vertices; every order is
# represented by relabelling. Verify the stopped count versus direct prefixes.
n=6; pairs=list(choose(range(n),2))
positive=extra=multi=0
for mask in range(1<<len(pairs)):
 edges=[set(e) for j,e in enumerate(pairs) if mask>>j&1]
 matches=[a|b for a,b in choose(edges,2) if not a&b]
 count=Q(0)
 for S in matches:
  if any(max(e)<=max(S) and not e<=S for e in edges):continue
  count+=Q(1,matches.count(S))
 expected=0
 for j in range(3,n):
  prefix=[e for e in edges if max(e)<=j]
  if any(not a&b for a,b in choose(prefix,2)):
   expected=int(len(set.union(*prefix))==4);break
 assert count==expected and count<=int(bool(matches))
 if count:
  positive+=1;extra+=len(set.union(*edges))>4;multi+=matches.count(min(matches,key=max))>1
print('32768 ordered graphs; stopped positive',positive,'additional active vertices',extra,'multiple matchings on first four',multi)
# Mean normalized codegrees of mixed marked subsets on cyclic sum patterns.
# All labels equal always forbidden, all K_j=1/r for j<r, h=(1/r)^(1/l).
# Every proper subset is light at the diagnostic threshold d=h.
for r in (3,4,5):
 l=r-1
 # root zero by translation symmetry; independent uniform first l-1 labels
 # in each group and last coordinate forced by the root.
 vectors=[tuple(int(i==j) for j in range(2*l-2)) for i in range(2*l-2)]
 grp=[]
 for block in (vectors[:l-1],vectors[l-1:]):
  grp.append(block+[tuple(-sum(col) for col in zip(*block))])
 rows=[(0,)*(2*l-2)]+grp[0]+grp[1]
 from math import gcd
 for I in choose(range(len(rows)),r):
  if set(I) in [set(range(r)),{0}|set(range(r,2*l+1))]:continue
  co=[sum(rows[i][j] for i in I) for j in range(2*l-2)]
  assert gcd(r,*co)==1
 print('mixed full edges cyclic test r',r,'probability 1/r')
# Direct maximal-heavy test at z=1 with a diagnostic cutoff chosen to
# make pairs maximal and force genuine overlaps of m>=2 outside positions.
for r,d in ((4,Q(1,2)),(5,Q(3,5))):
 n=r; l=r-1; m=r-2; p=Q(1,r)
 assert p**l>d**l*p**(r-2) and p**l<=d**l*p**(r-3)
 def ok(L):return all(sum(e)%n for e in choose(L,r))
 lists={}
 for cvec in product(range(r),repeat=n):
  L=tuple(i for i,c in enumerate(cvec) for _ in range(c))
  if ok(L):lists[L]=Q(1,n**len(L)*prod(factorial(c) for c in cvec))
 norm=sum(lists.values())
 # By translation symmetry average over y=(0,i); Palm pair marginal uniform.
 EY=EY2=hit=fail=Q(0)
 for L,mass in lists.items():
  for i in range(n):
   count=factorial(m)*sum((sum(b)+i)%n==0 for b in choose(L,m))
   y=count/p
   assert not count or not ok(L+(0,i))
   weight=mass/(norm*n)
   EY+=weight*y;EY2+=weight*y*y;hit+=weight*(count>0);fail+=weight*(not ok(L+(0,i)))
 # Mean equals the averaged simultaneous acceptance of m coordinates,
 # which are uniform here. Direct enumeration via Poisson normalizers.
 rhs=sum(mass*factorial(m)*comb(len(L),m) for L,mass in lists.items())/norm
 assert rhs==EY and EY**2<=hit*EY2 and hit<=fail
 bound=sum(Q(comb(m,i)**2*factorial(i),1)/p for i in range(1,m+1))+1
 assert EY2<=bound
 print('maximal pair check r',r,'lists',len(lists),'mean',float(EY),'hit',float(hit))
