"""Direct partition differentiation and pair-shift test with rational data."""
from fractions import Fraction as Q
from itertools import combinations,product
from math import factorial,prod
assert __debug__
cases=nontrivial=0
for n in range(1,6):
 X=range(n)
 for typ in range(3):
  def W(a,b,c):
   if a==b==c:return True
   if typ==0:return False
   if typ==1:return len({a,b,c})==3
   return any(i==j and (k-i)%n==1 for i,j,k in [(a,b,c),(b,c,a),(c,a,b)])
  K={(a,b):Q(sum(W(a,b,c) for c in X),n) for a,b in product(X,repeat=2)}
  states=[]
  for counts in product(range(3),repeat=n):
   L=tuple(i for i,k in enumerate(counts) for _ in range(k))
   if any(W(*e) for e in combinations(L,3)):continue
   deg=tuple(sum(W(c,i,j) for i,j in combinations(L,2)) for c in X)
   states.append((L,deg,Q(1,n**len(L)*prod(factorial(k) for k in counts))))
  for z in [Q(1,2),Q(3)]:
   for B in [(),((0,Q(1)),),((0,Q(1,3)),(n-1,Q(2,5)))]:
    for c in {0,n-1}:
     for theta in [Q(0),Q(2,3),Q(1)]:
      def mass(H):
       return [(L,w*z**len(L)*prod((1-j)**d[v] for v,j in H)) for L,d,w in states]
      der=sum(w*z**len(L)*prod((1-j)**d[v] for v,j in B)*d[c]*(1-theta)**(d[c]-1) for L,d,w in states if d[c])
      B1=B+((c,theta),)
      shifted=0
      for a,b in product(X,repeat=2):
       if not W(a,b,c):continue
       law=mass(B1+((a,Q(1)),(b,Q(1))))
       norm=sum(w for L,w in law)
       val=prod(1-j*W(v,a,b) for v,j in B)*sum(w*prod((1-W(a,b,i))*prod((1-j*W(v,a,i))*(1-j*W(v,b,i)) for v,j in B1) for i in L) for L,w in law)
       cost=sum(W(v,a,b) for v,_ in B)+z*(K[a,b]+sum(K[v,a]+K[v,b] for v,_ in B1))
       assert 0<=1-val/norm<=cost
       shifted+=val
      assert der==z*z*shifted/(2*n*n)
      cases+=1;nontrivial+=der>0
print('weighted partition derivative tests',cases,'nonzero',nontrivial)
