from itertools import combinations
assert __debug__
pairs=list(combinations(range(6),2))
counts=[0]*5
for mask in range(1<<15):
 edges=[set(e) for j,e in enumerate(pairs) if mask>>j&1]
 match=any(not e&f for e,f in combinations(edges,2))
 active=len(set().union(*edges))
 def ok(*v):return int(all(set(v)&e for e in edges))
 d=2*(1-ok())-sum(ok(i)-ok() for i in range(6))
 # Multiply by 3 at eta*b=1/12. Minimize separately over each f/b in [0,1].
 loss=sum(max(0,ok()-ok(i)-ok(j)+ok(i,j)+int(active<=3 and {i,j} in edges)) for i,j in pairs)
 assert 3*d-loss>=2*int(match)
 counts[0 if not edges else 1 if len(edges)==1 else 2 if active==3 else 3 if match else 4]+=1
print('empty, unique, three active, matching, other:',counts)
