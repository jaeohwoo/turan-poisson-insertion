import pickle
from fractions import Fraction as Q
D=pickle.load(open('data2.pkl','rb'))
def chunks(n,base=10**30):
  out=[]
  while True:
    out.append(n%base); n//=base
    if n==0: break
  return out
def exact(q):
  q=Q(q); s='-' if q<0 else ''; n=abs(q.numerator); d=q.denominator
  assert not s
  if len(str(n))+len(str(d))<80:
    return f"({n} : ℚ) / {d}"
  def nl(m):
    c=[str(x) for x in chunks(m)]
    lines=[", ".join(c[i:i+2]) for i in range(0,len(c),2)]
    return "(natOf [" + ",\n    ".join(lines) + "] : ℚ)"
  return nl(n)+" /\n  "+nl(d)
out=[]
for nm,key in [("D0L","D0"),("D1L","D1"),("DaL","Da"),("V0L","V0"),("P0L","P0")]:
  out.append(f"/-- Exact value of the corresponding integral (checked in the kernel). -/\n@[expose] def {nm} : ℚ :=\n  {exact(D[key])}")
def rowfun(nm,vals,doc):
  s=f"/-- {doc} -/\n@[expose] def {nm} : ℕ → ℚ\n"
  for i,v in enumerate(vals):
    pat=str(i) if i<3 else "_"
    s+=f"  | {pat} => ({v.numerator} : ℚ) / {v.denominator}\n"
  return s.rstrip()
out.append(rowfun("IloL",D['Ilo'],"Rational lower bounds for `I_i` (`T = 5/2`)."))
out.append(rowfun("JhiL",D['Jhi'],"Rational upper bounds for `J_i` (`T = 5/2`)."))
for j in (0,1):
  items=[]
  for a,e in zip(D['csl'][j],D['cse'][j]):
    n=a*10**e; assert n.denominator==1; n=n.numerator
    items.append(f"({n} : ℚ) / (10 ^ {e} : ℕ)" if n>=0 else f"-(({-n} : ℚ) / (10 ^ {e} : ℕ))")
  body=",\n  ".join(items)
  out.append(f"/-- Rounded-down coefficients of the lower bound polynomial for `Γ_{j}`. -/\n@[expose] def csL{j} : List ℚ := [\n  {body}]")
open('lits.lean','w').write("\n\n".join(out)+"\n")
# F literal
exec(open('gen.py').read().split("IJs=[IJ")[0])
items=[]
for c in F:
  items.append(f"({c.numerator} : ℚ) / {c.denominator}" if c>=0 else f"-(({-c.numerator} : ℚ) / {c.denominator})")
open('F.lean','w').write("/-- The polynomial `g(t) E_17(-3t²/2)` (checked in the kernel). -/\n@[expose] def FL : List ℚ := [\n  "+",\n  ".join(items)+"]\n")
print(max(len(l) for l in open('lits.lean').read().split("\n")), max(len(l) for l in open('F.lean').read().split("\n")))
