import pickle, math
from fractions import Fraction as Q
from math import floor, ceil
D=pickle.load(open('data.pkl','rb'))
cs=D['cs']
def roundcs(c,i):
  e=math.ceil(14+math.log10(45)*i)+2
  return Q(floor(c*10**e),10**e), e
csl=[[roundcs(cs[j][i],i) for i in range(56)] for j in (0,1)]
D['csl']=[[a for a,e in row] for row in csl]
D['cse']=[[e for a,e in row] for row in csl]
pickle.dump(D,open('data2.pkl','wb'))
print(max(len(str(abs(a.numerator))) for row in D['csl'] for a in row))
