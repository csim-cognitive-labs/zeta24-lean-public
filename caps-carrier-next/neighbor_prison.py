#!/usr/bin/env python3
import math,json
import mpmath as mp
mp.mp.dps=15
ks=[1,2,3,5,10,25,50,100,199]
gam={k:float(mp.im(mp.zetazero(k))) for k in sorted(set(ks+[k+1 for k in ks]))}
rows=[]
for k in ks:
 ratio=gam[k+1]/gam[k]; amp_ratio=math.sqrt((.25+gam[k]**2)/(.25+gam[k+1]**2))
 rows.append(dict(k=k,gamma=gam[k],gamma_next=gam[k+1],height_ratio=ratio,amp_next_over_prev=amp_ratio,
  horizon={str(d):ratio**(1/d) for d in [.01,.05,.1,.25]}))
# density integral bounds sum variance others, N(t)<=A0 log(t+3), integration by parts
def bound(A0,t0=14.134725141734695):
 f=lambda t:2/t**2
 integral=mp.quad(lambda t:A0*mp.log(t+3)*4/t**3,[t0,mp.inf])
 return float(A0*math.log(t0+3)*f(t0)+integral)
# expected density integral log(t/2pi)/(2pi)*2/t^2
exp_int=float(mp.quad(lambda t:mp.log(t/(2*mp.pi))/(2*mp.pi)*2/t**2,[gam[1],mp.inf]))
out=dict(neighbors=rows,density_bound_A0_1=bound(1),density_bound_A0_2=bound(2),
 expected_density_integral_from_gamma1=exp_int,total_var=.046201,others_var=.046201-2/(.25+gam[1]**2))
json.dump(out,open('neighbor_results.json','w'),indent=1);print(json.dumps(out,indent=1))
