#!/usr/bin/env python3
from pathlib import Path
import json
import mpmath as mp
import pandas as pd

mp.mp.dps=80
base=Path(__file__).resolve().parent
fibers={
 "critical_simple":[(mp.mpf("0"),1)],"critical_mult5":[(mp.mpf("0"),5)],
 "pair_.001":[(-mp.mpf(".001"),1),(mp.mpf(".001"),1)],
 "pair_.01":[(-mp.mpf(".01"),1),(mp.mpf(".01"),1)],
 "pair_.10":[(-mp.mpf(".10"),1),(mp.mpf(".10"),1)],
 "critical2_plus_pair_.10":[(mp.mpf("0"),2),(-mp.mpf(".10"),1),(mp.mpf(".10"),1)],
 "two_pairs":[(-mp.mpf(".25"),1),(-mp.mpf(".10"),1),(mp.mpf(".10"),1),(mp.mpf(".25"),1)]}

def moment(fib,j): return mp.fsum(mp.mpf(m)*d**j for d,m in fib)

rows=[]; violations=0
for name,fib in fibers.items():
    for j in range(11):
        mj=moment(fib,j)
        expected_zero=(j%2==1) or (j>=1 and all(d==0 for d,_ in fib))
        ok=(mj==0) if expected_zero else (mj>0)
        violations+=int(not ok)
        rows.append({"fiber":name,"derivative_order":j,"A_derivative_at_0":float(mj),"expected":"zero" if expected_zero else "positive","pass":ok})
df=pd.DataFrame(rows); df.to_csv(base/"MOMENT_TOWER.csv",index=False)

quad=[]
for name,fib in fibers.items():
    mu2=moment(fib,2); M=moment(fib,0)
    for u in map(mp.mpf,["1e-1","1e-2","1e-3","1e-4","1e-5"]):
        A=mp.fsum(mp.mpf(m)*mp.e**(d*u) for d,m in fib)
        ratio=(A-M)/(u*u)
        quad.append({"fiber":name,"u":float(u),"quadratic_ratio":float(ratio),"mu2_over_2":float(mu2/2),"abs_error":float(abs(ratio-mu2/2))})
quad_df=pd.DataFrame(quad); quad_df.to_csv(base/"QUADRATIC_CONTACT.csv",index=False)

series=[]
for name,fib in fibers.items():
    M=moment(fib,0)
    for p in [2,3,5,11]:
        a=mp.log(p); exact=mp.fsum(mp.mpf(m)*mp.e**(d*a) for d,m in fib)-M
        approx=mp.fsum(moment(fib,2*j)*a**(2*j)/mp.factorial(2*j) for j in range(1,6))
        series.append({"fiber":name,"p":p,"exact_radial_excess":float(exact),"even_moment_series_order10":float(approx),"abs_error":float(abs(exact-approx))})
pd.DataFrame(series).to_csv(base/"MOMENT_TO_RADIAL_EXCESS.csv",index=False)

results={"experiment_id":"E043_TOUR_10BP_AXIS_CONTACT_MOMENT_TOWER",
 "claim_boundary":{"experiment_only":True,"lean_premise":False,"rh_claim":False},
 "exact_laws":{"intercept":"A_gamma(0)=M_gamma","reflection_odd_moments":"A_gamma^(2j+1)(0)=0","even_moments":"A_gamma^(2j)(0)=sum m_delta delta^(2j) >=0","curvature":"A_gamma''(0)=sum m_delta delta^2","contact_order":"critical fiber: A-M identically zero; noncritical reflected fiber: A-M has exact leading order (A''(0)/2) u^2","strong_equivalence":"under positive multiplicities and reflection, A''(0)=0 iff all beta=1/2; equivalently infinite-order flat contact iff critical"},
 "stress":{"moment_cases":len(df),"violations":violations,"max_odd_abs":float(df[df.derivative_order%2==1].A_derivative_at_0.abs().max()),"quadratic_smallest_u_max_abs_error":float(quad_df[quad_df.u==quad_df.u.min()].abs_error.max())},
 "verdicts":{"Y_AXIS_INTERCEPT_CARRIES_HORIZONTAL_INFORMATION":"NO_INTERCEPT_IS_MASS_ONLY","Y_AXIS_TANGENT_ANGLE_CARRIES_HORIZONTAL_INFORMATION":"NO_SLOPE_ZERO_BY_REFLECTION","CURVATURE_IS_FIRST_HORIZONTAL_INVARIANT":"YES","OFFLINE_CONTACT_ORDER":"EXACTLY_QUADRATIC","CRITICAL_CONTACT_ORDER":"INFINITE_CONSTANT","PRIME_SIDE_CURVATURE_ZERO_LAW":"NOT_PROVED"}}
(base/"RESULTS.json").write_text(json.dumps(results,indent=2,sort_keys=True)+"\n")
print(json.dumps(results,indent=2))
