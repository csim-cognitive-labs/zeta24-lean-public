import json, math, random
phi=3840; sqrtphi=math.sqrt(phi)
total_var=0.04620095063485346; total_rms=math.sqrt(total_var)
# Normalisation A: primeError approx (1/phi) sum_xi [T_xi - T_quadxi], 7680 terms.
# If each family var=total_var independent: var_pe = 7680*total_var/phi^2 = 2*total_var/phi
var_pe_indep=2*total_var/phi; rms_pe_indep=math.sqrt(var_pe_indep)
# zeta term alone in pe
rms_zeta_in_pe=total_rms/phi
# phi*pe RMS
rms_phi_pe=phi*rms_pe_indep
# OFF excess energy in zeta family: w^2*(cosh(2du)-1) approx; in pe divided phi^2.
# Horizon excess = var_pe_indep (whole twisted budget) and = zeta contribution var.
out={"phi":phi,"sqrt_phi":sqrtphi,"total_rms":total_rms,"rms_pe_indep_7680":rms_pe_indep,"var_pe_indep":var_pe_indep,"rms_zeta_in_pe":rms_zeta_in_pe,"rms_phi_times_pe":rms_phi_pe,"ratio_pe_zeta":rms_pe_indep/total_rms}
for T in [21.02,50,100,320]:
 w=2/(0.25+T*T)  # amplitude-ish var scale? far_sum w approx 2/|rho|^2? values: T21 .00452 yes
 # energy excess approx w^2? Wait far_sum: excess eq tail using w as var coefficient? Check: w .00452, tail .00413, u63 d.01 => exp(2du)=3.53, w*(cosh-1)=.00452*1.83=.0083. Hmm their formula maybe w/2*(cosh-1)
 for d in [0.1,0.01,0.001]:
  # solve (w/2)*(cosh(2du)-1)=target
  for name,target in [("tail",0.00413123),("total",total_var),("pe_budget_times_phi2",var_pe_indep*phi*phi),("pe_zeta_share", (total_rms/phi)**2*phi*phi)]:
   # pe targets scaled back to zeta units: budget*phi^2 =2*total_var*phi huge; zeta share=total_var
   val=1+2*target/w
   u=math.acosh(val)/(2*d) if val>=1 else 0
   out[f"horizon_T{T}_d{d}_{name}"]=u
 # dilution delay: OFF in pe vs pe budget: excess_pe=(w/2)(cosh-1)/phi^2 = var_pe
 # => target zeta units var_pe*phi^2
# Selection models in twisted family: duplicate zeta family, align signs across xi
out["dup_zeta_family_pe_rms"]=math.sqrt(var_pe_indep + 3*(total_var/phi**2)) # replace var contribution 1x by 4x: +3
out["align_all_xi_pe_rms_upper"]= (7680*total_rms)/phi  # triangle, all same sign/phase
out["align_zeta_only_pe_rms"]=rms_pe_indep # negligible
# Moments ceiling exponent: primeError <= x^{8eps-1/2}; normalized sqrtx: <= x^{8eps}=e^{8eps u}
for eps in [0.001,0.01,0.05]:
 out[f"ceiling_growth_u1000_eps{eps}"]=math.exp(8*eps*1000)
 out[f"ceiling_growth_u100_eps{eps}"]=math.exp(8*eps*100)
# Monte Carlo twisted sum RMS, 7680 gaussian family sums scaled
random.seed(1); vals=[]
for _ in range(2000):
 s=sum(random.gauss(0,total_rms) for _ in range(200))/phi*math.sqrt(7680/200) # scaled approx
 vals.append(s)
out["mc_pe_rms_approx"]=math.sqrt(sum(v*v for v in vals)/len(vals))
json.dump(out,open('results.json','w'),indent=1)
print(json.dumps(out,indent=1))
