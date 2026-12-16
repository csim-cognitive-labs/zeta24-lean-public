#!/usr/bin/env python3
"""Caps + carrier selection, next attack. No RH claim.
200 known on-line towers, raccord chord contributions c_i(p).
Constraints tested separately and combined (LP relaxations):
 m_i>=1 (one_le_zeroMult at a true zero), m_i<=A0*log(gamma_i+3)
 (zeroMult_le_Ncount + local count, A0 existential; A0=1 optimistic),
 variance budget sum m_i w_i <= total identified variance,
 individual amplitude cap, sign/phase at contacts, local budget chain,
 prisoner horizon. Baseline m_i=1."""
import math, json
import numpy as np, mpmath as mp
mp.mp.dps=15
N=200
gam=np.array([float(mp.im(mp.zetazero(n))) for n in range(1,N+1)])
w=2/(.25+gam**2); total_var=.046201; tail_var=total_var-float(w.sum())
amp=np.sqrt(w)
def J(rho,a,p,b):
 C=((b-p)*a**rho+(p-a)*b**rho)/(b-a)-p**rho
 return C/(rho*(rho-1))
def excess_rms(beta,tr):
 a,p,b=tr; Ts=np.linspace(14,2000,20000)
 E=(-2*np.real(J(beta+1j*Ts,a,p,b)+J((1-beta)-1j*Ts,a,p,b))+4*np.real(J(.5+1j*Ts,a,p,b)))
 return float(np.sqrt((E**2).mean()))
def lp_bounds(c,lo,hi,budget=None):
 # min/max sum m_i c_i, lo<=m<=hi, optional sum m_i w_i<=budget. Greedy fractional knapsack from lo.
 base=float((lo*c).sum()); cap=hi-lo
 out={}
 for sense in ['min','max']:
  gain=c if sense=='max' else -c
  if budget is None:
   m=lo+np.where(gain>0,cap,0)
   out[sense]=float((m*c).sum())
  else:
   rem=budget-float((lo*w).sum())
   if rem<0: out[sense]=None; continue
   order=np.argsort(-(gain/w)); add=np.zeros(N)
   for i in order:
    if gain[i]<=0: break
    take=min(cap[i],rem/w[i]); add[i]=take; rem-=take*w[i]
   out[sense]=float(((lo+add)*c).sum())
 return out
triples=[(97,101,103),(541,547,557),(1009,1013,1019),(4999,5003,5009)]
rows=[]
for tr in triples:
 a,p,b=tr; c=2*np.real(J(.5+1j*gam,a,p,b)); others=c[1:]
 # contact parity proxy: contact log step pi/T, index floor(T log p/pi)
 k=np.floor(gam*math.log(p)/math.pi).astype(int); parity=np.where(k%2==0,1,-1)
 rec=dict(triple=tr,p=p,sum_all=float(c.sum()),sum_others=float(others.sum()),
  first=float(c[0]),pos_others=float(others[others>0].sum()),neg_others=float(others[others<0].sum()),
  sum_abs_others=float(np.abs(others).sum()),cancellation=float(abs(others.sum())/np.abs(others).sum()),
  n_pos=int((others>0).sum()),n_neg=int((others<0).sum()),
  sign_parity_agree=float(np.mean(np.sign(c)==parity)),
  sign_parity_agree_absweighted=float(np.sum(np.abs(c)*(np.sign(c)==parity))/np.sum(np.abs(c))),
  rms_others=float(np.sqrt((others**2).sum())))
 for A0 in [1,2]:
  hi=np.maximum(1,A0*np.log(gam+3)); lo=np.ones(N)
  rec[f'lp_m1_to_A0{A0}log']=lp_bounds(c,lo,hi)
  rec[f'lp_m1_to_A0{A0}log_plus_varbudget']=lp_bounds(c,lo,hi,total_var)
 rec['lp_m0_1']=lp_bounds(c,np.zeros(N),np.ones(N))
 rec['lp_m0_1_plus_varbudget']=lp_bounds(c,np.zeros(N),np.ones(N),total_var)
 # if m_i>=1 and variance budget total: baseline already uses sum w, slack=tail_var only
 rec['var_slack_over_baseline']=tail_var
 for beta in [.49,.4]:
  rec[f'off_{beta}_rms']=excess_rms(beta,tr)
 rows.append(rec)
# density / FrequencyCap calibration on known towers
unit_counts=[int(((gam>=t)&(gam<t+1)).sum()) for t in range(0,int(gam[-1])+1)]
max_unit=max(unit_counts); argmax_unit=int(np.argmax(unit_counts))
A0_needed=max_unit/math.log(argmax_unit+3) if argmax_unit else None
# amplitude caps and tail
amp_rows={}
for K in [1,5,10,50,100,200]:
 amp_rows[str(K)]=dict(sum_amp_firstK=float(amp[:K].sum()),rms_firstK=float(np.sqrt(w[:K].sum())),
  var_share=float(w[:K].sum()/total_var),max_amp_next=float(amp[K]) if K<N else None)
# local budget chain: transport product if raccord primes grow, beta=.5 and .75
chain={}
for beta in [.5,.6,.75]:
 Ms=np.array([101,547,1013,5003],float)
 chain[str(beta)]=float(np.prod((Ms[1:]/Ms[:-1])**beta))
# prisoner horizon: upper member escapes x^delta > norm ratio approx gamma_w/gamma_1
horizon={}
for idx in [1,9,49,199]:
 horizon[f'tower{idx+1}']={}
 for delta in [.01,.1,.25,.4]:
  ratio=gam[idx]/gam[0]; horizon[f'tower{idx+1}'][str(delta)]=float(ratio**(1/delta))
out=dict(N=N,gamma1=float(gam[0]),gamma200=float(gam[-1]),total_var=total_var,tail_var=tail_var,
 identified_rms=math.sqrt(total_var),eff_carriers=float(w.sum()**2/(w**2).sum()),
 max_unit_window_count=max_unit,argmax_unit_window=argmax_unit,A0_needed_baseline=float(A0_needed),
 amp=amp_rows,chain_transport_product=chain,horizon_escape_x=horizon,raccords=rows)
json.dump(out,open('results.json','w'),indent=1)
print(json.dumps(out,indent=1))
