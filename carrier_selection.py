#!/usr/bin/env python3
"""Sélection porteurs Tours axe réel.
Poids zeroMult m_i inconnu canal contacts. Modèles sélection sur 200 Tours connues,
queue >200 fixée au résidu variance identifié. Raccords: contributions c_i(p),
bornes somme autres selon contraintes m. Aucune claim RH."""
import math, json
import numpy as np, mpmath as mp
mp.mp.dps=15
rng=np.random.default_rng(20261216)
def primes_upto(n):
 s=bytearray(b"\x01")*(n+1); s[0:2]=b"\x00\x00"
 for i in range(2,int(n**.5)+1):
  if s[i]: s[i*i::i]=b"\x00"*len(s[i*i::i])
 return [i for i,v in enumerate(s) if v]
PR=primes_upto(100000); PS=set(PR)
def Lambda(nu):
 if nu in PS: return math.log(nu)
 n=nu
 for q in PR:
  if q*q>n: break
  if n%q==0:
   while n%q==0: n//=q
   return math.log(q) if n==1 else 0.
 return 0.
def chord(f,a,p,b): return ((b-p)*f(a)+(p-a)*f(b))/(b-a)-f(p)
def J(rho,a,p,b):
 C=((b-p)*a**rho+(p-a)*b**rho)/(b-a)-p**rho
 return C/(rho*(rho-1))
def excess_rms(beta,tr):
 a,p,b=tr; Ts=np.linspace(14,2000,20000)
 E=(-2*np.real(J(beta+1j*Ts,a,p,b)+J((1-beta)-1j*Ts,a,p,b))+4*np.real(J(.5+1j*Ts,a,p,b)))
 return float(np.sqrt((E**2).mean()))
N=200
gam=np.array([float(mp.im(mp.zetazero(n))) for n in range(1,N+1)])
w=2/(.25+gam**2); total_var=.046201; tail_var=total_var-float(w.sum())
def stats(m):
 v=float((m*w).sum()+tail_var); shares=np.sort(m*w)[::-1]/v
 return dict(var=v,rms=math.sqrt(v),top1=float(shares[0]),top5=float(shares[:5].sum()),top10=float(shares[:10].sum()),top50=float(shares[:50].sum()),eff_carriers=float((m*w).sum()**2/((m*w)**2).sum()))
models={}
models['baseline_m1']=stats(np.ones(N))
for k in [1,5,10,50]:
 m=np.ones(N); m[:k]=0; models[f'delete_first{k}']=stats(m)
 m=np.ones(N); m[:k]=2; models[f'double_first{k}']=stats(m)
for name,gen in [
 ('bernoulli_keep90',lambda: rng.binomial(1,.9,N)),
 ('bernoulli_keep50',lambda: rng.binomial(1,.5,N)),
 ('poisson1',lambda: rng.poisson(1,N)),
 ('bernoulli_keep50_rescaled_mean1',lambda: 2*rng.binomial(1,.5,N))]:
 sims=[stats(gen().astype(float)) for _ in range(2000)]
 models[name]={key:dict(mean=float(np.mean([s[key] for s in sims])),sd=float(np.std([s[key] for s in sims])),q05=float(np.quantile([s[key] for s in sims],.05)),q95=float(np.quantile([s[key] for s in sims],.95))) for key in sims[0]}
# queue fit log w vs log gamma / rank
tail={}
for K in [10,25,50,100,200]:
 tail[str(K)]=dict(var_beyond=float(total_var-w[:K].sum()),rms_beyond=math.sqrt(total_var-w[:K].sum()),share_beyond=float((total_var-w[:K].sum())/total_var))
# raccords bounds
triples=[(97,101,103),(541,547,557),(1009,1013,1019),(4999,5003,5009)]
rows=[]
for tr in triples:
 a,p,b=tr; factor=(p-a)*(b-p)/(b-a)
 D=factor*sum(Lambda(nu)*(((nu-a)/(p-a)) if nu<=p else ((b-nu)/(b-p)))/nu for nu in range(a+1,b))
 main=lambda x:x*(math.log(x)-1-.5772156649015329)+math.log(2*math.pi)
 triv=lambda x:sum(x**(-2*k)/(2*k*(2*k+1)) for k in range(1,50))
 base=chord(main,a,p,b)-chord(triv,a,p,b)
 c=2*np.real(J(.5+1j*gam,a,p,b))
 rec=dict(triple=tr,D=D,base=base,sum_m1=float(c.sum()),residual_m1=float(base-c.sum()-D),
   rms_others_m1=float(np.sqrt((c**2).sum())),sum_abs=float(np.abs(c).sum()),
   pos_sum=float(c[c>0].sum()),neg_sum=float(c[c<0].sum()))
 # m in [0,M]: min/max sum
 for M in [1,2,3]:
  rec[f'bound_m0_{M}']=[float(M*c[c<0].sum()),float(M*c[c>0].sum())]
 # sum m=N, m>=0: all mass on max/min c
 rec['bound_sum_m_N_unbounded_each']=[float(N*c.min()),float(N*c.max())]
 # budget sum m_i w_i <= total_var (incl queue ignored, conservative for 200): Cauchy
 rec['cauchy_budget_bound']=float(math.sqrt(total_var*np.sum(c**2/w)))
 # budget exact baseline sum w_i: same with partial
 rec['cauchy_partial_budget_bound']=float(math.sqrt(w.sum()*np.sum(c**2/w)))
 # random selection others rms / sum sd
 for name,gen in [('keep90',lambda:rng.binomial(1,.9,N)),('keep50',lambda:rng.binomial(1,.5,N)),('poisson1',lambda:rng.poisson(1,N))]:
  sums=np.array([float((gen()*c).sum()) for _ in range(2000)])
  rec[f'sel_{name}_sum_mean']=float(sums.mean()); rec[f'sel_{name}_sum_sd']=float(sums.std())
 # delete first k absorption capacity rms others
 for k in [1,5,10,50]:
  rec[f'rms_others_delete_first{k}']=float(np.sqrt((c[k:]**2).sum()))
 for beta in [.49,.4,.3]:
  rec[f'off_beta_{beta}_rms']=excess_rms(beta,tr)
  rec[f'off_beta_{beta}_ratio_rms_others']=rec[f'off_beta_{beta}_rms']/rec['rms_others_m1']
 rows.append(rec)
out=dict(total_var=total_var,identified_rms=math.sqrt(total_var),tail_var_beyond200=tail_var,
 eff_carriers_baseline=models['baseline_m1']['eff_carriers'],models=models,tail=tail,raccords=rows)
json.dump(out,open('results.json','w'),indent=1)
print(json.dumps(out,indent=1))
