import math,json
from pathlib import Path
import numpy as np, mpmath as mp
rng=np.random.default_rng(2026081204); XMAX=20_000_000; KFIT=15

def sieve(n):
 a=np.ones(n+1,dtype=np.bool_); a[:2]=False
 for p in range(2,int(math.isqrt(n))+1):
  if a[p]: a[p*p:n+1:p]=False
 return np.flatnonzero(a).astype(np.int64)
def nv(v):
 n=np.linalg.norm(v); return v/n if n>1e-30 else v
def coh(a,b): return float(abs(np.vdot(nv(a),nv(b))))
pr=sieve(XMAX);p=pr[pr>3];l=p[:-1];r=p[1:];g=r-l;cls=(g%6).astype(np.int8);res=g.astype(float)-np.log(l.astype(float));ul=np.log(l.astype(float))
mp.mp.dps=40; gam=np.array([float(mp.im(mp.zetazero(k))) for k in range(1,KFIT+1)])
edges=np.linspace(math.log(1e4),math.log(XMAX),4); data=[]
for i in range(3):
 idx=np.flatnonzero((ul>=edges[i])&(ul<edges[i+1])); idx=np.sort(rng.choice(idx,min(50000,len(idx)),replace=False)); u=ul[idx]; rr=res[idx]; lab=cls[idx]
 Z=rr[None,:]*np.exp(-1j*gam[:,None]*u[None,:])
 data.append((Z,lab))
def vectors(Z,lab):
 return np.stack([np.array([Z[:,lab==c].sum(axis=1) for c in (0,2,4)]).T],axis=0)[0]
def stat(labs):
 V=[vectors(data[w][0],labs[w]) for w in range(3)]
 per=[]
 for k in range(KFIT): per.append(np.mean([coh(V[0][k],V[1][k]),coh(V[0][k],V[2][k]),coh(V[1][k],V[2][k])]))
 return float(np.median(per)),per
real,per=stat([d[1] for d in data]); null=[]
for rep in range(100):
 labs=[]
 for Z,lab in data:
  sh=lab.copy(); rng.shuffle(sh); labs.append(sh)
 null.append(stat(labs)[0])
out={'real_median':real,'per_gamma':per,'null_medians':null,'null_median':float(np.median(null)),'null_q95':float(np.quantile(null,.95)),'empirical_fraction_null_ge_real':float(np.mean(np.array(null)>=real))}
Path('/mnt/data/height_grammar_campaign/E3_NULL100.json').write_text(json.dumps(out,indent=2))
print(json.dumps({k:v for k,v in out.items() if k not in ('null_medians','per_gamma')},indent=2))
