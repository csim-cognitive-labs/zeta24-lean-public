import math,json
from pathlib import Path
import numpy as np, mpmath as mp
from scipy.signal import find_peaks
rng=np.random.default_rng(2026081206); X=20_000_000; N=32768

def sieve(n):
 a=np.ones(n+1,dtype=np.bool_);a[:2]=False
 for p in range(2,int(math.isqrt(n))+1):
  if a[p]:a[p*p:n+1:p]=False
 return np.flatnonzero(a).astype(np.int64)
def detr(y,u):
 A=np.column_stack([np.ones_like(u),u]);c=np.linalg.lstsq(A,y,rcond=None)[0];return y-A@c
pr=sieve(X);p=pr[pr>3];l=p[:-1];r=p[1:];gap=r-l;res=gap.astype(float)-np.log(l.astype(float));ur=np.log(r.astype(float));cum=np.concatenate([[0.],np.cumsum(res)])
u=np.linspace(math.log(1e4),math.log(X),N);idx=np.searchsorted(ur,u,side='right');T=detr(cum[idx]/np.sqrt(np.exp(u)),u)
sp=np.abs(np.fft.rfft(T*np.hanning(N)))**2;ga=2*math.pi*np.fft.rfftfreq(N,d=u[1]-u[0]);sel=(ga>=8)&(ga<=250);gs=ga[sel];ss=sp[sel];pk,_=find_peaks(ss);top=pk[np.argsort(ss[pk])[::-1][:160]];peak_g=gs[top]
mp.mp.dps=40;z=np.array([float(mp.im(mp.zetazero(k))) for k in range(1,101)]);targets=z[:20];resol=2*math.pi/(u[-1]-u[0]);half=resol/2
pairs=[]
for i,t in enumerate(targets):
 for j,q in enumerate(peak_g): pairs.append((abs(t-q),i,j))
pairs.sort();used_i=set();used_j=set();matches=[]
for d,i,j in pairs:
 if d>=half: break
 if i not in used_i and j not in used_j:
  used_i.add(i);used_j.add(j);matches.append((i,j,d))
coef=lambda g: abs((2/N)*np.sum(T*np.exp(-1j*g*u)))
true=np.array([coef(g) for g in targets]);
upper=float(z[24]+5); decsets=[]
for rep in range(500):
 vals=[]
 while len(vals)<20:
  q=float(rng.uniform(8,upper))
  if np.min(abs(z[:25]-q))>half: vals.append(q)
 da=np.array([coef(q) for q in vals]);decsets.append(float(np.median(true)/np.median(da)))
out={'resolution':resol,'half_resolution':half,'unique_blind_match_count':len(matches),'matches':[{'k':i+1,'true':float(targets[i]),'peak':float(peak_g[j]),'error':float(d)} for i,j,d in sorted(matches)],'true_targeted_median':float(np.median(true)),'true_over_random_decoy_median_distribution':{'median':float(np.median(decsets)),'q05':float(np.quantile(decsets,.05)),'q95':float(np.quantile(decsets,.95)),'fraction_ratio_le_1':float(np.mean(np.array(decsets)<=1))}}
Path('E0_STRICT.json').write_text(json.dumps(out,indent=2));print(json.dumps(out,indent=2))
