#!/usr/bin/env python3
"""E337: single counting-plane diagnostic. Known zeros are validation INPUTS, not reconstructed."""
import csv,json
from pathlib import Path
import numpy as np,mpmath as mp
from scipy.integrate import quad
from scipy.optimize import brentq
from sympy import primerange
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
O=Path(__file__).resolve().parent
mp.mp.dps=32
T=[14.134725141734693,21.022039638771555,25.01085758014569]
Z=[complex(.5,t) for t in T]
atoms=[]
for p in primerange(2,101):
 n,k=int(p),1
 while n<=100:
  atoms.append((n,1/k));n*=p;k+=1
atoms.sort()
def J(x):
 return sum(w if n<x-1e-10 else w/2 if abs(n-x)<1e-10 else 0 for n,w in atoms)
def F(x):
 return float(mp.li(x))-np.log(2)+quad(lambda t:1/(t*(t*t-1)*np.log(t)),x,np.inf,epsabs=2e-12)[0]
def c(x,z):return -2*float(mp.re(mp.ei(z*mp.log(x))))
xs=np.linspace(2,100,260)
f=np.array([F(x) for x in xs]);j=np.array([J(x) for x in xs])
cs=np.array([[c(x,z) for x in xs] for z in Z])
fig,ax=plt.subplots(figsize=(11,6))
ax.plot(xs,f,label="F(x) exact background",lw=2)
for i in (1,2,3):ax.plot(xs,f+cs[:i].sum(axis=0),label=f"F + first {i} pairs",lw=1.2)
ax.step(xs,j,where="post",label="J0(x) sampled",color="black",alpha=.65)
ax.set(xlabel="x",ylabel="prime-power counting value",title="E337 — single counting plane (known zeros as inputs)")
ax.legend(fontsize=8);ax.grid(alpha=.2);fig.tight_layout();fig.savefig(O/"counting_plane.png",dpi=160);plt.close(fig)
fig,ax=plt.subplots(figsize=(11,5))
for i in range(3):ax.plot(xs,cs[i],label=f"Z{i+1}: T={T[i]:.5f}")
ax.axhline(0,color="black",lw=.8)
ax.set(xlabel="x",ylabel="contribution relative to F(x)",title="E337 — individual counting contributions")
ax.legend();ax.grid(alpha=.2);fig.tight_layout();fig.savefig(O/"individual_contributions.png",dpi=160);plt.close(fig)
contacts={}
for i,z in enumerate(Z):
 roots=[]
 for k in range(len(xs)-1):
  if cs[i,k]*cs[i,k+1]<0:roots.append(brentq(lambda x:c(x,z),xs[k],xs[k+1],xtol=1e-11))
 contacts[f"Z{i+1}"]=roots
rows=[]
for x in [2,3,4,5,7,8,9,11,13,17,23,37,53,79,100]:
 v=[c(x,z) for z in Z];rows.append(dict(x=x,F=F(x),J0=J(x),D=J(x)-F(x),c1=v[0],c2=v[1],c3=v[2],residual3=J(x)-F(x)-sum(v)))
with (O/"samples.csv").open("w",newline="") as h:
 w=csv.DictWriter(h,fieldnames=rows[0].keys());w.writeheader();w.writerows(rows)
result=dict(status="diagnostic only",source="known ON zeros, not prime-only reconstruction",domain=[2,100],atoms=len(atoms),contacts_Ei=contacts,max_abs_residual=float(np.max(np.abs(j-f-cs.sum(axis=0)))),mean_abs_residual=float(np.mean(np.abs(j-f-cs.sum(axis=0)))),warning="Ei intersections differ from canonical tangent contacts; x=1 singular; sampled J0 misses exact jump locations")
(O/"results.json").write_text(json.dumps(result,indent=2))
print(json.dumps(result,indent=2))
