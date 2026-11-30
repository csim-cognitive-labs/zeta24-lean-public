"""Reproduce 13 diagnostic plots and CSVs. Requires numpy, scipy, matplotlib."""
import csv, json
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from scipy.special import expi
from scipy.integrate import quad
P=Path(__file__).resolve().parent
T=35.5; B=.3
TS=np.array([14.134725141734694,21.022039638771555,25.01085758014569,30.4248761258595,32.93506158773919,37.58617815882567,40.9187190121475,43.327073280915,48.005150881167,49.7738324776723])
def primes(n):
 a=np.ones(n+1,bool);a[:2]=False
 for k in range(2,int(n**.5)+1):
  if a[k]:a[k*k::k]=False
 return np.flatnonzero(a)
PS=primes(750)[:129]
def s(b,t,x):return -2*np.real(expi((b+1j*t)*np.log(x)))
def f(x):
 x=np.asarray(x)
 nodes=np.linspace(2,730,400)
 q=[quad(lambda z:1/(z*(z*z-1)*np.log(z)),float(v),np.inf,epsabs=2e-11)[0] for v in nodes]
 return np.real(expi(np.log(x)))-np.log(2)+np.interp(x,nodes,q)
def j(x):
 x=np.asarray(x);r=np.zeros_like(x,dtype=float)
 for p in PS:
  k=1
  while p**k<=np.max(x):
   r+=(x>=p**k)/k;k+=1
 return r
def save(name,title,series,xlabel="x",ylabel="correction",horizontal=False):
 fig,ax=plt.subplots(figsize=(13,5))
 for x,y,label in series:ax.plot(x,y,label=label)
 if horizontal:ax.axhline(0,color="gray",lw=.7)
 ax.set(title=title,xlabel=xlabel,ylabel=ylabel);ax.grid(alpha=.2);ax.legend(fontsize=8)
 fig.tight_layout();fig.savefig(P/name,dpi=140);plt.close(fig)
x=np.linspace(2.01,60,3000);fx=f(x);on=np.array([s(.5,t,x) for t in TS]);pair=s(B,T,x)+s(1-B,T,x)
save("E345_01_comptage_OFF.png","Counting: certified ON preserved; synthetic OFF added",
 [(x,j(x),"J0"),(x,fx,"F"),(x,fx+on[:3].sum(axis=0),"F+S3"),(x,fx+on[:10].sum(axis=0),"F+S10"),(x,fx+on[:5].sum(axis=0)+pair,"F+S5+OFF")],ylabel="count")
save("E345_02_contributions_OFF.png","OFF counting contributions",
 [(x,s(B,T,x),"OFF"),(x,s(1-B,T,x),"mirror"),(x,pair,"pair")])
u=np.linspace(np.log(2),np.log(730),3500)
save("E345_03_tours_stables.png","Normalized towers: fixed modulus and log-frequency",
 [(u,np.cos(T*u-np.arctan(T/b)),str(b)) for b in (B,1-B)],xlabel="u=log(x)")
k=np.arange(1,60)
c=lambda b,t:(np.arctan(t/b)+k*np.pi)/t
cl=c(B,T);cr=c(1-B,T);c5=c(.5,TS[4]);c6=c(.5,TS[5])
save("E345_04_contacts.png","Mirror contacts",
 [(k,cl,"OFF"),(k,cr,"mirror"),(k,c5,"ON Z5"),(k,c6,"ON Z6")],xlabel="k",ylabel="log(contact)")
a=PS[:-1].astype(float);z=PS[1:].astype(float);mid=np.sqrt(a*z)
D=(j(z)-j(a))-(f(z)-f(a))
d=np.array([s(.5,t,z)-s(.5,t,a) for t in TS])
off=s(B,T,z)-s(B,T,a)+s(1-B,T,z)-s(1-B,T,a)
r=D-d[:5].sum(axis=0)
save("E345_05_ecarts_et_complement.png","128 prime gaps: correction and required residual",
 [(mid,D,"D"),(mid,d[:5].sum(axis=0),"5 ON"),(mid,d[:5].sum(axis=0)+off,"5 ON+OFF"),(mid,r-off,"required residual")])
save("E345_06_cumul.png","Cumulative gap effects",
 [(mid,np.cumsum(off),"OFF"),(mid,np.cumsum(r),"measured residual"),(mid,np.cumsum(r-off),"required residual")])
h=1e-4
der=(s(B+h,T,z)-s(B+h,T,a)-s(B-h,T,z)+s(B-h,T,a))/(2*h)
save("E346_A_sensibilite.png","Radial sensitivity",
 [(mid,off,"OFF pair"),(mid,der,"d/d beta lower member")])
save("E346_B_bilateral.png","Spectral neighborhood: ON Z5, OFF, ON Z6",
 [(mid,d[4],"ON Z5"),(mid,off,"OFF pair"),(mid,d[5],"ON Z6"),(mid,d[4]+off+d[5],"combined")])
save("E346_C_marges_contacts.png","Contact margins",
 [(k,c5-cl,"Z5 minus OFF"),(k,cl-c6,"OFF minus Z6"),(k,cl-cr,"mirror offset")],xlabel="k",ylabel="log margin",horizontal=True)
save("E346_D_complement.png","Measured residual is not an independent bound",
 [(mid,D-d[:n].sum(axis=0),f"after {n} ON") for n in (3,5,10)]+[(mid,r-off,"required after OFF")])
bg=np.linspace(.12,.48,41);tg=np.linspace(34.4,36.6,65)
cost=np.array([[np.mean((r-(s(b,t,z)-s(b,t,a)+s(1-b,t,z)-s(1-b,t,a)))**2)**.5 for t in tg] for b in bg])
fig,ax=plt.subplots(figsize=(12,5));im=ax.pcolormesh(tg,bg,cost,shading="auto");ax.plot([T],[B],"rx")
ax.set(xlabel="T",ylabel="beta",title="E346-E: truncated residual fit (not an admissibility proof)")
fig.colorbar(im,ax=ax);fig.tight_layout();fig.savefig(P/"E346_E_admissibilite.png",dpi=140);plt.close(fig)
ref=2*(s(.5,T,z)-s(.5,T,a))
save("E346_F_miroir.png","OFF versus synthetic double ON (not substitution)",
 [(mid,off,"OFF"),(mid,ref,"synthetic ON reference"),(mid,off-ref,"difference")])
ws=np.array([1,2,4,8,16,32])
rms=lambda q,w:np.mean(np.convolve(q,np.ones(w),mode="valid")**2)**.5
save("E346_G_fenetres.png","Collective windows: RMS of summed gap contributions",
 [(ws,[rms(off,w) for w in ws],"OFF"),(ws,[rms(r-off,w) for w in ws],"required residual")],xlabel="window size",ylabel="RMS")
with (P/"ecarts_OFF_128.csv").open("w",newline="") as file:
 w=csv.writer(file);w.writerow(["p","p_next","D","S5","OFF","residual_ON","residual_required"])
 w.writerows(zip(a,z,D,d[:5].sum(axis=0),off,r,r-off))
with (P/"contacts_OFF.csv").open("w",newline="") as file:
 w=csv.writer(file);w.writerow(["k","ON_Z5","OFF_lower","OFF_mirror","ON_Z6"]);w.writerows(zip(k,c5,cl,cr,c6))
results=dict(scenario="synthetic new-height OFF; no substitution",beta=B,mirror_beta=1-B,T=T,prime_gaps=len(D),rms_off_gap=float(np.mean(off**2)**.5),max_abs_off_gap=float(np.max(np.abs(off))),rms_residual_5on=float(np.mean(r**2)**.5),rms_required_residual=float(np.mean((r-off)**2)**.5),figures_generated=13)
(P/"results_recomputed.json").write_text(json.dumps(results,indent=2))
print(results)
