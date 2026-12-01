#!/usr/bin/env python3
"""E328: exact counting contributions of the first three ON zeros around li(x).
Run: python e328_three_zeros_around_li.py
Requires numpy scipy matplotlib. Outputs two PNG, two SVG, CSV and JSON.
The normalized ON oscillations have constant radius; the counting channel does not.
"""
from pathlib import Path
import csv, json, math
import numpy as np
from scipy.special import expi, exp1
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

OUT=Path(__file__).resolve().parent
T=np.array([14.134725141734693,21.022039638771555,25.01085758014569])
RHO=.5+1j*T
COL=["#1764b0","#dc791b","#8256c9"]
X0=10.25; XMAX=300.; N=5000
x=np.linspace(X0,XMAX,N); u=np.log(x)
def sieve(n):
    s=np.ones(n+1,dtype=bool); s[:2]=False
    for p in range(2,math.isqrt(n)+1):
        if s[p]: s[p*p::p]=False
    return np.flatnonzero(s)
P=sieve(math.ceil(XMAX))
def mu(n):
    k=0; d=2
    while d*d<=n:
        if n%d==0:
            n//=d; k+=1
            if n%d==0: return 0
        d+=1
    return -1 if (k+(n>1))%2 else 1
def correction(v):
    v=np.atleast_1d(v)
    return -np.log(2)+np.sum(exp1(2*np.arange(1,49)[:,None]*v[None,:]),axis=0)
def bj(v):
    v=np.atleast_1d(v)
    return -2*np.real(expi(RHO[:,None]*v[None,:]))
def prime_count_mid(y):
    return np.searchsorted(P,y,side="left").astype(float)+.5*np.isin(y,P)
def prime_power_count_mid(y):
    vals=[]; weights=[]
    for p in P:
        z=int(p); k=1
        while z<=XMAX:
            vals.append(z); weights.append(1/k); z*=int(p); k+=1
    idx=np.argsort(vals); a=np.array(vals)[idx]; w=np.array(weights)[idx]
    cw=np.r_[0,np.cumsum(w)]
    lo=np.searchsorted(a,y,side="left"); hi=np.searchsorted(a,y,side="right")
    return cw[lo]+.5*(cw[hi]-cw[lo])

li=expi(u); F=li+correction(u); b=bj(u)
J3=F+b.sum(axis=0); Jexact=prime_power_count_mid(x)
B=np.zeros_like(x); a=np.zeros((3,len(x)))
for m in range(1,int(np.floor(np.log(XMAX)/np.log(2)))+1):
    if not mu(m): continue
    mask=x>=2**m; v=u[mask]/m
    B[mask]+=(mu(m)/m)*(expi(v)+correction(v))
    a[:,mask]+=(mu(m)/m)*bj(v)
pi3=B+a.sum(axis=0); piexact=prime_count_mid(x)
q=np.exp(1j*T[:,None]*u[None,:])/RHO[:,None]
qn=np.real(q)
env=2*np.sqrt(x)[None,:]/(np.abs(RHO)[:,None]*u[None,:])
Q=np.sum(q,axis=0); resultant=2*np.sqrt(x)/u*np.abs(Q)
initial_b=b[:,0]; initial_deriv=-2*np.real(np.exp((RHO-1)*u[0])/u[0])
frequency=T/(2*np.pi*X0)
plt.rcParams.update({"font.size":9,"axes.spines.top":False,"axes.spines.right":False,"figure.dpi":140})
fig,ax=plt.subplots(4,1,figsize=(14,15),sharex=True,gridspec_kw={"height_ratios":[1.15,1.15,1.1,1]})
ax[0].plot(x,li,color=".5",lw=1.6,label="li(x)")
ax[0].plot(x,B,color=".2",ls="--",label="Corrected background B_M")
for j in range(3):
    ax[0].plot(x,B+a[:j+1].sum(axis=0),color=COL[j],lw=1.05,label=f"Background + zeros 1..{j+1} (pi)")
ax[0].step(x,piexact,where="post",color="black",lw=1.1,label="Prime count (sieve)")
ax[0].set_ylabel("Prime count"); ax[0].legend(ncol=3,fontsize=7)
ax[0].set_title("E328: three ON zeros, exact counting channels around li(x)")
for j in range(3):
    ax[1].plot(x,a[j],color=COL[j],lw=1,label=f"a{j+1}(x), pi channel")
ax[1].plot(x,a.sum(axis=0),color="black",lw=1.8,label="Three-zero sum")
ax[1].plot(x,piexact-B,color="#c62828",lw=1,label="Expected collective pi - B_M")
ax[1].axhline(0,color=".5",lw=.7); ax[1].set_ylabel("pi correction"); ax[1].legend(ncol=2,fontsize=8)
for j in range(3):
    ax[2].plot(x,b[j],color=COL[j],lw=1,label=f"b{j+1}(x), exact Ei")
ax[2].plot(x,b.sum(axis=0),color="black",lw=1.8,label="Three-zero sum")
ax[2].plot(x,Jexact-F,color="#c62828",lw=1,label="Expected collective J - F")
ax[2].axhline(0,color=".5",lw=.7); ax[2].set_ylabel("J correction"); ax[2].legend(ncol=2,fontsize=8)
for j in range(3):
    ax[3].plot(x,qn[j],color=COL[j],lw=.9,label=f"Z{j+1}: constant ON radius {1/abs(RHO[j]):.5f}")
ax[3].axhline(0,color=".5",lw=.7); ax[3].set_ylabel("Normalized ON signal")
ax[3].set_xlabel("x (linear prime-number axis)"); ax[3].legend(ncol=3,fontsize=8)
fig.tight_layout()
for ext in ["png","svg"]: fig.savefig(OUT/("E328_comparaison_li_trois_zeros."+ext),dpi=170,bbox_inches="tight")
plt.close(fig)
fig,ax=plt.subplots(3,1,figsize=(14,10),sharex=True)
for j in range(3):
    ax[0].plot(x,b[j],color=COL[j],lw=1,label=f"Z{j+1}, exact Ei")
    ax[0].plot(x,env[j],color=COL[j],ls=":",lw=.8)
    ax[0].plot(x,-env[j],color=COL[j],ls=":",lw=.8)
ax[0].set_title("Exact J-channel contributions; dotted: leading asymptotic envelopes")
ax[0].set_ylabel("Contribution to J(x)"); ax[0].legend(ncol=3)
ax[1].plot(x,b.sum(axis=0),color="black",label="Exact three-zero sum")
ax[1].plot(x,resultant,color="#b33939",ls="--",label="Leading-order resultant envelope")
ax[1].plot(x,-resultant,color="#b33939",ls="--")
ax[1].plot(x,Jexact-F,color=".45",label="Collective J - F")
ax[1].set_ylabel("Sum / correction"); ax[1].legend()
for j in range(3):
    ax[2].plot(x,T[j]/(2*np.pi*x),color=COL[j],label=f"Z{j+1}: T={T[j]:.6f}")
ax[2].set_ylabel("Cycles per x unit"); ax[2].set_xlabel("x"); ax[2].legend(ncol=3)
fig.tight_layout()
for ext in ["png","svg"]: fig.savefig(OUT/("E328_frequences_amplitudes."+ext),dpi=170,bbox_inches="tight")
plt.close(fig)
rows=[]
for j in range(3):
    rows.append(dict(signal=f"Z{j+1}",T=float(T[j]),beta=.5,
        rayon_ON_constant=float(1/abs(RHO[j])),frequence_log_cycles=float(T[j]/(2*np.pi)),
        frequence_x_initiale=float(frequency[j]),periode_x_initiale=float(1/frequency[j]),
        contribution_J_exacte_initiale=float(initial_b[j]),
        amplitude_J_asymptotique_initiale=float(env[j,0]),
        derivee_J_initiale=float(initial_deriv[j]),contribution_pi_initiale=float(a[j,0])))
with (OUT/"E328_parametres_initiaux.csv").open("w",newline="") as f:
    w=csv.DictWriter(f,fieldnames=rows[0].keys());w.writeheader();w.writerows(rows)
report=dict(x_initial=X0,x_max=XMAX,zero_heights=T.tolist(),
    sum_J_exact_initial=float(initial_b.sum()),sum_J_exact_slope_initial=float(initial_deriv.sum()),
    sum_J_asymptotic_resultant_envelope_initial=float(resultant[0]),
    sum_J_asymptotic_resultant_phase_initial=float(np.angle(Q[0])),
    sum_pi_exact_initial=float(a[:,0].sum()),pi_minus_B_initial=float(piexact[0]-B[0]),
    pi_minus_li_initial=float(piexact[0]-li[0]),
    initial_J_complement=float(Jexact[0]-F[0]-initial_b.sum()),
    initial_pi_complement=float(piexact[0]-B[0]-a[:,0].sum()),
    rms_pi_error_3=float(np.sqrt(np.mean((piexact-pi3)**2))),
    rms_J_error_3=float(np.sqrt(np.mean((Jexact-J3)**2))),
    limitations="Three known zeros only; omitted zeros and discontinuities remain; no RH proof.")
(OUT/"E328_resultats.json").write_text(json.dumps(report,indent=2,ensure_ascii=False))
print(json.dumps(report,indent=2,ensure_ascii=False))
