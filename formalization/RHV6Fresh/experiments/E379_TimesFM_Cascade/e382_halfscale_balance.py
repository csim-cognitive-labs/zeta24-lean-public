#!/usr/bin/env python3
"""E382 — bilan demi-échelle lu aux occurrences x=p_n. h(x)=Re Σ_ρ (1−2^{1−ρ}) x^{ρ−1/2}/(ρ(ρ+1)) (5000 premiers zéros ON ; troncation contrôlée E377).
D_n = Σ_{m≤n} h(p_m) sur 4 fenêtres de 40 000 rangs. Témoin OFF selon hProfile : à n0 le zéro ON z_{n0} est remplacé par la paire (β+iT, 1−β+iT)
(deux membres à la même hauteur, constellation avec conjugués : facteur 2 Re). Jumeau : écart-type des incréments de D par blocs, exposant de Hurst, et dérive OFF−ON
comparée à la fluctuation ON (rapport signal/bruit du bilan)."""
import numpy as np, json, pathlib
HERE=pathlib.Path(__file__).resolve().parent; D=np.load(HERE/'series'/'rank_series.npz'); T=D['T']; p=D['p']
K=5000; rho_on=0.5+1j*T[:K]
def term(rho,x):                     # contribution (avec conjugué) d'un zéro ρ au point x
    return 2*np.real((1-2**(1-rho))*np.exp((rho-0.5)*np.log(x))/(rho*(rho+1)))
def h(x,rhos,chunk=2000):
    out=np.zeros(len(x)); lx=np.log(x)
    for j in range(0,len(x),chunk):
        l=lx[j:j+chunk,None]; r=rhos[None,:]; out[j:j+chunk]=np.sum(2*np.real((1-2**(1-r))*np.exp((r-0.5)*l)/(r*(r+1))),axis=1)
    return out
def hurst(x,hs=(8,32,128,512,2048,8192)):
    v=[np.var(x[hh:]-x[:-hh]) for hh in hs]; return float(np.polyfit(np.log(hs),np.log(v),1)[0]/2)
WIN={'w1':(20_000,60_000),'w2':(200_000,240_000),'w3':(1_000_000,1_040_000),'w4':(1_900_000,1_940_000)}; OUT={}
for wn,(a,b) in WIN.items():
    x=p[a:b]; hon=h(x,rho_on); Don=np.cumsum(hon)
    r={'h_std':float(hon.std()),'h_mean':float(hon.mean()),'D_range':[float(Don.min()),float(Don.max())],'hurst_D':hurst(Don),'D_final_over_sqrtN':float(Don[-1]/np.sqrt(len(x)))}
    for n0 in (1_000,100_000):
        for beta in (0.45,0.30):
            Tz=T[n0-1]; rh=np.array([beta+1j*Tz,1-beta+1j*Tz]); on=np.array([0.5+1j*Tz])
            diff=h(x,rh)-h(x,on)           # OFF − ON : même hauteur, deux membres
            dD=np.cumsum(diff); r[f'OFF_n0={n0}_b={beta}']={'max_abs_h_shift':float(np.abs(diff).max()),'max_abs_dD':float(np.abs(dD).max()),'snr_dD_over_D_std':float(np.abs(dD).max()/Don.std())}
    OUT[wn]=r; print(wn,{k:(v if not isinstance(v,dict) else {kk:round(vv,6) for kk,vv in v.items()}) for k,v in r.items()},flush=True)
(HERE/'e382_results.json').write_text(json.dumps(OUT,indent=1))
