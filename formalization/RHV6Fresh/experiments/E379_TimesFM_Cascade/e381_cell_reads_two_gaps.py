#!/usr/bin/env python3
"""E381 — la cellule du miroir lit-elle deux écarts ? Calcul EXACT (inégalité fermée) sur 2 M rangs.
z* à la hauteur T_n, rayon 1-β*, phase φ*=arctan(T_n/(1-β)) (TrueTower.phase_eq), pivot p_{n+2}=expectedMinimumPrime(z*), occurrence Occ(z*)=p_{n+1}.
Anneau (C_k, C_{k+1}] avec k=⌈(T log p_{n+2} − φ)/π⌉−1 (pivotCoordinate). L_n = [Occ(z*) ≤ C⁻] i.e. p_{n+1} ≤ C_k  (la cellule lit p_{n+1} ET p_{n+2}).
Théorie : P(L)≈min(1, T_n log(p_{n+2}/p_{n+1})/π) (phase équirépartie). Candidats : ON (1-β=1/2), OFF δ∈{0.05,0.2} (1-β=1/2+δ)."""
import numpy as np, json, pathlib
HERE=pathlib.Path(__file__).resolve().parent; D=np.load(HERE/'series'/'rank_series.npz'); T=D['T']; p=D['p']
n=np.arange(len(T)-2)                       # rang 0-based : zéro n, premiers p[n+1]=Occ, p[n+2]=pivot (z_n ↔ p_n)
Tn=T[n]; pa=p[n+1]; pb=p[n+2]; lp=np.log(pb)
OUT={}; WIN=[(1_000,10_000),(10_000,100_000),(100_000,500_000),(500_000,1_000_000),(1_000_000,1_500_000),(1_500_000,2_000_000)]
for tag,b in (('ON',0.5),('OFF_d0.05',0.55),('OFF_d0.2',0.7)):
    phi=np.arctan(Tn/b); k=np.ceil((Tn*lp-phi)/np.pi)-1; Cm=np.exp((phi+k*np.pi)/Tn); Cp=np.exp((phi+(k+1)*np.pi)/Tn)
    assert np.all((Cm<pb*(1+1e-12))&(pb<=Cp*(1+1e-12))), 'anneau ne contient pas le pivot'
    L=(pa<=Cm); th=np.minimum(1,Tn*np.log(pb/pa)/np.pi)
    OUT[tag]={f'{a}-{c}':{'rate':float(L[a:c].mean()),'theory':float(th[a:c].mean()),'T_mid':float(Tn[(a+c)//2])} for a,c in WIN}
    OUT[tag]['L_series_blocks2000']=[float(L[i:i+2000].mean()) for i in range(0,len(L)-2000,2000)]
    # cas L=0 suffisant ? premier cas à hauteur croissante où L=1
    OUT[tag]['last_L1_rank']=int(np.flatnonzero(L)[-1]); OUT[tag]['frac_L1_total']=float(L.mean())
np.save(HERE/'series'/'e381_blocks.npy',np.array(OUT['ON']['L_series_blocks2000']))
(HERE/'e381_results.json').write_text(json.dumps(OUT,indent=1))
for tag in ('ON','OFF_d0.05','OFF_d0.2'):
    print(tag,'last L=1 at rank',OUT[tag]['last_L1_rank'])
    for w,v in OUT[tag].items():
        if isinstance(v,dict): print(f'  {w:>20s} rate {v["rate"]:.4f} theory {v["theory"]:.4f}  T≈{v["T_mid"]:.0f}')
