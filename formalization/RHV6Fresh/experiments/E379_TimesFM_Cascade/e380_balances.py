#!/usr/bin/env python3
"""E380 — bilans de grammaire sur 2 M de rangs. États de la transition p_{k-1}→p_k (mod 6) : 11, 15, 51, 55.
B_k = N15−N51 (théorème d'alternance : |B|≤1, vérifié) ; A_k = N11−N55 (aucun théorème). Jumeau : exposant de Hurst / loi de variation
Var(A_{k+h}−A_k) ~ h^{2H} par régression log-log sur h∈[16,65536] ; témoin Cramér : transitions i.i.d. de même fréquences d'états
(avec alternance reconstruite pour 15/51 ; 11 et 55 tirés i.i.d. équiprobables) ; témoin permuté par blocs 64."""
import numpy as np, json, pathlib
HERE=pathlib.Path(__file__).resolve().parent; D=np.load(HERE/'series'/'rank_series.npz'); p=D['p'].astype(np.int64); m=p%6
a=m[:-1]; b=m[1:]; ok=(np.arange(1,len(p))>=3)
s11=(a==1)&(b==1)&ok; s55=(a==5)&(b==5)&ok; s15=(a==1)&(b==5)&ok; s51=(a==5)&(b==1)&ok
A=np.cumsum(s11.astype(np.int64)-s55); B=np.cumsum(s15.astype(np.int64)-s51); assert np.abs(B).max()<=1
rng=np.random.default_rng(380); N=len(A)
# témoin Cramér : même nombre d'événements 11/55 mais signe i.i.d. équiprobable aux mêmes positions
pos=np.flatnonzero(s11|s55); sg=rng.choice([1,-1],len(pos)); Ac=np.zeros(N,dtype=np.int64); Ac[pos]=sg; Ac=np.cumsum(Ac)
# témoin permuté par blocs de 1024 des pas ±1 (conserve les bilans locaux)
step=(s11.astype(np.int64)-s55); nb=N//1024; blocks=step[:nb*1024].reshape(nb,1024); Ap=np.cumsum(blocks[rng.permutation(nb)].reshape(-1))
def hurst(x,hs=(16,64,256,1024,4096,16384,65536)):
    v=[np.var(x[h::h]-x[:-h:h]) if False else np.var(x[h:]-x[:-h]) for h in hs]; sl=np.polyfit(np.log(hs),np.log(v),1)[0]/2; return float(sl),[float(t) for t in v]
H,vr=hurst(A.astype(float)); Hc,_=hurst(Ac.astype(float)); Hp,_=hurst(Ap.astype(float))
# loi par fenêtre de hauteur : max|A| et écart-type par fenêtre de 250k rangs
win={f'{i*250000}-{(i+1)*250000}':{'A_range':[int(A[i*250000:(i+1)*250000].min()),int(A[i*250000:(i+1)*250000].max())],'A_std_increments_h4096':float(np.std(A[i*250000+4096:(i+1)*250000]-A[i*250000:(i+1)*250000-4096]))} for i in range(8)}
OUT={'B_max_abs':int(np.abs(B).max()),'A_final':int(A[-1]),'A_min':int(A.min()),'A_max':int(A.max()),'A_over_sqrtN':float(A[-1]/np.sqrt(N)),'hurst_real':H,'hurst_cramer_iid_sign':Hc,'hurst_perm1024':Hp,'windows':win,'counts':{'n11':int(s11.sum()),'n55':int(s55.sum()),'n15':int(s15.sum()),'n51':int(s51.sum())}}
np.save(HERE/'series'/'A_cum.npy',A); (HERE/'e380_results.json').write_text(json.dumps(OUT,indent=1)); print(json.dumps({k:v for k,v in OUT.items() if k!='windows'},indent=1)); print(win)
