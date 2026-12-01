#!/usr/bin/env python3
"""E379 — jumeau déterministe : corrélation et information mutuelle (bins par quantiles) entre F_k et G_{k+s}, s∈{-5,-2,-1,0,1,2,5},
sur 4 fenêtres de rang (haut. croissante), pour le réel, perm64 et cramer. Seuil de bruit : 4σ=4/√N pour la corrélation ; MI de base = moyenne de MI sur 20 permutations globales."""
import numpy as np, json, pathlib
HERE=pathlib.Path(__file__).resolve().parent; D=np.load(HERE/'series'/'rank_series.npz')
SH=[-5,-2,-1,0,1,2,5]; WIN={'w1':(10_000,110_000),'w2':(100_000,300_000),'w3':(800_000,1_000_000),'w4':(1_800_000,2_000_000)}
rng=np.random.default_rng(3790)
def mi(a,b,nb=16):
    qa=np.quantile(a,np.linspace(0,1,nb+1)[1:-1]); qb=np.quantile(b,np.linspace(0,1,nb+1)[1:-1])
    ia=np.searchsorted(qa,a); ib=np.searchsorted(qb,b); J=np.bincount(ia*nb+ib,minlength=nb*nb).reshape(nb,nb)/len(a)
    pa=J.sum(1,keepdims=True); pb=J.sum(0,keepdims=True); m=J>0; return float((J[m]*np.log(J[m]/(pa@pb)[m])).sum())
OUT={}
for wn,(a,b) in WIN.items():
    for wit,(k1,k2) in {'real':('G1','G2'),'perm64':('G1_perm64','G2_perm64'),'cramer':('G1_cramer','G2_cramer')}.items():
        for cn,key in (('G1',k1),('G2',k2)):
            g=D[key]; F=D['F']; r={}
            for s in SH:
                x=F[a:b]; y=g[a+s:b+s]; N=len(x)
                c=float(np.corrcoef(x,y)[0,1]); m=mi(x,y)
                # écart-type du bruit : MI sous permutation (5 tirages)
                base=np.mean([mi(x,rng.permutation(y)) for _ in range(5)])
                # corrélation des amplitudes (variance) : |F| vs |G|
                ca=float(np.corrcoef(np.abs(x-x.mean()),np.abs(y-y.mean()))[0,1])
                r[s]={'corr':c,'noise4sigma':4/np.sqrt(N),'mi':m,'mi_perm_base':float(base),'mi_excess':m-float(base),'corr_abs':ca}
            OUT[f'{wn}|{wit}|{cn}']=r
(HERE/'e379_twin.json').write_text(json.dumps(OUT,indent=1))
print('fenêtre|témoin|cov :  corr(s=0)  corr(s=2)  max|corr| (bruit 4σ)  MI_excès(0)  MI_excès(2)')
for k,r in OUT.items():
    mx=max(abs(v['corr']) for v in r.values()); print(f"{k:22s} {r[0]['corr']:+.4f} {r[2]['corr']:+.4f} {mx:.4f} ({r[0]['noise4sigma']:.4f})  {r[0]['mi_excess']:+.5f} {r[2]['mi_excess']:+.5f}")
