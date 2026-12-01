#!/usr/bin/env python3
"""E379 — séries alignées au RANG n (horloge unique). Raccord canonique : Occ(z_n) = p_n (occurrence_eq_primeAtRank), p_min(z_n) = p_{n+1}.
Indice k (0-based) = écart entre le rang k-1 et le rang k, pour les zéros ET pour les premiers (même k).
F_k = spacing normalisé de zéros − 1 (la tendance Riemann–von Mangoldt est DÉJÀ retirée par la normalisation log(T/2π)/2π).
G1_k = g_k/log p_k − 1 (écart de premiers centré sur la densité) ; G2_k = transition de grammaire mod 6 : +1 (1→5), −1 (5→1), 0 (11 ou 55).
Témoins : perm64 (permutation par blocs de 64 rangs, grammaire locale conservée), cramer (G1 géométrique, G2 alternance reconstruite aux fréquences réelles)."""
import numpy as np, pathlib, json, hashlib
HERE=pathlib.Path(__file__).resolve().parent; SER=HERE/'series'; SER.mkdir(exist_ok=True)
S378=HERE.parent/'E378_TimesFM_LargeBases'/'series'
Z=np.load(S378/'zeros_rank.npz'); NZ=len(Z['T']); T=Z['T']; sp=Z['spacing']
Pz=np.load(S378/'primes_rank.npz'); p=Pz['p'][:NZ].astype(np.int64); logp=np.log(p.astype(np.float64))
# raccord : le n-ième premier est p[n-1] ; vérification ponctuelle indépendante
assert list(p[:10])==[2,3,5,7,11,13,17,19,23,29]
g=np.r_[np.nan,np.diff(p).astype(np.float64)]
F=sp-1.0; G1=g/logp-1.0
m6=p%6; st=np.zeros(NZ)                        # transition k-1 -> k
st[1:]=np.where((m6[:-1]==1)&(m6[1:]==5),1.0,np.where((m6[:-1]==5)&(m6[1:]==1),-1.0,0.0)); st[:3]=0   # on ignore 2,3,5 (hors grammaire)
B=np.cumsum(st); assert np.all(np.abs(B)<=1), 'alternance 15/51 violée'
rng=np.random.default_rng(379)
def perm_blocks(x,bs=64):
    n=(len(x)-1)//bs*bs; y=x.copy(); b=x[1:1+n].reshape(-1,bs); y[1:1+n]=b[rng.permutation(len(b))].reshape(-1); return y
G1p=perm_blocks(G1); stp=perm_blocks(st)
G1c=np.r_[np.nan,(rng.geometric(1/np.maximum(logp[1:],1.01))/logp[1:])-1.0]
fr=np.array([(st==1).mean()+(st==-1).mean(),1-(st==1).mean()-(st==-1).mean()])
mixed=rng.random(NZ)<fr[0]; stc=np.zeros(NZ); idx=np.flatnonzero(mixed); stc[idx]=np.where(np.arange(len(idx))%2==0,1.0,-1.0)
np.savez_compressed(SER/'rank_series.npz',F=F,G1=G1,G2=st,G1_perm64=G1p,G2_perm64=stp,G1_cramer=G1c,G2_cramer=stc,T=T,logp=logp,p=p.astype(np.float64))
meta={'n':int(NZ),'zeros_sha256_file':hashlib.sha256((HERE.parent/'data'/'odlyzko_zeros6_2001052.txt').read_bytes()).hexdigest(),
      'B_cum_max_abs':float(np.abs(B).max()),'frac_mixed':float(fr[0]),'F_mean':float(np.nanmean(F)),'F_std':float(np.nanstd(F)),'G1_mean':float(np.nanmean(G1)),'G1_std':float(np.nanstd(G1))}
(SER/'metadata.json').write_text(json.dumps(meta,indent=1)); print(meta)
