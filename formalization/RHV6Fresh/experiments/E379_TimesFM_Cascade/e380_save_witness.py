#!/usr/bin/env python3
"""E380 — séries de bilan A (réel, signe i.i.d. aux mêmes positions, permutation par blocs de 1024) sauvegardées pour TimesFM (mêmes graines que e380_balances.py)."""
import numpy as np, pathlib
HERE=pathlib.Path(__file__).resolve().parent; D=np.load(HERE/'series'/'rank_series.npz'); p=D['p'].astype(np.int64); m=p%6; a=m[:-1]; b=m[1:]
s11=(a==1)&(b==1); s55=(a==5)&(b==5); A=np.cumsum(s11.astype(np.int64)-s55); N=len(A); rng=np.random.default_rng(380)
pos=np.flatnonzero(s11|s55); sg=rng.choice([1,-1],len(pos)); Ac=np.zeros(N,dtype=np.int64); Ac[pos]=sg; Ac=np.cumsum(Ac)
step=(s11.astype(np.int64)-s55); nb=N//1024; Ap=np.cumsum(step[:nb*1024].reshape(nb,1024)[rng.permutation(nb)].reshape(-1))
np.savez_compressed(HERE/'series'/'A_series.npz',real=A.astype(float),iid=Ac.astype(float),perm1024=Ap.astype(float))
