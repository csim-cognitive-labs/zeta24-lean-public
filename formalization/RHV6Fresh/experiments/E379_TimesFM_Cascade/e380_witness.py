#!/usr/bin/env python3
"""E380 — témoin Cramér COMPLET : écarts pairs i.i.d. (2·Geom, moyenne = log p), p_k=p_{k-1}+g_k, résidus mod 6 PROPAGÉS (≠ signe i.i.d.) ; on saute les multiples de 3 comme pour les vrais premiers en conditionnant :
un candidat n'est conservé que si p mod 6 ∈ {1,5}. 5 réalisations de 2 M rangs. On compare A=N11−N55 et son exposant de Hurst."""
import numpy as np, json, pathlib
HERE=pathlib.Path(__file__).resolve().parent; D=np.load(HERE/'series'/'rank_series.npz'); lp_real=D['logp']; N=len(lp_real)
def hurst(x,hs=(16,64,256,1024,4096,16384,65536)):
    v=[np.var(x[h:]-x[:-h]) for h in hs]; return float(np.polyfit(np.log(hs),np.log(v),1)[0]/2)
res=[]
for seed in range(5):
    rng=np.random.default_rng(3800+seed); p=np.empty(N,dtype=np.int64); p[0]=7; i=0; cur=7
    while i<N-1:
        # prochain premier-like : écart pair géométrique ; on rejette si multiple de 3 (la densité locale tient compte via moyenne log p·3/2)
        lg=np.log(cur); step=2*rng.geometric(min(1.0,2.0/(1.5*lg)))
        nxt=cur+step
        if nxt%3==0: cur=nxt; continue
        i+=1; p[i]=nxt; cur=nxt
    m=p%6; a=m[:-1]; b=m[1:]; A=np.cumsum(((a==1)&(b==1)).astype(np.int64)-((a==5)&(b==5)))
    res.append({'seed':seed,'A_min':int(A.min()),'A_max':int(A.max()),'A_final':int(A[-1]),'hurst':hurst(A.astype(float))})
    print(res[-1],flush=True)
(HERE/'e380_witness.json').write_text(json.dumps(res,indent=1))
