#!/usr/bin/env python3
"""E385 — TabICL v2 (régresseur, CPU, hors-ligne) sur la table complète de 2 001 049 lignes. Contexte : NCTX lignes tirées dans les blocs pairs de 10 000 rangs (tous les hauteurs) ; requêtes : TOUTES les lignes des blocs impairs
(≈1 000 000), par paquets, avec cache KV. Cible Y1 (changement de classe mod 6). Groupes M1 / M2 (+parité d'anneau des contacts réels) / M2perm (T permuté) / M2sh2 (T_{n+2}).
Usage : python e385_run_tabicl.py NCTX NQUERY (NQUERY=0 : toutes les lignes impaires). Écrit e385_tabicl_results.json."""
import numpy as np, json, time, sys, pathlib
HERE=pathlib.Path(__file__).resolve().parent; D=np.load(HERE/'series'/'e385_table.npz'); N=len(D['rank']); NCTX=int(sys.argv[1]); NQ=int(sys.argv[2])
y=((D['s_next']==1)|(D['s_next']==2)).astype(np.float32); blk=(np.arange(N)//10_000)%2; rng=np.random.default_rng(3850)
ctx=np.sort(rng.choice(np.flatnonzero(blk==0),NCTX,replace=False)); q=np.flatnonzero(blk==1); q=q if NQ==0 else q[:NQ] if NQ<0 else np.sort(rng.choice(q,NQ,replace=False))
G={'M1':['s_prev1','s_prev2','B','dwell'],'M2':['s_prev1','s_prev2','B','dwell','kpar1','kpar2'],'M2perm':['s_prev1','s_prev2','B','dwell','kpar1_perm','kpar2_perm'],'M2sh2':['s_prev1','s_prev2','B','dwell','kpar1_sh2','kpar2_sh2']}
from tabicl import TabICLRegressor
RES={'N':int(N),'nctx':NCTX,'nquery':int(len(q)),'groups':{}}
for g,cols in G.items():
    X=np.stack([D[c].astype(np.float32) for c in cols],1); t0=time.time()
    m=TabICLRegressor(n_estimators=4,kv_cache=True,allow_auto_download=False,device='cpu',random_state=42,checkpoint_version='tabicl-regressor-v2-20260212.ckpt').fit(X[ctx],y[ctx])
    pred=np.empty(len(q),dtype=np.float32); B=50_000
    for i in range(0,len(q),B): pred[i:i+B]=m.predict(X[q[i:i+B]]); print(g,i+B,len(q),f'{time.time()-t0:.0f}s',flush=True)
    pr=np.clip(pred,0.02,0.98); yt=y[q]
    RES['groups'][g]={'brier':float(np.mean((pr-yt)**2)),'logloss':float(-np.mean(yt*np.log(pr)+(1-yt)*np.log(1-pr))),'seconds':time.time()-t0}
    (HERE/'e385_tabicl_results.json').write_text(json.dumps(RES,indent=1))
RES['const_brier']=float(np.mean((y[q]-y[ctx].mean())**2)); RES['done']=True; (HERE/'e385_tabicl_results.json').write_text(json.dumps(RES,indent=1)); print('DONE',RES)
