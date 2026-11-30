#!/usr/bin/env python3
"""E385 — inférence pure : TabICL v2 prédit UNIQUEMENT les cellules distinctes de la table (colonnes discrètes), puis la prédiction est projetée sur les 2 001 049 lignes (même prédiction pour des lignes à entrées identiques :
le modèle est déterministe à contexte fixé). Contexte : 8 192 lignes tirées dans les blocs pairs (toutes hauteurs) ; évaluation : TOUTES les lignes des blocs impairs (≈1 M) et, en contrôle, toutes les lignes (2 M).
Cible Y1 (changement de classe mod 6). Groupes M1, M2 (parités des contacts réels), M2perm, M2sh2."""
import numpy as np, json, time, pathlib
HERE=pathlib.Path(__file__).resolve().parent; D=np.load(HERE/'series'/'e385_table.npz'); N=len(D['rank'])
y=((D['s_next']==1)|(D['s_next']==2)).astype(np.float32); blk=(np.arange(N)//10_000)%2; rng=np.random.default_rng(3851)
ctx=np.sort(rng.choice(np.flatnonzero(blk==0),8192,replace=False)); te=blk==1
G={'M1':['s_prev1','s_prev2','B','dwell'],'M2':['s_prev1','s_prev2','B','dwell','kpar1','kpar2'],'M2perm':['s_prev1','s_prev2','B','dwell','kpar1_perm','kpar2_perm'],'M2sh2':['s_prev1','s_prev2','B','dwell','kpar1_sh2','kpar2_sh2']}
from tabicl import TabICLRegressor
OUT={'N':int(N),'n_ctx':8192,'n_eval_odd_blocks':int(te.sum()),'const_brier':float(np.mean((y[te]-y[ctx].mean())**2)),'groups':{}}
for g,cols in G.items():
    t0=time.time(); X=np.stack([np.minimum(D[c],8).astype(np.float32) if c=='dwell' else D[c].astype(np.float32) for c in cols],1)
    code=np.zeros(N,dtype=np.int64)
    for j in range(X.shape[1]): code=code*16+X[:,j].astype(np.int64)+1
    _,first,inv=np.unique(code,return_index=True,return_inverse=True); inv=inv.reshape(-1); cells=X[first]; print('cells',len(cells),flush=True)
    m=TabICLRegressor(n_estimators=8,allow_auto_download=False,device='cpu',random_state=42,checkpoint_version='tabicl-regressor-v2-20260212.ckpt').fit(np.minimum(X[ctx],np.array([9]*X.shape[1],dtype=np.float32)),y[ctx])
    pc=np.clip(m.predict(cells),0.02,0.98); pr=pc[inv]
    # jumeau exact sur les mêmes cellules (fréquences sur le contexte seul : même information que TabICL)
    n=np.bincount(inv[ctx],minlength=len(cells)); s=np.bincount(inv[ctx],weights=y[ctx],minlength=len(cells)); pe=((s+0.5)/(n+1.0))[inv]
    OUT['groups'][g]={'cells':int(len(cells)),'brier_tabicl_odd':float(np.mean((pr[te]-y[te])**2)),'brier_twin_ctx8192_odd':float(np.mean((pe[te]-y[te])**2)),'brier_tabicl_all2M':float(np.mean((pr-y)**2)),
                      'logloss_tabicl_odd':float(-np.mean(y[te]*np.log(pr[te])+(1-y[te])*np.log(1-pr[te]))),'seconds':time.time()-t0}
    print(g,OUT['groups'][g],flush=True)
(HERE/'e385_inference_cells.json').write_text(json.dumps(OUT,indent=1))
