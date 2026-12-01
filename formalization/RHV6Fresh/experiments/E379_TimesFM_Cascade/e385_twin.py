#!/usr/bin/env python3
"""E385 — jumeau déterministe EXACT sur les 2 001 049 lignes. Tables de fréquences conditionnelles (apprises sur les rangs pairs de blocs de 10 000, évaluées sur les impairs : pas de fuite), Brier et log-loss.
Y1 = changement de classe mod 6 à la transition suivante (s_next∈{15,51}). Groupes : M0 = (s_prev1,s_prev2) ; M1 = M0 + B + dwell ; M2 = M1 + parité de l'anneau de p_{n+1},p_{n+2} (contacts de la Tour de z_n) ;
contrôles M2sh2 (T_{n+2}) et M2perm (T permuté). Y2 : phase u depuis la grammaire seule (erreur moyenne absolue vs 0,25 de la constante)."""
import numpy as np, json, pathlib
HERE=pathlib.Path(__file__).resolve().parent; D=np.load(HERE/'series'/'e385_table.npz'); N=len(D['rank'])
y=((D['s_next']==1)|(D['s_next']==2)).astype(np.float64); blk=(np.arange(N)//10_000)%2; tr=blk==0; te=~tr
def code(cols,bins=None):
    c=np.zeros(N,dtype=np.int64)
    for name in cols:
        v=D[name]; 
        if name=='dwell': v=np.minimum(v,8)
        v=np.asarray(v).astype(np.int64); c=c*16+v
    return c
def brier_ll(c):
    keys,inv=np.unique(c,return_inverse=True); n=np.bincount(inv[tr],minlength=len(keys)); s=np.bincount(inv[tr],weights=y[tr],minlength=len(keys))
    p=(s+0.5)/(n+1.0); pt=p[inv[te]]; yt=y[te]; return float(np.mean((pt-yt)**2)),float(-np.mean(yt*np.log(pt)+(1-yt)*np.log(1-pt))),int(len(keys))
OUT={'N':int(N),'base_rate':float(y.mean()),'const_brier':float(np.mean((y[te]-y[tr].mean())**2))}
sets={'M0':['s_prev1','s_prev2'],'M1':['s_prev1','s_prev2','B','dwell'],
      'M2':['s_prev1','s_prev2','B','dwell','kpar1','kpar2'],'M2sh2':['s_prev1','s_prev2','B','dwell','kpar1_sh2','kpar2_sh2'],'M2perm':['s_prev1','s_prev2','B','dwell','kpar1_perm','kpar2_perm']}
D2={k:D[k] for k in D.files}; D=D2
D['B']=D['B']+1  # décalage pour indices ≥0
for k,cols in sets.items(): OUT[k]=dict(zip(['brier','logloss','cells'],brier_ll(code(cols))))
# Y2 : u depuis grammaire seule : moyenne conditionnelle par cellule (s_prev1,s_prev2,B,dwell, g0 en 8 quantiles) ; MAE vs constante 0.5
q=np.digitize(D['g0'],np.quantile(D['g0'],np.linspace(0,1,9)[1:-1])); D['q']=q
c=code(['s_prev1','s_prev2','B','dwell','q']); keys,inv=np.unique(c,return_inverse=True); u=D['u'].astype(np.float64)
mu=np.bincount(inv[tr],weights=u[tr],minlength=len(keys))/np.maximum(np.bincount(inv[tr],minlength=len(keys)),1)
OUT['Y2_u_from_grammar']={'mae_cond_mean':float(np.mean(np.abs(u[te]-mu[inv[te]]))),'mae_const_half':float(np.mean(np.abs(u[te]-0.5))),'mae_const_mean':float(np.mean(np.abs(u[te]-u[tr].mean())))}
# Y3 : L depuis w seul (bins fins) vs w + grammaire
L=D['L'].astype(np.float64); wq=np.digitize(D['w'],np.quantile(D['w'],np.linspace(0,1,41)[1:-1]))
def bl(c):
    keys,inv=np.unique(c,return_inverse=True); n=np.bincount(inv[tr],minlength=len(keys)); s=np.bincount(inv[tr],weights=L[tr],minlength=len(keys)); p=(s+0.5)/(n+1); return float(np.mean((p[inv[te]]-L[te])**2))
OUT['Y3_L']={'brier_w':bl(wq),'brier_w_plus_grammar':bl(wq*4096+code(['s_prev1','s_prev2','B','dwell'])),'brier_const':float(np.mean((L[te]-L[tr].mean())**2))}
(HERE/'e385_twin.json').write_text(json.dumps(OUT,indent=1)); print(json.dumps(OUT,indent=1))
