#!/usr/bin/env python3
"""E377 — évaluation TimesFM 3.0 (google/timesfm-3.0-pytorch, CPU, poids locaux) sur les séries E377.
Patron internal-app (app/services/timesfm_forecasting.py) : chaque prévision TimesFM est confrontée à une
base déterministe indépendante (tendance linéaire + dernier point), verdict explicite, aucun repli muet.
Protocoles (origines glissantes chronologiques, contexte CTX, horizon H) :
  X1 vue D   : reste authentique R_arith vs contrefactuels R_arith_OFF(n0,β) — score d'anomalie.
  X2 témoin 7: R_spec_K (troncature), R_spec_shift (fréquences déplacées), E_norm.
  X3 vue C   : covariables grammaire authentiques / permutées / bruit sur la cible R_arith.
  X4 vue B   : défauts demi-échelle D4, E−½E(x/2) et leurs contrefactuels OFF.
  X5 vues A/E: temps-indice (rang du zéro) : marge, lecture C⁺, écarts de zéros avec covariable premiers.
"""
import numpy as np, json, time, pathlib, sys, os, math
os.environ.setdefault('TIMESFM_OFFLINE','1')
HERE=pathlib.Path(__file__).resolve().parent
U=np.load(HERE/'series'/'u_series.npz'); Z=np.load(HERE/'series'/'rank_series.npz')
CTX=768; H=96; NORIG=5
import timesfm
model=timesfm.TimesFM3Forecaster.from_pretrained("google/timesfm-3.0-pytorch", local_files_only=True)
RES={'model':'google/timesfm-3.0-pytorch','device':'cpu','ctx':CTX,'horizon':H,'n_origins':NORIG,'runs':[]}
OUTJ=HERE/'e377_timesfm_results.json'
def origins(n):
    lo=int(0.7*n); hi=n-H
    return [int(v) for v in np.linspace(lo,hi,NORIG)]
def baselines(ctx,truth):
    naive=np.full(H,ctx[-1])
    t=np.arange(len(ctx)); a,b=np.polyfit(t,ctx,1); lin=a*(len(ctx)+np.arange(H))+b
    return {'mae_naive':float(np.abs(naive-truth).mean()),'mae_linear':float(np.abs(lin-truth).mean())}
def run_batch(tag,items,cov=None):
    """items: list of (label, series, origin[, truth_override]) ; cov: list of (ncov,CTX+H) arrays or None"""
    t0=time.time()
    ctxs=[s[o-CTX:o] for _,s,o,*_ in items]
    outs=list(model.predict_batch(ctxs,H,past_future_covariates=cov) if cov is not None else model.predict_batch(ctxs,H))
    for (lab,s,o,*rest),out,c in zip(items,outs,ctxs):
        truth=(rest[0] if rest else s)[o:o+H]
        f=np.asarray(out.forecast)[:H]
        r={'exp':tag,'series':lab,'origin':int(o),'mae_timesfm':float(np.abs(f-truth).mean()),
           'std_truth':float(truth.std()),**baselines(c,truth)}
        r['verdict']=('AGREE' if abs(r['mae_timesfm']-r['mae_linear'])<=0.1*max(r['mae_linear'],1e-12) else 'DIVERGE')
        r['forecast']=[float(v) for v in f]; r['truth']=[float(v) for v in truth]; r['context_tail']=[float(v) for v in c[-8:]]
        RES['runs'].append(r)
    RES['seconds']=RES.get('seconds',0)+time.time()-t0
    OUTJ.write_text(json.dumps(RES,indent=1))
    print(tag,len(items),f'{time.time()-t0:.0f}s',flush=True)
def batched(tag,items,cov=None,B=8):
    for i in range(0,len(items),B):
        run_batch(tag,items[i:i+B],None if cov is None else cov[i:i+B])
n=len(U['u']); O=origins(n)
# X1
items=[('R_arith',U['R_arith'],o) for o in O]
for k in U.files:
    if k.startswith('R_arith_OFF'): items+=[(k,U[k],o) for o in O]
# croisé : contexte ON, vérité OFF (différence visible à l'horizon ?)
for k in U.files:
    if k.startswith('R_arith_OFF'): items+=[('CROSS_ON_ctx__'+k,U['R_arith'],o,U[k]) for o in O]
batched('X1_offD',items)
# X2
items=[(k,U[k],o) for k in ['R_spec_500','R_spec_1000','R_spec_2000','R_spec_5000','R_spec_shift','E_norm'] for o in O]
batched('X2_truncation',items)
# X3 covariables (lignes = covariables, colonnes = CTX+H)
for name,keys in [('auth',['G_diff','G_sojourn']),('perm',['G_diff_perm','G_sojourn_perm']),('noise',['G_noise','G_noise'])]:
    items=[(f'R_arith|cov={name}',U['R_arith'],o) for o in O]
    cov=[np.stack([U[k][o-CTX:o+H] for k in keys]) for o in O]
    batched('X3_grammarCov',items,cov,B=5)
# X4
keys=['D4_norm','Dhalf_norm']+[k for k in U.files if (k.startswith('D4_OFF') or k.startswith('Dhalf_OFF')) and ('_n1_' in k or '_n10_' in k) and ('b0.45' in k or 'b0.3' in k)]
batched('X4_halfscale',[(k,U[k],o) for k in keys for o in O])
# X5 temps-indice
nz=len(Z['n']); OZ=origins(nz)
items=[(k,Z[k],o) for k in ['logCplus_minus_logpmin_b0.5','logCplus_minus_logpmin_b0.1','Delta','gapT','log_gap_prime'] for o in OZ]
batched('X5_rank',items)
for name,key in [('primes_auth','log_gap_prime'),('primes_perm','log_gap_prime_perm')]:
    items=[(f'gapT|cov={name}',Z['gapT'],o) for o in OZ]
    cov=[np.stack([Z[key][o-CTX:o+H],Z['Occ'][o-CTX:o+H]/1e4]) for o in OZ]
    batched('X5_rankCov',items,cov,B=5)
RES['done']=True; OUTJ.write_text(json.dumps(RES,indent=1)); print('DONE',f"{RES['seconds']:.0f}s")
