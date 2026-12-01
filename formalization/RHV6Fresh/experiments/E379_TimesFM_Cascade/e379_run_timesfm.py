#!/usr/bin/env python3
"""E379 — TimesFM 3.0 avec covariables passées+futures alignées au rang, décalées de s. Cible tenue hors contexte (le futur de la
cible n'entre jamais ; seules les covariables ont un futur, comme prévu par le plan §8.2). Jumeaux par origine : zéro (moyenne théorique),
dernier point, régression OLS dans le contexte (cible_t ~ cov_{t+s}) appliquée aux covariables futures."""
import numpy as np, json, time, pathlib, os, sys
os.environ.setdefault('TIMESFM_OFFLINE','1'); HERE=pathlib.Path(__file__).resolve().parent
D=np.load(HERE/'series'/'rank_series.npz'); CTX=512; H=32
WIN={'w1':(20_000,40_000),'w2':(200_000,220_000),'w3':(1_000_000,1_020_000),'w4':(1_900_000,1_920_000)}; NORG=int(sys.argv[1]) if len(sys.argv)>1 else 60; STEP=700
SH=[-5,-2,-1,0,1,2,5]
import timesfm
model=timesfm.TimesFM3Forecaster.from_pretrained("google/timesfm-3.0-pytorch", local_files_only=True)
OUTJ=HERE/'e379_timesfm_results.json'; RES={'model':'google/timesfm-3.0-pytorch','device':'cpu','ctx':CTX,'horizon':H,'n_origins_per_window':NORG,'rows':[],'seconds':0}
def configs():
    # (cible, témoin, décalage ou None (sans covariable))
    for tgt in ('F',):
        yield tgt,'real',None
        for s in SH: yield tgt,'real',s
        for w in ('perm64','cramer'):
            for s in (0,2): yield tgt,w,s
    yield 'G1','real',None
    for s in (0,2): yield 'G1','real',s            # cible p̂ : écart de premiers prévu depuis les zéros
def series(tgt,wit):
    if tgt=='F': 
        k=('G1','G2') if wit=='real' else (f'G1_{wit}',f'G2_{wit}'); return D['F'],[D[k[0]],D[k[1]]]
    return D['G1'],[D['F']]
def cov_arr(covs,o,s):
    return np.stack([c[o-CTX+s:o+H+s] for c in covs])
def ols_twin(y,X,Xf):
    A=np.c_[np.ones(len(y)),X]; b=np.linalg.lstsq(A,y,rcond=None)[0]; return np.c_[np.ones(len(Xf)),Xf]@b
t00=time.time()
for wn,(a,b) in WIN.items():
    origs=[a+i*STEP for i in range(NORG)]
    for tgt,wit,s in configs():
        y,covs=series(tgt,wit); ctxs=[y[o-CTX:o].copy() for o in origs]
        cov=None if s is None else [cov_arr(covs,o,s) for o in origs]
        t0=time.time(); outs=list(model.predict_batch(ctxs,H,past_future_covariates=cov) if cov is not None else model.predict_batch(ctxs,H))
        for o,out,c in zip(origs,outs,ctxs):
            truth=y[o:o+H]; f=np.asarray(out.forecast)[:H]; r={'win':wn,'target':tgt,'witness':wit,'shift':s,'origin':o,'mae_tf':float(np.abs(f-truth).mean()),'mae_zero':float(np.abs(truth).mean()),'mae_last':float(np.abs(c[-1]-truth).mean()),'forecast_sd':float(f.std())}
            if s is not None:
                Xc=np.stack([cv[:CTX] for cv in cov[origs.index(o)]],1); Xf=np.stack([cv[CTX:] for cv in cov[origs.index(o)]],1)
                r['mae_ols']=float(np.abs(ols_twin(c,Xc,Xf)-truth).mean())
            RES['rows'].append(r)
        RES['seconds']=time.time()-t00; OUTJ.write_text(json.dumps(RES)); print(wn,tgt,wit,s,f'{time.time()-t0:.0f}s total {RES["seconds"]:.0f}s',flush=True)
RES['done']=True; OUTJ.write_text(json.dumps(RES)); print('DONE',RES['seconds'])
