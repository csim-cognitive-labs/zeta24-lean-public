#!/usr/bin/env python3
"""E380 — quantiles TimesFM des bilans A (réel / signe i.i.d. / permuté 1024). Contexte 512, horizons 64 et 256. Jumeau déterministe EXACT : quantiles empiriques
des incréments A_{o+h}−A_o sur toute la fenêtre de hauteur (gaussien √h·σ pour la marche). Métriques : couverture de [q10,q90] sur la vérité ; largeur vs largeur empirique."""
import numpy as np, json, time, pathlib, os
os.environ.setdefault('TIMESFM_OFFLINE','1'); HERE=pathlib.Path(__file__).resolve().parent
S=np.load(HERE/'series'/'A_series.npz'); CTX=512; H=256; NORG=20; STEP=1500
WIN={'w2':(200_000,),'w4':(1_900_000,)}
import timesfm
model=timesfm.TimesFM3Forecaster.from_pretrained("google/timesfm-3.0-pytorch", local_files_only=True)
RES={'ctx':CTX,'horizon':H,'rows':[]}; t00=time.time()
for wn,(a,) in WIN.items():
    for name in ('real','iid'):
        y=S[name]; origs=[a+i*STEP for i in range(NORG)]; ctxs=[y[o-CTX:o].copy() for o in origs]
        outs=list(model.predict_batch(ctxs,H,return_quantiles=True))
        # jumeau : quantiles empiriques des incréments sur la fenêtre [a-5000,a+NORG*STEP+H]
        seg=y[a-5000:a+NORG*STEP+H+5000]
        for o,out,c in zip(origs,outs,ctxs):
            q=np.asarray(out.quantiles) if getattr(out,'quantiles',None) is not None else None
            truth=y[o:o+H]
            for h in (64,256):
                inc=truth[h-1]-c[-1]
                emp=np.quantile(seg[h:]-seg[:-h],[0.1,0.5,0.9]); wemp=float(emp[2]-emp[0])
                f=np.asarray(out.forecast)[h-1]-c[-1]
                row={'win':wn,'series':name,'origin':o,'h':h,'inc_true':float(inc),'inc_tf_point':float(f),'emp_q10':float(emp[0]),'emp_q90':float(emp[2]),'emp_width':wemp,'walk_width':float(2*1.2816*np.sqrt(h)*np.std(np.diff(seg)))}
                if q is not None: # quantiles : (H, nq) ; colonnes 1..9 = déciles typiques
                    qq=q[h-1]-c[-1]; row['tf_q']=[float(v) for v in qq]; row['tf_width_10_90']=float(qq[-2]-qq[1]) if len(qq)>=10 else None; row['tf_cover_10_90']=bool(qq[1]<=inc<=qq[-2]) if len(qq)>=10 else None
                RES['rows'].append(row)
        (HERE/'e380_timesfm_results.json').write_text(json.dumps(RES)); print(wn,name,f'{time.time()-t00:.0f}s',flush=True)
RES['done']=True; (HERE/'e380_timesfm_results.json').write_text(json.dumps(RES)); print('DONE')
