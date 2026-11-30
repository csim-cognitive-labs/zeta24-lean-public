#!/usr/bin/env python3
"""E378 — TimesFM 3.0 (CPU, poids locaux) sur les grandes bases ; trajectoires sauvegardées pour la comparaison internal-app
(e378_verify.py). Références déterministes : dernier point, tendance linéaire, et la moyenne THÉORIQUE du canal
(spacing → 1 ; S → 0 ; écart de zéros → 2π/log(T/2π) ; écart de premiers → log p ; r → 0)."""
import numpy as np, json, time, pathlib, os, math
os.environ.setdefault('TIMESFM_OFFLINE','1'); HERE=pathlib.Path(__file__).resolve().parent
Zr=np.load(HERE/'series'/'zeros_rank.npz'); Pr=np.load(HERE/'series'/'primes_rank.npz'); Bk=np.load(HERE/'series'/'blocks.npz'); Ug=np.load(HERE/'series'/'u_series.npz')
CTX=768; H=96
import timesfm
model=timesfm.TimesFM3Forecaster.from_pretrained("google/timesfm-3.0-pytorch", local_files_only=True)
RES={'model':'google/timesfm-3.0-pytorch','device':'cpu','ctx':CTX,'horizon':H,'runs':[]}; OUTJ=HERE/'e378_timesfm_results.json'
def theory(exp,lab,o):
    if lab.startswith('spacing'): return np.ones(H)
    if lab=='S_fluct': return np.zeros(H)
    if lab=='gapT': return 2*np.pi/np.log(Zr['T'][o:o+H]/(2*np.pi))
    if lab in ('gap','gap_perm'): return Pr['logp'][o:o+H]
    if lab.startswith('r_'): return np.zeros(H)
    return None
def run_batch(tag,items):
    t0=time.time(); ctxs=[s[o-CTX:o] for _,s,o in items]
    outs=list(model.predict_batch(ctxs,H))
    for (lab,s,o),out,c in zip(items,outs,ctxs):
        truth=s[o:o+H]; f=np.asarray(out.forecast)[:H]
        t=np.arange(CTX); a,b=np.polyfit(t,c,1); lin=a*(CTX+np.arange(H))+b; th=theory(tag,lab,o)
        r={'exp':tag,'series':lab,'origin':int(o),'mae_timesfm':float(np.abs(f-truth).mean()),'mae_naive':float(np.abs(c[-1]-truth).mean()),'mae_linear':float(np.abs(lin-truth).mean()),
           'mae_theory':(None if th is None else float(np.abs(th-truth).mean())),'mae_ctxmean':float(np.abs(c.mean()-truth).mean()),'std_truth':float(truth.std()),
           'forecast':[float(v) for v in f],'truth':[float(v) for v in truth],'context_tail':[float(v) for v in c[-8:]]}
        RES['runs'].append(r)
    RES['seconds']=RES.get('seconds',0)+time.time()-t0; OUTJ.write_text(json.dumps(RES,indent=1)); print(tag,len(items),f'{time.time()-t0:.0f}s',flush=True)
def batched(tag,items,B=8):
    for i in range(0,len(items),B): run_batch(tag,items[i:i+B])
OZ=[10_000,100_000,500_000,1_000_000,1_500_000,2_000_000]
batched('Z_zeros_rank',[(k,Zr[k],o) for k in ['spacing','S_fluct','gapT','spacing_gue','spacing_poisson','spacing_perm'] for o in OZ])
OP=[10_000,100_000,1_000_000,10_000_000,30_000_000,50_000_000]
batched('P_primes_rank',[(k,Pr[k],o) for k in ['gap','r_centered','r_cramer','gap_perm','chi_cum_over_sqrtp','walk_cum_over_sqrtp'] for o in OP])
batched('B_e2m_blocks',[(k,Bk[k],o) for k in ['edges_per_block','signed_15_51','n15'] for o in [900,1400,1900]])
n=len(Ug['u']); OU=[int(v) for v in np.linspace(int(0.7*n),n-H,5)]
batched('U_remainder_1e9',[(k,Ug[k],o) for k in ['R_arith']+[k for k in Ug.files if k.startswith('R_arith_OFF')] for o in OU])
RES['done']=True; OUTJ.write_text(json.dumps(RES,indent=1)); print('DONE',f"{RES['seconds']:.0f}s")
