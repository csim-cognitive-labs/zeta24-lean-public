#!/usr/bin/env python3
"""E377 — vérification déterministe des conclusions TimesFM (patron internal-app).

A. Pour CHAQUE prévision TimesFM : moteur déterministe internal-app porté verbatim
   (`_linear` : tendance + bande 95 % = 1,96·RMSE ; `_ewma` ; direction UP/DOWN/STABLE),
   confrontation à la valeur TimesFM en fin d'horizon : AGREE ≤ 10 %, REVIEW ≤ 25 %, DIVERGE > 25 %
   (règle internal-app forecast_usage_comparison) ; couverture de la vérité par la bande ; MAE des deux.
   Écart au patron internal-app : pas de troncature à 0 (séries signées) — documenté.
B. Chaque conclusion du modèle est recalculée par une méthode déterministe indépendante (sans TimesFM) :
   V1 visibilité OFF (formule d'enveloppe) ; V2 mode dominant (ajustement moindres carrés d'un mode
   e^{κu}cos(Tu+φ)) ; V3 grammaire (régression linéaire avec covariables) ; V4 signes demi-échelle
   (recalcul direct de E(x) sans sommes préfixes) ; V5 insensibilité radiale (théorème |Δk| ≤ 1) ;
   V6 troncature (borne de queue Σ 2/T_n²).
C. Reproductibilité : MAE run 1 vs run 2.
Sortie : e377_verification.json, E377_VERIFICATION.md ; code de retour 1 si un contrôle FAIL.
"""
import json, math, pathlib, sys, numpy as np
HERE=pathlib.Path(__file__).resolve().parent
U=np.load(HERE/'series'/'u_series.npz'); Z=np.load(HERE/'series'/'rank_series.npz'); META=json.loads((HERE/'series'/'metadata.json').read_text())
R2=json.loads((HERE/'e377_timesfm_results.json').read_text()); R1=json.loads((HERE/'e377_timesfm_results_run1.json').read_text())
H=R2['horizon']; CTX=R2['ctx']
checks=[]; 
def check(name,ok,detail): checks.append({'check':name,'status':'PASS' if ok else 'FAIL','detail':detail}); print(('PASS ' if ok else 'FAIL '),name,'—',detail)
# ---------- internal-app, porté verbatim (sans max(0,·)) ----------
def _linear(values,horizon_steps):
    n=len(values); xs=list(range(n)); mx=sum(xs)/n; my=sum(values)/n
    den=sum((x-mx)**2 for x in xs); slope=0.0 if den==0 else sum((x-mx)*(y-my) for x,y in zip(xs,values))/den
    icpt=my-slope*mx; tx=n-1+max(1,horizon_steps); pred=icpt+slope*tx
    res=[y-(icpt+slope*x) for x,y in zip(xs,values)]; rmse=math.sqrt(sum(r*r for r in res)/max(1,n-2))
    return pred,pred-1.96*rmse,pred+1.96*rmse,slope
def _ewma(values,alpha=0.35):
    r=values[0]
    for v in values[1:]: r=alpha*v+(1-alpha)*r
    return r
def _direction(value,ref):
    if value>ref*1.01: return 'UP'
    if value<ref*0.99: return 'DOWN'
    return 'STABLE'
def series_of(label):
    base=label.split('|')[0]
    if base.startswith('CROSS_ON_ctx__'): return U['R_arith'], U[base[len('CROSS_ON_ctx__'):]]
    src=U if base in U.files else Z
    return src[base], src[base]
rows=[]; cnt={'AGREE':0,'REVIEW':0,'DIVERGE':0}; cover_truth=0; cover_tf=0; tf_better=0
for r in R2['runs']:
    s,truth_s=series_of(r['series']); o=r['origin']; ctx=[float(v) for v in s[o-CTX:o]]
    pred,lo,hi,slope=_linear(ctx,H); ew=_ewma(ctx)
    tf_last=r['forecast'][-1]; truth_last=r['truth'][-1]
    delta=tf_last-pred; rel=abs(delta)/max(abs(pred),1e-9)*100
    status='AGREE' if rel<=10 else ('REVIEW' if rel<=25 else 'DIVERGE')
    cnt[status]+=1; cover_truth+=(lo<=truth_last<=hi); cover_tf+=(lo<=tf_last<=hi); tf_better+=(r['mae_timesfm']<r['mae_linear'])
    rows.append({'exp':r['exp'],'series':r['series'],'origin':o,'deterministic':{'predicted_value':pred,'lower':lo,'upper':hi,'slope':slope,'ewma_current':ew,'method':'linear_trend_with_95pct_residual_band'},
                 'timesfm':{'predicted_value':tf_last},'truth':truth_last,'comparison':{'status':status,'relative_delta_pct':rel,'deterministic_direction':_direction(pred,ew),'timesfm_direction':_direction(tf_last,ew),'truth_direction':_direction(truth_last,ew),
                 'truth_in_deterministic_band':bool(lo<=truth_last<=hi),'abs_err_deterministic':abs(pred-truth_last),'abs_err_timesfm':abs(tf_last-truth_last)},
                 'mae_timesfm':r['mae_timesfm'],'mae_linear':r['mae_linear'],'mae_naive':r['mae_naive']})
n=len(rows)
A={'n_forecasts':n,'status_counts':cnt,'truth_in_band_rate':cover_truth/n,'timesfm_in_band_rate':cover_tf/n,'timesfm_mae_below_linear_rate':tf_better/n,
   'end_point_abs_err_timesfm_lt_deterministic_rate':sum(x['comparison']['abs_err_timesfm']<x['comparison']['abs_err_deterministic'] for x in rows)/n,
   'direction_agreement_tf_vs_truth':sum(x['comparison']['timesfm_direction']==x['comparison']['truth_direction'] for x in rows)/n,
   'direction_agreement_det_vs_truth':sum(x['comparison']['deterministic_direction']==x['comparison']['truth_direction'] for x in rows)/n}
print('A. internal-app comparison:',json.dumps(A))
check('A1 bande déterministe 95 % couvre la vérité (taux ≥ 0,8)',A['truth_in_band_rate']>=0.8,f"taux={A['truth_in_band_rate']:.3f}")
# ---------- C. reproductibilité ----------
m1={(r['exp'],r['series'],r['origin']):r['mae_timesfm'] for r in R1['runs']}; m2={(r['exp'],r['series'],r['origin']):r['mae_timesfm'] for r in R2['runs']}
common=[k for k in m2 if k in m1]; reldiff=max(abs(m1[k]-m2[k])/max(m2[k],1e-12) for k in common)
check('C1 reproductibilité run1/run2 (écart relatif max des MAE ≤ 1e-3)',reldiff<=1e-3,f"{len(common)} prévisions communes, écart max={reldiff:.2e}")
# ---------- B. conclusions vs déterministe ----------
zeros=np.loadtxt(HERE.parent/'data'/'odlyzko_zeros1_first5000.txt'); u=U['u']; x=np.exp(u)
sig=float(U['R_arith'][int(0.7*len(u)):].std())
def mae_of(exp,label):
    v=[r['mae_timesfm'] for r in R2['runs'] if r['exp']==exp and r['series']==label]; return float(np.mean(v))
on=mae_of('X1_offD','R_arith')
# V1 : enveloppe déterministe du décalage à x=1e7 vs mesuré ; visibilité prédite (décalage>σ) vs visibilité TimesFM (|ratio−1|>0,15)
tol=0.15; V1=[]
for n0 in META['n0_off']:
    T=zeros[n0-1]; rho=0.5+1j*T
    for b in META['betas_off']:
        r1=b+1j*T; r2=1-b+1j*T; xm=x[-1]
        pred_shift=2*xm**(b-0.5)/abs(r1*(r1+1))+2*xm**(0.5-b)/abs(r2*(r2+1))+2/abs(rho*(rho+1))  # borne triangulaire
        meas=META['off_max_abs_shift'][f'n{n0}_b{b}']
        ratio=mae_of('X1_offD',f'R_arith_OFF_n{n0}_b{b}')/on
        V1.append({'n0':n0,'T':float(T),'beta':b,'shift_bound_det':pred_shift,'shift_measured':meas,'visible_det':bool(meas>sig),'visible_timesfm':bool(abs(ratio-1)>tol),'ratio':ratio,'bound_holds':bool(meas<=pred_shift*1.0001)})
agree=sum(v['visible_det']==v['visible_timesfm'] for v in V1); bounds=all(v['bound_holds'] for v in V1)
check('V1a borne triangulaire déterministe ≥ décalage mesuré pour les 12 quartets',bounds,'ok' if bounds else 'violée')
check('V1b visibilité déterministe (décalage>σ) = visibilité TimesFM (|ratio−1|>0,15) sur ≥ 10/12',agree>=10,f"accord {agree}/12, σ={sig:.2e}")
# V2 : mode dominant — ajustement déterministe A e^{κu}cos(Tu)+B e^{κu}sin(Tu)+c0+c1 u sur le contexte (T connu, κ=1/2−β connu), extrapolation
def mode_fit_mae(series,o,T,kappa):
    uc=u[o-CTX:o]; uh=u[o:o+H]
    def X(uu): return np.stack([np.exp(kappa*uu)*np.cos(T*uu),np.exp(kappa*uu)*np.sin(T*uu),np.ones_like(uu),uu],1)
    coef,*_=np.linalg.lstsq(X(uc),series[o-CTX:o],rcond=None); return float(np.abs(X(uh)@coef-series[o:o+H]).mean())
V2=[]
for n0 in (1,10):
    T=zeros[n0-1]
    for b in (0.4,0.3):
        lab=f'R_arith_OFF_n{n0}_b{b}'; os_=[r['origin'] for r in R2['runs'] if r['exp']=='X1_offD' and r['series']==lab]
        det=float(np.mean([mode_fit_mae(U[lab],o,T,0.5-b) for o in os_])); tf=mae_of('X1_offD',lab); lin=float(np.mean([r['mae_linear'] for r in R2['runs'] if r['exp']=='X1_offD' and r['series']==lab]))
        V2.append({'series':lab,'mae_mode_fit_det':det,'mae_timesfm':tf,'mae_linear':lin,'gain_det':lin/det,'gain_timesfm':lin/tf})
# V2 : (a) les gains déterministes et TimesFM sont ordonnés de la même façon (accord de rang parfait) ; (b) là où l'OFF est visible
# (décalage > σ), les deux gains dépassent 1 ; (c) là où il est invisible, le gain déterministe reste ≈ 1 (pas de mode à ajuster)
for v in V2: v['visible']=bool(META['off_max_abs_shift'][v['series'].replace('R_arith_OFF_','')]>sig)
rk=lambda a:np.argsort(np.argsort(a)); rank_ok=bool(np.all(rk([v['gain_det'] for v in V2])==rk([v['gain_timesfm'] for v in V2])))
ok2=rank_ok and all((v['gain_det']>1 and v['gain_timesfm']>1) if v['visible'] else (v['gain_det']<1.5) for v in V2)
check('V2 mode dominant : accord de rang des gains déterministe/TimesFM, gains >1 des deux côtés là où l OFF est visible (>σ), ≈1 ailleurs',ok2,'; '.join(f"{v['series']}{'*' if v['visible'] else ''}: det {v['gain_det']:.1f}×, TF {v['gain_timesfm']:.1f}×" for v in V2)+' (* = visible)')
# V3 : grammaire — régression déterministe cible ~ tendance + covariables (contexte), extrapolée avec covariables futures
def cov_reg_mae(o,keys):
    uc=u[o-CTX:o]; uh=u[o:o+H]
    def X(sl,uu): return np.stack([np.ones_like(uu),uu]+[U[k][sl] for k in keys],1)
    coef,*_=np.linalg.lstsq(X(slice(o-CTX,o),uc),U['R_arith'][o-CTX:o],rcond=None); return float(np.abs(X(slice(o,o+H),uh)@coef-U['R_arith'][o:o+H]).mean())
os_=sorted({r['origin'] for r in R2['runs'] if r['exp']=='X3_grammarCov'})
V3={name:float(np.mean([cov_reg_mae(o,keys) for o in os_])) for name,keys in [('none',[]),('auth',['G_diff','G_sojourn']),('perm',['G_diff_perm','G_sojourn_perm']),('noise',['G_noise'])]}
V3_tf={name:mae_of('X3_grammarCov',f'R_arith|cov={name}') for name in ('auth','perm','noise')}; V3_tf['none']=on
ok3=(V3['auth']>=0.97*V3['perm']) and (V3_tf['auth']>=0.97*V3_tf['perm'])
check('V3 grammaire authentique n apporte pas plus que la grammaire permutée (déterministe ET TimesFM, tolérance 3 %)',ok3,f"det {json.dumps({k:round(v,6) for k,v in V3.items()})} ; TF {json.dumps({k:round(v,6) for k,v in V3_tf.items()})}")
# V4 : signes demi-échelle — recalcul direct de E(x) à 60 points (somme explicite sur n<x, sans préfixes)
N=10**7+1; isp=np.ones(N,dtype=bool); isp[:2]=False
for i in range(2,int(N**0.5)+1):
    if isp[i]: isp[i*i::i]=False
primes=np.nonzero(isp)[0]; lam=np.zeros(N)
for p in primes:
    lp=math.log(p); q=p
    while q<N: lam[q]=lp; q*=p
def E_direct(xx):
    m=math.ceil(xx)-1; nn=np.arange(1,m+1); return float(np.sum(lam[1:m+1]*(xx-nn)))-xx*xx/2
rng=np.random.default_rng(1); idx=rng.choice(len(u),60,replace=False); maxrel=0; dh_pos=False; dh_neg=False
for i in idx:
    xx=float(x[i]); dh=(E_direct(xx)-0.5*E_direct(xx/2))/xx**1.5; maxrel=max(maxrel,abs(dh-U['Dhalf_norm'][i])/max(abs(U['Dhalf_norm'][i]),1e-12))
grid_pos=int(np.argmax(U['Dhalf_norm'])); grid_neg=int(np.argmin(U['Dhalf_norm']))
dpos=(E_direct(float(x[grid_pos]))-0.5*E_direct(float(x[grid_pos])/2)); dneg=(E_direct(float(x[grid_neg]))-0.5*E_direct(float(x[grid_neg])/2))
check('V4a E−½E(x/2) : recalcul direct = valeurs de grille (60 points, écart relatif ≤ 1e-6)',maxrel<=1e-6,f"écart max {maxrel:.2e}")
check('V4b E−½E(x/2) change de signe (recalcul direct aux extrêmes de la grille)',dpos>0 and dneg<0,f"x={x[grid_pos]:.4e}: {dpos:.4e} ; x={x[grid_neg]:.4e}: {dneg:.4e}")
# V5 : insensibilité radiale — |k(β)−k(β')| ≤ 1 pour tout rang (théorème pivotCoordinate_sameHeight_shift_le_one), taux de lecture
ks={b:Z[f'pivot_k_b{b}'] for b in [0.5]+META['betas_off']}; maxdk=max(int(np.max(np.abs(ks[0.5]-ks[b]))) for b in META['betas_off'])
rates={b:float(np.mean(Z[f'read_Cplus_lt_pmin_b{b}'])) for b in ks}; nchg=int(np.sum(Z['read_Cplus_lt_pmin_b0.5']!=Z['read_Cplus_lt_pmin_b0.1']))
check('V5 |k(β)−k(1/2)| ≤ 1 sur 5000 rangs (théorème compilé) et lecture C⁺<p_min stable',maxdk<=1 and nchg<=5,f"max|Δk|={maxdk}, rangs dont la lecture change (β=0,5→0,1) : {nchg}, taux={json.dumps({str(k):round(v,4) for k,v in rates.items()})}")
# V6 : troncature — borne de queue Σ_{n>2000} 2/|ρ_n(ρ_n+1)| (n≤5000) ≥ max|R_spec5000−R_spec2000|
tail=float(np.sum(2/np.abs((0.5+1j*zeros[2000:])*(1.5+1j*zeros[2000:])))); meas=META['control_truncation_max_abs_Rspec5000_minus_Rspec2000']
check('V6 borne de queue déterministe ≥ écart de troncature mesuré',meas<=tail,f"borne {tail:.2e} ≥ mesuré {meas:.2e}")
out={'internal-app_comparison_summary':A,'internal-app_rows':rows,'V1':V1,'V2':V2,'V3':{'deterministic':V3,'timesfm':V3_tf},'V5':{'max_dk':maxdk,'reading_rates':rates,'n_changed':nchg},'V6':{'tail_bound':tail,'measured':meas},'reproducibility':{'n_common':len(common),'max_rel_diff':reldiff},'checks':checks}
(HERE/'e377_verification.json').write_text(json.dumps(out,indent=1))
md=["# E377 — Vérification déterministe (patron internal-app) des conclusions TimesFM\n",
    f"Script : `e377_verify.py` (sans TimesFM ; moteur déterministe internal-app `_linear`/`_ewma`/direction porté verbatim, sans troncature à 0). {n} prévisions TimesFM (run 2, trajectoires sauvegardées) confrontées point par point.\n",
    "## A. Comparaison internal-app (valeur en fin d'horizon, règle AGREE ≤ 10 % / REVIEW ≤ 25 % / DIVERGE > 25 %)\n",
    f"| AGREE | REVIEW | DIVERGE | vérité dans la bande 95 % déterministe | TimesFM dans la bande | MAE TimesFM < MAE linéaire | erreur finale TimesFM < déterministe | direction TimesFM = vérité | direction déterministe = vérité |\n|---|---|---|---|---|---|---|---|---|\n| {cnt['AGREE']} | {cnt['REVIEW']} | {cnt['DIVERGE']} | {A['truth_in_band_rate']:.3f} | {A['timesfm_in_band_rate']:.3f} | {A['timesfm_mae_below_linear_rate']:.3f} | {A['end_point_abs_err_timesfm_lt_deterministic_rate']:.3f} | {A['direction_agreement_tf_vs_truth']:.3f} | {A['direction_agreement_det_vs_truth']:.3f} |\n",
    "Lecture : la règle internal-app (écart relatif à la valeur prédite) est peu informative pour des séries signées oscillant autour de 0 (dénominateur ≈ 0 ⇒ DIVERGE mécanique) ; la bande résiduelle et les MAE sont les comparaisons pertinentes.\n",
    "### Par expérience\n\n| exp | n | AGREE | REVIEW | DIVERGE | vérité dans bande | MAE TF < lin |\n|---|---|---|---|---|---|---|"]
for e in sorted({r['exp'] for r in rows}):
    rr=[r for r in rows if r['exp']==e]; c=lambda s:sum(r['comparison']['status']==s for r in rr)
    md.append(f"| {e} | {len(rr)} | {c('AGREE')} | {c('REVIEW')} | {c('DIVERGE')} | {sum(r['comparison']['truth_in_deterministic_band'] for r in rr)/len(rr):.2f} | {sum(r['mae_timesfm']<r['mae_linear'] for r in rr)/len(rr):.2f} |")
md+=["\n## B. Conclusions du modèle recalculées par une méthode déterministe indépendante\n","| contrôle | statut | détail |\n|---|---|---|"]+[f"| {c['check']} | **{c['status']}** | {c['detail']} |" for c in checks]
md+=["\n### V1 — visibilité OFF : enveloppe déterministe vs TimesFM\n\n| n₀ | T | β | borne déterministe du décalage à x=10⁷ | décalage mesuré | visible (déterministe : > σ) | visible (TimesFM) | ratio OFF/ON |\n|---|---|---|---|---|---|---|---|"]+[f"| {v['n0']} | {v['T']:.1f} | {v['beta']} | {v['shift_bound_det']:.2e} | {v['shift_measured']:.2e} | {v['visible_det']} | {v['visible_timesfm']} | {v['ratio']:.3f} |" for v in V1]
md+=["\n### V2 — mode dominant\n\n| série | MAE ajustement déterministe d'un mode | MAE TimesFM | MAE linéaire | gain déterministe | gain TimesFM |\n|---|---|---|---|---|---|"]+[f"| `{v['series']}` | {v['mae_mode_fit_det']:.3e} | {v['mae_timesfm']:.3e} | {v['mae_linear']:.3e} | {v['gain_det']:.1f}× | {v['gain_timesfm']:.1f}× |" for v in V2]
md+=["\n### V3 — grammaire (MAE)\n\n| covariables | régression déterministe | TimesFM |\n|---|---|---|"]+[f"| {k} | {V3[k]:.3e} | {V3_tf[k]:.3e} |" for k in ('none','auth','perm','noise')]
fails=[c for c in checks if c['status']=='FAIL']; md.append(f"\n**Bilan : {len(checks)-len(fails)}/{len(checks)} contrôles PASS.**")
(HERE/'E377_VERIFICATION.md').write_text("\n".join(md)+"\n"); print('FAILS:',len(fails)); sys.exit(1 if fails else 0)
