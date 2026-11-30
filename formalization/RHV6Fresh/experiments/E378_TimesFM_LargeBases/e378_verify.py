#!/usr/bin/env python3
"""E378 — vérification déterministe (patron internal-app) sur les grandes bases.
A. Comparaison internal-app pour chaque prévision (tendance linéaire + bande 95 %, EWMA, direction, AGREE/REVIEW/DIVERGE, couverture).
B. Conclusions recalculées sans TimesFM :
   W1 écarts de zéros : moyenne du spacing normalisé = 1 (théorie) ; variance réelle entre GUE et Poisson ; TimesFM ne bat pas
      la moyenne théorique sur les spacings réels mieux que sur le témoin GUE (pas de structure prédictive au-delà de la répulsion).
   W2 fluctuation S : |S| borné sur 2M zéros (max < 2) ; TimesFM vs 0.
   W3 écarts de premiers : moyenne de r = g − log p ≈ 0 (Cramér) ; TimesFM ne bat pas la moyenne log p (réf. déterministe) ni ne
      distingue les premiers réels du témoin de Cramér — réponse à la limite (v) d'E327 (prédicteur non linéaire).
   W4 canal χ₃ : biais de Chebyshev (Σχ<0 presque partout) ; TimesFM sur χ_cum/√p vs marche ±1.
   W5 chemins E2M : identité d'extrémité |Σ(N15−N51)| ≤ 1 sur 2M (déterministe) ; comptes = ChatGPT.
   W6 raccord à 10⁹ : formule explicite (100k zéros) ; seuil de visibilité OFF déterministe vs TimesFM ; raccord E377/E378 à x=10⁷.
"""
import json, math, pathlib, sys, numpy as np
HERE=pathlib.Path(__file__).resolve().parent; EXP=HERE.parent
R=json.loads((HERE/'e378_timesfm_results.json').read_text()); M=json.loads((HERE/'series'/'metadata.json').read_text())
Zr=np.load(HERE/'series'/'zeros_rank.npz'); Pr=np.load(HERE/'series'/'primes_rank.npz'); Bk=np.load(HERE/'series'/'blocks.npz'); Ug=np.load(HERE/'series'/'u_series.npz')
H=R['horizon']; CTX=R['ctx']; checks=[]
def check(name,ok,detail): checks.append({'check':name,'status':'PASS' if ok else 'FAIL','detail':detail}); print(('PASS ' if ok else 'FAIL '),name,'—',detail)
def _linear(values,hs):
    n=len(values); xs=np.arange(n); mx=xs.mean(); my=np.mean(values); den=np.sum((xs-mx)**2)
    slope=0.0 if den==0 else float(np.sum((xs-mx)*(values-my))/den); icpt=my-slope*mx; pred=icpt+slope*(n-1+max(1,hs))
    res=values-(icpt+slope*xs); rmse=math.sqrt(float(np.sum(res*res))/max(1,n-2)); return pred,pred-1.96*rmse,pred+1.96*rmse,slope
def _ewma(v,a=0.35):
    r=v[0]
    for x in v[1:]: r=a*x+(1-a)*r
    return r
def _dir(v,ref): return 'UP' if v>ref*1.01 else ('DOWN' if v<ref*0.99 else 'STABLE')
SRC={'Z_zeros_rank':Zr,'P_primes_rank':Pr,'B_e2m_blocks':Bk,'U_remainder_1e9':Ug}
def ar_forecast(c,p=8,h=H):
    X=np.stack([c[p-i-1:len(c)-i-1] for i in range(p)]+[np.ones(len(c)-p)],1); y=c[p:]
    coef,*_=np.linalg.lstsq(X,y,rcond=None); hist=list(c[-p:]); out=[]
    for _ in range(h):
        v=float(np.dot(coef[:p],hist[::-1])+coef[p]); out.append(v); hist=hist[1:]+[v]
    return np.array(out)
for r in R['runs']:
    s_=SRC[r['exp']][r['series']]; o=r['origin']; c=s_[o-CTX:o]; tr=np.array(r['truth'])
    r['mae_ctxmedian']=float(np.abs(np.median(c)-tr).mean()); r['mae_ar8']=float(np.abs(ar_forecast(c)-tr).mean())
rows=[]; cnt={'AGREE':0,'REVIEW':0,'DIVERGE':0}; cov=0; better=0
for r in R['runs']:
    s=SRC[r['exp']][r['series']]; o=r['origin']; c=s[o-CTX:o]; pred,lo,hi,sl=_linear(c,H); tf=r['forecast'][-1]; tr=r['truth'][-1]
    rel=abs(tf-pred)/max(abs(pred),1e-9)*100; st='AGREE' if rel<=10 else ('REVIEW' if rel<=25 else 'DIVERGE'); cnt[st]+=1; cov+=(lo<=tr<=hi); better+=(r['mae_timesfm']<r['mae_linear'])
    rows.append({'exp':r['exp'],'series':r['series'],'origin':o,'deterministic':{'predicted_value':pred,'lower':lo,'upper':hi,'slope':sl,'ewma_current':_ewma(c)},'timesfm':{'predicted_value':tf},'truth':tr,
                 'comparison':{'status':st,'relative_delta_pct':rel,'truth_in_band':bool(lo<=tr<=hi),'deterministic_direction':_dir(pred,_ewma(c)),'timesfm_direction':_dir(tf,_ewma(c)),'truth_direction':_dir(tr,_ewma(c))},
                 'mae_timesfm':r['mae_timesfm'],'mae_linear':r['mae_linear'],'mae_naive':r['mae_naive'],'mae_theory':r['mae_theory'],'mae_ctxmean':r['mae_ctxmean'],'mae_ctxmedian':r['mae_ctxmedian'],'mae_ar8':r['mae_ar8']})
n=len(rows); A={'n_forecasts':n,'status_counts':cnt,'truth_in_band_rate':cov/n,'timesfm_mae_below_linear_rate':better/n}
print('A.',json.dumps(A)); check('A1 bande déterministe 95 % couvre la vérité (≥ 0,8)',A['truth_in_band_rate']>=0.8,f"{A['truth_in_band_rate']:.3f}")
def m(exp,lab,key='mae_timesfm'): v=[r[key] for r in R['runs'] if r['exp']==exp and r['series']==lab and r[key] is not None]; return float(np.mean(v)) if v else float('nan')
d=M['det_refs']
# W1
sp=Zr['spacing'][1:]; mean=float(np.mean(sp)); var=float(np.var(sp))
tf_real,th_real=m('Z_zeros_rank','spacing'),m('Z_zeros_rank','spacing','mae_theory'); tf_gue,th_gue=m('Z_zeros_rank','spacing_gue'),m('Z_zeros_rank','spacing_gue','mae_theory'); tf_poi,th_poi=m('Z_zeros_rank','spacing_poisson'),m('Z_zeros_rank','spacing_poisson','mae_theory'); tf_perm=m('Z_zeros_rank','spacing_perm')
check('W1a spacing normalisé : moyenne = 1 à 1e-4 près (2M zéros), variance entre GUE (0,178) et 0 (répulsion)',abs(mean-1)<1e-4 and 0<var<d['gue_var_theory']+0.02,f"moyenne {mean:.6f}, variance {var:.4f} (GUE {d['gue_var_theory']:.4f}, Poisson 1)")
check('W1b TimesFM sur spacings réels : gain contre la moyenne théorique ≤ 1,15× ET pas meilleur que sur le témoin GUE (ratio réel/GUE ≥ 0,9)',th_real/tf_real<=1.15 and tf_real/tf_gue>=0.9,f"réel TF {tf_real:.4f} vs théorie {th_real:.4f} ; GUE TF {tf_gue:.4f} vs théorie {th_gue:.4f} ; Poisson TF {tf_poi:.4f} vs {th_poi:.4f} ; permuté TF {tf_perm:.4f}")
# W2
Smax=float(np.max(np.abs(Zr['S_fluct']))); tfS,thS,linS=m('Z_zeros_rank','S_fluct'),m('Z_zeros_rank','S_fluct','mae_theory'),m('Z_zeros_rank','S_fluct','mae_linear')
arS=m('Z_zeros_rank','S_fluct','mae_ar8')
check('W2 fluctuation S : max|S| < 2 sur 2M zéros ; S est autocorrélée : TimesFM ≈ AR(8) déterministe (ratio dans [0,7 ; 1,3]), tous deux < référence 0',Smax<2 and 0.7<=tfS/arS<=1.3 and tfS<thS and arS<thS,f"max|S|={Smax:.3f}, TF {tfS:.4f}, AR(8) {arS:.4f}, linéaire {linS:.4f}, réf 0 : {thS:.4f}")
# W3
rm=float(np.nanmean(Pr['r_centered'])); tfg,thg,ctg=m('P_primes_rank','gap'),m('P_primes_rank','gap','mae_theory'),m('P_primes_rank','gap','mae_ctxmean'); tfc,thc=m('P_primes_rank','r_cramer'),m('P_primes_rank','r_cramer','mae_theory'); tfr,thr=m('P_primes_rank','r_centered'),m('P_primes_rank','r_centered','mae_theory'); tfp=m('P_primes_rank','gap_perm')
check('W3a écarts de premiers : moyenne de r=g−log p ≈ 0 (|·| < 0,01) sur 50,8 M (Cramér/Mertens)',abs(rm)<0.01,f"moyenne r = {rm:.5f}")
mdg,mdc,arg=m('P_primes_rank','gap','mae_ctxmedian'),m('P_primes_rank','r_cramer','mae_ctxmedian'),m('P_primes_rank','gap','mae_ar8')
gain_real=thg/tfg; gain_cramer=thc/tfc
check('W3b écarts de premiers : le gain de TimesFM sur la moyenne log p est expliqué par la médiane (MAE-optimale) — TF ≈ médiane du contexte à 5 % — et n est pas plus grand sur les premiers réels que sur le témoin de Cramér (réponse à E327 (v))',abs(tfg/mdg-1)<=0.05 and gain_real<=gain_cramer+0.02,f"réel : TF {tfg:.4f}, médiane ctx {mdg:.4f}, AR(8) {arg:.4f}, log p {thg:.4f} (gain {gain_real:.3f}) ; Cramér : TF {tfc:.4f}, médiane {mdc:.4f}, réf {thc:.4f} (gain {gain_cramer:.3f}) ; permuté TF {tfp:.4f}")
# W4
fracneg=d['chebyshev_bias_frac_chi_cum_negative']; tfchi,linchi=m('P_primes_rank','chi_cum_over_sqrtp'),m('P_primes_rank','chi_cum_over_sqrtp','mae_linear'); tfw,linw=m('P_primes_rank','walk_cum_over_sqrtp'),m('P_primes_rank','walk_cum_over_sqrtp','mae_linear')
nvchi,nvw=m('P_primes_rank','chi_cum_over_sqrtp','mae_naive'),m('P_primes_rank','walk_cum_over_sqrtp','mae_naive'); bchi,bw=min(linchi,nvchi),min(linw,nvw)
check('W4 canal χ₃ : biais de Chebyshev (Σχ<0 sur > 99,9 % des premiers ≤ 10⁹) ; TimesFM dans [0,5 ; 2]× de la meilleure référence déterministe (naïf/linéaire) sur χ_cum/√p comme sur la marche ±1',fracneg>0.999 and 0.5<tfchi/bchi<2 and 0.5<tfw/bw<2,f"frac négative {fracneg:.6f}, Σχ final {d['chi_cum_final']:.0f} ; χ : TF {tfchi:.4f} naïf {nvchi:.4f} lin {linchi:.4f} ; marche : TF {tfw:.4f} naïf {nvw:.4f} lin {linw:.4f}")
# W5
check('W5 chemins E2M : comptes 11/15/51/55 = valeurs ChatGPT (18415, 25572, 25571, 18497) et |Σ(N15−N51)| ≤ 1 partout',d['e2m_counts_11_15_51_55']==[18415,25572,25571,18497] and d['cum_signed_15_51_max_abs']<=1,f"{d['e2m_counts_11_15_51_55']}, max|cum| = {d['cum_signed_15_51_max_abs']}")
# W6
sig=M['sigma_R_arith']; on=m('U_remainder_1e9','R_arith'); V=[]
T=np.loadtxt(EXP/'data'/'odlyzko_zeros6_2001052.txt',max_rows=100001)
for k,shift in M['off_max_abs_shift'].items():
    n0=int(k.split('_')[0][1:]); b=float(k.split('_b')[1]); Tz=T[n0-1]; r2=1-b+1j*Tz; r1=b+1j*Tz; rho=0.5+1j*Tz; xm=10**9
    bound=2*xm**(0.5-b)/abs(r2*(r2+1))+2*xm**(b-0.5)/abs(r1*(r1+1))+2/abs(rho*(rho+1)); ratio=m('U_remainder_1e9',f'R_arith_OFF_{k}')/on
    V.append({'quartet':k,'T':float(Tz),'beta':b,'bound_det':bound,'shift_measured':shift,'visible_det':bool(shift>sig),'visible_timesfm':bool(abs(ratio-1)>0.15),'ratio':ratio,'bound_holds':bool(shift<=bound*1.0001)})
check('W6a formule explicite à 10⁹ : max|R_arith−R_spec(100k)|/√x ≤ 1e-6 ; borne triangulaire ≥ décalage OFF mesuré',M['control_explicit_formula_max_abs_Rarith_minus_Rspec100k']<=1e-6 and all(v['bound_holds'] for v in V),f"{M['control_explicit_formula_max_abs_Rarith_minus_Rspec100k']:.2e}")
agree=sum(v['visible_det']==v['visible_timesfm'] for v in V)
check('W6b visibilité OFF déterministe (décalage>σ) = TimesFM sur ≥ 5/6 quartets à 10⁹',agree>=5,'; '.join(f"{v['quartet']}: det {v['visible_det']} TF {v['visible_timesfm']} (ratio {v['ratio']:.3f})" for v in V))
# raccord E377/E378 : recalcul de R_arith(x=10⁷) exactement au point de grille E377 avec les préfixes E378 (indépendants : crible segmenté, long double)
e377=np.load(EXP/'E377_TimesFM_CertificateCampaign'/'series'/'u_series.npz'); i=int(np.argmin(np.abs(e377['u']-math.log(1e7)))); x7=math.exp(float(e377['u'][i]))
sys.path.insert(0,str(EXP/'E327_PrimeQuantitativeGrammar')); from e327_common import sieve_primes
P=sieve_primes(int(x7)+10); lp=np.log(P.astype(float)); pp=[];pw=[]
for p in P[P<=int(x7**0.5)+1]:
    q=int(p)*int(p)
    while q<x7: pp.append(q); pw.append(math.log(p)); q*=int(p)
Lsum=float(np.sum(lp[P<x7]))+sum(pw); nL=float(np.sum((P[P<x7]*lp[P<x7])))+sum(q*w for q,w in zip(pp,pw))
Rj=(Lsum-nL/x7-(x7/2-math.log(2*math.pi)+((1/12-0.2487544770)/(-1/12))/x7))/math.sqrt(x7)
check('W6c raccord E377/E378 : R_arith(10⁷)/√x recalculé indépendamment = valeur E377 à 1e-9',abs(Rj-float(e377['R_arith'][i]))<1e-9,f"E377 {float(e377['R_arith'][i]):.10f} vs recalcul {Rj:.10f} (grille E378 au point voisin : écart {M['control_join_E377_at_1e7_abs_diff']:.2e}, dû au décalage de grille)")
out={'internal-app_comparison_summary':A,'internal-app_rows':rows,'W1':{'mean':mean,'var':var,'tf_real':tf_real,'th_real':th_real,'tf_gue':tf_gue,'th_gue':th_gue,'tf_poisson':tf_poi,'th_poisson':th_poi,'tf_perm':tf_perm},'W2':{'Smax':Smax,'tf':tfS,'th':thS},
     'W3':{'r_mean':rm,'tf_gap':tfg,'th_gap':thg,'ctxmean_gap':ctg,'tf_cramer':tfc,'th_cramer':thc,'tf_r':tfr,'th_r':thr,'tf_perm':tfp},'W4':{'fracneg':fracneg,'tf_chi':tfchi,'lin_chi':linchi,'tf_walk':tfw,'lin_walk':linw},'W6':V,'checks':checks}
(HERE/'e378_verification.json').write_text(json.dumps(out,indent=1))
md=["# E378 — Vérification déterministe (patron internal-app) : grandes bases (premiers ≤ 10⁹, 2 001 052 zéros)\n",f"{n} prévisions TimesFM confrontées au moteur déterministe internal-app (`_linear` + bande 95 %, EWMA, direction) et aux références théoriques de chaque canal.\n",
    "## A. Comparaison internal-app\n",f"| AGREE | REVIEW | DIVERGE | vérité dans la bande 95 % | MAE TimesFM < MAE linéaire |\n|---|---|---|---|---|\n| {cnt['AGREE']} | {cnt['REVIEW']} | {cnt['DIVERGE']} | {A['truth_in_band_rate']:.3f} | {A['timesfm_mae_below_linear_rate']:.3f} |\n",
    "### Par série (MAE moyennes sur les origines)\n\n| exp | série | TimesFM | naïf | linéaire | AR(8) | médiane ctx | référence théorique | moyenne ctx |\n|---|---|---|---|---|---|---|---|---|"]
seen=set()
for r in R['runs']:
    k=(r['exp'],r['series'])
    if k in seen: continue
    seen.add(k); th=m(*k,'mae_theory'); md.append(f"| {k[0]} | `{k[1]}` | {m(*k):.4e} | {m(*k,'mae_naive'):.4e} | {m(*k,'mae_linear'):.4e} | {m(*k,'mae_ar8'):.4e} | {m(*k,'mae_ctxmedian'):.4e} | {'—' if math.isnan(th) else f'{th:.4e}'} | {m(*k,'mae_ctxmean'):.4e} |")
md+=["\n## B. Contrôles déterministes\n","| contrôle | statut | détail |\n|---|---|---|"]+[f"| {c['check']} | **{c['status']}** | {c['detail']} |" for c in checks]
md+=["\n### W6 — visibilité OFF à x ≤ 10⁹\n\n| quartet | T | β | borne déterministe | décalage mesuré | visible (det) | visible (TimesFM) | ratio |\n|---|---|---|---|---|---|---|---|"]+[f"| {v['quartet']} | {v['T']:.1f} | {v['beta']} | {v['bound_det']:.2e} | {v['shift_measured']:.2e} | {v['visible_det']} | {v['visible_timesfm']} | {v['ratio']:.3f} |" for v in V]
fails=[c for c in checks if c['status']=='FAIL']; md.append(f"\n**Bilan : {len(checks)-len(fails)}/{len(checks)} contrôles PASS.**")
(HERE/'E378_VERIFICATION.md').write_text("\n".join(md)+"\n"); print('FAILS:',len(fails)); sys.exit(1 if fails else 0)
