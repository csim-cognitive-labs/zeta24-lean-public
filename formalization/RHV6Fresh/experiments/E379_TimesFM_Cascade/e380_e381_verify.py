#!/usr/bin/env python3
"""Vérification indépendante E380/E381 (sans réutiliser les tableaux de résultats).
E380 : (i) identité exacte A_k = (π(p_k;6,1) − π(p_k;6,5)) − B_k + O(1) recalculée par comptage direct ; (ii) |B|≤1 ; (iii) A_k ≤ 0 sur tous les rangs ;
E381 : recalcul en haute précision (mpmath 50 chiffres) de L_n sur 4000 rangs tirés au hasard, comparaison au calcul flottant ; taux par fenêtre vs JSON."""
import numpy as np, json, pathlib, mpmath as mp
HERE=pathlib.Path(__file__).resolve().parent; D=np.load(HERE/'series'/'rank_series.npz'); p=D['p'].astype(np.int64); T=D['T']
m=p%6; r={}
a=m[:-1]; b=m[1:]; A=np.cumsum(((a==1)&(b==1)).astype(np.int64)-((a==5)&(b==5))); B=np.cumsum(((a==1)&(b==5)).astype(np.int64)-((a==5)&(b==1)))
pi1=np.cumsum(m==1); pi5=np.cumsum(m==5); k=np.arange(1,len(p)); ident=(pi1[1:]-pi5[1:])-B   # indices décalés
diff=A-ident[:len(A)]; r['E380_identity_A_eq_chi3_minus_B_maxdev']=int(np.abs(diff).max()); r['E380_B_maxabs']=int(np.abs(B).max()); r['E380_A_max']=int(A.max()); r['E380_A_all_nonpositive']=bool(A.max()<=0)
mp.mp.dps=50; rng=np.random.default_rng(1381); idx=rng.integers(1000,len(T)-3,4000); bad=0; L_hp=[]
for n in idx:
    Tn=mp.mpf(float(T[n])); pa=mp.mpf(int(p[n+1])); pb=mp.mpf(int(p[n+2])); phi=mp.atan(Tn/mp.mpf('0.5')); k=mp.ceil((Tn*mp.log(pb)-phi)/mp.pi)-1
    Cm=mp.e**((phi+k*mp.pi)/Tn); L_hp.append(bool(pa<=Cm))
phi=np.arctan(T[idx]/0.5); kk=np.ceil((T[idx]*np.log(p[idx+2].astype(float))-phi)/np.pi)-1; Cm=np.exp((phi+kk*np.pi)/T[idx]); Lf=(p[idx+1]<=Cm)
r['E381_hp_vs_float_mismatch']=int((Lf!=np.array(L_hp)).sum()); r['E381_sample_rate_hp']=float(np.mean(L_hp))
E=json.loads((HERE/'e381_results.json').read_text())['ON']; r['E381_json_last_window_rate']=E['1500000-2000000']['rate']
r['PASS']=bool(r['E380_identity_A_eq_chi3_minus_B_maxdev']<=2 and r['E380_B_maxabs']<=1 and r['E381_hp_vs_float_mismatch']==0)
(HERE/'e380_e381_verification.json').write_text(json.dumps(r,indent=1)); print(json.dumps(r,indent=1))
