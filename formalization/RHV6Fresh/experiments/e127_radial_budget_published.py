#!/usr/bin/env python3
"""E127 — budget radial et excès radial aux raccords, sur les 300 zéros ON publiés (E121).
Passages (e=j, l=j+1), M=p_min(e)=Occ(l). A_z(M)=M^β_z/‖ρ_z‖, ‖ρ‖=hypot(β,T).
RadialExcess(e,l)=(β_l-β_e)·log M − log(‖ρ_l‖/‖ρ_e‖) ; RadialBudget=log(‖ρ_l‖/‖ρ_e‖)/log M.
Arithmétique sur les définitions : aucune conclusion sur RH."""
import csv,math,os
import numpy as np
HERE=os.path.dirname(os.path.abspath(__file__))
R=list(csv.DictReader(open(os.path.join(HERE,"e121_tower_data_300.csv"))))
T=np.array([float(r["T"]) for r in R]); pm=[int(r["p_min"]) for r in R]; oc=[int(r["Occ"]) for r in R]
assert all(float(r["beta"])==0.5 for r in R)
n=len(R)-1
out=[]; P=lambda s="": (print(s),out.append(s))
hyp=math.hypot
Te=T[:-1]; Tl=T[1:]
M=np.array([pm[j] for j in range(n)],float)
for j in range(n): assert oc[j+1]==pm[j]
logM=np.log(M)
def Aval(b,t,m): return m**b/hyp(b,t)
def excess(be,bl,te,tl,m): return (bl-be)*math.log(m)-math.log(hyp(bl,tl)/hyp(be,te))
def qs(x): return {q:float(np.percentile(x,q)) for q in (1,5,25,75,95,99)}
def stat(x,f="{:.6e}"): return "min "+f.format(np.min(x))+", médiane "+f.format(np.median(x))+", max "+f.format(np.max(x))
def qline(x): return ", ".join(f"q{q}%={v:.4e}" for q,v in qs(x).items())

P("# E127 — budget radial et excès radial, données E121 (300 zéros ON, 299 passages)\n")
P("Définitions : A_z(M)=M^β_z/‖ρ_z‖, ‖ρ‖=hypot(β,T) ; RadialExcess=(β_l−β_e)·log M − log(‖ρ_l‖/‖ρ_e‖) ; RadialBudget=log(‖ρ_l‖/‖ρ_e‖)/log M ; M=p_min(e)=Occ(l) (assert Occ(l)==p_min(e) vérifié sur 299/299).\n")

# ---- Etape 1 : identité
err=0.0; errs=[]
for j in range(n):
    m=int(M[j])
    for be,bl,te,tl in ((0.5,0.5,Te[j],Tl[j]),(0.5,0.7,Te[j],Tl[j]),(0.5,0.9,Te[j],Te[j]),(0.3,0.7,Te[j],Te[j]),(0.5,1.5,Te[j],Tl[j])):
        lhs=math.log(Aval(bl,tl,m)/Aval(be,te,m)); rhs=excess(be,bl,te,tl,m)
        errs.append(abs(lhs-rhs))
P("## 1. Identité log(A_l/A_e) = RadialExcess")
P(f"- erreur absolue max sur {len(errs)} évaluations (299 passages × 5 configurations β/T) : {max(errs):.3e}")

# ---- Etape 2 : ON
gap=Tl-Te
budget=np.array([math.log(hyp(.5,Tl[j])/hyp(.5,Te[j]))/logM[j] for j in range(n)])
exc=np.array([excess(.5,.5,Te[j],Tl[j],M[j]) for j in range(n)])
ratio=np.array([math.exp(exc[j]) for j in range(n)])
P("\n## 2. ON (β_e=β_l=1/2)")
P("Passages (j = indice CSV de e ; l=j+1) : première et dernière dizaine.\n")
P("| j | M | T_e | T_l | Budget | Excess | A_l/A_e |"); P("|---|---|---|---|---|---|---|")
for j in list(range(10))+list(range(n-10,n)):
    P(f"| {j+1} | {int(M[j])} | {Te[j]:.6f} | {Tl[j]:.6f} | {budget[j]:.6e} | {exc[j]:.6e} | {ratio[j]:.8f} |")
    if j==9: P("| ... | | | | | | |")
for nm,x in (("Budget",budget),("Excess",exc),("A_l/A_e",ratio)):
    P(f"- {nm} : {stat(x)}")
    P(f"  - quantiles : {qline(x)}")
P(f"- #(Excess<0) = {int((exc<0).sum())}/{n} ; #(Excess=0) = {int((exc==0).sum())} ; #(Excess>0) = {int((exc>0).sum())} ; #(Budget<=0) = {int((budget<=0).sum())}")
pred=gap/(Te*logM)
cor=float(np.corrcoef(budget,pred)[0,1]); cs=float(np.corrcoef(np.log(budget),np.log(pred))[0,1])
P(f"- corrélation de Pearson Budget vs gap/(T_e·log M) : {cor:.6f} (sur log-log : {cs:.6f}) ; rapport Budget/[gap/(T_e log M)] : {stat(budget/pred,'{:.6f}')}")

# ---- Etape 3 : OFF controle
def f_off(d,j): return d*logM[j]-math.log(hyp(.5+d,Tl[j])/hyp(.5,Te[j]))
dnaive=budget.copy(); dstar=np.full(n,np.nan); exist=0; nroot_check=0
for j in range(n):
    if f_off(0.0,j)>=0: continue
    lo,hi=0.0,max(1.0,2*dnaive[j])
    while f_off(hi,j)<0: hi*=2
    for _ in range(200):
        mid=(lo+hi)/2
        if f_off(mid,j)<0: lo=mid
        else: hi=mid
    dstar[j]=(lo+hi)/2; exist+=1
# monotonie: f'(d)=logM-(.5+d)/((.5+d)^2+Tl^2) ; borne (.5+d)/((.5+d)^2+T^2) <= 1/(2T)
fp_min=min(math.log(M[j])-1/(2*Tl[j]) for j in range(n))
ok=~np.isnan(dstar)
ratio_ds=dstar[ok]/dnaive[ok]
P("\n## 3. OFF contrôlé : (T_e,T_l,M) gardés, β_e=1/2, β_l=1/2+δ")
P("Seuils :\n- (a) δ_c^naïf = Budget (normes ON) ;\n- (b) δ*^exact : racine de f(δ)=δ·log M − log(hypot(1/2+δ,T_l)/hypot(1/2,T_e)) (bissection 200 itérations).")
P(f"- Existence/unicité : f(0)=−Budget<0 pour tous les passages (#Budget>0 = {int((budget>0).sum())}/{n}) ; f'(δ)=log M − (1/2+δ)/((1/2+δ)²+T_l²) ≥ log 2 − 1/(2T_l) > 0 pour δ≥0 (minimum numérique sur le corpus de log M − 1/(2T_l) : {fp_min:.6f}) ; f(δ)→+∞ ; donc racine unique δ*>0 par monotonie stricte + TVI. Racines trouvées : {exist}/{n}.")
P(f"- δ_c^naïf : {stat(dnaive)}")
P(f"- δ*^exact : {stat(dstar[ok])}")
P(f"- δ*/δ_c^naïf : {stat(ratio_ds,'{:.10f}')}  (toujours >1 : {bool((ratio_ds>1).all())}) ; f(δ_c^naïf)<0 strictement sur {int(sum(f_off(dnaive[j],j)<0 for j in range(n)))}/{n}")
sc=dstar[ok]*Te[ok]*logM[ok]
sc2=dstar[ok]*Tl[ok]*logM[ok]
P(f"- δ*·T_e·log M : {stat(sc,'{:.6f}')}  (compare gap/T_e : {stat((gap/Te)[ok],'{:.6f}')}) ")
P(f"- δ*·T_l·log M : {stat(sc2,'{:.6f}')}")
P(f"- δ_c^naïf·T_e·log M : {stat(dnaive*Te*logM,'{:.6f}')} ; δ_c^naïf médian ≈ gap/(T log M) ; δ*·log M médian / (gap/T) = {float(np.median(dstar[ok]*logM[ok]/(gap/Te)[ok])):.6f}")
P("\nSigne de RadialExcess (comptes sur 299 passages ; neg/zéro/pos ; zéro = |Excess|≤1e-12) :\n")
def signs(mult,base):
    r=[]
    for j in range(n):
        d=mult*base[j]; e=excess(.5,.5+d,Te[j],Tl[j],M[j])
        r.append(e)
    r=np.array(r); return int((r<-1e-12).sum()),int((abs(r)<=1e-12).sum()),int((r>1e-12).sum()),r
P("| base | multiple | Excess<0 | ≈0 | Excess>0 | max|Excess| au multiple indiqué |"); P("|---|---|---|---|---|---|")
res={}
for nm,base in (("δ_c^naïf",dnaive),("δ*^exact",np.nan_to_num(dstar))):
    for mu in (.25,.5,1,2,10):
        a,b,c,r=signs(mu,base); res[(nm,mu)]=r
        P(f"| {nm} | {mu} | {a} | {b} | {c} | {np.max(abs(r)):.3e} |")
r1=res[("δ*^exact",1)]
P(f"\n- À δ=δ*^exact : max|Excess| = {np.max(abs(r1)):.3e} (exigence ≤1e-12 : {'OK' if np.max(abs(r1))<=1e-12 else 'NON ATTEINT'}).")
r2=res[("δ_c^naïf",1)]
P(f"- À δ=δ_c^naïf : Excess strictement <0 sur {int((r2<0).sum())}/{n} ; valeurs : {stat(r2)} ; quantiles {qline(r2)}. Ordre de grandeur : Excess(δ_c)= −log(hypot(1/2+δ_c,T_l)/hypot(1/2,T_l)) ≈ −δ_c/(2T_l²) : ratio Excess/(−δ_c/(2T_l²)) médian {float(np.median(r2/(-dnaive/(2*Tl**2)))):.6f}. Il est NÉGATIF mais minuscule : le seuil naïf n'annule PAS l'excès ; l'écart est dû à la croissance de ‖ρ_l‖ avec δ.")
for mu in (2,10):
    r=res[("δ_c^naïf",mu)]
    P(f"- δ={mu}×δ_c^naïf : Excess min {r.min():.4e}, médiane {np.median(r):.4e}, max {r.max():.4e}")
P("- Lecture élémentaire : f croît strictement en δ, donc Excess<0 pour δ<δ*, =0 en δ*, >0 pour δ>δ* (visible dans les colonnes δ*^exact) ; comme δ*/δ_c^naïf ∈ ]1, 1.0014], δ_c^naïf reste négatif (tout juste) et 2×δ_c^naïf est déjà positif sur le corpus (voir table).")

# ---- Cas horizontal
P("\n## 4. Cas horizontal : T_l=T_e=T, un même M par passage (M=p_min(e), T=T_e)")
P("Hypothèses exactes de `towerRaccord_reverses_of_sameHeight` (TowerRaccord.lean l.104-115) : `hT : rZeroHeight e = rZeroHeight l` (même hauteur), `hT2 : 2 ≤ rZeroHeight e` (T ≥ 2), `hβ : rZeroRadialPosition e < rZeroRadialPosition l` (β_e<β_l, δ>0 quelconque) ; conclusion : `‖zeroTerm e R.M‖ < ‖zeroTerm l R.M‖` (i.e. Excess>0 en M=R.M). Le théorème utilisé, `sameHeight_amplitude_inverts_at_raccords` (VerticalEnergyPush.lean l.206), applique `sameHeight_amplitude_inverts_at_primes` avec q≥2 (M premier donc ≥2). Aucune hypothèse sur δ autre que δ>0.")
P(f"- Plus petite T testée : T_min = {Te.min():.9f} (premier zéro) ≥ 2 ; plus petit M = {int(M.min())} (≥2). Les conditions T≥2, M≥2 sont satisfaites sur tout le corpus. Aucun test n'est fait pour T<2 (le corpus n'en contient pas).")
P("\nCas A : β_e=1/2, β_l=1/2+δ. Cas B : β_e=β<1/2, β_l=1−β (δ=1−2β). Pour chaque (cas), sur 299 M (M_j, T_j=T_e du passage j) :\n")
P("| cas | δ | Excess>0 | Excess min (au passage) | Excess médiane | Excess max | A_l/A_e min | A_l/A_e médiane | A_l/A_e max | min Excess/δ |"); P("|---|---|---|---|---|---|---|---|---|---|")
cases=[("A",.5,.5+d,d) for d in (0.001,0.01,0.1,0.4,1,2,10)]+[("B",b,1-b,1-2*b) for b in (0.45,0.4,0.25,0.1,0.01)]
allpos=True; lines=[]
for c,be,bl,d in cases:
    ex=np.array([excess(be,bl,Te[j],Te[j],M[j]) for j in range(n)])
    ar=np.exp(ex); npos=int((ex>0).sum()); allpos&=(npos==n)
    jm=int(np.argmin(ex))
    P(f"| {c} (β_e={be:g},β_l={bl:g}) | {d:g} | {npos}/{n} | {ex.min():.4e} (j={jm+1}, M={int(M[jm])}, T={Te[jm]:.3f}) | {np.median(ex):.4e} | {ex.max():.4e} | {ar.min():.8f} | {np.median(ar):.8f} | {ar.max():.8f} | {(ex/d).min():.4f} |")
P(f"\n- Excess>0 sur tous les passages pour tous les (cas,δ) ci-dessus : {allpos}.")
P("\nExemple par M du corpus (cas A, δ=0.001, et cas B β=0.4) : première/dernière valeurs\n")
P("| j | M | T | Excess (A,δ=0.001) | A_l/A_e (A,0.001) | Excess (B,β=0.4) | A_l/A_e (B,0.4) |"); P("|---|---|---|---|---|---|---|")
for j in list(range(5))+list(range(n-5,n)):
    e1=excess(.5,.501,Te[j],Te[j],M[j]); e2=excess(.4,.6,Te[j],Te[j],M[j])
    P(f"| {j+1} | {int(M[j])} | {Te[j]:.6f} | {e1:.6e} | {math.exp(e1):.10f} | {e2:.6e} | {math.exp(e2):.8f} |")
    if j==4: P("| ... | | | | | | |")
# grille complète M x T
allM=sorted(set(pm)); ng=0; nbad=0; minr=1e9
for m in allM:
    for t in T:
        for be,bl in ((.5,.501),(.5,.51),(.5,.6),(.5,.9),(.4,.6),(.1,.9),(.01,.99),(.5,1.5),(.5,10.5)):
            e=excess(be,bl,t,t,m); ng+=1
            if e<=0: nbad+=1
            minr=min(minr,e/(bl-be))
P(f"\n- Grille complète (les {len(allM)} p_min distincts des 300 lignes du corpus × les 300 T × 9 couples (β_e,β_l) horizontaux) : {ng} évaluations, Excess<=0 : {nbad} ; min Excess/δ = {minr:.6f} .")
P("\n## 5. Limites")
P("- Tout ce qui précède est de l'arithmétique sur les définitions et sur les M,T publiés ; les passages OFF sont contrôlés (T_e,T_l,M repris du corpus ON), pas observés : aucun zéro hors ligne n'existe dans les données. Aucune conclusion sur RH.")
open(os.path.join(HERE,"e127_radial_budget_published_output.md"),"w").write("\n".join(out)+"\n")
