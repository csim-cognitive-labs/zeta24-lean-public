#!/usr/bin/env python3
"""E122 — l'inégalité q^{β_l}/‖ρ_l‖ ≤ q^{β_e}/‖ρ_e‖ (résidu du compilateur, sonde P7) évaluée sur les données E121.
Passages (e=j, l=j+1), raccords q1=Occ(l)=p_min(e)=p_j et q2=p_min(l)=p_{j+1} (lus dans le CSV, pas recalculés).
Partie 1 : ON (β=1/2) — l'inégalité équivaut à ‖ρ_e‖≤‖ρ_l‖, marge log(ρ_l/ρ_e).
Partie 2 : marge de β admise = log(ρ_l/ρ_e)/log q  (Δβ maximal compatible avec l'inégalité au raccord q).
Partie 3 : OFF de même hauteur que e (β_e<β_l, T_l=T_e) : l'inégalité devient q^{Δβ} ≤ ρ_l/ρ_e ; q minimal qui la casse."""
import csv,math,os
HERE=os.path.dirname(os.path.abspath(__file__))
R=list(csv.DictReader(open(os.path.join(HERE,"e121_tower_data_300.csv"))))
T=[float(r["T"]) for r in R]; rho=[float(r["rho_norm"]) for r in R]
pm=[int(r["p_min"]) for r in R]; oc=[int(r["Occ"]) for r in R]
amp=[float(r["amp_pmin(q^β/|ρ|)"]) for r in R]
out=[]; P=lambda s="": (print(s),out.append(s))
P("# E122 — inégalité d'amplitude aux raccords, données E121 (300 zéros ON)\n")
n=len(R)-1; ok1=ok2=0; slack1=[]; slack2=[]; dbmax1=[]; dbmax2=[]; ratio_amp=[]
rows=[]
for i in range(n):
    e,l=i,i+1
    q1=pm[e]; q2=pm[l]
    assert oc[l]==pm[e]                       # raccord compilé Occ(l)=p_min(e)
    for q,ok,sl,db in ((q1,1,slack1,dbmax1),(q2,2,slack2,dbmax2)):
        lhs=q**0.5/rho[l]; rhs=q**0.5/rho[e]
        if lhs<=rhs:
            if ok==1: ok1+=1
            else: ok2+=1
        s=math.log(rho[l]/rho[e]); sl.append(s); db.append(s/math.log(q))
    ratio_amp.append(rho[e]/rho[l])
    rows.append((e+1,T[e],T[l],q1,q2,math.log(rho[l]/rho[e]),math.log(rho[l]/rho[e])/math.log(q1),math.log(rho[l]/rho[e])/math.log(q2)))
P("## 1. ON : inégalité aux deux raccords")
P(f"- q1=Occ(l)=p_min(e) : {ok1}/{n} ; q2=p_min(l) : {ok2}/{n}")
P(f"- ratio d'amplitude A_l/A_e = ρ_e/ρ_l (indépendant de q, β_e=β_l) : min {min(ratio_amp):.6f}, max {max(ratio_amp):.6f}, tous <1 : {all(r<1 for r in ratio_amp)}")
P(f"- marge log(ρ_l/ρ_e) : min {min(slack1):.5f}, médiane {sorted(slack1)[n//2]:.5f}, max {max(slack1):.5f}")
P("\n## 2. Marge de β : Δβ_max(q) = log(ρ_l/ρ_e)/log q  (q^{Δβ} ≤ ρ_l/ρ_e)")
for nm,db in (("q1",dbmax1),("q2",dbmax2)):
    s=sorted(db); P(f"- {nm} : min {s[0]:.6f}, médiane {s[n//2]:.6f}, max {s[-1]:.6f} ; #(Δβ_max<0,2) = {sum(x<0.2 for x in db)}/{n} ; #(Δβ_max<0,1) = {sum(x<0.1 for x in db)}/{n}")
P("\n## 3. OFF de même hauteur que e (T_l=T_e, β_e<β_l) : l'inégalité tient-elle ?")
for be,bl in ((0.4,0.6),(0.2,0.8),(0.05,0.95)):
    fails1=fails2=0; qmin=[]
    for i in range(n):
        Te=T[i]; re=math.hypot(be,Te); rl=math.hypot(bl,Te)
        for q,c in ((pm[i],1),(pm[i+1],2)):
            if q**bl/rl > q**be/re:
                if c==1: fails1+=1
                else: fails2+=1
        # q critique : q^{Δβ}=rl/re  -> q*=(rl/re)^{1/Δβ}
        qmin.append((rl/re)**(1/(bl-be)))
    P(f"- (β_e,β_l)=({be},{bl}) : inégalité FAUSSE à q1 : {fails1}/{n}, à q2 : {fails2}/{n} ; q* = (ρ_l/ρ_e)^(1/Δβ) : max {max(qmin):.6f} (<2 ⇒ fausse dès q=2 pour toute hauteur)")
P("\n## 4. Lecture")
P("- ON : l'inégalité est ‖ρ_e‖≤‖ρ_l‖ ⟺ T_e≤T_l : vraie, marge ≈ gap/T, INDÉPENDANTE du premier q.")
P("- OFF même hauteur : q^{Δβ} ≤ ρ_l/ρ_e = 1+O(Δβ/T²) est fausse dès que q>1+O(1/T²) : les deux raccords (q≥2) la cassent toujours.")
P("- ATTENTION : ceci est de l'arithmétique sur les définitions, pas une preuve. L'inégalité est l'EXIGENCE (poussée d'énergie, PVerticalEnergyPush ⟺ RH) ; qu'elle soit fausse pour un OFF même hauteur exclut OFF SI ET SEULEMENT SI on établit qu'elle tient sur tout passage — c'est la prémisse interdite. Le compilateur n'a pas de théorème qui l'établit.")
P("- Ce que les données ajoutent : à hauteurs distinctes la marge ON est ≈ gap/T ≈ 1e-3 (Δβ_max médian 7e-4), donc l'inégalité laisse une tolérance β minuscule ; tout écart β_l−β_e ≥ 0,1 la casse sur 296–298/299 passages. L'inégalité est très β-sensible, mais sa VÉRITÉ pour un zéro hors ligne n'est ni observée (aucun n'existe) ni déduite.")
open(os.path.join(HERE,"e122_amplitude_inequality_on_e121_published_output.md"),"w").write("\n".join(out)+"\n")
