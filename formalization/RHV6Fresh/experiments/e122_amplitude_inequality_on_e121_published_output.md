# E122 — inégalité d'amplitude aux raccords, données E121 (300 zéros ON)

## 1. ON : inégalité aux deux raccords
- q1=Occ(l)=p_min(e) : 299/299 ; q2=p_min(l) : 299/299
- ratio d'amplitude A_l/A_e = ρ_e/ρ_l (indépendant de q, β_e=β_l) : min 0.672607, max 0.999226, tous <1 : True
- marge log(ρ_l/ρ_e) : min 0.00077, médiane 0.00497, max 0.39659

## 2. Marge de β : Δβ_max(q) = log(ρ_l/ρ_e)/log q  (q^{Δβ} ≤ ρ_l/ρ_e)
- q1 : min 0.000102, médiane 0.000721, max 0.360996 ; #(Δβ_max<0,2) = 298/299 ; #(Δβ_max<0,1) = 296/299
- q2 : min 0.000102, médiane 0.000720, max 0.246418 ; #(Δβ_max<0,2) = 298/299 ; #(Δβ_max<0,1) = 298/299

## 3. OFF de même hauteur que e (T_l=T_e, β_e<β_l) : l'inégalité tient-elle ?
- (β_e,β_l)=(0.4,0.6) : inégalité FAUSSE à q1 : 299/299, à q2 : 299/299 ; q* = (ρ_l/ρ_e)^(1/Δβ) : max 1.002502 (<2 ⇒ fausse dès q=2 pour toute hauteur)
- (β_e,β_l)=(0.2,0.8) : inégalité FAUSSE à q1 : 299/299, à q2 : 299/299 ; q* = (ρ_l/ρ_e)^(1/Δβ) : max 1.002501 (<2 ⇒ fausse dès q=2 pour toute hauteur)
- (β_e,β_l)=(0.05,0.95) : inégalité FAUSSE à q1 : 299/299, à q2 : 299/299 ; q* = (ρ_l/ρ_e)^(1/Δβ) : max 1.002500 (<2 ⇒ fausse dès q=2 pour toute hauteur)

## 4. Lecture
- ON : l'inégalité est ‖ρ_e‖≤‖ρ_l‖ ⟺ T_e≤T_l : vraie, marge ≈ gap/T, INDÉPENDANTE du premier q.
- OFF même hauteur : q^{Δβ} ≤ ρ_l/ρ_e = 1+O(Δβ/T²) est fausse dès que q>1+O(1/T²) : les deux raccords (q≥2) la cassent toujours.
- ATTENTION : ceci est de l'arithmétique sur les définitions, pas une preuve. L'inégalité est l'EXIGENCE (poussée d'énergie, PVerticalEnergyPush ⟺ RH) ; qu'elle soit fausse pour un OFF même hauteur exclut OFF SI ET SEULEMENT SI on établit qu'elle tient sur tout passage — c'est la prémisse interdite. Le compilateur n'a pas de théorème qui l'établit.
- Ce que les données ajoutent : à hauteurs distinctes la marge ON est ≈ gap/T ≈ 1e-3 (Δβ_max médian 7e-4), donc l'inégalité laisse une tolérance β minuscule ; tout écart β_l−β_e ≥ 0,1 la casse sur 296–298/299 passages. L'inégalité est très β-sensible, mais sa VÉRITÉ pour un zéro hors ligne n'est ni observée (aucun n'existe) ni déduite.
