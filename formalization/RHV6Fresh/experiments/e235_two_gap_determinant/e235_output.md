# E235 — sortie

- det M_0 = 0 exactement (twoGapDet_self), précision 40 chiffres : PASS — max 0.0e+00
- det impair en d : det(−d) = −det(d) (twoGapDet_swap) : PASS — 
- det ≠ 0 pour d ≠ 0 sur toutes les fenêtres testées (non démontré en général : les poids sont complexes oscillants) : PASS — 240/240
- |det| / (|Δ₀(p,q)||Δ₀(q,r)|) : médiane 1.01e-02, min 3.23e-07 (séparation relative des deux colonnes)
- det d'ordre 1 en d : |det(0,05)|/|det(0,01)| ≈ 5 (médiane à 5 %) : PASS — 5.000
- représentation intégrale det = ∬ (xy)^{ρ₀−1}·2 sinh(d log(y/x)) sur [p,q]×[q,r] (contrôle, quadrature) : PASS — 2.8e-16
- le facteur 2 sinh(d log(y/x)) a le signe de d (y > x sur le domaine) ; le poids (xy)^{ρ₀−1} tourne avec T : le signe de det n'est pas fixé, seul son module mesure la séparation
- 2 écarts, d = 0.0 : valeurs singulières 6.971e-01, 0.000e+00 (rang 1)
- 2 écarts, d = 0.1 : valeurs singulières 9.635e-01, 3.202e-04 (rang 2)
- 3 écarts, d = 0.0 : valeurs singulières 7.827e-01, 2.194e-17 (rang 1)
- 3 écarts, d = 0.1 : valeurs singulières 1.082e+00, 5.833e-04 (rang 2)
- 4 écarts, d = 0.0 : valeurs singulières 7.917e-01, 5.574e-17 (rang 1)
- 4 écarts, d = 0.1 : valeurs singulières 1.095e+00, 6.175e-04 (rang 2)
- contre-modèle : (d = 0,1 ; C) et (d = 0,3 ; C') donnent les mêmes deux sommes observées (rang d'observation 1) : PASS — 
- la grammaire (p, q, r) ne fixe aucune contrainte de rang : M_d est déterminée par (d, T) et les seuls premiers ; aucun énoncé arithmétique ne lit les colonnes séparément : PASS — identification de d ≠ exclusion de d
