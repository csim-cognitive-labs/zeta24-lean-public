# E232 — sortie

- q² ≠ pr sur tous les triplets de premiers consécutifs ≤ 2·10⁶ (arithmétique entière exacte) : PASS — 148931 triplets, 0 égalité
- L > 0 ⟺ q² > pr (exact) : PASS — 
- L > 0 sur 0.5185, L < 0 sur 0.4815 des triplets (charge amplifiante si d·L > 0)
- L est lu par les deux corrections : corrélation(L, (c₂ − c₁)·log q/q) > 0,99 pour p > 1000 (identité d'ordre principal) : PASS — 0.99995
- écart relatif médian entre L et (c₂ − c₁) log q / q : 3.342e-05 (termes d'ordre supérieur g²/q²)
- les corrections c₁, c₂ ne contiennent aucune profondeur : identiques pour d = 0 ; 0,1 ; 0,4 (données de la grammaire seules) : PASS — c₁, c₂ sont des fonctions de p, q, r seuls
- d = 0.05 : log(charge) = d·L ≠ 0 sur tous les triplets (windowCharge_log_eq_zero_iff) : PASS — |d·L| médian 5.24e-07
- d = 0.1 : log(charge) = d·L ≠ 0 sur tous les triplets (windowCharge_log_eq_zero_iff) : PASS — |d·L| médian 1.05e-06
- d = 0.25 : log(charge) = d·L ≠ 0 sur tous les triplets (windowCharge_log_eq_zero_iff) : PASS — |d·L| médian 2.62e-06
- d = 0.4 : log(charge) = d·L ≠ 0 sur tous les triplets (windowCharge_log_eq_zero_iff) : PASS — |d·L| médian 4.19e-06
- contre-modèle de l'implication « grammaire ⟹ d·L = 0 » : pour chaque triplet, les données (p, q, r, c₁, c₂) sont communes à toutes les profondeurs ; la charge d·L parcourt ℝ quand d parcourt ℝ : PASS — aucune contrainte de la grammaire ne lit d
