# E210 — structure logique d'un premier événement de défaut

## 1. Conséquences rigoureuses d'un premier défaut (chaque ligne : théorème Lean ou NON DÉMONTRÉE)
- C1 [DÉMONTRÉ] paire miroir OFF à T* : bas + haut, distincts, même hauteur, même multiplicité — `first_off_level_has_mirror_pair`
- C2 [DÉMONTRÉ] saut OFF pair : ΔD(T*) = 2·fibre_BASSE(T*) ≥ 2 — `offLine_fiber_contribution_even, zeroCountDeficit_eq`
- C3 [DÉMONTRÉ] fibre(T*) = fibre_ON(T*) + 2·fibre_BASSE(T*) — `fiberCount_eq_on_add_low_add_high`
- C4 [DÉMONTRÉ] ΔN = fibre(T*) ≥ 2 au passage consécutif qui atteint T* — `passage_count_step_eq_fiber, two_le_fiberCount_of_low`
- C5 [DÉMONTRÉ] ΔN₀ = fibre_ON(T*) = multiplicité de ζ en 1/2 + iT* (lecture ponctuelle, pas un changement de signe) — `passage_onCount_step_eq_fiber, onFiberCount_eq`
- C6 [DÉMONTRÉ (aveugle)] variation d'argument sur [−1,2]×[T_e,T_l] = fibre entière, aveugle au côté ; S(T) non bornée dans le dépôt — `completedEntire_argument_principle, box_order_sum`
- C7 [DÉMONTRÉ] ON double et paire OFF donnent le même pas ΔN = 2 ; seule ΔD les sépare — `onLine_double_breaks_count_step, count_step_iff_on_unique_simple`
- C8 [DÉMONTRÉ] dernier ON antérieur = départ du passage : monte, miroir annulé, historique ON, D = 0 sous T* — `first_regime_break_profile`
- C9 [DÉMONTRÉ] passage sortant du bas à hauteur gardée ; λ > 1 encadré par (1/2−β)/(T²+1/4) et (1/2−β)/T² — `exists_fiberSuccessor, radialFactor_gt_one_iff, arrival_contact_geometry`
- C10 [NON DÉMONTRÉE] une loi indépendante du comptage ou de la structure analytique interdit la première apparition — `—`
- C11 [DÉMONTRÉ (caractérisation)] ΔD(T_e, T*) = 0 ⟺ aucun membre hors ligne dans ]T_e, T*] (forme exacte de l'obligation) — `counting_increment_eq_iff_noOffInInterval`
- C12 [DÉMONTRÉ (équivalence)] l'obligation ΔD = 0 sur tout passage d'historique ON est ÉQUIVALENTE à RH — `lineDefect_invariant_iff_riemannHypothesis`
[PASS] Toutes les conséquences C1–C9, C11, C12 sont rapportées à un théorème Lean nommé ; C10 est la seule NON DÉMONTRÉE

## 2. Argument S(T) : observé, et sous un premier défaut hypothétique (jamais un vrai zéro)
T* = 51.3721 (milieu de T₁₀, T₁₁) ; max |S| observé 1.143 ; max |S| hypothétique 3.094
Un saut +2 de N sans zéro ON rend |S| ≥ 2 au-delà de T* : incompatible avec les OBSERVATIONS (|S| < 3/2 sur la plage), mais
aucun théorème du dépôt ni résultat inconditionnel connu ne borne S (S(T) = Ω(√(log T / log log T)), Selberg ; |S| > 1 déjà atteint).
[PASS] Le défaut hypothétique n'est exclu par aucune borne démontrée sur S (|S| < 3/2 est une observation) — 1.143 < 3/2 ; hypothétique 3.094
Méthode de Turing (mpmath `nzeros`) : elle compte N(T) total ; elle accepterait un saut +2 ; elle ne lit pas la ligne.

## 3. Enroulement de ζ sur les rectangles de droite [σ', 2] × [T_e, T_l], σ' → 1/2⁺ (numérique)
[PASS] Enroulement nul (|w| < 0,05) sur 40 rectangles de droite σ' ∈ {0,75, 0,6, 0,55, 0,51}, passages vers les rangs 2–11 — max |w| = 0.0000
Lecture : `lineDefect_zero_of_right_boxes` — des rectangles de droite d'enroulement nul pour σ' → 1/2⁺ donnent ΔD = 0 ;
la valeur certifiée de ces enroulements à TOUTE hauteur est exactement l'absence de membre haut : c'est l'obligation, pas une dérivation.
[PASS] Rectangle entier [−1, 2] × ]T₁, T₂] : enroulement 1 (fibre de T₂ ; il compterait 2 pour une paire : aveugle au côté) — 1.0000

## 4. Parité des fibres : compositions possibles d'une fibre et leurs pas (ΔN, ΔN₀, ΔD)
- ON simple : ΔN = 1, ΔN₀ = 1, ΔD = 0
- ON double : ΔN = 2, ΔN₀ = 2, ΔD = 0
- paire OFF simple : ΔN = 2, ΔN₀ = 0, ΔD = 2
- paire OFF + ON simple : ΔN = 3, ΔN₀ = 1, ΔD = 2
- paire OFF double : ΔN = 4, ΔN₀ = 0, ΔD = 4
- deux paires OFF : ΔN = 4, ΔN₀ = 0, ΔD = 4
- ON triple : ΔN = 3, ΔN₀ = 3, ΔD = 0
[PASS] ΔD est pair dans toutes les compositions (parité démontrée) et ΔN seul ne sépare pas « ON double » de « paire OFF »

## 5. Conclusion
Aucune contradiction ne résulte des hypothèses connues : toutes les conséquences C1–C9 sont vraies pour la paire hypothétique,
C10 n'est portée par aucun théorème. La propriété manquante est une loi qui lit N₀ (la ligne) et non N (le rectangle) :
exactement `CountingExtension` / `ΔD = 0`, équivalente à RH une fois quantifiée (`lineDefect_invariant_iff_riemannHypothesis`).

RÉSULTAT : 5 PASS, 0 FAIL ; durée 36 s
