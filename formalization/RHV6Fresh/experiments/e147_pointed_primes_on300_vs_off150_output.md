# E147 — premiers pointés : 300 membres ON contre 150 paires OFF aux mêmes hauteurs (une sur deux)

Monde ON : 300 zéros publiés d'Odlyzko, β = 1/2. Monde OFF : 150 paires miroir (β, 1−β) aux hauteurs T₁, T₃, …, T₂₉₉, soit 300 membres, rangés par (T, β). Les membres OFF sont des formules évaluées, pas des zéros. Rang r : Occ = p_{r−1}, p_min = p_r (p₀ = 2).

## A. Premiers pointés, rang par rang

| mesure | β = 0,4 | β = 0,2 |
|---|---|---|
| Occ identique au rang r (300) | 300 | 300 |
| p_min identique au rang r (300) | 300 | 300 |
| premier pointé par C⁺ = p_min, monde OFF (300) | 204 | 204 |
| premier pointé par C⁺ identique ON/OFF (300) | 258 | 258 |
| premier pointé par C⁺ différent ON/OFF, rangs impairs (150) | 0 | 0 |
| premier pointé par C⁺ différent ON/OFF, rangs pairs (150) | 42 | 42 |
| contrôle : OFF = Tour de ligne (β = 1/2) à la même hauteur, premier pointé par C⁺ (300) | 300 | 300 |
| même cellule k de p_min, rangs impairs (même hauteur, 150) | 150 | 150 |
| même cellule k de p_min, rangs pairs (hauteurs T_{2i} contre T_{2i−1}, 150) | 0 | 0 |
| dans la paire, p_min(w) et Occ(w*) dans la même cellule (150) | 150 | 149 |
| premier pointé par C⁺ = p_min, monde ON (300) | 205 | — |

Rangs pairs : k_ON − k_OFF ∈ [1, 7], médiane 3 ; il est à ±1 près (T_{2i} − T_{2i−1})·log p_{2i}/π, la part de hauteur.

## B. Transition modulo 6 et alternance entre deux zéros (passages 1 → 2 à 40 → 41)

Notation : état B = 6k+1, A = 6k−1 ; classe 0 = maintien, 2 = A→B, 4 = B→A. Régime du passage : V (ΔT > 0), H (ΔT = 0).

| passage | M = p_r → p_{r+1} | écart | états | classe | ON : ΔT, J | OFF β=0,4 : régime, ΔT, J |
|---|---|---|---|---|---|---|
| 1→2 | 3 → 5 | 2 | -→A | 2 | V, 6.887, 3.518 | H, 0.000, 0.000 |
| 2→3 | 5 → 7 | 2 | A→B | 2 | V, 3.989, 1.342 | V, 10.876, 3.660 |
| 3→4 | 7 → 11 | 4 | B→A | 4 | V, 5.414, 2.447 | H, 0.000, 0.000 |
| 4→5 | 11 → 13 | 2 | A→B | 2 | V, 2.510, 0.419 | V, 7.924, 1.324 |
| 5→6 | 13 → 17 | 4 | B→A | 4 | V, 4.651, 1.248 | H, 0.000, 0.000 |
| 6→7 | 17 → 19 | 2 | A→B | 2 | V, 3.333, 0.371 | V, 7.984, 0.888 |
| 7→8 | 19 → 23 | 4 | B→A | 4 | V, 2.408, 0.460 | H, 0.000, 0.000 |
| 8→9 | 23 → 29 | 6 | A→A | 0 | V, 4.678, 1.084 | V, 7.086, 1.643 |
| 9→10 | 29 → 31 | 2 | A→B | 2 | V, 1.769, 0.118 | H, 0.000, 0.000 |
| 10→11 | 31 → 37 | 6 | B→B | 0 | V, 3.196, 0.566 | V, 4.965, 0.878 |
| 11→12 | 37 → 41 | 4 | B→A | 4 | V, 3.476, 0.357 | H, 0.000, 0.000 |
| 12→13 | 41 → 43 | 2 | A→B | 2 | V, 2.901, 0.138 | V, 6.377, 0.304 |
| 13→14 | 43 → 47 | 4 | B→A | 4 | V, 1.485, 0.132 | H, 0.000, 0.000 |
| 14→15 | 47 → 53 | 6 | A→A | 0 | V, 4.281, 0.514 | V, 5.766, 0.693 |
| 15→16 | 53 → 59 | 6 | A→A | 0 | V, 1.967, 0.211 | H, 0.000, 0.000 |
| 16→17 | 59 → 61 | 2 | A→B | 2 | V, 2.467, 0.082 | V, 4.434, 0.148 |
| 17→18 | 61 → 67 | 6 | B→B | 0 | V, 2.521, 0.236 | H, 0.000, 0.000 |
| 18→19 | 67 → 71 | 4 | B→A | 4 | V, 3.638, 0.211 | V, 6.158, 0.357 |
| 19→20 | 71 → 73 | 2 | A→B | 2 | V, 1.440, 0.040 | H, 0.000, 0.000 |
| 20→21 | 73 → 79 | 6 | B→B | 0 | V, 2.193, 0.173 | V, 3.633, 0.287 |
| 21→22 | 79 → 83 | 4 | B→A | 4 | V, 3.573, 0.176 | H, 0.000, 0.000 |
| 22→23 | 83 → 89 | 6 | A→A | 0 | V, 1.825, 0.127 | V, 5.398, 0.377 |
| 23→24 | 89 → 97 | 8 | A→B | 2 | V, 2.690, 0.232 | H, 0.000, 0.000 |
| 24→25 | 97 → 101 | 4 | B→A | 4 | V, 1.384, 0.056 | V, 4.074, 0.165 |
| 25→26 | 101 → 103 | 2 | A→B | 2 | V, 3.683, 0.072 | H, 0.000, 0.000 |
| 26→27 | 103 → 107 | 4 | B→A | 4 | V, 2.159, 0.082 | V, 5.842, 0.223 |
| 27→28 | 107 → 109 | 2 | A→B | 2 | V, 1.219, 0.023 | H, 0.000, 0.000 |
| 28→29 | 109 → 113 | 4 | B→A | 4 | V, 2.961, 0.107 | V, 4.180, 0.151 |
| 29→30 | 113 → 127 | 14 | A→B | 2 | V, 2.487, 0.290 | H, 0.000, 0.000 |
| 30→31 | 127 → 131 | 4 | B→A | 4 | V, 2.408, 0.075 | V, 4.894, 0.152 |
| 31→32 | 131 → 137 | 6 | A→A | 0 | V, 1.721, 0.077 | H, 0.000, 0.000 |
| 32→33 | 137 → 139 | 2 | A→B | 2 | V, 1.722, 0.025 | V, 3.443, 0.050 |
| 33→34 | 139 → 149 | 10 | B→A | 4 | V, 3.861, 0.268 | H, 0.000, 0.000 |
| 34→35 | 149 → 151 | 2 | A→B | 2 | V, 0.845, 0.011 | V, 4.706, 0.063 |
| 35→36 | 151 → 157 | 6 | B→B | 0 | V, 2.446, 0.095 | H, 0.000, 0.000 |
| 36→37 | 157 → 163 | 6 | B→B | 0 | V, 1.906, 0.072 | V, 4.352, 0.163 |
| 37→38 | 163 → 167 | 4 | B→A | 4 | V, 2.564, 0.062 | H, 0.000, 0.000 |
| 38→39 | 167 → 173 | 6 | A→A | 0 | V, 2.579, 0.091 | V, 5.143, 0.182 |
| 39→40 | 173 → 179 | 6 | A→A | 0 | V, 1.577, 0.054 | H, 0.000, 0.000 |
| 40→41 | 179 → 181 | 2 | A→B | 2 | V, 1.310, 0.015 | V, 2.887, 0.032 |

- Séquence des classes : identique ON/OFF sur les 299 passages : True.
- Alternance stricte des transitions non nulles (après 3) : ON True (193 transitions), OFF True.
- Classes portées par les passages H du monde OFF (intérieurs aux paires) : {0: 52, 2: 59, 4: 38} ; par ses passages V : {0: 53, 2: 38, 4: 58} ; ON (tous V) : {0: 105, 2: 97, 4: 96}. Le déséquilibre 2/4 entre H et V suit la parité du rang (l'alternance le fixe) ; les passages ON de mêmes rangs portent exactement les mêmes classes.
- Plancher à deux pas p_{n+2} − p_n ≥ 6 (n ≥ 2) : min = 6 ; tient à l'identique dans les deux mondes (fonction du rang).

## C. Entrée du premier partagé M dans la Tour d'arrivée

Π_l(M) = (T_l log M − φ_l)/π. Écart à la position de ligne D/π = (arctan 2T_l − φ_l)/π.

| passage | monde | nombre | ΔT | J | |D/π| max | position dans la cellule (médiane) |
|---|---|---|---|---|---|---|
| V | ON | 299 | 0.418…6.887 | 0.0008…3.5182 | 0.00e+00 | 0.474 |
| V | OFF β=0,4 | 149 | 1.903…10.876 | 0.0035…3.6595 | 1.27e-03 | 0.450 |
| H | OFF β=0,4 | 150 | 0.000…0.000 | 0.0000…0.0000 | 2.25e-03 | 0.484 |
| V | OFF β=0,2 | 149 | 1.903…10.876 | 0.0035…3.6595 | 3.82e-03 | 0.450 |
| H | OFF β=0,2 | 150 | 0.000…0.000 | 0.0000…0.0000 | 6.74e-03 | 0.471 |

La position de M dans la cellule d'arrivée ne distingue pas les mondes : l'écart radial D/π est inférieur à 1/(πT) partout, sous la largeur d'une cellule ; seuls ΔT et J sont nuls sur les passages H.

## D. Ce qui sépare : poids du terme et comptage

- Amplitude du terme au premier pointé, p_min^β / p_min^{1/2} (β = 0,4 / 0,6) : min 0.468, max 2.138 ; égale à 1 sur 0/300. Le poids de la paire en p est p^{β} + p^{1−β} > 2·p^{1/2} (lu sur le poids, pas sur le pointage).
- Fonction réelle de ζ : Z(t) change de signe en T_{2i−1} puis en T_{2i} (avant, entre, après) sur 150/150 paires (dernière paire : côté droit non testé). Le monde OFF met 2 membres en T_{2i−1} et aucun en T_{2i} : N_OFF(T) − N_ζ(T) = +1 sur [T_{2i−1}, T_{2i}) pour chaque paire, 0 ailleurs.

## E. Conclusions

1. **Les premiers pointés par la grammaire sont les mêmes, rang par rang** (Occ et p_min : 300/300). Le premier pointé par le contact C⁺ diffère sur 42 rangs, tous pairs, et il est à 300/300 celui de la Tour de ligne à la même hauteur : la différence vient de la hauteur (cellule plus large plus bas), jamais de β.
2. **La transition modulo 6 et l'alternance sont les mêmes** : même suite de classes, même alternance stricte des transitions non nulles, même plancher à deux pas. Les passages horizontaux intérieurs aux paires portent les classes 0, 2 et 4 comme les autres. Rien dans la grammaire entre deux zéros ne distingue un passage H d'un passage V.
3. **Ce qui change est la hauteur à laquelle un premier est pointé**, pas le premier : aux rangs pairs, p_{2i} est pointé à T_{2i−1} au lieu de T_{2i}, dans une cellule d'indice inférieur exactement de la part de hauteur. Dans la paire, les deux Tours pointent leurs deux premiers consécutifs depuis une seule hauteur (ΔT = 0, J = 0) : le pas grammatical n'est payé par aucune avancée de hauteur.
4. **La position d'entrée du premier partagé ne sépare pas** : l'écart radial reste sous 1/(πT), la position dans la cellule a la même distribution. Confirme E146 (H2) et `entry_position_window`.
5. **Ce qui sépare est extérieur au pointage** : l'amplitude p^β (poids) et le comptage. La fonction réelle de ζ change de signe aux 300 hauteurs, le monde OFF place deux membres sur 150 hauteurs et aucun sur les 150 autres : le comptage, qui vient de Λ par l'argument, voit la différence ; les premiers pointés, l'état modulo 6 et l'alternance ne la voient pas.
6. **Pour la flèche** : l'expérience ferme la piste « grammaire / premiers pointés / mod 6 → position d'entrée ». Ce qui reste est l'énoncé sur le comptage ou le poids, collectif.

Durée : 3.3 s.
