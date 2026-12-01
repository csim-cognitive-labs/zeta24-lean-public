# E210 — Structure logique d'un premier événement de défaut

Script : `../e210_first_regime_change.py` (≈ 40 s ; mpmath ; grille de Hardy d'E208). Résultats : `e210_output.md` (5 PASS, 0 FAIL),
`e210_consequences.csv` (douze conséquences, chacune avec son théorème Lean ou la mention NON DÉMONTRÉE), `e210_rectangles_droite.csv`
(40 enroulements), `e210_metrics.json`. Aucun zéro OFF synthétique : raisonnement par contradiction depuis `D(T) = 0` sous un premier
niveau `T*` et `ΔD(T*) > 0`.

## Conséquences rigoureuses (Lean, axiomes standard)

| Code | Conséquence | Théorème | Statut |
|---|---|---|---|
| C1 | paire miroir OFF à `T*` : bas et haut, distincts, même hauteur, même multiplicité | `first_off_level_has_mirror_pair` | démontré |
| C2 | saut OFF pair : `ΔD(T*) = 2·fibre_BASSE(T*) ≥ 2` | `offLine_fiber_contribution_even`, `zeroCountDeficit_eq` | démontré |
| C3 | `fibre(T*) = fibre_ON + 2·fibre_BASSE` | `fiberCount_eq_on_add_low_add_high` | démontré |
| C4 | `ΔN = fibre(T*) ≥ 2` au passage consécutif qui atteint `T*` | `passage_count_step_eq_fiber`, `two_le_fiberCount_of_low` | démontré |
| C5 | `ΔN₀ = fibre_ON(T*) = m_ζ(1/2 + iT*)` : lecture ponctuelle, pas un changement de signe | `passage_onCount_step_eq_fiber`, `onFiberCount_eq` | démontré |
| C6 | variation d'argument sur `[−1, 2] × [T_e, T_l]` = fibre entière, aveugle au côté ; `S(T)` non bornée dans le dépôt | `completedEntire_argument_principle`, `box_order_sum` | démontré (aveugle) |
| C7 | ON double et paire OFF donnent le même pas `ΔN = 2` ; seule `ΔD` les sépare | `onLine_double_breaks_count_step`, `count_step_iff_on_unique_simple` | démontré |
| C8 | dernier ON antérieur = départ du passage : monte, miroir annulé, historique ON, `D = 0` sous `T*` | `first_regime_break_profile` | démontré |
| C9 | passage sortant du bas à hauteur gardée ; `λ > 1` encadré par `(1/2 − β)/(T² + 1/4)` et `(1/2 − β)/T²` | `exists_fiberSuccessor`, `radialFactor_gt_one_iff`, `arrival_contact_geometry` | démontré |
| C10 | une loi indépendante du comptage ou de la structure analytique interdit la première apparition | — | **NON DÉMONTRÉE** |
| C11 | `ΔD(T_e, T*) = 0 ⟺` aucun membre hors ligne dans `]T_e, T*]` | `counting_increment_eq_iff_noOffInInterval` | caractérisation |
| C12 | `ΔD = 0` sur tout passage d'historique ON ⟺ RH | `lineDefect_invariant_iff_riemannHypothesis` | équivalence |

## Figure A — argument `S(T)` et premier défaut hypothétique

![argument et premier défaut](e210_figA_argument_premier_defaut.png)

Un premier défaut en `T* = 51,37` (milieu de `T₁₀` et `T₁₁`, jamais un vrai zéro) est un saut `+2` de `N` sans changement de signe de
`Z` : `S` sauterait de `+2`, maximum hypothétique 3,09 contre 1,14 observé. C'est incompatible avec les observations, et exclu par
aucune borne démontrée : le dépôt ne borne pas `S`, et `S` est non bornée (Selberg). La méthode de Turing compte `N` ; elle accepterait
le saut.

## Figure B — rectangles de droite et parité des fibres

![rectangles et parité](e210_figB_rectangles_parite.png)

- Gauche : enroulement de ζ sur `[σ', 2] × ]T_e, T_l]` pour `σ' = 0,75 ; 0,6 ; 0,55 ; 0,51`, passages vers les rangs 2–11 : 0 sur 40
  rectangles (`|w| < 1e−4`). Lecture : `lineDefect_zero_of_right_boxes` — des rectangles de droite d'enroulement nul pour `σ' → 1/2⁺`
  donnent `ΔD = 0` ; leur valeur certifiée à toute hauteur EST l'absence de membre haut : c'est l'obligation, pas une dérivation.
  Le rectangle entier `[−1, 2] × ]T₁, T₂]` enroule 1 (la fibre de `T₂`) ; il enroulerait 2 pour une paire : aveugle au côté.
- Droite : compositions possibles d'une fibre et leurs pas (`ΔN`, `ΔN₀`, `ΔD`) : `ΔD` toujours pair ; `ΔN` ne sépare pas « ON double »
  de « paire OFF ».

## Conclusion

Aucune contradiction ne résulte des hypothèses connues : C1–C9 sont vraies pour la paire hypothétique ; C10 n'est portée par aucun
théorème. La propriété manquante est une loi qui lit `N₀` (la ligne) et non `N` (le rectangle) : exactement `ΔD = 0`
(`CountingExtension`), équivalente à RH une fois quantifiée.
