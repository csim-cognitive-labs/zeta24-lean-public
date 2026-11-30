# E231–E238 — fermetures par fenêtres finies, battements, grammaire des écarts et non-compensation (2026-10-13)

Question de la mission : une première rupture OFF (paire miroir `1/2 ± d + iT` à la hauteur d'arrivée, historique ON) viole-t-elle
une propriété INDÉPENDANTE de la reconstruction arithmétique ? Les candidates sont lues sur des fenêtres finies : deux écarts
exacts, contacts, battements, charge radiale, complément authentique. Huit routes et une route transversale ont été tentées. Toutes
ont été conduites jusqu'à un théorème compilé, un contre-modèle explicite ou un but résiduel du compilateur.

## 1. Fenêtre réelle (Partie II)

Table des théorèmes disponibles, utilisés dans la fenêtre :

| Théorème | Objet | Hypothèses | Conclusion | Utilisable dans la fenêtre ? |
|---|---|---|---|---|
| `RegimeCell` (structure) | cellule `a → e → l → b` | quatre membres consécutifs, `T_a < T_e = T_l < T_b` | — | oui comme OBJET ; son existence depuis une arrivée basse n'est pas compilée |
| `RegimeCell.rank_span`, `heights_three_for_four` | comptage | une cellule | trois rangs, trois hauteurs | oui |
| `log_charge_eq`, `abs_log_charge_le` (`RegimeWindow`) | charge | une cellule | `log charge = d·(log(M₂/M₁) − log(M₃/M₂))` | oui |
| `fibre_charge_eq_one_iff` (`RaccordDetector`) | charge | trois premiers distincts | `charge = 1 ⟺ d = 0` | oui |
| `fibre_transport_product_off` | trois transports | cellule hors ligne | produit = produit en ligne × charge | oui |
| `mirrorPairTerm_even`, `mirrorPairTerm_first_order_blind` | paire dans la formule explicite | — | paire en `d`, dérivée nulle en 0 | oui |
| `signatureGap_eq_integral`, `signatureGap_ne_zero`, `gap_signature_constraint_vacuous` (`GlobalGapSignature`) | signature sur un écart | `Re s > 0` | `∫ t^{s−1}`, jamais nulle, aucune contrainte | oui |
| `harmonicMode_ode`, `harmonicEnergy_flat_iff_radialFactor` (`HarmonicRestoringLaw`) | mode | — | équation, caractérisation | oui (caractérisation) |
| `tail_window_increment_bound` (`StageCell`) | queue lissée sur fenêtre | `1 < a`, `1 < b` | `‖ΔQ_H‖ ≤ budget(H)(a + b)` | oui (seule borne du complément) |
| `towerRaccord_reverses_of_sameHeight`, `raccord_norm_equalities_false_of_vertical` | raccords | même hauteur / passage qui monte | renversement / égalités d'E116 fausses | oui |
| `passage_count_step_eq_fiber`, `two_le_fiberCount_of_low` | comptage | passage, arrivée basse | `N(T_l) = N(T_e) + fibre`, fibre `≥ 2` | oui |
| `HorizontalExclusion.lean` | exclusions horizontales | — | — | lu ; aucune exclusion de la paire sans hypothèse ⟺ RH |

Les deux membres extérieurs ne sont pas ON par hypothèse : seul le départ l'est (`hOn`). Le membre `b` est quelconque, et la
consécutivité `l → l*` n'est pas dérivée. Toutes les identités de la fenêtre sont donc énoncées sur les paramètres
`(d, T, p, q, r)`.

## 2. Identités formalisées (Partie III) : `Terminal/TwoGapWindow.lean`

Module FERMÉ et importé : 15 théorèmes, 3 objets (`gapPairSignal`, `gapPairDeformation`, `twoGapDet`), axiomes standard.

- **A. Charge.**
  - `windowChargeLog_ne_zero` : `log(q²/(pr)) ≠ 0` pour trois premiers distincts. `q² = pr` est impossible par factorisation
    unique.
  - `windowCharge_log_eq_zero_iff` : `d·L = 0 ⟺ d = 0`.
- **B. Contribution additive de la paire.**
  - `pair_integrand_re` : `−2Re(x^{ρ₊−1} + x^{ρ₋−1}) = −4x^{−1/2}cos(T log x)cosh(d log x)`.
  - `gapPairDeformation_eq_sub` : `D_d = G_d − G_0`.
  - `gapPairDeformation_even`, `gapPairDeformation_zero`.
  - Signe opposé à `cos(T log x)` sur tout segment où ce cosinus garde son signe : `gapPairDeformation_nonpos_of_cos_nonneg`,
    `gapPairDeformation_nonneg_of_cos_nonpos`, et la version stricte `gapPairDeformation_neg_of_cos_pos` (`d ≠ 0`, `1 ≤ a < b`).
  - Le témoin `d = 0` est une comparaison analytique, jamais deux zéros de ζ.
- **C. Deux contraintes exactes.** `c₁ = 1 − ∫_p^q dt/log t` et `c₂ = 1 − ∫_q^r dt/log t` dans le canal de comptage (convention
  `π₀`). Dans le canal de Chebyshev, les sommes exactes de `Λ` comprennent les puissances (E231). Les deux canaux sont tenus
  séparés.
- **D. Battements.**
  - `mirror_beat_modulus` : `‖x^ρ‖‖x^{1−ρ̄}‖ = x`, donc l'exposant du battement miroir vaut 1 pour toute `d`.
  - `pair_modulus_sum` : `2√x cosh(d log x)`.
  - Les six termes croisés sont calculés (E233).
- **Déterminant.** `twoGapDet_self`, `twoGapDet_swap` et `twoGap_reading_swap_blind` : la lecture de la formule explicite est
  invariante par l'échange des deux membres, le déterminant change de signe.
- **Gram.** `weighted_gram_nonneg`.

## 3. Les huit fermetures

| Route | Démontré | Mesuré | Contre-modèle | But résiduel (sonde) | Verdict |
|---|---|---|---|---|---|
| E231 signe aux contacts | signe de `D_d` par segment, parité, `D = G_d − G_0` | 53 712/53 712 segments ; même signe que le reste requis sur 0,586 ; ordre `d²` | CM1 compensation libre | `:399` | REFUTED |
| E232 charge, deux écarts | `L ≠ 0`, charge nulle ⟺ `d = 0` | 148 931 triplets, `q² ≠ pr` ; `L ≈ (c₂ − c₁)log q/q` (corr. 0,99995) | CM2 mêmes données pour toute `d` | `d·log(9/10) = 0` (⟺ but) | REFUTED (1ʳᵉ flèche fausse) |
| E233 six battements | exposant miroir 1, `2√x cosh` | décomposition à 1e−13, `E(d) = E(−d)`, ordre `d²`, rang 6 | CM3 | `:399` | DIAGNOSTIC |
| E234 non-compensation | `C_auth` = borne démontrée de la queue | rapport ≤ 0,12 (médiane 1e−4) sur 224 cas | CM4 queue `Q'` admissible | `:399` | REFUTED |
| E235 déterminant | nul en 0, impair, lecture aveugle au signe | non nul 240/240 ; ordre 1 ; rang 2 (2, 3, 4 écarts) | CM5 observation de rang 1 | `:399` | DIAGNOSTIC |
| E236 raccords | (repris) renversement, E116 faux, produit = charge | chaîne ON `τ < 1` 299/299 ; signe et monotonie ≈ 1/2 | CM6 | `:399` | CIRCULAR |
| E237 première rupture | unicité des exposants (repris) | fenêtre `U = 2` : résidu 1e−6 à `T₁₀₀` (poids libres, coefficients 6e6) ; hors fenêtre ≥ 1 | CM7 | `:399` | REFUTED (fenêtre) / CIRCULAR (global) |
| E238 comptage | — | `|J − J_N| ≤ 0,25` ; déformation détectable à `T₁` (jusqu'à 20,8), non à `T₁₀₀₀` (≤ 0,22) | CM8 | `:399` | DIAGNOSTIC |
| IV produit eulérien | Gram `≥ 0` pour poids `≥ 0` | `W_δ` PSD ; matrice exacte non PSD à `σ = 0,75` (−12,8) et `0,55` (−30,1) | CM9 | `:399` | REFUTED |

Commentaires par route :
- **E231.** Le signe de la déformation est fixé par la PHASE, c'est-à-dire par la hauteur, segment par segment. Aucune donnée de
  l'écart ne lui oppose un signe. Le complément libre restitue chaque écart.
- **E232.** La grammaire fixe `L` exactement, et `L ≠ 0` est démontré. Les deux corrections lisent `L`, mais aucune ne contient
  `d`. L'implication « grammaire ⟹ `d·L = 0` » est donc fausse ; la seconde flèche, `d·L = 0 ⟹ d = 0`, est démontrée.
- **E233.** Toute dépendance de l'énergie en `d` est paire et passe par `cosh`. Le cas « paire + complément authentique » n'est
  PAS vérifié : aucune borne rigoureuse du complément n'existe dans le canal brut.
- **E234.** L'ensemble admissible construit depuis les seules bornes démontrées (exposant 1) contient le complément requis par
  toute paire testée, avec un facteur ≥ 8.
- **E235.** Le déterminant identifie `d` par les colonnes, mais la formule explicite ne voit que la somme des colonnes. Identifier
  `d` n'est pas l'exclure.
- **E236.** Le renversement du raccord central EST la caractérisation du passage de même hauteur ; l'interdire partout ⟺ RH.
  Aucune conséquence plus faible ne sépare la paire d'un double en ligne.
- **E237.** Le modèle linéaire à poids libres surestime la liberté de compensation. Globalement, l'unicité des exposants fait de la
  paire un terme du reste ; l'interdire exige une borne de croissance du reste d'exposant `< 1/2 + d`.
- **E238.** La détection ne se fait que contre une troncature non certifiée. La formule explicite de `J` n'est pas compilée.
- **Route IV.** La positivité eulérienne ne lit pas `β` et ne se transporte pas dans la bande.

## 4. Verdict

```
E231_SIGN_CLOSURE = REFUTED (signe démontré, fixé par la phase ; compensation libre CM1)
E232_CHARGE_CLOSURE = REFUTED (L ≠ 0 démontré ; grammaire ⟹ d·L = 0 faux, CM2 ; d·L = 0 ⟹ d = 0 démontré)
E233_BEATS_CLOSURE = DIAGNOSTIC (identités ; dépendance en d paire ; complément authentique non borné)
E234_NONCOMPENSATION = REFUTED (C_auth démontré contient le complément, CM4)
E235_DETERMINANT = DIAGNOSTIC (identification ≠ exclusion ; observation de rang 1, CM5)
E236_RACCORD = CIRCULAR (renversement central = caractérisation, ⟺ RH sur tous les passages)
E237_FIRST_OFF = REFUTED sur fenêtre finie (CM7) ; CIRCULAR globalement (borne de croissance du reste)
E238_COUNTING = DIAGNOSTIC (détection relative à une troncature non certifiée)
EULER_PRODUCT_ROUTE = REFUTED (positivité vraie pour W_δ ; non transportée dans la bande)
NEW_INDEPENDENT_INVARIANT = aucun
COUNTERMODELS = CM1–CM9 (experiments/e231_e238_countermodels.md) + contre-modèles E224–E230 repris
FIRST_UNPROVED_ARROW = borne, indépendante des zéros, du complément collectif (queue au-dessus de T_e, ou reste lissé) d'exposant
                       < 1/2 + d : bande sans zéro au-dessus de T_e, de nature RH
GOAL_399_CLOSED = FALSE
RADIAL_CONSERVATION_PROVED = FALSE
SORRY = 0 ; ADMIT = 0 ; AXIOMS = propext, Classical.choice, Quot.sound
LAKE_BUILD = FAIL (une erreur, :399, signature 643740d74406)
RH_FOUND = FALSE
```

**Obstruction identifiée.** Sur une fenêtre finie, toute quantité calculable se range dans l'une de trois catégories :
1. elle est fixée par les premiers seuls (charge `L`, corrections, grammaire), donc aveugle à `d` ;
2. elle est une fonction de `(d, T)` lue par une identité vraie pour toute `d` (signe par la phase, battements, déterminant,
   transports) ;
3. elle est confrontée au complément, que les seules bornes démontrées (exposant 1) laissent libre.

Une contradiction exigerait un lien entre la catégorie 1 et `d`. La seule forme connue de ce lien passe par la catégorie 3 : une
borne du complément d'exposant `< 1/2 + d`, c'est-à-dire une bande sans zéro.
