# E345 — audit des contrats Lean disponibles (avant exécution)

Chaque relation est classée : **identité** (vraie pour toute position radiale, aucune borne), **théorème inconditionnel**,
**théorème conditionnel** (hypothèses explicites), **caractérisation** (équivalente au but ou à RH), **observation** (numérique),
**conjecture** (non compilée). Signatures lues dans `RHV6Fresh/RHV6Fresh/` le 2026-10-20 (HEAD 22ef59f0).

## Bloc « non-correction »

| Nom | Fichier | Signature (résumé) | Classe | Limite d'emploi |
|---|---|---|---|---|
| `insertTwo_not_reconstruct` | `Terminal/InsertionExclusion.lean:99` | `Tendsto (Σ_{j<N} c (j+1)) → R`, `1 ≤ p`, `d₁ + d₂ ≠ 0` ⟹ `¬ Tendsto (Σ insertTwo c p d₁ d₂ (j+1)) → R` | théorème inconditionnel (unicité de la limite) | AVEUGLE à la position radiale : deux contributions ON insérées ont le même défaut ; interdit une insertion dans une famille complète aux autres contributions conservées ; n'exclut PAS un membre OFF de la famille authentique. |
| `intruder_weight_zero` | `Terminal/InsertionExclusion.lean:427` | `Rep : SpectralRepresentation ι`, `¬ IsNontrivialZetaZero ρ`, `Rep.point i = ρ` ⟹ `Rep.weight i = 0` | théorème inconditionnel | Hypothèses de `SpectralRepresentation` (points injectifs, `Re ≤ 1`, localement finie, poids absolument sommables, côté droit = reste lissé des premiers). Fixe la FAMILLE, pas sa position. |
| `authentic_weight_rigid` | `Terminal/InsertionExclusion.lean:441` | `∃ i, Rep.point i = ρ_z ∧ Rep.weight i = −m_z` | théorème inconditionnel | Idem : chaque vrai zéro figure avec sa multiplicité dans toute représentation ; aucun exposant fixé. |
| `replacement_not_reconstruct` | `Terminal/AmplitudeStableSynchronization.lean:177` | `ρ' ≠ ρ`, `Re ≤ 1`, `Im > 0`, `0 < m` ⟹ `∃ x > 1`, la famille où `ρ` est remplacé par `ρ'` ne tend pas vers le reste lissé normalisé | théorème inconditionnel | Porte sur un REMPLACEMENT ; c'est la seule pièce compilée qui couvre la section 9 de la mission ; ne dit rien d'une paire OFF authentique. |
| `no_intruder`, `recovers_member` | `Terminal/SpectralUniqueness.lean:483, 494` | toute représentation du canal retrouve `β`, `T`, `m` de chaque membre, aucun intrus | théorèmes inconditionnels | Identification (unicité spectrale), jamais exclusion. |

## Bloc « contacts »

| Nom | Fichier | Signature (résumé) | Classe | Limite d'emploi |
|---|---|---|---|---|
| `contactMinusAt` | `Tower/Incidences.lean:17` | `(towerMotionOf z).incidence k` ; `C_k = exp((arctan(T/β) + kπ)/T)` | définition | Contacts de PHASE du terme de Tour `x^ρ/ρ` (`Im = 0`), fonction de `(β, T)` seuls. |
| `contact_eq_line_mul_radial`, `radialFactor_eq_one_iff` | `Terminal/DiagonalPassage.lean:70, 111` | `C_k(z) = lineContact T k · λ(z)`, `λ = 1 ⟺ β = 1/2` | identité + caractérisation | `λ` est la translation rigide ; `|log λ| ≤ |β − 1/2|/T²` (`ContactSensitivity`) : lecture aveugle au-dessus de `1/2 − εT²`. |
| `contact_vs_densitySignChange` | `Terminal/LocalPrimeGapSynchronization.lean:240` | `log C_k − log Z_k = −arctan(β/T)/T`, `Z_k = exp((π/2 + kπ)/T)` | identité | Les zéros de la densité (extrema de `S_i`) sont fixés par la hauteur seule ; le contact de phase en est décalé ; VÉRIFIÉE sur 231/231 couples ici. |
| `extremum_contact_offset`, `counting_modulation_eq_raw_derivative` | `Terminal/BackgroundModulation.lean:206, 119` | extrema de la contribution de comptage = zéros de la densité ; dérivée de `pairContribution` | identités | Un contact de phase n'est PAS un changement de signe de `S_i` ni de `d_{i,j}` (mesuré : 139/231). |
| `contact_eq_line_iff_onLine` | `Terminal/GrammaticalRaccordJump.lean:175` | `C_k(z) = C_k^{ligne} ⟺ β = 1/2` | caractérisation du but | Ne jamais l'employer comme sélection. |

## Bloc « limites haute et basse »

| Nom | Fichier | Signature (résumé) | Classe | Limite d'emploi |
|---|---|---|---|---|
| `windingNested_of_onLine` | `Terminal/EngagedNoTranslation.lean:122` | `β_e = β_l = 1/2`, `T_e < T_l` ⟹ `WindingNested e l` (contacts `k ≥ 1` de `l` en deçà de ceux de `e`) | théorème conditionnel (deux zéros ON) | Vérifié 231/231 ici entre Tours ON consécutives. Pour une arrivée basse l'emboîtement vaut aussi dès un indice fini (`towerRoomAtInfinity`) : il ne borne pas `β`. |
| `contact_gt_one` | `Terminal/EngagedNoTranslation.lean:253` | `0 ≤ k ⟹ 1 < C_k` | théorème inconditionnel | Plancher commun, toute position radiale. |
| `towerRoomAtInfinity` | `Terminal/TowerTwoSidedRoom.lean:174` | emboîtement à partir d'un indice pour toute Tour | théorème inconditionnel | Vrai pour toute assignation radiale : ne fixe pas `β`. Ne pas confondre avec les anneaux radiaux ON (`OnRadialRing`, conditionnels à ON). |

## Bloc « succession »

| Nom | Fichier | Signature (résumé) | Classe | Limite d'emploi |
|---|---|---|---|---|
| `passage_height_le` | `Terminal/InterTowerExcess.lean:141` | la hauteur ne recule jamais | inconditionnel (tout passage) | — |
| `passage_entry_radial_le_half` | `Terminal/RaccordDetector.lean:53` | hauteur qui monte strictement ⟹ `β_l ≤ 1/2` | inconditionnel (tout passage qui monte) | Exclut le côté HAUT à l'arrivée seulement, jamais contre le miroir. |
| `engaged_regime_kept` | `Terminal/RegimeTrigger.lean:123` | arrivée ON par un passage qui monte ⟹ le passage suivant monte | conditionnel (arrivée ON) | La condition « ON » est indispensable. |
| `low_arrival_freezes_cascade`, `cascade_step_rises_iff` | `Terminal/CascadeContinuation.lean:62, 32` | arrivée basse ⟹ passage sortant de même hauteur, décalages d'entrelacement gelés ; cascade continue ⟺ le pas monte | conditionnels / caractérisation | Gel démontré au premier changement de régime ; l'implication indépendante manque (but `:854`). |

## Bloc « signaux »

| Objet | Définition | Canal |
|---|---|---|
| `zeroTerm z x = x^ρ/ρ` (`Terminal/ExplicitFormulaLink.lean:67`) | terme BRUT, la Tour | `ψ` brut |
| `pairContribution z x = −2 Re(x^ρ/ρ)` (`Terminal/FirstGainPremise.lean:109`) | contribution brute regroupée avec le conjugué | `ψ` brut |
| `nontrivialZeroResidueTerm x ρ = −m x^ρ/(ρ(ρ+1))` (rhv3_lean `Objects/ZetaNontrivialZeroResidueSeriesP4_5.lean:20`) | terme LISSÉ ; seule représentation `HasSum` démontrée (`smoothedRemainder_eq_tsum_residueTerm`) | `ψ` lissé |
| `countingGapTerm ρ a b = ∫_a^b e^{ρt}/t` (`Terminal/LocalPrimeGapSynchronization.lean:84`) | contribution locale du canal de comptage sur un écart (forme réelle `−2∫ t^{β−1}cos(T log t)/log t`) | `J` |
| `countingJHalf`, `CountingExplicitFormula` (`Terminal/CountingFieldArchitecture.lean:324, 386`) | `J` depuis `Λ` ; formule explicite de `J` NOMMÉE, NON DÉMONTRÉE | `J` |

E345 travaille dans le canal `J` (`S_i = −2 Re Ei(ρ_i log x)`) : l'identité `D_j = Σ_ρ d_{ρ,j}` y est un contrôle NUMÉRIQUE
(complément après 5000 zéros : RMS 0,011, jamais nul), pas un théorème compilé ; aucune normalisation n'est appliquée aux
contributions (abscisses brutes), conformément à la règle de l'auteur.

## Bloc « fermeture » : ce qui n'est fourni par aucun théorème compilé

- Une **loi de raccordement bilatéral** entre contributions voisines : aucun théorème ne relie `d_{i−1,j}`, `d_{i,j}`, `d_{i+1,j}`
  autrement que par l'identité collective (`localSynchronization`, canal lissé ; `collective_jump_at_prime_event`, identité).
  Chaque `d_{i,j}` est une fonction de `(β_i, T_i)` et des deux bornes de l'écart (`gapTerm`, `prime_gap_contributions_determine_point`) :
  la « collaboration » est l'interférence des phases `T_i log x`, pas une relation entre voisins.
- Une **borne indépendante des zéros du complément** sur un écart (E301 : `localHeightResidual_bound`, exposant 1, non discriminante).
- Une **propriété de stabilité du régime** : toutes les formes quantifiées compilées sont ⟺ RH (`meeting_need_law_iff_riemannHypothesis`,
  `amplitudeStable_law_iff_riemannHypothesis`, `no_sameHeight_iff_riemannHypothesis`).
