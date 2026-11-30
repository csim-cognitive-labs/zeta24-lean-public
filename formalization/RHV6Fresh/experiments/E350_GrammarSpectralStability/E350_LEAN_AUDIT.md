# E350 — Audit Lean : théorèmes réutilisés, nouveaux théorèmes compilés, hypothèses, objectifs ouverts

## Modules audités (signatures vérifiées dans la source avant usage)

| module | objets réutilisés | portée exacte |
|---|---|---|
| `Terminal/LocalPrimeGapSynchronization.lean` | `countingDensity`, `countingGapTerm`, `localSynchronization`, `localResidual_eq_tail`, `radial_inversion_two_points` | synchronisation par écart pour tous les vrais zéros, toute position radiale ; identification, pas exclusion |
| `Terminal/StableTowerSignals.lean` | `NormalizedZeroMode`, `exact_eq_envelope_mul_normalized`, `normalizedMode_half_turn` | conversions mode / Tour / signal exact, toute β |
| `Terminal/SpectralUniqueness.lean` | `cpow_series_fibre_sum_zero`, `recovers_member`, `no_intruder` | unicité spectrale : fixe la famille, pas sa position |
| `Terminal/ContactSensitivity.lean` | `contactOffset`, `abs_log_radialFactor_le`, `offset_reading_blind` | |log λ| ≤ |β − 1/2|/T² : les contacts voient β à 10⁻⁴ (B5) |
| `Terminal/EngagedNoTranslation.lean` | `grid_translation_readings`, `no_translation_iff_next_winds` | caractérisations de λ = 1 |
| `Terminal/CascadeContinuation.lean` | `low_arrival_freezes_cascade`, `cascade_continuation_iff` | gel du pas sortant ; équivalence avec le but |
| `Terminal/DemonstrationChain.lean` | `authentic_engaged_cascade_forbids_insertion` (ouvert, `:854`) | contexte `hFrozen`, `hImposedBreak`, `hImposedNext`, `hGapSync` ; but `False` |
| `Terminal/CountingFieldArchitecture.lean` | `halfTurnsOnGap`, `countingDensity_eq_weightedMode` | fréquence locale, familles de contacts |
| `Terminal/GrammarWordLoad.lean`, `Grammar/Mod6Rigidity.lean`, `Terminal/TransitionRigidity.lean`, `Terminal/WindowProgression.lean` | `ab_ba_channel_lock`, `GoodMod6`, `state6`, `gapClass6_*`, `transitionOf_cls`, planchers | grammaire mod 6, verrou de canal, planchers de fenêtre |
| `Terminal/RemainderExponent.lean` | `smoothedRemainder_linear_growth` | exposant 1 depuis Λ ≥ 0 |

## Nouveau module : `Terminal/SpectralWindowProjection.lean` (importé par `RHV6Fresh.lean`)

21 théorèmes, 4 objets (`windowProjection`, `normalizedSignal`, `isolatedMode`, `StableProjection`), axiomes standard
(`propext`, `Classical.choice`, `Quot.sound`) vérifiés par `#print axioms` sur les neuf théorèmes porteurs.

| étape | théorème | énoncé | statut |
|---|---|---|---|
| D1 | `isolatedMode_projection` | P_T(mode) = A ∫ e^{(β−1/2)u} | identité |
| D2 | `isolatedMode_projection_translate`, `isolatedMode_projection_ratio`, `isolatedMode_radial_inversion` | P(U+H) = e^{(β−1/2)H} P(U) ; β = 1/2 + (1/H) log ratio | identité (toute β) |
| D3 | `windowProjection_finset_sum`, `windowProjection_target_add_complement` | linéarité, cible + complément | identité (ne borne rien) |
| D4 | `log_ratio_perturbation`, `radial_estimator_perturbation_bound` | |β̂ − β| ≤ (1/H) log((1+ε)/(1−ε)) sous erreur relative ε < 1 | théorème à hypothèse quantitative explicite |
| D5 | `window_gap_sum`, `window_return_iff_gap_sum_mod6`, `complete_window_criteria_agree`, `state6_eq_iff_mod6` | les trois critères de fenêtre complète coïncident | théorème (grammaire) |
| D6 | `windowProjection_norm_le`, `normalizedSignal_envelope`, `normalizedSignal_projection_le_exponent_one` | ‖P_T(U, L)‖ ≤ C e^{(U+L)/2} L | théorème, exposant 1 (seule inégalité indépendante) |
| D6 bis | `neighbour_mode_projection`, `integral_exp_mul_I`, `beat_window_interference_vanishes` | interférence d'un mode voisin plat nulle si (T'−T)L ∈ 2πℤ | identité analytique de fenêtre |
| D7 | `stableProjection_iff_onLine` | projection stable ⟺ β = 1/2 | CARACTÉRISATION du but (⟺ RH quantifiée) |

## Hypothèses explicites et objectifs ouverts

* D4 suppose ε ; aucun théorème ne fournit ε < 1 pour le signal des premiers : la borne du complément disponible est d'exposant 1.
* D7 n'est pas un transport entre passages canoniques : c'est le but réécrit. Aucun théorème de transport de stabilité
  indépendant n'a été trouvé (axe B : aucun candidat ne survit).
* But terminal inchangé : `authentic_engaged_cascade_forbids_insertion` (`DemonstrationChain.lean:854`, `⊢ False`). Aucune
  implication indépendante contredisant `hFrozen` n'est fournie ; le gel du pas sortant est compatible avec toutes les
  identités de ce module (vraies pour toute position radiale). La contradiction manquante n'est rebaptisée en aucune hypothèse.
* `lake build RHV6Fresh` : une erreur (`:854`), 0 sorry, 0 admit ; les 21 théorèmes du module sont clos.
