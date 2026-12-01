# E346 — audit des hypothèses Lean mobilisées (signatures lues dans `RHV6Fresh/RHV6Fresh/`, HEAD 88c85c72)

Complète `../E345_HarmonicCollaborationFiveZeros/lean_contract_audit.md` (réutilisé tel quel) par les contrats propres à E346.

| Section | Nom | Fichier:ligne | Hypothèses exactes | Classe | Ce qu'il donne à E346 |
|---|---|---|---|---|---|
| A | `countingGapTerm_radial_hasDerivAt` | `Terminal/LocalPrimeGapSynchronization.lean:425` | `0 < a`, `0 < b` | théorème inconditionnel | `∂_β countingGapTerm (β + iT) a b = gapTerm`, donc `∂d_ij/∂β = −2 Re Δ(x^ρ/ρ)` (identité vérifiée à 5,8e−9). |
| A | `zeroLocalContribution_radial_derivative` | `:471` | `ρ ≠ 0` | théorème | forme réelle de la dérivée radiale. |
| A, C | `abs_log_radialFactor_le` | `Terminal/ContactSensitivity.lean:145` | `z : TrueZero` | théorème inconditionnel | `|log λ| ≤ |β − 1/2|/T²` : les contacts sont aveugles au-dessus de `1/2 − εT²`. |
| C | `windingNested_of_onLine` | `Terminal/EngagedNoTranslation.lean:122` | `β_e = β_l = 1/2`, `T_e < T_l` | conditionnel (deux ON) | domaine `k ≥ 1` des marges ; vérifié 220/220. |
| C, E | `towerRoomAtInfinity` | `Terminal/TowerTwoSidedRoom.lean:174` | aucune | inconditionnel | emboîtement dès un indice fini pour TOUTE position radiale : satisfait par toutes les cellules admissibles (ne fixe pas `β`). |
| C, E | `parameter_grid_admissible` | `Terminal/ArrivalFiberHypotheses.lean:105` | `0 < T`, `0 < β ≤ 1/2` | théorème | toute `β` basse satisfait fenêtre de phase et contacts. |
| D | `localHeightResidual_bound` | `Terminal/SynchronizationAudit.lean:85` | `H`, `I : PrimeGapInterval` | inconditionnel, canal LISSÉ | `‖résidu_H(I)‖ ≤ budget(H)(p + p')`, exposant 1. |
| D | `tail_bound_any_family` | `:93` | `Re ≤ 1`, poids sommables | inconditionnel | la même borne vaut pour toute famille : non discriminante. |
| D | `CountingExplicitFormula` | `Terminal/CountingFieldArchitecture.lean:386` | — | définition NOMMÉE, non démontrée | aucune représentation compilée du canal `J` : le complément de comptage n'a aucune borne compilée. |
| E | `passage_height_le` | `Terminal/InterTowerExcess.lean:141` | tout passage | inconditionnel | retire les cellules de hauteur plus basse. |
| E | `passage_entry_radial_le_half` | `Terminal/RaccordDetector.lean:53` | hauteur qui monte strictement | inconditionnel | retire le côté haut à l'arrivée seulement (jamais contre le miroir). |
| F | `low_arrival_freezes_cascade`, `cascade_step_rises_iff` | `Terminal/CascadeContinuation.lean:62, 32` | arrivée basse | conditionnel / caractérisation | gel = fait du modèle. |
| F | `insertTwo_not_reconstruct` | `Terminal/InsertionExclusion.lean:99` | `d₁ + d₂ ≠ 0` | inconditionnel, aveugle à `β` | défaut d'insertion ; n'exclut pas un OFF authentique. |
| F | `replacement_not_reconstruct` | `Terminal/AmplitudeStableSynchronization.lean:177` | `ρ' ≠ ρ` | inconditionnel | défaut de remplacement ; idem. |
| G | `amplitudeStable_law_iff_riemannHypothesis`, `no_sameHeight_iff_riemannHypothesis`, `meeting_need_law_iff_riemannHypothesis` | divers | ancre ON | caractérisations | toute forme quantifiée de la cible de G est ⟺ RH. |

Ce qu'aucun théorème compilé ne fournit (inchangé depuis E345) : une loi de raccordement bilatéral entre contributions
voisines ; une borne indépendante des zéros du complément d'exposant `< 1` ; une propriété de stabilité du régime non
équivalente à RH. E346 ne compose rien de nouveau dans la chaîne (`DemonstrationChain.lean` non modifié).
