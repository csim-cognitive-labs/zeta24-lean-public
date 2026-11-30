# E312 — relecture de l'historique complet des audits sur les énergies (git log --all, pas seulement HEAD)

Question de l'auteur (2026-10-15) : « si tu changes β, la progression de ton signal change totalement et ne peut pas être de même
fréquence qu'un ON qui ne progresse que par la hauteur ; la translation détruit la relation et affaiblit la fréquence ».

| Source (commit) | Énoncé compilé ou mesuré | Effet d'un changement de β sur la fréquence | Statut |
|---|---|---|---|
| VerticalEnergyPush (3d60adf2) | `amplitude_lt_of_height_lt` (à β égal, plus haut ⟹ plus faible) ; `amplitude_inverts_of_radial_lt`, `sameHeight_amplitude_inverts_at_raccords` ; `passage_energy_sign_dichotomy` | β change le signe de l'énergie, rien sur T | compilé ; `verticalEnergyPush_iff_riemannHypothesis` ⟺ RH (retiré à HEAD) |
| GeometricEnergyRaccord (e07756e3) | `pivotCell_amplitude_brackets`, `horizontal_cell_dichotomy_at_raccords` (toute β) | neutre | compilé |
| EnergyIdentity (c69add83) | `log_amplitude_ratio_eq` : log(A_l/A_e) = H − V, H = Δβ·log q | β n'agit que sur H (amplitude) | compilé ; `PVerticalDominatesAtRaccord` non démontré |
| RayEnergy, SuccessionInvariants (87c5ad20) | `ray_energy_growth` : croissance exp(kπβ/T) « T gouverne » ; `energyRatio_const_iff` : R_E constant ⟺ Δβ = 0 ; `energyRatio_unbounded_of_deltaBeta_pos` | T inchangé | compilé, caractérisation |
| MirrorDegeneracy (fdbe4908) | `sameHeight_grid_rigid_translation` ; `sameHeight_pitch_invariant` (« π/T ne voit pas β ») ; `sameRadial_height_changes_pitch` | Δβ = translation sans changer le pas ; seul ΔT change le pas | compilé ; TFAE ⟺ β = 1/2 |
| E116 P7 (51335fe0) | deux buts non résolus ; P7 circulaire | aucune conclusion | sonde retirée |
| E117, E118 (37ec9d1f, 5675394c) | β 0,5 contre 0,6 à T₁ : rapport d'amplitude 1,116 → 1,234, « les deux séries restent en phase », mêmes étages | phase conservée | mesure |
| E120, E121 (5c3328de, 07b03585) | « β ne change jamais la pente, seule T le fait » ; pas géométrique identique quel que soit β ; `energy_balance_two_primes_false` | pas inchangé ; seule l'amplitude change | mesure + compilé |
| E133 (395c2b5d) | σ_E fixé par type de passage ; aucune identité soudant σ_gram et σ_E | rien sur la fréquence | audit |
| E154 RemainderEnergy (06882f17) | `ownCellEnergyDensity_flat_iff` ⟺ β = 1/2 ; « le croisé miroir est de même fréquence » ; « la translation (β = 0,4) ne change pas le rapport » | même fréquence | compilé (caractérisation) + mesure |
| TowerHierarchy E165 (00e13b2c) | `onLine_tower_hierarchy` ; `sameHeight_breaks_hierarchy` (« pas conservé, énergie renversée ») ; mesure d = 0,05…0,4 : « pas : rapport 1 exactement ; vitesse : rapport 1 exactement », énergie > 1 sur 300/300 | β laisse la vitesse inchangée | compilé ⟺ RH + mesure |
| QuadraticVariation (7ad79f1d) | `pair_self_excess_eq` ; `remainder_cross_curvature` (lecture du reste à la fréquence T) ; `cross_term_unconstrained` | paire et double à la même T | compilé ; piste close |
| HarmonicRestoringLaw E224–E230 (12f629ac) | `harmonicEnergy_eq` E = (T²/2)e^{2dt} ; `harmonicEnergy_flat_iff` ⟺ d = 0 ; `mirrorMode_add` 2cosh(dt)e^{iTt} ; « l'énergie DÉTECTE le déplacement radial, elle ne l'interdit pas » | fréquence T pour tout d | compilé, caractérisations |
| HarmonicCurrentTransport E239–E241 (HEAD) | `harmonicCurrent_eq` J = T e^{2dt} ; `currentRatio_const_iff` ; `winding_admissible_current_free` (contre-modèle β < 1/2) ; `two_point_current_transport_iff_radialFactor` = but | T inchangé | compilé |
| RegimeTower, TowerGrid, JointParameterReading (HEAD) | `towerPitch_radial_blind` ; `rigid_translation_of_sameHeight_radial_lt` ; `tower_grid_normal_form` (toute Tour = Tour de ligne translatée) ; `energyRatio_flat_iff` | inchangée | compilé ; « lisent la translation, ne l'interdisent pas » |
| E303 (3280137f) | extrema en T₁ log x = π/2 + kπ « aveugles à β » ; fréquences constantes en log x | inchangée | mesure, Lean hors build |
| Tour 10DA, 10DC (rh_gap_criterion) | `towerRadialObservable_blind_to_height` ; `primeChannelEnergyBounded_iff_critical` (⟺ Re ρ = 1/2) | les observables radiales ne voient pas T | compilé ; c'est le verrou |
| Maîtres, AUDIT_SOLUTION | SEM : « à même hauteur, seulement une translation rigide » ; AUDIT (H1 §61) : « les obligations calculent la translation sans l'interdire » ; AmplitudeStableSync : β_l = β_e est le but, ⟺ RH | inchangée | synthèse |

## Synthèse

1. Aucun résultat compilé ou mesuré de tout l'historique ne montre qu'un changement de β altère T, le pas π/T ou la vitesse de
   rotation ; tous disent l'inverse (`sameHeight_pitch_invariant`, `towerPitch_radial_blind`, E165 « vitesse : rapport 1 exactement »).
2. Aucun ne montre qu'un signal à β ≠ 1/2 ne peut pas occuper la hauteur d'un ON ; `tower_grid_normal_form`,
   `rigid_translation_of_sameHeight_radial_lt`, `winding_admissible_current_free` construisent une telle Tour, admissible, à la même hauteur.
3. Ce qui va dans le sens de l'auteur est compilé mais porte sur l'AMPLITUDE et l'ÉNERGIE : `sameHeight_breaks_hierarchy` (énergie
   renversée), `energyRatio_unbounded_of_deltaBeta_pos`, `harmonicEnergy_flat_iff`.
4. Transformer ces faits en interdiction revient chaque fois à poser RH : `verticalEnergyPush_iff_riemannHypothesis`,
   `raccordHierarchy_iff_riemannHypothesis`, `primeChannelEnergyBounded_iff_critical`, `amplitudeStable_law_iff_riemannHypothesis`.
5. Formules les plus fortes : pour l'auteur, « le passage de même hauteur viole la hiérarchie, énergie renversée » ; contre, « translation
   de phase transmise rigidement à tous les rayons, sans changer le pas π/T » et « l'énergie DÉTECTE le déplacement radial, elle ne l'interdit pas ».
