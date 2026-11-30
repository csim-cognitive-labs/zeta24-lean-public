# LEAN_CONTRACT_AUDIT — type de signal de chaque théorème cité par E345/E346 (2026-10-20)

| Théorème | Fichier | Objet (type de signal) | Énoncé exact (portée) |
|---|---|---|---|
| `countingGapTerm_radial_hasDerivAt` | `Terminal/LocalPrimeGapSynchronization.lean` | C (contribution exacte `∫_a^b e^{ρt}/t`) | `∂_β countingGapTerm = gapTerm` ; toute `β`, bornes `> 0` |
| `zeroLocalContribution_eq_real_integral` | idem | C | forme réelle `−2∫ t^{β−1}cos(T log t)/log t` ; identité de transport enveloppe × mode |
| `contact_vs_densitySignChange` | idem | B' contre C | extrema de `S` décalés des contacts de `−arctan(β/T)/T` |
| `abs_log_radialFactor_le` | `Terminal/ContactSensitivity.lean` | B' (contacts) | `|log λ| ≤ |β − 1/2|/T²` ; toute `β` |
| `windingNested_of_onLine` | `Terminal/EngagedNoTranslation.lean` | B' | emboîtement `k ≥ 1` entre deux Tours ON (hypothèses ON) |
| `towerRoomAtInfinity` | `Terminal/TowerTwoSidedRoom.lean` | B' | emboîtement à partir d'un indice, toute position radiale |
| `low_arrival_freezes_cascade` | `Terminal/CascadeContinuation.lean` | B' (décalages d'entrelacement) | arrivée sous un demi ⟹ pas sortant horizontal, décalages constants |
| `insertTwo_not_reconstruct` | `Terminal/InsertionExclusion.lean` | somme vectorielle de contributions (C abstrait) | insertion de deux membres ⟹ défaut ≠ 0 ; aveugle à `β` |
| `authentic_engaged_cascade_forbids_insertion` | `Terminal/DemonstrationChain.lean:853` | chaîne (énoncé ⟺ RH) | but ouvert `⊢ False` à `:854` ; non modifié |
| `exactSignal_polar`, `ExactZeroSignal`, `UnitCoefficientMode` | `Terminal/ExactSignalArchitecture.lean` | terme exact `e^{ρu}/ρ`, mode `e^{(ρ−1/2)u}` | forme polaire ; le mode unitaire a module `e^{(β−1/2)u}`, constant SEULEMENT en ligne : ce n'est pas `Q` |

## Types créés (`Terminal/StableTowerSignals.lean`, 13 théorèmes, axiomes standard, importé par `RHV6Fresh.lean`)
- `NormalizedZeroMode` (β, T) : `eval u = exp(i(T u − arctan(T/β)))` — module 1 pour TOUTE `β` (`normalizedMode_norm`), dérivée de phase `T` (`normalizedMode_phase_hasDerivAt`), demi-tour (`normalizedMode_half_turn`), `re`/`im`.
- `ContactTower` (z) : `contact k = contactMinusAt z k`, `pitch = π/T` ; `contactTower_pitch` (réutilise `contact_log_step`), `contactTower_pitch_is_half_turn`.
- Conversions : `exact_eq_envelope_mul_normalized`, `exact_norm_eq_envelope`, `zeroTerm_eq_envelope_mul_normalized`, `normalizedMode_phase_at_contact`, `normalizedMode_im_at_contact`, `normalizedMode_re_at_contact`, `normalizedMode_radial_shift_is_constant_phase`, `mirror_modes_same_frequency`, `density_phase_ne_mode_phase`.
- Non créé : type pour `−2 Re Ei(ρ log x)` (`Ei` absent de Mathlib) ; `ExactZeroSignal` existait déjà (pas de doublon).

## Prémisses
Aucune prémisse ajoutée, aucune `def P…`, aucun `sorry`, chaîne terminale non modifiée (but `:854` inchangé, déplacé d'aucune ligne : le nouveau module n'est pas importé par `DemonstrationChain.lean`). Toutes les identités valent pour toute position radiale : aucune ne fixe `β`, aucune n'est une prémisse RH déguisée.
