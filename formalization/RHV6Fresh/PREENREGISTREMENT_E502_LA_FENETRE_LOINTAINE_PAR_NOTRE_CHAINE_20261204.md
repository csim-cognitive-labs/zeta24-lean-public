# Pré-enregistrement E502 : la fenêtre lointaine d'Alpöge par notre chaîne (2026-12-04)

Écrit avant compilation. Suite d'E501, dépôt privé, `main` `4586f226`.
Paquet `formalization/RHClosure`, Lean `v4.35.0`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
Dépendance GRH : `lsernau/grh-lean`, révision `72fead102f663d5c7a407964a13dc0cf9d977207` (Levent Alpöge avec
Claude, Apache 2.0). Les définitions `primeError`, `logDerivMean`, `entireL`, `quadTwist` sont les leurs. La
méthode de la fenêtre (moments de la transformée en `s = 4`, moyenne contre `v^k e^{−3v}` avec `k ≈ t²/9`) est la
leur : `IsPolar.eventually_moment_le` et `IsPolar.exists_window_sub_mul_le`.

## Objet

L'audit d'E501 montre que le plafond dépend de trois maillons externes : le reste exact à deux échelles, (⋆), et
la fenêtre. La fenêtre vient de `isPolar_primeError`, que le critère d'E500 n'utilise plus. E502 redémontre la
fenêtre avec leur méthode, sur notre transformée (E500, `StepAL`), puis réassemble le plafond et l'exclusion.

La fenêtre est conservée telle quelle : pour `t` assez grand et tout `X ∈ [0, e^t]`, il existe `u ∈ [t, t²]`
avec `E(u) − X·E'(u) ≤ e^{−t}` ; appliquée en `t = 10⁶ log x`, elle donne `log x₁ ∈ [t, t²]`.

## Lecture, avant compilation

Soit `E(v) = primeError d M (e^v)`, `Φ(s) = ∫₀^∞ E(v) e^{(1−s)v} dv` pour `Re s > 2`. `Φ` se prolonge
analytiquement au disque fermé de centre `4` et de rayon `3` : ce disque est dans `Re s ≥ 1`, ne contient pas `0`,
et `1` est un point régulier (E500 : `own_phi_analyticAt_one`). Il existe donc `R > 3` tel que `Φ` soit analytique
sur le disque de rayon `R`. Estimation de Cauchy : `|Φ^{(k)}(4)| ≤ k!·B/R^k`. Dérivation sous l'intégrale :
`Φ^{(k)}(4) = ∫ (−v)^k E(v) e^{−3v} dv`. D'où les moments `|∫ v^k e^{−3v} E(v) dv| ≤ k!·B/R^k`.

Fenêtre. Si `E − X·E' > e^{−t}` sur tout `[t, t²]`, alors pour `v > 0`
`F(v) = v^k [e^{−Rv+7t} + e^{−v+2t−t²} + e^{−3v}(E(v) − X·E'(v) − e^{−t})] ≥ 0` (hors de la fenêtre, avec
`|E|, |E'| ≤ t e^v` et `t + tX + 1 ≤ e^{2t}`, `3 < R < 4`). Son intégrale vaut
`k!·e^{7t}/R^{k+1} + k!·e^{2t−t²} + (moments) − e^{−t}·k!/3^{k+1}`. Avec `k = ⌈t²/9⌉`, `t ≥ 9` et
`t·(log R − log 3) ≥ 99`, les trois premiers termes sont chacun sous le tiers du dernier : contradiction.

## Énoncés visés

Cinq modules. `StepAR`, `StepAS`, `StepAT` n'importent que Mathlib (et entre eux).

| Module | # | Déclaration | Énoncé | Réussite |
|---|---|---|---|---|
| `StepAR` (Mathlib) | AR1 | `window_of_moments` | `E, E' : ℝ → ℝ`, `3 < R < 4`, `9 ≤ t`, `99/(log R − log 3) ≤ t`, `|E v|, |E' v| ≤ t·e^v` pour `v ≥ 0`, pour tout `k` : `v^k e^{−3v} E(v)` et `v^k e^{−3v} E'(v)` intégrables sur `]0,∞[` et leurs intégrales de module `≤ k!·t/R^k` ; `0 ≤ X ≤ e^t` ⟹ `∃ u ∈ [t, t²], E u − X·E' u ≤ e^{−t}` | compilé |
| `StepAS` (Mathlib) | AS1 | `laplace_iteratedDeriv` | `E` mesurable, `|E v| ≤ C e^v` pour `v ≥ 0`, `2 < Re s` ⟹ `(−v)^k E(v) e^{(1−s)v}` intégrable sur `]0,∞[` et `iteratedDeriv k (z ↦ ∫ E(v) e^{(1−z)v} dv) s = ∫ (−v)^k E(v) e^{(1−s)v} dv` | compilé |
| `StepAS` | AS2 | `laplace_iteratedDeriv_at_four` | mêmes hypothèses ⟹ `v^k e^{−3v} E(v)` intégrable sur `]0,∞[` et `iteratedDeriv k (…) 4 = ((−1)^k ∫ v^k e^{−3v} E(v) dv : ℝ)` | compilé |
| `StepAT` (import `StepAS`) | AT1 | `moments_of_analytic_transform` | `E` mesurable, `|E v| ≤ C e^v` pour `v ≥ 0`, `Ψ` analytique au voisinage de chaque point du disque fermé `closedBall 4 3`, `Ψ s = ∫ E(v) e^{(1−s)v} dv` pour `2 < Re s` ⟹ `∃ R, 3 < R < 4`, `∃ t₀, ∀ t ≥ t₀` : `|E v| ≤ t e^v` pour `v ≥ 0`, et pour tout `k`, `v^k e^{−3v} E(v)` intégrable sur `]0,∞[` avec `|∫| ≤ k!·t/R^k` | compilé |
| `StepAU` (imports `StepAL`, `StepAR`, `StepAT`) | AU1 | `own_phi_analyticOnNhd_closedBall` | `d % 8 = 7`, `M` premier à `d` ⟹ `dslope (z ↦ logDerivMean d M z / z − κ) 1` analytique au voisinage de chaque point de `closedBall 4 3` | compilé |
| `StepAU` | AU2 | `own_window` | `d % 8 = 7`, `M`, `M'` premiers à `d` ⟹ `∀ᶠ t`, `∀ X ∈ [0, e^t]`, `∃ u ∈ [t, t²]`, `primeError d M (e^u) − X·primeError d M' (e^u) ≤ e^{−t}` | compilé |
| `StepAV` (imports `StepAU`, `StepAQ`) | AV1 | `two_scale_chain_core_own_window` | énoncé de `two_scale_chain_core` (`StepZ`), fenêtre prise dans AU2 | compilé |
| `StepAV` | AV2 | `ceiling_by_own_window` | énoncé de `ceiling_by_own_assembly` (`StepZ`), par AV1 | compilé |
| `StepAV` | AV3 | `no_off_carrier_by_own_criterion_and_window` | `∀ _ : RHV6Fresh.OffCarrier, False`, par AV2 et le dépassement d'E501 (AQ3) | compilé |

Contrôles : `#print axioms` sur tous. `assert_avoids` :
* AU1, AU2 : `isPolar_primeError IsPolar.eventually_moment_le IsPolar.exists_window_sub_mul_le IsPolar.landau entireL_ne_zero_of_primeError_le New.grh riemannHypothesis eventually_primeError_le_rpow analyticAt_entireL entireL_ne_zero` ;
* AV1, AV2, AV3 : `isPolar_primeError IsPolar.eventually_moment_le IsPolar.exists_window_sub_mul_le IsPolar.landau entireL_ne_zero_of_primeError_le New.grh riemannHypothesis eventually_primeError_le_rpow RHClosure.two_scale_chain_core RHClosure.ceiling_by_own_assembly RHClosure.not_classCeiling_of_zero RHClosure.no_off_carrier_by_own_assembly`.

Audit : `audit_external` sur AU2, AV2, AV3.

Au plus deux essais de compilation par module. Un énoncé qui bloque au second essai est retiré et consigné non
compilé avec ses erreurs ; les modules en aval qui en dépendent ne sont alors pas tentés.

## Règles de lecture, écrites d'avance

* AR1, AS1, AS2, AT1 sont de l'analyse sur Mathlib seul. Ils ne contiennent ni zéro ni somme sur les premiers.
* AU2, s'il compile, est la fenêtre lointaine par notre preuve, avec la méthode d'Alpöge et Claude.
* AV2, s'il compile, est le plafond sans `isPolar_primeError`. Il dépend toujours de deux maillons externes :
  l'existence des données et le reste exact à deux échelles (`exists_data`, `Data.remainder_eq`), et
  l'inégalité (⋆) (`star_inequality`). (⋆) porte l'essentiel du paquet externe.
* AV3 dépend en plus du choix de `d` (`exists_entireL_quadTwist_ne_zero`), externe.
* Fermeture indépendante : non obtenue par E502, quel que soit le résultat.
* L'hypothèse de Riemann n'est pas démontrée par ce travail. La preuve est de Levent Alpöge avec Claude.
