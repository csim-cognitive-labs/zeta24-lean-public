/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Claude Sonnet 5
-/
import RhGapCriterion.OfflineZeroOrbitDecomposition
import RhGapCriterion.ExplicitFormulaBridge

/-!
# Round 25-G1 — Abel-summation transport of `chebyshevθ` from `piReal`/`zerosPrimeCountReal`

M.41 (`docs/Strategie_Fondatrice_Recherche_RH.md`) assigns the Tour 25 chain the exact
obligation `25-G1`: prove a linear Abel-summation decomposition of the classical Chebyshev
`θ` function into an offline-zero orbit part and a rest part, reusing the ALREADY PROVED
Möbius/orbit split of `zerosPrimeCountReal` (`offline_zero_prime_count_orbit_rest_decomposition`,
`OfflineZeroOrbitDecomposition.lean:516`) and the classical identity
`zerosPrimeCountReal_eq_piReal` (`ZeroPrimeTerminalReconstruction.lean:140`).

This file builds the classical, unconditional (`ρ`-independent) Abel-summation bridge
`θ(x) = log(x)·π(x) − ∫_2^x π(t)/t dt`, mirroring the already-compiled
`psi_eq_PiMangoldt_abel_raw` (`ExplicitFormulaBridge.lean:167`), but with the prime
indicator `c n = 1_{n prime}` in place of `primePowerWeight`, so that the summation
recovers `chebyshevθ` (primes only) rather than `Chebyshev.psi` (prime powers).

**What this file proves (self-contained, no new axiom, no `sorry`):**

1. `primeIndicator`, `sum_Icc_primeIndicator_eq_piCount` — the elementary counting
   identity `Σ_{k≤n} 1_{prime}(k) = π(n)`.
2. `piIndicatorSum`, `piIndicatorSum_eq_piReal` — the same identity lifted to the real
   floor-indexed function used by the Abel-summation lemma.
3. `chebyshevθ_eq_piIndicatorSum_abel_raw` / `chebyshevθ_eq_piReal_abel_raw` — the
   classical Abel-summation identity `θ(x) = log(x)·π(x) − ∫_2^x π(t)/t dt`, unconditional,
   `ρ`-independent, via Mathlib's `sum_mul_eq_sub_integral_mul₁`.

**What is NOT yet done here:** the orbit/rest split of this integral identity
(`chebyshev_theta_orbit_rest_decomposition`, M.41 §25-G1 second half) requires
`IntervalIntegrable` of the orbit-weighted-count component alone on `[2, x]`, which is not
established anywhere in the repository yet — a genuinely new, but NOT RH-strength,
integrability lemma about `offlineOrbitWeightedPart`/`offlineRestWeightedPart`. This file
does not attempt a vacuous shortcut around that fact.
-/

open Finset BigOperators MeasureTheory

namespace RhGap

/-! ## Step 1 — the prime-indicator counting identity -/

/-- The indicator of primality, valued in `ℝ`, the `c` of the Abel-summation lemma. -/
noncomputable def primeIndicator (n : ℕ) : ℝ := if n.Prime then 1 else 0

@[simp] theorem primeIndicator_zero : primeIndicator 0 = 0 := by
  simp [primeIndicator, Nat.not_prime_zero]

@[simp] theorem primeIndicator_one : primeIndicator 1 = 0 := by
  simp [primeIndicator, Nat.not_prime_one]

/-- **Unconditional.** `Σ_{k=0}^{n} 1_{prime}(k) = π(n)` (`piCount n`), for every `n : ℕ`. -/
theorem sum_Icc_primeIndicator_eq_piCount (n : ℕ) :
    ∑ k ∈ Icc 0 n, primeIndicator k = (piCount n : ℝ) := by
  unfold piCount
  rw [Nat.count_eq_card_filter_range, ← Nat.range_succ_eq_Icc_zero,
    Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro k _
  unfold primeIndicator
  by_cases h : k.Prime <;> simp [h]

/-- **Unconditional.** Multiplying the prime indicator by `log` recovers exactly the
summand of `chebyshevθ`: `Σ_{k=0}^{n} log(k) · 1_{prime}(k) = θ(n)`. -/
theorem sum_Icc_log_mul_primeIndicator_eq_chebyshevθ (n : ℕ) :
    ∑ k ∈ Icc 0 n, Real.log (k : ℝ) * primeIndicator k = chebyshevθ n := by
  unfold chebyshevθ primeIndicator
  rw [← Nat.range_succ_eq_Icc_zero, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : k.Prime <;> simp [h]

/-! ## Step 2 — the real floor-indexed counting function used by Abel summation -/

/-- The real, floor-indexed prime-indicator sum: `Σ_{k=0}^{⌊x⌋} 1_{prime}(k)`. Same shape
as `PiMangoldt` (`ExplicitFormulaBridge.lean:49`), but with `primeIndicator` in place of
`primePowerWeight`. -/
noncomputable def piIndicatorSum (x : ℝ) : ℝ :=
  ∑ k ∈ Icc 0 ⌊x⌋₊, primeIndicator k

/-- **Unconditional, for every real `x` (no lower bound needed).** `piIndicatorSum` is
exactly `piReal` — both are literally `(piCount ⌊x⌋₊ : ℝ)` after
`sum_Icc_primeIndicator_eq_piCount`. -/
theorem piIndicatorSum_eq_piReal (x : ℝ) : piIndicatorSum x = piReal x := by
  unfold piIndicatorSum piReal
  exact sum_Icc_primeIndicator_eq_piCount ⌊x⌋₊

/-! ## Step 3 — the classical Abel-summation bridge `θ ↔ π` -/

/-- **Unconditional (classical Abel summation).** `θ(x) = log(x) · (Σ_{k≤⌊x⌋} 1_{prime}(k))
− ∫_2^x t⁻¹ · (Σ_{k≤⌊t⌋} 1_{prime}(k)) dt`. Mirrors `psi_eq_PiMangoldt_abel_raw`
(`ExplicitFormulaBridge.lean:167`) verbatim, with `primeIndicator` (`c`) in place of
`primePowerWeight`: the same `f = Real.log` weight, hence the identical differentiability/
integrability side proofs. -/
theorem chebyshevθ_eq_piIndicatorSum_abel_raw {x : ℝ} (hx : 2 ≤ x) :
    (chebyshevθ ⌊x⌋₊ : ℝ)
      = Real.log x * piIndicatorSum x
        - ∫ t in 2..x, t⁻¹ * piIndicatorSum t := by
  calc
    (chebyshevθ ⌊x⌋₊ : ℝ)
        = ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, Real.log (k : ℝ) * primeIndicator k :=
      (sum_Icc_log_mul_primeIndicator_eq_chebyshevθ ⌊x⌋₊).symm
    _ = Real.log x * piIndicatorSum x
          - ∫ t in 2..x, t⁻¹ * piIndicatorSum t := by
      rw [sum_mul_eq_sub_integral_mul₁ primeIndicator
          (f := fun t : ℝ => Real.log t)
          primeIndicator_zero primeIndicator_one,
        ← intervalIntegral.integral_of_le hx]
      · simp_rw [Real.deriv_log]
        simp [piIndicatorSum]
      · intro z ⟨hz, _⟩
        fun_prop (disch := linarith)
      · rw [Real.deriv_log']
        refine ContinuousOn.integrableOn_Icc ?_
        fun_prop (disch := grind)

/-- **Unconditional (classical Abel summation, `π` form).** `θ(x) = log(x)·π(x) −
∫_2^x π(t)/t dt`. Same statement as `chebyshevθ_eq_piIndicatorSum_abel_raw`, with
`piIndicatorSum` replaced by `piReal` everywhere via `piIndicatorSum_eq_piReal` (an
unconditional pointwise identity, valid under the integral sign too). -/
theorem chebyshevθ_eq_piReal_abel_raw {x : ℝ} (hx : 2 ≤ x) :
    (chebyshevθ ⌊x⌋₊ : ℝ)
      = Real.log x * piReal x - ∫ t in 2..x, t⁻¹ * piReal t := by
  have hraw := chebyshevθ_eq_piIndicatorSum_abel_raw hx
  simp_rw [piIndicatorSum_eq_piReal] at hraw
  exact hraw

/-- **Unconditional (classical Abel summation, `zerosPrimeCountReal` form).**
Composes the `π` form with `zerosPrimeCountReal_eq_piReal`
(`ZeroPrimeTerminalReconstruction.lean:140`) to write `θ(x)` directly in terms of the
zero-reconstructed prime-counting function. Still `ρ`-independent (no `hzero` is bound):
this is the exact object the orbit/rest split of `offline_zero_prime_count_orbit_rest_decomposition`
must be transported through for `25-G1`. -/
theorem chebyshevθ_eq_zerosPrimeCountReal_abel_raw {x : ℝ} (hx : 2 ≤ x) :
    (chebyshevθ ⌊x⌋₊ : ℝ)
      = Real.log x * zerosPrimeCountReal x
        - ∫ t in 2..x, t⁻¹ * zerosPrimeCountReal t := by
  have hπ := chebyshevθ_eq_piReal_abel_raw hx
  have hcongr : Set.EqOn (fun t => t⁻¹ * piReal t) (fun t => t⁻¹ * zerosPrimeCountReal t)
      (Set.uIcc (2:ℝ) x) := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    change t⁻¹ * piReal t = t⁻¹ * zerosPrimeCountReal t
    rw [zerosPrimeCountReal_eq_piReal ht.1]
  have hint : (∫ t in (2:ℝ)..x, t⁻¹ * piReal t)
      = ∫ t in (2:ℝ)..x, t⁻¹ * zerosPrimeCountReal t :=
    intervalIntegral.integral_congr hcongr
  rw [zerosPrimeCountReal_eq_piReal hx, ← hint]
  exact hπ

/-! ## Step 4 — the orbit/rest split of the Abel-summation bridge (Round 25-G1 §8)

M.41's real target: transport the classical, `ρ`-independent Abel bridge of Step 3
through the ALREADY-PROVED orbit/rest split of `zerosPrimeCountReal`
(`zerosPrimeCountReal_eq_offlineOrbitPrimeCountPart_add_rest`,
`OfflineZeroOrbitDecomposition.lean`) and the integrability facts established there
(`intervalIntegrable_inv_mul_offlineOrbitPrimeCountPart`,
`intervalIntegrable_inv_mul_offlineRestPrimeCountPart`) to split `chebyshevθ` itself into
an orbit part and a rest part. -/

/-- **The orbit part of `chebyshevθ`** — same Abel-summation shape as `chebyshevθ`
itself, with `offlineOrbitPrimeCountPart` in place of `zerosPrimeCountReal`. -/
noncomputable def offlineOrbitThetaPart
    {ρ : ℂ}
    (hzero : IsNontrivialZetaZero ρ)
    (x : ℝ) : ℝ :=
  Real.log x * offlineOrbitPrimeCountPart hzero x
    -
  ∫ t in 2..x, t⁻¹ * offlineOrbitPrimeCountPart hzero t

/-- **The rest part of `chebyshevθ`**, by the same recipe. -/
noncomputable def offlineRestThetaPart
    {ρ : ℂ}
    (hzero : IsNontrivialZetaZero ρ)
    (x : ℝ) : ℝ :=
  Real.log x * offlineRestPrimeCountPart hzero x
    -
  ∫ t in 2..x, t⁻¹ * offlineRestPrimeCountPart hzero t

/-- **Terminal of Round 25-G1 (M.41 §25-G1, closing the orbit/rest Abel-summation
decomposition of `chebyshevθ`).** Composes `chebyshevθ_eq_zerosPrimeCountReal_abel_raw`
(the classical, unconditional Abel bridge) with
`zerosPrimeCountReal_eq_offlineOrbitPrimeCountPart_add_rest` (the already-proved
Möbius/orbit split) and `intervalIntegral.integral_add` — using
`intervalIntegrable_inv_mul_offlineOrbitPrimeCountPart` /
`intervalIntegrable_inv_mul_offlineRestPrimeCountPart` to justify the integral split — to
write `θ(x)` EXACTLY as the sum of the two named parts above. No boundary term is
dropped: every piece of the classical bridge (the `log(x)·π(x)` boundary term and the
`∫ π(t)/t` integral) is distributed across the orbit/rest split, not merely one of them. -/
theorem chebyshev_theta_orbit_rest_decomposition
    {ρ : ℂ}
    (hzero : IsNontrivialZetaZero ρ)
    {x : ℝ}
    (hx : 2 ≤ x) :
    (chebyshevθ ⌊x⌋₊ : ℝ)
      =
    offlineOrbitThetaPart hzero x
      +
    offlineRestThetaPart hzero x := by
  have hbridge := chebyshevθ_eq_zerosPrimeCountReal_abel_raw hx
  have hsplit : zerosPrimeCountReal x
      = offlineOrbitPrimeCountPart hzero x + offlineRestPrimeCountPart hzero x :=
    zerosPrimeCountReal_eq_offlineOrbitPrimeCountPart_add_rest hx hzero
  have hOrbitInt : IntervalIntegrable
      (fun t => t⁻¹ * offlineOrbitPrimeCountPart hzero t) volume 2 x :=
    intervalIntegrable_inv_mul_offlineOrbitPrimeCountPart hx hzero
  have hRestInt : IntervalIntegrable
      (fun t => t⁻¹ * offlineRestPrimeCountPart hzero t) volume 2 x :=
    intervalIntegrable_inv_mul_offlineRestPrimeCountPart hx hzero
  have hcongr : Set.EqOn (fun t => t⁻¹ * zerosPrimeCountReal t)
      (fun t => t⁻¹ * offlineOrbitPrimeCountPart hzero t
        + t⁻¹ * offlineRestPrimeCountPart hzero t)
      (Set.uIcc (2:ℝ) x) := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    change t⁻¹ * zerosPrimeCountReal t
      = t⁻¹ * offlineOrbitPrimeCountPart hzero t + t⁻¹ * offlineRestPrimeCountPart hzero t
    rw [zerosPrimeCountReal_eq_offlineOrbitPrimeCountPart_add_rest ht.1 hzero]
    ring
  have hintcongr :
      (∫ t in (2:ℝ)..x, t⁻¹ * zerosPrimeCountReal t)
        = ∫ t in (2:ℝ)..x, (t⁻¹ * offlineOrbitPrimeCountPart hzero t
            + t⁻¹ * offlineRestPrimeCountPart hzero t) :=
    intervalIntegral.integral_congr hcongr
  have hintadd :
      (∫ t in (2:ℝ)..x, (t⁻¹ * offlineOrbitPrimeCountPart hzero t
          + t⁻¹ * offlineRestPrimeCountPart hzero t))
        = (∫ t in (2:ℝ)..x, t⁻¹ * offlineOrbitPrimeCountPart hzero t)
          + (∫ t in (2:ℝ)..x, t⁻¹ * offlineRestPrimeCountPart hzero t) :=
    intervalIntegral.integral_add hOrbitInt hRestInt
  unfold offlineOrbitThetaPart offlineRestThetaPart
  rw [hbridge, hsplit, hintcongr, hintadd]
  ring

end RhGap
