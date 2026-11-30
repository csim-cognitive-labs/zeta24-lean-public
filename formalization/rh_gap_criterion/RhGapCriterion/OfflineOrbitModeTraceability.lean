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
import RhGapCriterion.ChebyshevThetaAbelBridge

/-!
# Round 25-G1 — traceability of the orbit/rest chain to `offlineOrbitMode` (M.43)

`offlineOrbitPrimitivePart_eq_mode_at_log` (`OfflineZeroOrbitDecomposition.lean`) already
shows that the orbit primitive, at any positive real `y`, is exactly
`exp(3·log y / 2) · offlineOrbitMode ρ (log y)`. This file transports that single exact
identity, unconditionally and without introducing any new amplitude, canal, or
resolvent, through every operator already used to build the orbit chain
(finite difference `ψ`, Abel-summation weighted count, Möbius prime count, Abel-summation
`θ`), so that `offlineOrbitThetaPart` is shown to depend on the SAME `offlineOrbitMode ρ`
transported by the canonical operators `primitive → Abel(ψ→Π) → Möbius(Π→π) → Abel(π→θ)`.

This file does NOT claim that `offlineOrbitThetaPart` collapses to a simple multiple of
`offlineOrbitMode ρ (log x)`: the Abel-summation and Möbius operators are non-trivial
linear transports (differences, integrals, finite weighted sums over rescaled
arguments), not scalar multiplication. What is proved is that every piece of the orbit
chain is a transparent, closed-form functional of `offlineOrbitMode ρ` alone — no
residual object, no hidden term, no unused hypothesis.
-/

open scoped ComplexConjugate
open Finset BigOperators MeasureTheory

namespace RhGap

/-! ## Step 1 — `ψ`-level traceability -/

/-- **Transparent closed form of `offlineOrbitPsiRecovered`**, built directly from
`offlineOrbitMode` via the finite-difference recipe. -/
noncomputable def offlineOrbitPsiFromMode (ρ : ℂ) (t : ℝ) : ℂ :=
  (Real.exp (3 * Real.log (((⌊t⌋₊ : ℕ) : ℝ) + 1) / 2) : ℂ) *
      offlineOrbitMode ρ (Real.log (((⌊t⌋₊ : ℕ) : ℝ) + 1))
  -
  (Real.exp (3 * Real.log ((⌊t⌋₊ : ℕ) : ℝ) / 2) : ℂ) *
      offlineOrbitMode ρ (Real.log ((⌊t⌋₊ : ℕ) : ℝ))

/-- **Unconditional (Round 25-G1 traceability, step 1).** `offlineOrbitPsiRecovered` is
exactly `offlineOrbitPsiFromMode`, for every `t ≥ 2` — both evaluation points `⌊t⌋₊` and
`⌊t⌋₊+1` are positive, so `offlineOrbitPrimitivePart_eq_mode_at_log` applies at both and
the finite difference distributes verbatim. -/
theorem offlineOrbitPsiRecovered_eq_offlineOrbitPsiFromMode
    {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) {t : ℝ} (ht : 2 ≤ t) :
    offlineOrbitPsiRecovered hzero t = offlineOrbitPsiFromMode ρ t := by
  have hfl2 : 2 ≤ ⌊t⌋₊ := Nat.le_floor ht
  have hfloorR : (2 : ℝ) ≤ ((⌊t⌋₊ : ℕ) : ℝ) := by exact_mod_cast hfl2
  have hy0 : (0 : ℝ) < ((⌊t⌋₊ : ℕ) : ℝ) := by linarith
  have hy1 : (0 : ℝ) < ((⌊t⌋₊ : ℕ) : ℝ) + 1 := by linarith
  unfold offlineOrbitPsiRecovered offlineOrbitPsiFromMode
  rw [offlineOrbitPrimitivePart_eq_mode_at_log hzero hy1,
    offlineOrbitPrimitivePart_eq_mode_at_log hzero hy0]

/-! ## Step 2 — weighted-count-level traceability -/

/-- **Transparent closed form of `offlineOrbitWeightedPart`**, built from
`offlineOrbitPsiFromMode` by the same Abel-summation recipe. -/
noncomputable def offlineOrbitWeightedFromMode (ρ : ℂ) (x : ℝ) : ℝ :=
  (Real.log x)⁻¹ * (offlineOrbitPsiFromMode ρ x).re
  -
  ∫ t in (2 : ℝ)..x, (-t⁻¹ / Real.log t ^ 2) * (offlineOrbitPsiFromMode ρ t).re

/-- **Unconditional (Round 25-G1 traceability, step 2).** `offlineOrbitWeightedPart` is
exactly `offlineOrbitWeightedFromMode`, for every `x ≥ 2`. No new integrability fact is
proved here: the underlying integral is left untouched, only its integrand is rewritten
pointwise via `offlineOrbitPsiRecovered_eq_offlineOrbitPsiFromMode`. -/
theorem offlineOrbitWeightedPart_eq_fromMode
    {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) {x : ℝ} (hx : 2 ≤ x) :
    offlineOrbitWeightedPart hzero x = offlineOrbitWeightedFromMode ρ x := by
  unfold offlineOrbitWeightedPart offlineOrbitWeightedFromMode
  rw [offlineOrbitPsiRecovered_eq_offlineOrbitPsiFromMode hzero hx]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le hx] at ht
  show (-t⁻¹ / Real.log t ^ 2) * (offlineOrbitPsiRecovered hzero t).re
      = (-t⁻¹ / Real.log t ^ 2) * (offlineOrbitPsiFromMode ρ t).re
  rw [offlineOrbitPsiRecovered_eq_offlineOrbitPsiFromMode hzero ht.1]

/-! ## Step 3 — Möbius prime-count-level traceability -/

/-- **Transparent closed form of `offlineOrbitPrimeCountPart`**, built from
`offlineOrbitWeightedFromMode` by the same finite Möbius sum over rescaled arguments. -/
noncomputable def offlineOrbitPrimeCountFromMode (ρ : ℂ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 (canonicalPiCutoff x),
    ((ArithmeticFunction.moebius m : ℝ) / m) *
      offlineOrbitWeightedFromMode ρ (x ^ (1 / (m : ℝ) : ℝ))

/-- **Unconditional (Round 25-G1 traceability, step 3).** `offlineOrbitPrimeCountPart` is
exactly `offlineOrbitPrimeCountFromMode`, for every `x ≥ 2`. Each rescaled argument
`x^(1/m)`, for `m` in the active cutoff, is `≥ 2`
(`rpow_one_div_ge_two_of_mem_canonical_cutoff`), so `offlineOrbitWeightedPart_eq_fromMode`
applies termwise and the finite sum transports verbatim. -/
theorem offlineOrbitPrimeCountPart_eq_fromMode
    {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) {x : ℝ} (hx : 2 ≤ x) :
    offlineOrbitPrimeCountPart hzero x = offlineOrbitPrimeCountFromMode ρ x := by
  unfold offlineOrbitPrimeCountPart offlineOrbitPrimeCountFromMode
  apply Finset.sum_congr rfl
  intro m hm
  have hrpow2 : 2 ≤ x ^ (1 / (m : ℝ) : ℝ) :=
    rpow_one_div_ge_two_of_mem_canonical_cutoff hx hm
  rw [offlineOrbitWeightedPart_eq_fromMode hzero hrpow2]

/-! ## Step 4 — `θ`-level traceability -/

/-- **Transparent closed form of `offlineOrbitThetaPart`**, built from
`offlineOrbitPrimeCountFromMode` by the same Abel-summation recipe. -/
noncomputable def offlineOrbitThetaFromMode (ρ : ℂ) (x : ℝ) : ℝ :=
  Real.log x * offlineOrbitPrimeCountFromMode ρ x
  -
  ∫ t in (2 : ℝ)..x, t⁻¹ * offlineOrbitPrimeCountFromMode ρ t

/-- **Terminal of the Round 25-G1 mode-traceability chain (M.43).**
`offlineOrbitThetaPart` is exactly `offlineOrbitThetaFromMode`, for every `x ≥ 2` — i.e.
it depends EXCLUSIVELY on the SAME `offlineOrbitMode ρ` identified in
`OfflineZeroOrbitDecomposition.lean`, transported by the canonical operators `primitive →
Abel(ψ→Π) → Möbius(Π→π) → Abel(π→θ)`, with no residual term and no new canal. This is
NOT a claim that `offlineOrbitThetaPart` is a scalar multiple of `offlineOrbitMode ρ (log
x)`: the transport operators (finite differences, Abel-summation integrals, the Möbius
sum over rescaled arguments) are non-trivial linear functionals, not scalar
multiplication. -/
theorem offlineOrbitThetaPart_traceable_to_offlineOrbitMode
    {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) {x : ℝ} (hx : 2 ≤ x) :
    offlineOrbitThetaPart hzero x = offlineOrbitThetaFromMode ρ x := by
  unfold offlineOrbitThetaPart offlineOrbitThetaFromMode
  rw [offlineOrbitPrimeCountPart_eq_fromMode hzero hx]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le hx] at ht
  show t⁻¹ * offlineOrbitPrimeCountPart hzero t = t⁻¹ * offlineOrbitPrimeCountFromMode ρ t
  rw [offlineOrbitPrimeCountPart_eq_fromMode hzero ht.1]

/-!
# Round 25-G2 — traceability of `offlineOrbitMode`, and hence `offlineOrbitThetaPart`,
to the canonical P5 projectors (M.44)

`offlineOrbitMode ρ U` (`OfflineZeroOrbitDecomposition.lean:866`) is the SUM of `ρ`'s own
smoothed zero-mode and its conjugate's smoothed zero-mode. `smoothed_zeroMode_eq_inv_
add_one_mul_P5_zeroMode` (`OfflineZeroIncompatibility.lean`) already identifies each
smoothed zero-mode as `(ρ+1)⁻¹` times its own canonical P5 projected channel
(`explicitFormulaProjectedChannel`, `ZetaExactModalProjectionP5.lean`). This section
transports that identity, unconditionally, to `offlineOrbitMode` itself
(`offlineOrbitModeFromP5`), and then propagates it verbatim through the SAME four
canonical operators already used in Round 25-G1 (`primitive → Abel(ψ→Π) → Möbius(Π→π) →
Abel(π→θ)`) — no new Abel summation, no new Möbius inversion, no new integrability fact
is introduced anywhere below: every step is a pointwise substitution of an
already-proved equality, exactly mirroring the Round 25-G1 chain above.
-/

/-! ## Step 0 — `offlineOrbitMode` traceable to the two P5 projectors -/

/-- **Transparent closed form of `offlineOrbitMode`**, built directly from the two
canonical P5 projected channels of the complete orbit `{ρ, conj ρ}` — no term
suppressed, exactly the same orbit isolated by `offlineOrbitMode` itself. -/
noncomputable def offlineOrbitModeFromP5
    (ρ : ℂ)
    (hzero : IsNontrivialZetaZero ρ)
    (U : ℝ) :
    ℂ :=
  ((ρ + 1)⁻¹) *
      explicitFormulaProjectedChannel ⟨ρ, hzero⟩ U
  +
  ((conj ρ + 1)⁻¹) *
      explicitFormulaProjectedChannel
        ⟨conj ρ, (isNontrivialZetaZero_conj_iff ρ).mpr hzero⟩
        U

/-- **Unconditional (Round 25-G2, step 0).** `offlineOrbitMode` is exactly
`offlineOrbitModeFromP5` — obtained termwise from
`smoothed_zeroMode_eq_inv_add_one_mul_P5_zeroMode` and
`exact_modal_projection_from_explicit_formula`, applied once to `ρ`'s own mode and once
to `conj ρ`'s mode: the complete orbit is preserved, neither term is dropped. -/
theorem offlineOrbitMode_eq_offlineOrbitModeFromP5
    {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) (U : ℝ) :
    offlineOrbitMode ρ U
      =
    offlineOrbitModeFromP5 ρ hzero U := by
  have hconj : IsNontrivialZetaZero (conj ρ) := (isNontrivialZetaZero_conj_iff ρ).mpr hzero
  unfold offlineOrbitMode offlineOrbitModeFromP5
  have h1 : zeroMode ρ (offlineZeroAmplitude ρ) U
      = ((ρ + 1)⁻¹) * explicitFormulaProjectedChannel ⟨ρ, hzero⟩ U := by
    rw [smoothed_zeroMode_eq_inv_add_one_mul_P5_zeroMode (⟨ρ, hzero⟩ :
        {ρ' : ℂ // IsNontrivialZetaZero ρ'}) U,
      ← exact_modal_projection_from_explicit_formula (⟨ρ, hzero⟩ :
        {ρ' : ℂ // IsNontrivialZetaZero ρ'}) U]
  have h2 : zeroMode (conj ρ) (offlineZeroAmplitude (conj ρ)) U
      = ((conj ρ + 1)⁻¹) * explicitFormulaProjectedChannel ⟨conj ρ, hconj⟩ U := by
    rw [smoothed_zeroMode_eq_inv_add_one_mul_P5_zeroMode (⟨conj ρ, hconj⟩ :
        {ρ' : ℂ // IsNontrivialZetaZero ρ'}) U,
      ← exact_modal_projection_from_explicit_formula (⟨conj ρ, hconj⟩ :
        {ρ' : ℂ // IsNontrivialZetaZero ρ'}) U]
  rw [h1, h2]

/-! ## Step 1 — `ψ`-level P5 traceability -/

/-- **Transparent closed form of `offlineOrbitPsiFromMode`**, built from
`offlineOrbitModeFromP5` by the SAME finite-difference recipe. -/
noncomputable def offlineOrbitPsiFromP5 (ρ : ℂ) (hzero : IsNontrivialZetaZero ρ) (t : ℝ) : ℂ :=
  (Real.exp (3 * Real.log (((⌊t⌋₊ : ℕ) : ℝ) + 1) / 2) : ℂ) *
      offlineOrbitModeFromP5 ρ hzero (Real.log (((⌊t⌋₊ : ℕ) : ℝ) + 1))
  -
  (Real.exp (3 * Real.log ((⌊t⌋₊ : ℕ) : ℝ) / 2) : ℂ) *
      offlineOrbitModeFromP5 ρ hzero (Real.log ((⌊t⌋₊ : ℕ) : ℝ))

/-- **Unconditional (Round 25-G2, step 1).** Pure substitution of Step 0's identity at
the two evaluation points of the finite difference. -/
theorem offlineOrbitPsiFromMode_eq_offlineOrbitPsiFromP5
    {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) (t : ℝ) :
    offlineOrbitPsiFromMode ρ t = offlineOrbitPsiFromP5 ρ hzero t := by
  unfold offlineOrbitPsiFromMode offlineOrbitPsiFromP5
  rw [offlineOrbitMode_eq_offlineOrbitModeFromP5 hzero,
    offlineOrbitMode_eq_offlineOrbitModeFromP5 hzero]

/-! ## Step 2 — weighted-count-level P5 traceability -/

/-- **Transparent closed form of `offlineOrbitWeightedFromMode`**, built from
`offlineOrbitPsiFromP5` by the SAME Abel-summation recipe. -/
noncomputable def offlineOrbitWeightedFromP5
    (ρ : ℂ) (hzero : IsNontrivialZetaZero ρ) (x : ℝ) : ℝ :=
  (Real.log x)⁻¹ * (offlineOrbitPsiFromP5 ρ hzero x).re
  -
  ∫ t in (2 : ℝ)..x, (-t⁻¹ / Real.log t ^ 2) * (offlineOrbitPsiFromP5 ρ hzero t).re

/-- **Unconditional (Round 25-G2, step 2).** No new integrability fact: the underlying
integral is untouched, only its integrand is rewritten pointwise via
`offlineOrbitPsiFromMode_eq_offlineOrbitPsiFromP5`. -/
theorem offlineOrbitWeightedFromMode_eq_offlineOrbitWeightedFromP5
    {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) (x : ℝ) :
    offlineOrbitWeightedFromMode ρ x = offlineOrbitWeightedFromP5 ρ hzero x := by
  unfold offlineOrbitWeightedFromMode offlineOrbitWeightedFromP5
  rw [offlineOrbitPsiFromMode_eq_offlineOrbitPsiFromP5 hzero x]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  show (-t⁻¹ / Real.log t ^ 2) * (offlineOrbitPsiFromMode ρ t).re
      = (-t⁻¹ / Real.log t ^ 2) * (offlineOrbitPsiFromP5 ρ hzero t).re
  rw [offlineOrbitPsiFromMode_eq_offlineOrbitPsiFromP5 hzero t]

/-! ## Step 3 — Möbius prime-count-level P5 traceability -/

/-- **Transparent closed form of `offlineOrbitPrimeCountFromMode`**, built from
`offlineOrbitWeightedFromP5` by the SAME finite Möbius sum over rescaled arguments. -/
noncomputable def offlineOrbitPrimeCountFromP5
    (ρ : ℂ) (hzero : IsNontrivialZetaZero ρ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 (canonicalPiCutoff x),
    ((ArithmeticFunction.moebius m : ℝ) / m) *
      offlineOrbitWeightedFromP5 ρ hzero (x ^ (1 / (m : ℝ) : ℝ))

/-- **Unconditional (Round 25-G2, step 3).** Finite sum, pure termwise substitution. -/
theorem offlineOrbitPrimeCountFromMode_eq_offlineOrbitPrimeCountFromP5
    {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) (x : ℝ) :
    offlineOrbitPrimeCountFromMode ρ x = offlineOrbitPrimeCountFromP5 ρ hzero x := by
  unfold offlineOrbitPrimeCountFromMode offlineOrbitPrimeCountFromP5
  apply Finset.sum_congr rfl
  intro m _
  rw [offlineOrbitWeightedFromMode_eq_offlineOrbitWeightedFromP5 hzero]

/-! ## Step 4 — `θ`-level P5 traceability -/

/-- **Transparent closed form of `offlineOrbitThetaFromMode`**, built from
`offlineOrbitPrimeCountFromP5` by the SAME Abel-summation recipe. -/
noncomputable def offlineOrbitThetaFromP5
    (ρ : ℂ) (hzero : IsNontrivialZetaZero ρ) (x : ℝ) : ℝ :=
  Real.log x * offlineOrbitPrimeCountFromP5 ρ hzero x
  -
  ∫ t in (2 : ℝ)..x, t⁻¹ * offlineOrbitPrimeCountFromP5 ρ hzero t

/-- **Unconditional (Round 25-G2, step 4).** No new integrability fact, no new
Abel summation: pure termwise substitution of Step 3's identity. -/
theorem offlineOrbitThetaFromMode_eq_offlineOrbitThetaFromP5
    {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) (x : ℝ) :
    offlineOrbitThetaFromMode ρ x = offlineOrbitThetaFromP5 ρ hzero x := by
  unfold offlineOrbitThetaFromMode offlineOrbitThetaFromP5
  rw [offlineOrbitPrimeCountFromMode_eq_offlineOrbitPrimeCountFromP5 hzero]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  show t⁻¹ * offlineOrbitPrimeCountFromMode ρ t = t⁻¹ * offlineOrbitPrimeCountFromP5 ρ hzero t
  rw [offlineOrbitPrimeCountFromMode_eq_offlineOrbitPrimeCountFromP5 hzero]

/-- **Terminal of the Round 25-G2 P5-traceability chain (M.44).**
`offlineOrbitThetaPart` is exactly `offlineOrbitThetaFromP5`, for every `x ≥ 2` — i.e.
it depends EXCLUSIVELY on the SAME two canonical P5 projected channels
(`explicitFormulaProjectedChannel ⟨ρ, hzero⟩` and its conjugate), transported by the
canonical operators `primitive → Abel(ψ→Π) → Möbius(Π→π) → Abel(π→θ)`, composing the
Round 25-G1 traceability (`offlineOrbitThetaPart_traceable_to_offlineOrbitMode`) with
the Round 25-G2 P5 substitution chain above (steps 0–4). No new Abel summation, no new
Möbius inversion, no new integrability fact. -/
theorem offlineOrbitThetaPart_traceable_to_P5_projectors
    {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) {x : ℝ} (hx : 2 ≤ x) :
    offlineOrbitThetaPart hzero x
      =
    offlineOrbitThetaFromP5 ρ hzero x := by
  rw [offlineOrbitThetaPart_traceable_to_offlineOrbitMode hzero hx,
    offlineOrbitThetaFromMode_eq_offlineOrbitThetaFromP5 hzero]

end RhGap
