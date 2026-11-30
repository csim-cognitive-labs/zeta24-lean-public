/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs
-/

import RhGapCriterion.OfflineZeroOrbitDecomposition

/-!
# Finset-parametric factorization of the canonical zero channel

`docs/RH_STRATEGIE_SEMANTIQUE.md` is authoritative.

Round 25 M.37/M.39 already proved, unconditionally, that the canonical zero channel and every
downstream stage of the encoder split exactly into a distinguished finite part and its
complementary rest, for the CONJUGATION orbit `{rho, conj rho}`
(`RhGap.offlineZeroOrbitFinset`).

The semantic master does not use that pair.  Its OFF pair is the FUNCTIONAL MIRROR pair

```text
rho   and   reflectConjZero rho = 1 - conj rho,
```

two genuine members at exactly the SAME height (master §2 and §4).  The conjugation orbit
`{rho, conj rho}` sits at OPPOSITE heights and is therefore not the pair carrying the null
`GZ` relation.

Rather than duplicating the M.39 chain for a second hard-coded pair, this module exhibits the
already-proved chain as the special case of a chain parametric in an arbitrary finite set `A` of
genuine nontrivial zeros, and proves the generic chain once:

```text
sourceZeroChannel  ->  smoothedVonMangoldtSum  ->  smoothedZeroPrimitive
  ->  psiRecoveredFromZeros  ->  zerosWeightedCount  ->  zerosPrimeCountReal.
```

Every stage splits EXACTLY as `A`-part `+` rest-part.  No stage is a bound, an approximation or
a truncation, and no hypothesis beyond the stated range condition is used.

The historic orbit objects are then certified to BE the `A := offlineZeroOrbitFinset hzero`
instances of the generic objects (`rfl`), so this module introduces no competing object: it
generalizes an existing one.

Strength audit for every declaration below:

```text
USES_TRUE_ZETA_ZERO=true            (the summation index is the genuine zero subtype)
USES_RAW_ZERO_PRIME_RANK_EQUALITY=false
USES_RAW_CROSS_DOMAIN_GAP_EQUALITY=false
USES_RH=false
USES_BETA_HALF=false
USES_FALSE=false
CONTAINS_TERMINAL_PROPERTY_AS_FIELD=false
```
-/

open MeasureTheory

noncomputable section

namespace RhGap.ScientificRebuild20260829

/-- A finite selection of genuine nontrivial zeros.  Nothing is assumed about it: it is not
required to be an orbit, a pair, or nonempty. -/
abbrev ZeroSelection := Finset {ρ' : ℂ // RhGap.IsNontrivialZetaZero ρ'}

/-- The rest index type: genuine nontrivial zeros outside the selection. -/
abbrev RestIndex (A : ZeroSelection) :=
  { ρ' : {ρ'' : ℂ // RhGap.IsNontrivialZetaZero ρ''} // ρ' ∉ A }

/-! ## 1. The channel splits exactly at any finite selection -/

/-- **Unconditional.**  Exact selection/rest split of the nontrivial-zero residue series.  This
is `Summable.sum_add_tsum_subtype_compl` applied to the genuine absolute summability
`nontrivial_zero_residue_series_summable`; no term is dropped and no limit is taken.  Replacing
`A` changes both summands, so the statement is not `A`-independent in disguise. -/
theorem selection_rest_tsum_decomposition
    {x : ℝ} (hx : 1 < x) (A : ZeroSelection) :
    (∑' ρ' : {ρ' : ℂ // RhGap.IsNontrivialZetaZero ρ'},
        RhGap.nontrivialZeroResidueTerm x ρ')
      =
    (∑ ρ' ∈ A, RhGap.nontrivialZeroResidueTerm x ρ')
      + (∑' ρ' : RestIndex A,
          RhGap.nontrivialZeroResidueTerm x
            (ρ' : {ρ'' : ℂ // RhGap.IsNontrivialZetaZero ρ''})) :=
  ((RhGap.nontrivial_zero_residue_series_summable hx).sum_add_tsum_subtype_compl A).symm

/-- The historic conjugation-orbit split is the `A := offlineZeroOrbitFinset hzero` instance. -/
theorem offlineOrbit_tsum_decomposition_is_selection_instance
    {x : ℝ} (hx : 1 < x) {ρ : ℂ} (hzero : RhGap.IsNontrivialZetaZero ρ) :
    (∑' ρ' : {ρ' : ℂ // RhGap.IsNontrivialZetaZero ρ'},
        RhGap.nontrivialZeroResidueTerm x ρ')
      =
    (∑ ρ' ∈ RhGap.offlineZeroOrbitFinset hzero, RhGap.nontrivialZeroResidueTerm x ρ')
      + (∑' ρ' : RestIndex (RhGap.offlineZeroOrbitFinset hzero),
          RhGap.nontrivialZeroResidueTerm x
            (ρ' : {ρ'' : ℂ // RhGap.IsNontrivialZetaZero ρ''})) :=
  selection_rest_tsum_decomposition hx _

/-! ## 2. Explicit formula stage -/

/-- **Unconditional.**  Every term of the smoothed explicit formula is conserved: the
deterministic terms, the full trivial-zero series, and both halves of the nontrivial series. -/
theorem selection_Pi_rest_decomposition
    {x : ℝ} (hx : 1 < x) (A : ZeroSelection) :
    RhGap.smoothedVonMangoldtSum x
      =
    ((x : ℂ) / 2
        + (-logDeriv riemannZeta 0)
        + logDeriv riemannZeta (-1) * (x : ℂ)⁻¹
        + (∑' n : ℕ, RhGap.trivialZeroResidueTerm x n))
      + (∑ ρ' ∈ A, RhGap.nontrivialZeroResidueTerm x ρ')
      + (∑' ρ' : RestIndex A,
          RhGap.nontrivialZeroResidueTerm x
            (ρ' : {ρ'' : ℂ // RhGap.IsNontrivialZetaZero ρ''})) := by
  rw [RhGap.smoothed_riemann_explicit_formula hx, selection_rest_tsum_decomposition hx A]
  ring

/-! ## 3. Smoothed primitive stage -/

/-- The `x`-scaled contribution of the selection itself. -/
def selectionPrimitivePart (A : ZeroSelection) (x : ℝ) : ℂ :=
  (x : ℂ) * (∑ ρ' ∈ A, RhGap.nontrivialZeroResidueTerm x ρ')

/-- The `x`-scaled complementary contribution: deterministic background, full trivial-zero
series, and the genuine infinite rest tsum. -/
def selectionRestPrimitivePart (A : ZeroSelection) (x : ℝ) : ℂ :=
  (x : ℂ) *
    (((x : ℂ) / 2
        + (-logDeriv riemannZeta 0)
        + logDeriv riemannZeta (-1) * (x : ℂ)⁻¹
        + (∑' n : ℕ, RhGap.trivialZeroResidueTerm x n))
      + (∑' ρ' : RestIndex A,
          RhGap.nontrivialZeroResidueTerm x
            (ρ' : {ρ'' : ℂ // RhGap.IsNontrivialZetaZero ρ''})))

/-- **Unconditional.**  Exact split of `smoothedZeroPrimitive`. -/
theorem selection_primitive_rest_decomposition
    {x : ℝ} (hx : 1 < x) (A : ZeroSelection) :
    RhGap.smoothedZeroPrimitive x
      = selectionPrimitivePart A x + selectionRestPrimitivePart A x := by
  unfold RhGap.smoothedZeroPrimitive selectionPrimitivePart selectionRestPrimitivePart
  rw [RhGap.smoothedZeroFormula_eq_smoothedVonMangoldtSum hx,
    selection_Pi_rest_decomposition hx A]
  ring

/-! ## 4. Recovered psi stage -/

/-- The selection part of `psiRecoveredFromZeros`, by the same finite-difference recipe. -/
def selectionPsiRecovered (A : ZeroSelection) (t : ℝ) : ℂ :=
  selectionPrimitivePart A (⌊t⌋₊ + 1) - selectionPrimitivePart A ⌊t⌋₊

/-- The rest part of `psiRecoveredFromZeros`, by the same recipe. -/
def selectionRestPsiRecovered (A : ZeroSelection) (t : ℝ) : ℂ :=
  selectionRestPrimitivePart A (⌊t⌋₊ + 1) - selectionRestPrimitivePart A ⌊t⌋₊

/-- **Unconditional.**  Exact split of `psiRecoveredFromZeros` for every `t ≥ 2`. -/
theorem selection_psi_rest_decomposition
    {t : ℝ} (ht : 2 ≤ t) (A : ZeroSelection) :
    RhGap.psiRecoveredFromZeros t
      = selectionPsiRecovered A t + selectionRestPsiRecovered A t := by
  have hfl2 : 2 ≤ ⌊t⌋₊ := Nat.le_floor ht
  have h2 : (1 : ℝ) < ((⌊t⌋₊ : ℕ) : ℝ) := by
    have : (2 : ℝ) ≤ (⌊t⌋₊ : ℝ) := by exact_mod_cast hfl2
    linarith
  have h1 : (1 : ℝ) < (⌊t⌋₊ : ℝ) + 1 := by linarith
  unfold RhGap.psiRecoveredFromZeros selectionPsiRecovered selectionRestPsiRecovered
  rw [selection_primitive_rest_decomposition h1 A,
    selection_primitive_rest_decomposition h2 A]
  ring

/-! ## 5. Abel-summation / weighted-count stage -/

/-- The selection part of `zerosWeightedCount`, transported through the SAME Abel integral. -/
def selectionWeightedPart (A : ZeroSelection) (x : ℝ) : ℝ :=
  (Real.log x)⁻¹ * (selectionPsiRecovered A x).re
    - ∫ t in (2 : ℝ)..x, (-t⁻¹ / Real.log t ^ 2) * (selectionPsiRecovered A t).re

/-- The rest part of `zerosWeightedCount`, by the same recipe. -/
def selectionRestWeightedPart (A : ZeroSelection) (x : ℝ) : ℝ :=
  (Real.log x)⁻¹ * (selectionRestPsiRecovered A x).re
    - ∫ t in (2 : ℝ)..x, (-t⁻¹ / Real.log t ^ 2) * (selectionRestPsiRecovered A t).re

/-- **Unconditional.**  Exact split of `zerosWeightedCount` for every `x ≥ 2`.  The integral
splits by `intervalIntegral.integral_add`; the integrability of each floor-step piece is the
already-proved measure-theoretic lemma `intervalIntegrable_kernel_mul_floor_comp`, so nothing
here is assumed. -/
theorem selection_weighted_count_rest_decomposition
    {x : ℝ} (hx : 2 ≤ x) (A : ZeroSelection) :
    RhGap.zerosWeightedCount x
      = selectionWeightedPart A x + selectionRestWeightedPart A x := by
  have hKcont : ContinuousOn (fun t : ℝ => -t⁻¹ / Real.log t ^ 2) (Set.Icc (2 : ℝ) x) :=
    RhGap.offlineOrbitWeightedKernel_continuousOn hx
  have hFo : IntervalIntegrable
      (fun t => (-t⁻¹ / Real.log t ^ 2) * (selectionPsiRecovered A t).re) volume 2 x :=
    RhGap.intervalIntegrable_kernel_mul_floor_comp hx
      (fun n => (selectionPrimitivePart A ((n : ℕ) + 1)
        - selectionPrimitivePart A (n : ℕ)).re)
      (fun t => -t⁻¹ / Real.log t ^ 2) hKcont
  have hFr : IntervalIntegrable
      (fun t => (-t⁻¹ / Real.log t ^ 2) * (selectionRestPsiRecovered A t).re) volume 2 x :=
    RhGap.intervalIntegrable_kernel_mul_floor_comp hx
      (fun n => (selectionRestPrimitivePart A ((n : ℕ) + 1)
        - selectionRestPrimitivePart A (n : ℕ)).re)
      (fun t => -t⁻¹ / Real.log t ^ 2) hKcont
  have hcongr : Set.EqOn
      (fun t => (-t⁻¹ / Real.log t ^ 2) * (RhGap.psiRecoveredFromZeros t).re)
      (fun t => (-t⁻¹ / Real.log t ^ 2) *
          ((selectionPsiRecovered A t).re + (selectionRestPsiRecovered A t).re))
      (Set.uIcc (2 : ℝ) x) := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    simp only [selection_psi_rest_decomposition ht.1 A, Complex.add_re]
  have hintcongr :
      (∫ t in (2 : ℝ)..x, (-t⁻¹ / Real.log t ^ 2) * (RhGap.psiRecoveredFromZeros t).re)
        = ∫ t in (2 : ℝ)..x, (-t⁻¹ / Real.log t ^ 2) *
            ((selectionPsiRecovered A t).re + (selectionRestPsiRecovered A t).re) :=
    intervalIntegral.integral_congr hcongr
  have hintadd :
      (∫ t in (2 : ℝ)..x, (-t⁻¹ / Real.log t ^ 2) *
          ((selectionPsiRecovered A t).re + (selectionRestPsiRecovered A t).re))
        = (∫ t in (2 : ℝ)..x, (-t⁻¹ / Real.log t ^ 2) * (selectionPsiRecovered A t).re)
          + (∫ t in (2 : ℝ)..x, (-t⁻¹ / Real.log t ^ 2)
              * (selectionRestPsiRecovered A t).re) := by
    rw [← intervalIntegral.integral_add hFo hFr]
    exact intervalIntegral.integral_congr (fun t _ => by ring)
  have hre : (RhGap.psiRecoveredFromZeros x).re
      = (selectionPsiRecovered A x).re + (selectionRestPsiRecovered A x).re := by
    rw [selection_psi_rest_decomposition hx A, Complex.add_re]
  show RhGap.PiMangoldtFromZeros x = _
  unfold RhGap.PiMangoldtFromZeros selectionWeightedPart selectionRestWeightedPart
  rw [hre, hintcongr, hintadd]
  ring

/-! ## 6. Möbius / prime-count stage -/

/-- **Unconditional.**  Exact split of the reconstructed real prime count for every `x ≥ 2`.
The Möbius inversion is a finite sum, so the split propagates by pure distributivity. -/
theorem selection_prime_count_rest_decomposition
    {x : ℝ} (hx : 2 ≤ x) (A : ZeroSelection) :
    RhGap.zerosPrimeCountReal x
      =
    (∑ m ∈ Finset.Icc 1 (RhGap.canonicalPiCutoff x),
        ((ArithmeticFunction.moebius m : ℝ) / m) *
          selectionWeightedPart A (x ^ (1 / (m : ℝ) : ℝ)))
      +
    (∑ m ∈ Finset.Icc 1 (RhGap.canonicalPiCutoff x),
        ((ArithmeticFunction.moebius m : ℝ) / m) *
          selectionRestWeightedPart A (x ^ (1 / (m : ℝ) : ℝ))) :=
  RhGap.zerosPrimeCountReal_orbit_rest_of_weighted_split
    (selectionWeightedPart A) (selectionRestWeightedPart A)
    (fun _ hm => selection_weighted_count_rest_decomposition
      (RhGap.rpow_one_div_ge_two_of_mem_canonical_cutoff hx hm) A)

/-! ## 7. Reuse certificates — the historic orbit objects ARE instances

No new competing object is introduced.  Each Round 25 M.39 object is definitionally the
`A := offlineZeroOrbitFinset hzero` instance of the generic object above. -/

theorem offlineOrbitPrimitivePart_eq_selection
    {ρ : ℂ} (hzero : RhGap.IsNontrivialZetaZero ρ) (x : ℝ) :
    RhGap.offlineOrbitPrimitivePart hzero x
      = selectionPrimitivePart (RhGap.offlineZeroOrbitFinset hzero) x := rfl

theorem offlineRestPrimitivePart_eq_selection
    {ρ : ℂ} (hzero : RhGap.IsNontrivialZetaZero ρ) (x : ℝ) :
    RhGap.offlineRestPrimitivePart hzero x
      = selectionRestPrimitivePart (RhGap.offlineZeroOrbitFinset hzero) x := rfl

theorem offlineOrbitPsiRecovered_eq_selection
    {ρ : ℂ} (hzero : RhGap.IsNontrivialZetaZero ρ) (t : ℝ) :
    RhGap.offlineOrbitPsiRecovered hzero t
      = selectionPsiRecovered (RhGap.offlineZeroOrbitFinset hzero) t := rfl

theorem offlineRestPsiRecovered_eq_selection
    {ρ : ℂ} (hzero : RhGap.IsNontrivialZetaZero ρ) (t : ℝ) :
    RhGap.offlineRestPsiRecovered hzero t
      = selectionRestPsiRecovered (RhGap.offlineZeroOrbitFinset hzero) t := rfl

theorem offlineOrbitWeightedPart_eq_selection
    {ρ : ℂ} (hzero : RhGap.IsNontrivialZetaZero ρ) (x : ℝ) :
    RhGap.offlineOrbitWeightedPart hzero x
      = selectionWeightedPart (RhGap.offlineZeroOrbitFinset hzero) x := rfl

theorem offlineRestWeightedPart_eq_selection
    {ρ : ℂ} (hzero : RhGap.IsNontrivialZetaZero ρ) (x : ℝ) :
    RhGap.offlineRestWeightedPart hzero x
      = selectionRestWeightedPart (RhGap.offlineZeroOrbitFinset hzero) x := rfl

/-- The Round 25 terminal orbit statement is recovered verbatim from the generic chain. -/
theorem offlineOrbit_prime_count_decomposition_is_selection_instance
    {x : ℝ} (hx : 2 ≤ x) {ρ : ℂ} (hzero : RhGap.IsNontrivialZetaZero ρ) :
    RhGap.zerosPrimeCountReal x
      =
    (∑ m ∈ Finset.Icc 1 (RhGap.canonicalPiCutoff x),
        ((ArithmeticFunction.moebius m : ℝ) / m) *
          RhGap.offlineOrbitWeightedPart hzero (x ^ (1 / (m : ℝ) : ℝ)))
      +
    (∑ m ∈ Finset.Icc 1 (RhGap.canonicalPiCutoff x),
        ((ArithmeticFunction.moebius m : ℝ) / m) *
          RhGap.offlineRestWeightedPart hzero (x ^ (1 / (m : ℝ) : ℝ))) :=
  selection_prime_count_rest_decomposition hx (RhGap.offlineZeroOrbitFinset hzero)

/-! ## 8. Membership certificate: the selection part genuinely reads its members -/

/-- **Non-vacuity certificate.**  On a two-element selection the selection part is literally the
sum of the two named members' residue terms.  Nothing is averaged away before this point. -/
theorem selectionPrimitivePart_pair
    (a b : {ρ' : ℂ // RhGap.IsNontrivialZetaZero ρ'}) (hab : a ≠ b) (x : ℝ) :
    selectionPrimitivePart {a, b} x
      = (x : ℂ) * (RhGap.nontrivialZeroResidueTerm x a
          + RhGap.nontrivialZeroResidueTerm x b) := by
  unfold selectionPrimitivePart
  rw [Finset.sum_pair hab]

#print axioms RhGap.ScientificRebuild20260829.selection_rest_tsum_decomposition
#print axioms RhGap.ScientificRebuild20260829.selection_primitive_rest_decomposition
#print axioms RhGap.ScientificRebuild20260829.selection_psi_rest_decomposition
#print axioms RhGap.ScientificRebuild20260829.selection_weighted_count_rest_decomposition
#print axioms RhGap.ScientificRebuild20260829.selection_prime_count_rest_decomposition
open RhGap.ScientificRebuild20260829 in
#print axioms offlineOrbit_prime_count_decomposition_is_selection_instance
#print axioms RhGap.ScientificRebuild20260829.selectionPrimitivePart_pair

end RhGap.ScientificRebuild20260829
