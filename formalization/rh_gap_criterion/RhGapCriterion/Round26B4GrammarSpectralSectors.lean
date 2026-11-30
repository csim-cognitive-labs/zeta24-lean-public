/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.Round26M57ScaleInjectionEnergy
import RhGapCriterion.Round25M52MellinHolomorphy
import RhGapCriterion.Round25M53MellinZetaIdentity
import RhGapCriterion.ZetaPerronResidueInterface
import RhGapCriterion.ZetaZeroHeightTruncation

/-!
# Tour 26-B4 — linear grammar spectral sectors

This module builds the linear, pre-energy grammar sectorization requested for Tour 26-B4.
The unconditional part is intentionally finite and exact: primes are partitioned by the
four `Transform6` classes, the sectorized prime counts and `theta` sectors recombine to the
canonical objects, and the scale-four `theta` defect recomposes linearly before any square or
pair class is introduced.

The genuinely new analytic continuation of each grammar sector is not assumed here.  The
module therefore also exposes a small local meromorphic-continuation interface and proves the
finite residue transport theorem under that explicit interface.
-/

noncomputable section

open Finset MeasureTheory Real Complex Asymptotics Filter
open scoped BigOperators Interval Topology

namespace RhGap

/-! ## 1. Linear grammar class of a prime value -/

theorem card_Transform6 : Fintype.card Transform6 = 4 := by
  decide

theorem card_Transform6_prod : Fintype.card (Transform6 × Transform6) = 16 := by
  decide

/-- Grammar class attached directly to an integer value `q`.  For a prime value, the
successor state is obtained from the prime-counting function. -/
def grammarClassOfPrimeValue (q : ℕ) : Transform6 :=
  transformOf (q % 6) (p (piCount q) % 6)

/-- On a canonical prime value `p n`, value-based classification recovers the program's
linear transition `p n → p (n+1)`. -/
theorem grammarClassOfPrimeValue_p (n : ℕ) :
    grammarClassOfPrimeValue (p n)
      =
    transformOf (p n % 6) (p (n + 1) % 6) := by
  unfold grammarClassOfPrimeValue
  rw [piCount_p n]

/-! ## 2. Grammar prime indicators and exact recomposition of `piReal` -/

/-- Indicator of primes in a fixed linear grammar class. -/
noncomputable def grammarPrimeIndicator
    (τ : Transform6) (q : ℕ) : ℝ :=
  if q.Prime ∧ grammarClassOfPrimeValue q = τ then 1 else 0

theorem sum_grammarPrimeIndicator_eq_primeIndicator (q : ℕ) :
    ∑ τ : Transform6, grammarPrimeIndicator τ q
      =
    primeIndicator q := by
  classical
  by_cases hq : q.Prime
  · unfold grammarPrimeIndicator primeIndicator
    simp only [hq, true_and, if_true]
    rw [Finset.sum_eq_single (grammarClassOfPrimeValue q)]
    · simp
    · intro τ _ hτ
      simp [hτ.symm]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ _))
  · unfold grammarPrimeIndicator primeIndicator
    simp [hq]

/-! ### B4b3 finite reduction of the four transition sectors -/

theorem grammarPotentialV2_prime_eq_zero_iff
    {n : ℕ} (hn : 2 ≤ n) :
    (grammarPotentialV2 (p n % 6) : ℝ) = 0
      ↔ p n % 6 = 1 := by
  rcases prime_mod6_state hn with h | h <;>
    simp [h, grammarPotentialV2]

theorem grammarPotentialV2_prime_eq_one_iff
    {n : ℕ} (hn : 2 ≤ n) :
    (grammarPotentialV2 (p n % 6) : ℝ) = 1
      ↔ p n % 6 = 5 := by
  rcases prime_mod6_state hn with h | h <;>
    simp [h, grammarPotentialV2]

/-- Indicator of the realized `Transform6` edge at prime index `n`.
This is the index-side form of `grammarPrimeIndicator`; it introduces no new grammar. -/
noncomputable def grammarTransformIndicator
    (τ : Transform6) (n : ℕ) : ℝ :=
  if transformOf (p n % 6) (p (n + 1) % 6) = τ then 1 else 0

theorem grammarTransformIndicator_tau11_eq
    {n : ℕ} (hn : 2 ≤ n) :
    grammarTransformIndicator Transform6.tau11 n
      =
    (1 - (grammarPotentialV2 (p n % 6) : ℝ))
      * (1 - (grammarPotentialV2 (p (n + 1) % 6) : ℝ)) := by
  have hs := prime_mod6_state hn
  have ht := prime_mod6_state (show 2 ≤ n + 1 by omega)
  rcases hs with hs | hs <;> rcases ht with ht | ht <;>
    simp [grammarTransformIndicator, transformOf, grammarPotentialV2, hs, ht]

theorem grammarTransformIndicator_tau15_eq
    {n : ℕ} (hn : 2 ≤ n) :
    grammarTransformIndicator Transform6.tau15 n
      =
    (1 - (grammarPotentialV2 (p n % 6) : ℝ))
      * (grammarPotentialV2 (p (n + 1) % 6) : ℝ) := by
  have hs := prime_mod6_state hn
  have ht := prime_mod6_state (show 2 ≤ n + 1 by omega)
  rcases hs with hs | hs <;> rcases ht with ht | ht <;>
    simp [grammarTransformIndicator, transformOf, grammarPotentialV2, hs, ht]

theorem grammarTransformIndicator_tau51_eq
    {n : ℕ} (hn : 2 ≤ n) :
    grammarTransformIndicator Transform6.tau51 n
      =
    (grammarPotentialV2 (p n % 6) : ℝ)
      * (1 - (grammarPotentialV2 (p (n + 1) % 6) : ℝ)) := by
  have hs := prime_mod6_state hn
  have ht := prime_mod6_state (show 2 ≤ n + 1 by omega)
  rcases hs with hs | hs <;> rcases ht with ht | ht <;>
    simp [grammarTransformIndicator, transformOf, grammarPotentialV2, hs, ht]

theorem grammarTransformIndicator_tau55_eq
    {n : ℕ} (hn : 2 ≤ n) :
    grammarTransformIndicator Transform6.tau55 n
      =
    (grammarPotentialV2 (p n % 6) : ℝ)
      * (grammarPotentialV2 (p (n + 1) % 6) : ℝ) := by
  have hs := prime_mod6_state hn
  have ht := prime_mod6_state (show 2 ≤ n + 1 by omega)
  rcases hs with hs | hs <;> rcases ht with ht | ht <;>
    simp [grammarTransformIndicator, transformOf, grammarPotentialV2, hs, ht]

theorem grammar_tau15_sub_tau51_eq_potential_coboundary
    {n : ℕ} (hn : 2 ≤ n) :
    grammarTransformIndicator Transform6.tau15 n
      -
    grammarTransformIndicator Transform6.tau51 n
      =
    (grammarPotentialV2 (p (n + 1) % 6) : ℝ)
      -
    (grammarPotentialV2 (p n % 6) : ℝ) := by
  have hs := prime_mod6_state hn
  have ht := prime_mod6_state (show 2 ≤ n + 1 by omega)
  rcases hs with hs | hs <;> rcases ht with ht | ht <;>
    simp [grammarTransformIndicator, transformOf, grammarPotentialV2, hs, ht]

theorem grammar_tau15_add_tau51_eq_cross
    {n : ℕ} (hn : 2 ≤ n) :
    grammarTransformIndicator Transform6.tau15 n
      +
    grammarTransformIndicator Transform6.tau51 n
      =
    (grammarCrossV2 (p n % 6) (p (n + 1) % 6) : ℝ) := by
  have hs := prime_mod6_state hn
  have ht := prime_mod6_state (show 2 ≤ n + 1 by omega)
  rcases hs with hs | hs <;> rcases ht with ht | ht <;>
    simp [grammarTransformIndicator, transformOf, grammarCrossV2, hs, ht]

theorem grammar_tau15_eq_cross_add_coboundary_half
    {n : ℕ} (hn : 2 ≤ n) :
    grammarTransformIndicator Transform6.tau15 n
      =
    ((grammarCrossV2 (p n % 6) (p (n + 1) % 6) : ℝ)
        + ((grammarPotentialV2 (p (n + 1) % 6) : ℝ)
            - (grammarPotentialV2 (p n % 6) : ℝ))) / 2 := by
  have hsub := grammar_tau15_sub_tau51_eq_potential_coboundary hn
  have hadd := grammar_tau15_add_tau51_eq_cross hn
  linarith

theorem grammar_tau51_eq_cross_sub_coboundary_half
    {n : ℕ} (hn : 2 ≤ n) :
    grammarTransformIndicator Transform6.tau51 n
      =
    ((grammarCrossV2 (p n % 6) (p (n + 1) % 6) : ℝ)
        - ((grammarPotentialV2 (p (n + 1) % 6) : ℝ)
            - (grammarPotentialV2 (p n % 6) : ℝ))) / 2 := by
  have hsub := grammar_tau15_sub_tau51_eq_potential_coboundary hn
  have hadd := grammar_tau15_add_tau51_eq_cross hn
  linarith

theorem grammar_tau11_add_tau15_eq_one_sub_potential
    {n : ℕ} (hn : 2 ≤ n) :
    grammarTransformIndicator Transform6.tau11 n
      +
    grammarTransformIndicator Transform6.tau15 n
      =
    1 - (grammarPotentialV2 (p n % 6) : ℝ) := by
  have hs := prime_mod6_state hn
  have ht := prime_mod6_state (show 2 ≤ n + 1 by omega)
  rcases hs with hs | hs <;> rcases ht with ht | ht <;>
    simp [grammarTransformIndicator, transformOf, grammarPotentialV2, hs, ht]

theorem grammar_tau51_add_tau55_eq_potential
    {n : ℕ} (hn : 2 ≤ n) :
    grammarTransformIndicator Transform6.tau51 n
      +
    grammarTransformIndicator Transform6.tau55 n
      =
    (grammarPotentialV2 (p n % 6) : ℝ) := by
  have hs := prime_mod6_state hn
  have ht := prime_mod6_state (show 2 ≤ n + 1 by omega)
  rcases hs with hs | hs <;> rcases ht with ht | ht <;>
    simp [grammarTransformIndicator, transformOf, grammarPotentialV2, hs, ht]

theorem four_transform_indicators_basis_decomposition
    {n : ℕ} (hn : 2 ≤ n) :
    grammarTransformIndicator Transform6.tau15 n
        =
      ((grammarCrossV2 (p n % 6) (p (n + 1) % 6) : ℝ)
          + ((grammarPotentialV2 (p (n + 1) % 6) : ℝ)
              - (grammarPotentialV2 (p n % 6) : ℝ))) / 2
    ∧
    grammarTransformIndicator Transform6.tau51 n
        =
      ((grammarCrossV2 (p n % 6) (p (n + 1) % 6) : ℝ)
          - ((grammarPotentialV2 (p (n + 1) % 6) : ℝ)
              - (grammarPotentialV2 (p n % 6) : ℝ))) / 2
    ∧
    grammarTransformIndicator Transform6.tau11 n
        =
      1 - (grammarPotentialV2 (p n % 6) : ℝ)
        -
      ((grammarCrossV2 (p n % 6) (p (n + 1) % 6) : ℝ)
          + ((grammarPotentialV2 (p (n + 1) % 6) : ℝ)
              - (grammarPotentialV2 (p n % 6) : ℝ))) / 2
    ∧
    grammarTransformIndicator Transform6.tau55 n
        =
      (grammarPotentialV2 (p n % 6) : ℝ)
        -
      ((grammarCrossV2 (p n % 6) (p (n + 1) % 6) : ℝ)
          - ((grammarPotentialV2 (p (n + 1) % 6) : ℝ)
              - (grammarPotentialV2 (p n % 6) : ℝ))) / 2 := by
  refine ⟨grammar_tau15_eq_cross_add_coboundary_half hn,
    grammar_tau51_eq_cross_sub_coboundary_half hn, ?_, ?_⟩
  · have hrow := grammar_tau11_add_tau15_eq_one_sub_potential hn
    have h15 := grammar_tau15_eq_cross_add_coboundary_half hn
    linarith
  · have hrow := grammar_tau51_add_tau55_eq_potential hn
    have h51 := grammar_tau51_eq_cross_sub_coboundary_half hn
    linarith

theorem grammarPrimeIndicator_at_p
    (τ : Transform6) (n : ℕ) :
    grammarPrimeIndicator τ (p n)
      =
    grammarTransformIndicator τ n := by
  simp [grammarPrimeIndicator, grammarTransformIndicator,
    p_prime n, grammarClassOfPrimeValue_p n]

/-- Prime-only Dirichlet representation of a grammar sector.  This is an Abel/Dirichlet
coordinate for the already-defined `grammarThetaSector`, not a new spectral channel. -/
noncomputable def grammarSectorPrimeDirichlet
    (τ : Transform6) (s : ℂ) : ℂ :=
  ∑' n : ℕ,
    (grammarTransformIndicator τ n : ℂ)
      * (Real.log (p n : ℝ) : ℂ)
      * (p n : ℂ) ^ (-s)

theorem p_index_le_prime_value (n : ℕ) :
    n ≤ p n :=
  le_p n

theorem grammarTransformIndicator_abs_le_one
    (τ : Transform6) (n : ℕ) :
    |grammarTransformIndicator τ n| ≤ 1 := by
  by_cases h : transformOf (p n % 6) (p (n + 1) % 6) = τ <;>
    simp [grammarTransformIndicator, h]

theorem grammarCrossV2_abs_le_one (s t : ℕ) :
    |(grammarCrossV2 s t : ℝ)| ≤ 1 := by
  by_cases h : s = t <;>
    simp [grammarCrossV2, h]

theorem sum_grammarTransformIndicator_eq_one (n : ℕ) :
    ∑ τ : Transform6, grammarTransformIndicator τ n = 1 := by
  classical
  unfold grammarTransformIndicator
  rw [Finset.sum_eq_single (transformOf (p n % 6) (p (n + 1) % 6))]
  · simp
  · intro τ _ hτ
    simp [hτ.symm]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ _))

theorem grammarSectorPrimeDirichlet_summable_re_gt_one
    (τ : Transform6) {s : ℂ} (hs : 1 < s.re) :
    Summable
      (fun n : ℕ =>
        (grammarTransformIndicator τ n : ℂ)
          * (Real.log (p n : ℝ) : ℂ)
          * (p n : ℂ) ^ (-s)) := by
  set δ : ℝ := (s.re - 1) / 2 with hδdef
  have hδpos : 0 < δ := by
    rw [hδdef]
    linarith
  set α : ℝ := (s.re + 1) / 2 with hαdef
  have hαgt : 1 < α := by
    rw [hαdef]
    linarith
  have hnegα : -α < -1 := by linarith
  have hsummable :
      Summable (fun n : ℕ => (1 / δ) * (n : ℝ) ^ (-α)) :=
    (Real.summable_nat_rpow.mpr hnegα).mul_left (1 / δ)
  refine Summable.of_norm_bounded_eventually_nat hsummable ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hpn_nat : n ≤ p n := p_index_le_prime_value n
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn
  have hpn_pos_nat : 0 < p n := (p_prime n).pos
  have hpn_pos : 0 < (p n : ℝ) := by exact_mod_cast hpn_pos_nat
  have hpn_ge_n : (n : ℝ) ≤ (p n : ℝ) := by exact_mod_cast hpn_nat
  have hlog_nonneg : 0 ≤ Real.log (p n : ℝ) :=
    Real.log_nonneg (by
      exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) (two_le_p n)))
  have hpow_nonneg : 0 ≤ (p n : ℝ) ^ (-s.re) :=
    (Real.rpow_pos_of_pos hpn_pos _).le
  have hind_abs := grammarTransformIndicator_abs_le_one τ n
  have hnorm_eq :
      ‖(grammarTransformIndicator τ n : ℂ)
          * (Real.log (p n : ℝ) : ℂ)
          * (p n : ℂ) ^ (-s)‖
        =
      |grammarTransformIndicator τ n|
        * Real.log (p n : ℝ)
        * (p n : ℝ) ^ (-s.re) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_real, Real.norm_eq_abs, norm_natCast_cpow_of_pos hpn_pos_nat]
    rw [abs_of_nonneg hlog_nonneg]
    simp
  have hterm_le :
      ‖(grammarTransformIndicator τ n : ℂ)
          * (Real.log (p n : ℝ) : ℂ)
          * (p n : ℂ) ^ (-s)‖
        ≤
      Real.log (p n : ℝ) * (p n : ℝ) ^ (-s.re) := by
    rw [hnorm_eq]
    nlinarith [mul_le_mul_of_nonneg_right hind_abs
      (mul_nonneg hlog_nonneg hpow_nonneg)]
  have hlog_le :
      Real.log (p n : ℝ) ≤ (1 / δ) * (p n : ℝ) ^ δ := by
    have h := Real.log_le_rpow_div hpn_pos.le hδpos
    calc
      Real.log (p n : ℝ) ≤ (p n : ℝ) ^ δ / δ := h
      _ = (1 / δ) * (p n : ℝ) ^ δ := by ring
  have hcombine :
      Real.log (p n : ℝ) * (p n : ℝ) ^ (-s.re)
        ≤
      (1 / δ) * (p n : ℝ) ^ (-α) := by
    calc
      Real.log (p n : ℝ) * (p n : ℝ) ^ (-s.re)
          ≤ ((1 / δ) * (p n : ℝ) ^ δ) * (p n : ℝ) ^ (-s.re) := by
            exact mul_le_mul_of_nonneg_right hlog_le hpow_nonneg
      _ = (1 / δ) * (p n : ℝ) ^ (δ + (-s.re)) := by
            rw [show ((1 / δ) * (p n : ℝ) ^ δ) * (p n : ℝ) ^ (-s.re)
                = (1 / δ) * ((p n : ℝ) ^ δ * (p n : ℝ) ^ (-s.re)) by ring]
            rw [← Real.rpow_add hpn_pos]
      _ = (1 / δ) * (p n : ℝ) ^ (-α) := by
            rw [hδdef, hαdef]
            ring_nf
  have hmono_pow :
      (p n : ℝ) ^ (-α) ≤ (n : ℝ) ^ (-α) := by
    exact Real.rpow_le_rpow_of_nonpos hnpos hpn_ge_n (by linarith)
  have hcoef_nonneg : 0 ≤ 1 / δ := by positivity
  calc
    ‖(grammarTransformIndicator τ n : ℂ)
        * (Real.log (p n : ℝ) : ℂ)
        * (p n : ℂ) ^ (-s)‖
        ≤ Real.log (p n : ℝ) * (p n : ℝ) ^ (-s.re) := hterm_le
    _ ≤ (1 / δ) * (p n : ℝ) ^ (-α) := hcombine
    _ ≤ (1 / δ) * (n : ℝ) ^ (-α) :=
        mul_le_mul_of_nonneg_left hmono_pow hcoef_nonneg

/-- Canonical prime Dirichlet weight used by the grammar-sector Abel coordinate. -/
noncomputable def primeDirichletWeight (s : ℂ) (n : ℕ) : ℂ :=
  (Real.log (p n : ℝ) : ℂ) * (p n : ℂ) ^ (-s)

theorem grammarSectorPrimeDirichlet_eq_tsum_weight
    (τ : Transform6) (s : ℂ) :
    grammarSectorPrimeDirichlet τ s
      =
    ∑' n : ℕ, (grammarTransformIndicator τ n : ℂ) * primeDirichletWeight s n := by
  simp [grammarSectorPrimeDirichlet, primeDirichletWeight, mul_assoc]

theorem primeDirichletWeight_summable_re_gt_one
    {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ => primeDirichletWeight s n) := by
  have hsector :
      ∀ τ : Transform6,
        Summable (fun n : ℕ =>
          (grammarTransformIndicator τ n : ℂ) * primeDirichletWeight s n) := by
    intro τ
    simpa [primeDirichletWeight, mul_assoc] using
      grammarSectorPrimeDirichlet_summable_re_gt_one τ hs
  have hsum :
      Summable (fun n : ℕ =>
        ∑ τ : Transform6,
          (grammarTransformIndicator τ n : ℂ) * primeDirichletWeight s n) :=
    summable_sum fun τ _ => hsector τ
  refine hsum.congr ?_
  intro n
  rw [← Finset.sum_mul]
  have hR := sum_grammarTransformIndicator_eq_one n
  have hC : (∑ τ : Transform6, (grammarTransformIndicator τ n : ℂ)) = 1 := by
    exact_mod_cast hR
  rw [hC]
  simp

/-- The finite correction from the exceptional prime indices `0,1`, before all mod-six
transition identities become available. -/
noncomputable def grammarSectorPrimeDirichletInitial
    (τ : Transform6) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.range 2,
    (grammarTransformIndicator τ n : ℂ) * primeDirichletWeight s n

/-- Tail of the sector Dirichlet series, starting at `n=2`. -/
noncomputable def grammarSectorPrimeDirichletTail
    (τ : Transform6) (s : ℂ) : ℂ :=
  ∑' n : ℕ,
    (grammarTransformIndicator τ (n + 2) : ℂ) * primeDirichletWeight s (n + 2)

theorem grammarSectorPrimeDirichlet_initial_tail_re_gt_one
    (τ : Transform6) {s : ℂ} (hs : 1 < s.re) :
    grammarSectorPrimeDirichlet τ s
      =
    grammarSectorPrimeDirichletInitial τ s
      + grammarSectorPrimeDirichletTail τ s := by
  have hsum := grammarSectorPrimeDirichlet_summable_re_gt_one τ hs
  unfold grammarSectorPrimeDirichlet grammarSectorPrimeDirichletInitial
    grammarSectorPrimeDirichletTail primeDirichletWeight
  rw [← hsum.sum_add_tsum_nat_add 2]
  simp [mul_assoc]

theorem grammarSectorPrimeDirichletInitial_explicit
    (τ : Transform6) (s : ℂ) :
    grammarSectorPrimeDirichletInitial τ s
      =
    (grammarTransformIndicator τ 0 : ℂ) * primeDirichletWeight s 0
      + (grammarTransformIndicator τ 1 : ℂ) * primeDirichletWeight s 1 := by
  unfold grammarSectorPrimeDirichletInitial
  norm_num [Finset.sum_range_succ]

/-- State character induced by the canonical potential: `+1` on state `1`, `-1` on state
`5`, for all prime indices where the state is in `{1,5}`. -/
noncomputable def grammarPrimeStateChi3 (n : ℕ) : ℝ :=
  1 - 2 * (grammarPotentialV2 (p n % 6) : ℝ)

theorem grammarPrimeStateChi3_eq_one_iff
    {n : ℕ} (hn : 2 ≤ n) :
    grammarPrimeStateChi3 n = 1 ↔ p n % 6 = 1 := by
  rcases prime_mod6_state hn with h | h <;>
    simp [grammarPrimeStateChi3, grammarPotentialV2, h]

theorem grammarPrimeStateChi3_eq_neg_one_iff
    {n : ℕ} (hn : 2 ≤ n) :
    grammarPrimeStateChi3 n = -1 ↔ p n % 6 = 5 := by
  rcases prime_mod6_state hn with h | h <;>
    simp [grammarPrimeStateChi3, grammarPotentialV2, h] <;> norm_num

theorem grammarPrimeStateChi3_sq
    {n : ℕ} (hn : 2 ≤ n) :
    grammarPrimeStateChi3 n ^ 2 = 1 := by
  rcases prime_mod6_state hn with h | h <;>
    simp [grammarPrimeStateChi3, grammarPotentialV2, h] <;> norm_num

theorem grammarPrimeStateChi3_abs
    {n : ℕ} (hn : 2 ≤ n) :
    |grammarPrimeStateChi3 n| = 1 := by
  rcases prime_mod6_state hn with h | h <;>
    simp [grammarPrimeStateChi3, grammarPotentialV2, h] <;> norm_num

theorem grammarCrossV2_eq_character_correlation
    {n : ℕ} (hn : 2 ≤ n) :
    (grammarCrossV2 (p n % 6) (p (n + 1) % 6) : ℝ)
      =
    (1 - grammarPrimeStateChi3 n * grammarPrimeStateChi3 (n + 1)) / 2 := by
  have hs := prime_mod6_state hn
  have ht := prime_mod6_state (show 2 ≤ n + 1 by omega)
  rcases hs with hs | hs <;> rcases ht with ht | ht <;>
    simp [grammarCrossV2, grammarPrimeStateChi3, grammarPotentialV2, hs, ht] <;> norm_num

theorem grammarCross_weighted_character_correlation_term
    {n : ℕ} (hn : 2 ≤ n) (s : ℂ) :
    ((grammarCrossV2 (p n % 6) (p (n + 1) % 6) : ℝ) : ℂ)
        * primeDirichletWeight s n
      =
    (((1 - grammarPrimeStateChi3 n * grammarPrimeStateChi3 (n + 1)) / 2 : ℝ) : ℂ)
        * primeDirichletWeight s n := by
  rw [grammarCrossV2_eq_character_correlation hn]

theorem grammarCrossV2_eq_zero_iff_state_sign_eq
    {n : ℕ} (hn : 2 ≤ n) :
    grammarCrossV2 (p n % 6) (p (n + 1) % 6) = 0
      ↔
    grammarPrimeStateChi3 n = grammarPrimeStateChi3 (n + 1) := by
  have hs := prime_mod6_state hn
  have ht := prime_mod6_state (show 2 ≤ n + 1 by omega)
  rcases hs with hs | hs <;> rcases ht with ht | ht <;>
    simp [grammarCrossV2, grammarPrimeStateChi3, grammarPotentialV2, hs, ht] <;> norm_num

theorem grammarCrossV2_eq_one_iff_state_sign_ne
    {n : ℕ} (hn : 2 ≤ n) :
    grammarCrossV2 (p n % 6) (p (n + 1) % 6) = 1
      ↔
    grammarPrimeStateChi3 n ≠ grammarPrimeStateChi3 (n + 1) := by
  have hs := prime_mod6_state hn
  have ht := prime_mod6_state (show 2 ≤ n + 1 by omega)
  rcases hs with hs | hs <;> rcases ht with ht | ht <;>
    simp [grammarCrossV2, grammarPrimeStateChi3, grammarPotentialV2, hs, ht] <;> norm_num

theorem grammarPrimeStateChi3_mul_eq_one_iff_cross_zero
    {n : ℕ} (hn : 2 ≤ n) :
    grammarPrimeStateChi3 n * grammarPrimeStateChi3 (n + 1) = 1
      ↔
    grammarCrossV2 (p n % 6) (p (n + 1) % 6) = 0 := by
  have hs := prime_mod6_state hn
  have ht := prime_mod6_state (show 2 ≤ n + 1 by omega)
  rcases hs with hs | hs <;> rcases ht with ht | ht <;>
    simp [grammarCrossV2, grammarPrimeStateChi3, grammarPotentialV2, hs, ht] <;> norm_num

theorem grammarPrimeStateChi3_mul_eq_neg_one_iff_cross_one
    {n : ℕ} (hn : 2 ≤ n) :
    grammarPrimeStateChi3 n * grammarPrimeStateChi3 (n + 1) = -1
      ↔
    grammarCrossV2 (p n % 6) (p (n + 1) % 6) = 1 := by
  have hs := prime_mod6_state hn
  have ht := prime_mod6_state (show 2 ≤ n + 1 by omega)
  rcases hs with hs | hs <;> rcases ht with ht | ht <;>
    simp [grammarCrossV2, grammarPrimeStateChi3, grammarPotentialV2, hs, ht] <;> norm_num

/-- The exact remaining correlation series in the cross representation. -/
noncomputable def consecutivePrimeCharacterCorrelationDirichlet (s : ℂ) : ℂ :=
  ∑' n : ℕ,
    ((grammarPrimeStateChi3 (n + 2) * grammarPrimeStateChi3 (n + 3) : ℝ) : ℂ)
      * primeDirichletWeight s (n + 2)

noncomputable def globalPrimeDirichletTail (s : ℂ) : ℂ :=
  ∑' n : ℕ, primeDirichletWeight s (n + 2)

noncomputable def grammarCrossPrimeDirichletTail (s : ℂ) : ℂ :=
  ∑' n : ℕ,
    ((grammarCrossV2 (p (n + 2) % 6) (p (n + 3) % 6) : ℝ) : ℂ)
      * primeDirichletWeight s (n + 2)

theorem globalPrimeDirichletTail_summable_re_gt_one
    {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ => primeDirichletWeight s (n + 2)) := by
  exact (summable_nat_add_iff (f := fun n : ℕ => primeDirichletWeight s n) 2).mpr
    (primeDirichletWeight_summable_re_gt_one hs)

theorem consecutivePrimeCharacterCorrelation_summable_re_gt_one
    {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ =>
      ((grammarPrimeStateChi3 (n + 2) * grammarPrimeStateChi3 (n + 3) : ℝ) : ℂ)
        * primeDirichletWeight s (n + 2)) := by
  have hnorm :
      Summable (fun n : ℕ => ‖primeDirichletWeight s n‖) :=
    (primeDirichletWeight_summable_re_gt_one hs).norm
  have hshift :
      Summable (fun n : ℕ => ‖primeDirichletWeight s (n + 2)‖) :=
    (summable_nat_add_iff (f := fun n : ℕ => ‖primeDirichletWeight s n‖) 2).mpr hnorm
  refine Summable.of_norm_bounded_eventually_nat hshift ?_
  filter_upwards [] with n
  have hcoeff :
      ‖((grammarPrimeStateChi3 (n + 2) * grammarPrimeStateChi3 (n + 3) : ℝ) : ℂ)‖
        = 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul,
      grammarPrimeStateChi3_abs (n := n + 2) (by omega),
      grammarPrimeStateChi3_abs (n := n + 3) (by omega)]
    norm_num
  rw [norm_mul, hcoeff, one_mul]

theorem grammarCrossPrimeDirichletTail_summable_re_gt_one
    {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ =>
      ((grammarCrossV2 (p (n + 2) % 6) (p (n + 3) % 6) : ℝ) : ℂ)
        * primeDirichletWeight s (n + 2)) := by
  have hnorm :
      Summable (fun n : ℕ => ‖primeDirichletWeight s n‖) :=
    (primeDirichletWeight_summable_re_gt_one hs).norm
  have hshift :
      Summable (fun n : ℕ => ‖primeDirichletWeight s (n + 2)‖) :=
    (summable_nat_add_iff (f := fun n : ℕ => ‖primeDirichletWeight s n‖) 2).mpr hnorm
  refine Summable.of_norm_bounded_eventually_nat hshift ?_
  filter_upwards [] with n
  have hcross_abs :
      |(grammarCrossV2 (p (n + 2) % 6) (p (n + 3) % 6) : ℝ)| ≤ 1 := by
    have h := grammarCrossV2_abs_le_one (p (n + 2) % 6) (p (n + 3) % 6)
    simpa using h
  have hcoeff :
      ‖((grammarCrossV2 (p (n + 2) % 6) (p (n + 3) % 6) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hcross_abs
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) hcoeff

theorem finite_cross_tail_eq_global_tail_sub_character_correlation
    (N : ℕ) (s : ℂ) :
    ∑ n ∈ Finset.range N,
      ((grammarCrossV2 (p (n + 2) % 6) (p (n + 3) % 6) : ℝ) : ℂ)
        * primeDirichletWeight s (n + 2)
      =
    (1 / 2 : ℂ)
      * ∑ n ∈ Finset.range N, primeDirichletWeight s (n + 2)
      -
    (1 / 2 : ℂ)
      * ∑ n ∈ Finset.range N,
        ((grammarPrimeStateChi3 (n + 2) * grammarPrimeStateChi3 (n + 3) : ℝ) : ℂ)
          * primeDirichletWeight s (n + 2) := by
  calc
    ∑ n ∈ Finset.range N,
      ((grammarCrossV2 (p (n + 2) % 6) (p (n + 3) % 6) : ℝ) : ℂ)
        * primeDirichletWeight s (n + 2)
        =
      ∑ n ∈ Finset.range N,
        (((1 - grammarPrimeStateChi3 (n + 2) * grammarPrimeStateChi3 (n + 3)) / 2 : ℝ) : ℂ)
          * primeDirichletWeight s (n + 2) := by
        apply Finset.sum_congr rfl
        intro n _
        exact grammarCross_weighted_character_correlation_term
          (n := n + 2) (by omega) s
    _ =
      ∑ n ∈ Finset.range N,
        ((1 / 2 : ℂ) * primeDirichletWeight s (n + 2)
          - (1 / 2 : ℂ)
              * (((grammarPrimeStateChi3 (n + 2) * grammarPrimeStateChi3 (n + 3) : ℝ) : ℂ)
                  * primeDirichletWeight s (n + 2))) := by
        apply Finset.sum_congr rfl
        intro n _
        push_cast
        ring
    _ =
      (1 / 2 : ℂ)
        * ∑ n ∈ Finset.range N, primeDirichletWeight s (n + 2)
        -
      (1 / 2 : ℂ)
        * ∑ n ∈ Finset.range N,
          ((grammarPrimeStateChi3 (n + 2) * grammarPrimeStateChi3 (n + 3) : ℝ) : ℂ)
            * primeDirichletWeight s (n + 2) := by
        rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]

theorem grammarCrossPrimeDirichletTail_eq_global_tail_sub_character_correlation_re_gt_one
    {s : ℂ} (hs : 1 < s.re) :
    grammarCrossPrimeDirichletTail s
      =
    (1 / 2 : ℂ) * globalPrimeDirichletTail s
      -
    (1 / 2 : ℂ) * consecutivePrimeCharacterCorrelationDirichlet s := by
  have hglobal := globalPrimeDirichletTail_summable_re_gt_one (s := s) hs
  have hcorr := consecutivePrimeCharacterCorrelation_summable_re_gt_one (s := s) hs
  unfold grammarCrossPrimeDirichletTail globalPrimeDirichletTail
    consecutivePrimeCharacterCorrelationDirichlet
  calc
    ∑' n : ℕ,
      ((grammarCrossV2 (p (n + 2) % 6) (p (n + 3) % 6) : ℝ) : ℂ)
        * primeDirichletWeight s (n + 2)
        =
      ∑' n : ℕ,
        ((1 / 2 : ℂ) * primeDirichletWeight s (n + 2)
          - (1 / 2 : ℂ)
              * (((grammarPrimeStateChi3 (n + 2) * grammarPrimeStateChi3 (n + 3) : ℝ) : ℂ)
                  * primeDirichletWeight s (n + 2))) := by
        apply tsum_congr
        intro n
        have hterm := grammarCross_weighted_character_correlation_term
          (n := n + 2) (by omega) s
        rw [hterm]
        push_cast
        ring
    _ =
      (∑' n : ℕ, (1 / 2 : ℂ) * primeDirichletWeight s (n + 2))
        -
      (∑' n : ℕ,
        (1 / 2 : ℂ)
          * (((grammarPrimeStateChi3 (n + 2) * grammarPrimeStateChi3 (n + 3) : ℝ) : ℂ)
              * primeDirichletWeight s (n + 2))) := by
        exact (hglobal.mul_left _).tsum_sub (hcorr.mul_left _)
    _ =
      (1 / 2 : ℂ) * (∑' n : ℕ, primeDirichletWeight s (n + 2))
        -
      (1 / 2 : ℂ)
        * (∑' n : ℕ,
          ((grammarPrimeStateChi3 (n + 2) * grammarPrimeStateChi3 (n + 3) : ℝ) : ℂ)
            * primeDirichletWeight s (n + 2)) := by
        rw [tsum_mul_left, tsum_mul_left]

/-- Dirichlet series of the oriented grammar coboundary
`φ(n+1)-φ(n)` with the same prime-only weight as the sector channels. -/
noncomputable def grammarPotentialCoboundaryDirichlet (s : ℂ) : ℂ :=
  ∑' n : ℕ,
    (((grammarPotentialV2 (p (n + 1) % 6) : ℝ)
        - (grammarPotentialV2 (p n % 6) : ℝ)) : ℂ)
      * primeDirichletWeight s n

/-- Dirichlet series of the cross-transition component with the sector weight. -/
noncomputable def grammarCrossPrimeDirichlet (s : ℂ) : ℂ :=
  ∑' n : ℕ,
    ((grammarCrossV2 (p n % 6) (p (n + 1) % 6) : ℝ) : ℂ)
      * primeDirichletWeight s n

/-- Dirichlet series of the transition residue.  This is only an auxiliary exact
coordinate for reducing the weighted cross channel through existing grammar identities. -/
noncomputable def grammarTransitionResiduePrimeDirichlet (s : ℂ) : ℂ :=
  ∑' n : ℕ,
    ((transitionResidueV2 (p n % 6) (p (n + 1) % 6) : ℝ) : ℂ)
      * primeDirichletWeight s n

theorem grammar_tau15_sub_tau51_weighted_term_eq_coboundary
    {n : ℕ} (hn : 2 ≤ n) (s : ℂ) :
    ((grammarTransformIndicator Transform6.tau15 n : ℂ)
        * primeDirichletWeight s n)
      -
    ((grammarTransformIndicator Transform6.tau51 n : ℂ)
        * primeDirichletWeight s n)
      =
    (((grammarPotentialV2 (p (n + 1) % 6) : ℝ)
        - (grammarPotentialV2 (p n % 6) : ℝ)) : ℂ)
      * primeDirichletWeight s n := by
  have h := grammar_tau15_sub_tau51_eq_potential_coboundary hn
  rw [← sub_mul]
  have hC :
      (grammarTransformIndicator Transform6.tau15 n : ℂ)
          - (grammarTransformIndicator Transform6.tau51 n : ℂ)
        =
      (((grammarPotentialV2 (p (n + 1) % 6) : ℝ)
          - (grammarPotentialV2 (p n % 6) : ℝ)) : ℂ) := by
    exact_mod_cast h
  rw [hC]

theorem grammar_tau15_add_tau51_weighted_term_eq_cross
    {n : ℕ} (hn : 2 ≤ n) (s : ℂ) :
    ((grammarTransformIndicator Transform6.tau15 n : ℂ)
        * primeDirichletWeight s n)
      +
    ((grammarTransformIndicator Transform6.tau51 n : ℂ)
        * primeDirichletWeight s n)
      =
    ((grammarCrossV2 (p n % 6) (p (n + 1) % 6) : ℝ) : ℂ)
      * primeDirichletWeight s n := by
  have h := grammar_tau15_add_tau51_eq_cross hn
  rw [← add_mul]
  have hC :
      (grammarTransformIndicator Transform6.tau15 n : ℂ)
          + (grammarTransformIndicator Transform6.tau51 n : ℂ)
        =
      ((grammarCrossV2 (p n % 6) (p (n + 1) % 6) : ℝ) : ℂ) := by
    exact_mod_cast h
  rw [hC]

theorem transition_residue_weighted_cross_coboundary_term
    {n : ℕ} (hn : 2 ≤ n) (s : ℂ) :
    ((transitionResidueV2 (p n % 6) (p (n + 1) % 6) : ℝ) : ℂ)
        * primeDirichletWeight s n
      =
    (3 : ℂ)
        * (((grammarCrossV2 (p n % 6) (p (n + 1) % 6) : ℝ) : ℂ)
            * primeDirichletWeight s n)
      +
    (((grammarPotentialV2 (p (n + 1) % 6) : ℝ)
        - (grammarPotentialV2 (p n % 6) : ℝ)) : ℂ)
        * primeDirichletWeight s n := by
  have hs := prime_mod6_state hn
  have ht := prime_mod6_state (show 2 ≤ n + 1 by omega)
  have h := transition_residue_coboundary_v2 (p n % 6) (p (n + 1) % 6) hs ht
  have hR :
      (transitionResidueV2 (p n % 6) (p (n + 1) % 6) : ℝ)
        =
      3 * (grammarCrossV2 (p n % 6) (p (n + 1) % 6) : ℝ)
        + (grammarPotentialV2 (p (n + 1) % 6) : ℝ)
        - (grammarPotentialV2 (p n % 6) : ℝ) := by
    exact_mod_cast h
  have hC :
      ((transitionResidueV2 (p n % 6) (p (n + 1) % 6) : ℝ) : ℂ)
        =
      (3 : ℂ) * ((grammarCrossV2 (p n % 6) (p (n + 1) % 6) : ℝ) : ℂ)
        + ((grammarPotentialV2 (p (n + 1) % 6) : ℝ) : ℂ)
        - ((grammarPotentialV2 (p n % 6) : ℝ) : ℂ) := by
    exact_mod_cast hR
  rw [hC]
  ring_nf

/-- Finite weighted summation by parts for a coboundary.  The infinite coboundary channel
will use this exact identity before taking limits. -/
theorem finite_weighted_coboundary_summation_by_parts
    (φ w : ℕ → ℂ) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), (φ (n + 1) - φ n) * w n
      =
    φ (N + 1) * w N - φ 0 * w 0
      + ∑ n ∈ Finset.range N, φ (n + 1) * (w n - w (n + 1)) := by
  induction N with
  | zero =>
      simp
      ring
  | succ N ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      ring

theorem finite_tau15_sub_tau51_weighted_tail_eq_coboundary
    (N : ℕ) (s : ℂ) :
    ∑ n ∈ Finset.range N,
      (((grammarTransformIndicator Transform6.tau15 (n + 2) : ℂ)
          * primeDirichletWeight s (n + 2))
        -
        ((grammarTransformIndicator Transform6.tau51 (n + 2) : ℂ)
          * primeDirichletWeight s (n + 2)))
      =
    ∑ n ∈ Finset.range N,
      (((grammarPotentialV2 (p (n + 3) % 6) : ℝ)
          - (grammarPotentialV2 (p (n + 2) % 6) : ℝ)) : ℂ)
        * primeDirichletWeight s (n + 2) := by
  apply Finset.sum_congr rfl
  intro n _
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
    grammar_tau15_sub_tau51_weighted_term_eq_coboundary
      (n := n + 2) (by omega) s

theorem finite_tau15_add_tau51_weighted_tail_eq_cross
    (N : ℕ) (s : ℂ) :
    ∑ n ∈ Finset.range N,
      (((grammarTransformIndicator Transform6.tau15 (n + 2) : ℂ)
          * primeDirichletWeight s (n + 2))
        +
        ((grammarTransformIndicator Transform6.tau51 (n + 2) : ℂ)
          * primeDirichletWeight s (n + 2)))
      =
    ∑ n ∈ Finset.range N,
      ((grammarCrossV2 (p (n + 2) % 6) (p (n + 3) % 6) : ℝ) : ℂ)
        * primeDirichletWeight s (n + 2) := by
  apply Finset.sum_congr rfl
  intro n _
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
    grammar_tau15_add_tau51_weighted_term_eq_cross
      (n := n + 2) (by omega) s

theorem finite_transition_residue_weighted_tail_eq_cross_coboundary
    (N : ℕ) (s : ℂ) :
    ∑ n ∈ Finset.range N,
      ((transitionResidueV2 (p (n + 2) % 6) (p (n + 3) % 6) : ℝ) : ℂ)
        * primeDirichletWeight s (n + 2)
      =
    ∑ n ∈ Finset.range N,
      ((3 : ℂ)
        * (((grammarCrossV2 (p (n + 2) % 6) (p (n + 3) % 6) : ℝ) : ℂ)
            * primeDirichletWeight s (n + 2))
        +
        (((grammarPotentialV2 (p (n + 3) % 6) : ℝ)
          - (grammarPotentialV2 (p (n + 2) % 6) : ℝ)) : ℂ)
            * primeDirichletWeight s (n + 2)) := by
  apply Finset.sum_congr rfl
  intro n _
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
    transition_residue_weighted_cross_coboundary_term
      (n := n + 2) (by omega) s

theorem transition_residue_weighted_cross_solved_term
    {n : ℕ} (hn : 2 ≤ n) (s : ℂ) :
    (3 : ℂ)
        * (((grammarCrossV2 (p n % 6) (p (n + 1) % 6) : ℝ) : ℂ)
            * primeDirichletWeight s n)
      =
    ((transitionResidueV2 (p n % 6) (p (n + 1) % 6) : ℝ) : ℂ)
        * primeDirichletWeight s n
      -
    (((grammarPotentialV2 (p (n + 1) % 6) : ℝ)
        - (grammarPotentialV2 (p n % 6) : ℝ)) : ℂ)
        * primeDirichletWeight s n := by
  have h := transition_residue_weighted_cross_coboundary_term hn s
  rw [h]
  ring

/-- Tail Dirichlet series of the oriented potential coboundary, starting after the exceptional
prime indices `0,1`. -/
noncomputable def grammarPotentialCoboundaryDirichletTail (s : ℂ) : ℂ :=
  ∑' n : ℕ,
    (((grammarPotentialV2 (p (n + 3) % 6) : ℝ)
        - (grammarPotentialV2 (p (n + 2) % 6) : ℝ)) : ℂ)
      * primeDirichletWeight s (n + 2)

/-- Tail Dirichlet series of `transitionResidueV2`, starting after the exceptional prime
indices `0,1`. -/
noncomputable def grammarTransitionResiduePrimeDirichletTail (s : ℂ) : ℂ :=
  ∑' n : ℕ,
    ((transitionResidueV2 (p (n + 2) % 6) (p (n + 3) % 6) : ℝ) : ℂ)
      * primeDirichletWeight s (n + 2)

theorem grammarSectorPrimeDirichlet_tail_summable_re_gt_one
    (τ : Transform6) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ =>
      (grammarTransformIndicator τ (n + 2) : ℂ) * primeDirichletWeight s (n + 2)) := by
  have h := grammarSectorPrimeDirichlet_summable_re_gt_one (τ := τ) (s := s) hs
  have hshift :=
    (summable_nat_add_iff
      (f := fun n : ℕ =>
        (grammarTransformIndicator τ n : ℂ)
          * (Real.log (p n : ℝ) : ℂ) * (p n : ℂ) ^ (-s)) 2).mpr h
  simpa [primeDirichletWeight, mul_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    using hshift

theorem grammarPotentialCoboundaryDirichletTail_summable_re_gt_one
    {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ =>
      (((grammarPotentialV2 (p (n + 3) % 6) : ℝ)
          - (grammarPotentialV2 (p (n + 2) % 6) : ℝ)) : ℂ)
        * primeDirichletWeight s (n + 2)) := by
  have h15 := grammarSectorPrimeDirichlet_tail_summable_re_gt_one
    (τ := Transform6.tau15) (s := s) hs
  have h51 := grammarSectorPrimeDirichlet_tail_summable_re_gt_one
    (τ := Transform6.tau51) (s := s) hs
  have hdiff : Summable (fun n : ℕ =>
      (grammarTransformIndicator Transform6.tau15 (n + 2) : ℂ)
          * primeDirichletWeight s (n + 2)
        -
      (grammarTransformIndicator Transform6.tau51 (n + 2) : ℂ)
          * primeDirichletWeight s (n + 2)) := h15.sub h51
  refine hdiff.congr ?_
  intro n
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
    grammar_tau15_sub_tau51_weighted_term_eq_coboundary
      (n := n + 2) (by omega) s

theorem grammarTransitionResiduePrimeDirichletTail_summable_re_gt_one
    {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ =>
      ((transitionResidueV2 (p (n + 2) % 6) (p (n + 3) % 6) : ℝ) : ℂ)
        * primeDirichletWeight s (n + 2)) := by
  have hcross := grammarCrossPrimeDirichletTail_summable_re_gt_one (s := s) hs
  have hcob := grammarPotentialCoboundaryDirichletTail_summable_re_gt_one (s := s) hs
  have hsum : Summable (fun n : ℕ =>
      (3 : ℂ)
        * (((grammarCrossV2 (p (n + 2) % 6) (p (n + 3) % 6) : ℝ) : ℂ)
            * primeDirichletWeight s (n + 2))
      +
      (((grammarPotentialV2 (p (n + 3) % 6) : ℝ)
          - (grammarPotentialV2 (p (n + 2) % 6) : ℝ)) : ℂ)
        * primeDirichletWeight s (n + 2)) :=
    (hcross.mul_left (3 : ℂ)).add hcob
  refine hsum.congr ?_
  intro n
  symm
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
    transition_residue_weighted_cross_coboundary_term
      (n := n + 2) (by omega) s

theorem grammarTransitionResiduePrimeDirichletTail_eq_cross_coboundary_re_gt_one
    {s : ℂ} (hs : 1 < s.re) :
    grammarTransitionResiduePrimeDirichletTail s
      =
    (3 : ℂ) * grammarCrossPrimeDirichletTail s
      + grammarPotentialCoboundaryDirichletTail s := by
  have hcross := grammarCrossPrimeDirichletTail_summable_re_gt_one (s := s) hs
  have hcob := grammarPotentialCoboundaryDirichletTail_summable_re_gt_one (s := s) hs
  unfold grammarTransitionResiduePrimeDirichletTail grammarCrossPrimeDirichletTail
    grammarPotentialCoboundaryDirichletTail
  calc
    ∑' n : ℕ,
      ((transitionResidueV2 (p (n + 2) % 6) (p (n + 3) % 6) : ℝ) : ℂ)
        * primeDirichletWeight s (n + 2)
        =
      ∑' n : ℕ,
        ((3 : ℂ)
          * (((grammarCrossV2 (p (n + 2) % 6) (p (n + 3) % 6) : ℝ) : ℂ)
              * primeDirichletWeight s (n + 2))
        +
        (((grammarPotentialV2 (p (n + 3) % 6) : ℝ)
            - (grammarPotentialV2 (p (n + 2) % 6) : ℝ)) : ℂ)
          * primeDirichletWeight s (n + 2)) := by
        apply tsum_congr
        intro n
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          transition_residue_weighted_cross_coboundary_term
            (n := n + 2) (by omega) s
    _ =
      (∑' n : ℕ,
        (3 : ℂ)
          * (((grammarCrossV2 (p (n + 2) % 6) (p (n + 3) % 6) : ℝ) : ℂ)
              * primeDirichletWeight s (n + 2)))
      +
      (∑' n : ℕ,
        (((grammarPotentialV2 (p (n + 3) % 6) : ℝ)
            - (grammarPotentialV2 (p (n + 2) % 6) : ℝ)) : ℂ)
          * primeDirichletWeight s (n + 2)) := by
        exact (hcross.mul_left (3 : ℂ)).tsum_add hcob
    _ =
      (3 : ℂ) * (∑' n : ℕ,
        ((grammarCrossV2 (p (n + 2) % 6) (p (n + 3) % 6) : ℝ) : ℂ)
          * primeDirichletWeight s (n + 2))
      +
      (∑' n : ℕ,
        (((grammarPotentialV2 (p (n + 3) % 6) : ℝ)
            - (grammarPotentialV2 (p (n + 2) % 6) : ℝ)) : ℂ)
          * primeDirichletWeight s (n + 2)) := by
        rw [tsum_mul_left]

theorem grammarCrossPrimeDirichletTail_eq_transition_sub_coboundary_re_gt_one
    {s : ℂ} (hs : 1 < s.re) :
    grammarCrossPrimeDirichletTail s
      =
    ((1 : ℂ) / 3)
      * (grammarTransitionResiduePrimeDirichletTail s
        - grammarPotentialCoboundaryDirichletTail s) := by
  have h :=
    grammarTransitionResiduePrimeDirichletTail_eq_cross_coboundary_re_gt_one
      (s := s) hs
  rw [h]
  ring

theorem transformation_conditioned_increment_weighted_cross_identity
    {n : ℕ} (hn : 2 ≤ n) (w : ℂ) :
    ∃ k : ℤ,
      ((3 * (grammarCrossV2 (p n % 6) (p (n + 1) % 6) : ℝ) : ℝ) : ℂ) * w
        =
      (((Tmode (n + 1) - Tmode n : ℝ) : ℂ) * w)
        - (((6 * (k : ℝ) : ℝ) : ℂ) * w)
        + ((Real.log (p n : ℝ) : ℂ) * w)
        -
      ((((grammarPotentialV2 (p (n + 1) % 6) : ℝ)
          - (grammarPotentialV2 (p n % 6) : ℝ)) : ℂ) * w) := by
  obtain ⟨τ, k, _hτ, heq⟩ := transformation_conditioned_increment_decomposition hn
  refine ⟨k, ?_⟩
  have hreal :
      (3 * (grammarCrossV2 (p n % 6) (p (n + 1) % 6) : ℝ) : ℝ)
        =
      (Tmode (n + 1) - Tmode n)
        - (6 * (k : ℝ))
        + Real.log (p n : ℝ)
        -
      ((grammarPotentialV2 (p (n + 1) % 6) : ℝ)
          - (grammarPotentialV2 (p n % 6) : ℝ)) := by
    linarith
  have hC :
      (((3 * (grammarCrossV2 (p n % 6) (p (n + 1) % 6) : ℝ) : ℝ) : ℂ))
        =
      (((Tmode (n + 1) - Tmode n : ℝ) : ℂ)
        - ((6 * (k : ℝ) : ℝ) : ℂ)
        + (Real.log (p n : ℝ) : ℂ)
        -
      (((grammarPotentialV2 (p (n + 1) % 6) : ℝ)
          - (grammarPotentialV2 (p n % 6) : ℝ)) : ℂ)) := by
    exact_mod_cast hreal
  rw [hC]
  ring

/-! ## 3c. Linear sector-coordinate basis for residual constraints -/

/-- Total sector coordinate.  At a zero this is the global scale-four residue after true
sector continuations are constructed. -/
noncomputable def sectorGlobalCoord (v : Transform6 → ℂ) : ℂ :=
  v Transform6.tau11 + v Transform6.tau15 + v Transform6.tau51 + v Transform6.tau55

/-- Outgoing state-`5` coordinate, matching `I51 + I55 = φ_n`. -/
noncomputable def sectorStateCoord (v : Transform6 → ℂ) : ℂ :=
  v Transform6.tau51 + v Transform6.tau55

/-- Cross coordinate, matching `I15 + I51`. -/
noncomputable def sectorCrossCoord (v : Transform6 → ℂ) : ℂ :=
  v Transform6.tau15 + v Transform6.tau51

/-- Oriented coboundary coordinate, matching `I15 - I51`. -/
noncomputable def sectorCoboundaryCoord (v : Transform6 → ℂ) : ℂ :=
  v Transform6.tau15 - v Transform6.tau51

theorem sector_tau15_from_cross_coboundary (v : Transform6 → ℂ) :
    v Transform6.tau15 =
      (sectorCrossCoord v + sectorCoboundaryCoord v) / 2 := by
  unfold sectorCrossCoord sectorCoboundaryCoord
  ring

theorem sector_tau51_from_cross_coboundary (v : Transform6 → ℂ) :
    v Transform6.tau51 =
      (sectorCrossCoord v - sectorCoboundaryCoord v) / 2 := by
  unfold sectorCrossCoord sectorCoboundaryCoord
  ring

theorem sector_tau55_from_state_cross_coboundary (v : Transform6 → ℂ) :
    v Transform6.tau55 =
      sectorStateCoord v - (sectorCrossCoord v - sectorCoboundaryCoord v) / 2 := by
  unfold sectorStateCoord sectorCrossCoord sectorCoboundaryCoord
  ring

theorem sector_tau11_from_global_state_cross_coboundary (v : Transform6 → ℂ) :
    v Transform6.tau11 =
      sectorGlobalCoord v - sectorStateCoord v
        - (sectorCrossCoord v + sectorCoboundaryCoord v) / 2 := by
  unfold sectorGlobalCoord sectorStateCoord sectorCrossCoord sectorCoboundaryCoord
  ring

theorem sector_tau15_eq_tau51_of_coboundary_zero
    {v : Transform6 → ℂ}
    (hcob : sectorCoboundaryCoord v = 0) :
    v Transform6.tau15 = v Transform6.tau51 := by
  unfold sectorCoboundaryCoord at hcob
  linear_combination hcob

theorem sector_eq_of_basis_coords_eq
    {v w : Transform6 → ℂ}
    (hg : sectorGlobalCoord v = sectorGlobalCoord w)
    (hs : sectorStateCoord v = sectorStateCoord w)
    (hx : sectorCrossCoord v = sectorCrossCoord w)
    (hc : sectorCoboundaryCoord v = sectorCoboundaryCoord w) :
    v = w := by
  funext τ
  cases τ <;>
    simp [sector_tau11_from_global_state_cross_coboundary,
      sector_tau15_from_cross_coboundary,
      sector_tau51_from_cross_coboundary,
      sector_tau55_from_state_cross_coboundary, hg, hs, hx, hc]

theorem sector_eq_of_global_state_cross_eq_of_coboundary_zero
    {v w : Transform6 → ℂ}
    (hg : sectorGlobalCoord v = sectorGlobalCoord w)
    (hs : sectorStateCoord v = sectorStateCoord w)
    (hx : sectorCrossCoord v = sectorCrossCoord w)
    (hcv : sectorCoboundaryCoord v = 0)
    (hcw : sectorCoboundaryCoord w = 0) :
    v = w := by
  exact sector_eq_of_basis_coords_eq hg hs hx (by rw [hcv, hcw])

/-- Prime counting function in one grammar class. -/
noncomputable def grammarPrimeCount
    (τ : Transform6) (x : ℝ) : ℝ :=
  ∑ q ∈ Finset.Icc 0 ⌊x⌋₊, grammarPrimeIndicator τ q

theorem sum_grammarPrimeCount_eq_piReal (x : ℝ) :
    ∑ τ : Transform6, grammarPrimeCount τ x
      =
    piReal x := by
  classical
  unfold grammarPrimeCount piReal
  rw [Finset.sum_comm]
  calc
    ∑ x_1 ∈ Icc 0 ⌊x⌋₊, ∑ x_2 : Transform6, grammarPrimeIndicator x_2 x_1
        = ∑ q ∈ Icc 0 ⌊x⌋₊, primeIndicator q := by
          apply Finset.sum_congr rfl
          intro q _
          exact sum_grammarPrimeIndicator_eq_primeIndicator q
    _ = (piCount ⌊x⌋₊ : ℝ) := sum_Icc_primeIndicator_eq_piCount ⌊x⌋₊

/-! ## 3. Linear grammar sectors of `theta` -/

/-- The `theta` signal restricted to one grammar class. -/
noncomputable def grammarThetaSector
    (τ : Transform6) (x : ℝ) : ℝ :=
  ∑ q ∈ Finset.Icc 0 ⌊x⌋₊,
    Real.log (q : ℝ) * grammarPrimeIndicator τ q

/-- Value-indexed layer-cake term for one grammar theta sector. -/
noncomputable def grammarSectorMellinValueTerm
    (τ : Transform6) (s : ℂ) (q : ℕ) (x : ℝ) : ℂ :=
  if (q : ℝ) ≤ x then
    ((Real.log (q : ℝ) * grammarPrimeIndicator τ q : ℝ) : ℂ)
      * (x : ℂ) ^ (-s - 1)
  else 0

/-- Pointwise finite-support layer-cake sum for one value-indexed grammar sector. -/
theorem hasSum_indicator_grammarSector_eq_theta
    (τ : Transform6) {x : ℝ} (hx : 0 ≤ x) :
    HasSum
      (fun q : ℕ =>
        if (q : ℝ) ≤ x then
          ((Real.log (q : ℝ) * grammarPrimeIndicator τ q : ℝ) : ℂ)
        else 0)
      (grammarThetaSector τ x : ℂ) := by
  have htheta : (grammarThetaSector τ x : ℂ)
      =
    ∑ q ∈ Finset.Icc 0 ⌊x⌋₊,
      (if (q : ℝ) ≤ x then
        ((Real.log (q : ℝ) * grammarPrimeIndicator τ q : ℝ) : ℂ)
      else 0) := by
    unfold grammarThetaSector
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl (fun q hq => ?_)
    rw [Finset.mem_Icc] at hq
    have hqx : (q : ℝ) ≤ x := (Nat.le_floor_iff hx).mp hq.2
    simp [hqx]
  rw [htheta]
  have hzero : ∀ q ∉ Finset.Icc 0 ⌊x⌋₊,
      (if (q : ℝ) ≤ x then
        ((Real.log (q : ℝ) * grammarPrimeIndicator τ q : ℝ) : ℂ)
      else 0) = 0 := by
    intro q hq
    simp only [Finset.mem_Icc, Nat.zero_le, true_and, not_le] at hq
    have hxq : x < (q : ℝ) := (Nat.floor_lt hx).mp hq
    simp [not_le.mpr hxq]
  exact (hasSum_sum_of_ne_finset_zero hzero :
    HasSum _ _ (SummationFilter.unconditional ℕ))

/-- Pointwise layer-cake identity after multiplication by the Mellin kernel. -/
theorem hasSum_grammarSectorMellinValueTerm
    (τ : Transform6) (s : ℂ) {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun q : ℕ => grammarSectorMellinValueTerm τ s q x)
      ((grammarThetaSector τ x : ℂ) * (x : ℂ) ^ (-s - 1)) := by
  have hbase :=
    (hasSum_indicator_grammarSector_eq_theta τ hx).mul_right ((x : ℂ) ^ (-s - 1))
  have hfun_eq :
      (fun q : ℕ => grammarSectorMellinValueTerm τ s q x)
        =
      fun q : ℕ =>
        (if (q : ℝ) ≤ x then
          ((Real.log (q : ℝ) * grammarPrimeIndicator τ q : ℝ) : ℂ)
        else 0) * (x : ℂ) ^ (-s - 1) := by
    funext q
    unfold grammarSectorMellinValueTerm
    by_cases h : (q : ℝ) ≤ x <;> simp [h]
  rw [hfun_eq]
  exact hbase

theorem grammarSectorMellinValueTerm_integrableOn
    (τ : Transform6) (q : ℕ) {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (grammarSectorMellinValueTerm τ s q) (Set.Ioi (1 : ℝ))
      MeasureTheory.volume := by
  have heq : grammarSectorMellinValueTerm τ s q
      =
    Set.indicator (Set.Ici (q : ℝ))
      (fun x : ℝ =>
        ((Real.log (q : ℝ) * grammarPrimeIndicator τ q : ℝ) : ℂ)
          * (x : ℂ) ^ (-s - 1)) := by
    funext x
    unfold grammarSectorMellinValueTerm
    by_cases h : (q : ℝ) ≤ x <;> simp [Set.indicator, h, Set.mem_Ici]
  rw [heq, integrableOn_indicator_iff measurableSet_Ici]
  have hlt : (-s - 1).re < -1 := by
    simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
    linarith
  have hglobal :
      IntegrableOn
        (fun x : ℝ =>
          ((Real.log (q : ℝ) * grammarPrimeIndicator τ q : ℝ) : ℂ)
            * (x : ℂ) ^ (-s - 1))
        (Set.Ioi (1 : ℝ)) MeasureTheory.volume := by
    exact (integrableOn_Ioi_cpow_of_lt hlt one_pos).const_mul _
  exact IntegrableOn.mono_set hglobal Set.inter_subset_right

theorem integral_grammarSectorMellinValueTerm
    (τ : Transform6) (q : ℕ) {s : ℂ} (hs : 1 < s.re) :
    (∫ x in Set.Ioi (1 : ℝ), grammarSectorMellinValueTerm τ s q x)
      =
    ((Real.log (q : ℝ) * grammarPrimeIndicator τ q : ℝ) : ℂ)
      * ((max (q : ℝ) 1 : ℝ) : ℂ) ^ (-s) / s := by
  have heq : grammarSectorMellinValueTerm τ s q
      =
    Set.indicator (Set.Ici (q : ℝ))
      (fun x : ℝ =>
        ((Real.log (q : ℝ) * grammarPrimeIndicator τ q : ℝ) : ℂ)
          * (x : ℂ) ^ (-s - 1)) := by
    funext x
    unfold grammarSectorMellinValueTerm
    by_cases h : (q : ℝ) ≤ x <;> simp [Set.indicator, h, Set.mem_Ici]
  rw [heq, setIntegral_indicator measurableSet_Ici]
  have hsetcongr : ((Set.Ioi (1 : ℝ) ∩ Set.Ici (q : ℝ) : Set ℝ))
      =ᵐ[MeasureTheory.volume] ((Set.Ioi (1 : ℝ) ∩ Set.Ioi (q : ℝ) : Set ℝ)) :=
    Filter.EventuallyEq.inter (ae_eq_refl _) Ioi_ae_eq_Ici.symm
  rw [setIntegral_congr_set hsetcongr, Set.Ioi_inter_Ioi, max_comm,
    integral_const_mul,
    integral_Ioi_cpow_neg_s_sub_one (by linarith : (0 : ℝ) < s.re)
      (lt_of_lt_of_le one_pos (le_max_right (q : ℝ) 1))]
  ring

theorem sum_grammarThetaSector_eq_chebyshevTheta (x : ℝ) :
    ∑ τ : Transform6, grammarThetaSector τ x
      =
    Chebyshev.theta x := by
  classical
  unfold grammarThetaSector
  rw [Finset.sum_comm]
  calc
    ∑ x_1 ∈ Icc 0 ⌊x⌋₊,
          ∑ x_2 : Transform6, Real.log (x_1 : ℝ) * grammarPrimeIndicator x_2 x_1
        = ∑ q ∈ Icc 0 ⌊x⌋₊, Real.log (q : ℝ) * primeIndicator q := by
          apply Finset.sum_congr rfl
          intro q _
          rw [← Finset.mul_sum]
          congr 1
          exact sum_grammarPrimeIndicator_eq_primeIndicator q
    _ = chebyshevθ ⌊x⌋₊ := sum_Icc_log_mul_primeIndicator_eq_chebyshevθ ⌊x⌋₊
    _ = Chebyshev.theta x := chebyshevθ_floor_eq_theta x

/-! ## 4. Scale-four before squaring -/

/-- Scale-four annular `theta` sector, still linear in `Transform6`. -/
noncomputable def grammarScaleFourThetaSector
    (τ : Transform6) (t : ℝ) : ℝ :=
  grammarThetaSector τ t
    -
  grammarThetaSector τ (t / 4)

theorem sum_grammarScaleFourThetaSector (t : ℝ) :
    ∑ τ : Transform6, grammarScaleFourThetaSector τ t
      =
    Chebyshev.theta t - Chebyshev.theta (t / 4) := by
  classical
  unfold grammarScaleFourThetaSector
  rw [Finset.sum_sub_distrib]
  rw [sum_grammarThetaSector_eq_chebyshevTheta,
    sum_grammarThetaSector_eq_chebyshevTheta]

theorem thetaScaleFourDefectReal_eq_affine_sub_grammar_sectors
    (t : ℝ) :
    thetaScaleFourDefectReal t
      =
    3 * t / 4
      -
    ∑ τ : Transform6, grammarScaleFourThetaSector τ t := by
  rw [sum_grammarScaleFourThetaSector, thetaScaleFourDefectReal,
    thetaErrorReal_eq, thetaErrorReal_eq]
  ring

/-! ## 5. Dyadic Mellin blocks by grammar sector -/

/-- Mellin block of one grammar scale-four sector on the M.52 dyadic window. -/
noncomputable def grammarScaleFourSectorMellinBlock
    (τ : Transform6) (n : ℕ) (s : ℂ) : ℂ :=
  ∫ t in Real.exp (mellinDyadicU n)..(2 * Real.exp (mellinDyadicU n)),
    (grammarScaleFourThetaSector τ t : ℂ)
      * (t : ℂ) ^ (-s - 1)

/-- Mellin block of the affine term `3t/4`. -/
noncomputable def scaleFourAffineMellinBlock (n : ℕ) (s : ℂ) : ℂ :=
  ∫ t in Real.exp (mellinDyadicU n)..(2 * Real.exp (mellinDyadicU n)),
    ((3 * t / 4 : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)

/-- Mellin block of the true scale-four `theta` defect. -/
noncomputable def thetaScaleFourDefectMellinBlock (n : ℕ) (s : ℂ) : ℂ :=
  ∫ t in Real.exp (mellinDyadicU n)..(2 * Real.exp (mellinDyadicU n)),
    (thetaScaleFourDefectReal t : ℂ) * (t : ℂ) ^ (-s - 1)

/-- Linear recomposition of the dyadic Mellin block.  The integrability assumptions are the
explicit local obligations needed to pass the finite grammar sum through the compact
interval integral; no asymptotic estimate is used. -/
theorem thetaScaleFourDefectMellinBlock_eq_grammar_sum
    (n : ℕ) (s : ℂ)
    (hAffine :
      IntervalIntegrable
        (fun t : ℝ => ((3 * t / 4 : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1))
        MeasureTheory.volume
        (Real.exp (mellinDyadicU n)) (2 * Real.exp (mellinDyadicU n)))
    (hSector :
      ∀ τ : Transform6,
        IntervalIntegrable
          (fun t : ℝ =>
            (grammarScaleFourThetaSector τ t : ℂ) * (t : ℂ) ^ (-s - 1))
          MeasureTheory.volume
          (Real.exp (mellinDyadicU n)) (2 * Real.exp (mellinDyadicU n))) :
    thetaScaleFourDefectMellinBlock n s
      =
    scaleFourAffineMellinBlock n s
      -
    ∑ τ : Transform6,
      grammarScaleFourSectorMellinBlock τ n s := by
  classical
  set a := Real.exp (mellinDyadicU n)
  set b := 2 * Real.exp (mellinDyadicU n)
  have hsumInt :
      IntervalIntegrable
        (∑ τ : Transform6,
          fun t : ℝ =>
            (grammarScaleFourThetaSector τ t : ℂ) * (t : ℂ) ^ (-s - 1))
        MeasureTheory.volume a b := by
    simpa [a, b] using
      (IntervalIntegrable.sum Finset.univ (fun τ _ => hSector τ))
  have hpoint :
      (fun t : ℝ =>
          (thetaScaleFourDefectReal t : ℂ) * (t : ℂ) ^ (-s - 1))
        =
      (fun t : ℝ =>
          ((3 * t / 4 : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)
            -
          (∑ τ : Transform6,
            fun t : ℝ =>
              (grammarScaleFourThetaSector τ t : ℂ) * (t : ℂ) ^ (-s - 1)) t) := by
    funext t
    rw [thetaScaleFourDefectReal_eq_affine_sub_grammar_sectors t]
    push_cast
    rw [sub_mul, Finset.sum_mul]
    simp only [Finset.sum_apply]
  unfold thetaScaleFourDefectMellinBlock scaleFourAffineMellinBlock
    grammarScaleFourSectorMellinBlock
  rw [hpoint]
  rw [intervalIntegral.integral_sub hAffine hsumInt]
  congr 1
  calc
    ∫ x in a..b,
        (∑ τ : Transform6,
          fun t : ℝ =>
            (grammarScaleFourThetaSector τ t : ℂ) * (t : ℂ) ^ (-s - 1)) x
        =
        ∫ x in a..b,
          ∑ τ ∈ (Finset.univ : Finset Transform6),
            (grammarScaleFourThetaSector τ x : ℂ) * (x : ℂ) ^ (-s - 1) := by
          simp
    _ =
        ∑ τ ∈ (Finset.univ : Finset Transform6),
          ∫ x in a..b,
            (grammarScaleFourThetaSector τ x : ℂ) * (x : ℂ) ^ (-s - 1) := by
          exact intervalIntegral.integral_finsetSum
            (fun τ _ => by simpa [a, b] using hSector τ)
    _ =
        ∑ τ : Transform6,
          ∫ t in Real.exp (mellinDyadicU n)..2 * Real.exp (mellinDyadicU n),
            (grammarScaleFourThetaSector τ t : ℂ) * (t : ℂ) ^ (-s - 1) := by
          simp [a, b]

/-! ### Canonical dyadic sector series above the scale-four threshold -/

/-- Canonical grammar-sector Mellin series above `4`, built from the already-proved
scale-four sector blocks.  The index shift starts at the dyadic block `[4,8]`. -/
noncomputable def canonicalGrammarSectorMellin
    (τ : Transform6) (s : ℂ) : ℂ :=
  ∑' n : ℕ, grammarScaleFourSectorMellinBlock τ (n + 2) s

/-- Canonical affine Mellin series above `4`, aligned with the sector series. -/
noncomputable def canonicalScaleFourAffineMellinAboveFour (s : ℂ) : ℂ :=
  ∑' n : ℕ, scaleFourAffineMellinBlock (n + 2) s

/-- Canonical `theta` scale-four Mellin object obtained from the four grammar sectors and
the affine term, before any meromorphic continuation is asserted. -/
noncomputable def canonicalGrammarThetaScaleFourMellin (s : ℂ) : ℂ :=
  canonicalScaleFourAffineMellinAboveFour s
    - ∑ τ : Transform6, canonicalGrammarSectorMellin τ s

theorem canonicalGrammarThetaDyadicMellinBlock_eq_sector_recomposition
    (n : ℕ) (s : ℂ)
    (hAffine :
      IntervalIntegrable
        (fun t : ℝ => ((3 * t / 4 : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1))
        MeasureTheory.volume
        (Real.exp (mellinDyadicU (n + 2)))
        (2 * Real.exp (mellinDyadicU (n + 2))))
    (hSector :
      ∀ τ : Transform6,
        IntervalIntegrable
          (fun t : ℝ =>
            (grammarScaleFourThetaSector τ t : ℂ) * (t : ℂ) ^ (-s - 1))
          MeasureTheory.volume
          (Real.exp (mellinDyadicU (n + 2)))
          (2 * Real.exp (mellinDyadicU (n + 2)))) :
    thetaScaleFourDefectMellinBlock (n + 2) s
      =
    scaleFourAffineMellinBlock (n + 2) s
      -
    ∑ τ : Transform6,
      grammarScaleFourSectorMellinBlock τ (n + 2) s :=
  thetaScaleFourDefectMellinBlock_eq_grammar_sum (n + 2) s hAffine hSector

/-! ## 5b. Centered second-scale-difference recurrence (sign-corrected)

The affine term `3t/4` in `thetaScaleFourDefectReal` cancels exactly under the coefficient
combination `4*y - 5*y + 4*(y/4) = 0`, so applying the same combination to `thetaErrorReal`
isolates a "forcing" term with no affine growth. **Sign correction, reported explicitly**: the
naive guess `D(4y) = 4*D(y) - F(y)` is false — a direct compiled counter-check shows `ring`
cannot close it, and the correct identity has `+ F(y)`, verified below. -/

/-- The centered second-scale forcing term, built from this repository's own `thetaErrorReal`
(no new θ-error implementation). -/
noncomputable def thetaSecondScaleForcingReal (y : ℝ) : ℝ :=
  thetaErrorReal (4 * y) - 5 * thetaErrorReal y + 4 * thetaErrorReal (y / 4)

/-- **Corrected centered recurrence.** The affine part cancels exactly
(`4*y - 5*y + 4*(y/4) = 0`); this is why no residual affine term appears. -/
theorem thetaScaleFourDefectReal_four (y : ℝ) :
    thetaScaleFourDefectReal (4 * y)
      = 4 * thetaScaleFourDefectReal y + thetaSecondScaleForcingReal y := by
  unfold thetaScaleFourDefectReal thetaSecondScaleForcingReal
  have h4 : 4 * y / 4 = y := by ring
  rw [h4]
  ring

/-- Sector-level second-scale forcing, one grammar class at a time. -/
noncomputable def grammarSecondScaleForcing (τ : Transform6) (y : ℝ) : ℝ :=
  grammarThetaSector τ (4 * y) - 5 * grammarThetaSector τ y + 4 * grammarThetaSector τ (y / 4)

/-- **Grammatical recomposition of the forcing**, via three applications of the already-compiled
`sum_grammarThetaSector_eq_chebyshevTheta` — no sector is estimated before this recomposition. -/
theorem sum_grammarSecondScaleForcing_eq_chebyshev (y : ℝ) :
    ∑ τ : Transform6, grammarSecondScaleForcing τ y
      = Chebyshev.theta (4 * y) - 5 * Chebyshev.theta y + 4 * Chebyshev.theta (y / 4) := by
  simp only [grammarSecondScaleForcing, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, sum_grammarThetaSector_eq_chebyshevTheta]

/-- **The forcing equals an explicit signed combination of bare Chebyshev θ values** — obtained
by unfolding `thetaErrorReal x = x - θ(x)` (via the compiled bridge `chebyshevθ_floor_eq_theta`)
and using that the affine part cancels exactly. This is the exact object tested for growth below,
not an asymptotic guess. -/
theorem thetaSecondScaleForcingReal_eq_theta_combination (y : ℝ) :
    thetaSecondScaleForcingReal y
      = 5 * Chebyshev.theta y - Chebyshev.theta (4 * y) - 4 * Chebyshev.theta (y / 4) := by
  unfold thetaSecondScaleForcingReal thetaErrorReal
  rw [chebyshevθ_floor_eq_theta (4 * y), chebyshevθ_floor_eq_theta y,
    chebyshevθ_floor_eq_theta (y / 4)]
  ring

/-- The forcing, re-expressed as the negative of the grammatical sector sum, consistent with
`thetaSecondScaleForcingReal_eq_theta_combination` and
`sum_grammarSecondScaleForcing_eq_chebyshev`. -/
theorem thetaSecondScaleForcingReal_eq_neg_grammar_sum (y : ℝ) :
    thetaSecondScaleForcingReal y = -∑ τ : Transform6, grammarSecondScaleForcing τ y := by
  rw [sum_grammarSecondScaleForcing_eq_chebyshev,
    thetaSecondScaleForcingReal_eq_theta_combination]
  ring

/-- **Honest trivial (`SECOND_SCALE_FORCING_TRIVIAL_BOUND`) test.** Combining only the compiled
elementary one-sided bounds `Chebyshev.theta_le_log4_mul_x` and `Chebyshev.theta_nonneg` through
the *exact* signed combination above gives an `O(y)` upper bound — the same order as the raw
scale-four defect itself. No cancellation beyond this is claimed or proved: this is reported as
the actual, honestly-derived exponent, not an assumed improvement. -/
theorem thetaSecondScaleForcingReal_le_trivial {y : ℝ} (hy : 0 ≤ y) :
    thetaSecondScaleForcingReal y ≤ 5 * Real.log 4 * y := by
  rw [thetaSecondScaleForcingReal_eq_theta_combination]
  have h1 : Chebyshev.theta y ≤ Real.log 4 * y := Chebyshev.theta_le_log4_mul_x hy
  have h2 : 0 ≤ Chebyshev.theta (4 * y) := Chebyshev.theta_nonneg _
  have h3 : 0 ≤ Chebyshev.theta (y / 4) := Chebyshev.theta_nonneg _
  nlinarith

/-! ## 6. Scale-four `psi` Mellin continuation objects, with explicit right-half-plane identity -/

/-- Scale-four defect in the `psi` channel. -/
noncomputable def psiScaleFourDefectReal (t : ℝ) : ℝ :=
  psiErrorReal t - psiErrorReal (t / 4)

/-- Mellin transform of the `psi` scale-four defect above `4`. -/
noncomputable def psiScaleFourMellinAboveFour (s : ℂ) : ℂ :=
  ∫ t in Set.Ioi (4 : ℝ),
    (psiScaleFourDefectReal t : ℂ) * (t : ℂ) ^ (-s - 1)

/-- Boundary term over `[1,4]` in the exact scale-four change of variables. -/
noncomputable def psiScaleFourBoundaryOneToFour (s : ℂ) : ℂ :=
  ∫ t in Set.Ioc (1 : ℝ) 4,
    (psiErrorReal t : ℂ) * (t : ℂ) ^ (-s - 1)

/-! ### Unconditional `psi` Mellin input on `Re(s)>1` -/

theorem psiErrorReal_linear_bound_on_Ioi_one
    (x : ℝ) (hx : x ∈ Set.Ioi (1 : ℝ)) :
    |psiErrorReal x| ≤ (Real.log 4 + 5) * x := by
  have hxpos : 0 < x := lt_trans zero_lt_one hx
  have hψnonneg : 0 ≤ Chebyshev.psi x := Chebyshev.psi_nonneg x
  have hψub : Chebyshev.psi x ≤ (Real.log 4 + 4) * x :=
    Chebyshev.psi_le_const_mul_self hxpos.le
  unfold psiErrorReal
  calc
    |x - Chebyshev.psi x| ≤ |x| + |Chebyshev.psi x| := abs_sub _ _
    _ = x + Chebyshev.psi x := by
      rw [abs_of_pos hxpos, abs_of_nonneg hψnonneg]
    _ ≤ x + (Real.log 4 + 4) * x := by linarith
    _ = (Real.log 4 + 5) * x := by ring

lemma psiErrorMellinIntegrand_aestronglyMeasurable_restrict_Ioi_one
    (s : ℂ) :
    AEStronglyMeasurable
      (fun x : ℝ => (psiErrorReal x : ℂ) * (x : ℂ) ^ (-s - 1))
      (MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ))) := by
  have hpsi :
      AEStronglyMeasurable (fun x : ℝ => (psiErrorReal x : ℂ))
        (MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ))) := by
    exact (Complex.measurable_ofReal.comp psiErrorReal_measurable).aestronglyMeasurable
  have hcpow_cont :
      ContinuousOn (fun x : ℝ => (x : ℂ) ^ (-s - 1)) (Set.Ioi (1 : ℝ)) := by
    refine (Complex.continuous_ofReal.continuousOn.cpow continuousOn_const ?_)
    intro x hx
    exact Complex.ofReal_mem_slitPlane.mpr (lt_trans zero_lt_one hx)
  have hcpow :
      AEStronglyMeasurable (fun x : ℝ => (x : ℂ) ^ (-s - 1))
        (MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ))) :=
    hcpow_cont.aestronglyMeasurable measurableSet_Ioi
  exact hpsi.mul hcpow

theorem psiErrorMellinIntegrand_integrableOn_Ioi_one_re_gt_one
    {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn
      (fun x => (psiErrorReal x : ℂ) * (x : ℂ) ^ (-s - 1))
      (Set.Ioi (1 : ℝ)) MeasureTheory.volume := by
  set C : ℝ := Real.log 4 + 5 with hCdef
  have hCnonneg : 0 ≤ C := by
    rw [hCdef]
    have hlog4 : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    linarith
  have hxpow :
      IntegrableOn (fun x : ℝ => (C : ℂ) * (x : ℂ) ^ (-s))
        (Set.Ioi (1 : ℝ)) MeasureTheory.volume := by
    have hlt : (-s).re < -1 := by simp; linarith
    have hbase :
        IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-s))
          (Set.Ioi (1 : ℝ)) MeasureTheory.volume :=
      integrableOn_Ioi_cpow_of_lt hlt one_pos
    exact MeasureTheory.Integrable.const_mul hbase (C : ℂ)
  refine MeasureTheory.Integrable.mono hxpow
    (psiErrorMellinIntegrand_aestronglyMeasurable_restrict_Ioi_one s) ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
  have hxpos : 0 < x := lt_trans zero_lt_one hx
  have hbound := psiErrorReal_linear_bound_on_Ioi_one x hx
  have hnorm :
      ‖(psiErrorReal x : ℂ) * (x : ℂ) ^ (-s - 1)‖
        = |psiErrorReal x| * x ^ (-s.re - 1) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      norm_cpow_neg_s_sub_one hxpos s]
  have hmaj_norm :
      ‖(C : ℂ) * (x : ℂ) ^ (-s)‖ = C * x ^ (-s.re) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hCnonneg,
      Complex.norm_cpow_eq_rpow_re_of_pos hxpos]
    simp
  rw [hnorm, hmaj_norm]
  have hxpow_nonneg : 0 ≤ x ^ (-s.re - 1) :=
    (Real.rpow_pos_of_pos hxpos _).le
  calc
    |psiErrorReal x| * x ^ (-s.re - 1)
        ≤ (C * x) * x ^ (-s.re - 1) := by
          exact mul_le_mul_of_nonneg_right
            (by simpa [C, hCdef] using hbound) hxpow_nonneg
    _ = C * x ^ (-s.re) := by
      have hpoweq : x * x ^ (-s.re - 1) = x ^ (-s.re) := by
        calc
          x * x ^ (-s.re - 1)
              = x ^ (1 : ℝ) * x ^ (-s.re - 1) := by
                rw [Real.rpow_one]
          _ = x ^ ((1 : ℝ) + (-s.re - 1)) := by
                rw [← Real.rpow_add hxpos]
          _ = x ^ (-s.re) := by ring_nf
      rw [mul_assoc, hpoweq]

theorem psiErrorIntegral_eq_zeta_logDeriv_re_gt_one
    {s : ℂ} (hs : 1 < s.re) :
    (∫ x in Set.Ioi (1 : ℝ),
        (psiErrorReal x : ℂ) * (x : ℂ) ^ (-s - 1))
      =
    1 / (s - 1) + logDeriv riemannZeta s / s := by
  have hsplit : ∀ x : ℝ, x ∈ Set.Ioi (1 : ℝ) →
      (psiErrorReal x : ℂ) * (x : ℂ) ^ (-s - 1)
        =
      (x : ℂ) ^ (-s) - (Chebyshev.psi x : ℂ) * (x : ℂ) ^ (-s - 1) := by
    intro x hx1
    have hx0 : x ≠ 0 := by
      have : (0 : ℝ) < x := lt_trans zero_lt_one hx1
      linarith
    have hkey : (x : ℂ) ^ (-s) = (x : ℂ) * (x : ℂ) ^ (-s - 1) := by
      have hadd := Complex.cpow_add (1 : ℂ) (-s - 1) (Complex.ofReal_ne_zero.mpr hx0)
      rw [Complex.cpow_one] at hadd
      rw [← hadd]
      congr 1
      ring
    unfold psiErrorReal
    rw [hkey]
    push_cast
    ring
  have hxpow_integrableOn :
      IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-s)) (Set.Ioi (1 : ℝ))
        MeasureTheory.volume := by
    have hlt : (-s).re < -1 := by simp; linarith
    exact integrableOn_Ioi_cpow_of_lt hlt one_pos
  have hpsierr_integrableOn :=
    psiErrorMellinIntegrand_integrableOn_Ioi_one_re_gt_one hs
  have hpsi_integrableOn :
      IntegrableOn
        (fun x : ℝ => (Chebyshev.psi x : ℂ) * (x : ℂ) ^ (-s - 1))
        (Set.Ioi (1 : ℝ)) MeasureTheory.volume := by
    have hsub_int :
        IntegrableOn
          (fun x : ℝ =>
            (x : ℂ) ^ (-s) - (psiErrorReal x : ℂ) * (x : ℂ) ^ (-s - 1))
          (Set.Ioi (1 : ℝ)) MeasureTheory.volume :=
      hxpow_integrableOn.sub hpsierr_integrableOn
    refine IntegrableOn.congr_fun hsub_int (fun x hx => ?_) measurableSet_Ioi
    rw [hsplit x hx]
    ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hsplit,
    MeasureTheory.integral_sub hxpow_integrableOn hpsi_integrableOn,
    integral_Ioi_one_cpow_neg s hs, integral_psi_Ioi_one_eq hs,
    ← negLogDeriv_riemannZeta_eq_LSeries_vonMangoldt hs]
  ring

theorem psiError_scale_four_change_of_variables_re_gt_one
    {s : ℂ} (_hs : 1 < s.re) :
    (∫ t in Set.Ioi (4 : ℝ),
        (psiErrorReal (t / 4) : ℂ) * (t : ℂ) ^ (-s - 1))
      =
    (4 : ℂ) ^ (-s)
      *
    ∫ u in Set.Ioi (1 : ℝ),
      (psiErrorReal u : ℂ) * (u : ℂ) ^ (-s - 1) := by
  let φ : ℝ → ℝ := fun u => 4 * u
  let gfun : ℝ → ℂ := fun t =>
    (psiErrorReal (t / 4) : ℂ) * (t : ℂ) ^ (-s - 1)
  have himage : φ '' Set.Ioi (1 : ℝ) = Set.Ioi (4 : ℝ) := by
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      change (4 : ℝ) < 4 * u
      have hu' : (1 : ℝ) < u := hu
      nlinarith [hu']
    · intro hy
      refine ⟨y / 4, ?_, ?_⟩
      · change (1 : ℝ) < y / 4
        have hy' : (4 : ℝ) < y := hy
        nlinarith [hy']
      · dsimp [φ]
        ring
  have hderiv :
      ∀ u ∈ Set.Ioi (1 : ℝ), HasDerivWithinAt φ 4 (Set.Ioi (1 : ℝ)) u := by
    intro u _hu
    simpa [φ] using (((hasDerivAt_id u).const_mul (4 : ℝ)).hasDerivWithinAt
      (s := Set.Ioi (1 : ℝ)))
  have hinj : Set.InjOn φ (Set.Ioi (1 : ℝ)) := by
    intro x _hx y _hy hxy
    dsimp [φ] at hxy
    nlinarith
  have hcv := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (s := Set.Ioi (1 : ℝ)) (f := φ) (f' := fun _ : ℝ => 4)
    measurableSet_Ioi hderiv hinj gfun
  have hpoint : ∀ u ∈ Set.Ioi (1 : ℝ),
      |(4 : ℝ)| • gfun (φ u)
        =
      (4 : ℂ) ^ (-s)
        * ((psiErrorReal u : ℂ) * (u : ℂ) ^ (-s - 1)) := by
    intro u hu
    have hupos : 0 < u := lt_trans zero_lt_one hu
    have h4ne : ((4 : ℂ) ≠ 0) := by norm_num
    have hdiv : (4 * u) / 4 = u := by ring
    have hmulcpow :
        (((4 * u : ℝ) : ℂ) ^ (-s - 1))
          =
        (4 : ℂ) ^ (-s - 1) * (u : ℂ) ^ (-s - 1) := by
      rw [Complex.ofReal_mul]
      exact Complex.mul_cpow_ofReal_nonneg (by norm_num) (le_of_lt hupos) (-s - 1)
    have h4pow : (4 : ℂ) * (4 : ℂ) ^ (-s - 1) = (4 : ℂ) ^ (-s) := by
      calc
        (4 : ℂ) * (4 : ℂ) ^ (-s - 1)
            = (4 : ℂ) ^ (1 : ℂ) * (4 : ℂ) ^ (-s - 1) := by
              rw [Complex.cpow_one]
        _ = (4 : ℂ) ^ ((1 : ℂ) + (-s - 1)) := by
              rw [← Complex.cpow_add _ _ h4ne]
        _ = (4 : ℂ) ^ (-s) := by ring_nf
    dsimp [gfun, φ]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    norm_cast
    rw [hdiv, hmulcpow]
    calc
      (4 : ℂ) * ((psiErrorReal u : ℂ)
          * ((4 : ℂ) ^ (-s - 1) * (u : ℂ) ^ (-s - 1)))
          =
        ((4 : ℂ) * (4 : ℂ) ^ (-s - 1))
          * ((psiErrorReal u : ℂ) * (u : ℂ) ^ (-s - 1)) := by
            ring
      _ = (4 : ℂ) ^ (-s)
          * ((psiErrorReal u : ℂ) * (u : ℂ) ^ (-s - 1)) := by
            rw [h4pow]
  calc
    (∫ t in Set.Ioi (4 : ℝ),
        (psiErrorReal (t / 4) : ℂ) * (t : ℂ) ^ (-s - 1))
        =
      ∫ t in φ '' Set.Ioi (1 : ℝ), gfun t := by rw [himage]
    _ = ∫ u in Set.Ioi (1 : ℝ), |(4 : ℝ)| • gfun (φ u) := hcv
    _ =
      ∫ u in Set.Ioi (1 : ℝ),
        (4 : ℂ) ^ (-s)
          * ((psiErrorReal u : ℂ) * (u : ℂ) ^ (-s - 1)) := by
        exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hpoint
    _ =
      (4 : ℂ) ^ (-s)
        *
      ∫ u in Set.Ioi (1 : ℝ),
        (psiErrorReal u : ℂ) * (u : ℂ) ^ (-s - 1) := by
        rw [MeasureTheory.integral_const_mul]

theorem psiError_integral_Ioi_four_eq_integral_Ioi_one_sub_boundary
    {s : ℂ} (hs : 1 < s.re) :
    (∫ t in Set.Ioi (4 : ℝ),
        (psiErrorReal t : ℂ) * (t : ℂ) ^ (-s - 1))
      =
    (∫ t in Set.Ioi (1 : ℝ),
        (psiErrorReal t : ℂ) * (t : ℂ) ^ (-s - 1))
      -
    psiScaleFourBoundaryOneToFour s := by
  let f : ℝ → ℂ := fun t =>
    (psiErrorReal t : ℂ) * (t : ℂ) ^ (-s - 1)
  have hglobal : IntegrableOn f (Set.Ioi (1 : ℝ)) MeasureTheory.volume := by
    simpa [f] using
      psiErrorMellinIntegrand_integrableOn_Ioi_one_re_gt_one (s := s) hs
  have hcompact : IntegrableOn f (Set.Ioc (1 : ℝ) 4) MeasureTheory.volume :=
    hglobal.mono_set (by intro x hx; exact hx.1)
  have htail : IntegrableOn f (Set.Ioi (4 : ℝ)) MeasureTheory.volume :=
    hglobal.mono_set (by
      intro x hx
      exact lt_trans (by norm_num : (1 : ℝ) < 4) hx)
  have hdisj : Disjoint (Set.Ioc (1 : ℝ) 4) (Set.Ioi (4 : ℝ)) := by
    rw [Set.disjoint_iff_inter_eq_empty]
    ext x
    constructor
    · intro hx
      rcases hx with ⟨hxc, hxo⟩
      exact False.elim (not_lt_of_ge hxc.2 hxo)
    · intro hx
      cases hx
  have hunion : Set.Ioc (1 : ℝ) 4 ∪ Set.Ioi (4 : ℝ) = Set.Ioi (1 : ℝ) := by
    ext x
    constructor
    · intro hx
      rcases hx with hx | hx
      · exact hx.1
      · exact lt_trans (by norm_num : (1 : ℝ) < 4) hx
    · intro hx
      by_cases h4 : x ≤ 4
      · exact Or.inl ⟨hx, h4⟩
      · exact Or.inr (lt_of_not_ge h4)
  have hsum := MeasureTheory.setIntegral_union hdisj measurableSet_Ioi hcompact htail
  rw [hunion] at hsum
  unfold psiScaleFourBoundaryOneToFour
  dsimp [f] at hsum
  rw [hsum]
  ring

lemma psiErrorScaledMellinIntegrand_aestronglyMeasurable_restrict_Ioi_four
    (s : ℂ) :
    AEStronglyMeasurable
      (fun t : ℝ => (psiErrorReal (t / 4) : ℂ) * (t : ℂ) ^ (-s - 1))
      (MeasureTheory.volume.restrict (Set.Ioi (4 : ℝ))) := by
  have hpsi :
      AEStronglyMeasurable (fun t : ℝ => (psiErrorReal (t / 4) : ℂ))
        (MeasureTheory.volume.restrict (Set.Ioi (4 : ℝ))) := by
    exact (Complex.measurable_ofReal.comp
      (psiErrorReal_measurable.comp (measurable_id.div_const 4))).aestronglyMeasurable
  have hcpow_cont :
      ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-s - 1)) (Set.Ioi (4 : ℝ)) := by
    refine (Complex.continuous_ofReal.continuousOn.cpow continuousOn_const ?_)
    intro t ht
    exact Complex.ofReal_mem_slitPlane.mpr
      (lt_trans (by norm_num : (0 : ℝ) < 4) ht)
  have hcpow :
      AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ (-s - 1))
        (MeasureTheory.volume.restrict (Set.Ioi (4 : ℝ))) :=
    hcpow_cont.aestronglyMeasurable measurableSet_Ioi
  exact hpsi.mul hcpow

theorem psiErrorScaledMellinIntegrand_integrableOn_Ioi_four_re_gt_one
    {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn
      (fun t : ℝ => (psiErrorReal (t / 4) : ℂ) * (t : ℂ) ^ (-s - 1))
      (Set.Ioi (4 : ℝ)) MeasureTheory.volume := by
  set C : ℝ := Real.log 4 + 5 with hCdef
  have hCnonneg : 0 ≤ C := by
    rw [hCdef]
    have hlog4 : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    linarith
  have hxpow :
      IntegrableOn (fun t : ℝ => (C : ℂ) * (t : ℂ) ^ (-s))
        (Set.Ioi (4 : ℝ)) MeasureTheory.volume := by
    have hlt : (-s).re < -1 := by simp; linarith
    have hbase :
        IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s))
          (Set.Ioi (4 : ℝ)) MeasureTheory.volume :=
      integrableOn_Ioi_cpow_of_lt hlt (by norm_num : (0 : ℝ) < 4)
    exact MeasureTheory.Integrable.const_mul hbase (C : ℂ)
  refine MeasureTheory.Integrable.mono hxpow
    (psiErrorScaledMellinIntegrand_aestronglyMeasurable_restrict_Ioi_four s) ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
  have htpos : 0 < t := lt_trans (by norm_num : (0 : ℝ) < 4) ht
  have ht4mem : t / 4 ∈ Set.Ioi (1 : ℝ) := by
    change (1 : ℝ) < t / 4
    have ht' : (4 : ℝ) < t := ht
    nlinarith [ht']
  have hbound0 := psiErrorReal_linear_bound_on_Ioi_one (t / 4) ht4mem
  have hbound : |psiErrorReal (t / 4)| ≤ C * t := by
    calc
      |psiErrorReal (t / 4)| ≤ C * (t / 4) := by
        simpa [C, hCdef] using hbound0
      _ ≤ C * t := by
        have hquarter : t / 4 ≤ t := by nlinarith [htpos]
        exact mul_le_mul_of_nonneg_left hquarter hCnonneg
  have hnorm :
      ‖(psiErrorReal (t / 4) : ℂ) * (t : ℂ) ^ (-s - 1)‖
        = |psiErrorReal (t / 4)| * t ^ (-s.re - 1) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      norm_cpow_neg_s_sub_one htpos s]
  have hmaj_norm :
      ‖(C : ℂ) * (t : ℂ) ^ (-s)‖ = C * t ^ (-s.re) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hCnonneg,
      Complex.norm_cpow_eq_rpow_re_of_pos htpos]
    simp
  rw [hnorm, hmaj_norm]
  have hpow_nonneg : 0 ≤ t ^ (-s.re - 1) :=
    (Real.rpow_pos_of_pos htpos _).le
  calc
    |psiErrorReal (t / 4)| * t ^ (-s.re - 1)
        ≤ (C * t) * t ^ (-s.re - 1) := by
          exact mul_le_mul_of_nonneg_right hbound hpow_nonneg
    _ = C * t ^ (-s.re) := by
      have hpoweq : t * t ^ (-s.re - 1) = t ^ (-s.re) := by
        calc
          t * t ^ (-s.re - 1)
              = t ^ (1 : ℝ) * t ^ (-s.re - 1) := by
                rw [Real.rpow_one]
          _ = t ^ ((1 : ℝ) + (-s.re - 1)) := by
                rw [← Real.rpow_add htpos]
          _ = t ^ (-s.re) := by ring_nf
      rw [mul_assoc, hpoweq]

theorem psiScaleFourMellinAboveFour_eq_integral_re_gt_one
    {s : ℂ} (hs : 1 < s.re) :
    psiScaleFourMellinAboveFour s
      =
    (1 - (4 : ℂ) ^ (-s))
      *
    (∫ u in Set.Ioi (1 : ℝ),
      (psiErrorReal u : ℂ) * (u : ℂ) ^ (-s - 1))
      -
    psiScaleFourBoundaryOneToFour s := by
  let f : ℝ → ℂ := fun t =>
    (psiErrorReal t : ℂ) * (t : ℂ) ^ (-s - 1)
  let g : ℝ → ℂ := fun t =>
    (psiErrorReal (t / 4) : ℂ) * (t : ℂ) ^ (-s - 1)
  have hf : IntegrableOn f (Set.Ioi (4 : ℝ)) MeasureTheory.volume := by
    have hglobal :
        IntegrableOn f (Set.Ioi (1 : ℝ)) MeasureTheory.volume := by
      simpa [f] using
        psiErrorMellinIntegrand_integrableOn_Ioi_one_re_gt_one (s := s) hs
    exact hglobal.mono_set (by
      intro t ht
      exact lt_trans (by norm_num : (1 : ℝ) < 4) ht)
  have hg : IntegrableOn g (Set.Ioi (4 : ℝ)) MeasureTheory.volume := by
    simpa [g] using
      psiErrorScaledMellinIntegrand_integrableOn_Ioi_four_re_gt_one (s := s) hs
  have hpoint : ∀ t : ℝ, t ∈ Set.Ioi (4 : ℝ) →
      (psiScaleFourDefectReal t : ℂ) * (t : ℂ) ^ (-s - 1)
        =
      f t - g t := by
    intro t _ht
    dsimp [f, g]
    unfold psiScaleFourDefectReal
    push_cast
    ring
  unfold psiScaleFourMellinAboveFour
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hpoint,
    MeasureTheory.integral_sub hf hg]
  rw [psiError_integral_Ioi_four_eq_integral_Ioi_one_sub_boundary (s := s) hs,
    psiError_scale_four_change_of_variables_re_gt_one (s := s) hs]
  ring

/-- Canonical meromorphic expression obtained from the proved M.53 `psi` Mellin identity. -/
noncomputable def scaleFourPsiMellinContinuation (s : ℂ) : ℂ :=
  (1 - (4 : ℂ) ^ (-s))
    * (1 / (s - 1) + logDeriv riemannZeta s / s)
    - psiScaleFourBoundaryOneToFour s

theorem psiScaleFourMellinAboveFour_eq_scaleFourPsiMellinContinuation_re_gt_one
    {s : ℂ} (hs : 1 < s.re) :
    psiScaleFourMellinAboveFour s =
      scaleFourPsiMellinContinuation s := by
  rw [psiScaleFourMellinAboveFour_eq_integral_re_gt_one (s := s) hs,
    psiErrorIntegral_eq_zeta_logDeriv_re_gt_one (s := s) hs]
  unfold scaleFourPsiMellinContinuation
  ring

/-! ## 6b. Prime-power correction between the `theta` and `psi` channels -/

/-- Scale-four correction from the `psi`/von Mangoldt channel to the prime-only
`theta` channel.  The sign is forced by
`thetaPsiPrimePowerCorrection = thetaErrorReal - psiErrorReal = ψ - θ`. -/
noncomputable def primePowerScaleFourCorrection (t : ℝ) : ℝ :=
  thetaPsiPrimePowerCorrection t - thetaPsiPrimePowerCorrection (t / 4)

noncomputable def primePowerScaleFourCorrectionMellinAboveFour (s : ℂ) : ℂ :=
  ∫ t in Set.Ioi (4 : ℝ),
    (primePowerScaleFourCorrection t : ℂ) * (t : ℂ) ^ (-s - 1)

lemma primePowerScaleFourCorrection_measurable :
    Measurable primePowerScaleFourCorrection := by
  unfold primePowerScaleFourCorrection
  exact thetaPsiPrimePowerCorrection_measurable.sub
    (thetaPsiPrimePowerCorrection_measurable.comp (measurable_id.div_const 4))

theorem abs_primePowerScaleFourCorrection_le
    {t : ℝ} (ht : 4 < t) :
    |primePowerScaleFourCorrection t|
      ≤ 4 * Real.sqrt t * (1 + Real.log t) := by
  have htpos : 0 < t := lt_trans (by norm_num : (0 : ℝ) < 4) ht
  have ht1 : 1 ≤ t := le_trans (by norm_num : (1 : ℝ) ≤ 4) ht.le
  have ht4pos : 0 < t / 4 := by positivity
  have ht4one : 1 ≤ t / 4 := by nlinarith [ht]
  have hC_nonneg_t : 0 ≤ thetaPsiPrimePowerCorrection t :=
    thetaPsiPrimePowerCorrection_nonneg t
  have hC_nonneg_q : 0 ≤ thetaPsiPrimePowerCorrection (t / 4) :=
    thetaPsiPrimePowerCorrection_nonneg (t / 4)
  have hCt :
      thetaPsiPrimePowerCorrection t
        ≤ 2 * Real.sqrt t * Real.log t :=
    thetaPsiPrimePowerCorrection_le_sqrt_mul_log ht1
  have hCq0 :
      thetaPsiPrimePowerCorrection (t / 4)
        ≤ 2 * Real.sqrt (t / 4) * Real.log (t / 4) :=
    thetaPsiPrimePowerCorrection_le_sqrt_mul_log ht4one
  have hsqrt_q_le : Real.sqrt (t / 4) ≤ Real.sqrt t := by
    exact Real.sqrt_le_sqrt (by nlinarith [htpos])
  have hlog_q_le : Real.log (t / 4) ≤ Real.log t := by
    exact Real.log_le_log ht4pos (by nlinarith [htpos])
  have hlog_t_nonneg : 0 ≤ Real.log t := Real.log_nonneg ht1
  have hlog_q_nonneg : 0 ≤ Real.log (t / 4) := Real.log_nonneg ht4one
  have hCq :
      thetaPsiPrimePowerCorrection (t / 4)
        ≤ 2 * Real.sqrt t * Real.log t := by
    calc
      thetaPsiPrimePowerCorrection (t / 4)
          ≤ 2 * Real.sqrt (t / 4) * Real.log (t / 4) := hCq0
      _ ≤ 2 * Real.sqrt t * Real.log t := by
        have hprod :
            Real.sqrt (t / 4) * Real.log (t / 4)
              ≤ Real.sqrt t * Real.log t :=
          mul_le_mul hsqrt_q_le hlog_q_le hlog_q_nonneg (Real.sqrt_nonneg _)
        nlinarith
  have hsum :
      thetaPsiPrimePowerCorrection t + thetaPsiPrimePowerCorrection (t / 4)
        ≤ 4 * Real.sqrt t * Real.log t := by
    linarith
  have hlog_le_one_add : Real.log t ≤ 1 + Real.log t := by linarith
  have hmain :
      |primePowerScaleFourCorrection t|
        ≤ 4 * Real.sqrt t * Real.log t := by
    unfold primePowerScaleFourCorrection
    calc
      |thetaPsiPrimePowerCorrection t - thetaPsiPrimePowerCorrection (t / 4)|
          ≤ |thetaPsiPrimePowerCorrection t|
              + |thetaPsiPrimePowerCorrection (t / 4)| := abs_sub _ _
      _ = thetaPsiPrimePowerCorrection t
              + thetaPsiPrimePowerCorrection (t / 4) := by
            rw [abs_of_nonneg hC_nonneg_t, abs_of_nonneg hC_nonneg_q]
      _ ≤ 4 * Real.sqrt t * Real.log t := hsum
  calc
    |primePowerScaleFourCorrection t|
        ≤ 4 * Real.sqrt t * Real.log t := hmain
    _ ≤ 4 * Real.sqrt t * (1 + Real.log t) := by
      exact mul_le_mul_of_nonneg_left hlog_le_one_add
        (by positivity : (0 : ℝ) ≤ 4 * Real.sqrt t)

lemma primePowerScaleFourCorrectionMellinIntegrand_aestronglyMeasurable_restrict_Ioi_four
    (s : ℂ) :
    AEStronglyMeasurable
      (fun t : ℝ => (primePowerScaleFourCorrection t : ℂ) * (t : ℂ) ^ (-s - 1))
      (MeasureTheory.volume.restrict (Set.Ioi (4 : ℝ))) := by
  have hcorr :
      AEStronglyMeasurable (fun t : ℝ => (primePowerScaleFourCorrection t : ℂ))
        (MeasureTheory.volume.restrict (Set.Ioi (4 : ℝ))) := by
    exact (Complex.measurable_ofReal.comp
      primePowerScaleFourCorrection_measurable).aestronglyMeasurable
  have hcpow_cont :
      ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-s - 1)) (Set.Ioi (4 : ℝ)) := by
    refine (Complex.continuous_ofReal.continuousOn.cpow continuousOn_const ?_)
    intro t ht
    exact Complex.ofReal_mem_slitPlane.mpr
      (lt_trans (by norm_num : (0 : ℝ) < 4) ht)
  have hcpow :
      AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ (-s - 1))
        (MeasureTheory.volume.restrict (Set.Ioi (4 : ℝ))) :=
    hcpow_cont.aestronglyMeasurable measurableSet_Ioi
  exact hcorr.mul hcpow

theorem primePowerScaleFourCorrectionMellinIntegrand_integrableOn_Ioi_four
    {s : ℂ} (hs : (1 : ℝ) / 2 < s.re) :
    IntegrableOn
      (fun t : ℝ =>
        (primePowerScaleFourCorrection t : ℂ) * (t : ℂ) ^ (-s - 1))
      (Set.Ioi (4 : ℝ)) MeasureTheory.volume := by
  set δ : ℝ := (s.re - (1 : ℝ) / 2) / 2 with hδdef
  have hδpos : 0 < δ := by
    rw [hδdef]
    linarith
  set A : ℝ := 4 * (1 + 1 / δ) with hAdef
  have hAnonneg : 0 ≤ A := by
    rw [hAdef]
    positivity
  have hexp_lt : -s.re - (1 : ℝ) / 2 + δ < -1 := by
    rw [hδdef]
    linarith
  have hmaj_int :
      IntegrableOn
        (fun t : ℝ => A * t ^ (-s.re - (1 : ℝ) / 2 + δ))
        (Set.Ioi (4 : ℝ)) MeasureTheory.volume := by
    exact (integrableOn_Ioi_rpow_of_lt hexp_lt (by norm_num : (0 : ℝ) < 4)).const_mul A
  refine MeasureTheory.Integrable.mono' hmaj_int
    (primePowerScaleFourCorrectionMellinIntegrand_aestronglyMeasurable_restrict_Ioi_four s) ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
  have htpos : 0 < t := lt_trans (by norm_num : (0 : ℝ) < 4) ht
  have ht1 : 1 ≤ t := le_trans (by norm_num : (1 : ℝ) ≤ 4) ht.le
  have hcorr := abs_primePowerScaleFourCorrection_le (t := t) ht
  have hpow_nonneg : 0 ≤ t ^ (-s.re - 1) :=
    (Real.rpow_pos_of_pos htpos _).le
  have hone_le_pow : 1 ≤ t ^ δ :=
    Real.one_le_rpow ht1 hδpos.le
  have hlog_le : Real.log t ≤ (1 / δ) * t ^ δ := by
    have h := Real.log_le_rpow_div htpos.le hδpos
    calc
      Real.log t ≤ t ^ δ / δ := h
      _ = (1 / δ) * t ^ δ := by ring
  have hone_add_log :
      1 + Real.log t ≤ (1 + 1 / δ) * t ^ δ := by
    calc
      1 + Real.log t ≤ t ^ δ + (1 / δ) * t ^ δ :=
        add_le_add hone_le_pow hlog_le
      _ = (1 + 1 / δ) * t ^ δ := by ring
  have hcoef_nonneg : 0 ≤ 4 * Real.sqrt t := by positivity
  have hcorr_pow :
      |primePowerScaleFourCorrection t| * t ^ (-s.re - 1)
        ≤ (4 * Real.sqrt t * (1 + Real.log t)) * t ^ (-s.re - 1) := by
    exact mul_le_mul_of_nonneg_right hcorr hpow_nonneg
  have hlog_absorb :
      (4 * Real.sqrt t * (1 + Real.log t)) * t ^ (-s.re - 1)
        ≤ (4 * Real.sqrt t * ((1 + 1 / δ) * t ^ δ))
            * t ^ (-s.re - 1) := by
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hone_add_log hcoef_nonneg) hpow_nonneg
  have hpow_eq :
      (4 * Real.sqrt t * ((1 + 1 / δ) * t ^ δ))
          * t ^ (-s.re - 1)
        =
      A * t ^ (-s.re - (1 : ℝ) / 2 + δ) := by
    rw [Real.sqrt_eq_rpow]
    calc
      (4 * t ^ ((1 : ℝ) / 2) * ((1 + 1 / δ) * t ^ δ))
          * t ^ (-s.re - 1)
          = 4 * (1 + 1 / δ)
              * ((t ^ ((1 : ℝ) / 2) * t ^ δ) * t ^ (-s.re - 1)) := by
            ring
      _ = 4 * (1 + 1 / δ)
              * (t ^ ((1 : ℝ) / 2 + δ) * t ^ (-s.re - 1)) := by
            rw [← Real.rpow_add htpos]
      _ = 4 * (1 + 1 / δ)
              * t ^ (((1 : ℝ) / 2 + δ) + (-s.re - 1)) := by
            rw [← Real.rpow_add htpos]
      _ = A * t ^ (-s.re - (1 : ℝ) / 2 + δ) := by
            rw [hAdef]
            ring_nf
  have hnorm :
      ‖(primePowerScaleFourCorrection t : ℂ) * (t : ℂ) ^ (-s - 1)‖
        = |primePowerScaleFourCorrection t| * t ^ (-s.re - 1) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      norm_cpow_neg_s_sub_one htpos s]
  rw [hnorm]
  calc
    |primePowerScaleFourCorrection t| * t ^ (-s.re - 1)
        ≤ (4 * Real.sqrt t * (1 + Real.log t)) * t ^ (-s.re - 1) := hcorr_pow
    _ ≤ (4 * Real.sqrt t * ((1 + 1 / δ) * t ^ δ))
            * t ^ (-s.re - 1) := hlog_absorb
    _ = A * t ^ (-s.re - (1 : ℝ) / 2 + δ) := hpow_eq

lemma primePowerScaleFourCorrectionMellinDeriv_aestronglyMeasurable_restrict_Ioi_four
    (s : ℂ) :
    AEStronglyMeasurable
      (fun t : ℝ =>
        (primePowerScaleFourCorrection t : ℂ)
          * ((t : ℂ) ^ (-s - 1) * Complex.log (t : ℂ) * (-1)))
      (MeasureTheory.volume.restrict (Set.Ioi (4 : ℝ))) := by
  have hcorr :
      AEStronglyMeasurable (fun t : ℝ => (primePowerScaleFourCorrection t : ℂ))
        (MeasureTheory.volume.restrict (Set.Ioi (4 : ℝ))) := by
    exact (Complex.measurable_ofReal.comp
      primePowerScaleFourCorrection_measurable).aestronglyMeasurable
  have hcpow_cont :
      ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-s - 1)) (Set.Ioi (4 : ℝ)) := by
    refine (Complex.continuous_ofReal.continuousOn.cpow continuousOn_const ?_)
    intro t ht
    exact Complex.ofReal_mem_slitPlane.mpr
      (lt_trans (by norm_num : (0 : ℝ) < 4) ht)
  have hlog_cont :
      ContinuousOn (fun t : ℝ => Complex.log (t : ℂ)) (Set.Ioi (4 : ℝ)) := by
    apply Complex.continuous_ofReal.continuousOn.clog
    intro t ht
    left
    exact lt_trans (by norm_num : (0 : ℝ) < 4) ht
  have hfactor :
      AEStronglyMeasurable
        (fun t : ℝ => (t : ℂ) ^ (-s - 1) * Complex.log (t : ℂ) * (-1))
        (MeasureTheory.volume.restrict (Set.Ioi (4 : ℝ))) :=
    ((hcpow_cont.mul hlog_cont).mul continuousOn_const).aestronglyMeasurable measurableSet_Ioi
  exact hcorr.mul hfactor

theorem hasDerivAt_primePowerScaleFourCorrectionMellin_integrand
    {t : ℝ} (ht : 0 < t) (s : ℂ) :
    HasDerivAt
      (fun w : ℂ =>
        (primePowerScaleFourCorrection t : ℂ) * (t : ℂ) ^ (-w - 1))
      ((primePowerScaleFourCorrection t : ℂ)
        * ((t : ℂ) ^ (-s - 1) * Complex.log (t : ℂ) * (-1))) s := by
  exact (hasDerivAt_cpow_kernel ht s).const_mul _

private lemma ae_on_Ioi_four_of_all {p : ℝ → Prop}
    (h : ∀ t ∈ Set.Ioi (4 : ℝ), p t) :
    ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioi (4 : ℝ))), p t :=
  MeasureTheory.ae_restrict_iff' measurableSet_Ioi |>.2
    (ae_of_all _ fun t ht => h t ht)

private lemma dist_lt_of_mem_ball_half {z s : ℂ} {δ : ℝ}
    (hz : z ∈ Metric.ball s (δ / 2)) (hδ : 0 < δ) :
    dist z s < δ :=
  lt_trans (Metric.mem_ball.mp hz) (half_lt_self hδ)

theorem analyticAt_primePowerScaleFourCorrectionMellinAboveFour
    {s : ℂ} (hs : (1 : ℝ) / 2 < s.re) :
    AnalyticAt ℂ primePowerScaleFourCorrectionMellinAboveFour s := by
  set α : ℝ := ((1 : ℝ) / 2 + s.re) / 2 with hαdef
  have hαhalf : (1 : ℝ) / 2 < α := by
    rw [hαdef]
    linarith
  have hαs : α < s.re := by
    rw [hαdef]
    linarith
  set ε : ℝ := (α - (1 : ℝ) / 2) / 4 with hεdef
  have hεpos : 0 < ε := by
    rw [hεdef]
    linarith
  set B : ℝ := 4 * ((1 + 1 / ε) * (1 / ε)) with hBdef
  have hBnonneg : 0 ≤ B := by
    rw [hBdef]
    positivity
  have hexp_lt : -α - (1 : ℝ) / 2 + 2 * ε < -1 := by
    rw [hεdef]
    linarith
  obtain ⟨δ, hδpos, hδprop⟩ :=
    Complex.exists_pos_radius_forall_mem_ball_re_ge (z₀ := s) (a := α) hαs
  let F : ℂ → ℝ → ℂ := fun z t =>
    (primePowerScaleFourCorrection t : ℂ) * (t : ℂ) ^ (-z - 1)
  let F' : ℂ → ℝ → ℂ := fun z t =>
    (primePowerScaleFourCorrection t : ℂ)
      * ((t : ℂ) ^ (-z - 1) * Complex.log (t : ℂ) * (-1))
  let bound : ℝ → ℝ := fun t => B * t ^ (-α - (1 : ℝ) / 2 + 2 * ε)
  have hbound_int :
      Integrable bound (MeasureTheory.volume.restrict (Set.Ioi (4 : ℝ))) := by
    simpa [bound, IntegrableOn] using
      (integrableOn_Ioi_rpow_of_lt hexp_lt (by norm_num : (0 : ℝ) < 4)).const_mul B
  have hDiff : ∀ᶠ z in 𝓝 s,
      DifferentiableAt ℂ
        (fun z0 => ∫ t in Set.Ioi (4 : ℝ), F z0 t) z := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds s (half_pos hδpos)) ?_
    intro z hz
    set δ' : ℝ := δ / 2 with hδ'def
    have hδ'pos : 0 < δ' := by
      rw [hδ'def]
      exact half_pos hδpos
    have hz_lt : dist z s < δ := dist_lt_of_mem_ball_half hz hδpos
    have hRe : ∀ y ∈ Metric.ball z δ', α ≤ y.re := fun y hy =>
      hδprop z y hz_lt (by
        rw [hδ'def] at hy
        exact dist_lt_of_mem_ball_half hy hδpos)
    have hzRe : α ≤ z.re :=
      hδprop s z (by simpa [dist_self] using hδpos) hz_lt
    have hF_meas : ∀ᶠ x in 𝓝 z,
        AEStronglyMeasurable (F x)
          (MeasureTheory.volume.restrict (Set.Ioi (4 : ℝ))) := by
      exact Eventually.of_forall fun x => by
        simpa [F] using
          primePowerScaleFourCorrectionMellinIntegrand_aestronglyMeasurable_restrict_Ioi_four x
    have hF_int : Integrable (F z)
        (MeasureTheory.volume.restrict (Set.Ioi (4 : ℝ))) := by
      simpa [F, IntegrableOn] using
        primePowerScaleFourCorrectionMellinIntegrand_integrableOn_Ioi_four
          (s := z) (lt_of_lt_of_le hαhalf hzRe)
    have hF'_meas : AEStronglyMeasurable (F' z)
        (MeasureTheory.volume.restrict (Set.Ioi (4 : ℝ))) := by
      simpa [F'] using
        primePowerScaleFourCorrectionMellinDeriv_aestronglyMeasurable_restrict_Ioi_four z
    have hbound : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioi (4 : ℝ))),
        ∀ w ∈ Metric.ball z δ', ‖F' w t‖ ≤ bound t := by
      refine ae_on_Ioi_four_of_all ?_
      intro t ht w hw
      have htpos : 0 < t := lt_trans (by norm_num : (0 : ℝ) < 4) ht
      have ht1 : 1 ≤ t := le_trans (by norm_num : (1 : ℝ) ≤ 4) ht.le
      have hlog_nonneg : 0 ≤ Real.log t := Real.log_nonneg ht1
      have hwRe : α ≤ w.re := hRe w hw
      have hcorr := abs_primePowerScaleFourCorrection_le (t := t) ht
      have hcpow_mono :
          t ^ (-w.re - 1) ≤ t ^ (-α - 1) := by
        exact Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
      have hlog_le : Real.log t ≤ (1 / ε) * t ^ ε := by
        have h := Real.log_le_rpow_div htpos.le hεpos
        calc
          Real.log t ≤ t ^ ε / ε := h
          _ = (1 / ε) * t ^ ε := by ring
      have hone_le_pow : 1 ≤ t ^ ε :=
        Real.one_le_rpow ht1 hεpos.le
      have hone_add_log :
          1 + Real.log t ≤ (1 + 1 / ε) * t ^ ε := by
        calc
          1 + Real.log t ≤ t ^ ε + (1 / ε) * t ^ ε :=
            add_le_add hone_le_pow hlog_le
          _ = (1 + 1 / ε) * t ^ ε := by ring
      have hlogs :
          (1 + Real.log t) * Real.log t
            ≤ ((1 + 1 / ε) * (1 / ε)) * t ^ (2 * ε) := by
        have hprod := mul_le_mul hone_add_log hlog_le hlog_nonneg (by positivity)
        calc
          (1 + Real.log t) * Real.log t
              ≤ ((1 + 1 / ε) * t ^ ε) * ((1 / ε) * t ^ ε) := hprod
          _ = ((1 + 1 / ε) * (1 / ε)) * t ^ (2 * ε) := by
            calc
              ((1 + 1 / ε) * t ^ ε) * ((1 / ε) * t ^ ε)
                  = ((1 + 1 / ε) * (1 / ε)) * (t ^ ε * t ^ ε) := by ring
              _ = ((1 + 1 / ε) * (1 / ε)) * t ^ (ε + ε) := by
                    rw [← Real.rpow_add htpos]
              _ = ((1 + 1 / ε) * (1 / ε)) * t ^ (2 * ε) := by ring_nf
      have hsqrt_pow :
          Real.sqrt t * t ^ (-α - 1)
            = t ^ (-α - (1 : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow]
        calc
          t ^ ((1 : ℝ) / 2) * t ^ (-α - 1)
              = t ^ (((1 : ℝ) / 2) + (-α - 1)) := by
                rw [← Real.rpow_add htpos]
          _ = t ^ (-α - (1 : ℝ) / 2) := by ring_nf
      have hpow_combine :
          t ^ (2 * ε) * t ^ (-α - (1 : ℝ) / 2)
            = t ^ (-α - (1 : ℝ) / 2 + 2 * ε) := by
        rw [← Real.rpow_add htpos]
        ring_nf
      have hlogCnorm : ‖Complex.log (t : ℂ)‖ = Real.log t := by
        have hlogCeq : Complex.log (t : ℂ) = (Real.log t : ℂ) :=
          (Complex.ofReal_log htpos.le).symm
        rw [hlogCeq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog_nonneg]
      have hnorm :
          ‖F' w t‖
            =
          |primePowerScaleFourCorrection t|
            * (t ^ (-w.re - 1) * Real.log t) := by
        simp only [F', norm_mul, Complex.norm_real, Real.norm_eq_abs,
          norm_neg, norm_one, mul_one, hlogCnorm]
        rw [norm_cpow_neg_s_sub_one htpos w]
      have hkernel_nonneg : 0 ≤ t ^ (-w.re - 1) * Real.log t := by
        positivity
      have hkernel_le :
          t ^ (-w.re - 1) * Real.log t
            ≤ t ^ (-α - 1) * Real.log t := by
        exact mul_le_mul_of_nonneg_right hcpow_mono hlog_nonneg
      change ‖F' w t‖ ≤ B * t ^ (-α - (1 : ℝ) / 2 + 2 * ε)
      rw [hnorm]
      calc
        |primePowerScaleFourCorrection t|
            * (t ^ (-w.re - 1) * Real.log t)
            ≤ (4 * Real.sqrt t * (1 + Real.log t))
                * (t ^ (-w.re - 1) * Real.log t) := by
              exact mul_le_mul_of_nonneg_right hcorr hkernel_nonneg
        _ ≤ (4 * Real.sqrt t * (1 + Real.log t))
                * (t ^ (-α - 1) * Real.log t) := by
              exact mul_le_mul_of_nonneg_left hkernel_le (by positivity)
        _ = 4 * ((1 + Real.log t) * Real.log t)
                * (Real.sqrt t * t ^ (-α - 1)) := by ring
        _ = 4 * ((1 + Real.log t) * Real.log t)
                * t ^ (-α - (1 : ℝ) / 2) := by rw [hsqrt_pow]
        _ ≤ 4 * (((1 + 1 / ε) * (1 / ε)) * t ^ (2 * ε))
                * t ^ (-α - (1 : ℝ) / 2) := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hlogs (by norm_num : (0 : ℝ) ≤ 4))
                ((Real.rpow_pos_of_pos htpos _).le)
        _ = B * t ^ (-α - (1 : ℝ) / 2 + 2 * ε) := by
              rw [hBdef]
              calc
                4 * (((1 + 1 / ε) * (1 / ε)) * t ^ (2 * ε))
                    * t ^ (-α - (1 : ℝ) / 2)
                    =
                  4 * ((1 + 1 / ε) * (1 / ε))
                    * (t ^ (2 * ε) * t ^ (-α - (1 : ℝ) / 2)) := by ring
                _ =
                  4 * ((1 + 1 / ε) * (1 / ε))
                    * t ^ (-α - (1 : ℝ) / 2 + 2 * ε) := by
                      rw [hpow_combine]
    have hderiv : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioi (4 : ℝ))),
        ∀ w ∈ Metric.ball z δ',
          HasDerivAt (fun x => F x t) (F' w t) w := by
      refine ae_on_Ioi_four_of_all ?_
      intro t ht w _hw
      have htpos : 0 < t := lt_trans (by norm_num : (0 : ℝ) < 4) ht
      simpa [F, F'] using
        hasDerivAt_primePowerScaleFourCorrectionMellin_integrand (t := t) htpos w
    have h :=
      hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (μ := MeasureTheory.volume.restrict (Set.Ioi (4 : ℝ)))
        (F := F) (F' := F') (x₀ := z) (s := Metric.ball z δ')
        (bound := bound) (Metric.ball_mem_nhds z hδ'pos)
        hF_meas hF_int hF'_meas hbound hbound_int hderiv
    simpa using h.2.differentiableAt
  have hDiff' : ∀ᶠ z in 𝓝 s,
      DifferentiableAt ℂ primePowerScaleFourCorrectionMellinAboveFour z := by
    filter_upwards [hDiff] with z hz
    have hfun :
        (fun z0 => ∫ t in Set.Ioi (4 : ℝ), F z0 t)
          = primePowerScaleFourCorrectionMellinAboveFour := by
      funext z0
      rfl
    rw [← hfun]
    exact hz
  exact (Complex.analyticAt_iff_eventually_differentiableAt
    (f := primePowerScaleFourCorrectionMellinAboveFour)).2 hDiff'

theorem analyticOnNhd_primePowerScaleFourCorrectionMellinAboveFour :
    AnalyticOnNhd ℂ
      primePowerScaleFourCorrectionMellinAboveFour
      {s : ℂ | (1 : ℝ) / 2 < s.re} := by
  intro s hs
  simpa [primePowerScaleFourCorrectionMellinAboveFour] using
    analyticAt_primePowerScaleFourCorrectionMellinAboveFour (s := s) hs

theorem thetaScaleFourDefectReal_eq_psi_add_primePowerScaleFourCorrection
    (t : ℝ) :
    thetaScaleFourDefectReal t =
      psiScaleFourDefectReal t + primePowerScaleFourCorrection t := by
  unfold thetaScaleFourDefectReal psiScaleFourDefectReal
    primePowerScaleFourCorrection
  rw [thetaPsiPrimePowerCorrection_eq_sub t,
    thetaPsiPrimePowerCorrection_eq_sub (t / 4)]
  ring

theorem thetaScaleFourDefectReal_sub_psi_eq_primePowerScaleFourCorrection
    (t : ℝ) :
    thetaScaleFourDefectReal t - psiScaleFourDefectReal t =
      primePowerScaleFourCorrection t := by
  rw [thetaScaleFourDefectReal_eq_psi_add_primePowerScaleFourCorrection t]
  ring

noncomputable def thetaScaleFourMellinAboveFour (s : ℂ) : ℂ :=
  ∫ t in Set.Ioi (4 : ℝ),
    (thetaScaleFourDefectReal t : ℂ) * (t : ℂ) ^ (-s - 1)

noncomputable def scaleFourThetaMellinContinuation (s : ℂ) : ℂ :=
  scaleFourPsiMellinContinuation s
    + primePowerScaleFourCorrectionMellinAboveFour s

theorem psiScaleFourMellinIntegrand_integrableOn_Ioi_four_re_gt_one
    {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn
      (fun t : ℝ => (psiScaleFourDefectReal t : ℂ) * (t : ℂ) ^ (-s - 1))
      (Set.Ioi (4 : ℝ)) MeasureTheory.volume := by
  let f : ℝ → ℂ := fun t =>
    (psiErrorReal t : ℂ) * (t : ℂ) ^ (-s - 1)
  let g : ℝ → ℂ := fun t =>
    (psiErrorReal (t / 4) : ℂ) * (t : ℂ) ^ (-s - 1)
  have hf : IntegrableOn f (Set.Ioi (4 : ℝ)) MeasureTheory.volume := by
    have hglobal :
        IntegrableOn f (Set.Ioi (1 : ℝ)) MeasureTheory.volume := by
      simpa [f] using
        psiErrorMellinIntegrand_integrableOn_Ioi_one_re_gt_one (s := s) hs
    exact hglobal.mono_set (by
      intro t ht
      exact lt_trans (by norm_num : (1 : ℝ) < 4) ht)
  have hg : IntegrableOn g (Set.Ioi (4 : ℝ)) MeasureTheory.volume := by
    simpa [g] using
      psiErrorScaledMellinIntegrand_integrableOn_Ioi_four_re_gt_one (s := s) hs
  have hsub : IntegrableOn (fun t : ℝ => f t - g t)
      (Set.Ioi (4 : ℝ)) MeasureTheory.volume := hf.sub hg
  refine IntegrableOn.congr_fun hsub (fun t ht => ?_) measurableSet_Ioi
  dsimp [f, g]
  unfold psiScaleFourDefectReal
  push_cast
  ring

theorem thetaScaleFourMellinAboveFour_eq_psi_add_primePower_re_gt_one
    {s : ℂ} (hs : 1 < s.re) :
    thetaScaleFourMellinAboveFour s =
      psiScaleFourMellinAboveFour s
        + primePowerScaleFourCorrectionMellinAboveFour s := by
  have hpsi :
      IntegrableOn
        (fun t : ℝ => (psiScaleFourDefectReal t : ℂ) * (t : ℂ) ^ (-s - 1))
        (Set.Ioi (4 : ℝ)) MeasureTheory.volume :=
    psiScaleFourMellinIntegrand_integrableOn_Ioi_four_re_gt_one (s := s) hs
  have hcorr :
      IntegrableOn
        (fun t : ℝ =>
          (primePowerScaleFourCorrection t : ℂ) * (t : ℂ) ^ (-s - 1))
        (Set.Ioi (4 : ℝ)) MeasureTheory.volume :=
    primePowerScaleFourCorrectionMellinIntegrand_integrableOn_Ioi_four
      (s := s) (by linarith)
  have hpoint : ∀ t : ℝ, t ∈ Set.Ioi (4 : ℝ) →
      (thetaScaleFourDefectReal t : ℂ) * (t : ℂ) ^ (-s - 1)
        =
      (psiScaleFourDefectReal t : ℂ) * (t : ℂ) ^ (-s - 1)
        + (primePowerScaleFourCorrection t : ℂ) * (t : ℂ) ^ (-s - 1) := by
    intro t _ht
    rw [thetaScaleFourDefectReal_eq_psi_add_primePowerScaleFourCorrection t]
    push_cast
    ring
  unfold thetaScaleFourMellinAboveFour psiScaleFourMellinAboveFour
    primePowerScaleFourCorrectionMellinAboveFour
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hpoint,
    MeasureTheory.integral_add hpsi hcorr]

theorem thetaScaleFourMellinAboveFour_eq_scaleFourThetaMellinContinuation_re_gt_one
    {s : ℂ} (hs : 1 < s.re) :
    thetaScaleFourMellinAboveFour s =
      scaleFourThetaMellinContinuation s := by
  rw [thetaScaleFourMellinAboveFour_eq_psi_add_primePower_re_gt_one (s := s) hs,
    psiScaleFourMellinAboveFour_eq_scaleFourPsiMellinContinuation_re_gt_one (s := s) hs]
  unfold scaleFourThetaMellinContinuation
  rfl

theorem analyticOnNhd_scaleFourTheta_minus_scaleFourPsi :
    AnalyticOnNhd ℂ
      (fun s => scaleFourThetaMellinContinuation s - scaleFourPsiMellinContinuation s)
      {s : ℂ | (1 : ℝ) / 2 < s.re} := by
  intro s hs
  have hcorr := analyticOnNhd_primePowerScaleFourCorrectionMellinAboveFour s hs
  simpa [scaleFourThetaMellinContinuation, sub_eq_add_neg, add_comm, add_left_comm,
    add_assoc] using hcorr

/-- Algebraic form of the intended scale-four `psi` Mellin identity once the compact-boundary
change of variables is available.  This theorem deliberately depends on the explicit equality
`hchange`; it does not define the Mellin transform by the right-hand side. -/
theorem psiScaleFourMellinAboveFour_eq_of_change_of_variables
    (hsub : Subexponential psiMellinLocalEnergy) {s : ℂ} (hs : 1 < s.re)
    (hchange :
      psiScaleFourMellinAboveFour s =
        (1 - (4 : ℂ) ^ (-s)) * psiErrorMellin s
          - psiScaleFourBoundaryOneToFour s) :
    psiScaleFourMellinAboveFour s =
      scaleFourPsiMellinContinuation s := by
  rw [hchange, scaleFourPsiMellinContinuation,
    psiErrorMellin_eq_zeta_logDeriv hsub hs]

/-! ## 7. Nonzero scale-four coefficient at a nontrivial zero -/

theorem one_sub_four_cpow_neg_zero_ne_zero
    {ρ : ℂ}
    (hρ : IsNontrivialZetaZero ρ) :
    1 - (4 : ℂ) ^ (-ρ) ≠ 0 := by
  intro h
  have hre : 0 < ρ.re := (isNontrivialZetaZero_re_mem_Ioo hρ).1
  have hpow_lt : ‖(4 : ℂ) ^ (-ρ)‖ < 1 := by
    change ‖((4 : ℝ) : ℂ) ^ (-ρ)‖ < 1
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hneg : (-ρ).re < 0 := by
      simp [hre]
    simpa using Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 4) hneg
  have hpow_eq_one : (4 : ℂ) ^ (-ρ) = 1 := by
    linear_combination -h
  have hnorm_one : ‖(4 : ℂ) ^ (-ρ)‖ = 1 := by
    rw [hpow_eq_one, norm_one]
  linarith

/-- Explicit scale-four residue coefficient carried by the `-ζ'/ζ` principal part. -/
noncomputable def explicitNonzeroScaleFourResidue (ρ : ℂ) : ℂ :=
  (1 - (4 : ℂ) ^ (-ρ)) * (-(zetaZeroMultiplicity ρ : ℂ))

theorem explicitNonzeroScaleFourResidue_ne_zero
    {ρ : ℂ} (hρ : IsNontrivialZetaZero ρ) :
    explicitNonzeroScaleFourResidue ρ ≠ 0 := by
  unfold explicitNonzeroScaleFourResidue
  exact mul_ne_zero (one_sub_four_cpow_neg_zero_ne_zero hρ)
    (neg_ne_zero.mpr (by exact_mod_cast (zetaZeroMultiplicity_pos hρ.1).ne'))

theorem scaleFour_frozen_negLogDeriv_has_nonzero_zero_principal_part
    {ρ : ℂ} (hρ : IsNontrivialZetaZero ρ) :
    ((fun s : ℂ =>
        (1 - (4 : ℂ) ^ (-ρ)) * (-logDeriv riemannZeta s))
      - fun s : ℂ => explicitNonzeroScaleFourResidue ρ / (s - ρ))
      =O[𝓝[≠] ρ] (1 : ℂ → ℂ) := by
  have hbase := neg_logDeriv_riemannZeta_sub_principal_zero_isBigO hρ.1
  have hscaled :=
    Asymptotics.IsBigO.const_mul_left hbase (1 - (4 : ℂ) ^ (-ρ))
  refine hscaled.congr' ?_ (EventuallyEq.rfl)
  filter_upwards with s
  simp only [Pi.sub_apply]
  unfold explicitNonzeroScaleFourResidue
  ring

/-- Correct canonical scale-four theta amplitude at a nontrivial zero for the continuation
with the `logDeriv ζ(s) / s` factor. -/
noncomputable def canonicalScaleFourThetaZeroAmplitude
    (ρ : ℂ) : ℂ :=
  (1 - (4 : ℂ) ^ (-ρ)) * (zetaZeroMultiplicity ρ : ℂ) / ρ

theorem canonicalScaleFourThetaZeroAmplitude_ne_zero
    {ρ : ℂ} (hρ : IsNontrivialZetaZero ρ) :
    canonicalScaleFourThetaZeroAmplitude ρ ≠ 0 := by
  unfold canonicalScaleFourThetaZeroAmplitude
  have hm : (zetaZeroMultiplicity ρ : ℂ) ≠ 0 := by
    exact_mod_cast (zetaZeroMultiplicity_pos hρ.1).ne'
  exact div_ne_zero
    (mul_ne_zero (one_sub_four_cpow_neg_zero_ne_zero hρ) hm)
    (zetaZero_ne_zero hρ.1)

theorem canonicalScaleFourThetaZeroAmplitude_eq_factor_mul_P5
    {ρ : ℂ} (hρ : IsNontrivialZetaZero ρ) :
    canonicalScaleFourThetaZeroAmplitude ρ
      =
    -(1 - (4 : ℂ) ^ (-ρ))
      * explicitFormulaZeroModeAmplitude ⟨ρ, hρ⟩ := by
  have hρ0 : ρ ≠ 0 := zetaZero_ne_zero hρ.1
  unfold canonicalScaleFourThetaZeroAmplitude explicitFormulaZeroModeAmplitude
  field_simp [hρ0]

/-- The true moving theta factor `(1 - 4^{-s}) / s` carries the logarithmic-derivative
principal part with the canonical theta amplitude.  The proof keeps the factor mobile:
the quotient `(g(s) - g(ρ))/(s - ρ)` is bounded by differentiability of `g` at `ρ`. -/
theorem scaleFourTheta_logDeriv_mobile_factor_sub_principal_isBigO
    {ρ : ℂ}
    (hρ : IsNontrivialZetaZero ρ) :
    ((fun s : ℂ =>
        ((1 - (4 : ℂ) ^ (-s)) / s) * logDeriv riemannZeta s)
      - fun s : ℂ =>
        canonicalScaleFourThetaZeroAmplitude ρ / (s - ρ))
      =O[𝓝[≠] ρ] (1 : ℂ → ℂ) := by
  let g : ℂ → ℂ := fun s => (1 - (4 : ℂ) ^ (-s)) / s
  let m : ℂ := zetaZeroMultiplicity ρ
  have hbaseNeg := neg_logDeriv_riemannZeta_sub_principal_zero_isBigO hρ.1
  have hbase :
      ((logDeriv riemannZeta) - fun s : ℂ => m / (s - ρ))
        =O[𝓝[≠] ρ] (1 : ℂ → ℂ) := by
    refine hbaseNeg.neg_left.congr' ?_ (EventuallyEq.rfl)
    filter_upwards with s
    dsimp [m]
    ring
  have hg_analytic : AnalyticAt ℂ g ρ := by
    have hpow : AnalyticAt ℂ (fun s : ℂ => (4 : ℂ) ^ (-s)) ρ := by
      have hbase4 : AnalyticAt ℂ (fun z : ℂ => (4 : ℂ) ^ z) (-ρ) :=
        analyticAt_const_cpow_of_pos (by norm_num : (0 : ℝ) < 4) (-ρ)
      have hneg : AnalyticAt ℂ (fun s : ℂ => -s) ρ := analyticAt_id.neg
      change AnalyticAt ℂ (fun s : ℂ => (4 : ℂ) ^ ((fun z : ℂ => -z) s)) ρ
      exact hbase4.comp hneg
    have hnum : AnalyticAt ℂ (fun s : ℂ => 1 - (4 : ℂ) ^ (-s)) ρ :=
      analyticAt_const.sub hpow
    exact hnum.div analyticAt_id (zetaZero_ne_zero hρ.1)
  have hg_bdd : g =O[𝓝[≠] ρ] (1 : ℂ → ℂ) := by
    exact (hg_analytic.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℂ
  have hmain : (fun s : ℂ => g s * (logDeriv riemannZeta s - m / (s - ρ)))
      =O[𝓝[≠] ρ] (1 : ℂ → ℂ) := by
    have hprod :
        (fun s : ℂ => g s * (logDeriv riemannZeta s - m / (s - ρ)))
          =O[𝓝[≠] ρ] ((1 : ℂ → ℂ) * (1 : ℂ → ℂ)) :=
      hg_bdd.mul hbase
    simpa using hprod
  have hslope_bdd :
      (fun s : ℂ => (g s - g ρ) / (s - ρ))
        =O[𝓝[≠] ρ] (1 : ℂ → ℂ) := by
    have hcont : ContinuousAt (dslope g ρ) ρ :=
      continuousAt_dslope_same.2 hg_analytic.differentiableAt
    have hO : dslope g ρ =O[𝓝 ρ] (1 : ℂ → ℂ) :=
      hcont.norm.isBoundedUnder_le.isBigO_one ℂ
    have hO' : dslope g ρ =O[𝓝[≠] ρ] (1 : ℂ → ℂ) :=
      IsBigO.mono hO nhdsWithin_le_nhds
    simpa [slope_fun_def_field] using
      hO'.congr' (dslope_eventuallyEq_slope_nhdsNE (f := g) (a := ρ)) (EventuallyEq.rfl)
  have hmove : (fun s : ℂ => m * ((g s - g ρ) / (s - ρ)))
      =O[𝓝[≠] ρ] (1 : ℂ → ℂ) :=
    Asymptotics.IsBigO.const_mul_left hslope_bdd m
  have hsum := hmain.add hmove
  refine hsum.congr' ?_ (EventuallyEq.rfl)
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hsne : s - ρ ≠ 0 := sub_ne_zero.mpr hs
  simp only [Pi.sub_apply]
  unfold g m canonicalScaleFourThetaZeroAmplitude
  field_simp [hsne, zetaZero_ne_zero hρ.1]
  ring

/-! ## 8. Local grammar-sector meromorphic-continuation interface -/

/-- Local continuation contract for one sector.  The right-half-plane agreement is kept as
an explicit predicate supplied by the caller; this file does not manufacture a sector
continuation. -/
structure GrammarSectorMeromorphicContinuationAt
    (τ : Transform6) (ρ : ℂ) where
  continuation : ℂ → ℂ
  meromorphicAt : MeromorphicAt continuation ρ
  agreesOnRightHalfPlane : Prop

/-- A family of four sector continuations whose finite residue sum is known to recompose the
global scale-four zero residue. -/
structure GrammarSectorMeromorphicFamilyAt (ρ : ℂ) where
  sector : ∀ τ : Transform6, GrammarSectorMeromorphicContinuationAt τ ρ
  residue_sum_eq_global :
    ∑ τ : Transform6, residue (sector τ).continuation ρ
      = explicitNonzeroScaleFourResidue ρ

noncomputable def grammarSectorResidue
    {ρ : ℂ} (F : GrammarSectorMeromorphicFamilyAt ρ) (τ : Transform6) : ℂ :=
  residue (F.sector τ).continuation ρ

theorem grammar_sector_residue_sum_eq_global_residue
    {ρ : ℂ} (F : GrammarSectorMeromorphicFamilyAt ρ) :
    ∑ τ : Transform6, grammarSectorResidue F τ
      = explicitNonzeroScaleFourResidue ρ := by
  simpa [grammarSectorResidue] using F.residue_sum_eq_global

theorem exists_nonzero_grammar_sector_residue_at_zero
    {ρ : ℂ}
    (hρ : IsNontrivialZetaZero ρ)
    (F : GrammarSectorMeromorphicFamilyAt ρ) :
    ∃ τ : Transform6,
      grammarSectorResidue F τ ≠ 0 := by
  classical
  by_contra hnone
  push Not at hnone
  have hsum_zero : ∑ τ : Transform6, grammarSectorResidue F τ = 0 := by
    simp [hnone]
  have hglobal_zero : explicitNonzeroScaleFourResidue ρ = 0 := by
    rw [← grammar_sector_residue_sum_eq_global_residue F, hsum_zero]
  exact explicitNonzeroScaleFourResidue_ne_zero hρ hglobal_zero

noncomputable def grammarSpectralResidue
    {ρ : ℂ} (F : GrammarSectorMeromorphicFamilyAt ρ) :
    Transform6 → ℂ :=
  fun τ => grammarSectorResidue F τ

theorem grammarSpectralResidue_sum
    {ρ : ℂ}
    (_hρ : IsNontrivialZetaZero ρ)
    (F : GrammarSectorMeromorphicFamilyAt ρ) :
    ∑ τ : Transform6, grammarSpectralResidue F τ
      =
    explicitNonzeroScaleFourResidue ρ := by
  simpa [grammarSpectralResidue] using grammar_sector_residue_sum_eq_global_residue F

theorem grammarSpectralResidue_ne_zero
    {ρ : ℂ}
    (hρ : IsNontrivialZetaZero ρ)
    (F : GrammarSectorMeromorphicFamilyAt ρ) :
    grammarSpectralResidue F ≠ 0 := by
  intro hzero
  have hsum_zero : ∑ τ : Transform6, grammarSpectralResidue F τ = 0 := by
    simp [hzero]
  have hglobal_zero : explicitNonzeroScaleFourResidue ρ = 0 := by
    rw [← grammarSpectralResidue_sum hρ F, hsum_zero]
  exact explicitNonzeroScaleFourResidue_ne_zero hρ hglobal_zero

/-! ## 9. Zero-mode state and scale-four action -/

noncomputable def grammarZeroModeState
    (ρ : ℂ)
    (v : Transform6 → ℂ)
    (U : ℝ) :
    Transform6 → ℂ :=
  fun τ =>
    v τ *
      Complex.exp
        ((ρ - ((1/2 : ℝ) : ℂ)) * (U : ℂ))

theorem grammarZeroModeState_scale_four
    (ρ : ℂ)
    (v : Transform6 → ℂ)
    (U : ℝ) :
    grammarZeroModeState ρ v (U + Real.log 4)
      =
    fun τ =>
      Complex.exp
        ((ρ - ((1/2 : ℝ) : ℂ))
          * (Real.log 4 : ℂ))
      *
      grammarZeroModeState ρ v U τ := by
  funext τ
  unfold grammarZeroModeState
  rw [show (((U + Real.log 4 : ℝ) : ℂ)
      = (Real.log 4 : ℂ) + (U : ℂ)) by push_cast; ring]
  rw [mul_add, Complex.exp_add]
  ring

/-! ## 9b. Positive sector energy for the true residual coordinate type -/

/-- Positive quadratic energy on the four genuine `Transform6` sector coordinates. -/
noncomputable def grammarResidueEnergy
    (v : Transform6 → ℂ) : ℝ :=
  ∑ τ : Transform6, ‖v τ‖ ^ 2

theorem grammarResidueEnergy_nonneg
    (v : Transform6 → ℂ) :
    0 ≤ grammarResidueEnergy v := by
  unfold grammarResidueEnergy
  exact Finset.sum_nonneg fun τ _ => sq_nonneg ‖v τ‖

theorem exists_nonzero_sector_of_vector_ne_zero
    {v : Transform6 → ℂ} (hv : v ≠ 0) :
    ∃ τ : Transform6, v τ ≠ 0 := by
  classical
  by_contra hnone
  push_neg at hnone
  exact hv (funext hnone)

theorem grammarResidueEnergy_pos_of_nonzero
    {v : Transform6 → ℂ} (hv : v ≠ 0) :
    0 < grammarResidueEnergy v := by
  classical
  obtain ⟨τ0, hτ0⟩ := exists_nonzero_sector_of_vector_ne_zero hv
  unfold grammarResidueEnergy
  have hsingle :
      ‖v τ0‖ ^ 2 ≤ ∑ τ : Transform6, ‖v τ‖ ^ 2 :=
    Finset.single_le_sum
      (fun τ _ => sq_nonneg ‖v τ‖)
      (Finset.mem_univ τ0)
  exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hτ0)) hsingle

/-- Positive quadratic energy of the sector zero-mode orbit. -/
noncomputable def grammarZeroModeEnergy
    (ρ : ℂ) (v : Transform6 → ℂ) (U : ℝ) : ℝ :=
  ∑ τ : Transform6, ‖zeroMode ρ (v τ) U‖ ^ 2

theorem grammarZeroModeEnergy_nonneg
    (ρ : ℂ) (v : Transform6 → ℂ) (U : ℝ) :
    0 ≤ grammarZeroModeEnergy ρ v U := by
  unfold grammarZeroModeEnergy
  exact Finset.sum_nonneg fun τ _ => sq_nonneg ‖zeroMode ρ (v τ) U‖

theorem grammarZeroModeEnergy_exact_growth
    (ρ : ℂ) (v : Transform6 → ℂ) (U : ℝ) :
    grammarZeroModeEnergy ρ v U
      =
    grammarResidueEnergy v
      * Real.exp (2 * (ρ.re - 1 / 2) * U) := by
  classical
  unfold grammarZeroModeEnergy grammarResidueEnergy
  simp_rw [zeroMode_norm]
  calc
    ∑ x : Transform6, (‖v x‖ * Real.exp ((ρ.re - 1 / 2) * U)) ^ 2
        =
      ∑ x : Transform6, ‖v x‖ ^ 2
        * Real.exp (2 * (ρ.re - 1 / 2) * U) := by
          apply Finset.sum_congr rfl
          intro τ _
          have hexp_sq :
              Real.exp ((ρ.re - 1 / 2) * U) ^ 2
                = Real.exp (2 * (ρ.re - 1 / 2) * U) := by
            calc
              Real.exp ((ρ.re - 1 / 2) * U) ^ 2
                  =
                Real.exp ((ρ.re - 1 / 2) * U)
                  * Real.exp ((ρ.re - 1 / 2) * U) := by ring
              _ =
                Real.exp (((ρ.re - 1 / 2) * U) + ((ρ.re - 1 / 2) * U)) := by
                  rw [Real.exp_add]
              _ = Real.exp (2 * (ρ.re - 1 / 2) * U) := by
                  congr 1
                  ring
          calc
            (‖v τ‖ * Real.exp ((ρ.re - 1 / 2) * U)) ^ 2
                = ‖v τ‖ ^ 2 * Real.exp ((ρ.re - 1 / 2) * U) ^ 2 := by
                  ring
            _ = ‖v τ‖ ^ 2 * Real.exp (2 * (ρ.re - 1 / 2) * U) := by
                  rw [hexp_sq]
    _ =
      (∑ τ : Transform6, ‖v τ‖ ^ 2)
        * Real.exp (2 * (ρ.re - 1 / 2) * U) := by
          rw [Finset.sum_mul]

theorem sectorGlobalCoord_norm_sq_le_four_mul_energy
    (v : Transform6 → ℂ) :
    ‖sectorGlobalCoord v‖ ^ 2
      ≤ 4 * grammarResidueEnergy v := by
  let a := ‖v Transform6.tau11‖
  let b := ‖v Transform6.tau15‖
  let c := ‖v Transform6.tau51‖
  let d := ‖v Transform6.tau55‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hc : 0 ≤ c := norm_nonneg _
  have hd : 0 ≤ d := norm_nonneg _
  have hnorm :
      ‖sectorGlobalCoord v‖ ≤ a + b + c + d := by
    unfold sectorGlobalCoord
    have h1 :
        ‖v Transform6.tau11 + v Transform6.tau15
            + v Transform6.tau51 + v Transform6.tau55‖
          ≤
        ‖v Transform6.tau11 + v Transform6.tau15
            + v Transform6.tau51‖
          + ‖v Transform6.tau55‖ :=
      norm_add_le
        (v Transform6.tau11 + v Transform6.tau15 + v Transform6.tau51)
        (v Transform6.tau55)
    have h2 :
        ‖v Transform6.tau11 + v Transform6.tau15
            + v Transform6.tau51‖
          ≤
        ‖v Transform6.tau11 + v Transform6.tau15‖
          + ‖v Transform6.tau51‖ :=
      norm_add_le
        (v Transform6.tau11 + v Transform6.tau15)
        (v Transform6.tau51)
    have h3 :
        ‖v Transform6.tau11 + v Transform6.tau15‖
          ≤
        ‖v Transform6.tau11‖ + ‖v Transform6.tau15‖ :=
      norm_add_le (v Transform6.tau11) (v Transform6.tau15)
    dsimp [a, b, c, d] at *
    linarith
  have hcs :
      (a + b + c + d) ^ 2 ≤
        4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d),
      sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]
  have hsqmono :
      ‖sectorGlobalCoord v‖ ^ 2 ≤ (a + b + c + d) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have henergy :
      grammarResidueEnergy v = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
    unfold grammarResidueEnergy
    rw [show (Finset.univ : Finset Transform6)
        = {Transform6.tau11, Transform6.tau15, Transform6.tau51, Transform6.tau55} by decide]
    simp [a, b, c, d]
    ring
  calc
    ‖sectorGlobalCoord v‖ ^ 2 ≤ (a + b + c + d) ^ 2 := hsqmono
    _ ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := hcs
    _ = 4 * grammarResidueEnergy v := by rw [henergy]

/-- Exact positive energy in the `{global,state,cross,coboundary}` basis after
the coboundary coordinate vanishes. -/
theorem grammarResidueEnergy_basis_formula_of_coboundary_zero
    (v : Transform6 → ℂ) (hcob : sectorCoboundaryCoord v = 0) :
    grammarResidueEnergy v
      =
    ‖sectorGlobalCoord v - sectorStateCoord v - sectorCrossCoord v / 2‖ ^ 2
      + ‖sectorStateCoord v - sectorCrossCoord v / 2‖ ^ 2
      + ‖sectorCrossCoord v‖ ^ 2 / 2 := by
  unfold grammarResidueEnergy
  rw [show (Finset.univ : Finset Transform6)
      = {Transform6.tau11, Transform6.tau15, Transform6.tau51, Transform6.tau55} by decide]
  simp
  rw [sector_tau11_from_global_state_cross_coboundary v,
    sector_tau15_from_cross_coboundary v,
    sector_tau51_from_cross_coboundary v,
    sector_tau55_from_state_cross_coboundary v,
    hcob]
  simp
  ring_nf

theorem grammarResidueEnergy_pos_of_globalCoord_ne_zero
    {v : Transform6 → ℂ} (hg : sectorGlobalCoord v ≠ 0) :
    0 < grammarResidueEnergy v := by
  apply grammarResidueEnergy_pos_of_nonzero
  intro hv
  exact hg (by simp [sectorGlobalCoord, hv])

/-! ### Canonical theta-residue consequences for a genuine grammar quotient state -/

theorem grammar_residue_state_ne_zero_of_theta_global
    {ρ : ℂ}
    (hρ : IsNontrivialZetaZero ρ)
    {v : Transform6 → ℂ}
    (hglobal : sectorGlobalCoord v = canonicalScaleFourThetaZeroAmplitude ρ) :
    v ≠ 0 := by
  intro hv
  have hglobal_zero : sectorGlobalCoord v = 0 := by simp [hv, sectorGlobalCoord]
  have htheta_zero : canonicalScaleFourThetaZeroAmplitude ρ = 0 := by
    rw [← hglobal, hglobal_zero]
  exact canonicalScaleFourThetaZeroAmplitude_ne_zero hρ htheta_zero

theorem grammar_residue_energy_pos_of_theta_global
    {ρ : ℂ}
    (hρ : IsNontrivialZetaZero ρ)
    {v : Transform6 → ℂ}
    (hglobal : sectorGlobalCoord v = canonicalScaleFourThetaZeroAmplitude ρ) :
    0 < grammarResidueEnergy v := by
  exact grammarResidueEnergy_pos_of_nonzero
    (grammar_residue_state_ne_zero_of_theta_global hρ hglobal)

theorem grammar_residue_energy_basis_formula_of_theta_global_coboundary_zero
    {ρ : ℂ}
    (_hρ : IsNontrivialZetaZero ρ)
    (v : Transform6 → ℂ)
    (hglobal : sectorGlobalCoord v = canonicalScaleFourThetaZeroAmplitude ρ)
    (hcob : sectorCoboundaryCoord v = 0) :
    grammarResidueEnergy v
      =
    ‖canonicalScaleFourThetaZeroAmplitude ρ - sectorStateCoord v - sectorCrossCoord v / 2‖ ^ 2
      + ‖sectorStateCoord v - sectorCrossCoord v / 2‖ ^ 2
      + ‖sectorCrossCoord v‖ ^ 2 / 2 := by
  rw [grammarResidueEnergy_basis_formula_of_coboundary_zero v hcob, hglobal]

/-- The normalized global zero-mode energy is controlled by the positive sector energy. -/
theorem sectorGlobalZeroModeEnergy_le_four_mul_grammarZeroModeEnergy
    (ρ : ℂ) (v : Transform6 → ℂ) (U : ℝ) :
    ‖zeroMode ρ (sectorGlobalCoord v) U‖ ^ 2
      ≤ 4 * grammarZeroModeEnergy ρ v U := by
  rw [zeroMode_norm, grammarZeroModeEnergy_exact_growth]
  have hbase := sectorGlobalCoord_norm_sq_le_four_mul_energy v
  have hexp_nonneg :
      0 ≤ Real.exp ((ρ.re - 1 / 2) * U) :=
    Real.exp_pos _ |>.le
  have hexp_sq_nonneg :
      0 ≤ Real.exp (2 * (ρ.re - 1 / 2) * U) :=
    Real.exp_pos _ |>.le
  have hexp_sq :
      Real.exp ((ρ.re - 1 / 2) * U) ^ 2
        = Real.exp (2 * (ρ.re - 1 / 2) * U) := by
    calc
      Real.exp ((ρ.re - 1 / 2) * U) ^ 2
          =
        Real.exp ((ρ.re - 1 / 2) * U)
          * Real.exp ((ρ.re - 1 / 2) * U) := by ring
      _ =
        Real.exp (((ρ.re - 1 / 2) * U) + ((ρ.re - 1 / 2) * U)) := by
          rw [Real.exp_add]
      _ = Real.exp (2 * (ρ.re - 1 / 2) * U) := by
          congr 1
          ring
  calc
    (‖sectorGlobalCoord v‖ * Real.exp ((ρ.re - 1 / 2) * U)) ^ 2
        = ‖sectorGlobalCoord v‖ ^ 2
            * Real.exp (2 * (ρ.re - 1 / 2) * U) := by
          rw [mul_pow, hexp_sq]
    _ ≤ (4 * grammarResidueEnergy v)
            * Real.exp (2 * (ρ.re - 1 / 2) * U) := by
          exact mul_le_mul_of_nonneg_right hbase hexp_sq_nonneg
    _ = 4 * (grammarResidueEnergy v
            * Real.exp (2 * (ρ.re - 1 / 2) * U)) := by ring

theorem grammarZeroModeEnergy_subexponential_forces_re_le_half
    (ρ : ℂ) {v : Transform6 → ℂ} (hv : v ≠ 0)
    (hsub : Subexponential (fun U => grammarZeroModeEnergy ρ v U)) :
    ρ.re ≤ 1 / 2 := by
  by_contra hgt
  push Not at hgt
  set b : ℝ := ρ.re - 1 / 2 with hb
  have hbpos : 0 < b := by rw [hb]; linarith
  set E0 : ℝ := grammarResidueEnergy v with hE0def
  have hE0pos : 0 < E0 := by
    rw [hE0def]
    exact grammarResidueEnergy_pos_of_nonzero hv
  obtain ⟨C, hC, hbound⟩ := hsub b hbpos
  set U : ℝ := max 0 ((Real.log (C / E0) + 1) / b) with hU
  have hU0 : 0 ≤ U := le_max_left _ _
  have hUb : (Real.log (C / E0) + 1) / b ≤ U := le_max_right _ _
  have hkey' := hbound U hU0
  have hkey : E0 * Real.exp (2 * b * U) ≤ C * Real.exp (b * U) := by
    change grammarZeroModeEnergy ρ v U ≤ C * Real.exp (b * U) at hkey'
    rw [grammarZeroModeEnergy_exact_growth, ← hE0def] at hkey'
    rw [← hb] at hkey'
    simpa [E0, hE0def, mul_assoc] using hkey'
  have hsplit : Real.exp (2 * b * U) =
      Real.exp (b * U) * Real.exp (b * U) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hbexp : 0 < Real.exp (b * U) := Real.exp_pos _
  have hle : E0 * Real.exp (b * U) ≤ C := by
    have h1 : E0 * (Real.exp (b * U) * Real.exp (b * U))
        ≤ C * Real.exp (b * U) := by
      calc
        E0 * (Real.exp (b * U) * Real.exp (b * U))
            = E0 * Real.exp (2 * b * U) := by rw [hsplit]
        _ ≤ C * Real.exp (b * U) := hkey
    have h2 : E0 * Real.exp (b * U) * Real.exp (b * U)
        ≤ C * Real.exp (b * U) := by
      calc
        E0 * Real.exp (b * U) * Real.exp (b * U)
            = E0 * (Real.exp (b * U) * Real.exp (b * U)) := by ring
        _ ≤ C * Real.exp (b * U) := h1
    exact le_of_mul_le_mul_right h2 hbexp
  have hgeU : Real.log (C / E0) + 1 ≤ b * U := by
    have h := (div_le_iff₀ hbpos).mp hUb
    linarith
  have hCE : 0 < C / E0 := div_pos hC hE0pos
  have hexp_ge : Real.exp (Real.log (C / E0) + 1) ≤ Real.exp (b * U) :=
    Real.exp_le_exp.mpr hgeU
  rw [Real.exp_add, Real.exp_log hCE] at hexp_ge
  have hgt2 : C < E0 * Real.exp (b * U) := by
    have he1 : (1 : ℝ) < Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    have hCe : C < C * Real.exp 1 := by nlinarith
    calc
      C < C * Real.exp 1 := hCe
      _ = E0 * (C / E0 * Real.exp 1) := by field_simp
      _ ≤ E0 * Real.exp (b * U) := by
        exact mul_le_mul_of_nonneg_left hexp_ge (le_of_lt hE0pos)
  linarith

/-- A residual amplitude multiplying the modal term `exp(ρ U)`, after the canonical
`exp(-U/2)` normalization, is exactly the already-defined zero mode. -/
theorem residue_amplitude_to_zeroMode
    (ρ A : ℂ) (U : ℝ) :
    Complex.exp (-(((1 / 2 : ℝ) : ℂ) * (U : ℂ)))
        * (A * Complex.exp (ρ * (U : ℂ)))
      =
    zeroMode ρ A U := by
  unfold zeroMode
  calc
    Complex.exp (-(((1 / 2 : ℝ) : ℂ) * (U : ℂ)))
        * (A * Complex.exp (ρ * (U : ℂ)))
        =
      A * (Complex.exp (ρ * (U : ℂ))
        * Complex.exp (-(((1 / 2 : ℝ) : ℂ) * (U : ℂ)))) := by
        ring
    _ =
      A * Complex.exp (ρ * (U : ℂ)
        + -(((1 / 2 : ℝ) : ℂ) * (U : ℂ))) := by
        rw [Complex.exp_add]
    _ =
      A * Complex.exp ((ρ - ((1 / 2 : ℝ) : ℂ)) * (U : ℂ)) := by
        congr 1
        ring_nf

theorem grammarSpectralResidue_zeroModeState_nonzero
    {ρ : ℂ}
    (hρ : IsNontrivialZetaZero ρ)
    (F : GrammarSectorMeromorphicFamilyAt ρ)
    (U : ℝ) :
    grammarZeroModeState ρ (grammarSpectralResidue F) U ≠ 0 := by
  intro hstate
  have hv : grammarSpectralResidue F = 0 := by
    funext τ
    have hτ := congrFun hstate τ
    unfold grammarZeroModeState at hτ
    have hexp : Complex.exp ((ρ - ((1 / 2 : ℝ) : ℂ)) * (U : ℂ)) ≠ 0 :=
      Complex.exp_ne_zero _
    have hmul0 : grammarSpectralResidue F τ
        * Complex.exp ((ρ - ((1 / 2 : ℝ) : ℂ)) * (U : ℂ)) = 0 := by
      simpa using hτ
    exact (mul_eq_zero.mp hmul0).resolve_right hexp
  exact grammarSpectralResidue_ne_zero hρ F hv

/-! ## 10. Abstract scale-orbit rigidity reductions -/

theorem real_norm_le_one_of_pow_bounded
    {r : ℝ}
    (hbounded : ∃ C : ℝ, ∀ n : ℕ, r ^ n ≤ C) :
    r ≤ 1 := by
  by_contra hnot
  have hrgt : 1 < r := lt_of_not_ge hnot
  rcases hbounded with ⟨C, hC⟩
  have htend : Tendsto (fun n : ℕ => r ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hrgt
  have hEventually : ∀ᶠ n : ℕ in atTop, C < r ^ n := by
    exact htend.eventually (eventually_gt_atTop C)
  rcases eventually_atTop.1 hEventually with ⟨N, hN⟩
  exact (not_lt_of_ge (hC N)) (hN N le_rfl)

theorem scale_eigenvalue_norm_le_one_of_power_bounded
    {lam : ℂ}
    (hbounded : ∃ C : ℝ, ∀ n : ℕ, ‖lam‖ ^ n ≤ C) :
    ‖lam‖ ≤ 1 :=
  real_norm_le_one_of_pow_bounded hbounded

theorem scale_eigenvector_bounded_orbit_forces_norm_le_one
    {lam v : ℂ}
    (hv : v ≠ 0)
    (hbounded : ∃ C : ℝ, ∀ n : ℕ, ‖lam ^ n * v‖ ≤ C) :
    ‖lam‖ ≤ 1 := by
  apply scale_eigenvalue_norm_le_one_of_power_bounded
  rcases hbounded with ⟨C, hC⟩
  have hvnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  refine ⟨C / ‖v‖, ?_⟩
  intro n
  have h := hC n
  rw [norm_mul, norm_pow] at h
  exact (le_div_iff₀ hvnorm).mpr h

theorem scale4_eigenvalue_norm_le_one_implies_re_le_half
    {ρ : ℂ}
    (h : ‖(4 : ℂ) ^ (ρ - ((1 / 2 : ℝ) : ℂ))‖ ≤ 1) :
    ρ.re ≤ (1 / 2 : ℝ) := by
  have hnorm_eq :
      ‖(4 : ℂ) ^ (ρ - ((1 / 2 : ℝ) : ℂ))‖
        =
      (4 : ℝ) ^ ((ρ - ((1 / 2 : ℝ) : ℂ)).re) := by
    exact Complex.norm_cpow_eq_rpow_re_of_pos (x := (4 : ℝ))
      (y := ρ - ((1 / 2 : ℝ) : ℂ)) (by norm_num : (0 : ℝ) < 4)
  have hpow : (4 : ℝ) ^ ((ρ - ((1 / 2 : ℝ) : ℂ)).re) ≤ 1 := by
    rwa [hnorm_eq] at h
  have hcases :=
    (Real.rpow_le_one_iff_of_pos
      (x := (4 : ℝ)) (y := ((ρ - ((1 / 2 : ℝ) : ℂ)).re))
      (by norm_num : (0 : ℝ) < 4)).mp hpow
  have hy : ((ρ - ((1 / 2 : ℝ) : ℂ)).re) ≤ 0 := by
    rcases hcases with hcase | hcase
    · exact hcase.2
    · have hbase : ¬ ((4 : ℝ) ≤ 1) := by norm_num
      exact False.elim (hbase hcase.1)
  have hre :
      ((ρ - ((1 / 2 : ℝ) : ℂ)).re) = ρ.re - (1 / 2 : ℝ) := by
    simp
  rw [hre] at hy
  linarith

end RhGap

/-! ## Axiom audit -/

#print axioms RhGap.card_Transform6
#print axioms RhGap.card_Transform6_prod
#print axioms RhGap.grammarClassOfPrimeValue_p
#print axioms RhGap.sum_grammarPrimeIndicator_eq_primeIndicator
#print axioms RhGap.grammarPotentialV2_prime_eq_zero_iff
#print axioms RhGap.grammarPotentialV2_prime_eq_one_iff
#print axioms RhGap.grammarTransformIndicator_tau11_eq
#print axioms RhGap.grammarTransformIndicator_tau15_eq
#print axioms RhGap.grammarTransformIndicator_tau51_eq
#print axioms RhGap.grammarTransformIndicator_tau55_eq
#print axioms RhGap.grammarCrossV2_abs_le_one
#print axioms RhGap.sum_grammarTransformIndicator_eq_one
#print axioms RhGap.grammar_tau15_sub_tau51_eq_potential_coboundary
#print axioms RhGap.grammar_tau15_add_tau51_eq_cross
#print axioms RhGap.four_transform_indicators_basis_decomposition
#print axioms RhGap.grammarPrimeIndicator_at_p
#print axioms RhGap.grammarSectorPrimeDirichlet_initial_tail_re_gt_one
#print axioms RhGap.grammarSectorPrimeDirichletInitial_explicit
#print axioms RhGap.primeDirichletWeight_summable_re_gt_one
#print axioms RhGap.grammarPrimeStateChi3_eq_one_iff
#print axioms RhGap.grammarPrimeStateChi3_eq_neg_one_iff
#print axioms RhGap.grammarPrimeStateChi3_sq
#print axioms RhGap.grammarPrimeStateChi3_abs
#print axioms RhGap.grammarCrossV2_eq_character_correlation
#print axioms RhGap.grammarCross_weighted_character_correlation_term
#print axioms RhGap.grammarCrossV2_eq_zero_iff_state_sign_eq
#print axioms RhGap.grammarCrossV2_eq_one_iff_state_sign_ne
#print axioms RhGap.grammarPrimeStateChi3_mul_eq_one_iff_cross_zero
#print axioms RhGap.grammarPrimeStateChi3_mul_eq_neg_one_iff_cross_one
#print axioms RhGap.globalPrimeDirichletTail_summable_re_gt_one
#print axioms RhGap.consecutivePrimeCharacterCorrelation_summable_re_gt_one
#print axioms RhGap.grammarCrossPrimeDirichletTail_summable_re_gt_one
#print axioms RhGap.finite_cross_tail_eq_global_tail_sub_character_correlation
#print axioms RhGap.grammarCrossPrimeDirichletTail_eq_global_tail_sub_character_correlation_re_gt_one
#print axioms RhGap.grammarSectorPrimeDirichlet_summable_re_gt_one
#print axioms RhGap.grammar_tau15_sub_tau51_weighted_term_eq_coboundary
#print axioms RhGap.grammar_tau15_add_tau51_weighted_term_eq_cross
#print axioms RhGap.transition_residue_weighted_cross_coboundary_term
#print axioms RhGap.finite_weighted_coboundary_summation_by_parts
#print axioms RhGap.finite_tau15_sub_tau51_weighted_tail_eq_coboundary
#print axioms RhGap.finite_tau15_add_tau51_weighted_tail_eq_cross
#print axioms RhGap.finite_transition_residue_weighted_tail_eq_cross_coboundary
#print axioms RhGap.transition_residue_weighted_cross_solved_term
#print axioms RhGap.grammarSectorPrimeDirichlet_tail_summable_re_gt_one
#print axioms RhGap.grammarPotentialCoboundaryDirichletTail_summable_re_gt_one
#print axioms RhGap.grammarTransitionResiduePrimeDirichletTail_summable_re_gt_one
#print axioms RhGap.grammarTransitionResiduePrimeDirichletTail_eq_cross_coboundary_re_gt_one
#print axioms RhGap.grammarCrossPrimeDirichletTail_eq_transition_sub_coboundary_re_gt_one
#print axioms RhGap.transformation_conditioned_increment_weighted_cross_identity
#print axioms RhGap.sector_tau15_from_cross_coboundary
#print axioms RhGap.sector_tau51_from_cross_coboundary
#print axioms RhGap.sector_tau55_from_state_cross_coboundary
#print axioms RhGap.sector_tau11_from_global_state_cross_coboundary
#print axioms RhGap.sector_tau15_eq_tau51_of_coboundary_zero
#print axioms RhGap.sector_eq_of_basis_coords_eq
#print axioms RhGap.sector_eq_of_global_state_cross_eq_of_coboundary_zero
#print axioms RhGap.grammar_residue_state_ne_zero_of_theta_global
#print axioms RhGap.grammar_residue_energy_pos_of_theta_global
#print axioms RhGap.grammar_residue_energy_basis_formula_of_theta_global_coboundary_zero
#print axioms RhGap.sum_grammarPrimeCount_eq_piReal
#print axioms RhGap.sum_grammarThetaSector_eq_chebyshevTheta
#print axioms RhGap.sum_grammarScaleFourThetaSector
#print axioms RhGap.thetaScaleFourDefectReal_eq_affine_sub_grammar_sectors
#print axioms RhGap.thetaScaleFourDefectMellinBlock_eq_grammar_sum
#print axioms RhGap.canonicalGrammarThetaDyadicMellinBlock_eq_sector_recomposition
#print axioms RhGap.psiErrorReal_linear_bound_on_Ioi_one
#print axioms RhGap.psiErrorMellinIntegrand_integrableOn_Ioi_one_re_gt_one
#print axioms RhGap.psiErrorIntegral_eq_zeta_logDeriv_re_gt_one
#print axioms RhGap.psiError_scale_four_change_of_variables_re_gt_one
#print axioms RhGap.psiScaleFourMellinAboveFour_eq_integral_re_gt_one
#print axioms RhGap.psiScaleFourMellinAboveFour_eq_scaleFourPsiMellinContinuation_re_gt_one
#print axioms RhGap.abs_primePowerScaleFourCorrection_le
#print axioms RhGap.primePowerScaleFourCorrectionMellinIntegrand_integrableOn_Ioi_four
#print axioms RhGap.analyticOnNhd_primePowerScaleFourCorrectionMellinAboveFour
#print axioms RhGap.thetaScaleFourDefectReal_eq_psi_add_primePowerScaleFourCorrection
#print axioms RhGap.thetaScaleFourDefectReal_sub_psi_eq_primePowerScaleFourCorrection
#print axioms RhGap.thetaScaleFourMellinAboveFour_eq_scaleFourThetaMellinContinuation_re_gt_one
#print axioms RhGap.analyticOnNhd_scaleFourTheta_minus_scaleFourPsi
#print axioms RhGap.psiScaleFourMellinAboveFour_eq_of_change_of_variables
#print axioms RhGap.one_sub_four_cpow_neg_zero_ne_zero
#print axioms RhGap.explicitNonzeroScaleFourResidue_ne_zero
#print axioms RhGap.scaleFour_frozen_negLogDeriv_has_nonzero_zero_principal_part
#print axioms RhGap.grammar_sector_residue_sum_eq_global_residue
#print axioms RhGap.exists_nonzero_grammar_sector_residue_at_zero
#print axioms RhGap.grammarSpectralResidue_sum
#print axioms RhGap.grammarSpectralResidue_ne_zero
#print axioms RhGap.grammarZeroModeState_scale_four
#print axioms RhGap.residue_amplitude_to_zeroMode
#print axioms RhGap.grammarSpectralResidue_zeroModeState_nonzero
#print axioms RhGap.real_norm_le_one_of_pow_bounded
#print axioms RhGap.scale_eigenvalue_norm_le_one_of_power_bounded
#print axioms RhGap.scale_eigenvector_bounded_orbit_forces_norm_le_one
#print axioms RhGap.scale4_eigenvalue_norm_le_one_implies_re_le_half

#print axioms RhGap.thetaScaleFourDefectReal_four
#print axioms RhGap.sum_grammarSecondScaleForcing_eq_chebyshev
#print axioms RhGap.thetaSecondScaleForcingReal_eq_theta_combination
#print axioms RhGap.thetaSecondScaleForcingReal_eq_neg_grammar_sum
#print axioms RhGap.thetaSecondScaleForcingReal_le_trivial
