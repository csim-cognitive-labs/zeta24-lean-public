/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.Round26CYCoboundaryLogBound
import RhGapCriterion.Round26CWTowerContactRigidity
import RhGapCriterion.Round26CNRightHalfRectangleIdentity

/-!
# Tour 26-DA — sharpening the coboundary log bound and welding the CW detector onto CN

This module has two independent parts.

## Part A — the factor `2` in the Tour 26-CY bound is removable

`Round26CYCoboundaryLogBound.lean` proved, by an explicit Abel (summation-by-parts) identity,
`|S N| ≤ 2 * Real.log (p N)` for the weighted oriented coboundary
`S N = ∑ n ∈ Finset.Ico 2 N, (phi (n+1) - phi n) * Real.log (p n)` with
`phi n = grammarPotentialV2 (p n % 6) ∈ {0,1}`. That bound used the ABSOLUTE VALUE of every
term in the interior Abel sum. Here we use instead the known SIGN of every interior term
(`phi k ≥ 0` and `a` is nondecreasing, so `phi k * (a (k-1) - a k) ≤ 0` for every `k`), which
gives the exact one-sided bounds `S N ≤ Real.log (p (N-1))` and
`-Real.log (p (N-1)) ≤ S N`, hence the optimal constant `1` instead of `2`:
`|S N| ≤ Real.log (p (N-1))`. This is a strictly sharper, still fully unconditional bound; it
does not change the qualitative reading of CY (a `log x` direction inside a `sqrt x` carrier is
still extinct at every useful order).

## Part B — welding the CW two-contact detector onto the CN terminal defect

`Round26CWTowerContactRigidity.lean` defines
`contactRatio beta gamma = Real.exp ((beta - 1/2) * Real.pi / gamma)` and proves it is an exact
reparametrisation of `beta`: `contactRatio beta gamma = 1 ↔ beta = 1/2` (for `gamma ≠ 0`). Taking
`Real.log` of both sides of the definition inverts it exactly:
`beta - 1/2 = (gamma / Real.pi) * Real.log (contactRatio beta gamma)`.

`Round26CNRightHalfRectangleIdentity.lean` proves the CN terminal weighted right-half defect is
the finite sum `∑ ρ ∈ rightHalfPositiveZerosFinset T, (ρ.re - 1/2) * (riemannZeta.order ρ : ℝ)`
over the already-existing strict right-half positive-height zero support
(`rightHalfPositiveZeros T`, `Round26CMRightHalfDefectBridge.lean`), on which every zero has
`0 < ρ.im` by construction. Substituting the inverted `contactRatio` identity termwise (legal
here because `ρ.im ≠ 0` on this exact support) rewrites the CN defect, TERM BY TERM AND EXACTLY,
as an additive functional of the CW two-contact ratio evaluated AT the zero's own coordinates:

  `D(T) = ∑ ρ ∈ rightHalfPositiveZerosFinset T,
      ((ρ.im / Real.pi) * Real.log (contactRatio ρ.re ρ.im)) * (riemannZeta.order ρ : ℝ)`.

As a corollary (using the already-compiled CN nonnegativity of each summand and positivity of
`riemannZeta.order` on this support), `D(T) = 0` iff every right-half contact ratio equals `1`.

## What this does NOT show

This file does **not** prove `D(T) = 0`, does **not** prove the coboundary channel carries no
pole, and does **not** show the cross channel (`Round26CW`'s `cross_not_coboundary`) carries the
defect. It is an EXACT REWRITING of an already-existing defect in already-existing detector
coordinates, nothing more. `contactRatio` remains exactly what CW already proved it to be: a
bijective reparametrisation of `beta`, not an independent constraint. LOCK-H remains open, and
`RIEMANN_HYPOTHESIS_PROVED` remains `false`.

No hypothesis is assumed anywhere in this file about `RH`, zero-freeness, boundary vanishing,
`W`, `N`, `N'(1/2,T)`, or any energy quantity: every theorem below is unconditional given the
already-compiled CY/CW/CM/CN infrastructure it is built from.
-/

noncomputable section

open Finset

namespace RhGap

/-! ## Part A — the sharpened (constant `1`) coboundary log bound -/

private theorem telescope_log_p_da (N : ℕ) (hN : 3 ≤ N) :
    ∑ k ∈ Finset.Ico 3 N, (Real.log (p k) - Real.log (p (k - 1)))
      = Real.log (p (N - 1)) - Real.log (p 2) := by
  rw [Finset.sum_Ico_eq_sum_range]
  have hrw : ∀ k : ℕ, Real.log (p (3 + k)) - Real.log (p (3 + k - 1))
      = Real.log (p (2 + (k + 1))) - Real.log (p (2 + k)) := by
    intro k
    have e1 : 3 + k = 2 + (k + 1) := by omega
    have e2 : 3 + k - 1 = 2 + k := by omega
    rw [e2, e1]
  simp only [hrw]
  rw [Finset.sum_range_sub (fun j => Real.log (p (2 + j))) (N - 3)]
  have e3 : 2 + (N - 3) = N - 1 := by omega
  have e4 : 2 + 0 = 2 := by omega
  rw [e3, e4]

private theorem telescope_log_p_da_neg (N : ℕ) (hN : 3 ≤ N) :
    ∑ k ∈ Finset.Ico 3 N, (Real.log (p (k - 1)) - Real.log (p k))
      = Real.log (p 2) - Real.log (p (N - 1)) := by
  have h := telescope_log_p_da N hN
  have heq : ∑ k ∈ Finset.Ico 3 N, (Real.log (p (k - 1)) - Real.log (p k))
      = -∑ k ∈ Finset.Ico 3 N, (Real.log (p k) - Real.log (p (k - 1))) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [heq, h]
  ring

theorem weighted_grammar_coboundary_le_log_p (N : ℕ) (hN : 3 ≤ N) :
    (∑ n ∈ Finset.Ico 2 N,
        ((grammarPotentialV2 (p (n + 1) % 6) : ℝ) - (grammarPotentialV2 (p n % 6) : ℝ))
          * Real.log (p n))
      ≤ Real.log (p (N - 1)) := by
  rw [weighted_grammar_coboundary_sum_by_parts N hN]
  set a : ℕ → ℝ := fun n => Real.log (p n) with ha
  set phi : ℕ → ℝ := fun n => (grammarPotentialV2 (p n % 6) : ℝ) with hphi
  have hphi01 : ∀ n, phi n = 0 ∨ phi n = 1 := fun n =>
    grammarPotentialV2_prime_eq_zero_or_one n
  have hphi_nonneg : ∀ n, 0 ≤ phi n := fun n => by
    rcases hphi01 n with h | h <;> rw [h] <;> norm_num
  have hphi_le_one : ∀ n, phi n ≤ 1 := fun n => by
    rcases hphi01 n with h | h <;> rw [h] <;> norm_num
  have ha_nonneg : ∀ n, 0 ≤ a n := fun n => log_p_nonneg n
  have ha_mono : ∀ {m n : ℕ}, m ≤ n → a m ≤ a n := fun {m n} h => log_p_monotone h
  have hterm_nonpos : ∀ k, phi k * (a (k - 1) - a k) ≤ 0 := by
    intro k
    have hdiff_le : a (k - 1) ≤ a k := by
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · simp [hk0]
      · exact ha_mono (by omega)
    exact mul_nonpos_of_nonneg_of_nonpos (hphi_nonneg k) (by linarith)
  have hT : ∑ k ∈ Finset.Ico 3 N, phi k * (a (k - 1) - a k) ≤ 0 :=
    Finset.sum_nonpos (fun k _ => hterm_nonpos k)
  have hphiN : phi N ≤ 1 := hphi_le_one N
  have haN1 : 0 ≤ a (N - 1) := ha_nonneg (N - 1)
  have hphi2 : 0 ≤ phi 2 := hphi_nonneg 2
  have ha2 : 0 ≤ a 2 := ha_nonneg 2
  have hb1 : phi N * a (N - 1) ≤ a (N - 1) := by
    calc phi N * a (N - 1) ≤ 1 * a (N - 1) :=
          mul_le_mul_of_nonneg_right hphiN haN1
      _ = a (N - 1) := by ring
  have hb2 : 0 ≤ phi 2 * a 2 := mul_nonneg hphi2 ha2
  linarith

theorem neg_log_p_le_weighted_grammar_coboundary (N : ℕ) (hN : 3 ≤ N) :
    -Real.log (p (N - 1))
      ≤ ∑ n ∈ Finset.Ico 2 N,
          ((grammarPotentialV2 (p (n + 1) % 6) : ℝ) - (grammarPotentialV2 (p n % 6) : ℝ))
            * Real.log (p n) := by
  rw [weighted_grammar_coboundary_sum_by_parts N hN]
  set a : ℕ → ℝ := fun n => Real.log (p n) with ha
  set phi : ℕ → ℝ := fun n => (grammarPotentialV2 (p n % 6) : ℝ) with hphi
  have hphi01 : ∀ n, phi n = 0 ∨ phi n = 1 := fun n =>
    grammarPotentialV2_prime_eq_zero_or_one n
  have hphi_nonneg : ∀ n, 0 ≤ phi n := fun n => by
    rcases hphi01 n with h | h <;> rw [h] <;> norm_num
  have hphi_le_one : ∀ n, phi n ≤ 1 := fun n => by
    rcases hphi01 n with h | h <;> rw [h] <;> norm_num
  have ha_nonneg : ∀ n, 0 ≤ a n := fun n => log_p_nonneg n
  have ha_mono : ∀ {m n : ℕ}, m ≤ n → a m ≤ a n := fun {m n} h => log_p_monotone h
  have hterm_ge : ∀ k, a (k - 1) - a k ≤ phi k * (a (k - 1) - a k) := by
    intro k
    have hdiff_le : a (k - 1) ≤ a k := by
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · simp [hk0]
      · exact ha_mono (by omega)
    have hx : a (k - 1) - a k ≤ 0 := by linarith
    have hphi_le1 : phi k ≤ 1 := hphi_le_one k
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 - phi k)
      (by linarith : (0:ℝ) ≤ -(a (k - 1) - a k))]
  have hT : ∑ k ∈ Finset.Ico 3 N, (a (k - 1) - a k)
      ≤ ∑ k ∈ Finset.Ico 3 N, phi k * (a (k - 1) - a k) :=
    Finset.sum_le_sum (fun k _ => hterm_ge k)
  have hTel : ∑ k ∈ Finset.Ico 3 N, (a (k - 1) - a k) = a 2 - a (N - 1) := by
    have := telescope_log_p_da_neg N hN
    simpa [ha] using this
  have hphiN_nonneg : 0 ≤ phi N := hphi_nonneg N
  have haN1_nonneg : 0 ≤ a (N - 1) := ha_nonneg (N - 1)
  have hphi2_le1 : phi 2 ≤ 1 := hphi_le_one 2
  have ha2_nonneg : 0 ≤ a 2 := ha_nonneg 2
  have hb1 : 0 ≤ phi N * a (N - 1) := mul_nonneg hphiN_nonneg haN1_nonneg
  have hb2 : phi 2 * a 2 ≤ a 2 := by
    calc phi 2 * a 2 ≤ 1 * a 2 := mul_le_mul_of_nonneg_right hphi2_le1 ha2_nonneg
      _ = a 2 := by ring
  rw [hTel] at hT
  linarith

/-- **Optimal bound.** The factor `2` in `abs_weighted_grammar_coboundary_le_two_log_p`
(Tour 26-CY) is removable: the sign (not just the size) of every interior Abel-sum term is
known, giving the sharp constant `1`. -/
theorem abs_weighted_grammar_coboundary_le_log_p (N : ℕ) (hN : 3 ≤ N) :
    |∑ n ∈ Finset.Ico 2 N,
        ((grammarPotentialV2 (p (n + 1) % 6) : ℝ) - (grammarPotentialV2 (p n % 6) : ℝ))
          * Real.log (p n)|
      ≤ Real.log (p (N - 1)) := by
  rw [abs_le]
  exact ⟨neg_log_p_le_weighted_grammar_coboundary N hN, weighted_grammar_coboundary_le_log_p N hN⟩

/-- Same optimal bound restated on the `Transform6` sector indicators. -/
theorem abs_tau15_sub_tau51_weighted_le_log_p (N : ℕ) (hN : 3 ≤ N) :
    |∑ n ∈ Finset.Ico 2 N,
        (grammarTransformIndicator Transform6.tau15 n
          - grammarTransformIndicator Transform6.tau51 n) * Real.log (p n)|
      ≤ Real.log (p (N - 1)) := by
  have hcongr :
      (∑ n ∈ Finset.Ico 2 N,
          (grammarTransformIndicator Transform6.tau15 n
            - grammarTransformIndicator Transform6.tau51 n) * Real.log (p n))
        =
      ∑ n ∈ Finset.Ico 2 N,
          ((grammarPotentialV2 (p (n + 1) % 6) : ℝ) - (grammarPotentialV2 (p n % 6) : ℝ))
            * Real.log (p n) := by
    apply Finset.sum_congr rfl
    intro n hn
    have hn2 : 2 ≤ n := (Finset.mem_Ico.mp hn).1
    rw [grammar_tau15_sub_tau51_eq_potential_coboundary hn2]
  rw [hcongr]
  exact abs_weighted_grammar_coboundary_le_log_p N hN

/-! ## Part B — welding the CW two-contact ratio onto the CN terminal defect -/

/-- Inverting `contactRatio` by `Real.log`: the exact algebraic identity relating `beta - 1/2`
to the log of the two-contact ratio, for any nonzero height `gamma`. -/
theorem re_sub_half_eq_im_div_pi_mul_log_contactRatio
    (beta gamma : ℝ) (hgamma : gamma ≠ 0) :
    beta - 1 / 2 = (gamma / Real.pi) * Real.log (contactRatio beta gamma) := by
  unfold contactRatio
  rw [Real.log_exp]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- **Weld.** The CN weighted right-half defect, rewritten term by term as an additive
functional of the CW two-contact ratio evaluated at each zero's own coordinates. Exact, no new
hypothesis: on `rightHalfPositiveZerosFinset T` every zero already has `0 < ρ.im`. -/
theorem rightHalf_weighted_defect_eq_contactRatio_sum (T : ℝ) :
    (∑ ρ ∈ rightHalfPositiveZerosFinset T,
        (ρ.re - (1 / 2 : ℝ)) * (riemannZeta.order ρ : ℝ))
      =
    ∑ ρ ∈ rightHalfPositiveZerosFinset T,
        ((ρ.im / Real.pi) * Real.log (contactRatio ρ.re ρ.im))
          * (riemannZeta.order ρ : ℝ) := by
  apply Finset.sum_congr rfl
  intro ρ hρ
  have hρrect : ρ ∈ rightHalfPositiveZeros T := by
    simpa [rightHalfPositiveZerosFinset] using
      (Set.Finite.mem_toFinset (rightHalfPositiveZeros_finite T) (a := ρ)).mp hρ
  have himpos : 0 < ρ.im := hρrect.2.1.1
  rw [re_sub_half_eq_im_div_pi_mul_log_contactRatio ρ.re ρ.im himpos.ne']

/-- Corollary: the CN weighted defect vanishes exactly when every right-half contact ratio
equals `1`. Uses only the already-compiled CN nonnegativity of each summand
(`rightHalf_weighted_defect_nonneg`), positivity of `riemannZeta.order` on this support
(`rightHalfPositiveZero_order_pos`), and the CW reparametrisation
(`contactRatio_eq_one_iff`). -/
theorem rightHalf_weighted_defect_eq_zero_iff_all_contactRatio_one (T : ℝ) :
    (∑ ρ ∈ rightHalfPositiveZerosFinset T,
        (ρ.re - (1 / 2 : ℝ)) * (riemannZeta.order ρ : ℝ)) = 0
      ↔ ∀ ρ ∈ rightHalfPositiveZerosFinset T, contactRatio ρ.re ρ.im = 1 := by
  classical
  have hnonneg : ∀ ρ ∈ rightHalfPositiveZerosFinset T,
      0 ≤ (ρ.re - (1 / 2 : ℝ)) * (riemannZeta.order ρ : ℝ) := by
    intro ρ hρ
    have hρrect : ρ ∈ rightHalfPositiveZeros T := by
      simpa [rightHalfPositiveZerosFinset] using
        (Set.Finite.mem_toFinset (rightHalfPositiveZeros_finite T) (a := ρ)).mp hρ
    have horder : 0 ≤ (riemannZeta.order ρ : ℝ) :=
      le_of_lt (by exact_mod_cast rightHalfPositiveZero_order_pos ⟨ρ, hρrect⟩)
    have hre : 0 ≤ ρ.re - (1 / 2 : ℝ) := by linarith [hρrect.1.1]
    exact mul_nonneg hre horder
  rw [Finset.sum_eq_zero_iff_of_nonneg hnonneg]
  apply forall_congr'
  intro ρ
  apply forall_congr'
  intro hρ
  have hρrect : ρ ∈ rightHalfPositiveZeros T := by
    simpa [rightHalfPositiveZerosFinset] using
      (Set.Finite.mem_toFinset (rightHalfPositiveZeros_finite T) (a := ρ)).mp hρ
  have horderpos : 0 < riemannZeta.order ρ := rightHalfPositiveZero_order_pos ⟨ρ, hρrect⟩
  have hordernz : (riemannZeta.order ρ : ℝ) ≠ 0 := by exact_mod_cast horderpos.ne'
  have himpos : 0 < ρ.im := hρrect.2.1.1
  constructor
  · intro h
    have hre0 : ρ.re - (1 / 2 : ℝ) = 0 := by
      rcases mul_eq_zero.mp h with h1 | h2
      · exact h1
      · exact absurd h2 hordernz
    have hre : ρ.re = 1 / 2 := by linarith
    exact (contactRatio_eq_one_iff ρ.re ρ.im himpos.ne').mpr hre
  · intro h
    have hre : ρ.re = 1 / 2 := (contactRatio_eq_one_iff ρ.re ρ.im himpos.ne').mp h
    rw [hre]
    ring

end RhGap

#check RhGap.weighted_grammar_coboundary_le_log_p
#check RhGap.neg_log_p_le_weighted_grammar_coboundary
#check RhGap.abs_weighted_grammar_coboundary_le_log_p
#check RhGap.abs_tau15_sub_tau51_weighted_le_log_p
#check RhGap.re_sub_half_eq_im_div_pi_mul_log_contactRatio
#check RhGap.rightHalf_weighted_defect_eq_contactRatio_sum
#check RhGap.rightHalf_weighted_defect_eq_zero_iff_all_contactRatio_one

#print axioms RhGap.weighted_grammar_coboundary_le_log_p
#print axioms RhGap.neg_log_p_le_weighted_grammar_coboundary
#print axioms RhGap.abs_weighted_grammar_coboundary_le_log_p
#print axioms RhGap.abs_tau15_sub_tau51_weighted_le_log_p
#print axioms RhGap.re_sub_half_eq_im_div_pi_mul_log_contactRatio
#print axioms RhGap.rightHalf_weighted_defect_eq_contactRatio_sum
#print axioms RhGap.rightHalf_weighted_defect_eq_zero_iff_all_contactRatio_one
