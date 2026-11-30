/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Xi A/G budget and density bridge

This module formalizes only the algebraic consequences that are safe to import from
three independent kinds of information:

1. a lower bound for the proportion of zeros known to lie on the critical line;
2. an upper bound for the total zero count (for example a Riemann--von Mangoldt majorant);
3. a hypothetical decaying prime-side control capable of bounding an integer topological degree.

It does NOT assume RH, does NOT assume that the A/G boundary degree is zero, and does NOT
identify prime density with an A/G degree.  The final bridge from prime-side decay to the
A/G boundary degree is deliberately left as an explicit premise for TDD / reverse engineering.
-/

noncomputable section

namespace RhGap

/-- Abstract bookkeeping for one height window.  The equality `total = onLine + offLine`
should be instantiated only with multiplicity-compatible counts. -/
structure ZeroWindowBudget where
  total : ℝ
  onLine : ℝ
  offLine : ℝ
  total_nonneg : 0 ≤ total
  onLine_nonneg : 0 ≤ onLine
  offLine_nonneg : 0 ≤ offLine
  decomp : total = onLine + offLine

/-- A lower bound `c * total <= onLine` leaves at most `(1-c) * total` mass off line. -/
theorem offLine_le_of_onLine_fraction
    (B : ZeroWindowBudget) (c : ℝ)
    (hline : c * B.total ≤ B.onLine) :
    B.offLine ≤ (1 - c) * B.total := by
  nlinarith [B.decomp]

/-- If every positive-height OFF A/G common-zero point accounts for two reflected zeta zeros,
then its pair-mass is bounded by half the off-line zero mass. -/
theorem pairMass_budget_of_onLine_fraction
    (B : ZeroWindowBudget) (c pairMass : ℝ)
    (hline : c * B.total ≤ B.onLine)
    (hpair : 2 * pairMass ≤ B.offLine) :
    2 * pairMass ≤ (1 - c) * B.total := by
  have hoff := offLine_le_of_onLine_fraction B c hline
  linarith

/-- The same estimate for a nonnegative A/G degree-mass dominated by the pair mass. -/
theorem agDegree_budget_of_onLine_fraction
    (B : ZeroWindowBudget) (c pairMass degreeMass : ℝ)
    (hline : c * B.total ≤ B.onLine)
    (hpair : 2 * pairMass ≤ B.offLine)
    (hdeg : degreeMass ≤ pairMass) :
    2 * degreeMass ≤ (1 - c) * B.total := by
  have hp := pairMass_budget_of_onLine_fraction B c pairMass hline hpair
  linarith

/-- Safe algebraic consequence of the asymptotic `2/3-epsilon` on-line lower bound.
This is an interface theorem: the external two-thirds theorem itself is not imported here. -/
theorem agDegree_twoThirds_budget
    (B : ZeroWindowBudget) (ε pairMass degreeMass : ℝ)
    (hline : ((2 : ℝ) / 3 - ε) * B.total ≤ B.onLine)
    (hpair : 2 * pairMass ≤ B.offLine)
    (hdeg : degreeMass ≤ pairMass) :
    6 * degreeMass ≤ (1 + 3 * ε) * B.total := by
  have h := agDegree_budget_of_onLine_fraction B ((2 : ℝ) / 3 - ε)
    pairMass degreeMass hline hpair hdeg
  nlinarith

/-- Combine an on-line proportion with any independent Riemann--von Mangoldt-style total
majorant.  The coefficient must be nonnegative to transport the total-count upper bound. -/
theorem agDegree_budget_of_total_majorant
    (B : ZeroWindowBudget) (c pairMass degreeMass totalMajorant : ℝ)
    (hc : 0 ≤ 1 - c)
    (hline : c * B.total ≤ B.onLine)
    (hpair : 2 * pairMass ≤ B.offLine)
    (hdeg : degreeMass ≤ pairMass)
    (htotal : B.total ≤ totalMajorant) :
    2 * degreeMass ≤ (1 - c) * totalMajorant := by
  have hdeg' := agDegree_budget_of_onLine_fraction B c pairMass degreeMass hline hpair hdeg
  have hscale : (1 - c) * B.total ≤ (1 - c) * totalMajorant :=
    mul_le_mul_of_nonneg_left htotal hc
  exact le_trans hdeg' hscale

/-- Epsilon-form definition of a positive scale that tends to zero.  This is deliberately
kept independent of any particular prime-counting API. -/
def DecaysToZeroAtInfinity (density : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ X : ℝ, ∀ x : ℝ, X ≤ x → density x < ε

/-- Any fixed positive multiple of a decaying density is eventually below one. -/
theorem scaled_density_eventually_lt_one
    (density : ℝ → ℝ) (C : ℝ)
    (hC : 0 < C) (hdecay : DecaysToZeroAtInfinity density) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x → C * density x < 1 := by
  have hInv : 0 < (1 / C : ℝ) := by positivity
  rcases hdecay (1 / C) hInv with ⟨X, hX⟩
  refine ⟨X, ?_⟩
  intro x hx
  have hd := hX x hx
  have hmul := mul_lt_mul_of_pos_left hd hC
  have hCne : C ≠ 0 := ne_of_gt hC
  calc
    C * density x < C * (1 / C) := hmul
    _ = 1 := by field_simp

/-- Integer quantization: an integer-valued degree whose real upper bound is strictly below one
must vanish. -/
theorem nat_degree_zero_of_real_upper_lt_one
    (degree : ℕ) (upper : ℝ)
    (hdeg : (degree : ℝ) ≤ upper)
    (hupper : upper < 1) :
    degree = 0 := by
  have hdReal : (degree : ℝ) < 1 := lt_of_le_of_lt hdeg hupper
  have hdNat : degree < 1 := by exact_mod_cast hdReal
  omega

/-- **TDD closure interface.**
If one can derive, from the actual xi/E44 boundary expression, a bound of an integer OFF degree
by a fixed multiple of a prime-density quantity that tends to zero, then the degree is eventually
zero.  The premise `hbound` is exactly the missing nontrivial bridge; this theorem does not assert it. -/
theorem eventually_zero_of_degree_density_control
    (degree : ℝ → ℕ) (density : ℝ → ℝ) (C : ℝ)
    (hC : 0 < C)
    (hdecay : DecaysToZeroAtInfinity density)
    (hbound : ∀ x : ℝ, (degree x : ℝ) ≤ C * density x) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x → degree x = 0 := by
  rcases scaled_density_eventually_lt_one density C hC hdecay with ⟨X, hX⟩
  refine ⟨X, ?_⟩
  intro x hx
  exact nat_degree_zero_of_real_upper_lt_one (degree x) (C * density x)
    (hbound x) (hX x hx)

/-- A finite-prefix + eventual-zero assembly lemma.  This is the exact shape wanted for a
computer-certified finite prefix followed by a TDD-reverse-engineered analytic tail. -/
theorem all_zero_of_prefix_and_eventual
    (degree : ℕ → ℕ) (N : ℕ)
    (hprefix : ∀ n < N, degree n = 0)
    (htail : ∀ n, N ≤ n → degree n = 0) :
    ∀ n, degree n = 0 := by
  intro n
  by_cases h : n < N
  · exact hprefix n h
  · exact htail n (Nat.le_of_not_gt h)

#print axioms RhGap.offLine_le_of_onLine_fraction
#print axioms RhGap.pairMass_budget_of_onLine_fraction
#print axioms RhGap.agDegree_twoThirds_budget
#print axioms RhGap.agDegree_budget_of_total_majorant
#print axioms RhGap.eventually_zero_of_degree_density_control
#print axioms RhGap.all_zero_of_prefix_and_eventual

end RhGap
