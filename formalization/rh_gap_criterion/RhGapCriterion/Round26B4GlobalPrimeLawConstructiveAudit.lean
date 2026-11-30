/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import Mathlib

namespace RhGapCriterion

noncomputable section

/-!
# Constructive audit for a global prime-side law

This file contains only unconditional finite lemmas. It does not reactivate the
B4 energy route and it makes no claim about the Riemann hypothesis.
-/

/-! ## Positive-measure certificate -/

/-- The elementary cosine kernel used by every positive-measure realization is nonnegative. -/
theorem one_sub_cos_nonneg (x : ℝ) : 0 ≤ 1 - Real.cos x := by
  exact sub_nonneg.mpr (Real.cos_le_one x)

/-- A finite positive weighted combination of the cosine kernels. -/
def weightedCosineCertificate {ι : Type*} (s : Finset ι) (w θ : ι → ℝ) (n : ℕ) : ℝ :=
  Finset.sum s (fun i => w i * (1 - Real.cos ((n : ℝ) * θ i)))

/-- Positivity is automatic once an exact prime-side representation has nonnegative weights. -/
theorem weightedCosineCertificate_nonneg {ι : Type*} (s : Finset ι) (w θ : ι → ℝ)
    (n : ℕ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    0 ≤ weightedCosineCertificate s w θ n := by
  unfold weightedCosineCertificate
  apply Finset.sum_nonneg
  intro i hi
  exact mul_nonneg (hw i hi) (one_sub_cos_nonneg ((n : ℝ) * θ i))

/-- A two-sided real phase contribution is nonnegative. -/
theorem pairedCosineContribution_nonneg (θ : ℝ) (n : ℕ) :
    0 ≤ 2 * (1 - Real.cos ((n : ℝ) * θ)) := by
  exact mul_nonneg (by norm_num) (one_sub_cos_nonneg ((n : ℝ) * θ))

/-- An exact positive-measure representation proves the whole indexed sign law at once. -/
theorem globalLaw_of_positiveMeasureRepresentation {ι : Type*}
    (s : Finset ι) (w θ : ι → ℝ) (L : ℕ → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hrep : ∀ n, L n = weightedCosineCertificate s w θ n) :
    ∀ n, 0 ≤ L n := by
  intro n
  rw [hrep n]
  exact weightedCosineCertificate_nonneg s w θ n hw

/-! ## Exact boundaries and block residuals -/

/-- Canonical telescoping of consecutive boundary differences. -/
theorem sum_range_succ_sub (b : ℕ → ℝ) (N : ℕ) :
    Finset.sum (Finset.range N) (fun k => b (k + 1) - b k) = b N - b 0 := by
  simpa using (Finset.sum_range_sub b N)

/-- Exact block decomposition into telescoping boundaries and internal residuals. -/
theorem block_boundary_decomposition (c r b : ℕ → ℝ) (N : ℕ)
    (h : ∀ k < N, c k = (b (k + 1) - b k) + r k) :
    Finset.sum (Finset.range N) c =
      (b N - b 0) + Finset.sum (Finset.range N) r := by
  calc
    Finset.sum (Finset.range N) c =
        Finset.sum (Finset.range N) (fun k => (b (k + 1) - b k) + r k) := by
          apply Finset.sum_congr rfl
          intro k hk
          exact h k (Finset.mem_range.mp hk)
    _ = Finset.sum (Finset.range N) (fun k => b (k + 1) - b k) +
        Finset.sum (Finset.range N) r := by
          rw [Finset.sum_add_distrib]
    _ = (b N - b 0) + Finset.sum (Finset.range N) r := by
          rw [sum_range_succ_sub]

/-- A sufficient certificate: increasing total boundary and nonnegative residuals. -/
theorem block_sum_nonneg_of_boundary_and_residual (c r b : ℕ → ℝ) (N : ℕ)
    (h : ∀ k < N, c k = (b (k + 1) - b k) + r k)
    (hb : b 0 ≤ b N) (hr : ∀ k < N, 0 ≤ r k) :
    0 ≤ Finset.sum (Finset.range N) c := by
  rw [block_boundary_decomposition c r b N h]
  apply add_nonneg
  · exact sub_nonneg.mpr hb
  · apply Finset.sum_nonneg
    intro k hk
    exact hr k (Finset.mem_range.mp hk)

/-- Forward differences. -/
def forwardDiff (a : ℕ → ℝ) (k : ℕ) : ℝ := a (k + 1) - a k

/-- The cumulative forward difference records only the two endpoint values. -/
theorem sum_forwardDiff (a : ℕ → ℝ) (N : ℕ) :
    Finset.sum (Finset.range N) (forwardDiff a) = a N - a 0 := by
  exact sum_range_succ_sub a N

/-! ## What an order-sensitive certificate must retain -/

/-- A sum of position-independent block values is invariant under every block permutation. -/
theorem list_sum_eq_of_perm {xs ys : List ℝ} (h : xs.Perm ys) : xs.sum = ys.sum := by
  exact h.sum_eq

/-- Therefore an order test cannot be based only on the final sum of fixed block values. -/
theorem orderBlindPredicate_invariant {xs ys : List ℝ} (h : xs.Perm ys) (P : ℝ → Prop) :
    P xs.sum ↔ P ys.sum := by
  rw [h.sum_eq]

/-- Any genuinely order-sensitive certificate must couple a block with its position or boundary. -/
theorem positionIndependentCertificate_invariant {α : Type*} (value : α → ℝ)
    {xs ys : List α} (h : xs.Perm ys) :
    (xs.map value).sum = (ys.map value).sum := by
  exact (h.map value).sum_eq

/-- Score of two blocks in the real order, where the kernel sees cumulative position. -/
def twoBlockScore (P : ℝ → ℝ) (x d e a b : ℝ) : ℝ :=
  a * P (x + d) + b * P (x + d + e)

/-- Score after exchanging the two blocks while preserving the same total endpoint. -/
def twoBlockSwappedScore (P : ℝ → ℝ) (x d e a b : ℝ) : ℝ :=
  b * P (x + e) + a * P (x + d + e)

/-- Exact adjacent-exchange formula for an arbitrary position-dependent kernel. -/
theorem twoBlockScore_sub_swapped (P : ℝ → ℝ) (x d e a b : ℝ) :
    twoBlockScore P x d e a b - twoBlockSwappedScore P x d e a b
      = a * (P (x + d) - P (x + d + e))
        - b * (P (x + e) - P (x + d + e)) := by
  unfold twoBlockScore twoBlockSwappedScore
  ring

/-- Affine kernel used to expose the exact cross-product order condition. -/
def affineKernel (c x : ℝ) : ℝ := c - x

/-- For an affine kernel the entire adjacent-exchange effect is `a*e - b*d`. -/
theorem twoBlockScore_sub_swapped_affine (c x d e a b : ℝ) :
    twoBlockScore (affineKernel c) x d e a b
      - twoBlockSwappedScore (affineKernel c) x d e a b = a * e - b * d := by
  unfold twoBlockScore twoBlockSwappedScore affineKernel
  ring

/-- The real order is preferred by an affine kernel exactly under a cross-product inequality. -/
theorem affine_real_order_preferred_iff (c x d e a b : ℝ) :
    twoBlockSwappedScore (affineKernel c) x d e a b
        ≤ twoBlockScore (affineKernel c) x d e a b
      ↔ b * d ≤ a * e := by
  constructor
  · intro h
    have hd : 0 ≤ twoBlockScore (affineKernel c) x d e a b
        - twoBlockSwappedScore (affineKernel c) x d e a b := sub_nonneg.mpr h
    rw [twoBlockScore_sub_swapped_affine] at hd
    exact sub_nonneg.mp hd
  · intro h
    apply sub_nonneg.mp
    rw [twoBlockScore_sub_swapped_affine]
    exact sub_nonneg.mpr h

/-! ## Exact finite global-score recurrence -/

/-- Generic finite regularized score: trend minus weighted kernel sum and final boundary. -/
def finiteRegularizedScore {ι : Type*} (s : Finset ι) (w x : ι → ℝ)
    (trend : ℕ → ℝ) (P L : ℕ → ℝ → ℝ) (n : ℕ) (X : ℝ) : ℝ :=
  trend n - (Finset.sum s (fun i => w i * P n (x i)) + L n X - 1)

/-- Exact increment formula. This is the finite algebraic core of the Laguerre-slack route. -/
theorem finiteRegularizedScore_succ_sub {ι : Type*} (s : Finset ι) (w x : ι → ℝ)
    (trend : ℕ → ℝ) (P L : ℕ → ℝ → ℝ) (n : ℕ) (X : ℝ) :
    finiteRegularizedScore s w x trend P L (n + 1) X
        - finiteRegularizedScore s w x trend P L n X
      = (trend (n + 1) - trend n)
        - Finset.sum s (fun i => w i * (P (n + 1) (x i) - P n (x i)))
        - (L (n + 1) X - L n X) := by
  have hsum :
      Finset.sum s (fun i => w i * (P (n + 1) (x i) - P n (x i)))
        = Finset.sum s (fun i => w i * P (n + 1) (x i))
          - Finset.sum s (fun i => w i * P n (x i)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsum]
  unfold finiteRegularizedScore
  ring

/-- A one-step prime-side domination proves monotonicity of the finite global score. -/
theorem finiteRegularizedScore_mono_step {ι : Type*} (s : Finset ι) (w x : ι → ℝ)
    (trend : ℕ → ℝ) (P L : ℕ → ℝ → ℝ) (n : ℕ) (X : ℝ)
    (hstep :
      Finset.sum s (fun i => w i * (P (n + 1) (x i) - P n (x i)))
          + (L (n + 1) X - L n X)
        ≤ trend (n + 1) - trend n) :
    finiteRegularizedScore s w x trend P L n X
      ≤ finiteRegularizedScore s w x trend P L (n + 1) X := by
  apply sub_nonneg.mp
  rw [finiteRegularizedScore_succ_sub]
  linarith

/-! ## Ordered-prime logarithmic margin -/

/-- Generic logarithmic margin built from ordered local increments and a cumulative scale. -/
def logarithmicOrderMargin (step theta : ℕ → ℝ) (constant : ℝ) (N : ℕ) : ℝ :=
  Finset.sum (Finset.range N) step - constant - Real.log (Real.log (theta N))

/-- Exact successive difference of the logarithmic ordered-prime margin. -/
theorem logarithmicOrderMargin_succ_sub (step theta : ℕ → ℝ) (constant : ℝ) (N : ℕ) :
    logarithmicOrderMargin step theta constant (N + 1)
        - logarithmicOrderMargin step theta constant N
      = step N -
        (Real.log (Real.log (theta (N + 1))) - Real.log (Real.log (theta N))) := by
  simp [logarithmicOrderMargin, Finset.sum_range_succ]
  ring

/-- Exact local condition equivalent to decrease of the logarithmic ordered-prime margin. -/
theorem logarithmicOrderMargin_succ_le_iff (step theta : ℕ → ℝ)
    (constant : ℝ) (N : ℕ) :
    logarithmicOrderMargin step theta constant (N + 1)
        ≤ logarithmicOrderMargin step theta constant N
      ↔ step N ≤
        Real.log (Real.log (theta (N + 1))) - Real.log (Real.log (theta N)) := by
  constructor
  · intro h
    have hd : logarithmicOrderMargin step theta constant (N + 1)
        - logarithmicOrderMargin step theta constant N ≤ 0 := sub_nonpos.mpr h
    rw [logarithmicOrderMargin_succ_sub] at hd
    exact sub_nonpos.mp hd
  · intro h
    apply sub_nonpos.mp
    rw [logarithmicOrderMargin_succ_sub]
    exact sub_nonpos.mpr h

/-- An antitone real sequence converging to zero is nonnegative at every finite index. -/
theorem nonneg_of_antitone_tendsto_zero (u : ℕ → ℝ) (hanti : Antitone u)
    (hlim : Filter.Tendsto u Filter.atTop (nhds 0)) : ∀ n, 0 ≤ u n := by
  intro n
  apply le_of_tendsto hlim
  filter_upwards [Filter.eventually_ge_atTop n] with m hm
  exact hanti hm

/-- A strictly decreasing real sequence converging to zero is strictly positive everywhere. -/
theorem pos_of_strictAnti_tendsto_zero (u : ℕ → ℝ) (hstrict : StrictAnti u)
    (hlim : Filter.Tendsto u Filter.atTop (nhds 0)) : ∀ n, 0 < u n := by
  have hnonneg : ∀ n, 0 ≤ u n :=
    nonneg_of_antitone_tendsto_zero u hstrict.antitone hlim
  intro n
  have hdec : u (n + 1) < u n := hstrict (Nat.lt_succ_self n)
  linarith [hnonneg (n + 1)]

end

end RhGapCriterion
