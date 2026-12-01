/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/

import RhGapCriterion.ScientificRebuild20260829.PreOffTransformedZeroGap

/-!
# Pre-OFF Tower / canonical-prime-gap coupling

This module formalizes the exact scalar part of the zero/prime-edge rigidity before any OFF
argument.  On the canonical consecutive-prime edge `p n -> p (n+1)`, the logarithmic width is
strictly positive and is exactly determined by the canonical gap `gnat n`.

For a height coordinate `gamma`, the continuous Tower span is

```text
(gamma / pi) * log (p(n+1)/p(n)).
```

Hence the difference of Tower spans for two members is exactly the height difference multiplied
by one fixed positive arithmetic factor.  This is the precise zero-height-gap / prime-gap
coupling observed in E46.

Important scope:

* this scalar channel is injective in `gamma`;
* it does NOT identify a raw ordinate gap with a natural-number prime gap;
* it does NOT by itself separate two different zeros having the same height;
* that missing member identity is supplied by `PreOffTransformedZeroGap`, whose two-endpoint
  complex signature is injective on the full complex member.

No OFF assumption, no RH assumption and no zero sum occur below.
-/

open Real

noncomputable section

namespace RhGap.ScientificRebuild20260829

/-- Positive logarithmic width of one canonical consecutive-prime edge. -/
noncomputable def canonicalPrimeEdgeLogWidth (n : ℕ) : ℝ :=
  Real.log ((RhGap.p (n + 1) : ℝ) / (RhGap.p n : ℝ))

/-- The canonical gap exactly completes the left endpoint to the right endpoint. -/
theorem canonicalPrimeAt_add_gap (n : ℕ) :
    RhGap.p n + RhGap.gnat n = RhGap.p (n + 1) := by
  unfold RhGap.gnat
  have hle : RhGap.p n ≤ RhGap.p (n + 1) :=
    (RhGap.p_strictMono (Nat.lt_succ_self n)).le
  omega

/-- The prime-edge ratio is exactly `1 + g_n / p_n`. -/
theorem canonicalPrimeEdge_ratio_eq_one_add_gap (n : ℕ) :
    (RhGap.p (n + 1) : ℝ) / (RhGap.p n : ℝ)
      = 1 + (RhGap.gnat n : ℝ) / (RhGap.p n : ℝ) := by
  have hadd := canonicalPrimeAt_add_gap n
  have hcast : (RhGap.p (n + 1) : ℝ) =
      (RhGap.p n : ℝ) + (RhGap.gnat n : ℝ) := by
    exact_mod_cast hadd.symm
  rw [hcast]
  have hp : (RhGap.p n : ℝ) ≠ 0 := ne_of_gt (RhGap.p_pos_real n)
  field_simp [hp]

/-- Exact logarithmic form of the canonical prime gap. -/
theorem canonicalPrimeEdgeLogWidth_eq_log_one_add_gap (n : ℕ) :
    canonicalPrimeEdgeLogWidth n =
      Real.log (1 + (RhGap.gnat n : ℝ) / (RhGap.p n : ℝ)) := by
  unfold canonicalPrimeEdgeLogWidth
  rw [canonicalPrimeEdge_ratio_eq_one_add_gap]

/-- Every canonical prime edge has strictly positive logarithmic width. -/
theorem canonicalPrimeEdgeLogWidth_pos (n : ℕ) :
    0 < canonicalPrimeEdgeLogWidth n := by
  unfold canonicalPrimeEdgeLogWidth
  apply Real.log_pos
  apply (one_lt_div (RhGap.p_pos_real n)).2
  exact_mod_cast RhGap.p_strictMono (Nat.lt_succ_self n)

/-- Continuous Tower span assigned to the canonical prime edge at height `gamma`. -/
noncomputable def towerHeightSpanOnPrimeEdge (gamma : ℝ) (n : ℕ) : ℝ :=
  gamma / Real.pi * canonicalPrimeEdgeLogWidth n

/-- Exact prime-gap formula for the scalar Tower span. -/
theorem towerHeightSpanOnPrimeEdge_eq_log_one_add_gap (gamma : ℝ) (n : ℕ) :
    towerHeightSpanOnPrimeEdge gamma n =
      gamma / Real.pi *
        Real.log (1 + (RhGap.gnat n : ℝ) / (RhGap.p n : ℝ)) := by
  rw [towerHeightSpanOnPrimeEdge, canonicalPrimeEdgeLogWidth_eq_log_one_add_gap]

/-- Exact difference law on the SAME canonical prime edge. -/
theorem towerHeightSpanOnPrimeEdge_sub
    (gamma₁ gamma₂ : ℝ) (n : ℕ) :
    towerHeightSpanOnPrimeEdge gamma₂ n - towerHeightSpanOnPrimeEdge gamma₁ n =
      (gamma₂ - gamma₁) / Real.pi * canonicalPrimeEdgeLogWidth n := by
  unfold towerHeightSpanOnPrimeEdge
  ring

/-- Since the canonical prime-edge factor is positive, the scalar Tower readout is injective in
height.  Equality of scalar spans is therefore exactly equality of heights. -/
theorem towerHeightSpanOnPrimeEdge_eq_iff
    (gamma₁ gamma₂ : ℝ) (n : ℕ) :
    towerHeightSpanOnPrimeEdge gamma₁ n = towerHeightSpanOnPrimeEdge gamma₂ n ↔
      gamma₁ = gamma₂ := by
  have hw : canonicalPrimeEdgeLogWidth n ≠ 0 :=
    ne_of_gt (canonicalPrimeEdgeLogWidth_pos n)
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  constructor
  · intro h
    unfold towerHeightSpanOnPrimeEdge at h
    have hdiv : gamma₁ / Real.pi = gamma₂ / Real.pi :=
      mul_right_cancel₀ hw h
    rw [div_eq_mul_inv, div_eq_mul_inv] at hdiv
    exact mul_right_cancel₀ (inv_ne_zero hpi) hdiv
  · intro h
    simpa [h]

/-- Equivalent nullity statement for the scalar height channel.  It records exactly what the
height projection can and cannot see. -/
theorem towerHeightSpanDifference_eq_zero_iff
    (gamma₁ gamma₂ : ℝ) (n : ℕ) :
    towerHeightSpanOnPrimeEdge gamma₂ n - towerHeightSpanOnPrimeEdge gamma₁ n = 0 ↔
      gamma₂ = gamma₁ := by
  rw [sub_eq_zero]
  exact towerHeightSpanOnPrimeEdge_eq_iff gamma₂ gamma₁ n

/-- Bundled pre-OFF two-channel rigidity on a canonical prime edge: the arithmetic edge is
strictly positive, its scalar Tower factor is positive, and distinct genuine zero members have
nonzero full transformed edge gap. -/
theorem preOff_twoChannel_zeroPrimeGap_rigidity
    (rho sigma : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (hne : rho ≠ sigma) (n : ℕ) :
    0 < RhGap.gnat n
      ∧ 0 < canonicalPrimeEdgeLogWidth n
      ∧ transformedZeroGapOnPrimeEdge (rho : ℂ) (sigma : ℂ) n ≠ (0, 0) := by
  exact ⟨RhGap.gnat_pos n,
    canonicalPrimeEdgeLogWidth_pos n,
    transformedZeroGapOnPrimeEdge_ne_zero_of_distinct_trueZeros rho sigma hne n⟩

end RhGap.ScientificRebuild20260829

#print axioms RhGap.ScientificRebuild20260829.canonicalPrimeAt_add_gap
#print axioms RhGap.ScientificRebuild20260829.canonicalPrimeEdgeLogWidth_eq_log_one_add_gap
#print axioms RhGap.ScientificRebuild20260829.canonicalPrimeEdgeLogWidth_pos
#print axioms RhGap.ScientificRebuild20260829.towerHeightSpanOnPrimeEdge_sub
#print axioms RhGap.ScientificRebuild20260829.towerHeightSpanOnPrimeEdge_eq_iff
#print axioms RhGap.ScientificRebuild20260829.towerHeightSpanDifference_eq_zero_iff
#print axioms RhGap.ScientificRebuild20260829.preOff_twoChannel_zeroPrimeGap_rigidity
