/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.Round26FJSingleLockComposition

/-!
# Tour 10EI / Round 26-FK — canonical correlation-reflection audit

The adjacent-prime correlation series currently has absolute convergence only on `Re s > 1`.
No connected continuation of that series into the critical strip is available in the repository:
the generic partial-sum criterion needs a power-saving exponent `theta < 1`, while the compiled
adjacent-coefficient estimate is only the trivial linear bound.  Accordingly this file does not
turn the non-summable value of `tsum` outside `Re s > 1` into a fake continuation.

What can be proved unconditionally is the exact reflection law of the already connected,
holomorphic coboundary channel.  Substitution into the FJ commutator then isolates the unique
uncontrolled analytic quantity: the reflection discrepancy of the correlation parameter.
This reduction is generic control, not a true-zero producer and not terminal closure.
-/

open Complex Filter

noncomputable section

namespace RhGap

/-! ## P4 — exact conjugation and reflection of the connected coboundary channel -/

/-- `IDENTITY`: every finite coboundary partial sum commutes with complex conjugation. -/
theorem coboundaryPartial_conj (N : ℕ) (s : ℂ) :
    coboundaryPartial N ((starRingEnd ℂ) s)
      = (starRingEnd ℂ) (coboundaryPartial N s) := by
  unfold coboundaryPartial
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [map_mul, map_mul, conj_natCast_cpow]
  simp only [map_neg, Complex.conj_ofReal]

/-- `GENERIC_CONTROL`: the connected coboundary limit commutes with conjugation throughout its
domain `Re s > 0`.  This is obtained from the finite-sum identity and uniqueness of limits. -/
theorem coboundaryChannelLimit_conj {s : ℂ} (hs : 0 < s.re) :
    coboundaryChannelLimit ((starRingEnd ℂ) s)
      = (starRingEnd ℂ) (coboundaryChannelLimit s) := by
  have hsconj : 0 < ((starRingEnd ℂ) s).re := by simpa using hs
  have hleft := coboundaryChannelLimit_tendsto hsconj
  have hright :
      Tendsto (fun N : ℕ => (starRingEnd ℂ) (coboundaryPartial N s)) atTop
        (nhds ((starRingEnd ℂ) (coboundaryChannelLimit s))) :=
    (Complex.continuous_conj.tendsto (coboundaryChannelLimit s)).comp
      (coboundaryChannelLimit_tendsto hs)
  have hseq : (fun N : ℕ => coboundaryPartial N ((starRingEnd ℂ) s))
      = fun N : ℕ => (starRingEnd ℂ) (coboundaryPartial N s) := by
    funext N
    exact coboundaryPartial_conj N s
  rw [hseq] at hleft
  exact tendsto_nhds_unique hleft hright

/-- `GENERIC_CONTROL`: exact reflection law on the reflected part of the connected domain.
The reflected value is the conjugate of the value at `1-s`; it is not simplified to a signed
conjugate of the value at `s`. -/
theorem coboundaryChannelLimit_reflect_exact {s : ℂ} (hs : s.re < 1) :
    coboundaryChannelLimit (1 - (starRingEnd ℂ) s)
      = (starRingEnd ℂ) (coboundaryChannelLimit (1 - s)) := by
  have hdomain : 0 < (1 - s).re := by simpa using sub_pos.mpr hs
  simpa only [map_sub, map_one] using coboundaryChannelLimit_conj hdomain

/-- `GENERIC_CONTROL`: on the critical strip the coboundary contribution in the FJ commutator
is the conjugate of the explicit two-point sum at `s` and `1-s`. -/
theorem coboundary_reflection_pair_exact {s : ℂ} (_h0 : 0 < s.re) (h1 : s.re < 1) :
    coboundaryChannelLimit (1 - (starRingEnd ℂ) s)
        + (starRingEnd ℂ) (coboundaryChannelLimit s)
      = (starRingEnd ℂ)
          (coboundaryChannelLimit (1 - s) + coboundaryChannelLimit s) := by
  rw [coboundaryChannelLimit_reflect_exact h1, map_add]

/-! ## P5 — exact isolation of the missing correlation-reflection datum -/

/-- `GENERIC_CONTROL`: after removing the known global-tail and connected-coboundary terms from
the FJ orientation commutator, exactly one quantity remains: the reflection discrepancy of
`Corr`.  The repository supplies no admissible connected instantiation of `Corr` by the raw
adjacent-prime series, so this theorem is deliberately generic and is not a producer. -/
theorem orientedTau_correlation_reflection_residual
    (Corr : ℂ → ℂ) {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    orientedTau15Cont Corr (1 - (starRingEnd ℂ) s)
          - (starRingEnd ℂ) (orientedTau51Cont Corr s)
        - (1 / 4 : ℂ) *
            (globalTailContinuation (1 - (starRingEnd ℂ) s)
              - (starRingEnd ℂ) (globalTailContinuation s))
        - (1 / 2 : ℂ) * (starRingEnd ℂ)
            (coboundaryChannelLimit (1 - s) + coboundaryChannelLimit s)
      = -(1 / 4 : ℂ) *
          (Corr (1 - (starRingEnd ℂ) s) - (starRingEnd ℂ) (Corr s)) := by
  rw [orientedTau_reflection_orientation_commutator]
  unfold crossChannelContinuation
  rw [coboundary_reflection_pair_exact h0 h1]
  simp only [map_sub, map_mul, map_add]
  have hhalf : (starRingEnd ℂ) (1 / 2 : ℂ) = 1 / 2 := by
    rw [map_div₀, map_one, Complex.conj_ofNat]
  rw [hhalf]
  ring

/-- `GENERIC_CONTROL` (not true-zero-specific information): specialization of the exact residual
formula to a genuine nontrivial zero.  Its proof uses only the generic strip bounds on such a
zero, so the equality survives for every point of the critical strip and under radial
deformation while the point stays there. -/
theorem orientedTau_trueZero_correlation_reflection_residual
    (Corr : ℂ → ℂ) (rho : {z : ℂ // IsNontrivialZetaZero z}) :
    orientedTau15Cont Corr (reflectConjZero rho : ℂ)
          - (starRingEnd ℂ) (orientedTau51Cont Corr (rho : ℂ))
        - (1 / 4 : ℂ) *
            (globalTailContinuation (reflectConjZero rho : ℂ)
              - (starRingEnd ℂ) (globalTailContinuation (rho : ℂ)))
        - (1 / 2 : ℂ) * (starRingEnd ℂ)
            (coboundaryChannelLimit (1 - (rho : ℂ))
              + coboundaryChannelLimit (rho : ℂ))
      = -(1 / 4 : ℂ) *
          (Corr (reflectConjZero rho : ℂ) - (starRingEnd ℂ) (Corr (rho : ℂ))) := by
  have hrange := isNontrivialZetaZero_re_mem_Ioo rho.property
  simpa only [reflectConjZero_coe] using
    orientedTau_correlation_reflection_residual Corr hrange.1 hrange.2

end RhGap

#check @RhGap.coboundaryPartial_conj
#check @RhGap.coboundaryChannelLimit_conj
#check @RhGap.coboundaryChannelLimit_reflect_exact
#check @RhGap.coboundary_reflection_pair_exact
#check @RhGap.orientedTau_correlation_reflection_residual
#check @RhGap.orientedTau_trueZero_correlation_reflection_residual

#print axioms RhGap.coboundaryPartial_conj
#print axioms RhGap.coboundaryChannelLimit_conj
#print axioms RhGap.coboundaryChannelLimit_reflect_exact
#print axioms RhGap.coboundary_reflection_pair_exact
#print axioms RhGap.orientedTau_correlation_reflection_residual
#print axioms RhGap.orientedTau_trueZero_correlation_reflection_residual
