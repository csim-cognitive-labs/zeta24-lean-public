/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.Round26FHCentralPrimePivotCarrier
import RhGapCriterion.Round26ENGrammarTowerZeroFidelityObject

/-!
# Tour 10EG / Round 26-FI - pivot/reflection covariance audit

This module contains only identities and no-go classifications. It neither assumes nor
concludes `RiemannHypothesis`.
-/

open Real Complex

noncomputable section

namespace RhGap

/-! ## P1 - `CentralPivotResidualZeroBlind` is target-strength -/

/-- `IDENTITY`: the Dirichlet weight used to cancel the canonical outgoing residual is nonzero. -/
theorem primeDirichletWeight_zero_two_ne_zero : primeDirichletWeight 0 2 ≠ 0 := by
  rw [primeDirichletWeight, p_two]
  exact mul_ne_zero (by exact_mod_cast ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 5)))
    (by simp)

/-- `NO_GO`: equality of the canonical local defect with its reflected value already forces
the critical real part. -/
theorem localEdgeDefect_two_eq_reflect_forces_critical
    (rho : {z : ℂ // IsNontrivialZetaZero z})
    (h : localEdgeDefect (rho : ℂ) 2 = localEdgeDefect (reflectConjZero rho : ℂ) 2) :
    (rho : ℂ).re = 1 / 2 := by
  have hn := congrArg norm h
  rw [localEdgeDefect, localEdgeDefect, norm_towerCharacter (localEdgeDefect_pos_arg 2),
    norm_towerCharacter (localEdgeDefect_pos_arg 2), reflectConjZero_re, p_two, p_three] at hn
  have hexp : -((rho : ℂ).re - 1 / 2) = -(1 - (rho : ℂ).re - 1 / 2) :=
    (Real.rpow_right_inj (by norm_num : (0 : ℝ) < 7 / 5 ^ 2)
      (by norm_num : (7 / 5 ^ 2 : ℝ) ≠ 1)).mp hn
  linarith

/-- `NO_GO`: the former residual-zero-blind candidate is a target-strength condition.
It is classification-only and is not used by any provenance theorem. -/
theorem centralPivotResidualZeroBlind_is_target_strength
    (h : CentralPivotResidualZeroBlind) :
    ∀ rho : ℂ, IsNontrivialZetaZero rho → rho.re = 1 / 2 := by
  intro rho hrho
  let zrho : {z : ℂ // IsNontrivialZetaZero z} := ⟨rho, hrho⟩
  rw [centralPivotResidualZeroBlind_iff_defect_zero_blind] at h
  obtain ⟨R, hR⟩ := h
  have hzr := hR zrho 1 0
  have href := hR (reflectConjZero zrho) 1 0
  have hprod :
      localEdgeDefect (zrho : ℂ) 2 * primeDirichletWeight 0 2 =
        localEdgeDefect (reflectConjZero zrho : ℂ) 2 * primeDirichletWeight 0 2 :=
    hzr.trans href.symm
  have hdef : localEdgeDefect (zrho : ℂ) 2 = localEdgeDefect (reflectConjZero zrho : ℂ) 2 :=
    mul_right_cancel₀ primeDirichletWeight_zero_two_ne_zero hprod
  exact localEdgeDefect_two_eq_reflect_forces_critical zrho hdef

/-! ## P2 - canonical `tau51/tau15` pivot -/

/-- `IDENTITY / NONTERMINAL`: on `[5,7,11]`, the incoming edge has index
`2` and label `tau51`, the outgoing edge has index `3` and label `tau15`, and both terms use
the same member-sensitive factor over the pivot `p 3 = 7`. The two Dirichlet indices remain
separate. -/
theorem canonical_tau51_tau15_central_pivot_specialization
    (rho : {z : ℂ // IsNontrivialZetaZero z}) (s : ℂ) :
    transformOf (p 2 % 6) (p 3 % 6) = Transform6.tau51
      ∧ transformOf (p 3 % 6) (p 4 % 6) = Transform6.tau15
      ∧ grammarTransformIndicator Transform6.tau51 2 = 1
      ∧ grammarTransformIndicator Transform6.tau15 3 = 1
      ∧ localEdgeChannelTerm (canonicalCarrier rho) s 2
          = centralPivotCarrierFactor rho 2
            * primeDirichletWeight (s - ((rho : ℂ) - 1 / 2)) 2
      ∧ localEdgeChannelTerm (canonicalCarrier rho) s 3
          = centralPivotCarrierFactor rho 2 * localEdgeDefect (rho : ℂ) 3
            * primeDirichletWeight s 3
      ∧ centralPivotCarrierFactor rho 2
          = (canonicalCarrier rho).source * towerCharacter (7 : ℝ) (rho : ℂ) := by
  have hpair := (sigmaPattern_iff_transitionPair (n := 2) (by norm_num)).mp
    ⟨sigma_two, sigma_three, sigma_four⟩
  refine ⟨canonical_pivot_edges.1, canonical_pivot_edges.2, hpair.1, hpair.2,
    incomingIncidence_eq_central_mul_translate rho s 2, ?_, ?_⟩
  · simpa using outgoingIncidence_eq_central_mul_defect rho s 2
  · simp [centralPivotCarrierFactor, p_three]

/-! ## P3 - centered Chebyshev identity with separate labels -/

/-- `LEFT` interval increment for one fixed reflected-pair member. -/
def deltaLEFT (rho : {z : ℂ // IsNontrivialZetaZero z}) (n : ℕ) : ℝ :=
  primitiveThetaPart (reflectedPairLeftPrimitive rho) (p (n + 1) : ℝ)
    - primitiveThetaPart (reflectedPairLeftPrimitive rho) (p n : ℝ)

/-- `RIGHT` interval increment for the reflected member in the same pair. -/
def deltaRIGHT (rho : {z : ℂ // IsNontrivialZetaZero z}) (n : ℕ) : ℝ :=
  primitiveThetaPart (reflectedPairRightPrimitive rho) (p (n + 1) : ℝ)
    - primitiveThetaPart (reflectedPairRightPrimitive rho) (p n : ℝ)

/-- `REST` interval increment, kept separate from both labelled members. -/
def deltaREST (rho : {z : ℂ // IsNontrivialZetaZero z}) (n : ℕ) : ℝ :=
  primitiveThetaPart (reflectedPairRestPrimitive rho) (p (n + 1) : ℝ)
    - primitiveThetaPart (reflectedPairRestPrimitive rho) (p n : ℝ)

/-- `IDENTITY / NONTERMINAL`: the centered Chebyshev mark is simultaneously
its grammar core and the exact two-border labelled-zero interval difference plus explicit
prime geometry and the two integer lifts. No new `tsum` is introduced, and `LEFT`, `RIGHT`,
and `REST` remain distinct terms. -/
theorem centeredChebyshevGrammarMark_eq_labelled_zero_interval
    {n : ℕ} (hn : 2 ≤ n) {rho : {z : ℂ // IsNontrivialZetaZero z}}
    (hoff : (rho : ℂ).re ≠ 1 / 2) :
    ∃ kL kR : ℤ,
      centeredChebyshevGrammarMark n kL kR = centeredChebyshevMarkCore n
        ∧ centeredChebyshevGrammarMark n kL kR
          = -deltaLEFT rho n - deltaRIGHT rho n - deltaREST rho n
            + ((p (n + 2) : ℝ) - (p n : ℝ)) / 2
            + Real.log (p (n + 1) : ℝ) - 3 * ((kL : ℝ) + (kR : ℝ)) := by
  obtain ⟨kL, kR, hcore⟩ := centeredChebyshevGrammarMark_eq_core hn
  refine ⟨kL, kR, hcore, ?_⟩
  have hleft := primeGapMidpointError_eq_left_right_rest n hoff
  have hright := primeGapMidpointError_eq_left_right_rest (n + 1) hoff
  unfold centeredChebyshevGrammarMark deltaLEFT deltaRIGHT deltaREST
  rw [hleft, hright]
  ring

end RhGap

section Certification

#check @RhGap.centralPivotMemberSensitiveFactorization
#check @RhGap.twoIncidences_share_central_member_sensitive_factor
#check @RhGap.incoming_incidence_not_pivot_indexed
#check @RhGap.centeredChebyshevGrammarMark_eq_core
#check @RhGap.primeGapMidpointError_eq_left_right_rest
#check @RhGap.riemannHypothesis_of_grammarTowerZeroFidelityObject
#check @RhGap.centralPivotResidualZeroBlind_is_target_strength
#check @RhGap.canonical_tau51_tau15_central_pivot_specialization
#check @RhGap.centeredChebyshevGrammarMark_eq_labelled_zero_interval

#print axioms RhGap.centralPivotMemberSensitiveFactorization
#print axioms RhGap.twoIncidences_share_central_member_sensitive_factor
#print axioms RhGap.incoming_incidence_not_pivot_indexed
#print axioms RhGap.centeredChebyshevGrammarMark_eq_core
#print axioms RhGap.primeGapMidpointError_eq_left_right_rest
#print axioms RhGap.riemannHypothesis_of_grammarTowerZeroFidelityObject
#print axioms RhGap.centralPivotResidualZeroBlind_is_target_strength
#print axioms RhGap.canonical_tau51_tau15_central_pivot_specialization
#print axioms RhGap.centeredChebyshevGrammarMark_eq_labelled_zero_interval

end Certification
