/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.SemanticTransportClosure20260821.FullyAlignedStrictRightHalfBarycentricBound

/-!
# Fully aligned first-return curl as an exact four-point Perron difference

This module continues S15 without adding a scientific premise.

C7 identifies the integrated H11 curl with the difference between the first and last
source-sensitive prime-edge increments.  Each such increment is itself the discrete derivative
of the exact reflected Perron difference

    Dρ(x) = term(x,ρ) - term(x,reflectConjZero ρ).

Therefore the whole first-return curl admits an exact four-point form on the SAME true zero and
the SAME first-return block:

    Curl_total
      = [Dρ(p(start+1)) - Dρ(p(start))]
        - [Dρ(p(finish)) - Dρ(p(last))].

This is only an exposure theorem.  It does not assert that the four-point expression vanishes or
is nonzero.  Its purpose is to put C7 directly in the language consumed by AV/Perron/carrier so
that a genuinely independent second evaluation can be searched for without confusing vertex
norm growth with complex edge-increment inequalities.
-/

open Complex Finset BigOperators

noncomputable section

namespace RhGap

/-- A source-row difference against the functional mirror is exactly the prime-step discrete
derivative of `reflectedResidueDifference`. -/
theorem sourceRowDifference_reflect_eq_reflectedDifference_step
    (rho : {z : ℂ // IsNontrivialZetaZero z}) (n k : ℕ) :
    sourceRowDifference rho (reflectConjZero rho) n k
      = reflectedResidueDifference rho (p (n + k + 1) : ℝ)
        - reflectedResidueDifference rho (p (n + k) : ℝ) := by
  unfold sourceRowDifference zeroPrimeStepContribution reflectedResidueDifference
  ring

namespace SemanticTransportClosure20260821
namespace FullyAlignedSameEventContext

variable {T : ℝ} (X : FullyAlignedSameEventContext T)

/-- **C9-A.** The integrated first-return curl is an exact four-point expression in the same
reflected Perron-difference function used by AV. -/
theorem firstReturnTotalCurl_eq_reflectedDifference_fourPoint :
    X.firstReturnTotalCurl
      = (RhGap.reflectedResidueDifference X.zero (RhGap.p (X.start + 1) : ℝ)
          - RhGap.reflectedResidueDifference X.zero (RhGap.p X.start : ℝ))
        - (RhGap.reflectedResidueDifference X.zero (RhGap.p X.finish : ℝ)
          - RhGap.reflectedResidueDifference X.zero (RhGap.p X.last : ℝ)) := by
  rw [X.firstReturnTotalCurl_eq_endpointDifference,
    RhGap.sourceRowDifference_reflect_eq_reflectedDifference_step,
    RhGap.sourceRowDifference_reflect_eq_reflectedDifference_step]
  simp only [Nat.add_zero]
  rw [X.start_add_firstReturnLastOffset_eq_last, X.last_succ_eq_finish]

/-- **C9-B.** Equivalent four-point form for the full grammar-voice discrepancy. -/
theorem grammarVoiceRow_difference_eq_weight_mul_reflectedDifference_fourPoint :
    RhGap.grammarVoiceRow X.zero X.start X.firstReturnLength
        - RhGap.grammarVoiceRow X.mirror X.start X.firstReturnLength
      = (RhGap.grammarWeight X.start 0 : ℂ)
        * ((RhGap.reflectedResidueDifference X.zero (RhGap.p (X.start + 1) : ℝ)
              - RhGap.reflectedResidueDifference X.zero (RhGap.p X.start : ℝ))
          - (RhGap.reflectedResidueDifference X.zero (RhGap.p X.finish : ℝ)
              - RhGap.reflectedResidueDifference X.zero (RhGap.p X.last : ℝ))) := by
  rw [X.grammarVoiceRow_difference_eq_weight_mul_firstReturnTotalCurl,
    X.firstReturnTotalCurl_eq_reflectedDifference_fourPoint]

#print axioms RhGap.sourceRowDifference_reflect_eq_reflectedDifference_step
#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.firstReturnTotalCurl_eq_reflectedDifference_fourPoint
#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.grammarVoiceRow_difference_eq_weight_mul_reflectedDifference_fourPoint

end FullyAlignedSameEventContext
end SemanticTransportClosure20260821
end RhGap
