/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.Round26FDPerronCarrierHolonomy
import RhGapCriterion.Round26B4GrammarVoiceRow
import RhGapCriterion.SemanticTransportClosure20260821.FullyAlignedSameEventContext

/-!
# Exact Perron / grammar-voice / carrier weld on one true zero

`zeroPrimeStepContribution`, `grammarVoiceStep` and the transformed carrier have historically
been used as different views.  They are not different sources of information.  This file
identifies them pointwise before any sum.

For a true zero `rho` and a positive scale `P`,

```text
nontrivialZeroResidueTerm(P,rho)
  = centerScale(P) * rawZeroPrimeSignature(rho,P)
  = centerScale(P) * source(rho) * towerCharacter(P,rho)^(-1).
```

Hence one zero/prime table entry is exactly the difference of two endpoint evaluations of the
SAME true-zero carrier.  The grammatical voice merely multiplies that exact difference by the
prime-only integer `grammarWeight`.

This is the load-bearing identity needed to compare the first-return assembly with beta/gamma
and tangent contacts without changing objects.
-/

open Real Complex

noncomputable section

namespace RhGap

/-- The exact centering factor already used by `centeredPerronResidueSignature`. -/
noncomputable def perronCenterScale (P : Real) : Complex :=
  ((Real.exp (Real.log P / 2) : Real) : Complex)

@[simp] theorem perronCenterScale_ne_zero (P : Real) : perronCenterScale P ≠ 0 := by
  unfold perronCenterScale
  exact_mod_cast (ne_of_gt (Real.exp_pos (Real.log P / 2)))

/-- Undo the centering in `Round26FD`: the individual Perron term is center scale times the
raw true-zero signature. -/
theorem nontrivialZeroResidueTerm_eq_centerScale_mul_rawSignature
    (rho : {z : Complex // IsNontrivialZetaZero z})
    {P : Real} (hP : 0 < P) :
    nontrivialZeroResidueTerm P rho
      = perronCenterScale P * rawZeroPrimeSignature rho P := by
  have h := centeredPerronResidueSignature_eq_rawZeroPrimeSignature rho hP
  rw [centeredPerronResidueSignature,
    residue_perronZetaIntegrand_zero_eq_nontrivialZeroResidueTerm rho hP] at h
  change nontrivialZeroResidueTerm P rho / perronCenterScale P
      = rawZeroPrimeSignature rho P at h
  have hmul := (div_eq_iff (perronCenterScale_ne_zero P)).mp h
  simpa [mul_comm] using hmul

/-- One prime-scale endpoint of the exact member-sensitive Perron/carrier line. -/
noncomputable def carrierPerronEndpoint
    (rho : {z : Complex // IsNontrivialZetaZero z}) (n : Nat) : Complex :=
  perronCenterScale (p n : Real)
    * (canonicalCarrier rho).source
    * ((canonicalCarrier rho).character n)⁻¹

/-- The endpoint object is literally the original individual Perron zero term at the same
prime. -/
theorem carrierPerronEndpoint_eq_nontrivialZeroResidueTerm
    (rho : {z : Complex // IsNontrivialZetaZero z}) (n : Nat) :
    carrierPerronEndpoint rho n = nontrivialZeroResidueTerm (p n : Real) rho := by
  rw [nontrivialZeroResidueTerm_eq_centerScale_mul_rawSignature rho (p_pos_real n)]
  simp [carrierPerronEndpoint, rawZeroPrimeSignature]
  ring

/-- The zero/prime refinement-table cell is exactly a forward difference of the SAME carrier
endpoint function. -/
theorem zeroPrimeStepContribution_eq_carrier_endpoint_difference
    (rho : {z : Complex // IsNontrivialZetaZero z}) (n k : Nat) :
    zeroPrimeStepContribution rho n k
      = carrierPerronEndpoint rho (n + k + 1)
          - carrierPerronEndpoint rho (n + k) := by
  unfold zeroPrimeStepContribution
  rw [carrierPerronEndpoint_eq_nontrivialZeroResidueTerm,
    carrierPerronEndpoint_eq_nontrivialZeroResidueTerm]

/-- Therefore the grammar-voice cell is not a separate analytic object: it is the prime-only
integer grammar weight multiplying that same member-sensitive carrier difference. -/
theorem grammarVoiceStep_eq_weight_mul_carrier_difference
    (rho : {z : Complex // IsNontrivialZetaZero z}) (n k : Nat) :
    grammarVoiceStep rho n k
      = (grammarWeight n k : Complex)
          * (carrierPerronEndpoint rho (n + k + 1)
              - carrierPerronEndpoint rho (n + k)) := by
  unfold grammarVoiceStep
  rw [zeroPrimeStepContribution_eq_carrier_endpoint_difference]

/-- The reflected row defect is exactly a four-endpoint carrier rectangle.  No sum and no
projection occur. -/
theorem grammarVoiceStep_sub_mirror_eq_carrier_rectangle
    (rho : {z : Complex // IsNontrivialZetaZero z}) (n k : Nat) :
    grammarVoiceStep rho n k - grammarVoiceStep (reflectConjZero rho) n k
      = (grammarWeight n k : Complex)
          * ((carrierPerronEndpoint rho (n + k + 1)
                - carrierPerronEndpoint (reflectConjZero rho) (n + k + 1))
              - (carrierPerronEndpoint rho (n + k)
                - carrierPerronEndpoint (reflectConjZero rho) (n + k))) := by
  rw [grammarVoiceStep_eq_weight_mul_carrier_difference,
    grammarVoiceStep_eq_weight_mul_carrier_difference]
  ring

/-- A row contribution defect is precisely inequality of the two carrier endpoint increments. -/
theorem rowContributionDefect_iff_carrier_increment_ne
    (rho sigma : {z : Complex // IsNontrivialZetaZero z}) (n k : Nat) :
    RowContributionDefect rho sigma n k ↔
      carrierPerronEndpoint rho (n + k + 1) - carrierPerronEndpoint rho (n + k)
        ≠ carrierPerronEndpoint sigma (n + k + 1) - carrierPerronEndpoint sigma (n + k) := by
  unfold RowContributionDefect
  rw [zeroPrimeStepContribution_eq_carrier_endpoint_difference,
    zeroPrimeStepContribution_eq_carrier_endpoint_difference]

namespace SemanticTransportClosure20260821.FullyAlignedSameEventContext

variable {T : Real} (X : SemanticTransportClosure20260821.FullyAlignedSameEventContext T)

/-- At the synchronized first edge, H3/AV's member-sensitive defect is now expressed directly
on the exact carrier endpoints of `X.zero` and `X.mirror`. -/
theorem startCarrierIncrementDefect :
    carrierPerronEndpoint X.zero (X.start + 1) - carrierPerronEndpoint X.zero X.start
      ≠ carrierPerronEndpoint X.mirror (X.start + 1) - carrierPerronEndpoint X.mirror X.start := by
  exact (rowContributionDefect_iff_carrier_increment_ne X.zero X.mirror X.start 0).mp
    X.startRowDefect

/-- The opposite last edge of the SAME first return carries the same typed carrier-level
inequality. -/
theorem lastCarrierIncrementDefect :
    carrierPerronEndpoint X.zero (X.last + 1) - carrierPerronEndpoint X.zero X.last
      ≠ carrierPerronEndpoint X.mirror (X.last + 1) - carrierPerronEndpoint X.mirror X.last := by
  exact (rowContributionDefect_iff_carrier_increment_ne X.zero X.mirror X.last 0).mp
    X.lastRowDefect

/-- Start grammatical voice written only with the true-zero source and tower character hidden
inside `carrierPerronEndpoint`, on the SAME first-return edge. -/
theorem startGrammarVoice_carrier_formula :
    grammarVoiceStep X.zero X.start 0
      = (grammarWeight X.start 0 : Complex)
          * (carrierPerronEndpoint X.zero (X.start + 1)
              - carrierPerronEndpoint X.zero X.start) := by
  simpa using grammarVoiceStep_eq_weight_mul_carrier_difference X.zero X.start 0

/-- Same formula at the opposite endpoint. -/
theorem lastGrammarVoice_carrier_formula :
    grammarVoiceStep X.zero X.last 0
      = (grammarWeight X.last 0 : Complex)
          * (carrierPerronEndpoint X.zero (X.last + 1)
              - carrierPerronEndpoint X.zero X.last) := by
  simpa using grammarVoiceStep_eq_weight_mul_carrier_difference X.zero X.last 0

end SemanticTransportClosure20260821.FullyAlignedSameEventContext

#print axioms RhGap.nontrivialZeroResidueTerm_eq_centerScale_mul_rawSignature
#print axioms RhGap.carrierPerronEndpoint_eq_nontrivialZeroResidueTerm
#print axioms RhGap.zeroPrimeStepContribution_eq_carrier_endpoint_difference
#print axioms RhGap.grammarVoiceStep_eq_weight_mul_carrier_difference
#print axioms RhGap.grammarVoiceStep_sub_mirror_eq_carrier_rectangle
#print axioms RhGap.rowContributionDefect_iff_carrier_increment_ne
#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.startCarrierIncrementDefect
#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.lastCarrierIncrementDefect

end RhGap
