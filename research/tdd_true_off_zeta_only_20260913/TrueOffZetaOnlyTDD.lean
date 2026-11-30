import RhGapCriterion.ScientificRebuild20260829.PreOffZeroPrimeEdgeRigidity
import RhGapCriterion.Round26B4ReflectionOrbit
import RhGapCriterion.SemanticTransportClosure20260821.FullyAlignedQuartetVonMangoldtWeld
import RhGapCriterion.SemanticTransportClosure20260821.FullyAlignedSameEventContext

/-!
# TRUE-OFF-ZETA-ONLY TDD

Research TDD only.  No synthetic OFF point occurs in this file.
Every OFF subject is already a genuine `IsNontrivialZetaZero` and OFF is only a
contradiction hypothesis on its real part.

This file intentionally does NOT introduce a `returnEq`, oriented fidelity,
normality, RH, or any replacement terminal socket.
-/

open Complex Finset BigOperators

noncomputable section

namespace RhGap.TrueOffZetaOnlyTDD

/-- A genuine OFF zero has a genuinely distinct functional mirror. -/
theorem trueOff_mirror_distinct
    (rho : {z : ℂ // IsNontrivialZetaZero z})
    (hoff : (rho : ℂ).re ≠ 1 / 2) :
    reflectConjZero rho ≠ rho :=
  reflectConjZero_ne_self_iff.mpr hoff

/-- The functional mirror of a genuine zero is at exactly the same height. -/
theorem trueOff_mirror_same_height
    (rho : {z : ℂ // IsNontrivialZetaZero z}) :
    ((reflectConjZero rho : {z : ℂ // IsNontrivialZetaZero z}) : ℂ).im
      = (rho : ℂ).im := by
  simpa using reflectConjZero_im rho

/-- OFF orbit contribution is the exact two-member Perron contribution, not a synthetic model. -/
theorem trueOff_orbitStep_exact_pair
    (rho : {z : ℂ // IsNontrivialZetaZero z})
    (hoff : (rho : ℂ).re ≠ 1 / 2) (n k : ℕ) :
    orbitStepContribution rho n k
      = zeroPrimeStepContribution rho n k
        + zeroPrimeStepContribution (reflectConjZero rho) n k :=
  orbitStepContribution_of_off_critical_line hoff n k

/-- On every von-Mangoldt reconstructed prime edge, a genuine OFF member and its genuine mirror
have distinct member-sensitive transformed signatures. -/
theorem trueOff_vonMangoldt_edge_signatures_distinct
    (rho : {z : ℂ // IsNontrivialZetaZero z})
    (hoff : (rho : ℂ).re ≠ 1 / 2) (n : ℕ) :
    ScientificRebuild20260829.vonMangoldtPrimeEdgeVoiceSignature (rho : ℂ) n
      ≠ ScientificRebuild20260829.vonMangoldtPrimeEdgeVoiceSignature
          ((reflectConjZero rho : {z : ℂ // IsNontrivialZetaZero z}) : ℂ) n := by
  have hne : rho ≠ reflectConjZero rho := by
    intro h
    exact (trueOff_mirror_distinct rho hoff) h.symm
  exact
    ScientificRebuild20260829.distinct_trueZeros_separated_on_every_vonMangoldtPrimeEdge
      rho (reflectConjZero rho) hne n

end RhGap.TrueOffZetaOnlyTDD

namespace RhGap.SemanticTransportClosure20260821.TrueOffZetaOnlyTDD

/-- The same fully-aligned TRUE-zero context carries M and M^Z on one literal block. -/
example {T : ℝ} (X : FullyAlignedSameEventContext T) :
    X.partnership.capture.primeSide
        = RhGap.completeGrammarBlockOf RhGap.piCount RhGap.p RhGap.gnat
            X.block.pStart X.block.pLen
      ∧ X.partnership.capture.primeSide
        = RhGap.completeGrammarBlockOf RhGap.zerosPrimeCount RhGap.zerosPrimePosition
            RhGap.zerosPrimeGap X.block.pStart X.block.pLen :=
  ⟨X.capture_primeSide_eq_M, X.capture_primeSide_eq_MZ⟩

/-- Direct and reflected Perron signatures are welded separately to carriers on the SAME block. -/
example {T : ℝ} (X : FullyAlignedSameEventContext T) :
    RhGap.centeredPerronResidueSignature X.zero (RhGap.p X.block.pStart : ℝ) /
        RhGap.centeredPerronResidueSignature X.zero (RhGap.p X.block.pEnd : ℝ)
      = (RhGap.canonicalCarrier X.zero).toBlockHolonomy X.block.pStart X.block.pEnd
    ∧
    RhGap.centeredPerronResidueSignature X.mirror (RhGap.p X.block.pStart : ℝ) /
        RhGap.centeredPerronResidueSignature X.mirror (RhGap.p X.block.pEnd : ℝ)
      = (RhGap.canonicalCarrier X.mirror).toBlockHolonomy X.block.pStart X.block.pEnd :=
  ⟨X.directPerronCarrierWeld, X.reflectedPerronCarrierWeld⟩

/-- The true quartet is literally seeded by the same member and same-height mirror. -/
example {T : ℝ} (X : FullyAlignedSameEventContext T) :
    X.trueQuartet.seed = X.zero ∧ X.trueQuartet.sameHeightMirror = X.mirror :=
  ⟨X.trueQuartet_seed, X.trueQuartet_sameHeightMirror⟩

/-- Exact first grammatical return on the same prime block. -/
example {T : ℝ} (X : FullyAlignedSameEventContext T) :
    (∏ n ∈ Finset.Ico X.block.pStart X.block.pEnd, (1 - 2 * RhGap.cross n)) = 1 :=
  X.grammaticalReturn

/-- Under the genuine OFF context, the same true member does NOT spectrally return.
This is not a contradiction: no theorem in this TDD converts grammatical return into spectral
return.  That missing conversion is exactly what must NOT be reintroduced as a premise. -/
example {T : ℝ} (X : FullyAlignedSameEventContext T) :
    ‖RhGap.trueZeroCarrier X.zero X.finish‖
      ≠ ‖RhGap.trueZeroCarrier X.zero X.start‖ :=
  X.liftedMemberDoesNotReturn

end RhGap.SemanticTransportClosure20260821.TrueOffZetaOnlyTDD
