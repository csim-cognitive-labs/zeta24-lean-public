/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/

import RhGapCriterion.ScientificRebuild20260828.GrammarReturnFracture
import RhGapCriterion.SemanticTransportClosure20260821.FullyAlignedSameEventContext
import RhGapCriterion.SemanticTransportClosure20260821.FullyAlignedQuartetVonMangoldtWeld
import RhGapCriterion.Round27EFiberedPartnershipTDD

/-!
# Scientific rebuild 2026-08-28 — same-member diagnostic support layer

This module remains useful, but it is no longer the active proof spine.

It certifies exact facts about one genuine member inside the historical fully-aligned context:

1. `rho` is a genuine nontrivial zeta zero and OFF is only a property of that real member;
2. the prime grammar is immutable and reconstructed collectively through von Mangoldt;
3. the same zero has an exact member-sensitive `trueZeroQReturn`/Tower reflection;
4. the selected prime grammar return is real;
5. under OFF the one-member reflection does not return;
6. the same member's tangent contacts recover its coordinates exactly.

The crucial correction is interpretative and is now written into the Lean source: item 5 is a
DIAGNOSTIC FRACTURE, not a contradiction with item 2.  A collective reconstruction theorem does
not force one term of that reconstruction to return.  `FinalSemanticLockStrengthAudit.lean`
proves that imposing such a universal member-return lock is exactly RH-strength.

The active relational architecture is `RealObjectsSpine.lean`, which begins earlier from zeta,
proved trivial zeros and genuine nontrivial zeros, and then constructs the true quartet,
distinct same-height pair, ordered zero relation and mirror-pair/prime-column weld before any
comparison with prime-gap grammar.
-/

open Complex Finset BigOperators

noncomputable section

namespace RhGap.ScientificRebuild20260828

abbrev EventContext := RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext

namespace EventContext

variable {T : ℝ} (X : EventContext T)

/-- The subject is the literal genuine nontrivial zeta zero carried by the event. -/
theorem trueMember : RhGap.IsNontrivialZetaZero (X.zero : ℂ) :=
  X.zero.property

/-- OFF is a property of that same genuine zero, never a second entity. -/
theorem offLine : (X.zero : ℂ).re ≠ 1 / 2 :=
  X.base.discovery.offLine

/-- The selected true zero lies in the open strip. -/
theorem openStrip :
    0 < (X.zero : ℂ).re ∧ (X.zero : ℂ).re < 1 :=
  RhGap.isNontrivialZetaZero_re_mem_Ioo X.zero.property

/-- The selected branch has genuine positive height. -/
theorem positiveHeight : 0 < (X.zero : ℂ).im := by
  have hmem := X.base.discovery.zero_mem
  unfold RhGap.positiveRepresentatives at hmem
  rw [Finset.mem_filter] at hmem
  exact hmem.2

/-- Same zero / same block / same canonical source in the existing localized partnership. -/
theorem partnershipIdentity :
    X.partnership.zero = X.zero
      ∧ X.partnership.block = X.block
      ∧ X.partnership.capture.source = RhGap.canonicalZetaZeroSource :=
  ⟨X.partnership_zero, X.partnership_block, X.partnership.source_canonical⟩

/-- Von Mangoldt reconstruction fixes the actual prime grammar on this literal first-return
block.  This statement is collective and contains no member-return conclusion. -/
theorem vonMangoldtGrammarLockOnBlock :
    vonMangoldtReconstructedGrammar X.block.pStart X.block.pLen
      = canonicalPrimeGrammar X.block.pStart X.block.pLen :=
  vonMangoldt_grammar_lock X.block.pStart X.block.pLen

/-- The partnership's prime side is the same immutable canonical grammar. -/
theorem partnershipPrimeSideIsCanonical :
    X.partnership.capture.primeSide
      = canonicalPrimeGrammar X.block.pStart X.block.pLen := by
  unfold canonicalPrimeGrammar
  exact X.capture_primeSide_eq_M

/-- The same partnership's reconstructed side is also that same immutable grammar. -/
theorem partnershipPrimeSideIsVonMangoldtReconstruction :
    X.partnership.capture.primeSide
      = vonMangoldtReconstructedGrammar X.block.pStart X.block.pLen := by
  unfold vonMangoldtReconstructedGrammar
  exact X.capture_primeSide_eq_MZ

/-- `M^Z=M` is equality to one fixed von-Mangoldt-determined collective grammar object. -/
theorem MZ_eq_M :
    vonMangoldtReconstructedGrammar X.block.pStart X.block.pLen
      = canonicalPrimeGrammar X.block.pStart X.block.pLen :=
  X.vonMangoldtGrammarLockOnBlock

/-- The true quartet in the explicit formula is seeded definitionally by this same zero. -/
theorem quartetIdentity :
    X.trueQuartet.seed = X.zero ∧ X.trueQuartet.sameHeightMirror = X.mirror :=
  ⟨X.trueQuartet_seed, X.trueQuartet_sameHeightMirror⟩

/-- Exact quartet/von-Mangoldt accounting for the SAME true zero while the genuine complement
remains present.  The equality is still a collective explicit-formula statement. -/
theorem sameZeroVonMangoldtQuartet
    {x : ℝ} (hx : 1 < x) :
    RhGap.smoothedVonMangoldtSum x
      =
    ((x : ℂ) / 2
        + (-logDeriv riemannZeta 0)
        + logDeriv riemannZeta (-1) * (x : ℂ)⁻¹
        + (∑' n : ℕ, RhGap.trivialZeroResidueTerm x n))
      + (∑ rho ∈ X.trueQuartet.subtypeMembers, RhGap.nontrivialZeroResidueTerm x rho)
      + (∑' rho : { rho : {z : ℂ // RhGap.IsNontrivialZetaZero z} //
            rho ∉ X.trueQuartet.subtypeMembers },
            RhGap.nontrivialZeroResidueTerm x
              (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})) :=
  X.sameZero_smoothedVonMangoldt_quartet_decomposition hx

/-- The selected first return is a return of the actual immutable PRIME grammar. -/
theorem primeGrammarReturn : PrimeGrammarReturn X.start X.finish := by
  unfold PrimeGrammarReturn
  simpa [X.block_start, X.block_end] using X.grammaticalReturn

/-- At that prime return, the member-sensitive grammatical reflection reduces exactly to
same-zero transport.  This theorem deliberately does NOT state that the transport returns. -/
theorem memberReflectionAtPrimeReturn :
    memberGrammarReflection X.start X.finish X.zero
      = RhGap.trueZeroReturnTransport X.start X.finish X.zero :=
  memberGrammarReflection_at_primeGrammarReturn X.zero X.primeGrammarReturn

/-- OFF breaks the return of the member-sensitive reflection on the same nontrivial block.  This
is an exact one-member diagnostic of the radial defect, not a contradiction with the collective
prime grammar. -/
theorem offMemberReflectionDoesNotReturn :
    ¬ MemberReflectionReturn X.start X.finish X.zero :=
  trueOffLine_memberReflection_doesNotReturn
    X.start_ge_two X.start_lt_finish X.zero X.offLine

/-- Exact historical diagnostic fracture: prime return and member return are different
propositions and can disagree. -/
theorem exactReturnFracture :
    PrimeGrammarReturn X.start X.finish
      ∧ ¬ MemberReflectionReturn X.start X.finish X.zero :=
  ⟨X.primeGrammarReturn, X.offMemberReflectionDoesNotReturn⟩

/-- A true contact pair recovers beta and gamma of the literal same zero. -/
theorem contactPairRecoversSameZero
    {m : Nat} (hm : 1 ≤ m) (k : Int) :
    RhGap.e44TangentRecoveredBeta
        (RhGap.trueZeroTangentContact X.zero k)
        (RhGap.trueZeroTangentStageRight X.zero k m) m = (X.zero : ℂ).re
      ∧ RhGap.e44RecoveredGamma
        (RhGap.trueZeroTangentContact X.zero k)
        (RhGap.trueZeroTangentStageRight X.zero k m) m = (X.zero : ℂ).im := by
  have hbeta : (X.zero : ℂ).re ≠ 0 := ne_of_gt X.openStrip.1
  have hgamma : (X.zero : ℂ).im ≠ 0 := ne_of_gt X.positiveHeight
  exact ⟨trueZero_beta_from_contact_pair X.zero hbeta X.positiveHeight hm k,
    trueZero_gamma_from_contact_pair X.zero hgamma hm k⟩

/-- OFF separation is visible in true contacts of the same member/mirror pair. -/
theorem contactFracture (k : Int) :
    RhGap.trueZeroTangentContact X.zero k
      ≠ RhGap.trueZeroTangentContact X.mirror k := by
  simpa using trueOffLine_contact_ne_mirror X.zero X.positiveHeight X.offLine k

/-- Contact-to-prime transport retains the same true zero.  `n` remains an independent prime
index; this theorem is not a zero-rank/prime-rank law. -/
theorem contactToPrimeCocycle (k : Int) (n : Nat) :
    RhGap.transformedZeroScaleCocycle (X.zero : ℂ)
        (RhGap.trueZeroTangentContact X.zero k) (RhGap.p n : ℝ)
      = RhGap.towerCharacter (RhGap.p n : ℝ) (X.zero : ℂ)
          / RhGap.towerCharacter
              (RhGap.trueZeroTangentContact X.zero k) (X.zero : ℂ) :=
  trueZero_contact_to_prime_cocycle X.zero k n

/-- Perron and carrier are welded on the literal same first-return block. -/
theorem perronCarrierSameBlock :
    RhGap.centeredPerronResidueSignature X.zero (RhGap.p X.block.pStart : ℝ)
        / RhGap.centeredPerronResidueSignature X.zero (RhGap.p X.block.pEnd : ℝ)
      = (RhGap.canonicalCarrier X.zero).toBlockHolonomy X.block.pStart X.block.pEnd :=
  X.directPerronCarrierWeld

/-- All 32 nonterminal surfaces remain properties of the same localized partnership. -/
theorem nonterminal32 :
    RhGap.FiberedPartnershipTDDMinusFidelity X.partnership :=
  RhGap.fiberedPartnershipTDDMinusFidelity_holds X.partnership

end EventContext

/-- The complete prime history determines the complete canonical true-zero source, including
multiplicity.  This theorem is about WHICH true zeros exist; it does not identify a member
reflection return with a prime grammar return. -/
theorem primesDetermineCanonicalZeroSource
    (F : ℂ → ℂ) (hF : RhGap.IsPrimeDeterminedZetaContinuation F) :
    RhGap.primeDeterminedZeroSource F = RhGap.canonicalZetaZeroSource :=
  RhGap.primeDeterminedZeroSource_eq_canonical F hF

end RhGap.ScientificRebuild20260828

#print axioms RhGap.ScientificRebuild20260828.EventContext.trueMember
#print axioms RhGap.ScientificRebuild20260828.EventContext.vonMangoldtGrammarLockOnBlock
#print axioms RhGap.ScientificRebuild20260828.EventContext.primeGrammarReturn
#print axioms RhGap.ScientificRebuild20260828.EventContext.memberReflectionAtPrimeReturn
#print axioms RhGap.ScientificRebuild20260828.EventContext.offMemberReflectionDoesNotReturn
#print axioms RhGap.ScientificRebuild20260828.EventContext.exactReturnFracture
#print axioms RhGap.ScientificRebuild20260828.EventContext.contactPairRecoversSameZero
#print axioms RhGap.ScientificRebuild20260828.primesDetermineCanonicalZeroSource
