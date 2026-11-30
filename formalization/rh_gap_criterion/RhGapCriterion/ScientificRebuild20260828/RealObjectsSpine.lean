/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/

import RhGapCriterion.ZetaTrivialZeroSimplicityP4_5
import RhGapCriterion.TrueZeroQuartet
import RhGapCriterion.Round26B4OrderedGapPositionInterface
import RhGapCriterion.SemanticMirrorPairPrimeWeld
import RhGapCriterion.E44VonMangoldtGrammarBridge
import RhGapCriterion.TrueZeroTangentContactGeometry
import RhGapCriterion.ScientificRebuild20260828.FinalSemanticLockStrengthAudit

/-!
# Real-object semantic spine

This file replaces the invalid proof posture that started from an isolated hypothetical OFF
member and immediately asked a member-sensitive return to reproduce a collective prime return.

The active proof objects are now introduced in their mathematical order:

1. the actual Riemann zeta function and its proved trivial zeros;
2. an actual nontrivial zeta zero, never a synthetic point;
3. if that genuine zero is assumed off the critical line, its full genuine symmetry quartet;
4. in particular the two distinct genuine same-height members `rho` and `reflectConjZero rho`;
5. the ordered zero-side relation produced by those real members;
6. the canonical prime history and its strictly positive consecutive-prime gaps;
7. the already-proved mirror-pair/prime-column weld, which puts the pair-sensitive defect and
   the canonical prime column in one typed object without identifying their two indices;
8. the exact tangent contacts of the same genuine zero and the corrected E44 law.

## Deliberate scientific boundary

This file does NOT contain and must not be read as containing any theorem saying

* zero-gap index = prime-gap index;
* a collective von-Mangoldt equality implies a memberwise return;
* `MemberReflectionReturn` follows from `M^Z=M`;
* the prime gap itself is deformed by an OFF zero;
* a tangent contact is a prime by rank;
* `FINAL_SEMANTIC_LOCK` is an independently derived theorem.

The last item is especially important: `FinalSemanticLockStrengthAudit.lean` proves that
`FINAL_SEMANTIC_LOCK` is equivalent to RH.  It is therefore an audit of terminal strength, not
an active premise or an intermediate target of the real-object spine.
-/

open Complex

noncomputable section

namespace RhGap.ScientificRebuild20260828

/-! ## 0. Zeta and the proved trivial-zero foundation -/

/-- The active spine starts from an actual proved zeta zero: every canonical trivial point
`-2(n+1)` is a zero of `riemannZeta`, and its analytic multiplicity is exactly one. -/
theorem trivialZeroFoundation (n : ℕ) :
    riemannZeta (RhGap.trivialZetaZeroAt n) = 0
      ∧ RhGap.zetaZeroMultiplicity (RhGap.trivialZetaZeroAt n) = 1 := by
  exact ⟨RhGap.riemannZeta_trivialZetaZeroAt n,
    RhGap.zetaZeroMultiplicity_trivialZetaZeroAt n⟩

/-- A nontrivial-zero object used by this spine is literally a zeta zero with the trivial-zero
case and the pole removed.  No OFF data are part of the definition of the object. -/
theorem genuineNontrivialZeroData
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}) :
    riemannZeta (rho : ℂ) = 0
      ∧ ¬ RhGap.IsTrivialZetaZero (rho : ℂ)
      ∧ (rho : ℂ) ≠ 1 :=
  rho.property

/-! ## 1. Only after the genuine zero exists do we form the OFF symmetry orbit -/

/-- An OFF assumption on a genuine nontrivial zero constructs the already-proved true quartet;
it does not create a new synthetic zero type. -/
def trueQuartetOfOffLine
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (hoff : (rho : ℂ).re ≠ 1 / 2) : RhGap.TrueZeroQuartet where
  seed := rho
  offLine := hoff

/-- One OFF seed already supplies the two distinct genuine same-height zero members needed for
an internal zero-side relation: the seed and its functional mirror. -/
theorem offLineSuppliesDistinctSameHeightPair
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (hoff : (rho : ℂ).re ≠ 1 / 2) :
    RhGap.IsNontrivialZetaZero (RhGap.reflectConjZero rho : ℂ)
      ∧ rho ≠ RhGap.reflectConjZero rho
      ∧ (RhGap.reflectConjZero rho : ℂ).im = (rho : ℂ).im
      ∧ (RhGap.reflectConjZero rho : ℂ).re = 1 - (rho : ℂ).re := by
  let Q : RhGap.TrueZeroQuartet := trueQuartetOfOffLine rho hoff
  exact ⟨(RhGap.reflectConjZero rho).property,
    Q.seed_ne_sameHeightMirror,
    Q.sameHeightMirror_im,
    Q.sameHeightMirror_re⟩

/-- The full four-member orbit is retained, including multiplicity information. -/
theorem offLineSuppliesFullQuartet
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (hoff : (rho : ℂ).re ≠ 1 / 2) :
    (trueQuartetOfOffLine rho hoff).members.card = 4
      ∧ RhGap.zetaZeroMultiplicity
          ((trueQuartetOfOffLine rho hoff).sameHeightMirror : ℂ)
        = RhGap.zetaZeroMultiplicity (rho : ℂ) := by
  let Q : RhGap.TrueZeroQuartet := trueQuartetOfOffLine rho hoff
  exact ⟨Q.members_card_eq_four, Q.sameHeightMirror_multiplicity⟩

/-! ## 2. The first grammar-like zero object is relational: an internal gap -/

/-- In the ordered positive constellation, an OFF genuine member forces an actual zero-height
internal gap somewhere.  This theorem uses the real reflected pair produced above; it does not
compare that zero-history index with any prime index. -/
theorem offLineForcesOrderedZeroGap
    (T : ℝ) (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (hmem : rho ∈ RhGap.positiveRepresentatives T)
    (hoff : (rho : ℂ).re ≠ 1 / 2) :
    ∃ i : ℕ, RhGap.orderedInternalGapWithNext T i = some 0 := by
  exact RhGap.exists_position_with_zero_internal_gap_of_off_critical_line T
    ⟨rho, hmem, hoff⟩

/-! ## 3. Prime grammar starts from real consecutive primes, independently -/

/-- Every canonical consecutive-prime gap is strictly positive.  Thus the prime relation itself
is never a zero gap and is not altered by an OFF hypothesis. -/
theorem canonicalPrimeGapPositive (n : ℕ) : 0 < RhGap.gnat n :=
  RhGap.gnat_pos n

/-- Equivalent nonzero form used by grammar code. -/
theorem canonicalPrimeGapNonzero (n : ℕ) : RhGap.gnat n ≠ 0 :=
  RhGap.gnat_ne_zero n

/-! ## 4. Existing pair-sensitive weld: same real pair, same real prime column -/

/-- The existing repository already constructs, from every positive OFF genuine zero, a
pair-specific prime junction.  The two zero rows are the seed and its true functional mirror,
while the selected column is a genuine canonical prime column. -/
theorem genuineMirrorPairPrimeJunctionExists
    (T : ℝ) (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (hmem : rho ∈ RhGap.positiveRepresentatives T)
    (hoff : (rho : ℂ).re ≠ 1 / 2) :
    Nonempty (RhGap.MirrorPairPrimeJunction T rho) :=
  RhGap.mirrorPairPrimeJunction_exists hmem hoff

/-- Strong same-object weld retained from the repository.  It carries the supplied genuine zero,
its pair-sensitive prime junction, the ordered zero-side trouble, the canonical localized
zero-prime partnership, and the nonzero radial defect. -/
theorem genuineLocalizedWeldExists
    (T : ℝ) (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (hmem : rho ∈ RhGap.positiveRepresentatives T)
    (hoff : (rho : ℂ).re ≠ 1 / 2) :
    ∃ W : RhGap.LocalizedMirrorPairPrimeWeldCase T, W.zero = rho :=
  RhGap.localizedMirrorPairPrimeWeldCase_exists_same_zero T rho hmem hoff

/-- The current exact boundary is expressed positively, not as a question: the same welded case
contains a zero-height internal relation AND a pair-sensitive defect on its selected genuine
prime block.  No equality between the zero-history gap index and the prime index is inserted. -/
theorem weldedCaseHasZeroGapAndPairPrimeDefect
    {T : ℝ} (W : RhGap.LocalizedMirrorPairPrimeWeldCase T) :
    RhGap.orderedInternalGapWithNext T W.trouble.gapIndex = some 0
      ∧ RhGap.RowContributionDefect W.zero (RhGap.reflectConjZero W.zero)
          W.partnership.block.pStart 0 :=
  RhGap.LocalizedMirrorPairPrimeWeldCase.orderedTrouble_and_pairPrimeDefect_coexist W

/-- On that exact selected prime column the canonical prime gap is still strictly positive. -/
theorem weldedCasePrimeGapPositive
    {T : ℝ} (W : RhGap.LocalizedMirrorPairPrimeWeldCase T) :
    0 < RhGap.gnat W.partnership.block.pStart :=
  RhGap.gnat_pos W.partnership.block.pStart

/-- The mirror pair has the same canonical prime labels on the selected column while its two
source-sensitive entries differ.  This is the precise, already-proved sense in which the OFF
pair is reflected differently over an immutable prime grammar.  The theorem is deliberately
nonterminal: different source entries are not by themselves a contradiction with a collective
explicit formula. -/
theorem weldedCaseSamePrimeLabelsDifferentPairEntries
    {T : ℝ} (W : RhGap.LocalizedMirrorPairPrimeWeldCase T) :
    W.junction.leftCell ≠ W.junction.rightCell ∧
      RhGap.crosswalkPrimeGap W.junction.primeIndex W.junction.leftCell
        = RhGap.crosswalkPrimeGap W.junction.primeIndex W.junction.rightCell ∧
      RhGap.crosswalkTransition W.junction.primeIndex W.junction.leftCell
        = RhGap.crosswalkTransition W.junction.primeIndex W.junction.rightCell ∧
      RhGap.crosswalkPatternBlock W.junction.primeIndex W.junction.leftCell
        = RhGap.crosswalkPatternBlock W.junction.primeIndex W.junction.rightCell ∧
      RhGap.crosswalkGrammarWeight W.junction.primeIndex W.junction.leftCell
        = RhGap.crosswalkGrammarWeight W.junction.primeIndex W.junction.rightCell ∧
      ((∃! c, c ∈ ({0, 2, 4} : Finset ℕ) ∧
          RhGap.crosswalkPrimeGap W.junction.primeIndex W.junction.leftCell % 6 = c) ↔
        (∃! c, c ∈ ({0, 2, 4} : Finset ℕ) ∧
          RhGap.crosswalkPrimeGap W.junction.primeIndex W.junction.rightCell % 6 = c)) ∧
      RhGap.crosswalkRefinementEntry W.junction.primeIndex W.junction.leftCell
        ≠ RhGap.crosswalkRefinementEntry W.junction.primeIndex W.junction.rightCell :=
  RhGap.LocalizedMirrorPairPrimeWeldCase.samePrimeLabels_pairSourceEntriesDiffer W

/-! ## 5. Tangent contacts remain coordinates of the same genuine zero -/

/-- A positive-height true zero supplies a corrected E44 tangent cell whose two endpoints are
both generated from that same zero. -/
theorem trueZeroContactCellSatisfiesCorrectedE44
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (hgamma : 0 < (rho : ℂ).im) {m : ℕ} (hm : 1 ≤ m) (k : ℤ) :
    RhGap.E44TangentEliminatedLaw
      (RhGap.trueZeroTangentContact rho k)
      (RhGap.trueZeroTangentStageRight rho k m)
      m (rho : ℂ).re :=
  RhGap.trueZero_tangentStage_satisfies_corrected_E44 rho hgamma hm k

/-- The same two true contacts recover the original height exactly. -/
theorem trueZeroContactCellRecoversGamma
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (hgamma : 0 < (rho : ℂ).im) {m : ℕ} (hm : 1 ≤ m) (k : ℤ) :
    RhGap.e44RecoveredGamma
      (RhGap.trueZeroTangentContact rho k)
      (RhGap.trueZeroTangentStageRight rho k m) m
      = (rho : ℂ).im := by
  exact RhGap.e44RecoveredGamma_tangentStage (ne_of_gt hgamma) hm k

/-- OFF is visible in the true contact geometry itself: the seed and its genuine same-height
mirror cannot have the same tangent contact at the same contact index. -/
theorem offLineSplitsTrueMirrorContact
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (hgamma : 0 < (rho : ℂ).im)
    (hoff : (rho : ℂ).re ≠ 1 / 2) (k : ℤ) :
    RhGap.trueZeroTangentContact rho k
      ≠ RhGap.trueZeroTangentContact (RhGap.reflectConjZero rho) k :=
  RhGap.trueOffline_tangentContact_ne_mirror rho hgamma hoff k

/-- Contact-to-prime transport is an exact cocycle identity for the same genuine zero.  This is
NOT a zero-rank/prime-rank placement theorem: `n` remains an explicit independent prime index. -/
theorem trueContactToPrimeIsSameZeroCocycle
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}) (k : ℤ) (n : ℕ) :
    RhGap.transformedZeroScaleCocycle (rho : ℂ)
        (RhGap.trueZeroTangentContact rho k) (RhGap.p n : ℝ)
      = RhGap.towerCharacter (RhGap.p n : ℝ) (rho : ℂ)
          / RhGap.towerCharacter (RhGap.trueZeroTangentContact rho k) (rho : ℂ) :=
  RhGap.trueZero_tangentContact_to_prime_cocycle rho k n

/-! ## 6. One active state carrying all established real objects, and only them -/

/-- Active nonterminal state for the corrected proof spine.

The state intentionally has TWO independent indices:

* `weld.trouble.gapIndex` belongs to the ordered zero history;
* `weld.partnership.block.pStart` belongs to the canonical prime history.

Their distinction is part of the type discipline.  Any future theorem relating them must be a
new proved mathematical statement, never definitional bookkeeping.
-/
structure RealObjectBoundaryState (T : ℝ) where
  zero : {z : ℂ // RhGap.IsNontrivialZetaZero z}
  zero_mem : zero ∈ RhGap.positiveRepresentatives T
  offLine : (zero : ℂ).re ≠ 1 / 2
  quartet : RhGap.TrueZeroQuartet
  quartet_seed : quartet.seed = zero
  weld : RhGap.LocalizedMirrorPairPrimeWeldCase T
  weld_zero : weld.zero = zero
  contactIndex : ℤ
  stage : ℕ
  stage_pos : 1 ≤ stage

/-- Every positive genuine OFF member gives a corrected real-object state with no terminal
premise.  We choose contact index `0` and stage `1` only as harmless coordinates; no zero-prime
rank law is introduced. -/
theorem realObjectBoundaryStateExists
    (T : ℝ) (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (hmem : rho ∈ RhGap.positiveRepresentatives T)
    (hoff : (rho : ℂ).re ≠ 1 / 2) :
    Nonempty (RealObjectBoundaryState T) := by
  obtain ⟨W, hW⟩ := genuineLocalizedWeldExists T rho hmem hoff
  let Q : RhGap.TrueZeroQuartet := trueQuartetOfOffLine rho hoff
  exact ⟨{
    zero := rho
    zero_mem := hmem
    offLine := hoff
    quartet := Q
    quartet_seed := rfl
    weld := W
    weld_zero := hW
    contactIndex := 0
    stage := 1
    stage_pos := by norm_num
  }⟩

namespace RealObjectBoundaryState

/-- The state really contains two distinct same-height genuine nontrivial zeros. -/
theorem hasDistinctSameHeightZeros {T : ℝ} (S : RealObjectBoundaryState T) :
    S.zero ≠ RhGap.reflectConjZero S.zero
      ∧ (RhGap.reflectConjZero S.zero : ℂ).im = (S.zero : ℂ).im := by
  have h := offLineSuppliesDistinctSameHeightPair S.zero S.offLine
  exact ⟨h.2.1, h.2.2.1⟩

/-- The state simultaneously contains the zero-side zero gap and a positive canonical prime gap.
They are deliberately stated with their own indices.  This is stronger and more faithful than
pretending that one isolated zero is itself a prime gap. -/
theorem hasZeroGapAndPositivePrimeGap {T : ℝ} (S : RealObjectBoundaryState T) :
    RhGap.orderedInternalGapWithNext T S.weld.trouble.gapIndex = some 0
      ∧ 0 < RhGap.gnat S.weld.partnership.block.pStart := by
  exact ⟨S.weld.trouble.orderedGap_eq_zero,
    RhGap.gnat_pos S.weld.partnership.block.pStart⟩

/-- The same state exposes the exact reflection defect already proved on the selected prime
column while preserving all immutable prime labels. -/
theorem hasImmutablePrimeLabelsAndDifferentPairEntries
    {T : ℝ} (S : RealObjectBoundaryState T) :
    S.weld.junction.leftCell ≠ S.weld.junction.rightCell ∧
      RhGap.crosswalkPrimeGap S.weld.junction.primeIndex S.weld.junction.leftCell
        = RhGap.crosswalkPrimeGap S.weld.junction.primeIndex S.weld.junction.rightCell ∧
      RhGap.crosswalkTransition S.weld.junction.primeIndex S.weld.junction.leftCell
        = RhGap.crosswalkTransition S.weld.junction.primeIndex S.weld.junction.rightCell ∧
      RhGap.crosswalkPatternBlock S.weld.junction.primeIndex S.weld.junction.leftCell
        = RhGap.crosswalkPatternBlock S.weld.junction.primeIndex S.weld.junction.rightCell ∧
      RhGap.crosswalkGrammarWeight S.weld.junction.primeIndex S.weld.junction.leftCell
        = RhGap.crosswalkGrammarWeight S.weld.junction.primeIndex S.weld.junction.rightCell ∧
      ((∃! c, c ∈ ({0, 2, 4} : Finset ℕ) ∧
          RhGap.crosswalkPrimeGap S.weld.junction.primeIndex S.weld.junction.leftCell % 6 = c) ↔
        (∃! c, c ∈ ({0, 2, 4} : Finset ℕ) ∧
          RhGap.crosswalkPrimeGap S.weld.junction.primeIndex S.weld.junction.rightCell % 6 = c)) ∧
      RhGap.crosswalkRefinementEntry S.weld.junction.primeIndex S.weld.junction.leftCell
        ≠ RhGap.crosswalkRefinementEntry S.weld.junction.primeIndex S.weld.junction.rightCell :=
  weldedCaseSamePrimeLabelsDifferentPairEntries S.weld

/-- Its chosen contact cell is genuinely generated by the same true zero and obeys the corrected
multi-stage tangent law. -/
theorem contactCellIsSameZeroE44 {T : ℝ} (S : RealObjectBoundaryState T) :
    RhGap.E44TangentEliminatedLaw
      (RhGap.trueZeroTangentContact S.zero S.contactIndex)
      (RhGap.trueZeroTangentStageRight S.zero S.contactIndex S.stage)
      S.stage (S.zero : ℂ).re := by
  have hgamma : 0 < (S.zero : ℂ).im := by
    exact (Finset.mem_filter.mp S.zero_mem).2
  exact trueZeroContactCellSatisfiesCorrectedE44
    S.zero hgamma S.stage_pos S.contactIndex

end RealObjectBoundaryState

/-! ## 7. Terminal-strength lock is explicitly quarantined -/

/-- The old proposed final lock is not an intermediate theorem: it has exactly RH strength.
Keeping this theorem in the active file prevents future rewrites from silently rebranding that
lock as a weaker semantic consequence. -/
theorem finalSemanticLockIsTerminalStrength :
    FINAL_SEMANTIC_LOCK ↔ RiemannHypothesis :=
  FINAL_SEMANTIC_LOCK_iff_riemannHypothesis

end RhGap.ScientificRebuild20260828

#print axioms RhGap.ScientificRebuild20260828.trivialZeroFoundation
#print axioms RhGap.ScientificRebuild20260828.offLineSuppliesDistinctSameHeightPair
#print axioms RhGap.ScientificRebuild20260828.offLineForcesOrderedZeroGap
#print axioms RhGap.ScientificRebuild20260828.genuineLocalizedWeldExists
#print axioms RhGap.ScientificRebuild20260828.weldedCaseHasZeroGapAndPairPrimeDefect
#print axioms RhGap.ScientificRebuild20260828.trueZeroContactCellSatisfiesCorrectedE44
#print axioms RhGap.ScientificRebuild20260828.realObjectBoundaryStateExists
#print axioms RhGap.ScientificRebuild20260828.RealObjectBoundaryState.hasZeroGapAndPositivePrimeGap
#print axioms RhGap.ScientificRebuild20260828.finalSemanticLockIsTerminalStrength
