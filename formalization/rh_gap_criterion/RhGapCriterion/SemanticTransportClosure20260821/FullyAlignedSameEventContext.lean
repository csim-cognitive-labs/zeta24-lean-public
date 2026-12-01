/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.SemanticTransportClosure20260821.ExhaustiveSameObjectOfflineContext
import RhGapCriterion.Round27KMixedRowColumnCurl
import RhGapCriterion.ZeroPrimeGrammarCapture

/-!
# Fully aligned same-event semantic context

This module is a semantic-alignment repair.  The semantic strategy is the reference; the Lean
object below is deliberately constructed from that strategy rather than from a convenient
terminal Lean socket.

The previous H14 layer already put the strongest discovered rigidities on the same true zero,
but three provenance losses remained:

1. the selected change-family defect was not synchronized with the AV cofinite defect tail;
2. the grammatical return was not chosen as the FIRST real return after that synchronized
   defect, so the opposite terminal change edge was not exposed as a second defect;
3. the localized partnership used a zero capture of length `0`, and the right-half witness
   forgot whether it was the member or its functional mirror.

The present layer repairs all three without adding a scientific premise.

Semantic construction:

* choose a threshold beyond which EVERY prime edge has the AV reflected-row defect;
* choose a genuine `2/4` change edge `start` beyond that threshold;
* choose `finish` as the FIRST later prime rank with the same primitive residue as `start`;
* minimality forces every interior prime state to be the opposite state;
* therefore the first and last edges are opposite changes (`tau15/tau51` in one order), and
  BOTH lie in the AV defect tail;
* H3 reads both defects losslessly on the same real ordered mirror pair;
* H11 remains available on every offset of the same ordered pair;
* Perron/carrier and the radial operator are attached to the same `[start,finish)` block;
* the localized partnership uses the FULL canonical zero window, not an empty capture;
* the right-half representative is stored together with the proof that it is exactly `rho` or
  `reflectConjZero rho`.

No naturality, oriented-entry equality, criticality, boundary vanishing, RH, normality or
unitarity is a field or theorem premise of this file.
-/

open Complex Finset BigOperators

noncomputable section

namespace RhGap.SemanticTransportClosure20260821

/-! ## A. Exact elementary transition facts -/

/-- A `2/4` gap family is exactly a change of primitive mod-six prime state. -/
theorem prime_residue_ne_of_change_family
    (n : ℕ) (hn : 2 ≤ n)
    (hfam : RhGap.gnat n % 6 = 2 ∨ RhGap.gnat n % 6 = 4) :
    RhGap.p (n + 1) % 6 ≠ RhGap.p n % 6 := by
  obtain ⟨_h0, h2, h4⟩ := RhGap.class_projection_complete hn
  rcases hfam with hfam | hfam
  · have hstates := h2.mp hfam
    omega
  · have hstates := h4.mp hfam
    omega

/-- Beyond every rank `N ≥ 2`, a genuine change-family edge exists.  This is the exact
cofinality statement already used by AU, exposed here because the SAME edge will also be put
inside the AV defect tail. -/
theorem exists_change_family_at_or_after
    (N : ℕ) (hN : 2 ≤ N) :
    ∃ n : ℕ, N ≤ n ∧ (RhGap.gnat n % 6 = 2 ∨ RhGap.gnat n % 6 = 4) := by
  obtain ⟨n, hn, hne0⟩ := RhGap.exists_gap_class_ne_zero_ge N
  have hn2 : 2 ≤ n := le_trans hN hn
  rcases RhGap.gap_mod6_exhaustive (le_trans (by norm_num : 1 ≤ 2) hn2) with h0 | h2 | h4
  · exact False.elim (hne0 h0)
  · exact ⟨n, hn, Or.inl h2⟩
  · exact ⟨n, hn, Or.inr h4⟩

/-- A later return to the same primitive residue exists from every genuine prime state. -/
theorem exists_later_same_residue
    (n : ℕ) (hn : 2 ≤ n) :
    ∃ m : ℕ, n < m ∧ RhGap.p m % 6 = RhGap.p n % 6 := by
  obtain ⟨m, hm, hres⟩ := exists_later_same_prime_residue n hn
  exact ⟨m, lt_trans (Nat.lt_succ_self n) hm, hres⟩

/-! ## B. One synchronized AV/change event and its FIRST return -/

/-- The fully synchronized event.  `base` carries ALL previously assembled H14 rigidities;
the remaining fields only synchronize their event/block provenance. -/
structure FullyAlignedSameEventContext (T : ℝ) where
  base : ExhaustiveSameObjectOfflineContext T

  /-- AV threshold: every prime edge at or after it is strictly defective. -/
  defectThreshold : ℕ
  defectThreshold_ge_two : 2 ≤ defectThreshold
  defectTailStrict : ∀ n : ℕ, defectThreshold ≤ n →
    ‖RhGap.reflectedResidueDifference base.discovery.zero (RhGap.p n : ℝ)‖
      < ‖RhGap.reflectedResidueDifference base.discovery.zero (RhGap.p (n + 1) : ℝ)‖

  /-- The selected first change lies INSIDE that tail. -/
  start : ℕ
  start_ge_threshold : defectThreshold ≤ start
  startChangeFamily : RhGap.gnat start % 6 = 2 ∨ RhGap.gnat start % 6 = 4

  /-- `finish` is the FIRST later return to the same primitive prime state. -/
  finish : ℕ
  start_lt_finish : start < finish
  endpointPrimeResidue : RhGap.p finish % 6 = RhGap.p start % 6
  firstReturnMinimal : ∀ j : ℕ, start < j → j < finish →
    RhGap.p j % 6 ≠ RhGap.p start % 6

namespace FullyAlignedSameEventContext

variable {T : ℝ} (X : FullyAlignedSameEventContext T)

abbrev zero : {z : ℂ // RhGap.IsNontrivialZetaZero z} := X.base.discovery.zero
abbrev mirror : {z : ℂ // RhGap.IsNontrivialZetaZero z} := RhGap.reflectConjZero X.zero

/-- Every prior H14/discovery rigidity remains available unchanged. -/
def preserves_complete_H14 : ExhaustiveSameObjectOfflineContext T := X.base

/-- The synchronized start is a genuine prime rank `≥ 2`. -/
theorem start_ge_two : 2 ≤ X.start :=
  le_trans X.defectThreshold_ge_two X.start_ge_threshold

/-- AV makes the synchronized first edge row-sensitive. -/
theorem startRowDefect :
    RhGap.RowContributionDefect X.zero X.mirror X.start 0 := by
  exact RhGap.rowContributionDefect_of_reflectedDifference_norm_lt X.zero X.start
    (X.defectTailStrict X.start X.start_ge_threshold)

/-- The genuine change family has nonzero grammatical weight. -/
theorem startGrammarWeight_ne_zero : RhGap.grammarWeight X.start 0 ≠ 0 :=
  RhGap.grammarWeight_ne_zero_of_change_family X.start X.start_ge_two X.startChangeFamily

/-- Hence the same synchronized event is visible in the grammar-weighted row channel. -/
theorem startGrammarVoiceDefect :
    RhGap.grammarVoiceStep X.zero X.start 0
      ≠ RhGap.grammarVoiceStep X.mirror X.start 0 := by
  exact (RhGap.rowContributionDefect_grammarVoiceStep_iff_of_weight_ne_zero
    X.zero X.mirror X.start 0 X.startGrammarWeight_ne_zero).2 X.startRowDefect

/-- Because the first edge is a change, the FIRST return cannot occur immediately at
`start+1`; the aligned return has at least two edges. -/
theorem two_edges : X.start + 1 < X.finish := by
  have hnextne := prime_residue_ne_of_change_family X.start X.start_ge_two X.startChangeFamily
  have hlt := X.start_lt_finish
  by_contra hnot
  have heq : X.finish = X.start + 1 := by omega
  have hend := X.endpointPrimeResidue
  rw [heq] at hend
  exact hnextne hend

/-- Last prime-edge index of the first return. -/
def last : ℕ := X.finish - 1

/-- The last edge still lies after the synchronized start and inside the AV tail. -/
theorem start_lt_last : X.start < X.last := by
  have htwo := X.two_edges
  unfold last
  omega

theorem last_lt_finish : X.last < X.finish := by
  have hlt := X.start_lt_finish
  unfold last
  omega

theorem last_ge_threshold : X.defectThreshold ≤ X.last :=
  le_trans X.start_ge_threshold X.start_lt_last.le

theorem last_ge_two : 2 ≤ X.last :=
  le_trans X.start_ge_two X.start_lt_last.le

/-- Minimality of the return says the state just before `finish` is still the opposite state. -/
theorem lastPrimeResidue_ne_start :
    RhGap.p X.last % 6 ≠ RhGap.p X.start % 6 :=
  X.firstReturnMinimal X.last X.start_lt_last X.last_lt_finish

/-- Since `finish` has returned to the start state, the final edge is necessarily a genuine
change edge. -/
theorem lastPrimeResidue_ne_finish :
    RhGap.p X.last % 6 ≠ RhGap.p X.finish % 6 := by
  intro h
  apply X.lastPrimeResidue_ne_start
  calc
    RhGap.p X.last % 6 = RhGap.p X.finish % 6 := h
    _ = RhGap.p X.start % 6 := X.endpointPrimeResidue

/-- The last edge of the FIRST return is therefore the opposite `2/4` change family. -/
theorem lastChangeFamily :
    RhGap.gnat X.last % 6 = 2 ∨ RhGap.gnat X.last % 6 = 4 := by
  have hlast_succ : X.last + 1 = X.finish := by
    have hlt := X.start_lt_finish
    unfold last
    omega
  have hs := RhGap.prime_mod6_state X.last_ge_two
  have hf2 : 2 ≤ X.finish := le_trans X.last_ge_two X.last_lt_finish.le
  have ht := RhGap.prime_mod6_state hf2
  obtain ⟨_h0, h2, h4⟩ := RhGap.class_projection_complete X.last_ge_two
  rcases hs with hs1 | hs5 <;> rcases ht with ht1 | ht5
  · exfalso; apply X.lastPrimeResidue_ne_finish; omega
  · exact Or.inr (h4.mpr ⟨hs1, by simpa only [hlast_succ] using ht5⟩)
  · exact Or.inl (h2.mpr ⟨hs5, by simpa only [hlast_succ] using ht1⟩)
  · exfalso; apply X.lastPrimeResidue_ne_finish; omega

/-- The last opposite change is ALSO defective because it lies in the same AV tail. -/
theorem lastRowDefect :
    RhGap.RowContributionDefect X.zero X.mirror X.last 0 := by
  exact RhGap.rowContributionDefect_of_reflectedDifference_norm_lt X.zero X.last
    (X.defectTailStrict X.last X.last_ge_threshold)

/-- And its grammatical weight is nonzero. -/
theorem lastGrammarWeight_ne_zero : RhGap.grammarWeight X.last 0 ≠ 0 :=
  RhGap.grammarWeight_ne_zero_of_change_family X.last X.last_ge_two X.lastChangeFamily

/-- The opposite terminal change remains source-sensitive in the weighted grammar channel. -/
theorem lastGrammarVoiceDefect :
    RhGap.grammarVoiceStep X.zero X.last 0
      ≠ RhGap.grammarVoiceStep X.mirror X.last 0 := by
  exact (RhGap.rowContributionDefect_grammarVoiceStep_iff_of_weight_ne_zero
    X.zero X.mirror X.last 0 X.lastGrammarWeight_ne_zero).2 X.lastRowDefect

/-! ## C. The FIRST-return block and its two endpoint defects -/

/-- The selected block is exactly `[start,finish)`. -/
def block : RhGap.SelectedPrimeBlock where
  pStart := X.start
  pLen := X.finish - X.start
  start_ge_two := X.start_ge_two
  len_pos := Nat.sub_pos_of_lt X.start_lt_finish

@[simp] theorem block_start : X.block.pStart = X.start := rfl

@[simp] theorem block_end : X.block.pEnd = X.finish := by
  unfold block RhGap.SelectedPrimeBlock.pEnd
  exact Nat.add_sub_of_le X.start_lt_finish.le

/-- Exact grammatical return on the first-return block. -/
theorem grammaticalReturn :
    (∏ n ∈ Finset.Ico X.block.pStart X.block.pEnd, (1 - 2 * RhGap.cross n)) = 1 := by
  rw [X.block_start, X.block_end]
  have hsigma : RhGap.sigma X.start = RhGap.sigma X.finish :=
    sigma_eq_of_prime_residue_eq X.endpointPrimeResidue.symm
  exact RhGap.prod_one_sub_two_cross_of_return X.start_ge_two X.start_lt_finish.le hsigma

/-- Both true mirror-pair defects are present on the two opposite change edges of ONE return. -/
theorem endpointRowDefects :
    RhGap.RowContributionDefect X.zero X.mirror X.start 0
      ∧ RhGap.RowContributionDefect X.zero X.mirror X.last 0 :=
  ⟨X.startRowDefect, X.lastRowDefect⟩

/-- H3 reads the first endpoint defect losslessly in the actual ordered zero list. -/
theorem firstPrefixDefect :
    RhGap.constellationOrderedRowPrefixStep T X.start 0 X.base.ordered.zeroIndex
      ≠ RhGap.constellationOrderedRowPrefixStep T X.start 0 X.base.ordered.mirrorIndex :=
  X.base.ordered.prefixSteps_separate_of_defect X.start 0 X.startRowDefect

/-- H3 reads the opposite endpoint defect losslessly in the SAME ordered pair. -/
theorem lastPrefixDefect :
    RhGap.constellationOrderedRowPrefixStep T X.last 0 X.base.ordered.zeroIndex
      ≠ RhGap.constellationOrderedRowPrefixStep T X.last 0 X.base.ordered.mirrorIndex :=
  X.base.ordered.prefixSteps_separate_of_defect X.last 0 X.lastRowDefect

/-- H11 is retained without an artificial zero-curl assumption, for EVERY offset read on the
same ordered mirror pair. -/
theorem mixedCurlReadout (n k : ℕ) :
    RhGap.mixedRowColumnCurl X.zero X.mirror n k
      = RhGap.constellationOrderedRowPrefixStep T n k X.base.ordered.zeroIndex
        + RhGap.constellationOrderedRowPrefixStep T n (k + 1) X.base.ordered.mirrorIndex
        - RhGap.constellationOrderedRowPrefixStep T n (k + 1) X.base.ordered.zeroIndex
        - RhGap.constellationOrderedRowPrefixStep T n k X.base.ordered.mirrorIndex :=
  X.base.ordered.mixedCurl_eq_prefixStep_curl n k

/-- Perron -> carrier on the aligned first-return block, direct member. -/
theorem directPerronCarrierWeld :
    RhGap.centeredPerronResidueSignature X.zero (RhGap.p X.block.pStart : ℝ)
        / RhGap.centeredPerronResidueSignature X.zero (RhGap.p X.block.pEnd : ℝ)
      = (RhGap.canonicalCarrier X.zero).toBlockHolonomy X.block.pStart X.block.pEnd :=
  RhGap.centeredPerronResidueSignature_ratio_eq_carrier_holonomy X.zero X.block.start_lt_end.le

/-- Perron -> carrier on the SAME block, reflected member. -/
theorem reflectedPerronCarrierWeld :
    RhGap.centeredPerronResidueSignature X.mirror (RhGap.p X.block.pStart : ℝ)
        / RhGap.centeredPerronResidueSignature X.mirror (RhGap.p X.block.pEnd : ℝ)
      = (RhGap.canonicalCarrier X.mirror).toBlockHolonomy X.block.pStart X.block.pEnd :=
  RhGap.centeredPerronResidueSignature_ratio_eq_carrier_holonomy X.mirror X.block.start_lt_end.le

/-- The same block carries exactly the radial lift of the same true zero. -/
theorem blockOperator_radial :
    RhGap.BlockCrossOperator X.block (X.zero : ℂ)
      = RhGap.blockRadialCrossOperator X.block ((X.zero : ℂ).re - 1 / 2) :=
  RhGap.blockCrossOperator_eq_radial X.block (X.zero : ℂ)

/-- The grammatical return remains distinct from spectral norm return off line. -/
theorem liftedMemberDoesNotReturn :
    ‖RhGap.trueZeroCarrier X.zero X.finish‖ ≠ ‖RhGap.trueZeroCarrier X.zero X.start‖ := by
  have hsigma : RhGap.sigma X.start = RhGap.sigma X.finish :=
    sigma_eq_of_prime_residue_eq X.endpointPrimeResidue.symm
  exact RhGap.grammatical_return_is_not_transport_return
    X.start_lt_finish hsigma X.base.discovery.offLine

/-! ## D. Full nonempty zero capture on the SAME partnership -/

/-- Full canonical zero-window length. -/
def fullZeroWindowLength : ℕ := (RhGap.orderedPositiveRepresentatives T).length

/-- Unlike old H14's `(0,0)` capture, this partnership carries the complete canonical ordered
positive-zero window at the SAME cutoff `T` and the SAME first-return prime block. -/
def partnership : RhGap.CanonicalLocalizedZeroPrimePartnership T :=
  RhGap.canonicalLocalizedPartnershipAtCutoff T X.zero
    (RhGap.positiveRepresentative_height_lt X.base.discovery.zero_mem)
    X.block 0 (fullZeroWindowLength (T := T))

@[simp] theorem partnership_zero : X.partnership.zero = X.zero := rfl
@[simp] theorem partnership_block : X.partnership.block = X.block := rfl
@[simp] theorem partnership_zeroStart : X.partnership.capture.zeroStart = 0 := rfl
@[simp] theorem partnership_zeroLength :
    X.partnership.capture.zeroLength = fullZeroWindowLength (T := T) := rfl

/-- The capture window is literally the full canonical ordered zero list, not an empty list. -/
theorem capture_zero_members_full :
    X.partnership.capture.zeroSide.members
      = RhGap.zeroOrderedMembers RhGap.canonicalZetaZeroSource T := by
  rw [X.partnership.capture.zeroSide_members]
  simp [partnership, RhGap.canonicalLocalizedPartnershipAtCutoff,
    RhGap.canonicalDecoupledCapture, fullZeroWindowLength, RhGap.zeroConstellationWindow,
    RhGap.zeroOrderedMembers_canonical]

/-- The direct true member is actually present in the zero capture used by this partnership. -/
theorem zero_mem_capture : (X.zero : ℂ) ∈ X.partnership.capture.zeroSide.members := by
  rw [X.capture_zero_members_full, RhGap.mem_zeroOrderedMembers_canonical]
  have hmem := X.base.discovery.zero_mem
  unfold RhGap.positiveRepresentatives at hmem
  rw [Finset.mem_filter] at hmem
  have hT := RhGap.positiveRepresentative_height_lt X.base.discovery.zero_mem
  exact ⟨X.zero.property, hmem.2, lt_of_le_of_lt (le_abs_self _) hT⟩

/-- The functional mirror is present in the SAME zero capture. -/
theorem mirror_mem_capture : (X.mirror : ℂ) ∈ X.partnership.capture.zeroSide.members := by
  rw [X.capture_zero_members_full, RhGap.mem_zeroOrderedMembers_canonical]
  have hmem := X.base.discovery.zero_mem
  unfold RhGap.positiveRepresentatives at hmem
  rw [Finset.mem_filter] at hmem
  have hT := RhGap.positiveRepresentative_height_lt X.base.discovery.zero_mem
  refine ⟨X.mirror.property, ?_, ?_⟩
  · rw [RhGap.reflectConjZero_im]
    exact hmem.2
  · rw [RhGap.reflectConjZero_im]
    exact lt_of_le_of_lt (le_abs_self _) hT

/-- The reconstructed prime side of this same full capture is still exactly canonical `M`. -/
theorem capture_primeSide_eq_M :
    X.partnership.capture.primeSide
      = RhGap.completeGrammarBlockOf RhGap.piCount RhGap.p RhGap.gnat
          X.block.pStart X.block.pLen :=
  X.partnership.capture.primeSide_eq_M X.partnership.source_canonical

/-- And exactly the zero-reconstructed prime grammar `M^Z`. -/
theorem capture_primeSide_eq_MZ :
    X.partnership.capture.primeSide
      = RhGap.completeGrammarBlockOf RhGap.zerosPrimeCount RhGap.zerosPrimePosition
          RhGap.zerosPrimeGap X.block.pStart X.block.pLen :=
  X.partnership.capture.primeSide_eq_MZ X.partnership.source_canonical

/-! ## E. Right-half representative with identity preserved -/

/-- A right-half representative together with the identity that old H14 existentially erased. -/
structure IdentifiedRightHalfRepresentative where
  rep : {z : ℂ // RhGap.IsNontrivialZetaZero z}
  isMemberOrMirror : rep = X.zero ∨ rep = X.mirror
  memRightHalf : (rep : ℂ) ∈ RhGap.rightHalfPositiveZeros T

/-- The SAME off-line pair supplies an identified right-half representative. -/
theorem identifiedRightHalfRepresentative_exists :
    Nonempty X.IdentifiedRightHalfRepresentative := by
  have hmem := X.base.discovery.zero_mem
  unfold RhGap.positiveRepresentatives at hmem
  rw [Finset.mem_filter] at hmem
  have hpos : 0 < (X.zero : ℂ).im := hmem.2
  have hheight := RhGap.positiveRepresentative_height_lt X.base.discovery.zero_mem
  have himT : (X.zero : ℂ).im < T := lt_of_le_of_lt (le_abs_self _) hheight
  have hstrip := RhGap.isNontrivialZetaZero_re_mem_Ioo X.zero.property
  rcases lt_or_gt_of_ne X.base.discovery.offLine with hleft | hright
  · refine ⟨{
      rep := X.mirror
      isMemberOrMirror := Or.inr rfl
      memRightHalf := ?_
    }⟩
    refine ⟨?_, ?_, X.mirror.property.1⟩
    · constructor
      · rw [RhGap.reflectConjZero_re]
        linarith
      · exact (RhGap.isNontrivialZetaZero_re_mem_Ioo X.mirror.property).2
    · rw [RhGap.reflectConjZero_im]
      exact ⟨hpos, himT⟩
  · refine ⟨{
      rep := X.zero
      isMemberOrMirror := Or.inl rfl
      memRightHalf := ?_
    }⟩
    exact ⟨⟨hright, hstrip.2⟩, ⟨hpos, himT⟩, X.zero.property.1⟩

include X in
/-- The global right-half defect remains strictly positive, now with the individual witness
identity available to any subsequent termwise argument. -/
theorem rightHalfWeightedDefect_pos :
    0 < riemannZeta.zeroes_sum (Set.Ioo (1 / 2 : ℝ) 1) (Set.Ioo 0 T)
      (fun rho : ℂ => rho.re - (1 / 2 : ℝ)) :=
  ExhaustiveSameObjectOfflineContext.weightedRightHalfDefect_pos X.base

include X in
/-- Exact right-half rectangle readout is retained. -/
theorem weightedRectangleRealPart_ne_zero (R : RhGap.RightHalfPaddedRectangle T) :
    (RectangleIntegral' RhGap.weightedRightHalfNegLogDeriv
        R.lowerLeft R.upperRight).re ≠ 0 :=
  ExhaustiveSameObjectOfflineContext.weightedRectangleRealPart_ne_zero X.base R

/-- Internal naturality is deliberately NOT manufactured: under the contradiction assumption
it remains false.  This theorem is an anti-circularity certificate, not a semantic rejection. -/
theorem not_internalNaturality :
    ¬ ActualGrammarReversalNaturality X.partnership := by
  intro hnat
  have hcrit : (X.partnership.zero : ℂ).re = 1 / 2 :=
    (actualGrammarReversalNaturality_iff_critical X.partnership).mp hnat
  exact X.base.discovery.offLine (by simpa using hcrit)

end FullyAlignedSameEventContext

/-! ## F. Construction from exactly one positive off-line true zero -/

/-- Every positive true zero under the sole contradiction hypothesis `hoff` generates the
fully aligned context.  No terminal property is supplied. -/
theorem fullyAlignedSameEventContext_exists
    (T : ℝ) (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (hmem : rho ∈ RhGap.positiveRepresentatives T)
    (hoff : (rho : ℂ).re ≠ 1 / 2) :
    Nonempty (FullyAlignedSameEventContext T) := by
  obtain ⟨B⟩ := exhaustiveSameObjectOfflineContext_exists T rho hmem hoff
  obtain ⟨N0, hN0⟩ := B.discovery.reflectedDifferenceEventuallyStrict
  let N := max N0 2
  have hN2 : 2 ≤ N := le_max_right _ _
  have htail : ∀ n : ℕ, N ≤ n →
      ‖RhGap.reflectedResidueDifference B.discovery.zero (RhGap.p n : ℝ)‖
        < ‖RhGap.reflectedResidueDifference B.discovery.zero (RhGap.p (n + 1) : ℝ)‖ := by
    intro n hn
    exact hN0 n (le_trans (le_max_left _ _) hn)
  obtain ⟨n, hnN, hfam⟩ := exists_change_family_at_or_after N hN2
  have hn2 : 2 ≤ n := le_trans hN2 hnN
  let hex : ∃ m : ℕ, n < m ∧ RhGap.p m % 6 = RhGap.p n % 6 :=
    exists_later_same_residue n hn2
  let m : ℕ := Nat.find hex
  have hm : n < m ∧ RhGap.p m % 6 = RhGap.p n % 6 := Nat.find_spec hex
  have hminimal : ∀ j : ℕ, n < j → j < m →
      RhGap.p j % 6 ≠ RhGap.p n % 6 := by
    intro j hnj hjm heq
    have hjprop : n < j ∧ RhGap.p j % 6 = RhGap.p n % 6 := ⟨hnj, heq⟩
    have hmle : m ≤ j := Nat.find_min' hex hjprop
    omega
  exact ⟨{
    base := B
    defectThreshold := N
    defectThreshold_ge_two := hN2
    defectTailStrict := htail
    start := n
    start_ge_threshold := hnN
    startChangeFamily := hfam
    finish := m
    start_lt_finish := hm.1
    endpointPrimeResidue := hm.2
    firstReturnMinimal := hminimal
  }⟩

#print axioms RhGap.SemanticTransportClosure20260821.fullyAlignedSameEventContext_exists
#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.startRowDefect
#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.lastChangeFamily
#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.lastRowDefect
#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.grammaticalReturn
#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.firstPrefixDefect
#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.lastPrefixDefect
#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.capture_zero_members_full
#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.zero_mem_capture
#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.mirror_mem_capture
#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.identifiedRightHalfRepresentative_exists

end RhGap.SemanticTransportClosure20260821
