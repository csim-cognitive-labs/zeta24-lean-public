/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/

import RhGapCriterion.ScientificRebuild20260829.MirrorGapEventConstruction
import RhGapCriterion.ZeroPrimeGrammarCapture
import RhGapCriterion.ScientificRebuild20260828.VonMangoldtRigidGrammar
import RhGapCriterion.SemanticTransportClosure20260821.FinalConditionalFirstReturnClosure

/-!
# Actual fibered zero/prime grammar — canonical-object rewrite

The semantic master is authoritative.

This file deliberately distinguishes THREE objects and never substitutes one for another:

* `GZ(T)`: the REAL internal grammar of the genuine zero constellation, implemented by the
  existing `ZeroConstellationGrammarBlock` and containing genuine members, heights,
  multiplicities, symmetries, internal height gaps, transitions, patterns, families and order;
* `EncZ(n,k)`: the prime-grammar block reconstructed from the canonical zero SOURCE through the
  explicit-formula / von-Mangoldt channel (`encodeZeroGrammar`);
* `M(n,k)`: the canonical prime grammar (`completeGrammarBlockOf piCount p gnat`).

The repository already proves `EncZ = M`.  This file never renames `EncZ` into the raw internal
zero grammar `GZ`.

The fiber is an IDENTITY/PROVENANCE object.  It does not assert equality between a real ordinate
difference and a natural prime difference.  The semantic content carried across the same grammar
entry is instead the domain-independent predicate "this gap entry is null".
-/

open Complex Finset

noncomputable section

namespace RhGap.ScientificRebuild20260829

/-- The actual zero grammar is not a new structure.  It is the complete canonical zero grammar
on the full positive constellation at cutoff `T`. -/
abbrev ActualZeroGrammar := RhGap.ZeroConstellationGrammarBlock

noncomputable def actualZeroGrammar (T : ℝ) : ActualZeroGrammar :=
  RhGap.zeroConstellationGrammarBlockOf RhGap.canonicalZetaZeroSource T 0
    (RhGap.orderedPositiveRepresentatives T).length

/-- The gap field of the actual zero grammar is literally the already-established real
`constellationGaps` object.  This is the formal non-confusion certificate for `GZ`. -/
theorem actualZeroGrammar_gaps_eq_constellationGaps (T : ℝ) :
    (actualZeroGrammar T).gaps = RhGap.constellationGaps T := by
  simpa [actualZeroGrammar, RhGap.zeroConstellationGrammarBlockOf] using
    RhGap.zeroConstellationWindowGaps_canonical_full T
      (RhGap.orderedPositiveRepresentatives T).length (le_refl _)

/-- The full actual zero grammar carries the canonical ordered genuine members. -/
theorem actualZeroGrammar_members_eq_ordered (T : ℝ) :
    (actualZeroGrammar T).members =
      (RhGap.orderedPositiveRepresentatives T).map (fun z => (z : ℂ)) := by
  simp [actualZeroGrammar, RhGap.zeroConstellationGrammarBlockOf,
    RhGap.zeroConstellationWindow, RhGap.zeroOrderedMembers_canonical]

namespace FiberedMirrorGapEntry

variable {T : ℝ} {rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}}

/-- Actual zero-side readout of the exact mirror-produced relation. -/
def actualZeroGapReadout (E : FiberedMirrorGapEntry T rho) : Option ℝ :=
  RhGap.orderedInternalGapWithNext T E.zeroGapIndex

/-- The mirror relation is a null entry of the REAL zero grammar. -/
theorem actualZeroGapReadout_eq_zero (E : FiberedMirrorGapEntry T rho) :
    E.actualZeroGapReadout = some 0 := by
  simpa [actualZeroGapReadout] using E.zeroGap

/-- The mirror-produced relation is not merely an `Option` readout: its index is in range in the
existing canonical `GZ`, and the corresponding entry of `GZ.gaps` is exactly zero.  This closes
the zero-side provenance chain without mentioning a prime object or a prime-history index. -/
theorem mirrorZeroGap_is_entry_of_actualZeroGrammar (E : FiberedMirrorGapEntry T rho) :
    ∃ hi : E.zeroGapIndex < (actualZeroGrammar T).gaps.length,
      (actualZeroGrammar T).gaps[E.zeroGapIndex]'hi = 0 := by
  have hnext : E.zeroGapIndex + 1 <
      (RhGap.orderedPositiveRepresentatives T).length := by
    have hgap := E.zeroGap
    unfold RhGap.orderedInternalGapWithNext at hgap
    split at hgap
    next _ =>
      split at hgap
      next hnext => exact hnext
      next _ => simp at hgap
    next _ => simp at hgap
  have hiConst : E.zeroGapIndex < (RhGap.constellationGaps T).length := by
    rw [RhGap.constellationGaps_length_eq]
    omega
  have hread :=
    RhGap.constellationGaps_getElem_eq_orderedInternalGapWithNext
      T E.zeroGapIndex hiConst
  have hvalue : (RhGap.constellationGaps T)[E.zeroGapIndex]'hiConst = 0 := by
    rw [E.zeroGap] at hread
    exact Option.some.inj hread.symm
  rw [actualZeroGrammar_gaps_eq_constellationGaps]
  exact ⟨hiConst, hvalue⟩

/-- Canonical prime-side readout attached to the exact same-event prime cell. -/
def canonicalPrimeGapReadout (E : FiberedMirrorGapEntry T rho) : ℕ :=
  RhGap.gnat E.primeGapIndex

/-- Canonical consecutive-prime gaps are strictly positive. -/
theorem canonicalPrimeGapReadout_pos (E : FiberedMirrorGapEntry T rho) :
    0 < E.canonicalPrimeGapReadout := by
  simpa [canonicalPrimeGapReadout] using E.canonicalPrimeGapPositive

/-- Domain-independent semantic predicate on the zero representation of the entry. -/
def ZeroEntryIsNull (E : FiberedMirrorGapEntry T rho) : Prop :=
  E.actualZeroGapReadout = some 0

/-- Domain-independent semantic predicate on the prime representation of the entry. -/
def PrimeEntryIsNull (E : FiberedMirrorGapEntry T rho) : Prop :=
  E.canonicalPrimeGapReadout = 0

/-- OFF forces nullity of the exact mirror-produced zero entry. -/
theorem zeroEntryIsNull (E : FiberedMirrorGapEntry T rho) : E.ZeroEntryIsNull := by
  exact E.actualZeroGapReadout_eq_zero

/-- The exact same-event canonical prime entry is not null. -/
theorem primeEntryIsNotNull (E : FiberedMirrorGapEntry T rho) : ¬ E.PrimeEntryIsNull := by
  intro h
  exact (Nat.ne_of_gt E.canonicalPrimeGapReadout_pos) h

/--
Typed identity of ONE relational grammar entry.

The two indices remain indices in their own histories.  No equality of ranks is asserted.  Their
common identity is the already-constructed same member / mirror / event fiber carried by `E`.
-/
structure RelationalGapEntry (E : FiberedMirrorGapEntry T rho) where
  zeroIndex : ℕ
  primeIndex : ℕ
  zeroIndex_eq : zeroIndex = E.zeroGapIndex
  primeIndex_eq : primeIndex = E.primeGapIndex

/-- Canonical relational identity carried by the established same-event fiber. -/
def relationalGapEntry (E : FiberedMirrorGapEntry T rho) : E.RelationalGapEntry where
  zeroIndex := E.zeroGapIndex
  primeIndex := E.primeGapIndex
  zeroIndex_eq := rfl
  primeIndex_eq := rfl

/--
Correct semantic S14--S15 interface.

A fiber preserves the SAME GRAMMAR ENTRY and therefore its grammar-level null/non-null property.
It does NOT identify the raw numerical units of the two representations.  In particular this is
not the false modelling equation

`real ordinate difference = natural prime difference`.
-/
def FiberedGapNullityFidelity (E : FiberedMirrorGapEntry T rho) : Prop :=
  E.ZeroEntryIsNull ↔ E.PrimeEntryIsNull

/-- Nullity fidelity on an OFF mirror entry contradicts canonical prime progression. -/
theorem false_of_fiberedGapNullityFidelity
    (E : FiberedMirrorGapEntry T rho)
    (hfid : E.FiberedGapNullityFidelity) : False := by
  exact E.primeEntryIsNotNull (hfid.mp E.zeroEntryIsNull)

/-- The zero grammar carried by this event is the already-existing canonical zero grammar, not a
prime-derived proxy. -/
theorem actualGrammar_is_existing_zeroGrammar (E : FiberedMirrorGapEntry T rho) :
    (actualZeroGrammar T).gaps = RhGap.constellationGaps T :=
  actualZeroGrammar_gaps_eq_constellationGaps T

/-- The zero side of the exact same-event capture is definitionally the full existing canonical
`GZ` used by the mirror entry.  This preserves the event identity; it does not identify a zero
history rank with a prime-history rank. -/
theorem eventCapture_zeroSide_eq_actualZeroGrammar (E : FiberedMirrorGapEntry T rho) :
    E.event.partnership.capture.zeroSide = actualZeroGrammar T := by
  rfl

/-- The prime side of that same capture is exactly `EncZ` on the event block. -/
theorem eventCapture_primeSide_eq_encodedZeroGrammar (E : FiberedMirrorGapEntry T rho) :
    E.event.partnership.capture.primeSide =
      RhGap.encodeZeroGrammar RhGap.canonicalZetaZeroSource
        E.event.block.pStart E.event.block.pLen := by
  rfl

/-- The encoded zero source reconstructs the canonical prime grammar on every block.  This is the
actual repository theorem `EncZ = M`; it is intentionally kept distinct from the raw `GZ` object. -/
theorem encodedZeroSource_eq_canonicalPrimeGrammar
    (E : FiberedMirrorGapEntry T rho) (n k : ℕ) :
    RhGap.encodeZeroGrammar RhGap.canonicalZetaZeroSource n k
      = RhGap.completeGrammarBlockOf RhGap.piCount RhGap.p RhGap.gnat n k :=
  RhGap.encodeZeroGrammar_canonical_eq_prime_grammar n k

end FiberedMirrorGapEntry

/--
Universal semantic fiber law, stated on ENTRY IDENTITY/NULLITY rather than cross-domain numerical
value equality.  Construction of this law is the formal representation task for the already-frozen
semantic `M^Z=M` entry transport.
-/
def FiberedMZEqM : Prop :=
  ∀ (T : ℝ) (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (hmem : rho ∈ RhGap.positiveRepresentatives T)
    (hoff : (rho : ℂ).re ≠ 1 / 2),
    ∃ E : FiberedMirrorGapEntry T rho, E.FiberedGapNullityFidelity

/-- Any true positive OFF member contradicts the fibered same-entry grammar law. -/
theorem false_of_positive_offline_of_fiberedMZEqM
    (H : FiberedMZEqM)
    {T : ℝ} (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (hmem : rho ∈ RhGap.positiveRepresentatives T)
    (hoff : (rho : ℂ).re ≠ 1 / 2) : False := by
  obtain ⟨E, hfid⟩ := H T rho hmem hoff
  exact E.false_of_fiberedGapNullityFidelity hfid

/-- Every positive representative is critical under the fibered grammar identity. -/
theorem positiveRepresentative_beta_eq_half_of_fiberedMZEqM
    (H : FiberedMZEqM)
    {T : ℝ} (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (hmem : rho ∈ RhGap.positiveRepresentatives T) :
    (rho : ℂ).re = 1 / 2 := by
  by_contra hoff
  exact false_of_positive_offline_of_fiberedMZEqM H rho hmem hoff

/-- Canonical RH consequence of the semantic master's literal fibered grammar law. -/
theorem riemannHypothesis_of_fiberedMZEqM
    (H : FiberedMZEqM) : RiemannHypothesis := by
  intro rho hzero hstrip hneOne
  let z : {z : ℂ // RhGap.IsNontrivialZetaZero z} :=
    ⟨rho, ⟨hzero, hstrip, hneOne⟩⟩
  by_contra hoff
  obtain ⟨T, ⟨X⟩⟩ :=
    RhGap.SemanticTransportClosure20260821.offLine_zero_gives_fullyAligned_case z hoff
  have hmem : X.zero ∈ RhGap.positiveRepresentatives T :=
    X.base.discovery.zero_mem
  have hoffX : (X.zero : ℂ).re ≠ 1 / 2 :=
    X.base.discovery.offLine
  exact false_of_positive_offline_of_fiberedMZEqM H X.zero hmem hoffX

#print axioms RhGap.ScientificRebuild20260829.actualZeroGrammar_gaps_eq_constellationGaps
#print axioms RhGap.ScientificRebuild20260829.FiberedMirrorGapEntry.actualZeroGapReadout_eq_zero
#print axioms RhGap.ScientificRebuild20260829.FiberedMirrorGapEntry.mirrorZeroGap_is_entry_of_actualZeroGrammar
#print axioms RhGap.ScientificRebuild20260829.FiberedMirrorGapEntry.canonicalPrimeGapReadout_pos
#print axioms RhGap.ScientificRebuild20260829.FiberedMirrorGapEntry.eventCapture_zeroSide_eq_actualZeroGrammar
#print axioms RhGap.ScientificRebuild20260829.FiberedMirrorGapEntry.eventCapture_primeSide_eq_encodedZeroGrammar
#print axioms RhGap.ScientificRebuild20260829.FiberedMirrorGapEntry.false_of_fiberedGapNullityFidelity
#print axioms RhGap.ScientificRebuild20260829.riemannHypothesis_of_fiberedMZEqM

end RhGap.ScientificRebuild20260829
