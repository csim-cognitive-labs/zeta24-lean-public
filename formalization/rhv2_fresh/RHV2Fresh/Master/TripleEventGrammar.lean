/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Master.CanonicalStateProducer
import RHV2Fresh.Master.Dynamics
import RHV2Fresh.Master.EventCorrespondence

/-!
# RHV2 Fresh — the two-edge grammar of three consecutive zeros

The terminal semantic unit is a triple, not one detached passage.  This module
stores the two endpoint-attached passage correspondences over the same
`TThreeConsecutiveZeros`.  The middle member and its canonical prime occur
once by construction, so the incoming and outgoing prime edges cannot be
silently fused, permuted, or rebuilt with another middle member.

This is the faithful carrier and its conditional consequences.  It does not
manufacture either correspondence: producing them from upstream mathematics
remains the open cross-member theorem.
-/

namespace RHV2Fresh

noncomputable section

/-- Simultaneous prime grammar attached to the two passages around the unique
middle member of a genuine consecutive triple. -/
structure TTripleEventGrammar
    (P : TCanonicalStateProducer)
    (hT1 : P.PT1)
    (three : TThreeConsecutiveZeros)
    (hEarlier : 0 < rZeroHeight three.zEarlierZero)
    (hMiddle : 0 < rZeroHeight three.zMiddleZero)
    (hLater : 0 < rZeroHeight three.zLaterZero) where
  leftCorrespondence :
    PPassagePrimeEventCorrespondence (tZeroEarlierPassage three)
      (P.c3 hT1 ⟨three.zEarlierZero, hEarlier⟩)
      (P.c3 hT1 ⟨three.zMiddleZero, hMiddle⟩)
  rightCorrespondence :
    PPassagePrimeEventCorrespondence (tZeroLaterPassage three)
      (P.c3 hT1 ⟨three.zMiddleZero, hMiddle⟩)
      (P.c3 hT1 ⟨three.zLaterZero, hLater⟩)

namespace TTripleEventGrammar

variable
    {P : TCanonicalStateProducer}
    {hT1 : P.PT1}
    {three : TThreeConsecutiveZeros}
    {hEarlier : 0 < rZeroHeight three.zEarlierZero}
    {hMiddle : 0 < rZeroHeight three.zMiddleZero}
    {hLater : 0 < rZeroHeight three.zLaterZero}
    (G : TTripleEventGrammar P hT1 three hEarlier hMiddle hLater)

/-- The incoming canonical prime edge around the middle member. -/
def leftOccurrence
    (_G : TTripleEventGrammar P hT1 three hEarlier hMiddle hLater) :
    ℕ × ℕ :=
  (P.c3 hT1 ⟨three.zEarlierZero, hEarlier⟩,
    P.c3 hT1 ⟨three.zMiddleZero, hMiddle⟩)

/-- The outgoing canonical prime edge around the same middle member. -/
def rightOccurrence
    (_G : TTripleEventGrammar P hT1 three hEarlier hMiddle hLater) :
    ℕ × ℕ :=
  (P.c3 hT1 ⟨three.zMiddleZero, hMiddle⟩,
    P.c3 hT1 ⟨three.zLaterZero, hLater⟩)

/-- Both edges use definitionally the same middle C3; no equality witness may
replace the middle member with another zero. -/
theorem middleOccurrence_shared :
    G.leftOccurrence.2 = G.rightOccurrence.1 :=
  rfl

/-- The two prime edges are strictly ordered through their shared middle
vertex. -/
theorem occurrence_vertices_strictOrder :
    G.leftOccurrence.1 < G.leftOccurrence.2 ∧
      G.rightOccurrence.1 < G.rightOccurrence.2 :=
  ⟨G.leftCorrespondence.2.2.1, G.rightCorrespondence.2.2.1⟩

/-- Incoming and outgoing occurrences cannot fuse.  Their shared middle
vertex plus strict orientation makes the ordered pairs different. -/
theorem occurrences_distinct :
    G.leftOccurrence ≠ G.rightOccurrence := by
  intro hEq
  have hFirst : G.leftOccurrence.1 = G.rightOccurrence.1 :=
    congrArg Prod.fst hEq
  have hCollapse : G.leftOccurrence.1 = G.leftOccurrence.2 :=
    hFirst.trans G.middleOccurrence_shared.symm
  exact (ne_of_lt G.occurrence_vertices_strictOrder.1) hCollapse

/-- The left occurrence is an actual edge of the canonical prime history. -/
theorem leftOccurrence_successive :
    ∃ rank : ℕ,
      G.leftOccurrence.1 = fnPrimeAtRank rank ∧
        G.leftOccurrence.2 = fnPrimeSuccessor rank :=
  primeEvents_successive_of_correspondence G.leftCorrespondence

/-- The right occurrence is a second actual edge of the canonical prime
history. -/
theorem rightOccurrence_successive :
    ∃ rank : ℕ,
      G.rightOccurrence.1 = fnPrimeAtRank rank ∧
        G.rightOccurrence.2 = fnPrimeSuccessor rank :=
  primeEvents_successive_of_correspondence G.rightCorrespondence

/-- Conditional consequence of the still-open left event correspondence. -/
theorem leftPassage_nonnull
    (grammar : TTripleEventGrammar P hT1 three hEarlier hMiddle hLater) :
    ¬ PZeroPassageRelationNull (tZeroEarlierPassage three) :=
  zeroPassage_relation_nonnull_of_correspondence grammar.leftCorrespondence

/-- Conditional consequence of the still-open right event correspondence. -/
theorem rightPassage_nonnull
    (grammar : TTripleEventGrammar P hT1 three hEarlier hMiddle hLater) :
    ¬ PZeroPassageRelationNull (tZeroLaterPassage three) :=
  zeroPassage_relation_nonnull_of_correspondence grammar.rightCorrespondence

/-- The two real zero gaps are retained simultaneously and in order. -/
def zeroGapPair : ℝ × ℝ :=
  (rEarlierZeroHeightGap three, rLaterZeroHeightGap three)

/-- Exact Tour-coordinate transport formula for the incoming occurrence. -/
theorem leftEdgeSpan_difference :
    rTowerEdgeSpan ⟨three.zMiddleZero, hMiddle⟩
        G.leftOccurrence.1 G.leftOccurrence.2 -
      rTowerEdgeSpan ⟨three.zEarlierZero, hEarlier⟩
        G.leftOccurrence.1 G.leftOccurrence.2 =
      (rEarlierZeroHeightGap three / Real.pi) *
        Real.log (G.leftOccurrence.2 / G.leftOccurrence.1) := by
  simpa [leftOccurrence, rEarlierZeroHeightGap, tZeroEarlierPassage,
    tUpperPassageEarlier, tUpperPassageLater, tUpperZeroOfPositive] using
    thm_towerEdgeSpan_difference (tZeroEarlierPassage three)
      (by simpa [tZeroEarlierPassage] using hEarlier)
      (by simpa [tZeroEarlierPassage] using hMiddle)
      (G.leftOccurrence.1 : ℝ) (G.leftOccurrence.2 : ℝ)

/-- Exact Tour-coordinate transport formula for the outgoing occurrence. -/
theorem rightEdgeSpan_difference :
    rTowerEdgeSpan ⟨three.zLaterZero, hLater⟩
        G.rightOccurrence.1 G.rightOccurrence.2 -
      rTowerEdgeSpan ⟨three.zMiddleZero, hMiddle⟩
        G.rightOccurrence.1 G.rightOccurrence.2 =
      (rLaterZeroHeightGap three / Real.pi) *
        Real.log (G.rightOccurrence.2 / G.rightOccurrence.1) := by
  simpa [rightOccurrence, rLaterZeroHeightGap, tZeroLaterPassage,
    tUpperPassageEarlier, tUpperPassageLater, tUpperZeroOfPositive] using
    thm_towerEdgeSpan_difference (tZeroLaterPassage three)
      (by simpa [tZeroLaterPassage] using hMiddle)
      (by simpa [tZeroLaterPassage] using hLater)
      (G.rightOccurrence.1 : ℝ) (G.rightOccurrence.2 : ℝ)

#check TTripleEventGrammar
#check middleOccurrence_shared
#check occurrences_distinct
#check leftOccurrence_successive
#check rightOccurrence_successive
#check leftPassage_nonnull
#check rightPassage_nonnull
#check leftEdgeSpan_difference
#check rightEdgeSpan_difference

end TTripleEventGrammar

end

end RHV2Fresh
