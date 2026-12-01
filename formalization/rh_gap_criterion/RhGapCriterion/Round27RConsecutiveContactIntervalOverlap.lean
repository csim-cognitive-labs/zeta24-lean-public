/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/

import RhGapCriterion.Round27QContactAlgebraicThreePrimeInterval

/-!
# Round 27-R — consecutive contact intervals overlap through the von-Mangoldt pivot

For an exact-three-prime true contact cell, Round27Q computes the start rank from the prime count
at the left contact.  This module proves the next TDD step without supplying another rank:

* if the reconstructed first prime of the next genuine cell is the reconstructed pivot of the
  current cell, the two contact-derived ranks differ by exactly one;
* the outgoing edge/occurrence of the current cell is then literally the incoming edge/occurrence
  of the next cell;
* three cells satisfying this same pivot continuity give two successive overlaps in one direction.

The premise is stated on the two reconstructed prime positions, not on raw ranks.  Von Mangoldt
turns it into equality of canonical primes and strict monotonicity of the canonical prime history
then forces equality of the indices.  No height-to-prime function, rank identification, nearest
prime, midpoint, branch search or stage search is used.
-/

noncomputable section

namespace RhGap.ScientificRebuild20260901

namespace ContactAlgebraicThreePrimeInterval

variable {rho sigma upsilon : QNontrivialZero}
  (C : ContactAlgebraicThreePrimeInterval rho)
  (D : ContactAlgebraicThreePrimeInterval sigma)
  (E : ContactAlgebraicThreePrimeInterval upsilon)

/-- First edge of the three-prime readout. -/
noncomputable def incomingEdge : ℕ × ℕ := (C.firstPrime, C.pivotPrime)

/-- Second edge of the three-prime readout. -/
noncomputable def outgoingEdge : ℕ × ℕ := (C.pivotPrime, C.thirdPrime)

/-- The semantic continuity statement used between consecutive true-member cells: the first
position reconstructed for the next cell is the pivot position reconstructed for this cell. -/
def VonMangoldtPivotContinuesInto
    (C : ContactAlgebraicThreePrimeInterval rho)
    (D : ContactAlgebraicThreePrimeInterval sigma) : Prop :=
  RhGap.zerosPrimePosition D.startRank =
    RhGap.zerosPrimePosition (C.startRank + 1)

/-- Pivot continuity forces the next cell's contact-derived address to advance by one. -/
theorem startRank_eq_succ_of_vonMangoldtPivotContinuesInto
    (hnext : VonMangoldtPivotContinuesInto C D) :
    D.startRank = C.startRank + 1 := by
  have hprime : RhGap.p D.startRank = RhGap.p (C.startRank + 1) := by
    calc
      RhGap.p D.startRank = RhGap.zerosPrimePosition D.startRank := by
        exact D.vonMangoldt_first_position_lock.symm
      _ = RhGap.zerosPrimePosition (C.startRank + 1) := hnext
      _ = RhGap.p (C.startRank + 1) := by
        simpa [pivotPrime] using C.vonMangoldt_pivot_position_lock
  exact RhGap.p_strictMono.injective hprime

/-- Therefore the first prime read by the next cell is the current cell's pivot. -/
theorem next_firstPrime_eq_current_pivot
    (hnext : VonMangoldtPivotContinuesInto C D) :
    D.firstPrime = C.pivotPrime := by
  unfold firstPrime pivotPrime
  rw [C.startRank_eq_succ_of_vonMangoldtPivotContinuesInto D hnext]

/-- The next cell's pivot is the current cell's third prime. -/
theorem next_pivot_eq_current_third
    (hnext : VonMangoldtPivotContinuesInto C D) :
    D.pivotPrime = C.thirdPrime := by
  unfold pivotPrime thirdPrime
  rw [C.startRank_eq_succ_of_vonMangoldtPivotContinuesInto D hnext]

/-- Exact one-edge overlap of two consecutive contact-derived prime triplets. -/
theorem incomingEdge_eq_previous_outgoingEdge
    (hnext : VonMangoldtPivotContinuesInto C D) :
    D.incomingEdge = C.outgoingEdge := by
  unfold incomingEdge outgoingEdge
  rw [C.next_firstPrime_eq_current_pivot D hnext,
    C.next_pivot_eq_current_third D hnext]

/-- The shared edge carries literally the same indexed transition occurrence. -/
theorem incomingOccurrence_eq_previous_outgoingOccurrence
    (hnext : VonMangoldtPivotContinuesInto C D) :
    D.incomingOccurrence = C.outgoingOccurrence := by
  unfold incomingOccurrence outgoingOccurrence
  rw [C.startRank_eq_succ_of_vonMangoldtPivotContinuesInto D hnext]

/-- The same shared occurrence is locked from both zero/von-Mangoldt reconstructions. -/
theorem shared_occurrence_double_reconstruction_lock
    (hnext : VonMangoldtPivotContinuesInto C D) :
    reconstructedTransitionOccurrence D.startRank = D.incomingOccurrence
      ∧ reconstructedTransitionOccurrence (C.startRank + 1) = C.outgoingOccurrence
      ∧ D.incomingOccurrence = C.outgoingOccurrence := by
  exact ⟨D.vonMangoldt_incoming_occurrence_lock,
    C.vonMangoldt_outgoing_occurrence_lock,
    C.incomingOccurrence_eq_previous_outgoingOccurrence D hnext⟩

/-- Three consecutive contact cells advance in the same direction and yield two exact overlaps. -/
theorem three_cells_two_successive_overlaps
    (hCD : VonMangoldtPivotContinuesInto C D)
    (hDE : VonMangoldtPivotContinuesInto D E) :
    D.startRank = C.startRank + 1
      ∧ E.startRank = C.startRank + 2
      ∧ D.incomingEdge = C.outgoingEdge
      ∧ E.incomingEdge = D.outgoingEdge
      ∧ D.incomingOccurrence = C.outgoingOccurrence
      ∧ E.incomingOccurrence = D.outgoingOccurrence := by
  have hCDRank := C.startRank_eq_succ_of_vonMangoldtPivotContinuesInto D hCD
  have hDERank := D.startRank_eq_succ_of_vonMangoldtPivotContinuesInto E hDE
  refine ⟨hCDRank, ?_,
    C.incomingEdge_eq_previous_outgoingEdge D hCD,
    D.incomingEdge_eq_previous_outgoingEdge E hDE,
    C.incomingOccurrence_eq_previous_outgoingOccurrence D hCD,
    D.incomingOccurrence_eq_previous_outgoingOccurrence E hDE⟩
  omega

end ContactAlgebraicThreePrimeInterval

/-- Strength audit: the pointwise von-Mangoldt position locks are valid at nonadjacent positions
as well.  Therefore those locks certify a successor relation once the SAME reconstructed pivot is
identified, but pointwise locking alone does not choose which two member cells are consecutive. -/
theorem vonMangoldt_position_locks_alone_do_not_select_successor :
    ∃ n m : ℕ,
      m ≠ n + 1
        ∧ RhGap.zerosPrimePosition n = RhGap.p n
        ∧ RhGap.zerosPrimePosition m = RhGap.p m := by
  refine ⟨0, 2, by omega, ?_, ?_⟩
  · exact RhGap.ScientificRebuild20260828.vonMangoldt_prime_position_lock 0
  · exact RhGap.ScientificRebuild20260828.vonMangoldt_prime_position_lock 2

end RhGap.ScientificRebuild20260901

#print axioms RhGap.ScientificRebuild20260901.ContactAlgebraicThreePrimeInterval.startRank_eq_succ_of_vonMangoldtPivotContinuesInto
#print axioms RhGap.ScientificRebuild20260901.ContactAlgebraicThreePrimeInterval.incomingEdge_eq_previous_outgoingEdge
#print axioms RhGap.ScientificRebuild20260901.ContactAlgebraicThreePrimeInterval.shared_occurrence_double_reconstruction_lock
#print axioms RhGap.ScientificRebuild20260901.ContactAlgebraicThreePrimeInterval.three_cells_two_successive_overlaps
#print axioms RhGap.ScientificRebuild20260901.vonMangoldt_position_locks_alone_do_not_select_successor
