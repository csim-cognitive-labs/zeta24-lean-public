/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/

import RhGapCriterion.Round27NTripleTransitionRigidity
import RhGapCriterion.ScientificRebuild20260828.LocalVonMangoldtContactArithmetic

/-!
# Round 27-Q — true contacts -> algebraic three-prime interval

This module removes the remaining external prime-rank input from the local contact readout.

The data are, in this order:

1. one genuine nontrivial zeta zero;
2. one positive-stage pair of its two true contacts;
3. the algebraic interval cut out by those two contacts;
4. the exact arithmetic statement that this admissible interval contains three primes;
5. the starting prime-history rank COMPUTED from the prime count at the left contact;
6. the resulting three canonical primes, two canonical gaps and two indexed transition occurrences;
7. the corresponding von-Mangoldt reconstruction locks.

No `primeIndex`, `eventStart`, nearest-prime selector, branch search or stage search is supplied to
the event.  The prime-history address is a function of the left contact count.

This file does not assert that every true contact cell has local prime count three; that universal
admissibility statement is a separate mathematical theorem.  Once the exact-three condition holds,
no additional prime rank is an input to the readout below.
-/

open Complex Real

noncomputable section

namespace RhGap.ScientificRebuild20260901

abbrev QNontrivialZero := {z : ℂ // RhGap.IsNontrivialZetaZero z}

/-- A genuine positive-stage contact cell whose arithmetic local count is exactly three.
There is deliberately no prime rank field. -/
structure ContactAlgebraicThreePrimeInterval (rho : QNontrivialZero) where
  branch : ℤ
  stage : ℕ
  stage_pos : 1 ≤ stage
  left_ge_two :
    2 ≤ (RhGap.ScientificRebuild20260828.nontrivialContactSignature branch stage rho).1
  right_ge_two :
    2 ≤ (RhGap.ScientificRebuild20260828.nontrivialContactSignature branch stage rho).2
  arithmetic_count_three :
    RhGap.ScientificRebuild20260828.primeCountLocalArithmetic
      (RhGap.ScientificRebuild20260828.nontrivialContactSignature branch stage rho).1
      (RhGap.ScientificRebuild20260828.nontrivialContactSignature branch stage rho).2 = 3

namespace ContactAlgebraicThreePrimeInterval

variable {rho : QNontrivialZero} (C : ContactAlgebraicThreePrimeInterval rho)

/-- Left algebraic contact, derived from the true member. -/
noncomputable def left : ℝ :=
  (RhGap.ScientificRebuild20260828.nontrivialContactSignature C.branch C.stage rho).1

/-- Right algebraic contact, derived from the same true member. -/
noncomputable def right : ℝ :=
  (RhGap.ScientificRebuild20260828.nontrivialContactSignature C.branch C.stage rho).2

/-- The algebraic cell itself. -/
def algebraicInterval : Set ℝ := Set.Ioo C.left C.right

/-- Prime-history count at the LEFT contact; this is the sole source of the starting rank. -/
noncomputable def leftPrimeCount : ℕ := ⌊RhGap.piReal C.left⌋₊

/-- Starting canonical prime rank, COMPUTED rather than supplied. -/
noncomputable def startRank : ℕ := C.leftPrimeCount

@[simp] theorem startRank_eq_leftPrimeCount : C.startRank = C.leftPrimeCount := rfl

@[simp] theorem startRank_eq_floor_piReal_left :
    C.startRank = ⌊RhGap.piReal C.left⌋₊ := rfl

/-- The complete zero/von-Mangoldt channel gives the same left-edge count and therefore the same
computed starting rank. -/
theorem reconstructed_left_count_eq_startRank :
    ⌊RhGap.zerosPrimeCountReal C.left⌋₊ = C.startRank := by
  have hL : 2 ≤ C.left := by
    simpa [left] using C.left_ge_two
  rw [RhGap.zerosPrimeCountReal_eq_piReal hL]
  rfl

/-- Exact local count three survives reconstruction on the SAME two contact endpoints. -/
theorem reconstructed_local_count_three :
    RhGap.ScientificRebuild20260828.primeCountLocalFromZeros C.left C.right = 3 := by
  have hL : 2 ≤ C.left := by
    simpa [left] using C.left_ge_two
  have hR : 2 ≤ C.right := by
    simpa [right] using C.right_ge_two
  calc
    RhGap.ScientificRebuild20260828.primeCountLocalFromZeros C.left C.right
        = RhGap.ScientificRebuild20260828.primeCountLocalArithmetic C.left C.right :=
          RhGap.ScientificRebuild20260828.primeCountLocal_exact hL hR
    _ = 3 := by
      simpa [left, right] using C.arithmetic_count_three

/-- First prime of the contact-derived three-prime readout. -/
noncomputable def firstPrime : ℕ := RhGap.p C.startRank

/-- The middle prime is the pivot of the three-prime readout. -/
noncomputable def pivotPrime : ℕ := RhGap.p (C.startRank + 1)

/-- Third prime of the contact-derived readout. -/
noncomputable def thirdPrime : ℕ := RhGap.p (C.startRank + 2)

/-- The contact-derived ordered triplet. -/
noncomputable def primeTriplet : List ℕ := [C.firstPrime, C.pivotPrime, C.thirdPrime]

/-- The two canonical prime gaps carried by that triplet. -/
noncomputable def incomingGap : ℕ := RhGap.gnat C.startRank

noncomputable def outgoingGap : ℕ := RhGap.gnat (C.startRank + 1)

noncomputable def twoGaps : List ℕ := [C.incomingGap, C.outgoingGap]

/-- The two indexed transition occurrences, again at ranks computed from the left contact count. -/
noncomputable def incomingOccurrence : TransitionOccurrence :=
  canonicalTransitionOccurrence C.startRank

noncomputable def outgoingOccurrence : TransitionOccurrence :=
  canonicalTransitionOccurrence (C.startRank + 1)

/-- All three objects in the readout are genuine primes. -/
theorem triplet_is_prime :
    Nat.Prime C.firstPrime ∧ Nat.Prime C.pivotPrime ∧ Nat.Prime C.thirdPrime := by
  exact ⟨RhGap.p_prime C.startRank,
    RhGap.p_prime (C.startRank + 1),
    RhGap.p_prime (C.startRank + 2)⟩

/-- The pivot is literally the central prime of the contact-derived triplet. -/
@[simp] theorem pivot_is_middle_of_triplet :
    C.pivotPrime = RhGap.p (C.startRank + 1) := rfl

/-- Both grammar gaps are strict positive consecutive-prime gaps. -/
theorem two_gaps_positive : 0 < C.incomingGap ∧ 0 < C.outgoingGap := by
  exact ⟨RhGap.gnat_pos C.startRank, RhGap.gnat_pos (C.startRank + 1)⟩

/-- The two transition occurrences cannot collapse because their computed indices are adjacent. -/
theorem two_occurrences_distinct : C.incomingOccurrence ≠ C.outgoingOccurrence := by
  exact adjacentCanonicalTransitionOccurrences_ne C.startRank

/-- Von Mangoldt reconstructs the first contact-derived prime position exactly. -/
theorem vonMangoldt_first_position_lock :
    RhGap.zerosPrimePosition C.startRank = C.firstPrime := by
  exact RhGap.ScientificRebuild20260828.vonMangoldt_prime_position_lock C.startRank

/-- Von Mangoldt reconstructs the central pivot position exactly. -/
theorem vonMangoldt_pivot_position_lock :
    RhGap.zerosPrimePosition (C.startRank + 1) = C.pivotPrime := by
  exact RhGap.ScientificRebuild20260828.vonMangoldt_prime_position_lock (C.startRank + 1)

/-- Von Mangoldt reconstructs the third contact-derived prime position exactly. -/
theorem vonMangoldt_third_position_lock :
    RhGap.zerosPrimePosition (C.startRank + 2) = C.thirdPrime := by
  exact RhGap.ScientificRebuild20260828.vonMangoldt_prime_position_lock (C.startRank + 2)

/-- Von Mangoldt reconstructs the incoming gap exactly. -/
theorem vonMangoldt_incoming_gap_lock :
    RhGap.zerosPrimeGap C.startRank = C.incomingGap := by
  exact RhGap.ScientificRebuild20260828.vonMangoldt_prime_gap_lock C.startRank

/-- Von Mangoldt reconstructs the outgoing gap exactly. -/
theorem vonMangoldt_outgoing_gap_lock :
    RhGap.zerosPrimeGap (C.startRank + 1) = C.outgoingGap := by
  exact RhGap.ScientificRebuild20260828.vonMangoldt_prime_gap_lock (C.startRank + 1)

/-- The reconstructed incoming indexed occurrence is canonical. -/
theorem vonMangoldt_incoming_occurrence_lock :
    reconstructedTransitionOccurrence C.startRank = C.incomingOccurrence := by
  exact reconstructedTransitionOccurrence_eq_canonical C.startRank

/-- The reconstructed outgoing indexed occurrence is canonical. -/
theorem vonMangoldt_outgoing_occurrence_lock :
    reconstructedTransitionOccurrence (C.startRank + 1) = C.outgoingOccurrence := by
  exact reconstructedTransitionOccurrence_eq_canonical (C.startRank + 1)

/-- The whole two-edge grammar block is fixed by von Mangoldt at the rank computed from the
left contact count. -/
theorem vonMangoldt_two_edge_grammar_lock :
    RhGap.ScientificRebuild20260828.vonMangoldtReconstructedGrammar C.startRank 2 =
      RhGap.ScientificRebuild20260828.canonicalPrimeGrammar C.startRank 2 := by
  exact RhGap.ScientificRebuild20260828.vonMangoldt_grammar_lock C.startRank 2

/-- Compact certificate of the corrected chain: the address is left-count-derived, the local
count is three, the pivot is prime, both gaps are positive, both occurrences are distinct, and
both reconstructed occurrences are canonical. -/
theorem contact_interval_three_prime_certificate :
    C.startRank = ⌊RhGap.piReal C.left⌋₊
      ∧ RhGap.ScientificRebuild20260828.primeCountLocalFromZeros C.left C.right = 3
      ∧ Nat.Prime C.pivotPrime
      ∧ 0 < C.incomingGap
      ∧ 0 < C.outgoingGap
      ∧ C.incomingOccurrence ≠ C.outgoingOccurrence
      ∧ reconstructedTransitionOccurrence C.startRank = C.incomingOccurrence
      ∧ reconstructedTransitionOccurrence (C.startRank + 1) = C.outgoingOccurrence := by
  exact ⟨rfl,
    C.reconstructed_local_count_three,
    RhGap.p_prime (C.startRank + 1),
    RhGap.gnat_pos C.startRank,
    RhGap.gnat_pos (C.startRank + 1),
    C.two_occurrences_distinct,
    C.vonMangoldt_incoming_occurrence_lock,
    C.vonMangoldt_outgoing_occurrence_lock⟩

end ContactAlgebraicThreePrimeInterval

end RhGap.ScientificRebuild20260901

#print axioms RhGap.ScientificRebuild20260901.ContactAlgebraicThreePrimeInterval.reconstructed_left_count_eq_startRank
#print axioms RhGap.ScientificRebuild20260901.ContactAlgebraicThreePrimeInterval.reconstructed_local_count_three
#print axioms RhGap.ScientificRebuild20260901.ContactAlgebraicThreePrimeInterval.two_occurrences_distinct
#print axioms RhGap.ScientificRebuild20260901.ContactAlgebraicThreePrimeInterval.vonMangoldt_two_edge_grammar_lock
#print axioms RhGap.ScientificRebuild20260901.ContactAlgebraicThreePrimeInterval.contact_interval_three_prime_certificate
