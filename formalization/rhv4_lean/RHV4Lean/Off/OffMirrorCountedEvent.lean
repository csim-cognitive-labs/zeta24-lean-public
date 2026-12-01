/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV4Lean.Bridge.MemberSensitivePreOffWeld
import RHV4Lean.Off.TrueMirrorOccurrence

/-!
# RHV4 — application du raccord PRE-OFF au vrai miroir

The member-sensitive weld forces a positive counted event between distinct
OFF mirror members.  Equal height is deliberately absent: it neither chooses
a terminal prime position nor forces this bond to vanish.
-/
namespace RHV4Lean

open RHV3Lean

theorem thm_offMirror_terminalPrimePositions_distinct
    (z : TUpperNonTrivialZetaZero)
    (O : TMemberSensitiveGrammarOccurrence z)
    (M : TMemberSensitiveGrammarOccurrence (trueMirrorOf z))
    (hOff : PIsOffCriticalLine z.1) :
    O.terminalPrimePosition.val ≠ M.terminalPrimePosition.val :=
  thm_distinctMembers_distinctTerminalPrimePositions O M
    (Ne.symm (thm_rhv4_trueMirror_distinct_of_off z hOff))

theorem thm_offMirror_countedBond_ge_one
    (z : TUpperNonTrivialZetaZero)
    (O : TMemberSensitiveGrammarOccurrence z)
    (M : TMemberSensitiveGrammarOccurrence (trueMirrorOf z))
    (hOff : PIsOffCriticalLine z.1) :
    1 ≤ countedEventBond O M :=
  thm_distinctTerminalPositions_countedBond_ge_one O M
    (thm_offMirror_terminalPrimePositions_distinct z O M hOff)

theorem thm_offMirror_countedBond_eq_authenticEventSize
    (z : TUpperNonTrivialZetaZero)
    (O : TMemberSensitiveGrammarOccurrence z)
    (M : TMemberSensitiveGrammarOccurrence (trueMirrorOf z))
    (hOff : PIsOffCriticalLine z.1) :
    ∃ e : PrimeGrammarEvent,
      e.initial = O.terminalPrimePosition.val ∧
      e.terminal = M.terminalPrimePosition.val ∧
      countedEventBond O M = primeEventSize e :=
  thm_countedBond_eq_primeEventSize O M
    (thm_offMirror_terminalPrimePositions_distinct z O M hOff)

/-- Exact two-sided observation after the provenance weld.  The statement
exposes each member-indexed position and each state-dependent block count.
It contains no equality between the two blocks and no height-to-position law. -/
theorem thm_offMirror_twoPositions_twoBlocks_counted
    (z : TUpperNonTrivialZetaZero)
    (O : TMemberSensitiveGrammarOccurrence z)
    (M : TMemberSensitiveGrammarOccurrence (trueMirrorOf z))
    (hOff : PIsOffCriticalLine z.1) :
    O.terminalPrimePosition.val = fnPrimeAtRank (nZeroSourceIndex z.1) ∧
      M.terminalPrimePosition.val =
        fnPrimeAtRank (nZeroSourceIndex (trueMirrorOf z).1) ∧
      O.terminalPrimePosition.val ≠ M.terminalPrimePosition.val ∧
      contactPrimeBlockCount O.state =
        contactBlockRightRank O.state - contactBlockLeftRank O.state ∧
      contactPrimeBlockCount M.state =
        contactBlockRightRank M.state - contactBlockLeftRank M.state := by
  exact ⟨thm_occurrence_terminalPosition_eq_primeAt_sameMemberIndex O,
    thm_occurrence_terminalPosition_eq_primeAt_sameMemberIndex M,
    thm_offMirror_terminalPrimePositions_distinct z O M hOff,
    thm_occurrence_primeSideCounting O,
    thm_occurrence_primeSideCounting M⟩

end RHV4Lean
