/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV5Fresh.Tower.TowerOfTrueZero
import RHV5Fresh.Tower.AuthenticContacts
import RHV5Fresh.Prime.ContactPrimeBlock
import RHV5Fresh.Prime.ReconstructedEventPaths

/-!
# RHV4 — raccord PRE-OFF membre-sensible

This layer keeps one genuine zero, one state of its intrinsic Tower, the two
contacts of that state, and the M9 occurrence of that same member in one
dependent chain.  It does not infer a prime from height, identify a contact
with a prime, or assert that the M9 prime lies numerically inside the contact
cell.  `terminalPrimePosition` is the grammatical pointer carried by the
provenance of `C+`, rather than an equality `C+ = prime`.

Historical parents:
* `TTrueHarmonicTowerState` and its decoding theorems;
* `thm_M9_memberOccurrence_eq_canonicalAnchor`;
* `thm_M9_canonicalGrammar_components`;
* `thm_contactPrimeBlock_count_eq_rankDifference`.

No passage-rank successor theorem and no inter-member metric occurs here.
-/
namespace RHV5Fresh

open RHV3Lean

/-- One occurrence of the intrinsic Tower of the indexed genuine member.
The dependent state already ensures that its contacts decode this same `z`. -/
structure TMemberSensitiveGrammarOccurrence
    (z : TUpperNonTrivialZetaZero) where
  state : TTrueHarmonicTowerState z

/-- Every explicit true state gives an occurrence without changing its member. -/
def grammarOccurrenceOfState
    {z : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z) : TMemberSensitiveGrammarOccurrence z :=
  ⟨S⟩

/-- The occurrence's Tower is definitionally the intrinsic Tower of its source. -/
noncomputable def TMemberSensitiveGrammarOccurrence.tower
    {z : TUpperNonTrivialZetaZero}
    (_O : TMemberSensitiveGrammarOccurrence z) : TRHV4TrueTower z :=
  trueTowerOf z

/-- `C-` of this occurrence, read from its same-member state. -/
noncomputable def TMemberSensitiveGrammarOccurrence.contactMinus
    {z : TUpperNonTrivialZetaZero}
    (O : TMemberSensitiveGrammarOccurrence z) : ℝ :=
  O.state.contactMinus

/-- Terminal `C+` of this occurrence, read from its same-member state. -/
noncomputable def TMemberSensitiveGrammarOccurrence.contactPlus
    {z : TUpperNonTrivialZetaZero}
    (O : TMemberSensitiveGrammarOccurrence z) : ℝ :=
  O.state.contactPlus

/-- The terminal cell is exactly the cell of these two contacts. -/
noncomputable def TMemberSensitiveGrammarOccurrence.terminalCell
    {z : TUpperNonTrivialZetaZero}
    (O : TMemberSensitiveGrammarOccurrence z) : TAlgebraicInterval :=
  O.state.terminalCell

theorem thm_occurrence_contacts_decode_same_member
    {z : TUpperNonTrivialZetaZero}
    (O : TMemberSensitiveGrammarOccurrence z) :
    Complex.mk O.state.rDecodedRadialPosition O.state.rDecodedHeight =
      cZeroSupport z.1 :=
  O.state.thm_contacts_decode_same_member

theorem thm_occurrence_terminalCell_endpoints
    {z : TUpperNonTrivialZetaZero}
    (O : TMemberSensitiveGrammarOccurrence z) :
    O.terminalCell.rLeftEndpoint = O.contactMinus ∧
      O.terminalCell.rRightEndpoint = O.contactPlus :=
  ⟨rfl, rfl⟩

/-- The M9 position of the same member, packaged only with its primality. -/
noncomputable def TMemberSensitiveGrammarOccurrence.terminalPrimePosition
    {z : TUpperNonTrivialZetaZero}
    (_O : TMemberSensitiveGrammarOccurrence z) : PrimeHistoryPosition :=
  ⟨memberMZOccurrence z, by
    rw [thm_M9_memberOccurrence_eq_canonicalAnchor]
    exact thm_M9_canonicalAnchor_isPrime z⟩

/-- Provenance statement only: the position exposed beside this occurrence is
the M9 occurrence constructed from the index of the same dependent member. -/
theorem thm_occurrence_terminalPosition_eq_sameMemberM9Occurrence
    {z : TUpperNonTrivialZetaZero}
    (O : TMemberSensitiveGrammarOccurrence z) :
    O.terminalPrimePosition.val = memberMZOccurrence z :=
  rfl

theorem thm_occurrence_terminalPosition_eq_sameMemberCanonicalPosition
    {z : TUpperNonTrivialZetaZero}
    (O : TMemberSensitiveGrammarOccurrence z) :
    O.terminalPrimePosition.val = memberCanonicalAnchor z :=
  thm_M9_memberOccurrence_eq_canonicalAnchor z

theorem thm_occurrence_terminalPosition_eq_primeAt_sameMemberIndex
    {z : TUpperNonTrivialZetaZero}
    (O : TMemberSensitiveGrammarOccurrence z) :
    O.terminalPrimePosition.val = fnPrimeAtRank (nZeroSourceIndex z.1) := by
  rw [thm_occurrence_terminalPosition_eq_sameMemberCanonicalPosition]
  exact thm_M9_canonicalAnchor_eq_primeAtZeroSourceIndex z

/-- The pointed position belongs to the one reconstructed prime history. -/
theorem thm_terminalPrimePosition_belongs_reconstructedPrimeHistory
    {z : TUpperNonTrivialZetaZero}
    (O : TMemberSensitiveGrammarOccurrence z) :
    (fnReconstructGrammar rPsiZeroChannel).isPrime
      O.terminalPrimePosition.val := by
  rw [thm_M9_canonicalGrammar_components.1]
  exact O.terminalPrimePosition.property

/-- Prime-side counting of this exact occurrence's contact cell. -/
theorem thm_occurrence_primeSideCounting
    {z : TUpperNonTrivialZetaZero}
    (O : TMemberSensitiveGrammarOccurrence z) :
    contactPrimeBlockCount O.state =
      contactBlockRightRank O.state - contactBlockLeftRank O.state :=
  thm_contactPrimeBlock_count_eq_rankDifference O.state

/-- Arithmetic bond between the pointed terminal positions of two occurrences. -/
noncomputable def countedEventBond
    {z w : TUpperNonTrivialZetaZero}
    (O : TMemberSensitiveGrammarOccurrence z)
    (P : TMemberSensitiveGrammarOccurrence w) : ℕ :=
  P.terminalPrimePosition.val - O.terminalPrimePosition.val +
    (O.terminalPrimePosition.val - P.terminalPrimePosition.val)

theorem thm_distinctTerminalPositions_countedBond_ge_one
    {z w : TUpperNonTrivialZetaZero}
    (O : TMemberSensitiveGrammarOccurrence z)
    (P : TMemberSensitiveGrammarOccurrence w)
    (hDistinct : O.terminalPrimePosition.val ≠ P.terminalPrimePosition.val) :
    1 ≤ countedEventBond O P := by
  unfold countedEventBond
  omega

/-- The counted bond is the size of the authentic event between the two
pointed prime-history positions whenever those positions are distinct. -/
theorem thm_countedBond_eq_primeEventSize
    {z w : TUpperNonTrivialZetaZero}
    (O : TMemberSensitiveGrammarOccurrence z)
    (P : TMemberSensitiveGrammarOccurrence w)
    (hDistinct : O.terminalPrimePosition.val ≠ P.terminalPrimePosition.val) :
    ∃ e : PrimeGrammarEvent,
      e.initial = O.terminalPrimePosition.val ∧
      e.terminal = P.terminalPrimePosition.val ∧
      countedEventBond O P = primeEventSize e := by
  let e : PrimeGrammarEvent :=
    ⟨O.terminalPrimePosition.val, P.terminalPrimePosition.val,
      O.terminalPrimePosition.property, P.terminalPrimePosition.property,
      hDistinct⟩
  exact ⟨e, rfl, rfl, rfl⟩

/-- M9 is member-sensitive: two distinct true members point to distinct
terminal positions.  This uses injectivity, never a successor-rank law. -/
theorem thm_distinctMembers_distinctTerminalPrimePositions
    {z w : TUpperNonTrivialZetaZero}
    (O : TMemberSensitiveGrammarOccurrence z)
    (P : TMemberSensitiveGrammarOccurrence w)
    (hMembers : z ≠ w) :
    O.terminalPrimePosition.val ≠ P.terminalPrimePosition.val := by
  intro hPosition
  apply hMembers
  exact thm_M9_memberOccurrence_injective hPosition

end RHV5Fresh
