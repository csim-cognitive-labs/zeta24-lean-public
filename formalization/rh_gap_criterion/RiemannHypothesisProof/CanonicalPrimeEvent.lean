/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
# ÉVÉNEMENT PREMIER CANONIQUE

Un événement premier est une position de l'histoire première canonique. Le premier central
`p(j)` détermine injectivement `j`, donc tout son environnement. Aucune donnée de zéro, contact,
rang zéro ou proximité n'entre dans cette définition.
-/
import RiemannHypothesisProof.PrimeHistoryFromZeros
import RiemannHypothesisProof.ChebyshevVonMangoldt
import RhGapCriterion.ScientificRebuild20260829.TrueContactCanonicalAxisPrimeEvent

noncomputable section

namespace RiemannHypothesisProof

structure CanonicalPrimeEvent where
  primeIndex : ℕ
  deriving DecidableEq

namespace CanonicalPrimeEvent

/-- The active event attached to a two-transition Tour window.  Its index is the canonical
axis index `eventStart + 1`; no metric operation on contact endpoints occurs. -/
def ofTwoTransitionStart (eventStart : ℕ) : CanonicalPrimeEvent where
  primeIndex := eventStart + 1

/-- Vrai premier central de l'événement. -/
def centerPrime (e : CanonicalPrimeEvent) : ℕ := PrimeAtIndex e.primeIndex

/-- The public event center is exactly the repaired canonical axis occupant `p(eventStart+1)`. -/
theorem centerPrime_ofTwoTransitionStart (eventStart : ℕ) :
    (ofTwoTransitionStart eventStart).centerPrime =
      RhGap.ScientificRebuild20260829.canonicalEventAxisPrime eventStart := by
  rfl

def primeBefore (e : CanonicalPrimeEvent) : ℕ := PrimeAtIndex (e.primeIndex - 1)
def primeAfter (e : CanonicalPrimeEvent) : ℕ := PrimeAtIndex (e.primeIndex + 1)
def incomingPrimeGap (e : CanonicalPrimeEvent) : ℕ := GapForPrime (e.primeIndex - 1)
def outgoingPrimeGap (e : CanonicalPrimeEvent) : ℕ := GapForPrime e.primeIndex

/-- Bloc M ancré sur l'événement. -/
noncomputable def grammar (e : CanonicalPrimeEvent) : PrimeGrammar e.primeIndex 1 :=
  PrimeGrammarAt e.primeIndex 1

noncomputable def transition (e : CanonicalPrimeEvent) := e.grammar.transitions (0 : Fin 1)
noncomputable def pattern (e : CanonicalPrimeEvent) := e.grammar.pattern
def family (e : CanonicalPrimeEvent) := e.grammar.family (0 : Fin 1)
def transitionOrder (e : CanonicalPrimeEvent) := e.grammar.transitionOrder

theorem centerPrime_isPrime (e : CanonicalPrimeEvent) : Nat.Prime e.centerPrime := by
  exact PrimeAtIndexIsPrime e.primeIndex

/-- Le premier central identifie injectivement l'événement. -/
theorem eq_of_centerPrime_eq {e₁ e₂ : CanonicalPrimeEvent}
    (h : e₁.centerPrime = e₂.centerPrime) : e₁ = e₂ := by
  have hi : e₁.primeIndex = e₂.primeIndex := PrimeAtIndexIsInjective h
  cases e₁
  cases e₂
  simp_all

/-- Comptage exact du premier central dans l'histoire canonique. -/
theorem piCount_centerPrime (e : CanonicalPrimeEvent) :
    PrimeCount e.centerPrime = e.primeIndex + 1 := by
  simpa [PrimeCount, centerPrime, PrimeAtIndex] using RhGap.piCount_p e.primeIndex

/-- Triplet canonique autour du premier central. -/
theorem threePrimeWindow (e : CanonicalPrimeEvent) :
    (e.primeBefore, e.centerPrime, e.primeAfter) =
      (PrimeAtIndex (e.primeIndex - 1), PrimeAtIndex e.primeIndex,
        PrimeAtIndex (e.primeIndex + 1)) := rfl

/-- Rigidité locale von Mangoldt/EncZ sur exactement le même événement. -/
theorem vonMangoldt_position_lock (e : CanonicalPrimeEvent) :
    PrimeHistoryFromZeros e.primeIndex = e.centerPrime := by
  exact ZerosReconstructPrimePositions e.primeIndex

theorem vonMangoldt_incomingGap_lock (e : CanonicalPrimeEvent) :
    GapForPrimeFromZeros (e.primeIndex - 1) = e.incomingPrimeGap := by
  exact ZerosReconstructGapForPrime (e.primeIndex - 1)

theorem vonMangoldt_outgoingGap_lock (e : CanonicalPrimeEvent) :
    GapForPrimeFromZeros e.primeIndex = e.outgoingPrimeGap := by
  exact ZerosReconstructGapForPrime e.primeIndex

/-- EncZ=M sur l'événement. -/
theorem reconstructedGrammar_eq_eventGrammar (e : CanonicalPrimeEvent) :
    PrimeGrammarFromZeros e.primeIndex 1 = e.grammar := by
  exact ZerosReconstructWholePrimeGrammar e.primeIndex 1

/-- Même premier central => même événement => même environnement grammatical. -/
theorem same_centerPrime_rigidifies_environment {e₁ e₂ : CanonicalPrimeEvent}
    (h : e₁.centerPrime = e₂.centerPrime) : e₁ = e₂ :=
  eq_of_centerPrime_eq h

/-- Une relation nulle entre deux premiers centraux force le même événement. -/
def relationIsNull (left right : CanonicalPrimeEvent) : Prop :=
  max left.centerPrime right.centerPrime - min left.centerPrime right.centerPrime = 0

theorem relationIsNull_iff_eq (left right : CanonicalPrimeEvent) :
    relationIsNull left right ↔ left = right := by
  constructor
  · intro h
    have hc : left.centerPrime = right.centerPrime := by
      unfold relationIsNull at h
      omega
    exact eq_of_centerPrime_eq hc
  · intro h
    subst right
    simp [relationIsNull]

theorem distinctEvents_haveNonNullRelation {left right : CanonicalPrimeEvent}
    (h : left ≠ right) : ¬ relationIsNull left right := by
  rw [relationIsNull_iff_eq]
  exact h

end CanonicalPrimeEvent
end RiemannHypothesisProof
