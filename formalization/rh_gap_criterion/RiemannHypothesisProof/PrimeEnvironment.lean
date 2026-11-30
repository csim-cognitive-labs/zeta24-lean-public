/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
# ENVIRONNEMENT PREMIER DU MÊME ÉVÉNEMENT

Autorité : `docs/RH_STRATEGIE_SEMANTIQUE.md` §§15–17.

Ce fichier ne calcule JAMAIS un premier depuis `floor L`, une moyenne, une médiane universelle,
un plus proche premier ou un rang de zéro. Il expose uniquement les conséquences de
l'identification du `CanonicalPrimeEvent` : centre, voisins, gaps et grammaire deviennent figés.
-/
import RiemannHypothesisProof.ContactGeometry
import RiemannHypothesisProof.CanonicalPrimeEvent

noncomputable section

namespace RiemannHypothesisProof

/-- Cellule géométrique délimitée par les deux vrais points de contact. -/
def CellForZero (C : ContactPairForZero) : Set ℝ :=
  Set.Ioc (LeftContactForZero C) (RightContactForZero C)

/-- Lecture des vrais premiers contenus dans cette cellule, uniquement comme lecture de la
cellule. Elle ne sélectionne pas le centre par une règle ajoutée. -/
def PrimeReadingOfCellForZero (C : ContactPairForZero) : Set ℕ :=
  {p | Nat.Prime p ∧ (p : ℝ) ∈ CellForZero C}

/-- Le centre arithmétique public est le vrai premier central de l'événement canonique déjà
identifié. Il n'est pas une coordonnée `(L+R)/2`. -/
def CenterForZero (event : CanonicalPrimeEvent) : ℕ := event.centerPrime

def CentralPrimeForZero (event : CanonicalPrimeEvent) : ℕ := event.centerPrime

/-- Voisinage canonique complet autour du premier central. -/
def PrimeNeighborhoodForZero (event : CanonicalPrimeEvent) : ℕ × ℕ × ℕ :=
  (event.primeBefore, event.centerPrime, event.primeAfter)

/-- Environnement grammatical canonique de l'événement. -/
noncomputable def PrimeEnvironmentForZero (event : CanonicalPrimeEvent) :=
  (event.incomingPrimeGap, event.outgoingPrimeGap,
    event.transition, event.pattern, event.family, event.transitionOrder)

theorem CenterForZeroIsOccupiedByCentralPrimeForZero (event : CanonicalPrimeEvent) :
    CenterForZero event = CentralPrimeForZero event := rfl

theorem CentralPrimeForZeroIsPrime (event : CanonicalPrimeEvent) :
    Nat.Prime (CentralPrimeForZero event) := event.centerPrime_isPrime

theorem CentralPrimeForZeroBelongsToPrimeAlgebraicAxis (event : CanonicalPrimeEvent) :
    CentralPrimeForZero event ∈ PrimeAlgebraicAxis := event.centerPrime_isPrime

/-- Le centre identifie sans ambiguïté l'événement. -/
theorem SameCentralPrimeDeterminesSamePrimeEvent {e₁ e₂ : CanonicalPrimeEvent}
    (h : CentralPrimeForZero e₁ = CentralPrimeForZero e₂) : e₁ = e₂ :=
  CanonicalPrimeEvent.eq_of_centerPrime_eq h

/-- Donc le même premier central fixe l'environnement complet. -/
theorem SameCentralPrimeDeterminesSamePrimeEnvironment {e₁ e₂ : CanonicalPrimeEvent}
    (h : CentralPrimeForZero e₁ = CentralPrimeForZero e₂) :
    HEq (PrimeEnvironmentForZero e₁) (PrimeEnvironmentForZero e₂) := by
  have heq := SameCentralPrimeDeterminesSamePrimeEvent h
  subst e₂
  rfl

/-- EncZ=M sur le même événement central. -/
theorem CentralPrimeDeterminesSameEncZAndMEvent (event : CanonicalPrimeEvent) :
    PrimeGrammarFromZeros event.primeIndex 1 = event.grammar :=
  event.reconstructedGrammar_eq_eventGrammar

/-- Les gaps entrant et sortant sont les gaps canoniques strictement positifs de M. -/
theorem PrimeEnvironmentIncomingGapPositive (event : CanonicalPrimeEvent) :
    0 < event.incomingPrimeGap := by
  unfold CanonicalPrimeEvent.incomingPrimeGap
  exact GapForPrime_pos (event.primeIndex - 1)

theorem PrimeEnvironmentOutgoingGapPositive (event : CanonicalPrimeEvent) :
    0 < event.outgoingPrimeGap := by
  unfold CanonicalPrimeEvent.outgoingPrimeGap
  exact GapForPrime_pos event.primeIndex

end RiemannHypothesisProof
