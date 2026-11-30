/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RiemannHypothesisProof.RHV2ContactPrimeReadout
import RiemannHypothesisProof.PrimeBlockFirstReturn
import RiemannHypothesisProof.ChebyshevVonMangoldt

/-!
# RHV2 forward three-prime window (E45/E47 orientation)

E45's corrected Tower experiment identifies the first three-prime contact stage as

  pivot, successor, second successor

not predecessor/pivot/successor.  Therefore the canonical grammar window attached to a pivot index
`n` is the forward block `p n, p(n+1), p(n+2)` with gaps `gnat n, gnat(n+1)`.

E47 observes on the first 15 genuine zeros that the next zero's pivot is exactly the current
successor.  That empirical relation motivates the two-zero successor law formalized separately;
it is not assumed here.
-/

noncomputable section

namespace RiemannHypothesisProof
namespace RHV2ForwardPrimeWindow

/-- Pivot and its first two canonical successors. -/
def pivot (n : ℕ) : ℕ := RhGap.p n
def successor (n : ℕ) : ℕ := RhGap.p (n + 1)
def secondSuccessor (n : ℕ) : ℕ := RhGap.p (n + 2)

/-- E45-oriented three-prime block. -/
def primeTriplet (n : ℕ) : ℕ × ℕ × ℕ :=
  (pivot n, successor n, secondSuccessor n)

/-- The two E45 contact-read gaps. -/
def firstGap (n : ℕ) : ℕ := RhGap.gnat n
def secondGap (n : ℕ) : ℕ := RhGap.gnat (n + 1)
def gapPair (n : ℕ) : ℕ × ℕ := (firstGap n, secondGap n)

theorem three_primes (n : ℕ) :
    Nat.Prime (pivot n) ∧ Nat.Prime (successor n) ∧ Nat.Prime (secondSuccessor n) := by
  exact ⟨RhGap.p_prime n, RhGap.p_prime (n + 1), RhGap.p_prime (n + 2)⟩

theorem strictly_ordered (n : ℕ) :
    pivot n < successor n ∧ successor n < secondSuccessor n := by
  exact ⟨RhGap.p_strictMono (Nat.lt_succ_self n),
    RhGap.p_strictMono (Nat.lt_succ_self (n + 1))⟩

theorem two_gaps_positive (n : ℕ) :
    0 < firstGap n ∧ 0 < secondGap n :=
  ⟨RhGap.gnat_pos n, RhGap.gnat_pos (n + 1)⟩

/-- This forward window is exactly the existing canonical two-transition PrimeBlock. -/
theorem primeTriplet_eq_PrimeBlock (n : ℕ) :
    primeTriplet n = PrimeBlock n := by
  rfl

/-- The unique central prime of the forward block is its first successor `p(n+1)`.
This is a property of the block and is deliberately distinct from the E45 pivot `p n` at its left
endpoint. -/
theorem blockCentralPrime_unique {n q : ℕ} (hq : Nat.Prime q)
    (hL : pivot n < q) (hR : q < secondSuccessor n) :
    q = successor n := by
  simpa [pivot, successor, secondSuccessor, PrimeBlockStart, PrimeBlockEnd, PrimeAtIndex] using
    (TwoTransitionPrimeBlockHasUniqueCentralPrime n hq hL hR)

/-- Von Mangoldt exact position locks for the full forward block. -/
theorem vonMangoldt_pivot_lock (n : ℕ) :
    RhGap.zerosPrimePosition n = pivot n := by
  simpa [pivot, PrimeAtIndex] using VonMangoldtReconstructsPrimePosition n

theorem vonMangoldt_successor_lock (n : ℕ) :
    RhGap.zerosPrimePosition (n + 1) = successor n := by
  simpa [successor, PrimeAtIndex] using VonMangoldtReconstructsPrimePosition (n + 1)

theorem vonMangoldt_secondSuccessor_lock (n : ℕ) :
    RhGap.zerosPrimePosition (n + 2) = secondSuccessor n := by
  simpa [secondSuccessor, PrimeAtIndex] using VonMangoldtReconstructsPrimePosition (n + 2)

/-- Von Mangoldt exact gap locks corresponding to E45's two contact-read gaps. -/
theorem vonMangoldt_gap_pair_lock (n : ℕ) :
    RhGap.zerosPrimeGap n = firstGap n ∧
      RhGap.zerosPrimeGap (n + 1) = secondGap n := by
  exact ⟨by simpa [firstGap, GapForPrime] using VonMangoldtReconstructsGapForPrime n,
    by simpa [secondGap, GapForPrime] using VonMangoldtReconstructsGapForPrime (n + 1)⟩

/-- E47 overlap shape: the next forward window begins at the current first successor. -/
theorem successor_window_overlap (n : ℕ) :
    (pivot (n + 1), successor (n + 1)) =
      (successor n, secondSuccessor n) := by
  simp [pivot, successor, secondSuccessor, Nat.add_assoc]

/-- E47 gap identity in canonical form: the first gap of the next window equals the second gap of
the current window. -/
theorem successor_gap_overlap (n : ℕ) :
    firstGap (n + 1) = secondGap n := by
  simp [firstGap, secondGap]

end RHV2ForwardPrimeWindow
end RiemannHypothesisProof

#print axioms RiemannHypothesisProof.RHV2ForwardPrimeWindow.three_primes
#print axioms RiemannHypothesisProof.RHV2ForwardPrimeWindow.blockCentralPrime_unique
#print axioms RiemannHypothesisProof.RHV2ForwardPrimeWindow.successor_window_overlap
