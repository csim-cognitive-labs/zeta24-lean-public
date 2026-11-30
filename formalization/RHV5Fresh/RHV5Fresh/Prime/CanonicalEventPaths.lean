/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV5Fresh.Prime.DiscreteEvents
import RHV5Fresh.Prime.GapEvent

/-! Specialization to the repository's existing canonical prime enumeration.
No map from genuine zero members to consecutive primes is used here.
-/
namespace RHV5Fresh
open RHV3Lean

noncomputable def canonicalPrimePath (start : ℕ) : ℕ → PrimeHistoryPosition :=
  fun j => ⟨fnPrimeAtRank (start + j), thm_primeAtRank_isPrime _⟩

theorem thm_canonicalPrimePath_eventSum (start r : ℕ) :
    primeEventSum (canonicalPrimePath start) r =
      (fnPrimeAtRank (start + r) : ℤ) - fnPrimeAtRank start := by
  simpa [canonicalPrimePath] using
    thm_primeEventSum_eq_terminal_sub_initial (canonicalPrimePath start) r

theorem thm_canonicalPrimePath_from_two (r : ℕ) :
    2 + primeEventSum (canonicalPrimePath 0) r = (fnPrimeAtRank r : ℤ) := by
  have hOrigin : ((canonicalPrimePath 0) 0).val = 2 :=
    thm_primeAtRank_zero_eq_two
  simpa [canonicalPrimePath] using
    thm_primeEventSum_from_two_eq_terminal (canonicalPrimePath 0) r hOrigin

/-- Pure arithmetic port; SOURCE_LEMMA=thm_gapEvent_left_lt_right.
ASSUMPTION_MAP=PROVED: the existing event's rank is unchanged.
CONCLUSION_MAP=PROVED: the endpoints are definitionally unchanged.
EXTRA_SCIENTIFIC_PREMISE=0; C3_OR_NP1_CONTAMINATION=0. -/
noncomputable def TPrimeGapEvent.toGrammarEvent (e : TPrimeGapEvent) :
    PrimeGrammarEvent :=
  ⟨e.leftPrime, e.rightPrime, thm_primeAtRank_isPrime _,
    thm_primeAtRank_isPrime _, ne_of_lt (thm_gapEvent_left_lt_right e)⟩

theorem thm_gapEvent_toGrammarEvent_size (e : TPrimeGapEvent) :
    primeEventSize e.toGrammarEvent = e.gap := by
  change e.rightPrime - e.leftPrime + (e.leftPrime - e.rightPrime) =
    e.rightPrime - e.leftPrime
  rw [Nat.sub_eq_zero_of_le (le_of_lt (thm_gapEvent_left_lt_right e)), Nat.add_zero]

end RHV5Fresh
