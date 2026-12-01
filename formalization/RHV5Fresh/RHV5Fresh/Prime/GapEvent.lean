/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV3Lean.Objects.PrimeGapGrammar

/-! # RHV4 prime-gap events

A grammatical event is the complete oriented interval between two successive
canonical primes.  Its arithmetic "bond" is therefore the variable prime gap
`rightPrime - leftPrime`.  It is NOT the internal logarithmic Tower width
`π / T`; those are different objects and live on different axes.
-/

namespace RHV5Fresh

open RHV3Lean

/-- A grammatical unit is the whole oriented gap `(p_n,p_(n+1))`. -/
structure TPrimeGapEvent where
  rank : ℕ
deriving DecidableEq

@[ext]
theorem TPrimeGapEvent.ext {E F : TPrimeGapEvent}
    (hRank : E.rank = F.rank) : E = F := by
  cases E
  cases F
  simp_all

noncomputable def TPrimeGapEvent.leftPrime (E : TPrimeGapEvent) : ℕ :=
  fnPrimeAtRank E.rank

noncomputable def TPrimeGapEvent.rightPrime (E : TPrimeGapEvent) : ℕ :=
  fnPrimeSuccessor E.rank

/-- The arithmetic bond carried by the event: the actual consecutive-prime gap. -/
noncomputable def TPrimeGapEvent.gap (E : TPrimeGapEvent) : ℕ :=
  E.rightPrime - E.leftPrime

def TPrimeGapEvent.next (E : TPrimeGapEvent) : TPrimeGapEvent :=
  ⟨E.rank + 1⟩

theorem thm_gapEvent_left_lt_right (E : TPrimeGapEvent) :
    E.leftPrime < E.rightPrime :=
  thm_primeAtRank_lt_successor E.rank

theorem thm_gapEvent_gap_positive (E : TPrimeGapEvent) :
    0 < E.gap :=
  Nat.sub_pos_of_lt (thm_gapEvent_left_lt_right E)

/-- The event bond is exactly the variable prime gap, never a fixed Tower scale. -/
theorem thm_gapEvent_gap_eq_primeDifference (E : TPrimeGapEvent) :
    E.gap = E.rightPrime - E.leftPrime := rfl

theorem thm_gapEvent_noPrimeBetween (E : TPrimeGapEvent)
    {p : ℕ} (hp : Nat.Prime p)
    (hleft : E.leftPrime < p) (hright : p < E.rightPrime) : False :=
  thm_noPrimeStrictlyBetweenSuccessivePrimes E.rank hp hleft hright

theorem thm_gapEvent_next_left_eq_current_right (E : TPrimeGapEvent) :
    E.next.leftPrime = E.rightPrime := by
  rfl

end RHV5Fresh
