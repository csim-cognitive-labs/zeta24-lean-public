/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RiemannHypothesisProof.RHV2VonMangoldtCellRigidity
import RhGapCriterion.ScientificRebuild20260829.TrueContactCenterPrimeEvent

/-!
# RHV2 contact geometry -> prime-count readout

This module deliberately separates three notions that had been conflated in the earlier V2 draft:

1. the real contact interval of one genuine zero;
2. the algebraic center of that interval;
3. the canonical prime-history window associated with a prime event.

The historical E44 development explicitly allows a contact interval to contain more than one
prime.  Therefore this file does NOT assert that the two real contact endpoints literally contain
three primes.  It exposes the exact von-Mangoldt count readings at left/center/right and names the
precise additional statement needed for the geometric center itself to hit a canonical prime.

No branch, stage search, eventStart, primeIndex field, nearest-prime selector or RH premise occurs
in the public API.
-/

noncomputable section

namespace RiemannHypothesisProof
namespace RHV2ContactPrimeReadout

open CanonicalContactCell

/-- Algebraic center of the genuine contact interval.  This is a geometric observable, not yet a
prime and not a selector. -/
noncomputable def center (rho : TrueNontrivialZero) : ℝ :=
  (left rho + right rho) / 2

/-- The center lies strictly between the two genuine contacts. -/
theorem center_strictly_inside (rho : TrueNontrivialZero) :
    left rho < center rho ∧ center rho < right rho := by
  have h := endpoint_convention_sound rho
  unfold center
  constructor <;> linarith

/-- The center remains in the region where the real von-Mangoldt count lock is available. -/
theorem center_ge_two (rho : TrueNontrivialZero) : 2 ≤ center rho :=
  le_trans (left_ge_two rho) (center_strictly_inside rho).1.le

/-- Exact arithmetic prime-count readings at the three geometric probes. -/
noncomputable def leftCount (rho : TrueNontrivialZero) : ℝ := RhGap.piReal (left rho)
noncomputable def centerCount (rho : TrueNontrivialZero) : ℝ := RhGap.piReal (center rho)
noncomputable def rightCount (rho : TrueNontrivialZero) : ℝ := RhGap.piReal (right rho)

/-- The same readings through the complete zero/von-Mangoldt channel. -/
noncomputable def leftCountFromZeros (rho : TrueNontrivialZero) : ℝ :=
  RhGap.zerosPrimeCountReal (left rho)
noncomputable def centerCountFromZeros (rho : TrueNontrivialZero) : ℝ :=
  RhGap.zerosPrimeCountReal (center rho)
noncomputable def rightCountFromZeros (rho : TrueNontrivialZero) : ℝ :=
  RhGap.zerosPrimeCountReal (right rho)

theorem vonMangoldt_left_count_lock' (rho : TrueNontrivialZero) :
    leftCountFromZeros rho = leftCount rho := by
  exact RhGap.zerosPrimeCountReal_eq_piReal (left_ge_two rho)

theorem vonMangoldt_center_count_lock (rho : TrueNontrivialZero) :
    centerCountFromZeros rho = centerCount rho := by
  exact RhGap.zerosPrimeCountReal_eq_piReal (center_ge_two rho)

theorem vonMangoldt_right_count_lock' (rho : TrueNontrivialZero) :
    rightCountFromZeros rho = rightCount rho := by
  exact RhGap.zerosPrimeCountReal_eq_piReal (right_ge_two rho)

/-- Local contact count, with no claim that its value is universally 1 or 3. -/
noncomputable def contactIntervalPrimeCount (rho : TrueNontrivialZero) : ℝ :=
  rightCount rho - leftCount rho

/-- The zero channel reconstructs that exact local count by endpoint subtraction. -/
theorem vonMangoldt_contact_interval_count_lock (rho : TrueNontrivialZero) :
    rightCountFromZeros rho - leftCountFromZeros rho = contactIntervalPrimeCount rho := by
  rw [vonMangoldt_right_count_lock', vonMangoldt_left_count_lock']
  rfl

/-- The geometric center hits the canonical prime with index `n`.  This is a proposition, not a
field of the contact object. -/
def CenterHitsPrimeAt (rho : TrueNontrivialZero) (n : ℕ) : Prop :=
  center rho = (RhGap.p n : ℝ)

/-- If the center hits two canonical prime indices, the indices are equal. -/
theorem centerHit_index_unique {rho : TrueNontrivialZero} {m n : ℕ}
    (hm : CenterHitsPrimeAt rho m) (hn : CenterHitsPrimeAt rho n) : m = n := by
  have hreal : (RhGap.p m : ℝ) = (RhGap.p n : ℝ) := by
    rw [← hm, ← hn]
  have hnat : RhGap.p m = RhGap.p n := by
    exact_mod_cast hreal
  exact RhGap.p_strictMono.injective hnat

/-- Any prime hit by the center is a genuine prime. -/
theorem centerHit_isPrime {rho : TrueNontrivialZero} {n : ℕ}
    (_h : CenterHitsPrimeAt rho n) : Nat.Prime (RhGap.p n) :=
  RhGap.p_prime n

/-- A center hit is automatically strictly inside the member's own real contact interval. -/
theorem centerHit_strictly_inside {rho : TrueNontrivialZero} {n : ℕ}
    (h : CenterHitsPrimeAt rho n) :
    left rho < (RhGap.p n : ℝ) ∧ (RhGap.p n : ℝ) < right rho := by
  have hi := center_strictly_inside rho
  rw [h] at hi
  exact hi

/-- Von Mangoldt certifies the canonical prime position once the geometric hit has identified its
index.  The theorem does not use von Mangoldt to choose that index. -/
theorem centerHit_vonMangoldt_position {rho : TrueNontrivialZero} {n : ℕ}
    (_h : CenterHitsPrimeAt rho n) :
    RhGap.zerosPrimePosition n = RhGap.p n :=
  RhGap.zeros_prime_positions_eq_prime_positions n

/-- Per-member geometric prime-hit target.  The repository does not currently prove this for every
member; keeping it as a named proposition prevents it from being smuggled into a structure. -/
def CenterHitsCanonicalPrime (rho : TrueNontrivialZero) : Prop :=
  ∃ n : ℕ, 2 ≤ n ∧ CenterHitsPrimeAt rho n

/-- Global statement corresponding to the historical `TrueContactCenterHitsCanonicalPrime`, but
on the V2 canonical contact realization.  This declaration is intentionally only a proposition. -/
def EveryCanonicalCenterHitsPrime : Prop :=
  ∀ rho : TrueNontrivialZero, CenterHitsCanonicalPrime rho

end RHV2ContactPrimeReadout
end RiemannHypothesisProof

#print axioms RiemannHypothesisProof.RHV2ContactPrimeReadout.center_strictly_inside
#print axioms RiemannHypothesisProof.RHV2ContactPrimeReadout.vonMangoldt_center_count_lock
#print axioms RiemannHypothesisProof.RHV2ContactPrimeReadout.centerHit_index_unique
