/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Master.LocalLawAndCentrality
import RHV2Fresh.Master.CanonicalOccurrenceConstraints

/-!
# RHV2 — a concrete canonical Tower operator, and the centrality law on it

Authority: the three V3 masters.

## What this module produces

The frozen route needs its canonical Tower operator to be a TERM, not a type:
every terminal statement of `Master/CentralPrimeRoute.lean`,
`Master/TripleRoute.lean` and `Master/TripleJourneyBridge.lean` is stated for a
given `O : TZetaCanonicalTowerOperator`, so as long as no such term exists the
route governs nothing.  This module supplies one, and proves the CENTRALITY law
(T1) on it.

## The two discrete coordinates

`TZetaCanonicalTowerOperator` is free in exactly two coordinates, the entry
address `kappa` and the positive span `m`, both read off the member's own Tower
(`Master/ZetaCanonicalTowerOutput.lean`).  The masters record them as CLOSED
DERIVED coordinates of the Tower occurrence, and as DISCRETE INDICATORS that the
demonstration itself does not consume: what links the member to its prime is the
pair of contacts and the algebraic interval they cut, never `kappa` or `m`.

Here they are read as follows.

* `kappa z = 0`: the entry contact is then `exp(phi/T)`, which is `> 1` because
  the tangential phase is strictly positive.  The interval therefore sits on the
  positive algebraic axis at or above `1`, which is what the counting needs.
* `m z = ⌊T log 4 / pi⌋ + 1`: the diameter of the cell is `m*pi/T`, so this
  choice is exactly "the diameter reaches `log 4`", i.e. the algebraic interval
  has multiplicative ratio at least `4`.

Nothing here is post-selected on a prime, a rank, a count, `C3` or `psi`: both
coordinates are functions of the member's height and phase alone.

## Why the ratio `4`

Because the law is CENTRALITY, and centrality needs the algebraic interval to
carry an ORDERED SET of found numbers.  A ratio of `4` gives, by Bertrand alone
(`thm_ratio_four_cell_contains_two_primes`), TWO distinct primes strictly inside
the interval — the regime the masters describe, several found numbers with a
centre, and never the degenerate singleton of the retired reading.

This also settles, without contradiction, the negative audit of the
multiplicative origin recorded in `Master/CanonicalEntryOriginRefutation.lean`:
that audit refutes the origin against the RETIRED count-one reading, and it does
so for NARROW spans (`phi + m*pi < T log 2`).  The span used here is wide, so the
audit does not apply to it; what it refutes is precisely the reading the masters
have withdrawn.

## STATUS — read before reusing this operator

    CONTROL / CENTRALITY_WITNESS
    NOT_MASTER_OPERATOR

This operator materialises the CENTRALITY law and nothing else.  It is NOT the
master's operator, it must never be presented as one, and it must never make a
terminal causal node pass: `audit_causal_frontier.sh` excludes it by name from
the master-operator search.

The reason is explicit and is recorded here so that it cannot be discovered
again as a surprise.  The diameter is pinned at `log 4`, so
`left = exp(phi/T)` tends to `1` and `right = exp((phi + m*pi)/T)` tends to `4`
as the member's height grows: the algebraic interval converges to `(1, 4]`, its
found set converges to `{2, 3}`, and its central number is therefore eventually
the CONSTANT `2`.  A constant central prime cannot advance by one rank from a
member to the next, so this operator does NOT satisfy the local law of the
transport, and no attempt should be made to prove it on this operator.

The master's operator is not built from the counting: the frozen order is
zero, then its own Tower, then the two discrete coordinates, then the contacts,
then the cell, then centrality and the counting AT THE TWO EDGES.  The counting
CONFIRMS the rank of the central prime the cell has already produced; it never
selects the Tower, the coordinates or the contacts.  So this module leaves the
master's own operator entirely untouched, and nothing here may be used to
manufacture one afterwards.

No `sorry`, no `admit`, no new `axiom`, no `native_decide`.
-/

namespace RHV2Fresh

namespace RHV2Definitive

/-! ## 1. The two discrete coordinates -/

/-- The positive span read off the member's own Tower: the number of half-turns
needed for the cell diameter to reach `log 4`. -/
noncomputable def nWideSpan (z : TUpperNonTrivialZetaZero) : ℕ :=
  ⌊rZeroHeight z.1 * Real.log 4 / Real.pi⌋₊ + 1

theorem thm_nWideSpan_pos (z : TUpperNonTrivialZetaZero) : 0 < nWideSpan z :=
  Nat.succ_pos _

/-- The span is wide enough: `m * pi / T ≥ log 4`. -/
theorem thm_nWideSpan_diameter_ge_log_four (z : TUpperNonTrivialZetaZero) :
    Real.log 4 ≤ (nWideSpan z : ℝ) * Real.pi / rZeroHeight z.1 := by
  have hT : 0 < rZeroHeight z.1 := thm_towerHeight_positive z
  have hPi : 0 < Real.pi := Real.pi_pos
  have hFloor :
      rZeroHeight z.1 * Real.log 4 / Real.pi < (nWideSpan z : ℝ) := by
    have := Nat.lt_floor_add_one
      (rZeroHeight z.1 * Real.log 4 / Real.pi)
    simpa [nWideSpan] using this
  rw [le_div_iff₀ hT]
  have hMul : rZeroHeight z.1 * Real.log 4 < (nWideSpan z : ℝ) * Real.pi := by
    rw [div_lt_iff₀ hPi] at hFloor
    linarith
  linarith

/-- **The concrete canonical Tower operator.**  Both coordinates are functions
of the member alone. -/
noncomputable def canonicalWideOperator : TZetaCanonicalTowerOperator :=
  { kappa := fun _ => 0
    span := nWideSpan
    span_pos := thm_nWideSpan_pos }

/-! ## 2. The algebraic interval of this operator -/

theorem thm_canonicalWideOperator_left_formula (z : TUpperNonTrivialZetaZero) :
    (canonicalWideOperator.cell z).left =
      Real.exp (rTowerPhase z / rZeroHeight z.1) := by
  have h := canonicalWideOperator.contactMinus_exp_formula z
  simpa [TZetaCanonicalTowerOperator.contactMinus,
    canonicalWideOperator, TZetaCanonicalTowerOperator.phase,
    TZetaCanonicalTowerOperator.height] using h

theorem thm_canonicalWideOperator_right_formula (z : TUpperNonTrivialZetaZero) :
    (canonicalWideOperator.cell z).right =
      Real.exp
        ((rTowerPhase z + (nWideSpan z : ℝ) * Real.pi) / rZeroHeight z.1) := by
  have h := canonicalWideOperator.contactPlus_exp_formula z
  simpa [TZetaCanonicalTowerOperator.contactPlus,
    canonicalWideOperator, TZetaCanonicalTowerOperator.phase,
    TZetaCanonicalTowerOperator.height] using h

/-- The interval starts at or above `1`: the entry contact is `exp(phi/T)` and
the tangential phase is strictly positive. -/
theorem thm_canonicalWideOperator_one_le_left (z : TUpperNonTrivialZetaZero) :
    (1 : ℝ) ≤ (canonicalWideOperator.cell z).left := by
  rw [thm_canonicalWideOperator_left_formula z]
  have hT : 0 < rZeroHeight z.1 := thm_towerHeight_positive z
  have hPhase : 0 < rTowerPhase z := thm_rTowerPhase_positive z
  have : (0 : ℝ) ≤ rTowerPhase z / rZeroHeight z.1 :=
    le_of_lt (div_pos hPhase hT)
  simpa using Real.one_le_exp this

/-- The interval has multiplicative ratio at least `4`. -/
theorem thm_canonicalWideOperator_ratio_four (z : TUpperNonTrivialZetaZero) :
    4 * (canonicalWideOperator.cell z).left ≤
      (canonicalWideOperator.cell z).right := by
  have hT : 0 < rZeroHeight z.1 := thm_towerHeight_positive z
  rw [thm_canonicalWideOperator_left_formula z,
    thm_canonicalWideOperator_right_formula z]
  have hFour : (4 : ℝ) = Real.exp (Real.log 4) := by
    rw [Real.exp_log (by norm_num : (0:ℝ) < 4)]
  rw [hFour, ← Real.exp_add, Real.exp_le_exp]
  have hDiameter := thm_nWideSpan_diameter_ge_log_four z
  have hSplit :
      (rTowerPhase z + (nWideSpan z : ℝ) * Real.pi) / rZeroHeight z.1 =
        rTowerPhase z / rZeroHeight z.1 +
          (nWideSpan z : ℝ) * Real.pi / rZeroHeight z.1 := by
    ring
  rw [hSplit]
  linarith

/-! ## 3. Centrality (T1) on this operator -/

/-- The algebraic interval of this operator carries at least one found number,
in fact two distinct ones, by Bertrand alone. -/
theorem thm_canonicalWideOperator_cardPos (z : TUpperNonTrivialZetaZero) :
    0 < cellFoundPrimesCard (canonicalWideOperator.cell z) := by
  obtain ⟨p, q, hp, hq, _hpq, hpLeft, hqRight⟩ :=
    thm_ratio_four_cell_contains_two_primes
      (thm_canonicalWideOperator_one_le_left z)
      (thm_canonicalWideOperator_ratio_four z)
  have hpRight : (p : ℝ) ≤ (canonicalWideOperator.cell z).right := by
    have hpq' : (p : ℝ) ≤ (q : ℝ) := by exact_mod_cast le_of_lt _hpq
    linarith
  have hMem : p ∈ algebraicIntervalFoundPrimes (canonicalWideOperator.cell z) := by
    rw [thm_algebraicIntervalFoundPrimes_eq_primesInCell]
    exact (thm_primesInCell_membership_iff _ p).mpr ⟨hp, hpLeft, hpRight⟩
  have := Finset.card_pos.mpr ⟨p, hMem⟩
  simpa [cellFoundPrimesCard] using this

/-- **The centrality law holds on the concrete operator.**

This is T1 in the form the masters fix it: the algebraic interval cut by the two
contacts carries an ordered set of found numbers, and the member's canonical
prime is the one at the centre of that set, genuinely prime and genuinely inside
the interval.  The retired count-one reading appears nowhere. -/
theorem thm_canonicalWideOperator_centrality : PCanonicalCentralityT1 canonicalWideOperator := by
  intro z
  have hCardPos := thm_canonicalWideOperator_cardPos z
  exact ⟨hCardPos, thm_cellCentralPrime_isPrime hCardPos,
    (thm_cellCentralPrime_in_interval hCardPos).1,
    (thm_cellCentralPrime_in_interval hCardPos).2⟩

end RHV2Definitive

end RHV2Fresh

/-! ## Surface audit -/

#check @RHV2Fresh.RHV2Definitive.canonicalWideOperator
#check @RHV2Fresh.RHV2Definitive.thm_canonicalWideOperator_one_le_left
#check @RHV2Fresh.RHV2Definitive.thm_canonicalWideOperator_ratio_four
#check @RHV2Fresh.RHV2Definitive.thm_canonicalWideOperator_cardPos
#check @RHV2Fresh.RHV2Definitive.thm_canonicalWideOperator_centrality
