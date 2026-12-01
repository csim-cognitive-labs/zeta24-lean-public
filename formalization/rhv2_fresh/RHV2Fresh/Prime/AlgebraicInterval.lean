/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import Mathlib.Data.Finset.Sort
import RHV2Fresh.Prime.CellCounting

/-!
# RHV2 Fresh: the algebraic interval, its found primes, and their centre

Normative statement (semantic master, object O2): the two contacts of the
Tower cut, on the algebraic axis, an *algebraic interval*.  That interval
contains an ORDERED set of found numbers, IN GENERAL SEVERAL of them.  The
canonical prime of the zero is the one AT THE CENTRE of that ordered set, and
von Mangoldt/Chebyshev counting gives the ranks at the two edges — hence the
cardinal, hence the rank of the centre — and thereby CONFIRMS which prime it
is.

The reading "the cell contains a single prime" is withdrawn from the project
and does not appear here, neither as a definition, nor as a hypothesis, nor
as a name.  This module never assumes `cellFoundPrimesCard cell ≤ 1`; the
degenerate cardinal-one case, when it treats a proof, is always flagged
explicitly as a special case, never as the general law.

This module builds directly on `RHV2Fresh/Prime/CellCounting.lean`
(`TCompositeTowerCell.primesInCell`, `TCompositeTowerCell.primeCount`) and on
`RHV2Fresh/Prime/Canonical.lean`, and introduces no new tower or cell
geometry of its own.
-/

namespace RHV2Fresh

/-- The ordered set of found numbers of the algebraic interval cut out by the
two Tower contacts (semantic object O2).  This is exactly the already
constructed cell content `cell.primesInCell`: reused, not redefined.  In
general this set has several elements; nothing here restricts it to one. -/
noncomputable def algebraicIntervalFoundPrimes
    (cell : TCompositeTowerCell) : Finset ℕ :=
  cell.primesInCell

/-- `algebraicIntervalFoundPrimes` unfolds to the cell's exact prime content.
Recorded once, as a `rfl` fact, so later proofs can rewrite through it. -/
theorem thm_algebraicIntervalFoundPrimes_eq_primesInCell
    (cell : TCompositeTowerCell) :
    algebraicIntervalFoundPrimes cell = cell.primesInCell := rfl

/-- The cardinal of the algebraic interval's found-prime set (semantic object
O2).  Von Mangoldt/Chebyshev counting at the two edges of the interval
confirms this cardinal; see `thm_cellFoundPrimesCard_eq_primeCounting_difference`. -/
noncomputable def cellFoundPrimesCard (cell : TCompositeTowerCell) : ℕ :=
  (algebraicIntervalFoundPrimes cell).card

/-- The found-prime cardinal is exactly the cell's geometric prime count. -/
theorem thm_cellFoundPrimesCard_eq_primeCount (cell : TCompositeTowerCell) :
    cellFoundPrimesCard cell = cell.primeCount := rfl

/-- Von Mangoldt/Chebyshev's confirmatory role: the found-prime cardinal is
exactly the difference of inclusive prime-counting ranks at the two edges of
the algebraic interval. This is the theorem that gives the cardinal, and
hence the centre's rank, FROM the ranks at the two edges. -/
theorem thm_cellFoundPrimesCard_eq_primeCounting_difference
    (cell : TCompositeTowerCell) :
    cellFoundPrimesCard cell =
      Nat.primeCounting (Nat.floor cell.right) -
        Nat.primeCounting (Nat.floor cell.left) := by
  rw [thm_cellFoundPrimesCard_eq_primeCount]
  exact thm_primeCount_eq_primeCounting_difference cell

/-- The canonical rank of the centre of the ordered found-prime set (semantic
object O4): the ceiling of half the cardinal, `⌈N / 2⌉ = (N + 1) / 2` in
natural division.  This convention for breaking a tie on an even cardinal is
fixed HERE, in the definition, once and for all.  It is never a parameter and
is never chosen after a candidate prime has been observed. -/
noncomputable def cellCentralRank (cell : TCompositeTowerCell) : ℕ :=
  (cellFoundPrimesCard cell + 1) / 2

/-- The canonical central prime of the algebraic interval (semantic object
O4): the element at rank `cellCentralRank cell` of the ordered found-prime
set, read off the `(· ≤ ·)`-sorted list of `algebraicIntervalFoundPrimes`.
The default value `0` is never reached under the non-degeneracy hypothesis
`0 < cellFoundPrimesCard cell` used throughout the fidelity theorems below. -/
noncomputable def cellCentralPrime (cell : TCompositeTowerCell) : ℕ :=
  ((algebraicIntervalFoundPrimes cell).sort (· ≤ ·)).getD
    (cellCentralRank cell - 1) 0

/-- The centre's rank never exceeds the cardinal of the found-prime set. -/
theorem thm_cellCentralRank_le_card (cell : TCompositeTowerCell) :
    cellCentralRank cell ≤ cellFoundPrimesCard cell := by
  unfold cellCentralRank
  omega

/-- A non-empty algebraic interval has a strictly positive central rank. -/
theorem thm_cellCentralRank_pos {cell : TCompositeTowerCell}
    (hCard : 0 < cellFoundPrimesCard cell) : 0 < cellCentralRank cell := by
  unfold cellCentralRank
  omega

/-- The 0-based index used to read the central prime off the sorted list lies
strictly inside that list, for a non-empty algebraic interval. -/
private theorem thm_cellCentralRank_index_lt_length
    {cell : TCompositeTowerCell} (hCard : 0 < cellFoundPrimesCard cell) :
    cellCentralRank cell - 1 <
      ((algebraicIntervalFoundPrimes cell).sort (· ≤ ·)).length := by
  rw [Finset.length_sort]
  have hLe := thm_cellCentralRank_le_card cell
  have hPos := thm_cellCentralRank_pos hCard
  have : cellFoundPrimesCard cell = (algebraicIntervalFoundPrimes cell).card :=
    rfl
  omega

/-- The central prime is a genuine member of the algebraic interval's
found-prime set, once that set is non-empty. -/
theorem thm_cellCentralPrime_mem {cell : TCompositeTowerCell}
    (hCard : 0 < cellFoundPrimesCard cell) :
    cellCentralPrime cell ∈ algebraicIntervalFoundPrimes cell := by
  have hIdx := thm_cellCentralRank_index_lt_length hCard
  have hGet :
      cellCentralPrime cell =
        ((algebraicIntervalFoundPrimes cell).sort (· ≤ ·))[
          cellCentralRank cell - 1] :=
    List.getD_eq_getElem _ 0 hIdx
  rw [hGet, ← Finset.mem_sort (α := ℕ) (r := (· ≤ ·))]
  exact List.getElem_mem hIdx

/-- The central prime is prime, derived from cell membership
(`thm_primesInCell_member_isPrime`), once the found-prime set is
non-empty. -/
theorem thm_cellCentralPrime_isPrime {cell : TCompositeTowerCell}
    (hCard : 0 < cellFoundPrimesCard cell) : Nat.Prime (cellCentralPrime cell) := by
  have hMem := thm_cellCentralPrime_mem hCard
  rw [thm_algebraicIntervalFoundPrimes_eq_primesInCell] at hMem
  exact thm_primesInCell_member_isPrime hMem

/-- The central prime lies inside the algebraic interval `(left, right]`,
derived from `thm_primesInCell_member_aboveLeft` and
`thm_primesInCell_member_atOrBelowRight`, once the found-prime set is
non-empty. -/
theorem thm_cellCentralPrime_in_interval {cell : TCompositeTowerCell}
    (hCard : 0 < cellFoundPrimesCard cell) :
    cell.left < (cellCentralPrime cell : ℝ) ∧
      (cellCentralPrime cell : ℝ) ≤ cell.right := by
  have hMem := thm_cellCentralPrime_mem hCard
  rw [thm_algebraicIntervalFoundPrimes_eq_primesInCell] at hMem
  exact ⟨thm_primesInCell_member_aboveLeft hMem,
    thm_primesInCell_member_atOrBelowRight hMem⟩

/-- Degenerate special case only: when the algebraic interval's found-prime
set happens to have a single element `p`, the canonical central prime IS
that element. This is a PARTICULAR CASE of the centrality law, never the
general law: in general the found-prime set has several ordered elements,
and the centre is picked among them by `cellCentralRank`. -/
theorem thm_cellCentralPrime_of_card_one {cell : TCompositeTowerCell} {p : ℕ}
    (hCardOne : cellFoundPrimesCard cell = 1)
    (hp : p ∈ algebraicIntervalFoundPrimes cell) :
    cellCentralPrime cell = p := by
  have hCardOne' : (algebraicIntervalFoundPrimes cell).card = 1 := hCardOne
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hCardOne'
  rw [ha] at hp
  have hpa : p = a := Finset.mem_singleton.mp hp
  have hRank : cellCentralRank cell = 1 := by
    unfold cellCentralRank
    rw [hCardOne]
  simp only [cellCentralPrime, ha, hRank, Finset.sort_singleton,
    List.getD_cons_zero, Nat.sub_self]
  exact hpa.symm

end RHV2Fresh
