/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RhGapCriterion.Round26CJTwoLockConcreteCertification

/-!
# Round 26-CK — Q is a derived channel of the ordered prime-gap grammar

This module closes the remaining *information* question around `Q` without adding an
asymptotic law.  The adjacent-order sign is reconstructed exactly from the already compiled
ordered prime gap history `gnat`: residue `0 mod 6` is maintenance and residues `2/4 mod 6`
are changes.  Consequently the finite `Q` channel is a deterministic functional of the
ordered prime gaps; it is not an independent coordinate that has to be supplied separately.

Nothing here proves a density or asymptotic law for change places, and nothing here asserts
`W = 0`, `N = N0`, or a critical-line conclusion.
-/

open Finset

namespace RhGap

noncomputable section

/-- The canonical gap residue, cast to an integer for an exact polynomial identity. -/
def gapResidueInt (n k : ℕ) : ℤ := ((gnat (n + k) % 6 : ℕ) : ℤ)

/-- On the genuine prime carrier, the change indicator is exactly the residue polynomial
`r(6-r)/8` without introducing division: `r(6-r)=8*indicator` for `r ∈ {0,2,4}`. -/
theorem gapResidue_polynomial_eq_eight_changeIndicator
    (n k : ℕ) (h : 2 ≤ n + k) :
    gapResidueInt n k * (6 - gapResidueInt n k)
      = 8 * grammarChangeIndicator n k := by
  have hc := gnat_class_even (show 1 ≤ n + k by omega)
  rcases hc with h0 | h2 | h4
  · have hr : gapResidueInt n k = 0 := by simp [gapResidueInt, h0]
    have hi : grammarChangeIndicator n k = 0 := by simp [grammarChangeIndicator, h0]
    rw [hr, hi]
    norm_num
  · have hr : gapResidueInt n k = 2 := by simp [gapResidueInt, h2]
    have hi : grammarChangeIndicator n k = 1 := by
      have h20 : gnat (n + k) % 6 ≠ 0 := by omega
      simp [grammarChangeIndicator, h20]
    rw [hr, hi]
    norm_num
  · have hr : gapResidueInt n k = 4 := by simp [gapResidueInt, h4]
    have hi : grammarChangeIndicator n k = 1 := by
      have h40 : gnat (n + k) % 6 ≠ 0 := by omega
      simp [grammarChangeIndicator, h40]
    rw [hr, hi]
    norm_num

/-- The adjacent sign used by `Q` is definitionally determined by the ordered prime gap:
maintenance (`0 mod 6`) gives `+1`, every change gives `-1`. -/
theorem grammarAdjacentSign_eq_gapResidueCode (n k : ℕ) :
    grammarAdjacentSign n k
      = if gnat (n + k) % 6 = 0 then 1 else -1 := by
  unfold grammarAdjacentSign grammarChangeIndicator
  split_ifs <;> norm_num

/-- `Q` written directly from the ordered prime-gap residues, with no independent transition
label. -/
def gapDerivedOrderQWeightedSum (n K : ℕ) (a : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range K,
    a k * (if gnat (n + k) % 6 = 0 then (1 : ℝ) else -1)

/-- **Q reconstruction theorem.**  For every genuine prime block, the CH adjacent-order
channel is exactly the direct functional of the ordered gap residues above. -/
theorem orderQWeightedSum_eq_gapDerived
    (n K : ℕ) (a : ℕ → ℝ) (hn : 2 ≤ n) :
    orderQWeightedSum n K a = gapDerivedOrderQWeightedSum n K a := by
  unfold orderQWeightedSum gapDerivedOrderQWeightedSum
  apply Finset.sum_congr rfl
  intro k hk
  have hbase : 2 ≤ n + k := by omega
  rw [← certification_adjacentSign_cast_eq_sign_product n k hbase]
  rw [grammarAdjacentSign_eq_gapResidueCode]
  split_ifs <;> norm_num

/-- Equivalent finite reconstruction via the positive change-place channel. -/
def changeIndicatorWeightedSum (n K : ℕ) (a : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range K, a k * (grammarChangeIndicator n k : ℝ)

/-- The positive quadratic-variation channel is exactly the weighted change indicator. -/
theorem changeSquareWeightedSum_eq_indicatorWeightedSum
    (n K : ℕ) (a : ℕ → ℝ) (hn : 2 ≤ n) :
    changeSquareWeightedSum n K a = changeIndicatorWeightedSum n K a := by
  unfold changeSquareWeightedSum changeIndicatorWeightedSum
  apply Finset.sum_congr rfl
  intro k hk
  have hbase : 2 ≤ n + k := by omega
  have hw := grammarWeight_sq_eq_changeIndicator n k hbase
  rw [grammarWeightReal_eq_intCast]
  have hwR := congrArg (fun z : ℤ => (z : ℝ)) hw
  norm_num at hwR
  rw [hwR]

/-- Thus `Q=C-2V` is also exactly `C-2` times the weighted gap-change indicator. -/
theorem common_sub_orderQ_eq_two_changeIndicatorWeightedSum
    (n K : ℕ) (a : ℕ → ℝ) (hn : 2 ≤ n) :
    commonWeightedSum K a - orderQWeightedSum n K a
      = 2 * changeIndicatorWeightedSum n K a := by
  rw [common_sub_orderQ_eq_two_changeSquare n K a hn]
  rw [changeSquareWeightedSum_eq_indicatorWeightedSum n K a hn]

end

end RhGap

#check RhGap.gapResidue_polynomial_eq_eight_changeIndicator
#check RhGap.grammarAdjacentSign_eq_gapResidueCode
#check RhGap.orderQWeightedSum_eq_gapDerived
#check RhGap.changeSquareWeightedSum_eq_indicatorWeightedSum
#check RhGap.common_sub_orderQ_eq_two_changeIndicatorWeightedSum

#print axioms RhGap.gapResidue_polynomial_eq_eight_changeIndicator
#print axioms RhGap.grammarAdjacentSign_eq_gapResidueCode
#print axioms RhGap.orderQWeightedSum_eq_gapDerived
#print axioms RhGap.changeSquareWeightedSum_eq_indicatorWeightedSum
#print axioms RhGap.common_sub_orderQ_eq_two_changeIndicatorWeightedSum
