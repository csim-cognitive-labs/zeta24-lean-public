/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Master.CanonicalMemberStateGeometry
import RHV2Fresh.Master.CanonicalStateProducer

/-!
# RHV2 Fresh — the prime-isolation constraint that T1 imposes on its own cell

Authority: `docs/RHV2_STRATEGIE_SEMANTIQUE.md`, then
`docs/RHV2_STRATEGIE_MATHEMATIQUE.md` §6ter, then
`docs/RHV2_STRATEGIE_LEAN.md`.

This module is a *consumer* of `T1`.  It proves nothing about whether `T1`
holds; it extracts what `T1` necessarily costs, on the exact canonical cell of
the producer that carries it.

The master states §6ter with the immediate prime predecessor and successor of
`C3`.  We prove the stronger and definition-free form: the bound holds for
**every** pair of primes flanking `C3`, so §6ter is the special case where the
flanking primes are the adjacent ones.  No `nextPrime` / `prevPrime` object is
needed, and nothing here can be weakened by a bad choice of those objects.

Causality is respected throughout: the cell is fixed first, `T1` is a
hypothesis about that fixed cell, and the primes are read afterwards.  No prime
selects `kappa`, `span`, a contact, or the cell.
-/

namespace RHV2Fresh

namespace TCanonicalStateProducer

variable (P : TCanonicalStateProducer) (hT1 : P.PT1)

/-! ## 1. `T1` pushes every other prime out of the closed cell -/

/-- A prime strictly below the canonical prime cannot exceed the left contact. -/
theorem prime_lt_c3_le_contactMinus
    (z : TUpperNonTrivialZetaZero) {q : ℕ} (hq : Nat.Prime q)
    (hlt : q < P.c3 hT1 z) :
    (q : ℝ) ≤ P.contactMinus z := by
  by_contra hcon
  push_neg at hcon
  have hqR : (q : ℝ) < (P.c3 hT1 z : ℝ) := by exact_mod_cast hlt
  have hle : (q : ℝ) ≤ P.contactPlus z :=
    le_trans hqR.le (P.c3_mem_cell hT1 z).2
  exact absurd (P.c3_unique hT1 z hq hcon hle) (Nat.ne_of_lt hlt)

/-- A prime strictly above the canonical prime must exceed the right contact. -/
theorem contactPlus_lt_of_c3_lt_prime
    (z : TUpperNonTrivialZetaZero) {r : ℕ} (hr : Nat.Prime r)
    (hgt : P.c3 hT1 z < r) :
    P.contactPlus z < (r : ℝ) := by
  by_contra hcon
  push_neg at hcon
  have hrR : (P.c3 hT1 z : ℝ) < (r : ℝ) := by exact_mod_cast hgt
  have hlow : P.contactMinus z < (r : ℝ) :=
    lt_trans (P.c3_mem_cell hT1 z).1 hrR
  exact absurd (P.c3_unique hT1 z hr hlow hcon) (Nat.ne_of_gt hgt)

/-! ## 2. The cell ratio is at least one full half-turn -/

/-- Since `span ≥ 1`, the cell ratio is at least `exp (π / T)`.  This uses only
the geometry of §4–§5, never an arithmetic input. -/
theorem exp_pi_div_height_le_cellRatio (z : TUpperNonTrivialZetaZero) :
    Real.exp (Real.pi / rZeroHeight z.1) ≤ P.contactPlus z / P.contactMinus z := by
  rw [P.cellRatio_formula z]
  apply Real.exp_le_exp.2
  have hT : (0 : ℝ) < rZeroHeight z.1 := thm_towerHeight_positive z
  have hspan : (1 : ℝ) ≤ (P.span z : ℝ) := by exact_mod_cast P.span_pos z
  rw [div_le_div_iff_of_pos_right hT]
  nlinarith [Real.pi_pos]

/-! ## 3. The prime-neighbourhood constraint -/

/-- **§6ter, definition-free form.**  If `T1` holds on the canonical cell of
`z`, then any two primes flanking the canonical prime are separated by more
than `π q / T`.

The content is that `T1` forces its own canonical prime to be *isolated among
the primes*, at a scale set by the member's own height. -/
theorem prime_neighbourhood_gap_lower_bound
    (z : TUpperNonTrivialZetaZero) {q r : ℕ}
    (hq : Nat.Prime q) (hr : Nat.Prime r)
    (hqlt : q < P.c3 hT1 z) (hrgt : P.c3 hT1 z < r) :
    Real.pi * (q : ℝ) / rZeroHeight z.1 < (r : ℝ) - (q : ℝ) := by
  have hT : (0 : ℝ) < rZeroHeight z.1 := thm_towerHeight_positive z
  have hCm : (0 : ℝ) < P.contactMinus z := P.leftContact_positive z
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.pos
  have hqle : (q : ℝ) ≤ P.contactMinus z := P.prime_lt_c3_le_contactMinus hT1 z hq hqlt
  have hrge : P.contactPlus z < (r : ℝ) := P.contactPlus_lt_of_c3_lt_prime hT1 z hr hrgt
  -- the ratio bound, cleared of the division
  have hratio : Real.exp (Real.pi / rZeroHeight z.1) * P.contactMinus z ≤ P.contactPlus z := by
    have := P.exp_pi_div_height_le_cellRatio z
    rw [le_div_iff₀ hCm] at this
    exact this
  -- `1 + x ≤ exp x`
  have hexp : 1 + Real.pi / rZeroHeight z.1 ≤ Real.exp (Real.pi / rZeroHeight z.1) := by
    have := Real.add_one_le_exp (Real.pi / rZeroHeight z.1)
    linarith
  have hstep : (1 + Real.pi / rZeroHeight z.1) * (q : ℝ) ≤ P.contactPlus z := by
    calc (1 + Real.pi / rZeroHeight z.1) * (q : ℝ)
        ≤ Real.exp (Real.pi / rZeroHeight z.1) * (q : ℝ) := by nlinarith
      _ ≤ Real.exp (Real.pi / rZeroHeight z.1) * P.contactMinus z := by
            have hpos : (0 : ℝ) < Real.exp (Real.pi / rZeroHeight z.1) := Real.exp_pos _
            nlinarith
      _ ≤ P.contactPlus z := hratio
  have hfinal : (q : ℝ) + Real.pi * (q : ℝ) / rZeroHeight z.1 ≤ P.contactPlus z := by
    have : (1 + Real.pi / rZeroHeight z.1) * (q : ℝ)
        = (q : ℝ) + Real.pi * (q : ℝ) / rZeroHeight z.1 := by
      field_simp
    linarith [this ▸ hstep]
  linarith

/-! ## 4. Reducing the cross-member NULLITY obligation

`NULLITY` asks for an equality between the canonical primes of two *distinct*
members.  The following theorem discharges the two-member part of that
obligation using nothing but `T1`'s own uniqueness clause, leaving a strictly
one-member statement: that `z`'s canonical prime happens to lie in `w`'s cell.

This is a reduction, not a proof of `NULLITY`.  The residual hypothesis
`OVERLAP-MEMBERSHIP` is exactly what the cross-member phase law of
`Tower/SameHeightGridAlignment.lean` makes plausible but does not establish. -/

/-- **The reduction.**  If the canonical prime of `z` lies in the terminal cell
of `w`, then the two members carry the *same* canonical prime.

No hypothesis relates `z` and `w`: `T1`'s uniqueness on `w`'s own cell does all
the work.  In particular this is not a same-height statement, so it cannot
smuggle in the conclusion. -/
theorem c3_eq_of_mem_other_cell
    (z w : TUpperNonTrivialZetaZero)
    (hlow : P.contactMinus w < (P.c3 hT1 z : ℝ))
    (hhigh : (P.c3 hT1 z : ℝ) ≤ P.contactPlus w) :
    P.c3 hT1 z = P.c3 hT1 w :=
  P.c3_unique hT1 w (P.c3_prime hT1 z) hlow hhigh

/-- `OVERLAP-MEMBERSHIP`, named so that no downstream module can receive it
silently.  It is the exact residue of `NULLITY` after the reduction above, and
it is strictly more upstream: it speaks of one member's prime and one member's
cell, never of an equality between two members. -/
def POverlapMembership : Prop :=
  ∀ z w : TUpperNonTrivialZetaZero,
    rZeroHeight z.1 = rZeroHeight w.1 →
      P.contactMinus w < (P.c3 hT1 z : ℝ) ∧ (P.c3 hT1 z : ℝ) ≤ P.contactPlus w

/-- **`OVERLAP-MEMBERSHIP` implies the `NULLITY` projection of `T2-REL`.**

The conclusion is stated on equal heights, which is exactly the regime in which
`NULLITY` is asked, and the proof consumes no order, no nullity token, no
absence of an OFF zero, and no `RiemannHypothesis`. -/
theorem sameHeight_c3_eq_of_overlapMembership
    (hOverlap : P.POverlapMembership hT1)
    (z w : TUpperNonTrivialZetaZero)
    (hHeight : rZeroHeight z.1 = rZeroHeight w.1) :
    P.c3 hT1 z = P.c3 hT1 w :=
  let h := hOverlap z w hHeight
  P.c3_eq_of_mem_other_cell hT1 z w h.1 h.2

/-- Converse direction: if equal-height members already have the same C3,
then that common C3 lies in each member's own cell by T1.  Therefore
`POverlapMembership` is not a strictly weaker residue than same-height C3
equality once T1 is fixed. -/
theorem overlapMembership_of_sameHeight_c3_eq
    (hEq :
      ∀ z w : TUpperNonTrivialZetaZero,
        rZeroHeight z.1 = rZeroHeight w.1 →
          P.c3 hT1 z = P.c3 hT1 w) :
    P.POverlapMembership hT1 := by
  intro z w hHeight
  have hMem := P.c3_mem_cell hT1 w
  have hZW := hEq z w hHeight
  rw [hZW]
  exact hMem

/-- Under T1, OVERLAP-MEMBERSHIP is exactly equivalent to equal-height C3
equality.  It is therefore a reformulation of the NULLITY residue, not a
strict reduction of its logical strength. -/
theorem overlapMembership_iff_sameHeight_c3_eq :
    P.POverlapMembership hT1 ↔
      ∀ z w : TUpperNonTrivialZetaZero,
        rZeroHeight z.1 = rZeroHeight w.1 →
          P.c3 hT1 z = P.c3 hT1 w := by
  constructor
  · intro hOverlap z w hHeight
    exact P.sameHeight_c3_eq_of_overlapMembership hT1 hOverlap z w hHeight
  · intro hEq
    exact P.overlapMembership_of_sameHeight_c3_eq hT1 hEq

/-! ## 5. Surface audit -/

#check @prime_lt_c3_le_contactMinus
#check @contactPlus_lt_of_c3_lt_prime
#check @exp_pi_div_height_le_cellRatio
#check @prime_neighbourhood_gap_lower_bound
#check @c3_eq_of_mem_other_cell
#check @POverlapMembership
#check @sameHeight_c3_eq_of_overlapMembership
#check @overlapMembership_of_sameHeight_c3_eq
#check @overlapMembership_iff_sameHeight_c3_eq

end TCanonicalStateProducer

end RHV2Fresh
