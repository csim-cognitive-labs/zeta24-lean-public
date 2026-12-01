/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV5Fresh.Prime.ContactProgression
import RHV5Fresh.Tower.TowerOfTrueZero
import RHV3Lean.Objects.CountingRigidity
import RHV3Lean.Objects.PrimeGapGrammar

namespace RHV5Fresh
open RHV3Lean

-- ============================================================================
-- P1-P7: MEMBER PROJECTION CHAIN
-- (Tower → Authentic Contacts → Counting → Member Rank)
-- ============================================================================

/-- P1: Every genuine zero carries an intrinsic, complete tower. -/
theorem thm_p1_trueTower (z : TUpperNonTrivialZetaZero) :
    ∃ tower : TRHV4TrueTower z, tower = trueTowerOf z :=
  ⟨trueTowerOf z, rfl⟩

/-- P2--P3 corrected: the authentic cell at an explicit Tower address `k`,
built directly from the already-parametric contacts `contactMinusAt`/
`contactPlusAt`. No address is privileged as "the" authentic state: the
previous `authenticTowerState := betaTContactState` silently substituted the
deprecated `k=0` control pair (see `AuthenticContacts.lean` and
`TowerOfTrueZero.lean` headers) under a misleading "authentic" name. -/
noncomputable def authenticCell (z : TUpperNonTrivialZetaZero) (k : ℤ) :
    TAlgebraicInterval where
  rLeftEndpoint := contactMinusAt z k
  rRightEndpoint := contactPlusAt z k
  hLeftPositive := thm_contactMinusAt_positive z k
  hOrdered := thm_contactAt_ordered z k

/-- P3: The two contacts at address `k` are the endpoints of that cell. -/
theorem thm_p3_authenticContacts (z : TUpperNonTrivialZetaZero) (k : ℤ) :
    contactMinusAt z k = (authenticCell z k).rLeftEndpoint ∧
    contactPlusAt z k = (authenticCell z k).rRightEndpoint :=
  ⟨rfl, rfl⟩

/-- P4: The cell at address `k` preserves the tower width π/T, for every `k`
(not only `k=0`). -/
theorem thm_p4_cellWidth (z : TUpperNonTrivialZetaZero) (k : ℤ) :
    Real.log (authenticCell z k).rRightEndpoint -
      Real.log (authenticCell z k).rLeftEndpoint =
      Real.pi / rZeroHeight z.1 :=
  thm_contactAt_consecutive_logWidth z k

-- ============================================================================
-- BLOCK PROGRESSION: exact prime-counting block read at each Tower address.
-- This is the mechanism already proved unconditionally in
-- RHV3Lean.Objects.CountingRigidity, applied directly to the parametric cell
-- `authenticCell z k`. It produces NO individual zero↔prime correspondence
-- and NO log(prime): only the two edge ranks and the exact (possibly plural,
-- possibly zero) cardinality of the prime block found in that cell.
-- `memberGrammarRank` / `nZeroSourceIndex` are NOT used anywhere below.
-- ============================================================================

/-- Rank read at the left edge of the cell at address `k`. -/
noncomputable def blockLeftRank (z : TUpperNonTrivialZetaZero) (k : ℤ) : ℕ :=
  nCellLeftEdgeRank (authenticCell z k)

/-- Rank read at the right edge of the cell at address `k`. -/
noncomputable def blockRightRank (z : TUpperNonTrivialZetaZero) (k : ℤ) : ℕ :=
  nCellRightEdgeRank (authenticCell z k)

/-- Exact cardinality of the prime block found in the cell at address `k`. -/
noncomputable def blockCount (z : TUpperNonTrivialZetaZero) (k : ℤ) : ℕ :=
  nCellFoundCount (authenticCell z k)

/-- The block cardinality is exactly the difference of the two edge ranks
(direct instance of `thm_cellFoundCount_eq_edgeRankDifference`). -/
theorem thm_blockCount_eq_rankDifference (z : TUpperNonTrivialZetaZero) (k : ℤ) :
    blockCount z k = blockRightRank z k - blockLeftRank z k :=
  thm_cellFoundCount_eq_edgeRankDifference (authenticCell z k)

/-- Block progression within the same Tower: the right edge rank of the cell
at address `k` is exactly the left edge rank of the cell at address `k+1`,
because consecutive cells of the same Tower share their boundary incidence
(`contactPlusAt z k = contactMinusAt z (k+1)` definitionally). -/
theorem thm_block_rightRank_eq_nextLeftRank
    (z : TUpperNonTrivialZetaZero) (k : ℤ) :
    blockRightRank z k = blockLeftRank z (k + 1) := rfl

/-- Log-displacement between address `k` and address `k + d` (`d : ℕ`) within
the same Tower is exactly `d` quanta. Pure Tower geometry: no prime, no rank,
no `memberGrammarRank`. -/
theorem thm_authenticCell_progression_quanta
    (z : TUpperNonTrivialZetaZero) (k : ℤ) (d : ℕ) :
    Real.log (authenticCell z (k + (d : ℤ))).rLeftEndpoint -
      Real.log (authenticCell z k).rLeftEndpoint =
      (d : ℝ) * (Real.pi / rZeroHeight z.1) := by
  change Real.log (contactMinusAt z (k + (d : ℤ))) -
      Real.log (contactMinusAt z k) = (d : ℝ) * (Real.pi / rZeroHeight z.1)
  unfold contactMinusAt
  rw [(trueTowerOf z).incidence_eq, (trueTowerOf z).incidence_eq,
    Real.log_exp, Real.log_exp]
  have h := thm_trueTower_ringJump_logWidth z k (k + (d : ℤ))
  have hcast : ((↑(k + (d : ℤ)) : ℝ) - (↑k : ℝ)) = (d : ℝ) := by push_cast; ring
  rw [hcast] at h
  exact h

/-- Whenever at least one address is traversed (`d ≥ 1`) within the same
Tower, the log-displacement reaches at least one full quantum `π/T`. This is
the exact "franchissement d'au moins un quantum" fact for same-Tower address
progression, with `d` the explicit number of quanta traversed. -/
theorem thm_authenticCell_progression_ge_quantum
    (z : TUpperNonTrivialZetaZero) (k : ℤ) (d : ℕ) (hd : 1 ≤ d) :
    Real.pi / rZeroHeight z.1 ≤
      Real.log (authenticCell z (k + (d : ℤ))).rLeftEndpoint -
        Real.log (authenticCell z k).rLeftEndpoint := by
  rw [thm_authenticCell_progression_quanta z k d]
  have hQuant_pos : 0 < Real.pi / rZeroHeight z.1 :=
    div_pos Real.pi_pos (thm_trueMember_height_positive z)
  have hcast : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  nlinarith [hQuant_pos, hcast]

/-- P5: The counting rigidity determines the member's grammar rank. -/
theorem thm_p5_memberRank (z : TUpperNonTrivialZetaZero) :
    memberGrammarRank z = nZeroSourceIndex z.1 := rfl

/-- P6-P7: The authentic member occurrence is its M9 canonical anchor. -/
theorem thm_p6_p7_canonicalOccurrence (z : TUpperNonTrivialZetaZero) :
    memberCanonicalAnchor z = fnPrimeAtRank (memberGrammarRank z) :=
  thm_M9_canonicalAnchor_eq_primeAtZeroSourceIndex z

-- ============================================================================
-- P8-P9: M9 GUARANTEES RANK ORDERING (Variable Jumps Allowed)
-- ============================================================================

/-- P8-P9: For consecutive authentic members, M9 ensures rank strictly increases. -/
theorem thm_authenticPair_rankIncreases
    (z w : TUpperNonTrivialZetaZero)
    (hConsecutive : PZeroMembersConsecutive z.1 w.1) :
    memberGrammarRank z < memberGrammarRank w := by
  have h_le := thm_memberGrammarRank_succ_of_passage_lower_bound
    ⟨z.1, w.1, hConsecutive⟩ z.2 w.2
  exact Nat.lt_of_succ_le h_le

-- ============================================================================
-- PC3INCREASING: CANONICAL PRIME ORDERING
-- (Direct consequence of rank increase and fnPrimeAtRank monotonicity)
-- ============================================================================

/-- PC3Increasing: Canonical anchors strictly increase for authentic consecutive
    members. This follows directly from rank increase (P8-P9) and the fact that
    fnPrimeAtRank is strictly monotone. -/
theorem thm_pc3Increasing
    (z w : TUpperNonTrivialZetaZero)
    (hConsecutive : PZeroMembersConsecutive z.1 w.1) :
    memberCanonicalAnchor z < memberCanonicalAnchor w := by
  have hRankLt := thm_authenticPair_rankIncreases z w hConsecutive
  have hStrictMono := thm_primeAtRank_strictMono
  unfold memberCanonicalAnchor
  exact hStrictMono hRankLt

/-- Equivalently: the canonical anchor of the successor differs from that of the
    predecessor. -/
theorem thm_pc3Distinct
    (z w : TUpperNonTrivialZetaZero)
    (hConsecutive : PZeroMembersConsecutive z.1 w.1) :
    memberCanonicalAnchor z ≠ memberCanonicalAnchor w := by
  have h := thm_pc3Increasing z w hConsecutive
  omega

-- ============================================================================
-- NEXTEVENT: DISTINCT PRIME SELECTIONS (Grammar Advance)
-- ============================================================================

/-- The right event of z shares its right boundary with the left event of w:
    they delimit the same gap in the prime history (SAME EVENT relation). -/
theorem thm_sameEventBoundary
    (z w : TUpperNonTrivialZetaZero)
    (hConsecutive : PZeroMembersConsecutive z.1 w.1) :
    memberGrammarRightEvent z = memberGrammarLeftEvent w := by
  exact thm_memberGrammar_sameEvent_of_passage ⟨z.1, w.1, hConsecutive⟩ z.2 w.2

/-- The right event of w is strictly after the right event of z (rank increases).
    This means the successor exits the gap that bounds the predecessor. -/
theorem thm_nextEvent_strict_advance
    (z w : TUpperNonTrivialZetaZero)
    (hConsecutive : PZeroMembersConsecutive z.1 w.1) :
    (memberGrammarRightEvent z).rank < (memberGrammarRightEvent w).rank := by
  unfold memberGrammarRightEvent
  have hRankLt : memberGrammarRank z < memberGrammarRank w :=
    thm_authenticPair_rankIncreases z w hConsecutive
  exact hRankLt

-- ============================================================================
-- P10: AUTHENTIC PROGRESSION (Geometric Raccordement)
-- ============================================================================

/-- Grammar ordering: rank (not strict tower address) determines canonical order. -/
def GrammarNext (e eNext : TPrimeGapEvent) : Prop := e.rank < eNext.rank

def TowerSatisfiesNext (z w : TUpperNonTrivialZetaZero) : Prop :=
  GrammarNext (memberGrammarRightEvent z) (memberGrammarRightEvent w)

-- ============================================================================
-- Q1: Tower quantum (one maille width)
-- ============================================================================

/-- Q1: The tower quantum is the width of one complete cell. -/
noncomputable def towerQuantum (z : TUpperNonTrivialZetaZero) : ℝ :=
  Real.pi / rZeroHeight z.1

/-- Q1 verification. -/
theorem thm_towerQuantum_definition (z : TUpperNonTrivialZetaZero) :
    towerQuantum z = Real.pi / rZeroHeight z.1 := rfl

-- ============================================================================
-- P10 / P11 REMOVED (2026-09-17, master V2 "sortie de cellule").
-- The former P10 compared k=0 incidences and is refuted for every consecutive
-- passage (Diagnostics/P10Refutation.lean); its anchor-log variant compared a
-- prime gap to pi/T. The cell-exit raccord now lives on authentic states with
-- their internal address: Bridge/CellExit.lean (PCellExit, PSameRung,
-- PCellExitLaw) and Off/StateSeparation.lean. pi/T stays an internal same-Tower
-- width only (towerQuantum above).

-- ============================================================================
-- M9 COHERENCE: Grammar from Rank
-- ============================================================================

/-- M9 verification: independent member ranks satisfy the grammar relation. -/
theorem thm_authenticPair_mustSatisfyNext
    (z w : TUpperNonTrivialZetaZero)
    (hConsecutive : PZeroMembersConsecutive z.1 w.1) :
    TowerSatisfiesNext z w := by
  unfold TowerSatisfiesNext GrammarNext memberGrammarRightEvent
  exact thm_authenticPair_rankIncreases z w hConsecutive

end RHV5Fresh
