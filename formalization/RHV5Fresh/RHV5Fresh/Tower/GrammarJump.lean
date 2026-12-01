/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV5Fresh.Tower.CountingChain
import RHV5Fresh.Prime.GapEvent

/-!
# Saut minimal imposé par la grammaire d'écarts

La grammaire primale est une grammaire d'écarts **avant**, 0-basée à partir de `2`
(`fnPrimeAtRank 0 = 2`, `nPrimeGap r = p(r+1) − p(r)`, premier écart `1`).

Le contact `C⁺` d'un état pointe la place `y = π(C⁺)` ; le plus grand premier
`≤ C⁺` est `p(y−1)` et l'écart engagé est `nPrimeGap (y−1) = p(y) − p(y−1)` :
il est déjà dans la grammaire, et il dit où se trouve `p(y)`, le premier premier
au-delà de `C⁺` (l'ancre du membre suivant).

Le **saut minimal** est `p(y) − C⁺ > 0`, borné par l'écart engagé. Sur un
passage consécutif, le contact `C⁺` du suivant avance d'au moins ce saut
(l'ancre du suivant est dans sa cellule), et l'ancre est reconstruite comme
`2 + Σ` des écarts précédents.

Tout est sans hypothèse.
-/

namespace RHV5Fresh
open RHV3Lean

/-! ## 1. Le premier de rang `y` est `2` plus la somme des `y` premiers écarts -/

theorem thm_primeAtRank_succ_eq_add_gap (r : ℕ) :
    fnPrimeAtRank (r + 1) = fnPrimeAtRank r + nPrimeGap r := by
  unfold nPrimeGap fnPrimeSuccessor
  have := thm_primeAtRank_lt_successor r
  unfold fnPrimeSuccessor at this
  omega

/-- **Partir de `2` et sommer les écarts** : `p(y) = 2 + Σ_{i<y} g(i)`. -/
theorem thm_primeAtRank_eq_two_add_sum_gaps (y : ℕ) :
    fnPrimeAtRank y = 2 + ∑ i ∈ Finset.range y, nPrimeGap i := by
  induction y with
  | zero => simp [thm_primeAtRank_zero_eq_two]
  | succ y ih =>
    rw [thm_primeAtRank_succ_eq_add_gap, Finset.sum_range_succ, ih]
    ring

/-! ## 2. L'écart engagé par `C⁺` -/

/-- La place comptée est non nulle dès que `2 ≤ C⁺`. -/
theorem thm_countedPlace_pos_of_two_le {z : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z) (h : (2 : ℝ) ≤ S.contactPlus) :
    0 < countedPlace S := by
  by_contra hnot
  have h0 : countedPlace S = 0 := by omega
  have hlt := thm_contactPlus_lt_nextCountedAnchor S
  unfold nextCountedAnchor at hlt
  rw [h0, thm_primeAtRank_zero_eq_two] at hlt
  push_cast at hlt
  linarith

/-- L'événement grammatical engagé par `C⁺` : l'écart avant dont le premier
gauche est le plus grand premier `≤ C⁺`. -/
noncomputable def engagedEvent {z : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z) : TPrimeGapEvent :=
  ⟨countedPlace S - 1⟩

theorem thm_engagedEvent_rightPrime {z : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z) (hpos : 0 < countedPlace S) :
    (engagedEvent S).rightPrime = nextCountedAnchor S := by
  unfold engagedEvent TPrimeGapEvent.rightPrime fnPrimeSuccessor nextCountedAnchor
  simp only
  congr 1
  omega

/-- Le premier gauche de l'écart engagé est déjà atteint par `C⁺` : `p(y−1) ≤ C⁺`. -/
theorem thm_engagedEvent_leftPrime_le {z : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z) (hpos : 0 < countedPlace S) :
    ((engagedEvent S).leftPrime : ℝ) ≤ S.contactPlus := by
  unfold engagedEvent TPrimeGapEvent.leftPrime
  simp only
  by_contra hnot
  have hlt : S.contactPlus < (fnPrimeAtRank (countedPlace S - 1) : ℝ) := not_le.mp hnot
  have := (thm_edgeRank_le_iff_lt_primeAtRank S.contactPlus_pos.le _).mpr hlt
  rw [← thm_countedPlace_eq_edgeRank] at this
  omega

/-- Le contact `C⁺` est strictement sous le premier droit de l'écart engagé. -/
theorem thm_contactPlus_lt_engagedEvent_rightPrime {z : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z) (hpos : 0 < countedPlace S) :
    S.contactPlus < ((engagedEvent S).rightPrime : ℝ) := by
  rw [thm_engagedEvent_rightPrime S hpos]
  exact thm_contactPlus_lt_nextCountedAnchor S

/-! ## 3. Le saut minimal -/

/-- **Saut minimal** : distance du contact `C⁺` au premier premier au-delà. -/
noncomputable def minimalJump {z : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z) : ℝ :=
  (nextCountedAnchor S : ℝ) - S.contactPlus

theorem thm_minimalJump_pos {z : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z) : 0 < minimalJump S := by
  unfold minimalJump
  linarith [thm_contactPlus_lt_nextCountedAnchor S]

/-- Le saut minimal est borné par l'écart engagé, lu dans la grammaire. -/
theorem thm_minimalJump_le_engagedGap {z : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z) (hpos : 0 < countedPlace S) :
    minimalJump S ≤ ((engagedEvent S).gap : ℝ) := by
  unfold minimalJump TPrimeGapEvent.gap
  rw [Nat.cast_sub (thm_gapEvent_left_lt_right _).le, thm_engagedEvent_rightPrime S hpos]
  linarith [thm_engagedEvent_leftPrime_le S hpos]

/-! ## 4. Sur la chaîne : le contact avance d'au moins le saut minimal -/

theorem thm_chain_two_le_contactPlus (z : TUpperNonTrivialZetaZero) :
    (2 : ℝ) ≤ (chainState z).contactPlus := by
  have h2 : (2 : ℝ) ≤ (countingAnchor z : ℝ) := by
    exact_mod_cast (thm_countingAnchor_prime z).two_le
  linarith [(thm_chain_anchor_in_cell z).2]

theorem thm_chain_countedPlace_pos (z : TUpperNonTrivialZetaZero) :
    0 < countedPlace (chainState z) :=
  thm_countedPlace_pos_of_two_le _ (thm_chain_two_le_contactPlus z)

/-- Sur un passage consécutif, le saut minimal est `q(w) − C⁺(z)`. -/
theorem thm_chain_minimalJump_eq {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1) :
    minimalJump (chainState z) = (countingAnchor w : ℝ) - (chainState z).contactPlus := by
  unfold minimalJump
  rw [thm_countingAnchor_of_consecutive hc]

/-- L'ancre du suivant est le premier droit de l'écart engagé par `C⁺(z)`. -/
theorem thm_chain_engagedEvent_rightPrime {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1) :
    (engagedEvent (chainState z)).rightPrime = countingAnchor w := by
  rw [thm_engagedEvent_rightPrime _ (thm_chain_countedPlace_pos z),
    thm_countingAnchor_of_consecutive hc]

/-- **Le contact `C⁺` du suivant avance d'au moins le saut minimal** :
`C⁺(z) + J(z) ≤ C⁺(w)`. -/
theorem thm_chain_contactPlus_advance {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1) :
    (chainState z).contactPlus + minimalJump (chainState z) ≤ (chainState w).contactPlus := by
  rw [thm_chain_minimalJump_eq hc]
  linarith [(thm_chain_anchor_in_cell w).2]

/-- Forme différentielle : `C⁺(w) − C⁺(z) ≥ J(z) > 0`. -/
theorem thm_chain_contactPlus_diff_ge_minimalJump {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1) :
    minimalJump (chainState z) ≤ (chainState w).contactPlus - (chainState z).contactPlus := by
  linarith [thm_chain_contactPlus_advance hc]

/-- Le saut minimal d'un passage est borné par l'écart engagé. -/
theorem thm_chain_minimalJump_le_engagedGap (z : TUpperNonTrivialZetaZero) :
    minimalJump (chainState z) ≤ ((engagedEvent (chainState z)).gap : ℝ) :=
  thm_minimalJump_le_engagedGap _ (thm_chain_countedPlace_pos z)

/-! ## 5. L'ancre reconstruite depuis `2` par la somme des écarts -/

/-- `q(z) = 2 + Σ_{i<rang(q(z))} g(i)`. -/
theorem thm_countingAnchor_eq_two_add_sum_gaps (z : TUpperNonTrivialZetaZero) :
    countingAnchor z =
      2 + ∑ i ∈ Finset.range (Nat.count Nat.Prime (countingAnchor z)), nPrimeGap i := by
  rw [← thm_primeAtRank_eq_two_add_sum_gaps, thm_chain_anchor_eq_primeAtRank]

/-- Sur un passage consécutif : `q(w) = 2 + Σ_{i<y(z)} g(i)` avec `y(z) = π(C⁺(z))`. -/
theorem thm_chain_next_anchor_eq_two_add_sum_gaps {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1) :
    countingAnchor w = 2 + ∑ i ∈ Finset.range (countedPlace (chainState z)), nPrimeGap i := by
  rw [thm_countingAnchor_eq_two_add_sum_gaps w, thm_chain_rank_succ hc]

end RHV5Fresh
