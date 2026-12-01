/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV5Fresh.Tower.GrammarJump
import RHV5Fresh.Off.StateSeparation

/-!
# Même hauteur, même barreau : les deux cellules pointent le même premier

Deux membres `z`, `w` de même hauteur `T` (`z` antérieur : `β_z < β_w`) lus au
**même barreau** `k` ont deux contacts supérieurs `C⁺(w) < C⁺(z)` séparés, en
logarithme, de `(φ_z − φ_w)/T ≤ (β_w − β_z)/T²`. Le comptage au contact
supérieur donne donc `π(C⁺(w)) ≤ π(C⁺(z))`, avec égalité **exactement** quand
aucun premier ne tombe dans la fenêtre `(C⁺(w), C⁺(z)]`. En cas d'égalité, les
deux cellules pointent le même premier (même place, même premier gauche, même
ancre suivante).

Mesuré sur la ligne (`same_height_twin.py`, 200 zéros, β_w ∈ {0.1,…,0.9}) :
égalité 200/200, fenêtre `|C⁺(z) − C⁺(w)| ≤ 0.0054`.

Sur la chaîne de comptage, l'état du membre suivant n'est jamais au même
barreau (`thm_sameHeight_chain_notSameRung`) : ici on lit ce qui se passe **si**
le second est pris au même barreau, sans supposer que ce soit sa cellule.
-/

namespace RHV5Fresh
open RHV3Lean

/-! ## 1. `arctan` est 1-lipschitzienne -/

theorem thm_arctan_lipschitz : LipschitzWith 1 Real.arctan := by
  apply lipschitzWith_of_nnnorm_deriv_le Real.differentiable_arctan
  intro x
  rw [Real.deriv_arctan]
  simp only
  rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs, NNReal.coe_one,
    abs_of_nonneg (by positivity), div_le_one (by positivity)]
  nlinarith [sq_nonneg x]

theorem thm_arctan_sub_le {a b : ℝ} (h : b ≤ a) :
    Real.arctan a - Real.arctan b ≤ a - b := by
  have := thm_arctan_lipschitz.dist_le_mul a b
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at this
  have h2 : |a - b| = a - b := abs_of_nonneg (by linarith)
  rw [h2] at this
  exact le_trans (le_abs_self _) this

/-! ## 2. La fenêtre entre les deux contacts supérieurs à même barreau -/

/-- `φ_z − φ_w ≤ (β_w − β_z)/T` à même hauteur. -/
theorem thm_sameHeight_phase_diff_le {z w : TUpperNonTrivialZetaZero}
    (hprec : PZeroMemberPrecedes z.1 w.1) (hH : rZeroHeight w.1 = rZeroHeight z.1) :
    (trueTowerOf z).phase - (trueTowerOf w).phase ≤
      (rZeroRadialPosition w.1 - rZeroRadialPosition z.1) / rZeroHeight z.1 := by
  rcases (thm_zeroMemberPrecedes_iff_height_radial_lex z.1 w.1).mp hprec with hlt | ⟨_, hrad⟩
  · exact absurd hH (ne_of_gt hlt)
  have hT := thm_trueMember_height_positive z
  have hβz := thm_zeroRadialPosition_positive z.1
  have hβw := thm_zeroRadialPosition_positive w.1
  rw [thm_trueTower_phase, thm_trueTower_phase, hH]
  have hz : rZeroHeight z.1 / rZeroRadialPosition z.1 =
      (rZeroRadialPosition z.1 / rZeroHeight z.1)⁻¹ := by rw [inv_div]
  have hw : rZeroHeight z.1 / rZeroRadialPosition w.1 =
      (rZeroRadialPosition w.1 / rZeroHeight z.1)⁻¹ := by rw [inv_div]
  rw [hz, hw, Real.arctan_inv_of_pos (div_pos hβz hT), Real.arctan_inv_of_pos (div_pos hβw hT)]
  have := thm_arctan_sub_le (a := rZeroRadialPosition w.1 / rZeroHeight z.1)
    (b := rZeroRadialPosition z.1 / rZeroHeight z.1)
    (div_le_div_of_nonneg_right hrad.le hT.le)
  rw [← sub_div] at this
  linarith

/-- Largeur logarithmique de la fenêtre : `log C⁺(z) − log C⁺(w) ≤ (β_w − β_z)/T²`. -/
theorem thm_sameHeight_sameRung_logWindow_le {z w : TUpperNonTrivialZetaZero}
    (hprec : PZeroMemberPrecedes z.1 w.1) (hH : rZeroHeight w.1 = rZeroHeight z.1) (k : ℤ) :
    Real.log (contactPlusAt z k) - Real.log (contactPlusAt w k) ≤
      (rZeroRadialPosition w.1 - rZeroRadialPosition z.1) / rZeroHeight z.1 ^ 2 := by
  have hT := thm_trueMember_height_positive z
  have hφ := thm_sameHeight_phase_diff_le hprec hH
  rw [thm_contactPlusAt_eq, thm_contactPlusAt_eq, Real.log_exp, Real.log_exp, hH, ← sub_div]
  have hnum : (trueTowerOf z).phase + ((k : ℝ) + 1) * Real.pi -
      ((trueTowerOf w).phase + ((k : ℝ) + 1) * Real.pi) =
      (trueTowerOf z).phase - (trueTowerOf w).phase := by ring
  rw [hnum, pow_two, ← div_div]
  exact div_le_div_of_nonneg_right hφ hT.le

/-! ## 3. Le comptage au contact supérieur, à même barreau -/

/-- `π(C⁺(w)) ≤ π(C⁺(z))` à même hauteur et même barreau. -/
theorem thm_sameHeight_sameRung_countedPlace_le {z w : TUpperNonTrivialZetaZero}
    (hprec : PZeroMemberPrecedes z.1 w.1) (hH : rZeroHeight w.1 = rZeroHeight z.1) (k : ℤ) :
    countedPlace (towerStateAt w k) ≤ countedPlace (towerStateAt z k) := by
  rw [thm_countedPlace_eq_edgeRank, thm_countedPlace_eq_edgeRank]
  unfold nEdgePrimeRank
  apply Nat.count_monotone
  apply Nat.succ_le_succ
  apply Nat.floor_le_floor
  exact (thm_sameHeight_contactPlus_lt hprec hH k).le

/-- **Critère exact d'égalité** : les deux comptages coïncident si et seulement si
le premier premier au-delà de `C⁺(w)` est aussi au-delà de `C⁺(z)`. -/
theorem thm_sameHeight_sameRung_countedPlace_eq_iff {z w : TUpperNonTrivialZetaZero}
    (hprec : PZeroMemberPrecedes z.1 w.1) (hH : rZeroHeight w.1 = rZeroHeight z.1) (k : ℤ) :
    countedPlace (towerStateAt w k) = countedPlace (towerStateAt z k) ↔
      contactPlusAt z k < (nextCountedAnchor (towerStateAt w k) : ℝ) := by
  have hle := thm_sameHeight_sameRung_countedPlace_le hprec hH k
  have hpos : (0 : ℝ) ≤ (towerStateAt z k).contactPlus := (towerStateAt z k).contactPlus_pos.le
  constructor
  · intro heq
    have h : countedPlace (towerStateAt z k) ≤ countedPlace (towerStateAt w k) := heq.ge
    rw [thm_countedPlace_eq_edgeRank (towerStateAt z k)] at h
    exact (thm_edgeRank_le_iff_lt_primeAtRank hpos _).mp h
  · intro hlt
    apply le_antisymm hle
    rw [thm_countedPlace_eq_edgeRank (towerStateAt z k)]
    exact (thm_edgeRank_le_iff_lt_primeAtRank hpos _).mpr hlt

/-- Forme « fenêtre vide » : égalité ⟺ aucun premier dans `(C⁺(w), C⁺(z)]`. -/
theorem thm_sameHeight_sameRung_countedPlace_eq_iff_noPrimeInWindow
    {z w : TUpperNonTrivialZetaZero}
    (hprec : PZeroMemberPrecedes z.1 w.1) (hH : rZeroHeight w.1 = rZeroHeight z.1) (k : ℤ) :
    countedPlace (towerStateAt w k) = countedPlace (towerStateAt z k) ↔
      ∀ p : ℕ, Nat.Prime p → contactPlusAt w k < p → contactPlusAt z k < p := by
  rw [thm_sameHeight_sameRung_countedPlace_eq_iff hprec hH k]
  constructor
  · intro hlt p hp hpw
    have hmin : nextCountedAnchor (towerStateAt w k) ≤ p :=
      thm_nextCountedAnchor_minimal (towerStateAt w k) hp hpw
    calc contactPlusAt z k < (nextCountedAnchor (towerStateAt w k) : ℝ) := hlt
      _ ≤ p := by exact_mod_cast hmin
  · intro h
    exact h _ (thm_primeAtRank_isPrime _) (thm_contactPlus_lt_nextCountedAnchor (towerStateAt w k))

/-! ## 4. Même place ⇒ même premier pointé, même ancre suivante -/

/-- Le premier pointé par un état : le plus grand premier `≤ C⁺` (premier gauche
de l'écart engagé). -/
noncomputable def pointedPrime {z : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z) : ℕ :=
  (engagedEvent S).leftPrime

theorem thm_sameHeight_sameRung_samePointedPrime {z w : TUpperNonTrivialZetaZero}
    (k : ℤ) (heq : countedPlace (towerStateAt w k) = countedPlace (towerStateAt z k)) :
    pointedPrime (towerStateAt w k) = pointedPrime (towerStateAt z k) ∧
      nextCountedAnchor (towerStateAt w k) = nextCountedAnchor (towerStateAt z k) := by
  unfold pointedPrime engagedEvent TPrimeGapEvent.leftPrime nextCountedAnchor
  simp only
  rw [heq]
  exact ⟨rfl, rfl⟩

/-! ## 5. Confrontation avec la chaîne -/

/-- Si l'état de chaîne du suivant était au même barreau que celui du précédent,
la place ne pourrait pas avancer : contradiction avec la chaîne. -/
theorem thm_sameHeight_sameRung_contradicts_chain {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1) (hH : rZeroHeight w.1 = rZeroHeight z.1)
    (hrung : chainAddress w = chainAddress z) : False := by
  have hlt : countedPlace (towerStateAt z (chainAddress z)) <
      countedPlace (towerStateAt w (chainAddress w)) :=
    thm_chain_countedPlace_strictMono hc
  have hle := thm_sameHeight_sameRung_countedPlace_le hc.1 hH (chainAddress z)
  rw [hrung] at hlt
  omega

end RHV5Fresh
