/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV5Fresh.Off.SameHeightTowerShift
import RHV5Fresh.Off.ExactMirrorDisplacement
import RHV5Fresh.Event.ExpectedMinimum
import RHV5Fresh.Event.SameEventRaccord

/-!
# Le sens s'inverse au miroir — orientation des deux Tours d'une paire de même hauteur

Fait signalé (2026-09-19) : « du fait du miroir, le sens s'inverse ». Les deux Tours d'une
paire OFF ne sont pas `Cell_k(β)` puis `Cell_{k+1}(1−β)` (la seconde cherchant *vers
l'avant*) : au même étage `k` elles donnent deux cellules décalées **en sens miroir**,

```
[log C⁻, log C⁺]   et   [log C⁻ + Δ, log C⁺ + Δ],   |Δ| < π/(2T)
```

(`thm_mirror_sameStage_cells_overlap`)

et ce module fixe le **signe** de `Δ` ainsi que sa borne exacte :

* `Δ(z) < 0 ⟺ β(z) < 1/2` et `Δ(z*) = −Δ(z)` (§1) ;
* dans l'ordre de `Z⁺` (hauteur puis position radiale), le **second** membre d'une paire de
  même hauteur est toujours celui qui est **en retrait** : `C^±(b,k) < C^±(a,k)` à tout
  étage, et `−1/T² < log C^±(b,k) − log C^±(a,k) < 0` (§2) ;
* conséquence : à tout étage, la seconde Tour **ne peut rien atteindre au-delà de
  `C⁺(a,k)`** ; les seuls points qu'elle gagne sont dans une bande de largeur `< 1/T²`
  **sous** `C⁻(a,k)` ; les seuls points qu'elle perd sont dans une bande `< 1/T²` sous
  `C⁺(a,k)` (§3) ;
* sur le passage consécutif `(a,b)` de même hauteur : si `p(n(a)+1) > C⁺(canonique a)`
  (cas singleton), alors `p(n(a)+1)` est **hors** de toute cellule de `b` d'étage
  `≤ k*(a)` ; la place comptée par `b` à l'étage de `a` ne dépasse jamais celle de `a` (§4).

Aucune `Prop`, aucune loi, aucun terminal. §5 donne la portée exacte : la lecture de `b` à
l'étage de `a` ne peut contenir `Occ_MZ b` dans le cas singleton (théorème de portée à
hypothèses explicites, comme `thm_off_selector_scope`), et l'objet manquant reste l'étage
de la lecture de `b` (S7).
-/

namespace RHV5Fresh

open RHV3Lean

/-! ## 1. Le signe du déplacement miroir -/

/-- `Δ(z) < 0 ⟺ β < 1/2` : pour `β < 1/2` la Tour miroir est **en retrait**. -/
theorem thm_mirrorPhaseDisplacement_neg_iff (z : TUpperNonTrivialZetaZero) :
    mirrorPhaseDisplacement z < 0 ↔ rZeroRadialPosition z.1 < 1 / 2 := by
  have hT := thm_trueMember_height_positive z
  have hb := thm_zeroRadialPosition_positive z.1
  have hb' : 0 < 1 - rZeroRadialPosition z.1 := sub_pos.mpr (thm_zeroRadialPosition_lt_one z.1)
  unfold mirrorPhaseDisplacement
  rw [div_neg_iff]
  constructor
  · rintro (⟨_, h⟩ | ⟨h, _⟩)
    · exact absurd h (not_lt.mpr hT.le)
    · have h1 := Real.arctan_strictMono.lt_iff_lt.mp (sub_neg.mp h)
      rw [div_lt_div_iff_of_pos_left hT hb' hb] at h1
      linarith
  · intro h
    right
    refine ⟨?_, hT⟩
    rw [sub_neg]
    apply Real.arctan_strictMono
    rw [div_lt_div_iff_of_pos_left hT hb' hb]
    linarith

theorem thm_mirrorPhaseDisplacement_pos_iff (z : TUpperNonTrivialZetaZero) :
    0 < mirrorPhaseDisplacement z ↔ 1 / 2 < rZeroRadialPosition z.1 := by
  have hT := thm_trueMember_height_positive z
  have hb := thm_zeroRadialPosition_positive z.1
  have hb' : 0 < 1 - rZeroRadialPosition z.1 := sub_pos.mpr (thm_zeroRadialPosition_lt_one z.1)
  unfold mirrorPhaseDisplacement
  rw [div_pos_iff]
  constructor
  · rintro (⟨h, _⟩ | ⟨_, h⟩)
    · have h1 := Real.arctan_strictMono.lt_iff_lt.mp (sub_pos.mp h)
      rw [div_lt_div_iff_of_pos_left hT hb hb'] at h1
      linarith
    · exact absurd h (not_lt.mpr hT.le)
  · intro h
    left
    refine ⟨?_, hT⟩
    rw [sub_pos]
    apply Real.arctan_strictMono
    rw [div_lt_div_iff_of_pos_left hT hb hb']
    linarith

/-- **Le sens s'inverse** : le déplacement du miroir du miroir est l'opposé. -/
theorem thm_mirrorPhaseDisplacement_antisymm (z : TUpperNonTrivialZetaZero) :
    mirrorPhaseDisplacement (zUpperMirrorZero z) = -mirrorPhaseDisplacement z := by
  unfold mirrorPhaseDisplacement
  change (Real.arctan (rZeroHeight (zMirrorZero z.1) / (1 - rZeroRadialPosition (zMirrorZero z.1)))
      - Real.arctan (rZeroHeight (zMirrorZero z.1) / rZeroRadialPosition (zMirrorZero z.1))) /
      rZeroHeight (zMirrorZero z.1) = _
  rw [thm_mirror_sameHeight, thm_mirror_radialPosition, sub_sub_cancel]
  ring

/-- Le déplacement miroir s'exprime sur les contacts : `Δ(z) = log C⁻(z*,k) − log C⁻(z,k)`. -/
theorem thm_mirrorPhaseDisplacement_eq_contactShift (z : TUpperNonTrivialZetaZero) (k : ℤ) :
    Real.log (contactMinusAt (zUpperMirrorZero z) k) - Real.log (contactMinusAt z k) =
      mirrorPhaseDisplacement z := by
  rw [← thm_mirror_sameStage_displacement_exact z k, thm_log_contactMinusAt,
    thm_log_contactMinusAt, (trueTowerOf _).logIncidence_eq, (trueTowerOf _).logIncidence_eq]

/-- **Borne exacte du déplacement miroir** : `|Δ| < 1/T²`, bien plus fin que `π/(2T)`. -/
theorem thm_mirrorPhaseDisplacement_abs_lt_inv_sq (z : TUpperNonTrivialZetaZero) :
    |mirrorPhaseDisplacement z| < 1 / rZeroHeight z.1 ^ 2 := by
  rw [← thm_mirrorPhaseDisplacement_eq_contactShift z 0]
  exact thm_sameRung_logShift_minus_lt_inv_sq z (zUpperMirrorZero z) (thm_mirror_sameHeight z.1) 0

/-! ## 2. Dans l'ordre de `Z⁺`, le second membre est en retrait -/

/-- Le décalage du postérieur est strictement négatif et `> −1/T²` (contact `C⁻`). -/
theorem thm_sameHeight_later_logShift_minus {z w : TUpperNonTrivialZetaZero}
    (hprec : PZeroMemberPrecedes z.1 w.1) (hH : rZeroHeight w.1 = rZeroHeight z.1) (k : ℤ) :
    -(1 / rZeroHeight z.1 ^ 2) < Real.log (contactMinusAt w k) - Real.log (contactMinusAt z k) ∧
      Real.log (contactMinusAt w k) - Real.log (contactMinusAt z k) < 0 := by
  have hT := thm_trueMember_height_positive z
  have hb := abs_lt.mp (thm_sameRung_logShift_minus_lt_inv_sq z w hH k)
  refine ⟨hb.1, ?_⟩
  rw [thm_sameRung_logShift_minus z w hH k]
  exact div_neg_of_neg_of_pos (sub_neg.mpr (thm_sameHeight_later_phase_lt hprec hH)) hT

/-- Le décalage du postérieur est strictement négatif et `> −1/T²` (contact `C⁺`). -/
theorem thm_sameHeight_later_logShift_plus {z w : TUpperNonTrivialZetaZero}
    (hprec : PZeroMemberPrecedes z.1 w.1) (hH : rZeroHeight w.1 = rZeroHeight z.1) (k : ℤ) :
    -(1 / rZeroHeight z.1 ^ 2) < Real.log (contactPlusAt w k) - Real.log (contactPlusAt z k) ∧
      Real.log (contactPlusAt w k) - Real.log (contactPlusAt z k) < 0 := by
  have hT := thm_trueMember_height_positive z
  have hb := abs_lt.mp (thm_sameRung_logShift_plus_lt_inv_sq z w hH k)
  refine ⟨hb.1, ?_⟩
  rw [thm_sameRung_logShift_plus z w hH k]
  exact div_neg_of_neg_of_pos (sub_neg.mpr (thm_sameHeight_later_phase_lt hprec hH)) hT

/-- À même hauteur et même étage, le `C⁻` du postérieur est strictement sous celui de
l'antérieur (pendant de `thm_sameHeight_contactPlus_lt`). -/
theorem thm_sameHeight_contactMinus_lt {z w : TUpperNonTrivialZetaZero}
    (hprec : PZeroMemberPrecedes z.1 w.1) (hH : rZeroHeight w.1 = rZeroHeight z.1) (k : ℤ) :
    contactMinusAt w k < contactMinusAt z k := by
  rw [← thm_contactPlusAt_pred, ← thm_contactPlusAt_pred]
  exact thm_sameHeight_contactPlus_lt hprec hH (k - 1)

/-- **Orientation** : à tout étage, les deux contacts du second sont sous ceux du premier. -/
theorem thm_sameHeight_later_behind {z w : TUpperNonTrivialZetaZero}
    (hprec : PZeroMemberPrecedes z.1 w.1) (hH : rZeroHeight w.1 = rZeroHeight z.1) (k : ℤ) :
    contactMinusAt w k < contactMinusAt z k ∧ contactPlusAt w k < contactPlusAt z k :=
  ⟨thm_sameHeight_contactMinus_lt hprec hH k, thm_sameHeight_contactPlus_lt hprec hH k⟩

/-! ## 3. Rien n'est atteint vers l'avant ; gain et perte dans des bandes `< 1/T²` -/

/-- **Aucune atteinte vers l'avant** : tout point au-delà de `C⁺(z,k)` est aussi au-delà de
`C⁺(w,k)`, et de `C⁺(w,j)` pour tout `j ≤ k`. -/
theorem thm_sameHeight_later_cannot_reach_forward {z w : TUpperNonTrivialZetaZero}
    (hprec : PZeroMemberPrecedes z.1 w.1) (hH : rZeroHeight w.1 = rZeroHeight z.1) (k : ℤ)
    {q : ℝ} (hq : contactPlusAt z k < q) {j : ℤ} (hj : j ≤ k) :
    contactPlusAt w j < q :=
  lt_of_le_of_lt (thm_contactPlusAt_mono w hj)
    (lt_trans (thm_sameHeight_contactPlus_lt hprec hH k) hq)

/-- **Gain vers l'arrière seulement** : un point de la cellule de `w` à l'étage `k` qui n'est
pas dans celle de `z` est sous `C⁻(z,k)`, à moins de `1/T²` en logarithme. -/
theorem thm_sameHeight_later_gain_backward {z w : TUpperNonTrivialZetaZero}
    (hprec : PZeroMemberPrecedes z.1 w.1) (hH : rZeroHeight w.1 = rZeroHeight z.1) (k : ℤ)
    {q : ℝ} (hw : contactMinusAt w k < q ∧ q ≤ contactPlusAt w k)
    (hz : ¬ (contactMinusAt z k < q ∧ q ≤ contactPlusAt z k)) :
    q ≤ contactMinusAt z k ∧
      Real.log (contactMinusAt z k) - Real.log q < 1 / rZeroHeight z.1 ^ 2 := by
  have hq : 0 < q := lt_trans (thm_trueTower_incidence_positive w k) hw.1
  have hle : q ≤ contactMinusAt z k := by
    by_contra hnot
    exact hz ⟨lt_of_not_ge hnot,
      le_of_lt (lt_of_le_of_lt hw.2 (thm_sameHeight_contactPlus_lt hprec hH k))⟩
  refine ⟨hle, ?_⟩
  have h1 : Real.log (contactMinusAt w k) < Real.log q :=
    Real.log_lt_log (thm_trueTower_incidence_positive w k) hw.1
  have h2 := (thm_sameHeight_later_logShift_minus hprec hH k).1
  linarith

/-- **Perte au sommet seulement** : un point de la cellule de `z` à l'étage `k` perdu par
celle de `w` est au-dessus de `C⁺(w,k)`, à moins de `1/T²` sous `C⁺(z,k)`. -/
theorem thm_sameHeight_later_loss_top {z w : TUpperNonTrivialZetaZero}
    (hprec : PZeroMemberPrecedes z.1 w.1) (hH : rZeroHeight w.1 = rZeroHeight z.1) (k : ℤ)
    {q : ℝ} (hz : contactMinusAt z k < q ∧ q ≤ contactPlusAt z k)
    (hw : ¬ (contactMinusAt w k < q ∧ q ≤ contactPlusAt w k)) :
    contactPlusAt w k < q ∧
      Real.log (contactPlusAt z k) - Real.log q < 1 / rZeroHeight z.1 ^ 2 := by
  have hq : 0 < q := lt_trans (thm_trueTower_incidence_positive z k) hz.1
  have hlt : contactPlusAt w k < q := by
    by_contra hnot
    exact hw ⟨lt_trans (thm_sameHeight_contactMinus_lt hprec hH k) hz.1, le_of_not_gt hnot⟩
  refine ⟨hlt, ?_⟩
  have h1 : Real.log q ≤ Real.log (contactPlusAt z k) := Real.log_le_log hq hz.2
  have h1' : Real.log (contactPlusAt w k) < Real.log q :=
    Real.log_lt_log (thm_trueTower_incidence_positive w (k + 1)) hlt
  have h2 := (thm_sameHeight_later_logShift_plus hprec hH k).1
  linarith

/-! ## 4. Le premier suivant à l'étage de `a`, sur le passage consécutif de même hauteur -/

theorem thm_canonicalState_contactPlus_eq (z : TUpperNonTrivialZetaZero) :
    (canonicalState z).contactPlus = contactPlusAt z (canonicalAddress z) := rfl

/-- **Le premier suivant n'est pas atteint** : dans le cas singleton
(`p(n(a)+1) > C⁺(canonique a)`), `Occ_MZ b = p(n(a)+1)` est hors de toute cellule de `b`
d'étage `≤ k*(a)`. La seconde Tour, en retrait, ne l'atteint à aucun de ces étages. -/
theorem thm_sameHeight_nextPrime_unreachable_sameStage {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1) (hH : rZeroHeight w.1 = rZeroHeight z.1)
    (hsing : (canonicalState z).contactPlus < (memberMZOccurrence w : ℝ))
    {j : ℤ} (hj : j ≤ canonicalAddress z) :
    contactPlusAt w j < (memberMZOccurrence w : ℝ) := by
  rw [thm_canonicalState_contactPlus_eq] at hsing
  exact thm_sameHeight_later_cannot_reach_forward hc.1 hH _ hsing hj

/-- La place comptée par `b` à l'étage canonique de `a` ne dépasse jamais celle de `a`. -/
theorem thm_sameHeight_sameStage_countedPlace_le {z w : TUpperNonTrivialZetaZero}
    (hprec : PZeroMemberPrecedes z.1 w.1) (hH : rZeroHeight w.1 = rZeroHeight z.1) :
    countedPlace (towerStateAt w (canonicalAddress z)) ≤ countedPlace (canonicalState z) := by
  rw [thm_countedPlace_towerStateAt, thm_canonicalState_def, thm_countedPlace_towerStateAt]
  unfold nEdgePrimeRank
  exact Nat.count_monotone Nat.Prime
    (Nat.succ_le_succ (Nat.floor_mono (le_of_lt (thm_sameHeight_contactPlus_lt hprec hH _))))

/-- **Constat en sens inversé sur la paire OFF.** -/
theorem thm_offPair_reversed_sense (z : TUpperNonTrivialZetaZero)
    (hOff : PIsOffCriticalLine z.1) :
    ∃ a b : TUpperNonTrivialZetaZero,
      PZeroMembersConsecutive a.1 b.1 ∧ rZeroHeight b.1 = rZeroHeight a.1 ∧
      memberMZOccurrence b = fnPrimeSuccessor (nZeroSourceIndex a.1) ∧
      (∀ k : ℤ, contactMinusAt b k < contactMinusAt a k ∧ contactPlusAt b k < contactPlusAt a k) ∧
      (∀ k : ℤ, -(1 / rZeroHeight a.1 ^ 2) <
          Real.log (contactPlusAt b k) - Real.log (contactPlusAt a k) ∧
        Real.log (contactPlusAt b k) - Real.log (contactPlusAt a k) < 0) ∧
      ((canonicalState a).contactPlus < (memberMZOccurrence b : ℝ) →
        ∀ j : ℤ, j ≤ canonicalAddress a → contactPlusAt b j < (memberMZOccurrence b : ℝ)) ∧
      countedPlace (towerStateAt b (canonicalAddress a)) ≤ countedPlace (canonicalState a) := by
  obtain ⟨a, b, hab, haH, hbH, -, -, -, -⟩ := thm_M1_offPair_defect_succ z hOff
  have hH : rZeroHeight b.1 = rZeroHeight a.1 := hbH.trans haH.symm
  exact ⟨a, b, hab, hH, thm_passage_occurrence_succ hab,
    fun k => thm_sameHeight_later_behind hab.1 hH k,
    fun k => thm_sameHeight_later_logShift_plus hab.1 hH k,
    fun hsing j hj => thm_sameHeight_nextPrime_unreachable_sameStage hab hH hsing hj,
    thm_sameHeight_sameStage_countedPlace_le hab.1 hH⟩

/-! ## 5. Portée : lecture de `b` à l'étage de `a` -/

/-- **Portée (cas singleton).** Si la lecture de `b` se fait à un étage `≤ k*(a)` et que
`Occ_MZ b` y est lu, alors contradiction — dès que `p(n(a)+1) > C⁺(canonique a)`.
Théorème de portée à hypothèses explicites (comme `thm_off_selector_scope`) : l'étage de la
lecture de `b` n'est pas produit ici (objet S7), il est une hypothèse. -/
theorem thm_sameHeight_sameStage_reading_singleton_false {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1) (hH : rZeroHeight w.1 = rZeroHeight z.1)
    (hsing : (canonicalState z).contactPlus < (memberMZOccurrence w : ℝ))
    {j : ℤ} (hj : j ≤ canonicalAddress z)
    (hread : (memberMZOccurrence w : ℝ) ≤ contactPlusAt w j) : False :=
  absurd hread (not_le.mpr (thm_sameHeight_nextPrime_unreachable_sameStage hc hH hsing hj))

/-- **Portée (cas pluriel).** Si `p(n(a)+1)` est dans la cellule canonique de `a` hors de la
bande supérieure `< 1/T²` sous `C⁺(a)`, la cellule de `b` à l'étage `k*(a)` contient
`Occ_MZ b`. Aucune contradiction géométrique dans ce cas. -/
theorem thm_sameHeight_sameStage_reading_plural_consistent {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1) (hH : rZeroHeight w.1 = rZeroHeight z.1)
    (hband : Real.log (memberMZOccurrence w : ℝ) + 1 / rZeroHeight z.1 ^ 2 ≤
      Real.log (canonicalState z).contactPlus) :
    contactMinusAt w (canonicalAddress z) < (memberMZOccurrence w : ℝ) ∧
      (memberMZOccurrence w : ℝ) ≤ contactPlusAt w (canonicalAddress z) := by
  have hq : (0 : ℝ) < memberMZOccurrence w := by exact_mod_cast thm_memberOccurrence_pos w
  rw [thm_canonicalState_contactPlus_eq] at hband
  refine ⟨?_, ?_⟩
  · have h1 : (memberMZOccurrence z : ℝ) < memberMZOccurrence w := by
      exact_mod_cast thm_passage_occurrence_lt hc
    have h2 := (thm_canonicalState_contains_occurrence z).1
    change contactMinusAt z (canonicalAddress z) < _ at h2
    exact lt_trans (thm_sameHeight_contactMinus_lt hc.1 hH _) (lt_trans h2 h1)
  · have hp := abs_lt.mp (thm_sameRung_logShift_plus_lt_inv_sq z w hH (canonicalAddress z))
    have : Real.log (memberMZOccurrence w : ℝ) ≤
        Real.log (contactPlusAt w (canonicalAddress z)) := by
      linarith [hp.1]
    exact (Real.log_le_log_iff hq (thm_trueTower_incidence_positive w _)).mp this

end RHV5Fresh
