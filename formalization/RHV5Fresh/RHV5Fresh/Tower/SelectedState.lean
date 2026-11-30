/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV5Fresh.Bridge.CellExit
import RHV5Fresh.Global.M9Port

/-!
# Sélection canonique de la cellule par l'ancre première (correction de paradigme)

Le zéro `z = (β, T)` produit sa Tour complète. M9 fournit indépendamment l'ancre
`p = memberCanonicalAnchor z` (un vrai premier). La cellule pertinente est
l'unique barreau `k*` tel que `log I_{k*} ≤ log p < log I_{k*+1}` :

    k*(z) = ⌊(T·log p − arctan(T/β)) / π⌋

Aucune hypothèse : existence et unicité viennent de la partie entière. L'état
authentique canonique `selectedState z` est la paire `(I_{k*}, I_{k*+1})`, et
c'est un `TTrueHarmonicTowerState z` (T1 par largeur interne, T2 par
π-périodicité de `tan` depuis `β` et `T`).
-/

namespace RHV5Fresh
open RHV3Lean

/-- Ancre première du membre (M9), sous forme réelle. -/
noncomputable def memberAnchorReal (z : TUpperNonTrivialZetaZero) : ℝ :=
  (memberCanonicalAnchor z : ℝ)

theorem thm_memberAnchorReal_pos (z : TUpperNonTrivialZetaZero) :
    0 < memberAnchorReal z := by
  unfold memberAnchorReal
  exact_mod_cast (thm_M9_canonicalAnchor_isPrime z).pos

/-- Adresse canonique : barreau de la Tour de `z` contenant l'ancre `p`. -/
noncomputable def selectedAddress (z : TUpperNonTrivialZetaZero) : ℤ :=
  ⌊(rZeroHeight z.1 * Real.log (memberAnchorReal z) - (trueTowerOf z).phase) / Real.pi⌋

/-- **p ∈ cellule k\*** : l'ancre est entre les incidences `k*` et `k*+1`. -/
theorem thm_selectedCell_contains_anchor (z : TUpperNonTrivialZetaZero) :
    (trueTowerOf z).logIncidence (selectedAddress z) ≤ Real.log (memberAnchorReal z) ∧
      Real.log (memberAnchorReal z) < (trueTowerOf z).logIncidence (selectedAddress z + 1) := by
  have hT := thm_trueMember_height_positive z
  have hpi := Real.pi_pos
  set x := rZeroHeight z.1 * Real.log (memberAnchorReal z) - (trueTowerOf z).phase with hx
  have h1 : (⌊x / Real.pi⌋ : ℝ) ≤ x / Real.pi := Int.floor_le _
  have h2 : x / Real.pi < (⌊x / Real.pi⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have h1' := mul_le_mul_of_nonneg_right h1 hpi.le
  have h2' := mul_lt_mul_of_pos_right h2 hpi
  have hxpi : x / Real.pi * Real.pi = x := by field_simp
  rw [hxpi] at h1' h2'
  rw [(trueTowerOf z).logIncidence_eq, (trueTowerOf z).logIncidence_eq]
  unfold selectedAddress
  rw [← hx]
  constructor
  · rw [div_le_iff₀ hT]; linarith
  · rw [lt_div_iff₀ hT]; push_cast; linarith

/-- Unicité : toute adresse dont la cellule contient l'ancre est `k*`. -/
theorem thm_selectedAddress_unique (z : TUpperNonTrivialZetaZero) (k : ℤ)
    (hlo : (trueTowerOf z).logIncidence k ≤ Real.log (memberAnchorReal z))
    (hhi : Real.log (memberAnchorReal z) < (trueTowerOf z).logIncidence (k + 1)) :
    k = selectedAddress z := by
  have hT := thm_trueMember_height_positive z
  have hpi := Real.pi_pos
  rw [(trueTowerOf z).logIncidence_eq] at hlo hhi
  rw [div_le_iff₀ hT] at hlo
  rw [lt_div_iff₀ hT] at hhi
  push_cast at hhi
  unfold selectedAddress
  symm
  rw [Int.floor_eq_iff]
  constructor
  · rw [le_div_iff₀ hpi]; linarith
  · rw [div_lt_iff₀ hpi]; linarith

-- `towerStateAt` et `thm_towerStateAt_address` sont hébergés en amont dans
-- `Tower/StateAddress.lean` (P3 : la Tour et ses états précèdent toute ancre première).

/-- **État authentique canonique** : la cellule de la Tour de `z` qui contient
l'ancre M9. Aucune hypothèse, aucun choix. -/
noncomputable def selectedState (z : TUpperNonTrivialZetaZero) : TTrueHarmonicTowerState z :=
  towerStateAt z (selectedAddress z)

theorem thm_selectedState_address (z : TUpperNonTrivialZetaZero) :
    stateAddress (selectedState z) = selectedAddress z :=
  thm_towerStateAt_address z _

theorem thm_selectedState_contactMinus_le_anchor (z : TUpperNonTrivialZetaZero) :
    (selectedState z).contactMinus ≤ memberAnchorReal z := by
  have h := (thm_selectedCell_contains_anchor z).1
  have hpos := thm_memberAnchorReal_pos z
  change contactMinusAt z (selectedAddress z) ≤ _
  unfold contactMinusAt
  rw [(trueTowerOf z).incidence_eq]
  calc Real.exp ((trueTowerOf z).logIncidence (selectedAddress z))
      ≤ Real.exp (Real.log (memberAnchorReal z)) := Real.exp_le_exp.mpr h
    _ = memberAnchorReal z := Real.exp_log hpos

theorem thm_anchor_lt_selectedState_contactPlus (z : TUpperNonTrivialZetaZero) :
    memberAnchorReal z < (selectedState z).contactPlus := by
  have h := (thm_selectedCell_contains_anchor z).2
  have hpos := thm_memberAnchorReal_pos z
  change _ < contactPlusAt z (selectedAddress z)
  unfold contactPlusAt
  rw [(trueTowerOf z).incidence_eq]
  calc memberAnchorReal z = Real.exp (Real.log (memberAnchorReal z)) := (Real.exp_log hpos).symm
    _ < Real.exp ((trueTowerOf z).logIncidence (selectedAddress z + 1)) := Real.exp_lt_exp.mpr h

/-- **Traduction arithmétique exacte de la sortie de cellule canonique** :
si `b` sort de la cellule de `a`, l'ancre de `b` est au-delà du contact
supérieur de `a`, donc hors de la cellule `k*(a)`. -/
theorem thm_selected_cellExit_anchorBeyondCell
    (a b : TUpperNonTrivialZetaZero)
    (h : PCellExit (selectedState a) (selectedState b)) :
    (selectedState a).contactPlus < memberAnchorReal b :=
  lt_of_lt_of_le h (thm_selectedState_contactMinus_le_anchor b)

/-- Contraposée : si l'ancre de `b` tombe encore dans la cellule canonique de
`a`, la sortie de cellule canonique est fausse pour ce passage. -/
theorem thm_anchorInPreviousCell_noCellExit
    (a b : TUpperNonTrivialZetaZero)
    (hIn : memberAnchorReal b < (selectedState a).contactPlus) :
    ¬ PCellExit (selectedState a) (selectedState b) := by
  intro h
  exact absurd (thm_selected_cellExit_anchorBeyondCell a b h) (not_lt.mpr hIn.le)

/-- Forme canonique de la loi : `PCellExitLaw` restreinte aux états canoniques. -/
def PCanonicalCellExitLaw : Prop :=
  ∀ z w : TUpperNonTrivialZetaZero, PZeroMembersConsecutive z.1 w.1 →
    PCellExit (selectedState z) (selectedState w) ∧
      (rZeroHeight w.1 = rZeroHeight z.1 → PSameRung (selectedState z) (selectedState w))

theorem thm_canonicalLaw_implies_law (h : PCanonicalCellExitLaw) : PCellExitLaw :=
  fun z w hc => ⟨selectedState z, selectedState w, h z w hc⟩

/-- Sous la loi canonique, l'ancre du successeur n'est jamais dans la cellule
canonique du prédécesseur : c'est l'énoncé arithmétique testable. -/
theorem thm_canonicalLaw_anchorsSeparate (h : PCanonicalCellExitLaw)
    (z w : TUpperNonTrivialZetaZero) (hc : PZeroMembersConsecutive z.1 w.1) :
    (selectedState z).contactPlus < memberAnchorReal w :=
  thm_selected_cellExit_anchorBeyondCell z w (h z w hc).1

end RHV5Fresh
