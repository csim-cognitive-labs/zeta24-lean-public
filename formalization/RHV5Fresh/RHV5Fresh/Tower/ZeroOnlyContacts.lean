/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV5Fresh.Tower.EffectiveContact

/-!
# Sélecteur zéro-only historique : première incidence non négative au-dessus de 2

Port exact de `RiemannHypothesisProof/RHV2TrueContacts.lean`, également présent
dans `RHV3Lean/Objects/CanonicalTrueTowerState.lean`. L'adresse est calculée
depuis le vrai zéro et la constante 2 ; elle n'est jamais une entrée.

Ce module prouve sélection déterministe et certification inverse. Le nom
`thresholdStateFromZero` ne revendique PAS le raccord à l'événement authentique
RHV5, ni aux contacts E45 localisés par pivot. Aucun de ces raccords ne découle
du seul seuil 2. Le span élémentaire est fixé à 1 par construction.
-/

namespace RHV5Fresh
open RHV3Lean

private noncomputable def contactThreshold (z : TUpperNonTrivialZetaZero) : ℝ :=
  (rTowerHeight z * Real.log 2 - rTowerPhase z) / Real.pi

private noncomputable def thresholdBranch (z : TUpperNonTrivialZetaZero) : ℤ :=
  (⌈max 0 (contactThreshold z)⌉₊ : ℕ)

/-- État calculé par la règle historique de seuil, sans donnée arithmétique. -/
noncomputable def thresholdStateFromZero (z : TUpperNonTrivialZetaZero) :
    TTrueHarmonicTowerState z where
  contactMinus := rTowerIncidence z (thresholdBranch z)
  contactPlus := rTowerIncidence z (thresholdBranch z + 1)
  contactMinus_pos := thm_rTowerIncidence_positive z _
  contactPlus_pos := thm_rTowerIncidence_positive z _
  ordered := thm_rTowerIncidence_strictOrder z (by omega)
  consecutive_width := by
    simp only [rTowerIncidence, Real.log_exp]
    exact thm_rTowerLogIncidence_successor z _
  tangent_law := by
    simp only [rTowerIncidence, Real.log_exp]
    change rTowerRadialPosition z *
      Real.tan (rTowerHeight z * rTowerLogIncidence z (thresholdBranch z)) =
      rTowerHeight z
    rw [thm_rTowerLogIncidence_phaseEquation, Real.tan_add_int_mul_pi,
      rTowerPhase, Real.tan_arctan]
    field_simp [ne_of_gt (thm_rTowerRadialPosition_positive z)]

theorem thresholdContactMinus_eq_incidence (z : TUpperNonTrivialZetaZero) :
    (thresholdStateFromZero z).contactMinus =
      rTowerIncidence z (thresholdBranch z) := rfl

theorem thresholdContactPlus_eq_nextIncidence (z : TUpperNonTrivialZetaZero) :
    (thresholdStateFromZero z).contactPlus =
      rTowerIncidence z (thresholdBranch z + 1) := rfl

theorem threshold_width (z : TUpperNonTrivialZetaZero) :
    Real.log (thresholdStateFromZero z).contactPlus -
        Real.log (thresholdStateFromZero z).contactMinus = Real.pi / rZeroHeight z.1 :=
  (thresholdStateFromZero z).consecutive_width

theorem threshold_log_ratio (z : TUpperNonTrivialZetaZero) :
    Real.log ((thresholdStateFromZero z).contactPlus /
        (thresholdStateFromZero z).contactMinus) = Real.pi / rZeroHeight z.1 := by
  rw [Real.log_div (ne_of_gt (thresholdStateFromZero z).contactPlus_pos)
    (ne_of_gt (thresholdStateFromZero z).contactMinus_pos)]
  exact threshold_width z

theorem threshold_recover_height (z : TUpperNonTrivialZetaZero) :
    Real.pi / Real.log ((thresholdStateFromZero z).contactPlus /
        (thresholdStateFromZero z).contactMinus) = rZeroHeight z.1 := by
  rw [Real.log_div (ne_of_gt (thresholdStateFromZero z).contactPlus_pos)
    (ne_of_gt (thresholdStateFromZero z).contactMinus_pos)]
  exact (thresholdStateFromZero z).thm_decodedHeight_eq_zeroHeight

theorem threshold_tangent (z : TUpperNonTrivialZetaZero) :
    rZeroRadialPosition z.1 *
        Real.tan (rZeroHeight z.1 * Real.log (thresholdStateFromZero z).contactMinus) =
      rZeroHeight z.1 :=
  (thresholdStateFromZero z).tangent_law

theorem threshold_recover_beta (z : TUpperNonTrivialZetaZero) :
    rZeroHeight z.1 /
        Real.tan (rZeroHeight z.1 * Real.log (thresholdStateFromZero z).contactMinus) =
      rZeroRadialPosition z.1 := by
  have h := (thresholdStateFromZero z).thm_decodedRadialPosition_eq_zeroRadialPosition
  unfold TTrueHarmonicTowerState.rDecodedRadialPosition at h
  rwa [(thresholdStateFromZero z).thm_decodedHeight_eq_zeroHeight] at h

theorem threshold_recovers_member (z : TUpperNonTrivialZetaZero) :
    Complex.mk (thresholdStateFromZero z).rDecodedRadialPosition
        (thresholdStateFromZero z).rDecodedHeight = cZeroSupport z.1 :=
  (thresholdStateFromZero z).thm_contacts_decode_same_member

/-- Le span se relit depuis les contacts ; il n'est pas un paramètre. -/
theorem threshold_decoded_span (z : TUpperNonTrivialZetaZero) :
    (rZeroHeight z.1 / Real.pi) *
        (Real.log (thresholdStateFromZero z).contactPlus -
          Real.log (thresholdStateFromZero z).contactMinus) = 1 := by
  rw [threshold_width]
  field_simp [ne_of_gt z.2]
  exact div_self (ne_of_gt z.2)

/-- Contrat de la règle explicite, distinct du contrat SAME EVENT. -/
def PThresholdSelected (z : TUpperNonTrivialZetaZero)
    (S : TTrueHarmonicTowerState z) : Prop :=
  S.contactMinus = rTowerIncidence z (thresholdBranch z) ∧
    S.contactPlus = rTowerIncidence z (thresholdBranch z + 1)

theorem thresholdState_selected (z : TUpperNonTrivialZetaZero) :
    PThresholdSelected z (thresholdStateFromZero z) := ⟨rfl, rfl⟩

theorem thresholdState_unique_under_selector
    (z : TUpperNonTrivialZetaZero) (S : TTrueHarmonicTowerState z)
    (h : PThresholdSelected z S) : S = thresholdStateFromZero z := by
  rcases S with ⟨a, b, ha, hb, ho, hw, ht⟩
  rcases h with ⟨h₁, h₂⟩
  dsimp only at h₁ h₂
  subst a
  subst b
  rfl

theorem thresholdSelector_exists_unique (z : TUpperNonTrivialZetaZero) :
    ∃! S : TTrueHarmonicTowerState z, PThresholdSelected z S :=
  ⟨thresholdStateFromZero z, thresholdState_selected z,
    fun S h => thresholdState_unique_under_selector z S h⟩

theorem thresholdContactMinus_ge_two (z : TUpperNonTrivialZetaZero) :
    2 ≤ (thresholdStateFromZero z).contactMinus := by
  have hbound : contactThreshold z ≤ (⌈max 0 (contactThreshold z)⌉₊ : ℝ) :=
    le_trans (le_max_right _ _) (Nat.le_ceil _)
  have hscaled := (div_le_iff₀ Real.pi_pos).mp hbound
  change rTowerHeight z * Real.log 2 - rTowerPhase z ≤
    (⌈max 0 (contactThreshold z)⌉₊ : ℝ) * Real.pi at hscaled
  have hexponent : Real.log 2 ≤
      (rTowerPhase z + (thresholdBranch z : ℝ) * Real.pi) / rTowerHeight z := by
    apply (le_div_iff₀ (thm_rTowerHeight_positive z)).2
    dsimp [thresholdBranch]
    push_cast
    linarith
  rw [thresholdContactMinus_eq_incidence, rTowerIncidence, rTowerLogIncidence]
  calc
    (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
    _ ≤ _ := Real.exp_le_exp.mpr hexponent

theorem thresholdContactPlus_ge_two (z : TUpperNonTrivialZetaZero) :
    2 ≤ (thresholdStateFromZero z).contactPlus :=
  (thresholdContactMinus_ge_two z).trans (thresholdStateFromZero z).ordered.le

/-- Minimalité parmi les incidences non négatives, contrôle de la règle historique.
    `j` n'est ici qu'une incidence comparée, jamais une entrée du producteur. -/
theorem thresholdContactMinus_minimal (z : TUpperNonTrivialZetaZero) (j : ℕ)
    (h : 2 ≤ rTowerIncidence z j) :
    (thresholdStateFromZero z).contactMinus ≤ rTowerIncidence z j := by
  have hLog := Real.log_le_log (by norm_num : (0 : ℝ) < 2) h
  rw [rTowerIncidence, Real.log_exp] at hLog
  have hScaled := (le_div_iff₀ (thm_rTowerHeight_positive z)).mp hLog
  have hThreshold : contactThreshold z ≤ (j : ℝ) := by
    apply (div_le_iff₀ Real.pi_pos).2
    push_cast at hScaled
    linarith
  have hNat : ⌈max 0 (contactThreshold z)⌉₊ ≤ j :=
    Nat.ceil_le.mpr (max_le (Nat.cast_nonneg j) hThreshold)
  have hBranch : (thresholdBranch z : ℝ) ≤ (j : ℝ) := by
    dsimp [thresholdBranch]
    exact_mod_cast hNat
  rw [thresholdContactMinus_eq_incidence, rTowerIncidence, rTowerIncidence]
  apply Real.exp_le_exp.mpr
  unfold rTowerLogIncidence
  apply div_le_div_of_nonneg_right _ (thm_rTowerHeight_positive z).le
  push_cast
  linarith [mul_le_mul_of_nonneg_right hBranch Real.pi_pos.le]

end RHV5Fresh
