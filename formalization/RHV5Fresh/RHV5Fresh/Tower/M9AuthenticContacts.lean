/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV5Fresh.Tower.SelectedState
import RHV5Fresh.Tower.EffectiveContact

/-!
Contrat du 2026-09-20, commit b67c8620 : zéro -> occurrence M9 -> floor -> contacts.
Le producteur existant `selectedState` réalise exactement cette règle. L'occurrence
est calculée depuis le membre, jamais passée en argument. Le floor sélectionne
l'intervalle [C-, C+), et non l'intervalle (C-, C+] du comptage historique.
Ces conventions ne sont pas identifiées sans preuve d'absence de contact premier.
-/

namespace RHV5Fresh
open RHV3Lean

noncomputable def authenticStateFromZero (z : TUpperNonTrivialZetaZero) :
    TTrueHarmonicTowerState z := selectedState z

theorem authentic_selector_formula (z : TUpperNonTrivialZetaZero) :
    selectedAddress z =
      ⌊(rZeroHeight z.1 * Real.log (memberMZOccurrence z : ℝ) -
        Real.arctan (rZeroHeight z.1 / rZeroRadialPosition z.1)) / Real.pi⌋ := by
  rw [thm_M9_memberOccurrence_eq_canonicalAnchor]
  rfl

theorem authenticContactMinus_eq_incidence (z : TUpperNonTrivialZetaZero) :
    (authenticStateFromZero z).contactMinus = (trueTowerOf z).incidence (selectedAddress z) := rfl

theorem authenticContactPlus_eq_nextIncidence (z : TUpperNonTrivialZetaZero) :
    (authenticStateFromZero z).contactPlus =
      (trueTowerOf z).incidence (selectedAddress z + 1) := rfl

theorem authentic_occurrence_localized (z : TUpperNonTrivialZetaZero) :
    (authenticStateFromZero z).contactMinus ≤ (memberMZOccurrence z : ℝ) ∧
      (memberMZOccurrence z : ℝ) < (authenticStateFromZero z).contactPlus := by
  rw [thm_M9_memberOccurrence_eq_canonicalAnchor]
  exact ⟨thm_selectedState_contactMinus_le_anchor z,
    thm_anchor_lt_selectedState_contactPlus z⟩

theorem authentic_width (z : TUpperNonTrivialZetaZero) :
    Real.log (authenticStateFromZero z).contactPlus -
      Real.log (authenticStateFromZero z).contactMinus = Real.pi / rZeroHeight z.1 :=
  (authenticStateFromZero z).consecutive_width

theorem authentic_recover_height (z : TUpperNonTrivialZetaZero) :
    Real.pi / Real.log ((authenticStateFromZero z).contactPlus /
      (authenticStateFromZero z).contactMinus) = rZeroHeight z.1 := by
  rw [Real.log_div (ne_of_gt (authenticStateFromZero z).contactPlus_pos)
    (ne_of_gt (authenticStateFromZero z).contactMinus_pos)]
  exact (authenticStateFromZero z).thm_decodedHeight_eq_zeroHeight

theorem authentic_tangent (z : TUpperNonTrivialZetaZero) :
    rZeroRadialPosition z.1 * Real.tan
      (rZeroHeight z.1 * Real.log (authenticStateFromZero z).contactMinus) =
      rZeroHeight z.1 := (authenticStateFromZero z).tangent_law

theorem authentic_recover_beta (z : TUpperNonTrivialZetaZero) :
    rZeroHeight z.1 / Real.tan
      (rZeroHeight z.1 * Real.log (authenticStateFromZero z).contactMinus) =
      rZeroRadialPosition z.1 := by
  have h := (authenticStateFromZero z).thm_decodedRadialPosition_eq_zeroRadialPosition
  unfold TTrueHarmonicTowerState.rDecodedRadialPosition at h
  rwa [(authenticStateFromZero z).thm_decodedHeight_eq_zeroHeight] at h

theorem authentic_recovers_member (z : TUpperNonTrivialZetaZero) :
    Complex.mk (authenticStateFromZero z).rDecodedRadialPosition
      (authenticStateFromZero z).rDecodedHeight = cZeroSupport z.1 :=
  (authenticStateFromZero z).thm_contacts_decode_same_member

/-- Unicité sous la règle précise, pas sous les seules lois largeur/tangente. -/
theorem authenticState_unique_under_selector (z : TUpperNonTrivialZetaZero)
    (S : TTrueHarmonicTowerState z)
    (hMinus : S.contactMinus = (trueTowerOf z).incidence (selectedAddress z))
    (hPlus : S.contactPlus = (trueTowerOf z).incidence (selectedAddress z + 1)) :
    S = authenticStateFromZero z := by
  cases S
  dsimp only at hMinus hPlus
  subst_vars
  rfl

/-- La localisation [C-, C+) caractérise l'état, parmi les états du même zéro. -/
theorem authenticState_unique_of_localization (z : TUpperNonTrivialZetaZero)
    (S : TTrueHarmonicTowerState z)
    (hlo : S.contactMinus ≤ (memberMZOccurrence z : ℝ))
    (hhi : (memberMZOccurrence z : ℝ) < S.contactPlus) :
    S = authenticStateFromZero z := by
  rw [thm_M9_memberOccurrence_eq_canonicalAnchor] at hlo hhi
  have hk : stateAddress S = selectedAddress z := by
    apply thm_selectedAddress_unique z
    · rw [← thm_stateAddress_minus S]
      exact Real.log_le_log S.contactMinus_pos hlo
    · rw [← thm_stateAddress_plus S]
      exact Real.log_lt_log (thm_memberAnchorReal_pos z) hhi
  apply authenticState_unique_under_selector z S
  · have h := thm_stateAddress_minus S
    rw [hk] at h
    have he := congrArg Real.exp h
    simpa only [Real.exp_log S.contactMinus_pos, (trueTowerOf z).incidence_eq] using he
  · have h := thm_stateAddress_plus S
    rw [hk] at h
    have he := congrArg Real.exp h
    simpa only [Real.exp_log S.contactPlus_pos, (trueTowerOf z).incidence_eq] using he

theorem authentic_same_contacts_same_member (z w : TUpperNonTrivialZetaZero)
    (hMinus : (authenticStateFromZero z).contactMinus = (authenticStateFromZero w).contactMinus)
    (hPlus : (authenticStateFromZero z).contactPlus = (authenticStateFromZero w).contactPlus) :
    z = w :=
  thm_same_effectiveContacts_sameMember (authenticStateFromZero z)
    (authenticStateFromZero w) hMinus hPlus

noncomputable def authenticCellFromZero (z : TUpperNonTrivialZetaZero) :
    TAlgebraicInterval := effectiveCell (authenticStateFromZero z)

theorem authentic_cell_endpoints (z : TUpperNonTrivialZetaZero) :
    (authenticCellFromZero z).rLeftEndpoint = (authenticStateFromZero z).contactMinus ∧
      (authenticCellFromZero z).rRightEndpoint = (authenticStateFromZero z).contactPlus :=
  ⟨rfl, rfl⟩

end RHV5Fresh
