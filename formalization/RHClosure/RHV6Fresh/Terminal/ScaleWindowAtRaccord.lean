import RHV6Fresh.Terminal.ScaleWindowObligation
import RHV6Fresh.Terminal.TransportAtSharedPrime
import RHV6Fresh.Terminal.ExactMeetingAudit

/-!
# Fenêtre d'échelles ancrée au premier partagé, sur le porteur OFF (E481), module ISOLÉ

Complète `ScaleWindowObligation` (E480) : bornes explicites de la fenêtre, ancrage à `M_n = p_{n+1}`, miroir
appliqué au seul porteur OFF (première arrivée basse, historique sur la ligne). Aucune partie de la preuve externe
de RH n'est importée. `WindowCeiling` a la force de RH : le conditionnel final n'est pas une réduction.
-/

open Real Filter RHV3Lean

namespace RHV6Fresh

/-! ## R1 : bornes explicites de la fenêtre -/

/-- **R1.** Trois bornes sur `Y` suffisent : `1 < Y`, une période complète (`4π ≤ T log Y`) et
`‖ρ(ρ−1)‖ < 2 Y^{β−θ}`. Alors le terme de la paire dépasse `x^θ` en un point de `[Y, Y^{3/2}]`. -/
theorem pair_excess_in_window_explicit {β T θ Y : ℝ} (hT : 0 < T) (hθ : θ < β) (hY : 1 < Y)
    (hlen : 4 * π ≤ T * Real.log Y) (hbig : ‖pairPole β T‖ < 2 * Y ^ (β - θ)) :
    ∃ x ∈ Set.Icc Y (Y ^ (3 / 2 : ℝ)), x ^ θ < gPairTerm β T x := by
  have hw : 0 < ‖pairPole β T‖ := norm_pos_iff.mpr (pairPole_ne_zero β hT)
  have hδ : 0 < β - θ := sub_pos.mpr hθ
  obtain ⟨x, hx, hcos⟩ := window_contains_phase (φ := (pairPole β T).arg) hT hY hlen
  have hY0 : 0 < Y := lt_trans one_pos hY
  have hx0 : 0 < x := lt_of_lt_of_le hY0 hx.1
  refine ⟨x, hx, ?_⟩
  have hmono : Y ^ (β - θ) ≤ x ^ (β - θ) := Real.rpow_le_rpow hY0.le hx.1 hδ.le
  have hsplit : x ^ β = x ^ θ * x ^ (β - θ) := by
    rw [← Real.rpow_add hx0]; congr 1; ring
  have hθpos : 0 < x ^ θ := Real.rpow_pos_of_pos hx0 θ
  have hvalue : gPairTerm β T x = 2 * (x ^ β / ‖pairPole β T‖) := by
    unfold gPairTerm; rw [hcos]; ring
  rw [hvalue, ← mul_div_assoc, lt_div_iff₀ hw, hsplit]
  have hlt : ‖pairPole β T‖ < 2 * x ^ (β - θ) := by linarith
  nlinarith [mul_lt_mul_of_pos_left hlt hθpos]

/-! ## R2 : sur le porteur OFF, à partir du premier partagé -/

/-- Le miroir du zéro d'un porteur OFF est strictement à droite d'un demi. -/
theorem OffCarrier.mirror_right (C : OffCarrier) :
    1 / 2 < rZeroRadialPosition (mirrorMember C.zero).1 := by
  rw [C.mirror_radial_eq]; linarith [C.radialShift_pos]

/-- **R2.** Pour toute échelle `Y ≥ M_n` vérifiant les bornes de R1 pour le miroir, le terme du miroir dépasse
`x^θ` en un `x ≥ M_n` de la fenêtre `[Y, Y^{3/2}]`. -/
theorem OffCarrier.mirror_excess_from_sharedPrime (C : OffCarrier) {θ Y : ℝ}
    (hθ : θ < rZeroRadialPosition (mirrorMember C.zero).1)
    (hM : (fnPrimeAtRank (C.n + 1) : ℝ) ≤ Y)
    (hlen : 4 * π ≤ rZeroHeight (mirrorMember C.zero).1 * Real.log Y)
    (hbig : ‖pairPole (rZeroRadialPosition (mirrorMember C.zero).1) (rZeroHeight (mirrorMember C.zero).1)‖ <
      2 * Y ^ (rZeroRadialPosition (mirrorMember C.zero).1 - θ)) :
    ∃ x ∈ Set.Icc Y (Y ^ (3 / 2 : ℝ)), (fnPrimeAtRank (C.n + 1) : ℝ) ≤ x ∧
      x ^ θ < gPairTerm (rZeroRadialPosition (mirrorMember C.zero).1) (rZeroHeight (mirrorMember C.zero).1) x := by
  have h5 : (5 : ℝ) ≤ (fnPrimeAtRank (C.n + 1) : ℝ) := by exact_mod_cast C.sharedPrime_ge_five
  obtain ⟨x, hx, h⟩ :=
    pair_excess_in_window_explicit (mirrorMember C.zero).2 hθ (by linarith) hlen hbig
  exact ⟨x, hx, le_trans hM hx.1, h⟩

/-! ## R3 : les deux énoncés manquants, écrits sur le porteur OFF -/

/-- **Premier énoncé manquant, forme locale** : tout porteur OFF force un dépassement de `G` dans toute grande
fenêtre, à tout exposant entre un demi et la position radiale de son miroir. Nommé, jamais posé. -/
def CarrierForcesWindowExcess : Prop :=
  ∀ C : OffCarrier, ∀ θ : ℝ, 1 / 2 < θ → θ < rZeroRadialPosition (mirrorMember C.zero).1 →
    ∀ᶠ Y : ℝ in atTop, ∃ x ∈ Set.Icc Y (Y ^ (3 / 2 : ℝ)), x ^ θ < chebyshevG x

/-- Conditionnel : dépassement forcé par le porteur et plafond de `G` excluent tout porteur OFF. -/
theorem no_offCarrier_of_window_pair (hE : CarrierForcesWindowExcess) (hC : WindowCeiling) :
    ∀ _ : OffCarrier, False := by
  intro C
  have hε : 0 < C.radialShift / 2 := half_pos C.radialShift_pos
  have hθ : 1 / 2 + C.radialShift / 2 < rZeroRadialPosition (mirrorMember C.zero).1 := by
    rw [C.mirror_radial_eq]; linarith [C.radialShift_pos]
  obtain ⟨Y, hc, x, hx, hxs⟩ := ((hC (C.radialShift / 2) hε).and_eventually
    (hE C (1 / 2 + C.radialShift / 2) (by linarith) hθ)).exists
  exact absurd (hc x hx) (not_le.mpr hxs)

/-- Conditionnel : les deux mêmes énoncés entraînent RH (par l'équivalence « aucun porteur OFF ⟺ RH »). -/
theorem riemannHypothesis_of_carrier_window_pair (hE : CarrierForcesWindowExcess) (hC : WindowCeiling) :
    RiemannHypothesis :=
  no_carrier_iff_riemannHypothesis.mp (no_offCarrier_of_window_pair hE hC)

end RHV6Fresh

assert_independent RHV6Fresh.pair_excess_in_window_explicit RHV6Fresh.OffCarrier.mirror_right
  RHV6Fresh.OffCarrier.mirror_excess_from_sharedPrime RHV6Fresh.CarrierForcesWindowExcess

#print axioms RHV6Fresh.pair_excess_in_window_explicit
#print axioms RHV6Fresh.OffCarrier.mirror_right
#print axioms RHV6Fresh.OffCarrier.mirror_excess_from_sharedPrime
#print axioms RHV6Fresh.no_offCarrier_of_window_pair
#print axioms RHV6Fresh.riemannHypothesis_of_carrier_window_pair
