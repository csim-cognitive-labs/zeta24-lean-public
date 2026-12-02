import Bridge.StepAB

/-!
# E496 : la part de corde d'une Tour et de son miroir ; détection d'un zéro de ζ par la classe ; fermeture dépendante du théorème terminal par notre assemblage

Pré-enregistrement : `RHV6Fresh/PREENREGISTREMENT_E496_Q475_CHAINE_A_REBOURS_DU_THEOREME_TERMINAL_20261202.md`.
Le reste exact, l'inégalité (⋆), la fenêtre, le critère de Landau et la non-annulation des tordues sont de
Levent Alpöge avec Claude (paquet externe GRH, Apache 2.0). AD4 et AD5 dépendent de cette preuve externe : ce n'est
pas une fermeture indépendante. Ni `New.grh`, ni `riemannHypothesis`, ni `eventually_primeError_le_rpow` ne sont appelés.
-/

open DirichletCharacter Real Finset Filter Data Parameters ZMod Module RHV3Lean

namespace RHClosure

/-- La part de corde d'une puissance complexe `t ↦ t^z` sur `[a, b]` en `p` (écart de corde divisé). -/
noncomputable def chordShare (z : ℂ) (a p b : ℝ) : ℂ :=
  (((b - p : ℝ) : ℂ) * (a : ℂ) ^ z + ((p - a : ℝ) : ℂ) * (b : ℂ) ^ z) / ((b - a : ℝ) : ℂ) - (p : ℂ) ^ z

/-- Le crochet réel de la tente. -/
noncomputable def chordJ (a p b : ℝ) : ℝ :=
  ((b - p) * (∫ t in a..p, (t - a) / t) + (p - a) * (∫ t in p..b, (b - t) / t)) / (b - a)

/-- **AD1.** Borne de la part de corde d'un terme de zéro. -/
theorem tower_chord_share_norm_le (ρ : ℂ) (hρ : ρ.re ≤ 1) {a p b : ℝ} (ha : 0 < a) (hap : a < p)
    (hpb : p < b) :
    ‖(((b - p : ℝ) : ℂ) * (a : ℂ) ^ ρ + ((p - a : ℝ) : ℂ) * (b : ℂ) ^ ρ) / ((b - a : ℝ) : ℂ) - (p : ℂ) ^ ρ‖ ≤
      ‖ρ‖ * ‖ρ - 1‖ * (a ^ (ρ.re - 1) *
        (((b - p) * (∫ t in a..p, (t - a) / t) + (p - a) * (∫ t in p..b, (b - t) / t)) / (b - a))) := by
  have hba : 0 < b - a := by linarith
  have hn : ‖((b - a : ℝ) : ℂ)‖ = b - a := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hba]
  have ht := tent_cpow_norm_le ρ hρ ha hap hpb
  rw [chord_gap_cpow_eq ρ ha hap hpb, norm_div, norm_mul, norm_mul, hn]
  have hA : 0 ≤ ‖ρ‖ * ‖ρ - 1‖ := by positivity
  calc ‖ρ‖ * ‖ρ - 1‖ * ‖((b - p : ℝ) : ℂ) * (∫ t in a..p, ((t - a : ℝ) : ℂ) * (t : ℂ) ^ (ρ - 2)) +
        ((p - a : ℝ) : ℂ) * (∫ t in p..b, ((b - t : ℝ) : ℂ) * (t : ℂ) ^ (ρ - 2))‖ / (b - a)
      ≤ ‖ρ‖ * ‖ρ - 1‖ * (a ^ (ρ.re - 1) * ((b - p) * (∫ t in a..p, (t - a) / t) +
          (p - a) * (∫ t in p..b, (b - t) / t))) / (b - a) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht hA) hba.le
    _ = _ := by ring

/-- **AD2.** Les parts de corde de la Tour `ρ` et de son miroir `1 - conj ρ`, ensemble. -/
theorem tower_pair_chord_share_norm_le (ρ : ℂ) (h0 : 0 ≤ ρ.re) (h1 : ρ.re ≤ 1) {a p b : ℝ}
    (ha : 0 < a) (hap : a < p) (hpb : p < b) :
    ‖chordShare ρ a p b‖ + ‖chordShare (1 - (starRingEnd ℂ) ρ) a p b‖ ≤
      ‖ρ‖ * ‖ρ - 1‖ * ((a ^ (ρ.re - 1) + a ^ (-ρ.re)) * chordJ a p b) := by
  have hz : (1 - (starRingEnd ℂ) ρ).re ≤ 1 := by
    rw [Complex.sub_re, Complex.one_re, Complex.conj_re]; linarith
  have e1 := tower_chord_share_norm_le ρ h1 ha hap hpb
  have e2 := tower_chord_share_norm_le (1 - (starRingEnd ℂ) ρ) hz ha hap hpb
  have hn1 : ‖(1 : ℂ) - (starRingEnd ℂ) ρ‖ = ‖ρ - 1‖ := by
    rw [← Complex.norm_conj (1 - (starRingEnd ℂ) ρ), map_sub, map_one, Complex.conj_conj, norm_sub_rev]
  have hn2 : ‖(1 : ℂ) - (starRingEnd ℂ) ρ - 1‖ = ‖ρ‖ := by
    rw [sub_sub_cancel_left, norm_neg, Complex.norm_conj]
  have hr : (1 - (starRingEnd ℂ) ρ).re - 1 = -ρ.re := by
    rw [Complex.sub_re, Complex.one_re, Complex.conj_re]; ring
  rw [hn1, hn2, hr] at e2
  unfold chordShare chordJ
  refine le_trans (add_le_add e1 e2) (le_of_eq ?_)
  ring

/-- **AD3.** Un zéro de `ζ` strictement à droite d'un demi est détecté par la classe : un premier `d` de la classe
dont aucune tordue (à tout caractère `ξ` de niveau `18480 q`) ne s'annule en `ρ`, alors que la fonction `entireL` du
caractère principal s'y annule. (Non-annulation des tordues : théorème externe d'Alpöge avec Claude.) -/
theorem zeta_zero_detected_by_class (q : ℕ) [NeZero q] {ρ : ℂ} (hζ : riemannZeta ρ = 0)
    (hre : 1 / 2 < ρ.re) :
    ∃ d : Nat.Primes, InClass q d ∧
      (∀ ξ : DirichletCharacter ℂ (18480 * q), entireL (quadTwist ξ d) ρ ≠ 0) ∧
      entireL ((1 : DirichletCharacter ℂ 1).changeLevel (one_dvd (18480 * q))) ρ = 0 := by
  have h1 : ρ ≠ 1 := fun h ↦ riemannZeta_one_ne_zero (h ▸ hζ)
  have ha : IsUnit (9240 * q - 1 : ZMod (18480 * q)) :=
    .of_mul_eq_one (9240 * q - 1) (by grind [natCast_self (18480 * q)])
  have H : ∀ d : Nat.Primes, d = (9240 * q - 1 : ZMod (18480 * q)) →
      d.1 % 8 = 7 ∧ (18480 * q).Coprime d := fun d h ↦ by
    let P := mk _ d ⟨q, rfl⟩ d.2 (by
      simp [← natCast_eq_zero_iff, h]; norm_cast; simp [↓natCast_eq_zero_iff, ← mul_assoc,
        mul_dvd_mul_iff_right])
    exact ⟨P.instHeegD.2, (P.coprime_N₁_d 0).coprime_mul_right⟩
  obtain ⟨d, hd, hz⟩ := exists_entireL_quadTwist_ne_zero (N := 18480 * q) |ρ.im| hre ha H
  refine ⟨d, hd, fun ξ ↦ hz ξ ρ le_rfl le_rfl, ?_⟩
  have zero : (1 : DirichletCharacter ℂ 1).LFunction ρ = 0 := by
    rw [DirichletCharacter.LFunction_modOne_eq]; exact hζ
  rw [entireL]
  grind [LFunction_changeLevel, changeLevel_eq_one_iff]

/-- **AD4a.** Le plafond de classe par notre assemblage (Z3), sans `eventually_primeError_le_rpow`.
Dépend de la preuve externe (reste exact, (⋆), fenêtre, Landau). Ce n'est pas une fermeture indépendante. -/
theorem classCeiling_by_own_assembly (q : ℕ) [NeZero q] {ε : ℝ} (hε : 0 < ε / 6 ∧ ε < 1 / 100) :
    ClassCeiling q (8 * ε + 2⁻¹) := fun d h ↦ by
  let P := mk _ d ⟨q, rfl⟩ d.2 (by
    simp [← natCast_eq_zero_iff, h]; norm_cast; simp [↓natCast_eq_zero_iff, ← mul_assoc,
      mul_dvd_mul_iff_right])
  exact ⟨⟨P.instHeegD.2, (P.coprime_N₁_d 0).coprime_mul_right⟩, ceiling_by_own_assembly P hε⟩

/-- **AD4.** Aucun porteur OFF, par plafond (notre assemblage) et dépassement.
Dépend de la preuve externe (reste exact, (⋆), fenêtre, Landau). Ce n'est pas une fermeture indépendante. -/
theorem no_off_carrier_by_own_assembly : ∀ _ : RHV6Fresh.OffCarrier, False := by
  intro C
  obtain ⟨hζ, hre, hlt⟩ := OffCarrier_mirror_zero C
  set ρ := RHV6Fresh.zeroPoint (RHV6Fresh.mirrorMember C.zero) with hρdef
  set ε : ℝ := (ρ.re - 1 / 2) / 51 with hεdef
  have hε : 0 < ε / 6 ∧ ε < 1 / 100 := by
    constructor
    · rw [hεdef]; linarith
    · rw [hεdef]; linarith
  have hβ : (1 / 2 : ℝ) < 8 * ε + 2⁻¹ := by rw [hεdef]; norm_num; linarith
  have hρβ : 8 * ε + 2⁻¹ < ρ.re := by rw [hεdef]; norm_num; linarith
  have h1 : ρ ≠ 1 := fun h ↦ by rw [h] at hlt; simp at hlt
  exact not_classCeiling_of_zero 1 hβ _ ρ hρβ (entireL_zero_of_zeta_zero hζ h1)
    (classCeiling_by_own_assembly 1 hε)

/-- **AD5a.** RH par notre assemblage. Dépend de la preuve externe (reste exact, (⋆), fenêtre, Landau).
Ce n'est pas une fermeture indépendante. -/
theorem riemannHypothesis_by_own_assembly : _root_.RiemannHypothesis := by
  by_contra hNot
  obtain ⟨C⟩ := RHV6Fresh.exists_offCarrier_of_not_riemannHypothesis hNot
  exact no_off_carrier_by_own_assembly C

/-- **AD5b.** La fréquence attendue monte. Dépend de la preuve externe (reste exact, (⋆), fenêtre, Landau).
Ce n'est pas une fermeture indépendante. -/
theorem expectedFrequencyRises_by_own_assembly : RHV6Fresh.ExpectedFrequencyRises :=
  RHV6Fresh.expectedFrequencyRises_iff_riemannHypothesis.mpr riemannHypothesis_by_own_assembly

/-- **AD5c.** Fermeture par le théorème terminal. Dépend de la preuve externe (reste exact, (⋆), fenêtre,
Landau). Ce n'est pas une fermeture indépendante. -/
theorem terminal_closed_by_own_assembly : _root_.RiemannHypothesis :=
  RHV6Fresh.riemannHypothesis_terminal expectedFrequencyRises_by_own_assembly

end RHClosure

assert_avoids RHClosure.tower_chord_share_norm_le : New.grh riemannHypothesis RiemannHypothesis
assert_avoids RHClosure.tower_pair_chord_share_norm_le : New.grh riemannHypothesis RiemannHypothesis
assert_avoids RHClosure.zeta_zero_detected_by_class : New.grh riemannHypothesis eventually_primeError_le_rpow
assert_avoids RHClosure.no_off_carrier_by_own_assembly : New.grh riemannHypothesis eventually_primeError_le_rpow
assert_avoids RHClosure.expectedFrequencyRises_by_own_assembly : New.grh riemannHypothesis eventually_primeError_le_rpow
assert_avoids RHClosure.terminal_closed_by_own_assembly : New.grh riemannHypothesis eventually_primeError_le_rpow

#print axioms RHClosure.tower_chord_share_norm_le
#print axioms RHClosure.tower_pair_chord_share_norm_le
#print axioms RHClosure.zeta_zero_detected_by_class
#print axioms RHClosure.classCeiling_by_own_assembly
#print axioms RHClosure.no_off_carrier_by_own_assembly
#print axioms RHClosure.riemannHypothesis_by_own_assembly
#print axioms RHClosure.expectedFrequencyRises_by_own_assembly
#print axioms RHClosure.terminal_closed_by_own_assembly
