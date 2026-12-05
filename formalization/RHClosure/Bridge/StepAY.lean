import Bridge.StepAX

/-!
# E504 (AY) : plafond et exclusion réassemblés avec notre fenêtre et notre reste exact

Pré-enregistrement : `RHV6Fresh/PREENREGISTREMENT_E504_LE_RESTE_EXACT_A_DEUX_ECHELLES_PAR_NOTRE_PREUVE_20261204.md`.
La méthode (deux échelles, fenêtre lointaine, (⋆), critère) et les définitions sont de Levent Alpöge avec Claude
(paquet externe GRH, Apache 2.0). Restent externes ici : l'existence des données (`exists_data`), l'inégalité (⋆)
(`star_inequality`) et le choix de `d`.
-/

open DirichletCharacter Real Finset Filter Data Parameters ZMod Module RHV3Lean

namespace RHClosure

/-- **AY1.** Énoncé de `two_scale_chain_core`, fenêtre prise dans `own_window`. -/
theorem two_scale_chain_core_own (P : Parameters) {ε : ℝ} (h : 0 < ε / 6 ∧ ε < 1 / 100) :
    ∀ᶠ x in atTop, ∃ D : Data P, D.x = x ∧
      D.logX₁ ∈ Set.Icc (1e6 * Real.log x) ((1e6 * Real.log x) ^ 2) ∧
      primeError P.d P.N₀ D.x₁ - towerDeg D.s / #D.thick * primeError P.d 1 D.x₁
        ≤ Real.exp (-(1e6 * Real.log x)) ∧
      D.remainder = D.a * (#D.thick * (primeError P.d P.N₀ D.x - primeError P.d P.N₀ D.x₁)
        + #D.tops * primeError P.d 1 D.x₁) ∧
      D.m * D.remainder ≤ D.logB ^ 2 * D.budget ∧
      Real.log (Real.log D.b) = ε * Real.log x ∧ towerDeg D.s / Real.log D.b ≤ #D.thick := by
  have W0 : ∀ᶠ t : ℝ in atTop, ∀ X ∈ Set.Icc (0 : ℝ) t.exp, ∃ u ∈ Set.Icc t (t ^ 2),
      (fun v : ℝ ↦ primeError P.d P.N₀ v.exp) u - X * (fun v : ℝ ↦ primeError P.d 1 v.exp) u ≤ (-t).exp :=
    own_window P.d P.N₀ 1 PrimeSevenModEight.mod_eight (P.coprime_N₁_d 0).coprime_mul_right
      P.d.coprime_one_left
  filter_upwards [h.elim (exists_data P), tendsto_log_atTop.const_mul_atTop (r := 1e6) (by bound)
    W0] with x ⟨D, hx, hl1, l, e, H'⟩ W
  subst x
  simp only [log_exp, Set.mem_preimage, ← exp_mul] at hl1 l e H'
  try simp only [log_exp, Set.mem_preimage, ← exp_mul] at W
  obtain := D.hasLogLower_of_le H', D.scale
  obtain ⟨u, ⟨a, b⟩, w⟩ := W (towerDeg D.s / #D.thick) ⟨by bound, D.le_of_hasLogBound⟩
  let D' := {D with logX₁ := u, scale := by grw [b, l] <;> grind}
  have hlx : Real.log D.x = D.logX := Real.log_exp _
  have a' : 1e6 * Real.log D.x ≤ u := by rw [hlx]; exact a
  have b' : u ≤ (1e6 * Real.log D.x) ^ 2 := by rw [hlx]; exact b
  have w' : primeError P.d P.N₀ (Real.exp u) - towerDeg D.s / #D.thick * primeError P.d 1 (Real.exp u)
      ≤ Real.exp (-(1e6 * Real.log D.x)) := by
    rw [hlx]; exact w
  have hb : Real.log D'.b = D.logB := Real.log_exp _
  refine ⟨D', rfl, ⟨a', b'⟩, w', own_remainder_eq D', star_inequality, ?_, ?_⟩
  · rw [hb, hlx]; exact e
  · rw [hb]; exact H'

/-- **AY2.** Le plafond, fenêtre par notre preuve. -/
theorem ceiling_by_own_window_and_remainder (P : Parameters) {ε : ℝ} (h : 0 < ε / 6 ∧ ε < 1 / 100) :
    ∀ᶠ x in atTop, primeError P.d P.N₀ x ≤ x ^ (8 * ε + 2⁻¹ - 1) := by
  have hε : 0 < ε := by linarith [h.1]
  filter_upwards [two_scale_chain_core_own P h,
    exponent_closing (φ := ((Nat.totient P.N₀ : ℕ) : ℝ)) (Nat.cast_nonneg (Nat.totient P.N₀)) hε,
    eventually_gt_atTop (1 : ℝ)] with x hD hcl hx1
  obtain ⟨D, hx, _, hw, hrem, hstar, hlog, hT⟩ := hD
  have hx0 : 0 < x := by linarith
  have hb : Real.log D.b = D.logB := Real.log_exp _
  rw [hb] at hlog hT
  have hL : 0 < D.logB := HasLogBound.pos D
  have ha : (0 : ℝ) < (D.a : ℝ) := HasLogBound.pos D
  have hSn : 0 < towerDeg D.s := Nat.pos_of_ne_zero (NeZero.ne _)
  have hS : (0 : ℝ) < (towerDeg D.s : ℝ) := by exact_mod_cast hSn
  have hTpos : (0 : ℝ) < (#D.thick : ℝ) := by
    have h1 : (0 : ℝ) < (towerDeg D.s : ℝ) / D.logB := div_pos hS hL
    linarith
  have hr : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
  have hxe : x = Real.exp D.logX := hx.symm
  have hsq : Real.exp (D.logX / 2) = Real.sqrt x := by
    rw [hxe]; exact Real.exp_half _
  have hrm : Real.sqrt x ≤ (D.m : ℝ) := by
    rw [← hsq]; exact D.m_mem.1
  have hm : (0 : ℝ) < (D.m : ℝ) := lt_of_lt_of_le hr hrm
  have hf : D.f = towerDeg D.s * Nat.totient P.N₀ := P.card_infinitePlace_E D.s
  have hbud : D.budget = (Nat.totient P.N₀ : ℝ) * (towerDeg D.s : ℝ) * (D.a : ℝ) * D.logB ^ 3 := by
    first
      | (show (D.f : ℝ) * (D.a : ℝ) * D.logB ^ 3 = _; rw [hf]; push_cast; ring)
      | (unfold Data.budget; rw [hf]; push_cast; ring)
  have hstar' : (D.m : ℝ) * D.remainder ≤
      D.logB ^ 2 * ((Nat.totient P.N₀ : ℝ) * (towerDeg D.s : ℝ) * (D.a : ℝ) * D.logB ^ 3) := by
    have := hstar
    rw [hbud] at this
    exact this
  have htops : (#D.tops : ℕ) = towerDeg D.s := by
    first
      | (simp [Data.tops, Parameters.card_placeClass_eq])
      | exact Parameters.card_placeClass_eq _ _ _
      | exact P.card_placeClass_eq _ _
  rw [hx, htops] at hrem
  have key := two_scale_ceiling (a := (D.a : ℝ)) (T := (#D.thick : ℝ)) (S := (towerDeg D.s : ℝ))
    (R₀ := primeError P.d P.N₀ x) (R₁ := primeError P.d P.N₀ D.x₁) (Q := primeError P.d 1 D.x₁)
    (rem := D.remainder) (m := (D.m : ℝ)) (δ := Real.exp (-(1e6 * Real.log x)))
    (φ := (Nat.totient P.N₀ : ℝ)) (L := D.logB) (r := Real.sqrt x)
    (ha := ha) (hT := hTpos) (hS := hS) (hφ := Nat.cast_nonneg _) (hL := hL) (hm := hm) (hr := hr)
    (hrm := hrm) (hTS := hT) (h := hrem) (hB := hstar') (hδ := hw)
  have hLx : D.logB = x ^ ε := by
    rw [Real.rpow_def_of_pos hx0, mul_comm, ← hlog]
    exact (Real.exp_log hL).symm
  have hδ : Real.exp (-(1e6 * Real.log x)) = x ^ (-(1e6 : ℝ)) := by
    rw [Real.rpow_def_of_pos hx0]
    first
      | (congr 1; ring)
      | ring_nf
  rw [hLx, hδ] at key
  exact key.trans hcl

/-- Auxiliaire : plafond de classe par notre fenêtre (copie de `classCeiling_by_own_assembly`, avec notre reste exact). -/
theorem classCeiling_by_own_window_and_remainder (q : ℕ) [NeZero q] {ε : ℝ} (hε : 0 < ε / 6 ∧ ε < 1 / 100) :
    ClassCeiling q (8 * ε + 2⁻¹) := fun d h ↦ by
  let P := mk _ d ⟨q, rfl⟩ d.2 (by
    simp [← natCast_eq_zero_iff, h]; norm_cast; simp [↓natCast_eq_zero_iff, ← mul_assoc,
      mul_dvd_mul_iff_right])
  exact ⟨⟨P.instHeegD.2, (P.coprime_N₁_d 0).coprime_mul_right⟩, ceiling_by_own_window_and_remainder P hε⟩

/-- **AY3.** Aucun porteur OFF : plafond avec notre fenêtre, dépassement par le critère d'E500. -/
theorem no_off_carrier_by_own_criterion_window_and_remainder : ∀ _ : RHV6Fresh.OffCarrier, False := by
  intro K
  obtain ⟨ε, hε, h1, h2, h3⟩ := aq_epsilon_data K
  obtain ⟨d, hd, hexc⟩ := offCarrier_excess_own_at_exponent K h1 h2 h3
  have hceil := (classCeiling_by_own_window_and_remainder 1 hε d hd).2
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.1 hceil
  obtain ⟨x, hx, hlt'⟩ := hexc 1 one_pos x₀
  have h4 := hx₀ x hx
  rw [one_mul] at hlt'
  exact absurd h4 (not_le.2 hlt')


end RHClosure

assert_avoids RHClosure.two_scale_chain_core_own : Data.remainder_eq primeError_eq_sum re_logDerivMean_one isPolar_primeError IsPolar.eventually_moment_le IsPolar.exists_window_sub_mul_le IsPolar.landau entireL_ne_zero_of_primeError_le New.grh riemannHypothesis eventually_primeError_le_rpow RHClosure.two_scale_chain_core RHClosure.ceiling_by_own_assembly RHClosure.not_classCeiling_of_zero RHClosure.no_off_carrier_by_own_assembly
assert_avoids RHClosure.ceiling_by_own_window_and_remainder : Data.remainder_eq primeError_eq_sum re_logDerivMean_one isPolar_primeError IsPolar.eventually_moment_le IsPolar.exists_window_sub_mul_le IsPolar.landau entireL_ne_zero_of_primeError_le New.grh riemannHypothesis eventually_primeError_le_rpow RHClosure.two_scale_chain_core RHClosure.ceiling_by_own_assembly RHClosure.not_classCeiling_of_zero RHClosure.no_off_carrier_by_own_assembly
assert_avoids RHClosure.no_off_carrier_by_own_criterion_window_and_remainder : Data.remainder_eq primeError_eq_sum re_logDerivMean_one isPolar_primeError IsPolar.eventually_moment_le IsPolar.exists_window_sub_mul_le IsPolar.landau entireL_ne_zero_of_primeError_le New.grh riemannHypothesis eventually_primeError_le_rpow RHClosure.two_scale_chain_core RHClosure.ceiling_by_own_assembly RHClosure.not_classCeiling_of_zero RHClosure.no_off_carrier_by_own_assembly

#print axioms RHClosure.two_scale_chain_core_own
#print axioms RHClosure.ceiling_by_own_window_and_remainder
#print axioms RHClosure.no_off_carrier_by_own_criterion_window_and_remainder

audit_external RHClosure.ceiling_by_own_window_and_remainder
