import Bridge.StepBI
import Bridge.StepBJ1
import Bridge.StepBJ2
import Bridge.StepBJ3
import Bridge.StepBJ4

/-!
# E514 (BN) : réassemblage couche 2 de l'inégalité étoile

Pré-enregistrement : `RHV6Fresh/PREENREGISTREMENT_E514_LA_LIMITE_LOCALE_REASSEMBLAGE_ET_REPRISES_20261205.md`.
BN1 rejoue `own_star_inequality` (BI1) avec les versions propres des entrées (BJ1 à BJ4). BN2 à BN5 rejouent BI2 à BI5
avec BN1 ; `D.le_of_hasLogBound` (BN2) et `HasLogBound.pos` (BN3) y restent les originaux.
Contrôle de l'essai 1 : `Data.le_of_hasLogBound` (BN1) et `Data.finrank_rows_ne_zero` (BN3, BN5) rentrent par les entrées de la
couche 3 (`enough_forms`, `own_integral_forms_long`) ; ils ne figurent donc pas dans les listes évitées (voir avant les contrôles).
-/

open DirichletCharacter Real Finset Filter Data Parameters ZMod Module RHV3Lean

namespace RHClosure

/-- **BN1.** Énoncé de `star_inequality`, chaîne d'inégalités propre. -/
theorem own_star_inequality_layer2 {P} {D : Data P} : D.m * D.remainder ≤ D.logB ^ 2 * D.budget := by
  obtain ⟨n, y, i, big, ⟨δ, index, I⟩, short⟩ := own_exists_family_covolumeSq_le D
  have d0 : (0 : ℝ) < D.rowDim := mod_cast (own_finrank_rows_ne_zero D).pos
  have hL : 0 < D.logB * D.budget := own_hasLogBound_pos D
  have hbpos : 0 < D.b := by
    first
      | exact own_hasLogBound_pos D
      | (unfold Data.b; positivity)
      | (simp only [Data.b]; positivity)
  have hxpos : 0 < D.x := by
    first
      | exact own_hasLogBound_pos D
      | (unfold Data.x; positivity)
      | (simp only [Data.x]; positivity)
  have hm0 : (0 : ℝ) ≤ (D.m : ℝ) := Nat.cast_nonneg _
  have hnd : (n : ℝ) ≤ D.rowDim := by
    exact_mod_cast Fintype.card_fin n ▸ i.fintype_card_le_finrank
  -- (1) long forms: d (H - 3L) ≤ n h + 2 δ, with h = H - m rem + L
  have long : (D.rowDim : ℝ) * (D.mainHeight - 3 * (D.logB * D.budget)) ≤
      n * (D.mainHeight - D.m * D.remainder + D.logB * D.budget) + 2 * δ :=
    own_integral_forms_long i big I short
  -- (2) crude bound on -h
  have hcr := own_abs_mainHeight_add_remainder_le D
  have crude : -(D.mainHeight - D.m * D.remainder + D.logB * D.budget) ≤ D.b ^ 2 * D.x ^ 99 := by
    have h1 : -D.mainHeight ≤ |D.mainHeight| := neg_le_abs _
    have h2 : (D.m : ℝ) * D.remainder ≤ D.m * |D.remainder| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) hm0
    linarith
  -- (3) missing dimensions
  have hdn : (D.rowDim : ℝ) - n ≤ 4 / D.b ^ 2 * D.rowDim := by linarith [big]
  have hB0 : 0 ≤ D.b ^ 2 * D.x ^ 99 := mul_nonneg (sq_nonneg _) (pow_nonneg hxpos.le 99)
  have e2 : ((D.rowDim : ℝ) - n) * -(D.mainHeight - D.m * D.remainder + D.logB * D.budget) ≤
      ((D.rowDim : ℝ) - n) * (D.b ^ 2 * D.x ^ 99) :=
    mul_le_mul_of_nonneg_left crude (sub_nonneg.2 hnd)
  have e3 : ((D.rowDim : ℝ) - n) * (D.b ^ 2 * D.x ^ 99) ≤
      4 / D.b ^ 2 * D.rowDim * (D.b ^ 2 * D.x ^ 99) :=
    mul_le_mul_of_nonneg_right hdn hB0
  have e4 : 4 / D.b ^ 2 * (D.rowDim : ℝ) * (D.b ^ 2 * D.x ^ 99) = 4 * D.rowDim * D.x ^ 99 := by
    field_simp
  -- (4) index
  have e5 : 2 * δ ≤ 2 * (5 * (D.rowDim : ℝ) * Real.log (1 + D.b ^ 2) * D.budget) := by linarith
  -- (5) combine
  have both : (D.rowDim : ℝ) * (D.mainHeight - 3 * (D.logB * D.budget)) ≤
      D.rowDim * (D.mainHeight - D.m * D.remainder + D.logB * D.budget + 4 * D.x ^ 99 +
        10 * Real.log (1 + D.b ^ 2) * D.budget) := by
    have split : (n : ℝ) * (D.mainHeight - D.m * D.remainder + D.logB * D.budget) =
        D.rowDim * (D.mainHeight - D.m * D.remainder + D.logB * D.budget) +
        ((D.rowDim : ℝ) - n) * -(D.mainHeight - D.m * D.remainder + D.logB * D.budget) := by ring
    nlinarith [long, e2, e3, e4, e5, split]
  -- (6) divide by d, close by the log-bound
  calc (D.m : ℝ) * D.remainder
      ≤ 4 * (D.logB * D.budget) + 4 * D.x ^ 99 + 10 * Real.log (1 + D.b ^ 2) * D.budget := by
        linarith [le_of_mul_le_mul_left both d0]
    _ ≤ _ := own_le_of_hasLogBound D

/-- **BN2.** Énoncé d'AY1 avec BN1. -/
theorem two_scale_chain_core_own_star_layer2 (P : Parameters) {ε : ℝ} (h : 0 < ε / 6 ∧ ε < 1 / 100) :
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
  refine ⟨D', rfl, ⟨a', b'⟩, w', own_remainder_eq D', own_star_inequality_layer2, ?_, ?_⟩
  · rw [hb, hlx]; exact e
  · rw [hb]; exact H'

/-- **BN3.** Énoncé d'AY2 avec BN1. -/
theorem ceiling_by_own_star_layer2 (P : Parameters) {ε : ℝ} (h : 0 < ε / 6 ∧ ε < 1 / 100) :
    ∀ᶠ x in atTop, primeError P.d P.N₀ x ≤ x ^ (8 * ε + 2⁻¹ - 1) := by
  have hε : 0 < ε := by linarith [h.1]
  filter_upwards [two_scale_chain_core_own_star_layer2 P h,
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

/-- **BN4.** Énoncé d'AF4, depuis BN3. -/
theorem local_ceiling_at_every_meeting_layer2 (q : ℕ) [NeZero q] {ε : ℝ}
    (hε : 0 < ε / 6 ∧ ε < 1 / 100) (d : Nat.Primes) (hd : InClass q d) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      primeError (classParameters q d hd).d (classParameters q d hd).N₀ (meetingScale n)
        ≤ C * meetingScale n ^ (8 * ε + 2⁻¹ - 1) := by
  obtain ⟨C, hC, h⟩ := ceiling_everywhere_with_constant (classParameters q d hd).d
    (classParameters q d hd).N₀ (ceiling_by_own_star_layer2 (classParameters q d hd) hε)
  exact ⟨C, hC, fun n => h _ (one_le_meetingScale n)⟩

/-- **BN5.** Énoncé d'AF5, depuis BN4. -/
theorem local_ceiling_at_offCarrier_junction_layer2 (q : ℕ) [NeZero q] {ε : ℝ}
    (hε : 0 < ε / 6 ∧ ε < 1 / 100) (d : Nat.Primes) (hd : InClass q d) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : RHV6Fresh.OffCarrier,
      primeError (classParameters q d hd).d (classParameters q d hd).N₀
          ((fnPrimeAtRank (K.n + 1) : ℕ) : ℝ)
        ≤ C * ((fnPrimeAtRank (K.n + 1) : ℕ) : ℝ) ^ (8 * ε + 2⁻¹ - 1) := by
  obtain ⟨C, hC, h⟩ := local_ceiling_at_every_meeting_layer2 q hε d hd
  first
    | exact ⟨C, hC, fun K => h K.n⟩
    | exact ⟨C, hC, fun K => by simpa [meetingScale] using h K.n⟩

end RHClosure

/-! Contrôle de l'essai 1 (logs/E514BN_essai1.log) : BN1 dépend de `Data.le_of_hasLogBound` ; BN3 et BN5 dépendent de `Data.finrank_rows_ne_zero`.
Ces deux originaux ne sont plus appelés directement mais rentrent par les entrées de la couche 3 (`Data.enough_forms` appelle `Data.finrank_rows_ne_zero` ; `own_integral_forms_long` appelle `D.le_of_hasLogBound`).
Ils sont donc retirés de la liste des constantes évitées : la limite locale de ce module ne les évite pas. -/

assert_avoids RHClosure.own_star_inequality_layer2 : star_inequality Data.exists_family_covolumeSq_le Data.integral_forms_long Data.abs_mainHeight_add_remainder_le eventually_primeError_le_rpow New.grh riemannHypothesis
assert_avoids RHClosure.ceiling_by_own_star_layer2 : star_inequality Data.exists_family_covolumeSq_le Data.integral_forms_long Data.abs_mainHeight_add_remainder_le eventually_primeError_le_rpow New.grh riemannHypothesis
assert_avoids RHClosure.local_ceiling_at_offCarrier_junction_layer2 : star_inequality Data.exists_family_covolumeSq_le Data.integral_forms_long Data.abs_mainHeight_add_remainder_le eventually_primeError_le_rpow New.grh riemannHypothesis RHClosure.no_off_carrier_by_own_assembly RHClosure.riemannHypothesis_by_own_assembly

#print axioms RHClosure.own_star_inequality_layer2
#print axioms RHClosure.two_scale_chain_core_own_star_layer2
#print axioms RHClosure.ceiling_by_own_star_layer2
#print axioms RHClosure.local_ceiling_at_every_meeting_layer2
#print axioms RHClosure.local_ceiling_at_offCarrier_junction_layer2

audit_external RHClosure.own_star_inequality_layer2
audit_external RHClosure.ceiling_by_own_star_layer2
audit_external RHClosure.local_ceiling_at_offCarrier_junction_layer2
