import Bridge.StepO
import Bridge.StepY

/-!
# E494, le rejeu : les maillons de la méthode d'Alpöge avec Claude exposés un par un, puis aux rencontres

Pré-enregistrement : `RHV6Fresh/PREENREGISTREMENT_E494_METHODE_D_ALPOGE_AU_PREMIER_PARTAGE_20261202.md`.
Le noyau `two_scale_chain_core` reprend la preuve d'Alpöge avec Claude de `eventually_primeError_le_rpow`
(paquet externe `GRH`, Apache 2.0) jusqu'avant l'assemblage : fenêtre, reste exact (`remainder_eq`),
inégalité (⋆) (`star_inequality`), échelles. Z1 y ajoute le plafond externe. Z3 refait l'assemblage avec
`StepY` (Y5, Y4), sans `eventually_primeError_le_rpow` ni `le_of_hasLogBound` à l'étape finale.
Ni `New.grh` ni `riemannHypothesis` ne sont appelés.
-/

open DirichletCharacter Real Finset Filter Data Parameters ZMod Module RHV3Lean

namespace RHClosure

/-- **Noyau de Z1.** Les maillons 1, 2, 3 et les échelles, sur les mêmes données `D`, sans le plafond. -/
theorem two_scale_chain_core (P : Parameters) {ε : ℝ} (h : 0 < ε / 6 ∧ ε < 1 / 100) :
    ∀ᶠ x in atTop, ∃ D : Data P, D.x = x ∧
      D.logX₁ ∈ Set.Icc (1e6 * Real.log x) ((1e6 * Real.log x) ^ 2) ∧
      primeError P.d P.N₀ D.x₁ - towerDeg D.s / #D.thick * primeError P.d 1 D.x₁
        ≤ Real.exp (-(1e6 * Real.log x)) ∧
      D.remainder = D.a * (#D.thick * (primeError P.d P.N₀ D.x - primeError P.d P.N₀ D.x₁)
        + #D.tops * primeError P.d 1 D.x₁) ∧
      D.m * D.remainder ≤ D.logB ^ 2 * D.budget ∧
      Real.log (Real.log D.b) = ε * Real.log x ∧ towerDeg D.s / Real.log D.b ≤ #D.thick := by
  filter_upwards [h.elim (exists_data P), tendsto_log_atTop.const_mul_atTop (r := 1e6) (by bound)
    ((isPolar_primeError PrimeSevenModEight.mod_eight (P.coprime_N₁_d
    0).coprime_mul_right).exists_window_sub_mul_le (isPolar_primeError PrimeSevenModEight.mod_eight
    P.d.coprime_one_left))] with x ⟨D, hx, hl1, l, e, H'⟩ W
  subst x
  simp only [log_exp, Set.mem_preimage, ← exp_mul] at hl1 l e H' W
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
  refine ⟨D', rfl, ⟨a', b'⟩, w', D'.remainder_eq, star_inequality, ?_, ?_⟩
  · rw [hb, hlx]; exact e
  · rw [hb]; exact H'

/-- **Z1.** Pour tout `x` assez grand, des données `D` portent, ensemble : la fenêtre (maillon 3), le reste
exact (maillon 1), l'inégalité (⋆) (maillon 2), les échelles, et le plafond externe en `x`. -/
theorem two_scale_chain_witness (P : Parameters) {ε : ℝ} (h : 0 < ε / 6 ∧ ε < 1 / 100) :
    ∀ᶠ x in atTop, ∃ D : Data P, D.x = x ∧
      D.logX₁ ∈ Set.Icc (1e6 * Real.log x) ((1e6 * Real.log x) ^ 2) ∧
      primeError P.d P.N₀ D.x₁ - towerDeg D.s / #D.thick * primeError P.d 1 D.x₁
        ≤ Real.exp (-(1e6 * Real.log x)) ∧
      D.remainder = D.a * (#D.thick * (primeError P.d P.N₀ D.x - primeError P.d P.N₀ D.x₁)
        + #D.tops * primeError P.d 1 D.x₁) ∧
      D.m * D.remainder ≤ D.logB ^ 2 * D.budget ∧
      Real.log (Real.log D.b) = ε * Real.log x ∧ towerDeg D.s / Real.log D.b ≤ #D.thick ∧
      primeError P.d P.N₀ x ≤ x ^ (8 * ε + 2⁻¹ - 1) := by
  filter_upwards [two_scale_chain_core P h, eventually_primeError_le_rpow P h] with x hD hc
  obtain ⟨D, hx, hu, hw, hrem, hst, hlog, hT⟩ := hD
  exact ⟨D, hx, hu, hw, hrem, hst, hlog, hT, hc⟩

/-- Les paramètres de la classe `d ≡ N₀/2 − 1 (mod N₀)`, `N₀ = 18480 q`, construits comme dans `O2`. -/
noncomputable def classParameters (q : ℕ) [NeZero q] (d : Nat.Primes) (hd : InClass q d) : Parameters :=
  have h : d = (9240 * q - 1 : ZMod (18480 * q)) := hd
  mk _ d ⟨q, rfl⟩ d.2 (by
    simp [← natCast_eq_zero_iff, h]; norm_cast; simp [↓natCast_eq_zero_iff, ← mul_assoc,
      mul_dvd_mul_iff_right])

/-- **Z2.** Z1 en `x = M_n` (`meetingScale n`), `t = t_n` (`alpogeT n`), pour chaque premier `d` de la classe. -/
theorem two_scale_chain_witness_at_meetings (q : ℕ) [NeZero q] {ε : ℝ}
    (hε : 0 < ε / 6 ∧ ε < 1 / 100) (d : Nat.Primes) (hd : InClass q d) :
    ∀ᶠ n : ℕ in atTop, ∃ D : Data (classParameters q d hd), D.x = meetingScale n ∧
      D.logX₁ ∈ Set.Icc (alpogeT n) (alpogeT n ^ 2) ∧
      primeError (classParameters q d hd).d (classParameters q d hd).N₀ D.x₁
        - towerDeg D.s / #D.thick * primeError (classParameters q d hd).d 1 D.x₁
        ≤ Real.exp (-alpogeT n) ∧
      D.remainder = D.a * (#D.thick * (primeError (classParameters q d hd).d
          (classParameters q d hd).N₀ D.x
        - primeError (classParameters q d hd).d (classParameters q d hd).N₀ D.x₁)
        + #D.tops * primeError (classParameters q d hd).d 1 D.x₁) ∧
      D.m * D.remainder ≤ D.logB ^ 2 * D.budget ∧
      Real.log (Real.log D.b) = ε * Real.log (meetingScale n) ∧
      towerDeg D.s / Real.log D.b ≤ #D.thick ∧
      primeError (classParameters q d hd).d (classParameters q d hd).N₀ (meetingScale n)
        ≤ meetingScale n ^ (8 * ε + 2⁻¹ - 1) :=
  meetings_tendsto.eventually (two_scale_chain_witness (classParameters q d hd) hε)

/-- **Z3.** Le plafond par notre assemblage (Y5, Y4), à partir de la fenêtre, du reste exact et de (⋆) du noyau,
sans le plafond externe ni `eventually_primeError_le_rpow`. -/
theorem ceiling_by_own_assembly (P : Parameters) {ε : ℝ} (h : 0 < ε / 6 ∧ ε < 1 / 100) :
    ∀ᶠ x in atTop, primeError P.d P.N₀ x ≤ x ^ (8 * ε + 2⁻¹ - 1) := by
  have hε : 0 < ε := by linarith [h.1]
  filter_upwards [two_scale_chain_core P h,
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

/-- **Z3, aux rencontres.** Le plafond en `M_n` par notre assemblage, pour chaque premier `d` de la classe. -/
theorem ceiling_at_meetings_by_own_assembly (q : ℕ) [NeZero q] {ε : ℝ}
    (hε : 0 < ε / 6 ∧ ε < 1 / 100) (d : Nat.Primes) (hd : InClass q d) :
    ∀ᶠ n : ℕ in atTop,
      primeError (classParameters q d hd).d (classParameters q d hd).N₀ (meetingScale n)
        ≤ meetingScale n ^ (8 * ε + 2⁻¹ - 1) :=
  meetings_tendsto.eventually (ceiling_by_own_assembly (classParameters q d hd) hε)

end RHClosure

assert_avoids RHClosure.two_scale_chain_core : New.grh riemannHypothesis RiemannHypothesis
assert_avoids RHClosure.two_scale_chain_witness : New.grh riemannHypothesis RiemannHypothesis
assert_avoids RHClosure.two_scale_chain_witness_at_meetings : New.grh riemannHypothesis RiemannHypothesis
assert_avoids RHClosure.ceiling_by_own_assembly : New.grh riemannHypothesis RiemannHypothesis
assert_avoids RHClosure.ceiling_at_meetings_by_own_assembly : New.grh riemannHypothesis RiemannHypothesis
#print axioms RHClosure.two_scale_chain_core
#print axioms RHClosure.two_scale_chain_witness
#print axioms RHClosure.two_scale_chain_witness_at_meetings
#print axioms RHClosure.ceiling_by_own_assembly
#print axioms RHClosure.ceiling_at_meetings_by_own_assembly
