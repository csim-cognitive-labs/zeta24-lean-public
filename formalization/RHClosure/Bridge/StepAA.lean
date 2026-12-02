import Bridge.StepT
import Bridge.StepZ

/-!
# E495 (AA) : la chaîne à deux échelles écrite aux trois points de l'écart de corde

Pré-enregistrement : `RHV6Fresh/PREENREGISTREMENT_E495_LA_CHAINE_D_ALPOGE_VERS_L_ECART_DE_CORDE_20261202.md`.
AA1 : plancher trivial de `R`. AA2 : réels. AA3 : reste exact et fenêtre lointaine en un point.
AA4 : l'écart de corde exact (T1) écrit avec trois jeux de données.
Ni `New.grh` ni `riemannHypothesis` ne sont appelés.
-/

open DirichletCharacter Real Finset Filter Data Parameters ZMod Module RHV3Lean

namespace RHClosure

/-- **AA1.** Plancher trivial : `-(log x/φ(M)) - c ≤ R_M(x)`, vient de `λ ≥ 0`. -/
theorem primeError_floor (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] {x : ℝ} (hx : 0 < x) :
    -(Real.log x / (Nat.totient M : ℝ)) - (logDerivMean d M 1).re ≤ primeError d M x := by
  have hs := primeErrorHat_eq_sum d M ⌈x⌉₊ hx (Nat.le_ceil x)
  have hnn : 0 ≤ ∑ ν ∈ Icc 1 ⌈x⌉₊, lambdaClass d M ν * (x / ν - 1)⁺ :=
    Finset.sum_nonneg fun ν _ ↦
      mul_nonneg (lambdaClass_nonneg_and_abs_le d M ν).1 (posPart_nonneg _)
  rw [← hs] at hnn
  by_contra hneg
  push_neg at hneg
  have h1 : primeError d M x + Real.log x / (Nat.totient M : ℝ) + (logDerivMean d M 1).re < 0 := by
    linarith
  have h2 := mul_neg_of_pos_of_neg hx h1
  have h3 : x * (primeError d M x + Real.log x / (Nat.totient M : ℝ) + (logDerivMean d M 1).re) =
      x * primeError d M x + x * Real.log x / (Nat.totient M : ℝ) + x * (logDerivMean d M 1).re := by
    ring
  linarith

/-- **AA2.** Plafonds aux deux extrémités, plancher au milieu : borne de l'écart de corde. -/
theorem chord_gap_le_of_ceilings_and_floor {a p b Ra Rb Rp Ba Bb C : ℝ} (ha : 0 < a) (hap : a < p)
    (hpb : p < b) (hRa : Ra ≤ Ba) (hRb : Rb ≤ Bb) (hRp : -C ≤ Rp) :
    ((b - p) * (a * Ra) + (p - a) * (b * Rb)) / (b - a) - p * Rp ≤
      ((b - p) * (a * Ba) + (p - a) * (b * Bb)) / (b - a) + p * C := by
  have hba : 0 < b - a := by linarith
  have hp0 : 0 < p := by linarith
  have hb0 : 0 < b := by linarith
  have h1 : (b - p) * (a * Ra) ≤ (b - p) * (a * Ba) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRa ha.le) (by linarith)
  have h2 : (p - a) * (b * Rb) ≤ (p - a) * (b * Bb) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRb hb0.le) (by linarith)
  have h3 : ((b - p) * (a * Ra) + (p - a) * (b * Rb)) / (b - a) ≤
      ((b - p) * (a * Ba) + (p - a) * (b * Bb)) / (b - a) :=
    div_le_div_of_nonneg_right (by linarith) hba.le
  have h4 : p * (-C) ≤ p * Rp := mul_le_mul_of_nonneg_left hRp hp0.le
  linarith

/-- Valeur de la fenêtre lointaine des données `D` : `R_{N₀}(x₁) - (S/T)·R_1(x₁)`. -/
noncomputable def farWindowValue {P : Parameters} (D : Data P) : ℝ :=
  primeError P.d P.N₀ D.x₁ - towerDeg D.s / #D.thick * primeError P.d 1 D.x₁

/-- Part du reste exact : `rem / (a · #épaisses)`. -/
noncomputable def remainderShare {P : Parameters} (D : Data P) : ℝ :=
  D.remainder / ((D.a : ℝ) * (#D.thick : ℝ))

/-- **AA3.** Pour tout `x` assez grand : `R(x) = rem/(a·T) + W` (égalité), `W ≤ e^{-t}`, et (⋆). -/
theorem two_scale_split (P : Parameters) {ε : ℝ} (h : 0 < ε / 6 ∧ ε < 1 / 100) :
    ∀ᶠ x in atTop, ∃ D : Data P, D.x = x ∧
      D.logX₁ ∈ Set.Icc (1e6 * Real.log x) ((1e6 * Real.log x) ^ 2) ∧
      primeError P.d P.N₀ x = remainderShare D + farWindowValue D ∧
      farWindowValue D ≤ Real.exp (-(1e6 * Real.log x)) ∧
      D.m * D.remainder ≤ D.logB ^ 2 * D.budget := by
  filter_upwards [two_scale_chain_core P h] with x hD
  obtain ⟨D, hx, hu, hw, hrem, hstar, hlog, hT⟩ := hD
  have hb : Real.log D.b = D.logB := Real.log_exp _
  rw [hb] at hT
  have hL : 0 < D.logB := HasLogBound.pos D
  have ha : (0 : ℝ) < (D.a : ℝ) := HasLogBound.pos D
  have hSn : 0 < towerDeg D.s := Nat.pos_of_ne_zero (NeZero.ne _)
  have hS : (0 : ℝ) < (towerDeg D.s : ℝ) := by exact_mod_cast hSn
  have hTpos : (0 : ℝ) < (#D.thick : ℝ) := by
    have h1 : (0 : ℝ) < (towerDeg D.s : ℝ) / D.logB := div_pos hS hL
    linarith
  have htops : (#D.tops : ℕ) = towerDeg D.s := by
    first
      | (simp [Data.tops, Parameters.card_placeClass_eq])
      | exact Parameters.card_placeClass_eq _ _ _
      | exact P.card_placeClass_eq _ _
  rw [hx, htops] at hrem
  have key := two_scale_remainder_solve (a := (D.a : ℝ)) (T := (#D.thick : ℝ))
    (S := (towerDeg D.s : ℝ)) (R₀ := primeError P.d P.N₀ x)
    (R₁ := primeError P.d P.N₀ D.x₁) (Q := primeError P.d 1 D.x₁) (rem := D.remainder)
    ha hTpos hrem
  exact ⟨D, hx, hu, key, hw, hstar⟩

/-- **AA4.** L'écart de corde exact (T1) écrit avec trois jeux de données aux points `a < x < b`. -/
theorem junction_two_scale_exact (P : Parameters) {ε : ℝ} (h : 0 < ε / 6 ∧ ε < 1 / 100) :
    ∃ x₀ : ℝ, 0 < x₀ ∧ ∀ (A : ℕ) (a x b : ℝ), x₀ ≤ a → a < x → x < b → b ≤ A →
      ∃ Da Dx Db : Data P, Da.x = a ∧ Dx.x = x ∧ Db.x = b ∧
        (∑ ν ∈ (Finset.Icc 1 A).filter (fun ν : ℕ ↦ a < ν ∧ (ν : ℝ) < b),
            lambdaClass P.d P.N₀ ν * (tentKernel a x b ν / ν) -
          (((b - x) * (∫ t in a..x, (t - a) / t) + (x - a) * (∫ t in x..b, (b - t) / t)) / (b - a)) /
            (Nat.totient P.N₀ : ℝ) =
          ((b - x) * (a * (remainderShare Da + farWindowValue Da)) +
              (x - a) * (b * (remainderShare Db + farWindowValue Db))) / (b - a) -
            x * (remainderShare Dx + farWindowValue Dx)) ∧
        farWindowValue Da ≤ Real.exp (-(1e6 * Real.log a)) ∧
        farWindowValue Db ≤ Real.exp (-(1e6 * Real.log b)) ∧
        Da.m * Da.remainder ≤ Da.logB ^ 2 * Da.budget ∧
        Db.m * Db.remainder ≤ Db.logB ^ 2 * Db.budget := by
  obtain ⟨x₁, H⟩ := Filter.eventually_atTop.1 (two_scale_split P h)
  refine ⟨max x₁ 1, lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
  intro A a x b hxa hax hxb hbA
  have ha1 : (1 : ℝ) ≤ a := (le_max_right x₁ 1).trans hxa
  have ha : 0 < a := lt_of_lt_of_le one_pos ha1
  have hx₁a : x₁ ≤ a := (le_max_left x₁ 1).trans hxa
  obtain ⟨Da, hDa, -, hRa, hfa, hsa⟩ := H a hx₁a
  obtain ⟨Dx, hDx, -, hRx, -, -⟩ := H x (by linarith)
  obtain ⟨Db, hDb, -, hRb, hfb, hsb⟩ := H b (by linarith)
  have key := chord_gap_mul_primeError_eq P.d P.N₀ A ha hax hxb hbA
  rw [hRa, hRx, hRb] at key
  exact ⟨Da, Dx, Db, hDa, hDx, hDb, key.symm, hfa, hfb, hsa, hsb⟩

end RHClosure

assert_avoids RHClosure.primeError_floor : New.grh riemannHypothesis RiemannHypothesis
assert_avoids RHClosure.two_scale_split : New.grh riemannHypothesis RiemannHypothesis
assert_avoids RHClosure.junction_two_scale_exact : New.grh riemannHypothesis RiemannHypothesis
#print axioms RHClosure.primeError_floor
#print axioms RHClosure.chord_gap_le_of_ceilings_and_floor
#print axioms RHClosure.two_scale_split
#print axioms RHClosure.junction_two_scale_exact
