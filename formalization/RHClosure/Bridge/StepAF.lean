import Bridge.StepAD

/-!
# E497 : le plafond global au rang du raccord ; plafond « pour `x` assez grand » ⟹ plafond à toute échelle `x ≥ 1`

Pré-enregistrement : `RHV6Fresh/PREENREGISTREMENT_E497_LE_PLAFOND_GLOBAL_AU_RANG_DU_RACCORD_20261202.md`.
Le plafond, le reste exact, l'inégalité (⋆) et la fenêtre sont de Levent Alpöge avec Claude (paquet externe GRH,
Apache 2.0). AF4 et AF5 en dépendent (par `ceiling_by_own_assembly`) : ce n'est pas une fermeture indépendante.
AF1 à AF3 ne dépendent que de la somme finie externe. Ni `New.grh`, ni `riemannHypothesis`, ni
`eventually_primeError_le_rpow` ne sont appelés ; AF5 n'utilise ni `no_off_carrier_by_own_assembly` ni
`riemannHypothesis_by_own_assembly` (aucune vacuité de `OffCarrier`).
-/

open DirichletCharacter Real Finset Filter Data Parameters ZMod Module RHV3Lean

namespace RHClosure

/-- **AF1.** « Pour `n` assez grand » n'implique pas la valeur au rang `0`. -/
theorem eventually_le_not_pointwise :
    ∃ f : ℕ → ℝ, (∀ᶠ n in atTop, f n ≤ 0) ∧ ¬ f 0 ≤ 0 := by
  refine ⟨fun n => if n = 0 then 1 else 0, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have : n ≠ 0 := by omega
    simp [this]
  · simp

/-- **AF2.** Borne de l'erreur première sur un segment initial `1 ≤ x ≤ A`. -/
theorem primeError_le_on_initial_segment (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] (A : ℕ) {x : ℝ}
    (hx1 : 1 ≤ x) (hxA : x ≤ A) :
    primeError d M x ≤ 2 * A + |(logDerivMean d M 1).re| := by
  have hx : 0 < x := by linarith
  have hs := primeErrorHat_eq_sum d M A hx hxA
  have hterm : ∀ ν ∈ Icc 1 A, lambdaClass d M ν * (x / ν - 1)⁺ ≤ 2 * x := by
    intro ν hν
    have hν1 : 1 ≤ ν := (Finset.mem_Icc.1 hν).1
    have hνpos : (0 : ℝ) < ν := by exact_mod_cast hν1
    obtain ⟨h0, habs⟩ := lambdaClass_nonneg_and_abs_le d M ν
    have hle : lambdaClass d M ν ≤ 2 * ν := le_trans (le_abs_self _) habs
    have hxν : 0 ≤ x / ν := div_nonneg hx.le hνpos.le
    have hpos : (x / ν - 1)⁺ ≤ x / ν := by
      rw [posPart_real_eq]
      exact max_le (by linarith) hxν
    calc lambdaClass d M ν * (x / ν - 1)⁺ ≤ (2 * ν) * (x / ν) :=
          mul_le_mul hle hpos (posPart_nonneg _) (by positivity)
      _ = 2 * x := by field_simp
  have hsum : ∑ ν ∈ Icc 1 A, lambdaClass d M ν * (x / ν - 1)⁺ ≤ (A : ℝ) * (2 * x) := by
    calc ∑ ν ∈ Icc 1 A, lambdaClass d M ν * (x / ν - 1)⁺ ≤ ∑ _ν ∈ Icc 1 A, (2 * x) :=
          Finset.sum_le_sum hterm
      _ = (A : ℝ) * (2 * x) := by simp [Finset.sum_const, Nat.card_Icc]
  have hφ : 0 ≤ (Nat.totient M : ℝ) := Nat.cast_nonneg _
  have hlog : 0 ≤ x * Real.log x / (Nat.totient M : ℝ) :=
    div_nonneg (mul_nonneg hx.le (Real.log_nonneg hx1)) hφ
  have hc : -(|(logDerivMean d M 1).re|) ≤ (logDerivMean d M 1).re := neg_abs_le _
  have hxc : x * (-(|(logDerivMean d M 1).re|)) ≤ x * (logDerivMean d M 1).re :=
    mul_le_mul_of_nonneg_left hc hx.le
  have key : x * primeError d M x ≤ x * (2 * A + |(logDerivMean d M 1).re|) := by
    nlinarith [hs, hsum, hlog, hxc]
  exact le_of_mul_le_mul_left key hx

/-- **AF3.** Un plafond « pour `x` assez grand » donne un plafond à toute échelle `x ≥ 1`, avec une constante. -/
theorem ceiling_everywhere_with_constant (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] {θ : ℝ}
    (h : ∀ᶠ x in atTop, primeError d M x ≤ x ^ θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → primeError d M x ≤ C * x ^ θ := by
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.1 h
  have hA1 : (1 : ℝ) ≤ ((⌈max x₀ 1⌉₊ : ℕ) : ℝ) := le_trans (le_max_right _ _) (Nat.le_ceil _)
  have hx₀A : x₀ ≤ ((⌈max x₀ 1⌉₊ : ℕ) : ℝ) := le_trans (le_max_left _ _) (Nat.le_ceil _)
  set A : ℕ := ⌈max x₀ 1⌉₊ with hAdef
  set B : ℝ := 2 * (A : ℝ) + |(logDerivMean d M 1).re| with hBdef
  have hB : 0 ≤ B := by
    have : 0 ≤ |(logDerivMean d M 1).re| := abs_nonneg _
    have hA0 : (0 : ℝ) ≤ A := by linarith
    rw [hBdef]; linarith
  have hApos : 0 < (A : ℝ) ^ θ := Real.rpow_pos_of_pos (by linarith) θ
  set m : ℝ := min 1 ((A : ℝ) ^ θ) with hmdef
  have hm : 0 < m := lt_min one_pos hApos
  set C : ℝ := max 1 (B / m) with hCdef
  have hC0 : 0 < C := lt_max_of_lt_left one_pos
  refine ⟨C, hC0, fun x hx1 => ?_⟩
  have hx0 : 0 < x := by linarith
  have hxθ : 0 ≤ x ^ θ := Real.rpow_nonneg hx0.le θ
  by_cases hx : x₀ ≤ x
  · calc primeError d M x ≤ x ^ θ := hx₀ x hx
      _ = 1 * x ^ θ := by ring
      _ ≤ C * x ^ θ := mul_le_mul_of_nonneg_right (le_max_left _ _) hxθ
  · push_neg at hx
    have hR := primeError_le_on_initial_segment d M A hx1 (by linarith)
    have hmx : m ≤ x ^ θ := by
      rcases le_or_gt 0 θ with hθ | hθ
      · exact le_trans (min_le_left _ _) (Real.one_le_rpow hx1 hθ)
      · exact le_trans (min_le_right _ _)
          (Real.rpow_le_rpow_of_nonpos hx0 (by linarith) hθ.le)
    calc primeError d M x ≤ B := hR
      _ = B / m * m := by field_simp
      _ ≤ C * x ^ θ := mul_le_mul (le_max_right _ _) hmx hm.le hC0.le

/-- **AF4.** Le plafond à toutes les rencontres `M_n`, avec une constante indépendante de `n`.
Dépend de la preuve externe (reste exact, (⋆), fenêtre). Ce n'est pas une fermeture indépendante. -/
theorem ceiling_at_every_meeting (q : ℕ) [NeZero q] {ε : ℝ}
    (hε : 0 < ε / 6 ∧ ε < 1 / 100) (d : Nat.Primes) (hd : InClass q d) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      primeError (classParameters q d hd).d (classParameters q d hd).N₀ (meetingScale n)
        ≤ C * meetingScale n ^ (8 * ε + 2⁻¹ - 1) := by
  obtain ⟨C, hC, h⟩ := ceiling_everywhere_with_constant (classParameters q d hd).d
    (classParameters q d hd).N₀ (ceiling_by_own_assembly (classParameters q d hd) hε)
  exact ⟨C, hC, fun n => h _ (one_le_meetingScale n)⟩

/-- **AF5.** Le plafond au raccord sortant de tout porteur OFF, constante indépendante du rang.
Dépend de la preuve externe. N'utilise aucune vacuité de `OffCarrier`. -/
theorem ceiling_at_offCarrier_junction (q : ℕ) [NeZero q] {ε : ℝ}
    (hε : 0 < ε / 6 ∧ ε < 1 / 100) (d : Nat.Primes) (hd : InClass q d) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : RHV6Fresh.OffCarrier,
      primeError (classParameters q d hd).d (classParameters q d hd).N₀
          ((fnPrimeAtRank (K.n + 1) : ℕ) : ℝ)
        ≤ C * ((fnPrimeAtRank (K.n + 1) : ℕ) : ℝ) ^ (8 * ε + 2⁻¹ - 1) := by
  obtain ⟨C, hC, h⟩ := ceiling_at_every_meeting q hε d hd
  first
    | exact ⟨C, hC, fun K => h K.n⟩
    | exact ⟨C, hC, fun K => by simpa [meetingScale] using h K.n⟩

end RHClosure

assert_avoids RHClosure.primeError_le_on_initial_segment : New.grh riemannHypothesis eventually_primeError_le_rpow
assert_avoids RHClosure.ceiling_everywhere_with_constant : New.grh riemannHypothesis eventually_primeError_le_rpow
assert_avoids RHClosure.ceiling_at_every_meeting : New.grh riemannHypothesis eventually_primeError_le_rpow
assert_avoids RHClosure.ceiling_at_offCarrier_junction : New.grh riemannHypothesis eventually_primeError_le_rpow RHClosure.no_off_carrier_by_own_assembly RHClosure.riemannHypothesis_by_own_assembly

#print axioms RHClosure.eventually_le_not_pointwise
#print axioms RHClosure.primeError_le_on_initial_segment
#print axioms RHClosure.ceiling_everywhere_with_constant
#print axioms RHClosure.ceiling_at_every_meeting
#print axioms RHClosure.ceiling_at_offCarrier_junction
