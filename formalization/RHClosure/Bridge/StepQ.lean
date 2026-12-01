import Bridge.StepP

/-!
# E491 : l'obligation au raccord, énoncée sous le plafond de la classe

La somme `primeError`, les poids `lambdaClass` et le plafond (`classCeiling`) sont de Alpöge avec Claude
(paquet externe `GRH`, Apache 2.0). Notre part :

* Q1 : la trace de la cassure (poids `λ(p)` au premier `p`) est minorée par l'écart à la corde de la somme
  `F x = x·R(x) + x·log x/φ(M) + x·c` entre deux échelles `a < p < b` ;
* Q2 : l'obligation au raccord, avec bornes `Ba`, `Bb` sur la somme aux deux extrémités ;
* Q3 : l'obligation sous le plafond de la classe, à toute échelle `a ≥ x₀` ;
* Q4 : l'obligation aux rencontres consécutives `M_n < M_{n+1} < M_{n+2}`, pour `n` assez grand ;
* Q5 : le poids `λ` est nul hors de la classe `ν ≡ 1`, et vaut `2 log p` au premier de la classe non décomposé.

Ni `New.grh` ni `riemannHypothesis` ne sont appelés.
-/

open DirichletCharacter Real Finset Filter Data Parameters ZMod Module RHV3Lean

namespace RHClosure

/-- **Q1.** La trace de la cassure au premier `p` est minorée par l'écart de la somme à sa corde. -/
theorem break_trace_le_chord_gap (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] (p : ℕ) (hp : 1 ≤ p) {a b : ℝ}
    (ha : 0 < a) (hap : a < p) (hpb : (p : ℝ) < b) :
    lambdaClass d M p / p * ((p - a) * (b - p) / (b - a)) ≤
      ((b - p) * (a * primeError d M a + a * Real.log a / (Nat.totient M : ℝ) + a * (logDerivMean d M 1).re) +
        (p - a) * (b * primeError d M b + b * Real.log b / (Nat.totient M : ℝ) + b * (logDerivMean d M 1).re)) /
          (b - a) -
        ((p : ℝ) * primeError d M p + (p : ℝ) * Real.log p / (Nat.totient M : ℝ) +
          (p : ℝ) * (logDerivMean d M 1).re) := by
  have hp0 : (0 : ℝ) < p := ha.trans hap
  have hba : 0 < b - a := by linarith
  have hbA : b ≤ ((⌈b⌉₊ : ℕ) : ℝ) := Nat.le_ceil b
  set A : ℕ := ⌈b⌉₊ with hA
  have hAa : a ≤ (A : ℝ) := by linarith
  have hAp : (p : ℝ) ≤ A := by linarith
  have pA : p ≤ A := by exact_mod_cast hAp
  have ea := primeErrorHat_eq_sum d M A ha hAa
  have eb := primeErrorHat_eq_sum d M A (ha.trans (hap.trans hpb)) hbA
  have ep := primeErrorHat_eq_sum d M A hp0 hAp
  rw [ea, eb, ep]
  -- terme par terme
  set h : ℕ → ℝ := fun ν ↦ (b - p) * (a / ν - 1)⁺ + (p - a) * (b / ν - 1)⁺ - (b - a) * ((p : ℝ) / ν - 1)⁺ with hh
  have hsum : ∑ ν ∈ Icc 1 A, lambdaClass d M ν * h ν =
      (b - p) * ∑ ν ∈ Icc 1 A, lambdaClass d M ν * (a / ν - 1)⁺ +
        (p - a) * ∑ ν ∈ Icc 1 A, lambdaClass d M ν * (b / ν - 1)⁺ -
        (b - a) * ∑ ν ∈ Icc 1 A, lambdaClass d M ν * ((p : ℝ) / ν - 1)⁺ := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ν _ ↦ by simp only [hh]; ring
  have hnn : ∀ ν : ℕ, 0 ≤ lambdaClass d M ν * h ν := fun ν ↦ by
    refine mul_nonneg (lambdaClass_nonneg_and_abs_le d M ν).1 ?_
    have hid : (b - a) * ((p : ℝ) / ν - 1) = (b - p) * (a / ν - 1) + (p - a) * (b / ν - 1) := by
      rcases eq_or_ne (ν : ℝ) 0 with h0 | h0
      · rw [h0]; simp
      · field_simp; ring
    have := posPart_convex_aux (b - p) (p - a) (a / ν - 1) (b / ν - 1) (by linarith) (by linarith)
    rw [← hid, posPart_mul_of_nonneg' hba.le] at this
    simp only [hh]
    linarith
  have hp1 : p ∈ Icc 1 A := Finset.mem_Icc.2 ⟨hp, pA⟩
  have hhp : h p = (p - a) * (b - p) / ((b - a) * p) * (b - a) := by
    have h1 : ((a : ℝ) / p - 1)⁺ = 0 := by
      rw [posPart_real_eq]; apply sup_eq_right.2
      have : (a : ℝ) / p < 1 := (div_lt_one hp0).2 hap
      linarith
    have h2 : ((p : ℝ) / p - 1)⁺ = 0 := by
      rw [div_self hp0.ne', sub_self, posPart_real_eq, sup_idem]
    have h3 : ((b : ℝ) / p - 1)⁺ = b / p - 1 := by
      rw [posPart_real_eq]; apply sup_eq_left.2
      have : 1 < (b : ℝ) / p := (one_lt_div hp0).2 hpb
      linarith
    simp only [hh, h1, h2, h3]
    field_simp
    ring
  have hle : lambdaClass d M p * h p ≤ ∑ ν ∈ Icc 1 A, lambdaClass d M ν * h ν :=
    Finset.single_le_sum (f := fun ν ↦ lambdaClass d M ν * h ν) (fun ν _ ↦ hnn ν) hp1
  rw [hsum] at hle
  rw [hhp] at hle
  rw [← sub_nonneg]
  have key : ((b - p) * ∑ ν ∈ Icc 1 A, lambdaClass d M ν * (a / ν - 1)⁺ +
        (p - a) * ∑ ν ∈ Icc 1 A, lambdaClass d M ν * (b / ν - 1)⁺) / (b - a) -
        ∑ ν ∈ Icc 1 A, lambdaClass d M ν * ((p : ℝ) / ν - 1)⁺ -
        lambdaClass d M p / p * ((p - a) * (b - p) / (b - a)) =
      (((b - p) * ∑ ν ∈ Icc 1 A, lambdaClass d M ν * (a / ν - 1)⁺ +
        (p - a) * ∑ ν ∈ Icc 1 A, lambdaClass d M ν * (b / ν - 1)⁺ -
        (b - a) * ∑ ν ∈ Icc 1 A, lambdaClass d M ν * ((p : ℝ) / ν - 1)⁺) -
        lambdaClass d M p * ((p - a) * (b - p) / ((b - a) * p) * (b - a))) / (b - a) := by
    field_simp
  rw [key]
  apply div_nonneg _ hba.le
  linarith

/-- **Q2.** L'obligation au raccord : la somme au premier `p`, plus la trace de la cassure, est sous la corde
des bornes aux deux extrémités, plus l'écart de corde de `t·log t`. -/
theorem raccord_obligation (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] (p : ℕ) (hp : 1 ≤ p) {a b Ba Bb : ℝ}
    (ha : 0 < a) (hap : a < p) (hpb : (p : ℝ) < b) (hBa : primeError d M a ≤ Ba)
    (hBb : primeError d M b ≤ Bb) :
    (p : ℝ) * primeError d M p + lambdaClass d M p / p * ((p - a) * (b - p) / (b - a)) ≤
      ((b - p) * (a * Ba) + (p - a) * (b * Bb)) / (b - a) +
        (b - a) ^ 2 / (8 * (Nat.totient M : ℝ) * a) := by
  have hQ1 := break_trace_le_chord_gap d M p hp ha hap hpb
  have hp0 : (0 : ℝ) < p := ha.trans hap
  have hba : 0 < b - a := by linarith
  have hφ : (0 : ℝ) < (Nat.totient M : ℝ) := by
    exact_mod_cast Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne M))
  have hch := chord_mul_log_le ha (by linarith : a < b) ⟨hap.le, hpb.le⟩
  have hb0 : 0 < b := by linarith
  -- les termes de bord
  have h1 : (b - p) * (a * primeError d M a) ≤ (b - p) * (a * Ba) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBa ha.le) (by linarith)
  have h2 : (p - a) * (b * primeError d M b) ≤ (p - a) * (b * Bb) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBb hb0.le) (by linarith)
  have hid : ((b - p) * a + (p - a) * b) / (b - a) = p := by
    field_simp; ring
  have hlin : ((b - p) * (a * (logDerivMean d M 1).re) + (p - a) * (b * (logDerivMean d M 1).re)) / (b - a) =
      p * (logDerivMean d M 1).re := by
    calc _ = (((b - p) * a + (p - a) * b) / (b - a)) * (logDerivMean d M 1).re := by ring
      _ = _ := by rw [hid]
  have hdiv : (b - a) ^ 2 / (8 * (Nat.totient M : ℝ) * a) = ((b - a) ^ 2 / (8 * a)) / (Nat.totient M : ℝ) := by
    field_simp
  have hlog : (((b - p) * (a * Real.log a / (Nat.totient M : ℝ)) +
        (p - a) * (b * Real.log b / (Nat.totient M : ℝ))) / (b - a)) -
        (p : ℝ) * Real.log p / (Nat.totient M : ℝ) ≤ ((b - a) ^ 2 / (8 * a)) / (Nat.totient M : ℝ) := by
    have := div_le_div_of_nonneg_right hch hφ.le
    rw [sub_div] at this
    convert this using 2 <;> field_simp
  have hsplit : ((b - p) * (a * primeError d M a + a * Real.log a / (Nat.totient M : ℝ) +
        a * (logDerivMean d M 1).re) +
        (p - a) * (b * primeError d M b + b * Real.log b / (Nat.totient M : ℝ) +
          b * (logDerivMean d M 1).re)) / (b - a) =
      ((b - p) * (a * primeError d M a) + (p - a) * (b * primeError d M b)) / (b - a) +
        ((b - p) * (a * Real.log a / (Nat.totient M : ℝ)) +
          (p - a) * (b * Real.log b / (Nat.totient M : ℝ))) / (b - a) +
        ((b - p) * (a * (logDerivMean d M 1).re) + (p - a) * (b * (logDerivMean d M 1).re)) / (b - a) := by
    field_simp
    ring
  have hr : ((b - p) * (a * primeError d M a) + (p - a) * (b * primeError d M b)) / (b - a) ≤
      ((b - p) * (a * Ba) + (p - a) * (b * Bb)) / (b - a) :=
    div_le_div_of_nonneg_right (by linarith) hba.le
  rw [hsplit, hlin] at hQ1
  rw [hdiv]
  linarith

/-- **Q3.** L'obligation au raccord sous le plafond de la classe, à toute échelle `a ≥ x₀`. -/
theorem raccord_obligation_under_ceiling (q : ℕ) [NeZero q] {ε : ℝ} (hε : 0 < ε / 6 ∧ ε < 1 / 100)
    (d : Nat.Primes) (hd : InClass q d) :
    ∃ x₀ : ℝ, 0 < x₀ ∧ ∀ (p : ℕ) (a b : ℝ), x₀ ≤ a → a < p → (p : ℝ) < b →
      (p : ℝ) * primeError d (18480 * q) p +
          lambdaClass d (18480 * q) p / p * ((p - a) * (b - p) / (b - a)) ≤
        ((b - p) * (a * a ^ (8 * ε + 2⁻¹ - 1)) + (p - a) * (b * b ^ (8 * ε + 2⁻¹ - 1))) / (b - a) +
          (b - a) ^ 2 / (8 * (Nat.totient (18480 * q) : ℝ) * a) := by
  obtain ⟨X, hX⟩ := eventually_atTop.1 (classCeiling q hε d hd).2
  refine ⟨max X 1, lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
  intro p a b hxa hap hpb
  have ha1 : (1 : ℝ) ≤ a := (le_max_right X 1).trans hxa
  have ha : 0 < a := lt_of_lt_of_le one_pos ha1
  have hp1 : (1 : ℝ) < p := lt_of_le_of_lt ha1 hap
  have hp : 1 ≤ p := (Nat.one_lt_cast.1 hp1).le
  have hXa : X ≤ a := (le_max_left X 1).trans hxa
  exact raccord_obligation (d : ℕ) (18480 * q) p hp ha hap hpb (hX a hXa) (hX b (by linarith))

/-- Les échelles de rencontre sont strictement croissantes d'un cran. -/
theorem meetingScale_lt_succ (n : ℕ) : meetingScale n < meetingScale (n + 1) := by
  unfold meetingScale fnPrimeAtRank
  exact_mod_cast Nat.nth_strictMono Nat.infinite_setOf_prime (by omega : n + 1 < n + 1 + 1)

/-- **Q4.** L'obligation au raccord aux rencontres consécutives, pour `n` assez grand. -/
theorem raccord_obligation_at_meetings (q : ℕ) [NeZero q] {ε : ℝ} (hε : 0 < ε / 6 ∧ ε < 1 / 100)
    (d : Nat.Primes) (hd : InClass q d) :
    ∀ᶠ n : ℕ in atTop,
      meetingScale (n + 1) * primeError d (18480 * q) (meetingScale (n + 1)) +
          lambdaClass d (18480 * q) (fnPrimeAtRank (n + 2)) / meetingScale (n + 1) *
            ((meetingScale (n + 1) - meetingScale n) * (meetingScale (n + 2) - meetingScale (n + 1)) /
              (meetingScale (n + 2) - meetingScale n)) ≤
        ((meetingScale (n + 2) - meetingScale (n + 1)) * (meetingScale n * meetingScale n ^ (8 * ε + 2⁻¹ - 1)) +
            (meetingScale (n + 1) - meetingScale n) *
              (meetingScale (n + 2) * meetingScale (n + 2) ^ (8 * ε + 2⁻¹ - 1))) /
          (meetingScale (n + 2) - meetingScale n) +
        (meetingScale (n + 2) - meetingScale n) ^ 2 /
          (8 * (Nat.totient (18480 * q) : ℝ) * meetingScale n) := by
  obtain ⟨x₀, _, hx₀⟩ := raccord_obligation_under_ceiling q hε d hd
  filter_upwards [meetings_tendsto.eventually_ge_atTop x₀] with n hn
  have hn' : x₀ ≤ meetingScale n := hn
  exact hx₀ (fnPrimeAtRank (n + 2)) (meetingScale n) (meetingScale (n + 2)) hn'
    (meetingScale_lt_succ n) (meetingScale_lt_succ (n + 1))

/-- **Q5a.** Le poids `λ` est nul hors de la classe `ν ≡ 1 (mod M)`. -/
theorem lambdaClass_eq_zero_of_not_class (d : ℕ) [Fact d.Prime] (M : ℕ) (ν : ℕ) (h : (ν : ZMod M) ≠ 1) :
    lambdaClass d M ν = 0 := by
  simp [lambdaClass, Set.indicator, h]

/-- **Q5b.** Au premier `p ≡ 1 (mod M)` non décomposé dans le corps (`χ_K(p) = −1`), le poids vaut `2 log p`. -/
theorem lambdaClass_prime_of_class (d : ℕ) [Fact d.Prime] (M : ℕ) (p : ℕ) (hp : p.Prime)
    (h1 : (p : ZMod M) = 1) (hχ : chiK d (p : ZMod d) = -1) :
    lambdaClass d M p = 2 * Real.log p := by
  unfold lambdaClass
  have hi : (@ArithmeticFunction.vonMangoldt.residueClass M 1) p = ArithmeticFunction.vonMangoldt p :=
    Set.indicator_of_mem (show p ∈ {n : ℕ | (n : ZMod M) = 1} from h1) _
  rw [hi, ArithmeticFunction.vonMangoldt_apply_prime hp, hχ]
  push_cast
  ring

end RHClosure

assert_avoids RHClosure.break_trace_le_chord_gap : New.grh riemannHypothesis RiemannHypothesis
assert_avoids RHClosure.raccord_obligation : New.grh riemannHypothesis RiemannHypothesis
assert_avoids RHClosure.raccord_obligation_under_ceiling : New.grh riemannHypothesis RiemannHypothesis
assert_avoids RHClosure.raccord_obligation_at_meetings : New.grh riemannHypothesis RiemannHypothesis
assert_avoids RHClosure.lambdaClass_eq_zero_of_not_class : New.grh riemannHypothesis RiemannHypothesis
assert_avoids RHClosure.lambdaClass_prime_of_class : New.grh riemannHypothesis RiemannHypothesis
#print axioms RHClosure.break_trace_le_chord_gap
#print axioms RHClosure.raccord_obligation
#print axioms RHClosure.raccord_obligation_under_ceiling
#print axioms RHClosure.raccord_obligation_at_meetings
#print axioms RHClosure.lambdaClass_eq_zero_of_not_class
#print axioms RHClosure.lambdaClass_prime_of_class
