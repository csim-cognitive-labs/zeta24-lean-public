import Bridge.StepN

/-!
# E489 : le plafond avec témoin de fenêtre, le transfert aux échelles entre rencontres

O1 reprend, un pas plus tôt, la preuve d'Alpöge avec Claude de `eventually_primeError_le_rpow` (paquet externe
`GRH`, Apache 2.0) : on garde le témoin `(X, u)` de la fenêtre. O2 le spécialise aux rencontres `M_n`.
O3 (transfert de `x` à `y ≥ x`), O4 (terme propre), O5 (des rencontres à toute échelle, l'hypothèse sur les
écarts de rencontres étant un argument explicite) et O6 (critère à partir des rencontres) sont notre part.
Ni `New.grh` ni `riemannHypothesis` ne sont appelés.
-/

open DirichletCharacter Real Finset Filter Data Parameters ZMod Module RHV3Lean

namespace RHClosure

/-- **O1.** Leur preuve de `eventually_primeError_le_rpow`, un pas plus tôt : on garde le témoin de fenêtre. -/
theorem ceiling_with_window_witness (P : Parameters) {ε : ℝ} (h : 0 < ε / 6 ∧ ε < 1 / 100) :
    ∀ᶠ x in atTop, ∃ X ∈ Set.Icc (0 : ℝ) (Real.exp (1e6 * Real.log x)),
      ∃ u ∈ Set.Icc (1e6 * Real.log x) ((1e6 * Real.log x) ^ 2),
        primeError P.d P.N₀ (Real.exp u) - X * primeError P.d 1 (Real.exp u) ≤ Real.exp (-(1e6 * Real.log x)) ∧
        primeError P.d P.N₀ x - (primeError P.d P.N₀ (Real.exp u) - X * primeError P.d 1 (Real.exp u))
          + Real.exp (-(1e6 * Real.log x)) ≤ x ^ (8 * ε + 2⁻¹ - 1) := by
  filter_upwards [h.elim (exists_data P), tendsto_log_atTop.const_mul_atTop (r := 1e6) (by bound)
    ((isPolar_primeError PrimeSevenModEight.mod_eight (P.coprime_N₁_d
    0).coprime_mul_right).exists_window_sub_mul_le (isPolar_primeError PrimeSevenModEight.mod_eight
    P.d.coprime_one_left))] with x ⟨D, _, _, l, e, H'⟩ W
  subst x; simp only [log_exp, Set.mem_preimage, ← exp_mul] at *
  obtain := D.hasLogLower_of_le H', D.scale
  obtain ⟨u, ⟨a, b⟩, w⟩ := W (towerDeg D.s / #D.thick) ⟨by bound, D.le_of_hasLogBound⟩
  let D' := {D with logX₁ := u, scale := by grw [b, l] <;> grind}
  have := D'.hasLogLower_of_le H'
  have e1 : primeError P.d P.N₀ D.x = D'.m * D'.remainder / D'.m / D'.a / #D.thick + (primeError P.d P.N₀
      D'.x₁ - towerDeg D.s / #D.thick * primeError P.d 1 D'.x₁) := by simp [remainder_eq, tops,
      card_placeClass_eq, field, HasLogBound.pos D', ne_of_gt]
  refine ⟨towerDeg D.s / #D.thick, ⟨by bound, D.le_of_hasLogBound⟩, u, ⟨a, b⟩, w, ?_⟩
  calc _ = D'.m * D'.remainder / D'.m / D'.a / #D.thick + exp (-(1e6 * D.logX)) := by linarith [e1]
    _ ≤ D'.logB ^ 2 * D'.budget / D'.m / D'.a / #D.thick + exp (-(1e6 * D.logX)) := by
      grw [star_inequality]
    _ ≤ _ := D'.le_of_hasLogBound (by grind)

/-- **O2.** O1 aux rencontres, pour chaque premier `d` de la classe. -/
theorem ceiling_with_window_witness_at_meetings (q : ℕ) [NeZero q] {ε : ℝ} (hε : 0 < ε / 6 ∧ ε < 1 / 100)
    (d : Nat.Primes) (hd : InClass q d) :
    ∀ᶠ n : ℕ in atTop, ∃ X ∈ Set.Icc (0 : ℝ) (Real.exp (alpogeT n)),
      ∃ u ∈ Set.Icc (alpogeT n) (alpogeT n ^ 2),
        primeError d (18480 * q) (Real.exp u) - X * primeError d 1 (Real.exp u) ≤ Real.exp (-alpogeT n) ∧
        primeError d (18480 * q) (meetingScale n) - (primeError d (18480 * q) (Real.exp u) - X * primeError d 1 (Real.exp u))
          + Real.exp (-alpogeT n) ≤ meetingScale n ^ (8 * ε + 2⁻¹ - 1) := by
  have h : d = (9240 * q - 1 : ZMod (18480 * q)) := hd
  let P := mk _ d ⟨q, rfl⟩ d.2 (by
    simp [← natCast_eq_zero_iff, h]; norm_cast; simp [↓natCast_eq_zero_iff, ← mul_assoc,
      mul_dvd_mul_iff_right])
  exact meetings_tendsto.eventually (ceiling_with_window_witness P hε)

/-- **O3.** Transfert : la somme à `x` est sous la somme à `y ≥ x` plus `log (y/x)/φ(M)`. -/
theorem primeError_le_add_log (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    primeError d M x ≤ primeError d M y + Real.log (y / x) / (Nat.totient M : ℝ) := by
  have hy : 0 < y := hx.trans_le hxy
  have hyA : y ≤ (⌈y⌉₊ : ℕ) := Nat.le_ceil y
  have hA0 : (0 : ℝ) < (⌈y⌉₊ : ℕ) := hy.trans_le hyA
  rw [primeError_eq_sum ⌈y⌉₊ hx (hxy.trans hyA), primeError_eq_sum ⌈y⌉₊ hy hyA]
  have hlog : Real.log (y / x) = Real.log y - Real.log x := Real.log_div hy.ne' hx.ne'
  have h1 : ((⌈y⌉₊ : ℕ) : ℝ) / y ≤ ((⌈y⌉₊ : ℕ) : ℝ) / x := div_le_div_of_nonneg_left hA0.le hx hxy
  have hterm : ∀ ν : ℕ, lambdaClass d M ν * (((⌈y⌉₊ : ℕ) : ℝ) / ν - ((⌈y⌉₊ : ℕ) : ℝ) / x)⁺ / ((⌈y⌉₊ : ℕ) : ℝ) ≤
      lambdaClass d M ν * (((⌈y⌉₊ : ℕ) : ℝ) / ν - ((⌈y⌉₊ : ℕ) : ℝ) / y)⁺ / ((⌈y⌉₊ : ℕ) : ℝ) := fun ν ↦ by
    have h2 := posPart_mono (show ((⌈y⌉₊ : ℕ) : ℝ) / ν - ((⌈y⌉₊ : ℕ) : ℝ) / x ≤
      ((⌈y⌉₊ : ℕ) : ℝ) / ν - ((⌈y⌉₊ : ℕ) : ℝ) / y by linarith)
    have hl := (lambdaClass_nonneg_and_abs_le d M ν).1
    have h3 := mul_le_mul_of_nonneg_left h2 hl
    first
      | exact div_le_div_of_nonneg_right h3 hA0.le
      | gcongr
  have hsum := Finset.sum_le_sum (s := Icc 1 ⌈y⌉₊) (fun ν _ ↦ hterm ν)
  rw [hlog, sub_div]
  linarith

/-- **O4.** Le terme propre de la rencontre `M_n = p_{n+1}` est nul. -/
theorem meeting_own_term_zero (d : ℕ) [Fact d.Prime] (M : ℕ) (n : ℕ) :
    lambdaClass d M (fnPrimeAtRank (n + 1)) * (meetingScale n / ((fnPrimeAtRank (n + 1) : ℕ) : ℝ) - 1) = 0 := by
  have hp : ((fnPrimeAtRank (n + 1) : ℕ) : ℝ) ≠ 0 := by
    unfold fnPrimeAtRank
    exact_mod_cast (Nat.prime_nth_prime _).ne_zero
  unfold meetingScale
  rw [div_self hp]
  simp

/-- **O5.** Des rencontres à toute échelle, l'hypothèse sur les écarts de rencontres étant explicite. -/
theorem ceiling_everywhere_of_meetings_and_gaps (q : ℕ) [NeZero q] {β β' : ℝ} (hβ1 : β ≤ 1) (hββ' : β < β')
    (d : Nat.Primes)
    (hc : ∀ᶠ n : ℕ in atTop, primeError d (18480 * q) (meetingScale n) ≤ meetingScale n ^ (β - 1))
    (hg : ∀ᶠ n : ℕ in atTop, Real.log (meetingScale (n + 1) / meetingScale n) ≤ meetingScale (n + 1) ^ (β - 1)) :
    ∀ᶠ x in atTop, primeError d (18480 * q) x ≤ x ^ (β' - 1) := by
  obtain ⟨N₁, hN⟩ := eventually_atTop.1 (hc.and (hg.and (eventually_ge_atTop 0)))
  have ev2 : ∀ᶠ x : ℝ in atTop, 2 ≤ x ^ (β' - β) :=
    (tendsto_rpow_atTop (sub_pos.2 hββ')).eventually_ge_atTop 2
  filter_upwards [eventually_gt_atTop (meetingScale N₁), ev2] with x hx1 hx2
  have hinf : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOf_prime
  have hMpos : ∀ n : ℕ, (0 : ℝ) < meetingScale n := fun n ↦ by
    unfold meetingScale fnPrimeAtRank
    exact_mod_cast (Nat.prime_nth_prime _).pos
  have hx0 : 0 < x := (hMpos N₁).trans hx1
  have hlarge : N₁ + 1 < Nat.count Nat.Prime ⌈x⌉₊ := by
    rw [Nat.lt_nth_iff_count_lt hinf]
    have : (Nat.nth Nat.Prime (N₁ + 1) : ℝ) < x := hx1
    exact Nat.lt_ceil.2 this
  obtain ⟨n, hn⟩ : ∃ n, Nat.count Nat.Prime ⌈x⌉₊ = n + 1 + 1 := ⟨Nat.count Nat.Prime ⌈x⌉₊ - 2, by omega⟩
  have hnN : N₁ ≤ n := by omega
  have h_le : ⌈x⌉₊ ≤ Nat.nth Nat.Prime (n + 1 + 1) :=
    (Nat.count_le_iff_le_nth hinf).1 (by omega)
  have h_lt : Nat.nth Nat.Prime (n + 1) < ⌈x⌉₊ :=
    (Nat.lt_nth_iff_count_lt hinf).1 (by omega)
  have hxM : meetingScale n < x := Nat.lt_ceil.1 h_lt
  have hxM' : x ≤ meetingScale (n + 1) :=
    (Nat.le_ceil x).trans (by unfold meetingScale fnPrimeAtRank; exact_mod_cast h_le)
  obtain ⟨hc1, -⟩ := (hN (n + 1) (by omega))
  obtain ⟨-, hg1, -⟩ := hN n hnN
  have hT := primeError_le_add_log (d : ℕ) (18480 * q) hx0 hxM'
  have hφ : (1 : ℝ) ≤ (Nat.totient (18480 * q) : ℝ) :=
    Nat.one_le_cast.2 (Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _)))
  have hMn := hMpos n
  have hlogle : Real.log (meetingScale (n + 1) / x) ≤ Real.log (meetingScale (n + 1) / meetingScale n) :=
    Real.log_le_log (div_pos ((hMpos _)) hx0) (div_le_div_of_nonneg_left (hMpos _).le hMn hxM.le)
  have hlog0 : 0 ≤ Real.log (meetingScale (n + 1) / x) :=
    Real.log_nonneg ((one_le_div hx0).2 hxM')
  have hdiv : Real.log (meetingScale (n + 1) / x) / (Nat.totient (18480 * q) : ℝ) ≤
      Real.log (meetingScale (n + 1) / x) := div_le_self hlog0 hφ
  have hpow : meetingScale (n + 1) ^ (β - 1) ≤ x ^ (β - 1) :=
    Real.rpow_le_rpow_of_nonpos hx0 hxM' (by linarith)
  have hpos : 0 < x ^ (β - 1) := Real.rpow_pos_of_pos hx0 _
  have hsplit : x ^ (β' - 1) = x ^ (β - 1) * x ^ (β' - β) := by
    rw [← Real.rpow_add hx0]; congr 1; ring
  rw [hsplit]
  have hm := mul_le_mul_of_nonneg_left hx2 hpos.le
  linarith

/-- **O6.** Critère à partir des plafonds aux rencontres et de l'hypothèse sur les écarts. -/
theorem no_zero_of_meeting_ceilings_and_gaps (q : ℕ) [NeZero q] {β β' : ℝ} (hβ1 : β ≤ 1) (hββ' : β < β')
    (hβ' : 1 / 2 < β')
    (hc : ∀ d : Nat.Primes, InClass q d →
      ∀ᶠ n : ℕ in atTop, primeError d (18480 * q) (meetingScale n) ≤ meetingScale n ^ (β - 1))
    (hg : ∀ᶠ n : ℕ in atTop, Real.log (meetingScale (n + 1) / meetingScale n) ≤ meetingScale (n + 1) ^ (β - 1))
    (χ : DirichletCharacter ℂ (18480 * q)) (ρ : ℂ) (hρ : β' < ρ.re) : entireL χ ρ ≠ 0 :=
  fun hz ↦ not_classCeiling_of_zero q hβ' χ ρ hρ hz fun d hd ↦
    ⟨(classCeiling q (ε := 1 / 200) ⟨by norm_num, by norm_num⟩ d hd).1,
      ceiling_everywhere_of_meetings_and_gaps q hβ1 hββ' d (hc d hd) hg⟩

end RHClosure

assert_avoids RHClosure.ceiling_with_window_witness : New.grh riemannHypothesis RiemannHypothesis
assert_avoids RHClosure.ceiling_with_window_witness_at_meetings : New.grh riemannHypothesis RiemannHypothesis
assert_avoids RHClosure.primeError_le_add_log : New.grh riemannHypothesis RiemannHypothesis
assert_avoids RHClosure.meeting_own_term_zero : New.grh riemannHypothesis RiemannHypothesis
assert_avoids RHClosure.ceiling_everywhere_of_meetings_and_gaps : New.grh riemannHypothesis RiemannHypothesis
assert_avoids RHClosure.no_zero_of_meeting_ceilings_and_gaps : New.grh riemannHypothesis RiemannHypothesis
#print axioms RHClosure.ceiling_with_window_witness
#print axioms RHClosure.ceiling_with_window_witness_at_meetings
#print axioms RHClosure.primeError_le_add_log
#print axioms RHClosure.meeting_own_term_zero
#print axioms RHClosure.ceiling_everywhere_of_meetings_and_gaps
#print axioms RHClosure.no_zero_of_meeting_ceilings_and_gaps
