import Bridge.StepAV
import Bridge.StepQ

/-!
# E527 (CA1) : la chaîne d'Alpöge épinglée à la cassure `x = M_n`, et la cassure réalisée

Pré-enregistrement : `RHV6Fresh/PREENREGISTREMENT_E527_LA_CHAINE_D_ALPOGE_EPINGLEE_A_LA_CASSURE_NOS_CONTRAINTES_EN_PLUS_20261217.md`.
L'existence des données `D`, le reste exact à deux échelles, l'inégalité (⋆), `lambdaClass`, `lambdaSum`, `primeError`
sont de Levent Alpöge avec Claude (paquet externe GRH, Apache 2.0). Notre part : l'épinglage à `x = M_n`
(premier de rang `n+1`) et la lecture de la cassure.

Convention découverte : `primeError x = lambdaSum 0 x − lambdaSum 1 x − log x/φ − κ`, donc le terme du premier `p`
dans `primeError p` a le poids `1/p − 1/p = 0` : le saut `λ(p)` n'apparaît PAS dans la valeur en `p` (la valeur est
continue en `p`), il apparaît dans la PENTE : `p · lambdaSum 1 p − (p−1) · lambdaSum 1 (p−1) = λ(p)`.
-/

open DirichletCharacter Real Finset Filter Data Parameters ZMod Module RHV3Lean

namespace RHClosure.CA1

open RHClosure

/-- **A2a.** Valeur en `p = q+1` : continue, écrite par la somme jusqu'à `q` (le terme de `p` a poids nul). -/
theorem primeError_at_succ (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] (q : ℕ) (hq : 1 ≤ q) :
    primeError d M ((q + 1 : ℕ) : ℝ) = primeError d M (q : ℝ) +
      (1 / ((q + 1 : ℕ) : ℝ)) * lambdaSum d M 1 (q : ℝ) -
        Real.log (((q + 1 : ℕ) : ℝ) / (q : ℝ)) / (Nat.totient M : ℝ) := by
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have hq1 : ((q + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  unfold primeError lambdaSum
  rw [Nat.floor_natCast, Nat.floor_natCast, Real.log_div hq1 hq0]
  simp only [Finset.sum_Icc_succ_top (show 1 ≤ q + 1 by omega), pow_zero, pow_one, div_one]
  have hk : lambdaClass d M (q + 1) / ((q + 1 : ℕ) : ℝ) * ((q + 1 : ℕ) : ℝ) = lambdaClass d M (q + 1) := by
    field_simp
  rw [hk]
  push_cast
  have : ((q : ℝ) + 1) ≠ 0 := by positivity
  field_simp
  ring

/-- **A2b.** Saut de la pente en `p = q+1` : `p · lambdaSum 1 p − q · lambdaSum 1 q = λ(p)`. -/
theorem slope_jump_at_succ (d : ℕ) [Fact d.Prime] (M : ℕ) (q : ℕ) (hq : 1 ≤ q) :
    ((q + 1 : ℕ) : ℝ) * lambdaSum d M 1 ((q + 1 : ℕ) : ℝ) - (q : ℝ) * lambdaSum d M 1 (q : ℝ) =
      lambdaClass d M (q + 1) := by
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have hq1 : ((q + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  unfold lambdaSum
  rw [Nat.floor_natCast, Nat.floor_natCast]
  simp only [Finset.sum_Icc_succ_top (show 1 ≤ q + 1 by omega), pow_one]
  have hk : lambdaClass d M (q + 1) / ((q + 1 : ℕ) : ℝ) * ((q + 1 : ℕ) : ℝ) = lambdaClass d M (q + 1) := by
    field_simp
  rw [hk]
  field_simp
  ring


/-- **A1.** La chaîne d'Alpöge épinglée à la cassure : `D.x = M_n`, fenêtre `[t_n, t_n²]`, `t_n = 10⁶ log M_n`,
mêmes conclusions que `two_scale_chain_core_own_window`. Aucun retrait. -/
theorem pinned_chain_at_breaks (P : Parameters) {ε : ℝ} (h : 0 < ε / 6 ∧ ε < 1 / 100) :
    ∀ᶠ n : ℕ in atTop, ∃ D : Data P, D.x = meetingScale n ∧
      D.logX₁ ∈ Set.Icc (alpogeT n) (alpogeT n ^ 2) ∧
      primeError P.d P.N₀ D.x₁ - towerDeg D.s / #D.thick * primeError P.d 1 D.x₁
        ≤ Real.exp (-(alpogeT n)) ∧
      D.remainder = D.a * (#D.thick * (primeError P.d P.N₀ D.x - primeError P.d P.N₀ D.x₁)
        + #D.tops * primeError P.d 1 D.x₁) ∧
      D.m * D.remainder ≤ D.logB ^ 2 * D.budget ∧
      Real.log (Real.log D.b) = ε * Real.log (meetingScale n) ∧ towerDeg D.s / Real.log D.b ≤ #D.thick :=
  meetings_tendsto.eventually (two_scale_chain_core_own_window P h)

/-- Valeur de la somme en `p = q+1` écrite par la somme jusqu'à `q` (forme exacte de la cassure en `M_n`). -/
noncomputable def breakValue (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] (q : ℕ) : ℝ :=
  primeError d M (q : ℝ) + (1 / ((q + 1 : ℕ) : ℝ)) * lambdaSum d M 1 (q : ℝ) -
    Real.log (((q + 1 : ℕ) : ℝ) / (q : ℝ)) / (Nat.totient M : ℝ)

/-- Le premier de rang `n+1` s'écrit `q+1` avec `q ≥ 1`. -/
theorem meeting_succ (n : ℕ) : ∃ q : ℕ, 1 ≤ q ∧ fnPrimeAtRank (n + 1) = q + 1 := by
  have h2 : 2 ≤ fnPrimeAtRank (n + 1) := (Nat.prime_nth_prime _).two_le
  exact ⟨fnPrimeAtRank (n + 1) - 1, by omega, by omega⟩

/-- **A2.** La cassure réalisée à `x = M_n` : valeur continue en `p` (forme exacte), saut `λ(p)` dans la pente,
grammaire du saut, et forme exacte à droite de la cassure tant qu'aucun poids ne tombe sur `]p, x]`. -/
theorem break_realised (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] (n : ℕ) :
    ∃ q : ℕ, 1 ≤ q ∧ fnPrimeAtRank (n + 1) = q + 1 ∧
      primeError d M (meetingScale n) = breakValue d M q ∧
      meetingScale n * lambdaSum d M 1 (meetingScale n) - (q : ℝ) * lambdaSum d M 1 (q : ℝ) =
        lambdaClass d M (fnPrimeAtRank (n + 1)) ∧
      lambdaClass d M (fnPrimeAtRank (n + 1)) =
        (if ((fnPrimeAtRank (n + 1) : ℕ) : ZMod M) = 1
          then Real.log (fnPrimeAtRank (n + 1) : ℕ) * (1 - chiK d (fnPrimeAtRank (n + 1) : ℕ)) else 0) ∧
      ∀ x : ℝ, meetingScale n ≤ x →
        (∀ ν : ℕ, meetingScale n < ν → (ν : ℝ) ≤ x → lambdaClass d M ν = 0) →
        primeError d M x = breakValue d M q +
          (1 - meetingScale n / x) *
            (((q : ℝ) * lambdaSum d M 1 (q : ℝ) + lambdaClass d M (fnPrimeAtRank (n + 1))) / meetingScale n) -
          Real.log (x / meetingScale n) / (Nat.totient M : ℝ) := by
  obtain ⟨q, hq, hpq⟩ := meeting_succ n
  have hms : meetingScale n = ((q + 1 : ℕ) : ℝ) := by
    unfold meetingScale; rw [hpq]
  have hpos : 0 < meetingScale n := lt_of_lt_of_le one_pos (one_le_meetingScale n)
  have hjump := slope_jump_at_succ d M q hq
  have hval := primeError_at_succ d M q hq
  have hprime : (fnPrimeAtRank (n + 1)).Prime := Nat.prime_nth_prime _
  refine ⟨q, hq, hpq, ?_, ?_, ?_, ?_⟩
  · rw [hms]; exact hval
  · rw [hms, hpq]; exact hjump
  · exact lambdaClass_prime_exact d M hprime
  · intro x hx hvan
    have e := primeError_exact_from_junction d M hpos hx hvan
    have hL : lambdaSum d M 1 (meetingScale n) =
        ((q : ℝ) * lambdaSum d M 1 (q : ℝ) + lambdaClass d M (fnPrimeAtRank (n + 1))) / meetingScale n := by
      have hj : meetingScale n * lambdaSum d M 1 (meetingScale n) =
          (q : ℝ) * lambdaSum d M 1 (q : ℝ) + lambdaClass d M (fnPrimeAtRank (n + 1)) := by
        rw [hms, hpq]; linarith [hjump]
      field_simp
      linarith [hj]
    have hv : primeError d M (meetingScale n) = breakValue d M q := by rw [hms]; exact hval
    rw [e, hv, hL]


/-- **A3.** (⋆) à la cassure : mêmes `D`, fenêtre `≤ e^{−t_n}`, et la valeur en `M_n` remplacée par sa forme exacte
`breakValue`. Avec le plafond en `M_n` écrit par la même forme exacte. -/
theorem star_at_break (P : Parameters) {ε : ℝ} (h : 0 < ε / 6 ∧ ε < 1 / 100) :
    ∀ᶠ n : ℕ in atTop, ∃ q : ℕ, 1 ≤ q ∧ fnPrimeAtRank (n + 1) = q + 1 ∧ ∃ D : Data P,
      D.x = meetingScale n ∧ D.logX₁ ∈ Set.Icc (alpogeT n) (alpogeT n ^ 2) ∧
      primeError P.d P.N₀ D.x₁ - towerDeg D.s / #D.thick * primeError P.d 1 D.x₁
        ≤ Real.exp (-(alpogeT n)) ∧
      D.m * (D.a * (#D.thick * (breakValue P.d P.N₀ q - primeError P.d P.N₀ D.x₁)
        + #D.tops * primeError P.d 1 D.x₁)) ≤ D.logB ^ 2 * D.budget ∧
      breakValue P.d P.N₀ q ≤ meetingScale n ^ (8 * ε + 2⁻¹ - 1) := by
  filter_upwards [pinned_chain_at_breaks P h, meetings_tendsto.eventually (ceiling_by_own_window P h)]
    with n hD hceil
  obtain ⟨D, hx, hw1, hw, hrem, hstar, -, -⟩ := hD
  obtain ⟨q, hq, hpq, hval, -⟩ := break_realised (P.d : ℕ) P.N₀ n
  refine ⟨q, hq, hpq, D, hx, hw1, hw, ?_, ?_⟩
  · rw [hrem, hx, hval] at hstar
    exact hstar
  · rw [← hval]; exact hceil

/-- **A4.** Ce que le plafond en `x ≥ M_n` impose à la cassure : valeur à gauche `breakValue`, somme jusqu'à `q = p − 1`
(`lambdaSum 1 q`), saut `λ(p)` et écart `x − p`, tant qu'aucun poids ne tombe sur `]p, x]` ; et à gauche de `p`
(`y ∈ [q, q+1[`, sans hypothèse) le plafond ne voit que la somme jusqu'à `q`. -/
theorem ceiling_constrains_both_sides (P : Parameters) {ε : ℝ} (h : 0 < ε / 6 ∧ ε < 1 / 100) :
    ∀ᶠ n : ℕ in atTop, ∃ q : ℕ, 1 ≤ q ∧ fnPrimeAtRank (n + 1) = q + 1 ∧
      (∀ x : ℝ, meetingScale n ≤ x →
        (∀ ν : ℕ, meetingScale n < ν → (ν : ℝ) ≤ x → lambdaClass P.d P.N₀ ν = 0) →
        breakValue P.d P.N₀ q +
          (1 - meetingScale n / x) *
            (((q : ℝ) * lambdaSum P.d P.N₀ 1 (q : ℝ) + lambdaClass P.d P.N₀ (fnPrimeAtRank (n + 1))) /
              meetingScale n) -
          Real.log (x / meetingScale n) / (Nat.totient P.N₀ : ℝ) ≤ x ^ (8 * ε + 2⁻¹ - 1)) ∧
      (∀ y : ℝ, (q : ℝ) ≤ y → y < meetingScale n →
        primeError P.d P.N₀ (q : ℝ) + (1 - (q : ℝ) / y) * lambdaSum P.d P.N₀ 1 (q : ℝ) -
          Real.log (y / (q : ℝ)) / (Nat.totient P.N₀ : ℝ) ≤ y ^ (8 * ε + 2⁻¹ - 1)) := by
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.1 (ceiling_by_own_window P h)
  filter_upwards [meetings_tendsto.eventually_ge_atTop (x₀ + 1)] with n hn
  obtain ⟨q, hq, hpq, -, -, -, hright⟩ := break_realised (P.d : ℕ) P.N₀ n
  have hms : meetingScale n = ((q + 1 : ℕ) : ℝ) := by unfold meetingScale; rw [hpq]
  have hn' : x₀ + 1 ≤ meetingScale n := hn
  refine ⟨q, hq, hpq, ?_, ?_⟩
  · intro x hx hvan
    rw [← hright x hx hvan]
    exact hx₀ x (by linarith)
  · intro y hy1 hy2
    have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
    have hqx : x₀ ≤ (q : ℝ) := by rw [hms] at hn'; push_cast at hn'; linarith
    have hvan : ∀ ν : ℕ, (q : ℝ) < ν → (ν : ℝ) ≤ y → lambdaClass P.d P.N₀ ν = 0 := by
      intro ν h1 h2
      exfalso
      have h3 : q < ν := by exact_mod_cast h1
      have h4 : (ν : ℝ) < ((q + 1 : ℕ) : ℝ) := by rw [← hms]; linarith
      have h5 : ν < q + 1 := by exact_mod_cast h4
      omega
    rw [← primeError_exact_from_junction (P.d : ℕ) P.N₀ hqpos hy1 hvan]
    exact hx₀ y (by linarith)

end RHClosure.CA1

#print axioms RHClosure.CA1.pinned_chain_at_breaks
#print axioms RHClosure.CA1.break_realised
#print axioms RHClosure.CA1.star_at_break
#print axioms RHClosure.CA1.ceiling_constrains_both_sides
