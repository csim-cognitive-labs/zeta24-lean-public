import Bridge.StepBV5
import Bridge.StepG
import RHV6Fresh.Terminal.RawSpectralChannel

/-!
# E521 BV6 : l'hypothèse d'écart `MeetingGapLog` est un théorème, sous la contrainte posée

La contrainte posée est `own_raw_ceiling` (StepG), issue de `own_ceiling`, donc de la preuve d'Alpöge avec Claude :
`|ψ(N) − N| ≤ C' · N^(3/4 + ε)` pour tout `N ≥ 1`, `0 < ε ≤ 1/4`. Ce module n'en refait aucun calcul.
On en tire (catégorie (i), objets réels : les premiers `fnPrimeAtRank`) :
* F1 : écart entre premiers consécutifs `p_{n+2} − p_{n+1} ≤ c · p_{n+2}^θ` pour tout `θ > 3/4`, tout `c > 0`, `n` assez grand ;
* F2 : `MeetingGapLog θ` pour tout `θ > 3/4` ;
* F3 : formes sans hypothèse d'écart.

Perte : l'exposant `3/4` (et non `1/2`) vient de `own_raw_ceiling`, dont l'exposant est `3/4 + ε` (passage du plafond
lissé au reste brut aux entiers, `raw_ceiling_of_smoothed_ceiling`). Tchebychev `ψ − θ ≤ 2 √x log x` ne coûte que `1/2 + ε`.
-/

open DirichletCharacter Real Finset Filter Data Parameters ZMod Module RHV3Lean

namespace RHClosure

/-- `√y · log y ≤ 4 y^(3/4)` pour `y ≥ 1`. -/
theorem sqrt_mul_log_le (y : ℝ) (hy : 1 ≤ y) : √y * Real.log y ≤ 4 * y ^ (3 / 4 : ℝ) := by
  have hy0 : 0 < y := by linarith
  have h1 := Real.log_le_rpow_div (by linarith : 0 ≤ y) (by norm_num : (0 : ℝ) < 1 / 4)
  have h2 : √y = y ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow y
  have h3 : y ^ (3 / 4 : ℝ) = y ^ (1 / 2 : ℝ) * y ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add hy0]; norm_num
  calc √y * Real.log y ≤ y ^ (1 / 2 : ℝ) * (y ^ (1 / 4 : ℝ) / (1 / 4)) := by
        rw [h2]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 4 * y ^ (3 / 4 : ℝ) := by rw [h3]; ring

/-- Sur un intervalle `]P, m]` sans premier, la masse de von Mangoldt croît d'au plus `8 m^(3/4)`
(Tchebychev : `ψ − θ ≤ 2 √x log x`, `θ` constante sans premier, `θ ≤ ψ`). -/
theorem massA_step_le (P m : ℕ) (hm1 : 1 ≤ m) (hnp : ∀ k : ℕ, P < k → k ≤ m → ¬ k.Prime) :
    RHV6Fresh.massA m ≤ RHV6Fresh.massA P + 8 * (m : ℝ) ^ (3 / 4 : ℝ) := by
  rw [RHV6Fresh.massA_eq_psi, RHV6Fresh.massA_eq_psi]
  have hθ : Chebyshev.theta (m : ℝ) ≤ Chebyshev.theta (P : ℝ) := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p hp _ ↦ ?_)
    · intro p hp
      rw [Nat.primesLE_eq_filter_range, Finset.mem_filter, Finset.mem_range] at hp ⊢
      refine ⟨?_, hp.2⟩
      by_contra hcon
      exact hnp p (by omega) (by omega) hp.2
    · rw [Nat.primesLE_eq_filter_range, Finset.mem_filter] at hp
      exact Real.log_nonneg (by exact_mod_cast hp.2.one_lt.le)
  have h1 := Chebyshev.psi_sub_theta_le (x := (m : ℝ)) (by exact_mod_cast hm1)
  have h2 := Chebyshev.theta_le_psi (P : ℝ)
  have h3 := sqrt_mul_log_le (m : ℝ) (by exact_mod_cast hm1)
  nlinarith


/-- Cœur déterministe de F1 : sous le plafond du reste brut, l'écart entre deux premiers consécutifs est
`≤ (2C' + 9) p_{n+2}^(3/4 + ε)`. -/
theorem prime_gap_raw_bound {ε C' : ℝ} (hε : 0 < ε) (hC0 : 0 ≤ C')
    (hC : ∀ N : ℕ, 1 ≤ N → |RHV6Fresh.psiRemainder N| ≤ C' * (N : ℝ) ^ (3 / 4 + ε)) (n : ℕ) :
    (fnPrimeAtRank (n + 2) : ℝ) - fnPrimeAtRank (n + 1) ≤
      (2 * C' + 9) * (fnPrimeAtRank (n + 2) : ℝ) ^ (3 / 4 + ε) := by
  have hlt : fnPrimeAtRank (n + 1) < fnPrimeAtRank (n + 2) := by
    unfold fnPrimeAtRank
    exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
  have hP2 : 2 ≤ fnPrimeAtRank (n + 1) := (Nat.prime_nth_prime _).two_le
  set P := fnPrimeAtRank (n + 1) with hPdef
  set Q := fnPrimeAtRank (n + 2) with hQdef
  have hnp : ∀ k : ℕ, P < k → k ≤ Q - 1 → ¬ k.Prime := by
    intro k hk hkm hkp
    have hkQ : k < Nat.nth Nat.Prime (n + 1 + 1) := by
      have : Nat.nth Nat.Prime (n + 1 + 1) = Q := rfl
      omega
    have := Nat.le_nth_of_lt_nth_succ hkQ hkp
    have h' : Nat.nth Nat.Prime (n + 1) = P := rfl
    omega
  have hm1 : 1 ≤ Q - 1 := by omega
  have hstep := massA_step_le P (Q - 1) hm1 hnp
  have hmQ : (((Q - 1 : ℕ)) : ℝ) = (Q : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (by omega : 1 ≤ Q)
  have hPQ : (P : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hlt.le
  have ha : (3 / 4 : ℝ) ≤ 3 / 4 + ε := by linarith
  have hQa1 : (1 : ℝ) ≤ (Q : ℝ) ^ (3 / 4 + ε) := Real.one_le_rpow hQ1 (by linarith)
  have hz : ((Q - 1 : ℕ) : ℝ) ^ (3 / 4 : ℝ) ≤ (Q : ℝ) ^ (3 / 4 + ε) := by
    calc ((Q - 1 : ℕ) : ℝ) ^ (3 / 4 : ℝ) ≤ (Q : ℝ) ^ (3 / 4 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (by rw [hmQ]; linarith) (by norm_num)
      _ ≤ (Q : ℝ) ^ (3 / 4 + ε) := Real.rpow_le_rpow_of_exponent_le hQ1 ha
  have hRP := hC P (by omega)
  have hRm := hC (Q - 1) hm1
  have hPa : (P : ℝ) ^ (3 / 4 + ε) ≤ (Q : ℝ) ^ (3 / 4 + ε) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hPQ (by linarith)
  have hma : ((Q - 1 : ℕ) : ℝ) ^ (3 / 4 + ε) ≤ (Q : ℝ) ^ (3 / 4 + ε) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by rw [hmQ]; linarith) (by linarith)
  have hRP' := (abs_le.mp (hRP.trans (mul_le_mul_of_nonneg_left hPa hC0)))
  have hRm' := (abs_le.mp (hRm.trans (mul_le_mul_of_nonneg_left hma hC0)))
  unfold RHV6Fresh.psiRemainder at hRP' hRm'
  rw [hmQ] at hRm' hstep hz
  nlinarith [hRP'.1, hRP'.2, hRm'.1, hRm'.2, mul_nonneg hC0 (by linarith : (0:ℝ) ≤ (Q:ℝ) ^ (3 / 4 + ε) - 1)]

/-- Asymptotique élémentaire : `B x^a ≤ c x^θ` pour `x` grand dès que `a < θ`, `c > 0`. -/
theorem rpow_mul_le_eventually {a θ B c : ℝ} (haθ : a < θ) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, B * x ^ a ≤ c * x ^ θ := by
  have h1 : Tendsto (fun x : ℝ ↦ x ^ (θ - a)) atTop atTop := tendsto_rpow_atTop (by linarith)
  filter_upwards [h1.eventually_ge_atTop (B / c), eventually_gt_atTop (0 : ℝ)] with x hx hx0
  have hsplit : x ^ θ = x ^ a * x ^ (θ - a) := by rw [← Real.rpow_add hx0]; congr 1; ring
  have hxa : 0 < x ^ a := Real.rpow_pos_of_pos hx0 _
  rw [hsplit]
  have := (div_le_iff₀ hc).1 hx
  nlinarith [mul_le_mul_of_nonneg_left this hxa.le]

/-- **F1.** Sous la contrainte posée (`own_raw_ceiling`), l'écart entre premiers consécutifs est
`≤ c · p_{n+2}^θ` pour tout `θ > 3/4`, tout `c > 0`, `n` assez grand. Catégorie (i) (vrais premiers). -/
theorem prime_gap_le_of_constraint {θ c : ℝ} (hθ : 3 / 4 < θ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, (fnPrimeAtRank (n + 2) : ℝ) - fnPrimeAtRank (n + 1) ≤
      c * (fnPrimeAtRank (n + 2) : ℝ) ^ θ := by
  set ε : ℝ := (min θ 1 - 3 / 4) / 2 with hεdef
  have hmin : 3 / 4 < min θ 1 := lt_min hθ (by norm_num)
  have hmin1 : min θ 1 ≤ 1 := min_le_right _ _
  have hminθ : min θ 1 ≤ θ := min_le_left _ _
  have hε : 0 < ε := by rw [hεdef]; linarith
  have hε' : ε ≤ 1 / 4 := by rw [hεdef]; linarith
  obtain ⟨C', hC0, hC⟩ := own_raw_ceiling hε hε'
  have hev := rpow_mul_le_eventually (a := 3 / 4 + ε) (θ := θ) (B := 2 * C' + 9) (c := c)
    (by rw [hεdef]; linarith) hc
  have h2 : Tendsto (fun n : ℕ ↦ (fnPrimeAtRank (n + 2) : ℝ)) atTop atTop :=
    meetings_tendsto.comp (tendsto_add_atTop_nat 1)
  filter_upwards [h2.eventually hev] with n hn
  exact (prime_gap_raw_bound hε hC0 hC n).trans hn

/-- Bertrand sur les premiers consécutifs : `p_{n+2} ≤ 2 p_{n+1}` (en réels). -/
theorem prime_succ_le_two_mul_real (n : ℕ) :
    (fnPrimeAtRank (n + 2) : ℝ) ≤ 2 * (fnPrimeAtRank (n + 1) : ℝ) := by
  have h := RHV6Fresh.primeSuccessor_le_two_mul (n + 1)
  have h' : fnPrimeAtRank (n + 2) ≤ 2 * fnPrimeAtRank (n + 1) := h
  exact_mod_cast h'

/-- **F2.** `MeetingGapLog θ` est un théorème pour tout `θ > 3/4` (aucune restriction `θ ≤ 1` n'est nécessaire).
La perte `3/4` au lieu de `1/2` vient de l'exposant `3/4 + ε` de `own_raw_ceiling`. -/
theorem meetingGapLog_of_constraint {θ : ℝ} (hθ : 3 / 4 < θ) : MeetingGapLog θ := by
  filter_upwards [prime_gap_le_of_constraint hθ (c := 1 / 2) (by norm_num)] with n hn
  have hP : (2 : ℝ) ≤ fnPrimeAtRank (n + 1) := by exact_mod_cast (Nat.prime_nth_prime _).two_le
  have hPQ := prime_succ_le_two_mul_real n
  have hlt : (fnPrimeAtRank (n + 1) : ℝ) < fnPrimeAtRank (n + 2) := by
    have : fnPrimeAtRank (n + 1) < fnPrimeAtRank (n + 2) := by
      unfold fnPrimeAtRank
      exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
    exact_mod_cast this
  set P : ℝ := (fnPrimeAtRank (n + 1) : ℝ)
  set Q : ℝ := (fnPrimeAtRank (n + 2) : ℝ)
  have hP0 : 0 < P := by linarith
  have hQ0 : 0 < Q := by linarith
  show Real.log (meetingScale (n + 1) / meetingScale n) ≤ meetingScale (n + 1) ^ (θ - 1)
  have e1 : meetingScale (n + 1) = Q := rfl
  have e0 : meetingScale n = P := rfl
  rw [e1, e0]
  have hlog := Real.log_le_sub_one_of_pos (div_pos hQ0 hP0)
  have hdiv : Q / P - 1 = (Q - P) / P := by field_simp
  have hQθ : 0 < Q ^ θ := Real.rpow_pos_of_pos hQ0 _
  have h3 : (Q - P) / P ≤ Q ^ θ / Q := by
    rw [div_le_div_iff₀ hP0 hQ0]
    nlinarith
  have h4 : Q ^ θ / Q = Q ^ (θ - 1) := by rw [Real.rpow_sub_one hQ0.ne']
  linarith [hdiv, hlog, h3, h4]

/-! ## F3 : formes sans hypothèse d'écart -/

/-- **F3a.** Plafond aux rencontres à l'exposant `θ ∈ ]3/4, 1]` ⟹ plafond partout à tout `θ' > θ`. L'hypothèse d'écart
de `StepBV5` est déchargée. Perte : `3/4` (et non `1/2`). Les deux côtés sont en fait des théorèmes (D1 de `StepBV5`) :
l'implication est vraie, elle n'est pas la source de l'information. -/
theorem everywhereCeiling_of_meetingCeiling {q : ℕ} [NeZero q] {d : Nat.Primes} {θ θ' : ℝ}
    (hθ : 3 / 4 < θ) (hθ1 : θ ≤ 1) (hθθ' : θ < θ') (hc : MeetingCeiling q d θ) :
    EverywhereCeiling q d θ' :=
  everywhereCeiling_of_meetingCeiling_and_gap hθ1 hθθ' hc (meetingGapLog_of_constraint hθ)

/-- **F3b.** Aucun zéro de `entireL χ` à droite de `β'`, depuis les seuls plafonds aux rencontres à l'exposant `β`
(gardés en hypothèse), pour `3/4 < β ≤ 1`, `β < β'`. Plus d'hypothèse d'écart. -/
theorem no_zero_of_meetings_only (q : ℕ) [NeZero q] {β β' : ℝ} (hβ : 3 / 4 < β) (hβ1 : β ≤ 1) (hββ' : β < β')
    (hc : ∀ d : Nat.Primes, InClass q d → MeetingCeiling q d β)
    (χ : DirichletCharacter ℂ (18480 * q)) (ρ : ℂ) (hρ : β' < ρ.re) : entireL χ ρ ≠ 0 :=
  no_zero_of_meeting_ceilings_and_gaps q hβ1 hββ' (by linarith) hc (meetingGapLog_of_constraint hβ) χ ρ hρ

end RHClosure

#print axioms RHClosure.prime_gap_le_of_constraint
#print axioms RHClosure.meetingGapLog_of_constraint
#print axioms RHClosure.everywhereCeiling_of_meetingCeiling
#print axioms RHClosure.no_zero_of_meetings_only
