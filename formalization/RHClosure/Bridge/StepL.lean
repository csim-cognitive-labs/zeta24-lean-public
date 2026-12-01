import Bridge.StepE

/-!
# E487 : la fenêtre d'Alpöge et Claude à l'échelle de nos rencontres

La fenêtre `[t, t²]` en échelle logarithmique, `t = 10⁶ log x`, et le lemme `IsPolar.exists_window_sub_mul_le`
sont ceux d'Alpöge avec Claude (paquet externe `GRH`, Apache 2.0). Notre part : l'échelle de base `x = M_n`
(la rencontre `p_{n+1}`). Aucune hypothèse sur les zéros ; ni `New.grh` ni `riemannHypothesis` ne sont appelés.
-/

open DirichletCharacter Real Finset Filter Data Parameters ZMod Module RHV3Lean

namespace RHClosure

/-- L'échelle de base : la rencontre `M_n = p_{n+1}`. -/
noncomputable def meetingScale (n : ℕ) : ℝ := ((fnPrimeAtRank (n + 1) : ℕ) : ℝ)

/-- L'échelle `t = 10⁶ log M_n` de leur fenêtre. -/
noncomputable def alpogeT (n : ℕ) : ℝ := 1e6 * Real.log (meetingScale n)

instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- **L0.** `t_n → ∞`. -/
theorem alpogeT_tendsto : Tendsto alpogeT atTop atTop :=
  (Real.tendsto_log_atTop.comp meetings_tendsto).const_mul_atTop (by norm_num : (0 : ℝ) < 1e6)

/-- **L1.** Leur fenêtre, à l'échelle `t_n`, pour chaque premier `d` de la classe. -/
theorem alpoge_window_at_meetings (q : ℕ) [NeZero q] (d : Nat.Primes) (hd : InClass q d) :
    ∀ᶠ n : ℕ in atTop, ∀ X ∈ Set.Icc (0 : ℝ) (Real.exp (alpogeT n)),
      ∃ u ∈ Set.Icc (alpogeT n) (alpogeT n ^ 2),
        primeError d (18480 * q) (Real.exp u) - X * primeError d 1 (Real.exp u) ≤ Real.exp (-alpogeT n) := by
  obtain ⟨hmod, hcop⟩ := (classCeiling q (ε := 1 / 200) ⟨by norm_num, by norm_num⟩ d hd).1
  exact alpogeT_tendsto.eventually
    (IsPolar.exists_window_sub_mul_le (isPolar_primeError hmod hcop)
      (isPolar_primeError hmod (Nat.coprime_one_left _)))

/-- **L2.** Niveau un : `primeError 7 1` passe sous `e^{-t_n}` dans la fenêtre. -/
theorem alpoge_window_level_one_at_meetings :
    ∀ᶠ n : ℕ in atTop, ∃ u ∈ Set.Icc (alpogeT n) (alpogeT n ^ 2),
      primeError 7 1 (Real.exp u) ≤ Real.exp (-alpogeT n) := by
  have hmod : (7 : ℕ) % 8 = 7 := by norm_num
  have hp := isPolar_primeError (d := 7) (M := 1) hmod (Nat.coprime_one_left 7)
  filter_upwards [alpogeT_tendsto.eventually (IsPolar.exists_window_sub_mul_le hp hp)] with n hn
  obtain ⟨u, hu, h⟩ := hn 0 ⟨le_rfl, (Real.exp_pos _).le⟩
  exact ⟨u, hu, by simpa using h⟩

end RHClosure

assert_avoids RHClosure.alpoge_window_at_meetings : New.grh riemannHypothesis RiemannHypothesis
assert_avoids RHClosure.alpoge_window_level_one_at_meetings : New.grh riemannHypothesis RiemannHypothesis
#print axioms RHClosure.alpoge_window_at_meetings
#print axioms RHClosure.alpoge_window_level_one_at_meetings
