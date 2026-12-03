import Bridge.StepAG

/-!
# E500 (AK) : nos propres preuves des quatre petits faits sur `entireL`, sur Mathlib seul

Les définitions `entireL` sont de Levent Alpöge avec Claude (paquet externe GRH, Apache 2.0). Les preuves
ci-dessous sont les nôtres, sur Mathlib seul : aucun théorème du paquet externe n'est utilisé (seule la
définition `entireL`, dépliée). Les énoncés sont ceux de leurs lemmes `analyticAt_entireL`, `entireL_ne_zero`,
`LSeriesHasSum_mul_vonMangoldt` et `tendsto_sub_mul_logDeriv_entireL`.

La commande `audit_external` liste, pour une constante, les constantes de sa fermeture qui viennent du paquet
externe (modules `Lib.*`, `New.*`, `Main`, `Statements`, `Challenge`), théorèmes et autres séparés.
-/

open Filter Topology

namespace RHClosure

/-- **AK1.** `entireL χ` est analytique en tout point. -/
theorem own_analyticAt_entireL {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ) :
    AnalyticAt ℂ (entireL χ) s := by
  have hd : Differentiable ℂ (entireL χ) := by
    unfold entireL
    by_cases h : χ = 1
    · rw [if_pos h]
      exact DirichletCharacter.differentiable_LFunctionTrivChar₁ N
    · rw [if_neg h]
      exact DirichletCharacter.differentiable_LFunction h
  exact hd.analyticAt s

/-- **AK2.** `entireL χ` ne s'annule pas sur `1 ≤ re s`. -/
theorem own_entireL_ne_zero_of_one_le_re {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 1 ≤ s.re) : entireL χ s ≠ 0 := by
  unfold entireL
  by_cases h : χ = 1
  · rw [if_pos h]
    by_cases h1 : s = 1
    · rw [h1]
      exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero N
    · have e : DirichletCharacter.LFunctionTrivChar₁ N s =
          (s - 1) * (1 : DirichletCharacter ℂ N).LFunction s :=
        Function.update_of_ne h1 _ _
      have hL : (1 : DirichletCharacter ℂ N).LFunction s ≠ 0 :=
        DirichletCharacter.LFunction_ne_zero_of_one_le_re (1 : DirichletCharacter ℂ N) (Or.inr h1) hs
      rw [e]
      exact mul_ne_zero (sub_ne_zero.2 h1) hL
  · rw [if_neg h]
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl h) hs

/-- **AK3.** La série de `χ(n) Λ(n)` converge en `re s > 1` vers `[χ = 1]/(s-1) - (entireL χ)'/(entireL χ)`. -/
theorem own_LSeriesHasSum_twist_vonMangoldt {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 1 < s.re) :
    LSeriesHasSum (fun n ↦ χ n * ArithmeticFunction.vonMangoldt n) s
      (ite (χ = 1) 1 0 / (s - 1) - logDeriv (entireL χ) s) := by
  rw [LSeriesHasSum_iff]
  refine ⟨DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs, ?_⟩
  have h1 : LSeries (fun n : ℕ ↦ χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) s =
      -deriv (LSeries (fun n : ℕ ↦ χ n)) s / LSeries (fun n : ℕ ↦ χ n) s :=
    DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs
  have hs1 : s ≠ 1 := by
    intro h
    rw [h] at hs
    simp at hs
  by_cases hne : χ = 1
  · subst hne
    have hone : (1 : DirichletCharacter ℂ N) = 1 := rfl
    have hent : entireL (1 : DirichletCharacter ℂ N) = DirichletCharacter.LFunctionTrivChar₁ N := by
      unfold entireL
      rw [if_pos hone]
    have hT1 : DirichletCharacter.LFunctionTrivChar₁ N s =
        (s - 1) * (1 : DirichletCharacter ℂ N).LFunction s :=
      Function.update_of_ne hs1 _ _
    have hd1 : deriv (DirichletCharacter.LFunctionTrivChar₁ N) s =
        (s - 1) * deriv (1 : DirichletCharacter ℂ N).LFunction s +
          (1 : DirichletCharacter ℂ N).LFunction s :=
      DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one N hs1
    have hLne : (1 : DirichletCharacter ℂ N).LFunction s ≠ 0 :=
      DirichletCharacter.LFunction_ne_zero_of_one_le_re (1 : DirichletCharacter ℂ N) (Or.inr hs1) hs.le
    have hLne' : LSeries (fun n : ℕ ↦ (1 : DirichletCharacter ℂ N) n) s ≠ 0 := fun h ↦
      hLne ((DirichletCharacter.LFunction_eq_LSeries (1 : DirichletCharacter ℂ N) hs).trans h)
    have hc : s - 1 ≠ 0 := sub_ne_zero.2 hs1
    have key : ∀ D L c : ℂ, L ≠ 0 → c ≠ 0 → -D / L = 1 / c - (c * D + L) / (c * L) := by
      intro D L c hL hc'
      first
        | (field_simp; ring)
        | field_simp
    rw [h1, hent, if_pos hone, logDeriv_apply, hT1, hd1,
      DirichletCharacter.deriv_LFunction_eq_deriv_LSeries (1 : DirichletCharacter ℂ N) hs,
      DirichletCharacter.LFunction_eq_LSeries (1 : DirichletCharacter ℂ N) hs]
    exact key _ _ _ hLne' hc
  · have hent : entireL χ = χ.LFunction := by
      unfold entireL
      rw [if_neg hne]
    rw [h1, hent, logDeriv_apply, DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs,
      DirichletCharacter.LFunction_eq_LSeries χ hs, if_neg hne]
    ring

/-- **AK4.** Résidu du log-dérivé : `(z - s) (entireL χ)'/(entireL χ)(z)` tend vers l'ordre analytique en `s`,
et l'ordre est nul exactement quand `entireL χ s ≠ 0`. -/
theorem own_tendsto_sub_mul_logDeriv_entireL {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ) :
    (analyticOrderNatAt (entireL χ) s = 0 ↔ entireL χ s ≠ 0) ∧
      Tendsto (fun z ↦ (z - s) * logDeriv (entireL χ) z) (𝓝[≠] s)
        (𝓝 (analyticOrderNatAt (entireL χ) s : ℂ)) := by
  have hAll : ∀ z : ℂ, AnalyticAt ℂ (entireL χ) z := own_analyticAt_entireL χ
  have hA : AnalyticAt ℂ (entireL χ) s := hAll s
  have h1ne : entireL χ 1 ≠ 0 := own_entireL_ne_zero_of_one_le_re χ (s := 1) (by simp)
  have hntop : analyticOrderAt (entireL χ) s ≠ ⊤ := by
    intro htop
    have h0 : entireL χ = 0 := (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero s hAll).1 htop
    exact h1ne (congrFun h0 1)
  obtain ⟨g, hg, hg0, hev⟩ := hA.analyticOrderAt_ne_top.1 hntop
  obtain ⟨n, hn⟩ : ∃ n : ℕ, analyticOrderNatAt (entireL χ) s = n := ⟨_, rfl⟩
  rw [hn] at hev ⊢
  have hF : entireL χ =ᶠ[𝓝 s] fun w : ℂ ↦ (w - s) ^ n * g w :=
    hev.mono (fun z hz ↦ by simpa only [smul_eq_mul] using hz)
  have hval : entireL χ s = (s - s) ^ n * g s := hF.eq_of_nhds
  -- première composante
  have hfirst : n = 0 ↔ entireL χ s ≠ 0 := by
    constructor
    · intro h0
      rw [hval, h0]
      simpa using hg0
    · intro hne
      by_contra hn0
      apply hne
      rw [hval, sub_self, zero_pow hn0, zero_mul]
  -- seconde composante
  have hlog : ∀ᶠ z in 𝓝 s, logDeriv (entireL χ) z = logDeriv (fun w : ℂ ↦ (w - s) ^ n * g w) z :=
    logDeriv_congr_nhds hF
  have hall : ∀ᶠ z in 𝓝 s, logDeriv (entireL χ) z = logDeriv (fun w : ℂ ↦ (w - s) ^ n * g w) z ∧
      AnalyticAt ℂ g z ∧ g z ≠ 0 :=
    hlog.and (hg.eventually_analyticAt.and (hg.continuousAt.eventually_ne hg0))
  have h2 : ∀ᶠ z in 𝓝[≠] s, z ∈ ({s}ᶜ : Set ℂ) := eventually_mem_nhdsWithin
  have h3 : ∀ᶠ z in 𝓝[≠] s, logDeriv (entireL χ) z =
        logDeriv (fun w : ℂ ↦ (w - s) ^ n * g w) z ∧ AnalyticAt ℂ g z ∧ g z ≠ 0 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds hall
  have hpunct : ∀ᶠ z in 𝓝[≠] s, (n : ℂ) + (z - s) * (deriv g z / g z) =
      (z - s) * logDeriv (entireL χ) z := by
    filter_upwards [h2, h3] with z hzs hz3
    obtain ⟨hlog_z, hgz, hg0z⟩ := hz3
    have hzs2 : z ≠ s := by simpa using hzs
    have hzs' : z - s ≠ 0 := sub_ne_zero.2 hzs2
    have hdg : DifferentiableAt ℂ g z := hgz.differentiableAt
    have hdlin : DifferentiableAt ℂ (fun w : ℂ ↦ w - s) z := by fun_prop
    have hdpow : DifferentiableAt ℂ (fun w : ℂ ↦ (w - s) ^ n) z := by fun_prop
    have hm : logDeriv (fun w : ℂ ↦ (w - s) ^ n * g w) z =
        logDeriv (fun w : ℂ ↦ (w - s) ^ n) z + logDeriv g z :=
      logDeriv_fun_mul (f := fun w : ℂ ↦ (w - s) ^ n) (g := g) z (pow_ne_zero n hzs') hg0z hdpow hdg
    have hp : logDeriv (fun w : ℂ ↦ (w - s) ^ n) z = n * logDeriv (fun w : ℂ ↦ w - s) z :=
      logDeriv_fun_pow hdlin n
    have hl : logDeriv (fun w : ℂ ↦ w - s) z = 1 / (z - s) := by
      rw [logDeriv_apply]
      simp
    have hc : (z - s) * (1 / (z - s)) = 1 := mul_one_div_cancel hzs'
    rw [hlog_z, hm, hp, hl, logDeriv_apply g z]
    linear_combination (-(n : ℂ)) * hc
  have hq : ContinuousAt (fun z : ℂ ↦ deriv g z / g z) s := (hg.deriv.div hg hg0).continuousAt
  have hcont : ContinuousAt (fun z : ℂ ↦ (n : ℂ) + (z - s) * (deriv g z / g z)) s :=
    continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul hq)
  have hT : Tendsto (fun z : ℂ ↦ (n : ℂ) + (z - s) * (deriv g z / g z)) (𝓝 s) (𝓝 (n : ℂ)) := by
    have h := hcont.tendsto
    simpa using h
  exact ⟨hfirst, Tendsto.congr' hpunct (hT.mono_left nhdsWithin_le_nhds)⟩

end RHClosure

open Lean Elab Command in
/-- Liste les constantes de la fermeture d'un nom qui viennent du paquet externe GRH (modules `Lib.*`, `New.*`, `Main`, `Statements`, `Challenge`), définitions et théorèmes séparés. -/
elab "audit_external " id:ident : command => liftTermElabM do
  let env ← getEnv
  let root ← realizeGlobalConstNoOverload id
  let mut seen : NameSet := {}
  let mut order : Array Name := #[]
  let mut stack : Array Name := #[root]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    order := order.push n
    let some ci := env.find? n | continue
    stack := stack ++ ci.type.getUsedConstants
    if let some v := ci.value? (allowOpaque := true) then stack := stack ++ v.getUsedConstants
  let extRoots : List Name := [`Lib, `New, `Main, `Statements, `Challenge]
  let mut thms : Array Name := #[]
  let mut others : Array Name := #[]
  for n in order do
    let some idx := env.getModuleIdxFor? n | continue
    let some modName := env.header.moduleNames[idx.toNat]? | continue
    if extRoots.contains modName.getRoot then
      match env.find? n with
      | some (.thmInfo _) => thms := thms.push n
      | _ => others := others.push n
  thms := thms.qsort (fun a b => a.toString < b.toString)
  others := others.qsort (fun a b => a.toString < b.toString)
  logInfo m!"{root} : {seen.size} constantes parcourues ; externes : {thms.size} théorèmes, {others.size} autres (définitions, instances, structures, auto-générées)\nthéorèmes externes ({thms.size}) :\n{thms.toList}\nautres constantes externes ({others.size}) :\n{others.toList}"

assert_avoids RHClosure.own_analyticAt_entireL : isPolar_primeError IsPolar.landau entireL_ne_zero_of_primeError_le New.grh riemannHypothesis eventually_primeError_le_rpow analyticAt_entireL entireL_ne_zero LSeriesHasSum_mul_vonMangoldt tendsto_sub_mul_logDeriv_entireL
assert_avoids RHClosure.own_entireL_ne_zero_of_one_le_re : isPolar_primeError IsPolar.landau entireL_ne_zero_of_primeError_le New.grh riemannHypothesis eventually_primeError_le_rpow analyticAt_entireL entireL_ne_zero LSeriesHasSum_mul_vonMangoldt tendsto_sub_mul_logDeriv_entireL
assert_avoids RHClosure.own_LSeriesHasSum_twist_vonMangoldt : isPolar_primeError IsPolar.landau entireL_ne_zero_of_primeError_le New.grh riemannHypothesis eventually_primeError_le_rpow analyticAt_entireL entireL_ne_zero LSeriesHasSum_mul_vonMangoldt tendsto_sub_mul_logDeriv_entireL
assert_avoids RHClosure.own_tendsto_sub_mul_logDeriv_entireL : isPolar_primeError IsPolar.landau entireL_ne_zero_of_primeError_le New.grh riemannHypothesis eventually_primeError_le_rpow analyticAt_entireL entireL_ne_zero LSeriesHasSum_mul_vonMangoldt tendsto_sub_mul_logDeriv_entireL

#print axioms RHClosure.own_analyticAt_entireL
#print axioms RHClosure.own_entireL_ne_zero_of_one_le_re
#print axioms RHClosure.own_LSeriesHasSum_twist_vonMangoldt
#print axioms RHClosure.own_tendsto_sub_mul_logDeriv_entireL

audit_external RHClosure.own_analyticAt_entireL
audit_external RHClosure.own_entireL_ne_zero_of_one_le_re
audit_external RHClosure.own_LSeriesHasSum_twist_vonMangoldt
audit_external RHClosure.own_tendsto_sub_mul_logDeriv_entireL
