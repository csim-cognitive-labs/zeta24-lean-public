import Bridge.StepAK
import Bridge.StepBS2
import Bridge.StepBS3
import New.Endgame.PrimeError
import Bridge.StepZ
import RHV6Fresh.Terminal.OffCarrier

attribute [-instance] complexPlace instSecondCountableTopologyComplex_lib instContinuousAddComplex_lib
  instValuativeArcComplex IsAICLocal.toIsDomain instIsAICLocal instIsAICOfIsAlgClosed

open Complex Finset Filter Topology ArithmeticFunction
local notation "Lam" => ArithmeticFunction.vonMangoldt

namespace RHClosure

section PartA
variable (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M]

/-- Somme partielle caractère `ξ` modulo `M`. -/
noncomputable def bt4P (ξ : DirichletCharacter ℂ M) (N : ℕ) : ℂ :=
  ∑ n ∈ Ioc 0 N, ξ (n : ZMod M) * (Lam n : ℂ) / (n : ℂ)

/-- Somme partielle du caractère tordu `quadTwist ξ d`. -/
noncomputable def bt4Q (ξ : DirichletCharacter ℂ M) (N : ℕ) : ℂ :=
  ∑ n ∈ Ioc 0 N, quadTwist ξ d (n : ZMod (M * d)) * (Lam n : ℂ) / (n : ℂ)

/-- Terme des puissances de premiers divisant `M`. -/
noncomputable def bt4nc (k : ℕ) : ℝ := if ¬ Nat.Coprime k M then Lam k / (k : ℝ) else 0

theorem bt4nc_nonneg (k : ℕ) : 0 ≤ bt4nc M k := by
  unfold bt4nc
  split_ifs <;> first | exact le_rfl | exact div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg k)

theorem bt4nc_sum_Ioc (N : ℕ) :
    ∑ k ∈ Ioc 0 N, bt4nc M k
      = ∑ k ∈ (Ioc 0 N).filter (fun k => ¬ Nat.Coprime k M), Lam k / (k : ℝ) := by
  rw [Finset.sum_filter]; rfl

theorem bt4nc_sum_range (N : ℕ) :
    ∑ k ∈ range (N + 1), bt4nc M k = ∑ k ∈ Ioc 0 N, bt4nc M k := by
  symm
  refine Finset.sum_subset ?_ ?_
  · intro k hk; rw [Finset.mem_Ioc] at hk; rw [Finset.mem_range]; omega
  · intro k hk hk'
    rw [Finset.mem_range] at hk
    have : k = 0 := by
      by_contra h; apply hk'; rw [Finset.mem_Ioc]; omega
    subst this
    simp [bt4nc]

theorem bt4nc_summable : Summable (bt4nc M) := by
  refine summable_of_sum_range_le (c := ∑ p ∈ M.primeFactors, Real.log p)
    (fun k => bt4nc_nonneg M k) fun n => ?_
  cases n with
  | zero => simp only [Finset.range_zero, Finset.sum_empty]
            exact Finset.sum_nonneg fun p _ => Real.log_natCast_nonneg p
  | succ m =>
    rw [bt4nc_sum_range, bt4nc_sum_Ioc]
    exact bs2_noncoprime_sum M (NeZero.ne M) m

theorem bt4nc_tendsto :
    Tendsto (fun N : ℕ => ∑ k ∈ (Ioc 0 N).filter (fun k => ¬ Nat.Coprime k M), Lam k / (k : ℝ))
      atTop (𝓝 (∑' k, bt4nc M k)) := by
  have h := (bt4nc_summable M).hasSum.tendsto_sum_nat
  have h2 := h.comp (tendsto_add_atTop_nat 1)
  refine h2.congr fun N => ?_
  show ∑ k ∈ range (N + 1), bt4nc M k = _
  rw [bt4nc_sum_range, bt4nc_sum_Ioc]

/-- Identité exacte (Shapiro) pour chaque `N`. -/
theorem bt4_identity (N : ℕ) :
    ((∑ k ∈ Ioc 0 N, lambdaClass d M k / (k : ℝ) : ℝ) : ℂ)
      = ((Nat.totient M : ℕ) : ℂ)⁻¹ *
        (((∑ k ∈ Ioc 0 N, Lam k / (k : ℝ)
            - ∑ k ∈ (Ioc 0 N).filter (fun k => ¬ Nat.Coprime k M), Lam k / (k : ℝ) : ℝ) : ℂ)
          + ∑ ξ ∈ (univ : Finset (DirichletCharacter ℂ M)).erase 1, bt4P M ξ N
          - ∑ ξ : DirichletCharacter ℂ M, bt4Q d M ξ N) := by
  classical
  have hsum : ((∑ k ∈ Ioc 0 N, lambdaClass d M k / (k : ℝ) : ℝ) : ℂ)
      = ((Nat.totient M : ℕ) : ℂ)⁻¹ * ∑ ξ : DirichletCharacter ℂ M, (bt4P M ξ N - bt4Q d M ξ N) := by
    push_cast
    have e1 : ∀ n ∈ Ioc 0 N, (lambdaClass d M n : ℂ) / (n : ℂ) = ((Nat.totient M : ℕ) : ℂ)⁻¹ *
        ∑ ξ : DirichletCharacter ℂ M, ((ξ (n : ZMod M) * (Lam n : ℂ)
          - quadTwist ξ d (n : ZMod (M * d)) * (Lam n : ℂ)) / (n : ℂ)) := by
      intro n _
      rw [bs2_lambda_complex, mul_div_assoc, Finset.sum_div]
    rw [Finset.sum_congr rfl e1, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun ξ _ => ?_
    simp only [bt4P, bt4Q, ← Finset.sum_sub_distrib, sub_div]
  have hP1 : bt4P M 1 N = (((∑ k ∈ Ioc 0 N, Lam k / (k : ℝ))
      - ∑ k ∈ (Ioc 0 N).filter (fun k => ¬ Nat.Coprime k M), Lam k / (k : ℝ) : ℝ) : ℂ) := by
    have e : ∑ k ∈ Ioc 0 N, Lam k / (k : ℝ)
        = ∑ k ∈ (Ioc 0 N).filter (fun k => Nat.Coprime k M), Lam k / (k : ℝ)
          + ∑ k ∈ (Ioc 0 N).filter (fun k => ¬ Nat.Coprime k M), Lam k / (k : ℝ) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [e, add_sub_cancel_right]
    simp only [bt4P]
    push_cast
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases h : Nat.Coprime n M
    · have hu : IsUnit (n : ZMod M) := (ZMod.isUnit_iff_coprime n M).mpr h
      rw [if_pos h, MulChar.one_apply hu]; ring
    · have hu : ¬ IsUnit (n : ZMod M) := fun hh => h ((ZMod.isUnit_iff_coprime n M).mp hh)
      rw [if_neg h, MulChar.map_nonunit _ hu]; simp
  have hdecomp : ∑ ξ : DirichletCharacter ℂ M, (bt4P M ξ N - bt4Q d M ξ N)
      = bt4P M 1 N + ∑ ξ ∈ (univ : Finset (DirichletCharacter ℂ M)).erase 1, bt4P M ξ N
        - ∑ ξ, bt4Q d M ξ N := by
    rw [Finset.sum_sub_distrib,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : DirichletCharacter ℂ M))]
  rw [hsum, hdecomp, hP1]

theorem bt4_primeError_eq (x : ℝ) :
    ((primeError d M x + lambdaSum d M 1 x + (logDerivMean d M 1).re : ℝ) : ℂ)
      = ((Nat.totient M : ℕ) : ℂ)⁻¹ *
        (((∑ k ∈ Icc 1 ⌊x⌋₊, Lam k / (k : ℝ) - Real.log x
            - ∑ k ∈ (Ioc 0 ⌊x⌋₊).filter (fun k => ¬ Nat.Coprime k M), Lam k / (k : ℝ) : ℝ) : ℂ)
          + ∑ ξ ∈ (univ : Finset (DirichletCharacter ℂ M)).erase 1, bt4P M ξ ⌊x⌋₊
          - ∑ ξ : DirichletCharacter ℂ M, bt4Q d M ξ ⌊x⌋₊) := by
  have hφ : ((Nat.totient M : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))).ne'
  have hIcc : Icc 1 ⌊x⌋₊ = Ioc 0 ⌊x⌋₊ := by ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  have h0 : lambdaSum d M 0 x = ∑ k ∈ Ioc 0 ⌊x⌋₊, lambdaClass d M k / (k : ℝ) := by
    simp only [lambdaSum, pow_zero, mul_one, div_one]
    rw [hIcc]
  have e : primeError d M x + lambdaSum d M 1 x + (logDerivMean d M 1).re
      = ∑ k ∈ Ioc 0 ⌊x⌋₊, lambdaClass d M k / (k : ℝ) - Real.log x / (Nat.totient M : ℝ) := by
    unfold primeError; rw [h0]; ring
  rw [e, ← hIcc]
  have hid := bt4_identity d M ⌊x⌋₊
  rw [hIcc] at *
  push_cast at hid ⊢
  rw [hid]
  field_simp
  ring

/-- **BT4-A.** Réduction conditionnelle pour `M` général.  Hypothèses (limites d'entrée) :
(ha) `Σ_{k≤x} Λ(k)/k − log x → a` ; (hb) pour chaque caractère non principal `ξ` modulo `M`,
`Σ_{n≤N} ξ(n)Λ(n)/n → bP ξ` ; (hb') pour chaque `ξ`, `Σ_{n≤N} (quadTwist ξ d)(n)Λ(n)/n → bQ ξ` ;
(hc) `lambdaSum d M 1 x → 1/φ(M)`.  Alors `primeError d M x` converge, vers
`Re(φ(M)⁻¹ (a − Σ' k, bt4nc M k + Σ_{ξ≠1} bP ξ − Σ_ξ bQ ξ)) − 1/φ(M) − Re logDerivMean d M 1`. -/
theorem bt4_primeError_tendsto_of_inputs {a : ℝ}
    (bP bQ : DirichletCharacter ℂ M → ℂ)
    (ha : Tendsto (fun x : ℝ => ∑ k ∈ Icc 1 ⌊x⌋₊, Lam k / (k : ℝ) - Real.log x) atTop (𝓝 a))
    (hb : ∀ ξ : DirichletCharacter ℂ M, ξ ≠ 1 →
      Tendsto (fun N : ℕ => bt4P M ξ N) atTop (𝓝 (bP ξ)))
    (hb' : ∀ ξ : DirichletCharacter ℂ M, Tendsto (fun N : ℕ => bt4Q d M ξ N) atTop (𝓝 (bQ ξ)))
    (hc : Tendsto (fun x : ℝ => lambdaSum d M 1 x) atTop (𝓝 (1 / (Nat.totient M : ℝ)))) :
    Tendsto (fun x : ℝ => primeError d M x) atTop
      (𝓝 ((((Nat.totient M : ℕ) : ℂ)⁻¹ *
          ((a : ℂ) - ((∑' k, bt4nc M k : ℝ) : ℂ)
            + ∑ ξ ∈ (univ : Finset (DirichletCharacter ℂ M)).erase 1, bP ξ
            - ∑ ξ : DirichletCharacter ℂ M, bQ ξ)).re
        - 1 / (Nat.totient M : ℝ) - (logDerivMean d M 1).re)) := by
  have hfl : Tendsto (fun x : ℝ => ⌊x⌋₊) atTop atTop := tendsto_nat_floor_atTop
  have hnc : Tendsto (fun x : ℝ => ∑ k ∈ (Ioc 0 ⌊x⌋₊).filter (fun k => ¬ Nat.Coprime k M),
      Lam k / (k : ℝ)) atTop (𝓝 (∑' k, bt4nc M k)) := (bt4nc_tendsto M).comp hfl
  have h1 : Tendsto (fun x : ℝ => (((∑ k ∈ Icc 1 ⌊x⌋₊, Lam k / (k : ℝ) - Real.log x
      - ∑ k ∈ (Ioc 0 ⌊x⌋₊).filter (fun k => ¬ Nat.Coprime k M), Lam k / (k : ℝ) : ℝ)) : ℂ))
      atTop (𝓝 (((a - ∑' k, bt4nc M k : ℝ) : ℂ))) :=
    (Complex.continuous_ofReal.tendsto _).comp (ha.sub hnc)
  have h2 : Tendsto (fun x : ℝ => ∑ ξ ∈ (univ : Finset (DirichletCharacter ℂ M)).erase 1,
      bt4P M ξ ⌊x⌋₊) atTop (𝓝 (∑ ξ ∈ (univ : Finset (DirichletCharacter ℂ M)).erase 1, bP ξ)) :=
    tendsto_finsetSum _ fun ξ hξ => (hb ξ (Finset.ne_of_mem_erase hξ)).comp hfl
  have h3 : Tendsto (fun x : ℝ => ∑ ξ : DirichletCharacter ℂ M, bt4Q d M ξ ⌊x⌋₊) atTop
      (𝓝 (∑ ξ : DirichletCharacter ℂ M, bQ ξ)) :=
    tendsto_finsetSum _ fun ξ _ => (hb' ξ).comp hfl
  have hG := (tendsto_const_nhds (x := ((Nat.totient M : ℕ) : ℂ)⁻¹)).mul ((h1.add h2).sub h3)
  have hGre := (Complex.continuous_re.tendsto _).comp hG
  have hfin := (hGre.sub hc).sub_const ((logDerivMean d M 1).re)
  simp only [Complex.ofReal_sub] at hfin
  refine hfin.congr fun x => ?_
  have := congrArg Complex.re (bt4_primeError_eq d M x)
  rw [Complex.ofReal_re] at this
  simp only [Complex.ofReal_sub] at this
  simp only [Function.comp]
  linarith

/-- Les quatre limites d'entrée (ha), (hb), (hb'), (hc), regroupées. -/
def BT4Inputs (a : ℝ) (bP bQ : DirichletCharacter ℂ M → ℂ) : Prop :=
  Tendsto (fun x : ℝ => ∑ k ∈ Icc 1 ⌊x⌋₊, Lam k / (k : ℝ) - Real.log x) atTop (𝓝 a) ∧
  (∀ ξ : DirichletCharacter ℂ M, ξ ≠ 1 → Tendsto (fun N : ℕ => bt4P M ξ N) atTop (𝓝 (bP ξ))) ∧
  (∀ ξ : DirichletCharacter ℂ M, Tendsto (fun N : ℕ => bt4Q d M ξ N) atTop (𝓝 (bQ ξ))) ∧
  Tendsto (fun x : ℝ => lambdaSum d M 1 x) atTop (𝓝 (1 / (Nat.totient M : ℝ)))

/-- La limite `ℓ` de `primeError d M`, en fonction des limites d'entrée. -/
noncomputable def bt4Limit (a : ℝ) (bP bQ : DirichletCharacter ℂ M → ℂ) : ℝ :=
  (((Nat.totient M : ℕ) : ℂ)⁻¹ *
          ((a : ℂ) - ((∑' k, bt4nc M k : ℝ) : ℂ)
            + ∑ ξ ∈ (univ : Finset (DirichletCharacter ℂ M)).erase 1, bP ξ
            - ∑ ξ : DirichletCharacter ℂ M, bQ ξ)).re
        - 1 / (Nat.totient M : ℝ) - (logDerivMean d M 1).re

theorem bt4_primeError_tendsto_of_bundle {a : ℝ} {bP bQ : DirichletCharacter ℂ M → ℂ}
    (h : BT4Inputs d M a bP bQ) :
    Tendsto (fun x : ℝ => primeError d M x) atTop (𝓝 (bt4Limit d M a bP bQ)) :=
  bt4_primeError_tendsto_of_inputs d M bP bQ h.1 h.2.1 h.2.2.1 h.2.2.2

/-- Le `n`-ième premier de raccord (rang `n+1`) tend vers l'infini. -/
theorem bt4_junction_prime_tendsto :
    Tendsto (fun n : ℕ => ((RHV3Lean.fnPrimeAtRank (n + 1) : ℕ) : ℝ)) atTop atTop := by
  have h : Tendsto (fun n : ℕ => RHV3Lean.fnPrimeAtRank n) atTop atTop :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  have h2 := h.comp (tendsto_add_atTop_nat 1)
  exact tendsto_natCast_atTop_atTop.comp h2

/-- **BT4-A2.** Forme jonction : le plafond local `primeError` au premier de rang `n+1` converge vers `ℓ`. -/
theorem bt4_primeError_tendsto_at_junction {a : ℝ} {bP bQ : DirichletCharacter ℂ M → ℂ}
    (h : BT4Inputs d M a bP bQ) :
    Tendsto (fun n : ℕ => primeError d M ((RHV3Lean.fnPrimeAtRank (n + 1) : ℕ) : ℝ)) atTop
      (𝓝 (bt4Limit d M a bP bQ)) :=
  (bt4_primeError_tendsto_of_bundle d M h).comp bt4_junction_prime_tendsto

/-- **BT4-A3.** Conséquence pour les porteurs OFF : pour tout `ε > 0`, il existe un rang `n₀` tel que
tout porteur OFF `K` de rang `K.n ≥ n₀` vérifie `|primeError (p_{K.n+1}) − ℓ| < ε`
(tous les rangs sauf un nombre fini). -/
theorem bt4_offCarrier_close_to_limit {a : ℝ} {bP bQ : DirichletCharacter ℂ M → ℂ}
    (h : BT4Inputs d M a bP bQ) (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      |primeError d M ((RHV3Lean.fnPrimeAtRank (n + 1) : ℕ) : ℝ) - bt4Limit d M a bP bQ| < ε ∧
      ∀ K : RHV6Fresh.OffCarrier, K.n = n →
        |primeError d M ((RHV3Lean.fnPrimeAtRank (K.n + 1) : ℕ) : ℝ) - bt4Limit d M a bP bQ| < ε := by
  have := Metric.tendsto_atTop.mp (bt4_primeError_tendsto_at_junction d M h) ε hε
  obtain ⟨n₀, hn₀⟩ := this
  refine ⟨n₀, fun n hn => ?_⟩
  have h1 := hn₀ n hn
  rw [Real.dist_eq] at h1
  exact ⟨h1, fun K hK => hK ▸ h1⟩

/-- Même énoncé pour les paramètres de la classe `InClass`, `M = N₀`. -/
theorem bt4_class_junction_tendsto (q : ℕ) [NeZero q] (dd : Nat.Primes) (hd : InClass q dd)
    {a : ℝ} {bP bQ : DirichletCharacter ℂ (classParameters q dd hd).N₀ → ℂ}
    (h : BT4Inputs (classParameters q dd hd).d (classParameters q dd hd).N₀ a bP bQ) :
    Tendsto (fun n : ℕ => primeError (classParameters q dd hd).d (classParameters q dd hd).N₀
        ((RHV3Lean.fnPrimeAtRank (n + 1) : ℕ) : ℝ)) atTop
      (𝓝 (bt4Limit (classParameters q dd hd).d (classParameters q dd hd).N₀ a bP bQ)) :=
  bt4_primeError_tendsto_at_junction _ _ h

end PartA

section PartB
open scoped LSeries.notation
noncomputable def bt4w (t : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ (-t) - ((n + 1 : ℕ) : ℝ) ^ (-t)

theorem bt4w_nonneg {t : ℝ} (ht : 0 ≤ t) {n : ℕ} (hn : 1 ≤ n) : 0 ≤ bt4w t n := by
  unfold bt4w
  have h1 : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
  have := Real.rpow_le_rpow_of_nonpos h1 h2 (by linarith : -t ≤ 0)
  linarith

theorem bt4w_sum (t : ℝ) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, bt4w t n = 1 - ((N + 1 : ℕ) : ℝ) ^ (-t) := by
  induction N with
  | zero => simp only [Finset.Ioc_self, Finset.sum_empty]; norm_num
  | succ m ih =>
    rw [Finset.sum_Ioc_succ_top (by omega), ih]
    unfold bt4w; simp

theorem bt4_abel_parts (c Cn : ℕ → ℂ) (h0 : Cn 0 = 0) (hC : ∀ n, Cn (n + 1) = Cn n + c (n + 1))
    (t : ℝ) (N : ℕ) :
    ∑ k ∈ Ioc 0 N, c k * (((k : ℝ) ^ (-t) : ℝ) : ℂ)
      = Cn N * ((((N + 1 : ℕ) : ℝ) ^ (-t) : ℝ) : ℂ)
        + ∑ n ∈ Ioc 0 N, Cn n * ((bt4w t n : ℝ) : ℂ) := by
  induction N with
  | zero => simp only [Finset.Ioc_self, Finset.sum_empty, h0, zero_mul, zero_add]
  | succ m ih =>
    rw [Finset.sum_Ioc_succ_top (by omega), ih, Finset.sum_Ioc_succ_top (by omega), hC m]
    unfold bt4w
    push_cast
    ring

/-- Théorème d'Abel pour les séries de Dirichlet réelles. -/
theorem bt4_abel (c : ℕ → ℂ) (C : ℂ)
    (hc : Tendsto (fun N : ℕ => ∑ k ∈ Ioc 0 N, c k) atTop (𝓝 C))
    (hsum : ∀ t : ℝ, 0 < t → Summable (fun k : ℕ => c k * (((k : ℝ) ^ (-t) : ℝ) : ℂ))) :
    Tendsto (fun t : ℝ => ∑' k : ℕ, c k * (((k : ℝ) ^ (-t) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 C) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set Cn : ℕ → ℂ := fun n => ∑ k ∈ Ioc 0 n, c k with hCn
  have hC0 : Cn 0 = 0 := by simp only [hCn, Finset.Ioc_self, Finset.sum_empty]
  have hCs : ∀ n, Cn (n + 1) = Cn n + c (n + 1) := fun n => by
    simp only [hCn]; rw [Finset.sum_Ioc_succ_top (by omega)]
  obtain ⟨n0, hn0⟩ := Metric.tendsto_atTop.mp hc (ε / 4) (by positivity)
  set H : ℝ → ℝ := fun t => ∑ n ∈ Ioc 0 n0, ‖Cn n - C‖ * bt4w t n with hH
  have hHlim : Tendsto H (𝓝[>] 0) (𝓝 0) := by
    have hcont : ∀ n : ℕ, 1 ≤ n → Tendsto (fun t : ℝ => bt4w t n) (𝓝 0) (𝓝 0) := by
      intro n hn
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      have hn'' : ((n + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n + 1 ≠ 0)
      have h1 : Tendsto (fun t : ℝ => (n : ℝ) ^ (-t)) (𝓝 0) (𝓝 ((n : ℝ) ^ (-(0 : ℝ)))) :=
        ((Real.continuousAt_const_rpow hn').tendsto.comp (tendsto_neg (0 : ℝ))) |> fun h => by
          simpa [Function.comp_def] using h
      have h2 : Tendsto (fun t : ℝ => ((n + 1 : ℕ) : ℝ) ^ (-t)) (𝓝 0)
          (𝓝 (((n + 1 : ℕ) : ℝ) ^ (-(0 : ℝ)))) :=
        ((Real.continuousAt_const_rpow hn'').tendsto.comp (tendsto_neg (0 : ℝ))) |> fun h => by
          simpa [Function.comp_def] using h
      have := h1.sub h2
      simpa [bt4w] using this
    have : Tendsto H (𝓝 0) (𝓝 (∑ n ∈ Ioc 0 n0, ‖Cn n - C‖ * 0)) := by
      refine tendsto_finsetSum _ fun n hn => ?_
      exact (hcont n (by have := (Finset.mem_Ioc.mp hn).1; omega)).const_mul _
    simp only [mul_zero, Finset.sum_const_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ t in 𝓝[>] 0, H t < ε / 4 := hHlim.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hev, self_mem_nhdsWithin] with t htH ht
  have ht0 : (0 : ℝ) < t := ht
  have hpart : Tendsto (fun N : ℕ => ∑ k ∈ Ioc 0 N, c k * (((k : ℝ) ^ (-t) : ℝ) : ℂ)) atTop
      (𝓝 (∑' k : ℕ, c k * (((k : ℝ) ^ (-t) : ℝ) : ℂ))) := by
    have h := (hsum t ht0).hasSum.tendsto_sum_nat
    have h2 := h.comp (tendsto_add_atTop_nat 1)
    refine h2.congr fun N => ?_
    show ∑ k ∈ range (N + 1), _ = _
    symm
    refine Finset.sum_subset ?_ ?_
    · intro k hk; rw [Finset.mem_Ioc] at hk; rw [Finset.mem_range]; omega
    · intro k hk hk'
      have : k = 0 := by
        rw [Finset.mem_range] at hk
        by_contra h; apply hk'; rw [Finset.mem_Ioc]; omega
      subst this; simp
      exact Or.inr (Real.zero_rpow (neg_ne_zero.mpr ht0.ne'))
  have hg : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) ^ (-t)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop ht0).comp ((tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 1))
  have hgc : Tendsto (fun N : ℕ => ((((N + 1 : ℕ) : ℝ) ^ (-t) : ℝ) : ℂ)) atTop (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto 0).comp hg
    rw [Complex.ofReal_zero] at this
    exact this
  set D : ℕ → ℂ := fun N => ∑ n ∈ Ioc 0 N, (Cn n - C) * ((bt4w t n : ℝ) : ℂ) with hD
  have hDeq : ∀ N, ∑ k ∈ Ioc 0 N, c k * (((k : ℝ) ^ (-t) : ℝ) : ℂ) - C
      = (Cn N - C) * ((((N + 1 : ℕ) : ℝ) ^ (-t) : ℝ) : ℂ) + D N := by
    intro N
    rw [bt4_abel_parts c Cn hC0 hCs]
    have hs := bt4w_sum t N
    have e1 : ∑ n ∈ Ioc 0 N, (Cn n - C) * ((bt4w t n : ℝ) : ℂ)
        = ∑ n ∈ Ioc 0 N, Cn n * ((bt4w t n : ℝ) : ℂ) - C * ((∑ n ∈ Ioc 0 N, bt4w t n : ℝ) : ℂ) := by
      push_cast
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      ring
    simp only [hD]
    rw [e1, hs]
    push_cast
    ring
  have hDlim : Tendsto D atTop (𝓝 (∑' k : ℕ, c k * (((k : ℝ) ^ (-t) : ℝ) : ℂ) - C)) := by
    have h1 : Tendsto (fun N : ℕ => (Cn N - C) * ((((N + 1 : ℕ) : ℝ) ^ (-t) : ℝ) : ℂ)) atTop (𝓝 0) := by
      have := (hc.sub_const C).mul hgc
      simpa using this
    have h2 := (hpart.sub_const C).sub h1
    simp only [sub_zero] at h2
    refine h2.congr fun N => ?_
    rw [hDeq N]; ring
  have hbound : ∀ N, n0 ≤ N → ‖D N‖ ≤ H t + ε / 4 := by
    intro N hN
    have hsplit : D N = ∑ n ∈ Ioc 0 n0, (Cn n - C) * ((bt4w t n : ℝ) : ℂ)
        + ∑ n ∈ Ioc n0 N, (Cn n - C) * ((bt4w t n : ℝ) : ℂ) := by
      simp only [hD]; rw [Finset.sum_Ioc_consecutive _ (Nat.zero_le _) hN]
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sum_le _ _).trans (le_of_eq ?_)
      simp only [hH]
      refine Finset.sum_congr rfl fun n hn => ?_
      have := bt4w_nonneg ht0.le (by have := (Finset.mem_Ioc.mp hn).1; omega : 1 ≤ n)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg this]
    · refine (norm_sum_le _ _).trans ?_
      have h3 : ∀ n ∈ Ioc n0 N, ‖(Cn n - C) * ((bt4w t n : ℝ) : ℂ)‖ ≤ ε / 4 * bt4w t n := by
        intro n hn
        have hn1 := (Finset.mem_Ioc.mp hn).1
        have := bt4w_nonneg ht0.le (by omega : 1 ≤ n)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg this]
        have h4 := hn0 n (by omega)
        rw [dist_eq_norm] at h4
        exact mul_le_mul_of_nonneg_right h4.le this
      refine (Finset.sum_le_sum h3).trans ?_
      rw [← Finset.mul_sum]
      have h5 : ∑ n ∈ Ioc n0 N, bt4w t n ≤ 1 := by
        have h6 : ∑ n ∈ Ioc n0 N, bt4w t n ≤ ∑ n ∈ Ioc 0 N, bt4w t n :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_left (Nat.zero_le _))
            (fun n hn _ => bt4w_nonneg ht0.le (by have := (Finset.mem_Ioc.mp hn).1; omega))
        rw [bt4w_sum] at h6
        have : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ (-t) := Real.rpow_nonneg (by positivity) _
        linarith
      nlinarith
  have hlim : ‖∑' k : ℕ, c k * (((k : ℝ) ^ (-t) : ℝ) : ℂ) - C‖ ≤ H t + ε / 4 :=
    le_of_tendsto hDlim.norm (Filter.eventually_atTop.mpr ⟨n0, hbound⟩)
  rw [dist_eq_norm]
  linarith


open ArithmeticFunction in
theorem bt4_series_eq (N : ℕ) (χ : DirichletCharacter ℂ N) (t : ℝ) (ht : 0 < t) (k : ℕ) :
    LSeries.term (↗χ * ↗Λ) ((1 + t : ℝ) : ℂ) k
      = (χ (k : ZMod N) * (vonMangoldt k : ℂ) / (k : ℂ)) * (((k : ℝ) ^ (-t) : ℝ) : ℂ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [LSeries.term]
  · have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    have hkr : (0 : ℝ) < k := by exact_mod_cast hk
    rw [LSeries.term_of_ne_zero hk.ne', Pi.mul_apply, Complex.ofReal_cpow hkr.le,
      Complex.ofReal_natCast, Complex.ofReal_neg, Complex.cpow_neg, Complex.ofReal_add,
      Complex.ofReal_one, Complex.cpow_add _ _ hk0, Complex.cpow_one]
    field_simp

open ArithmeticFunction in
theorem bt4_summable_twist {N : ℕ} (χ : DirichletCharacter ℂ N) (t : ℝ) (ht : 0 < t) :
    Summable (fun k : ℕ => (χ (k : ZMod N) * (vonMangoldt k : ℂ) / (k : ℂ))
      * (((k : ℝ) ^ (-t) : ℝ) : ℂ)) := by
  have h := DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ (s := ((1 + t : ℝ) : ℂ))
    (by simpa using ht)
  exact h.congr (bt4_series_eq N χ t ht)

open ArithmeticFunction in
theorem bt4_tsum_twist {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (t : ℝ) (ht : 0 < t) :
    ∑' k : ℕ, (χ (k : ZMod N) * (vonMangoldt k : ℂ) / (k : ℂ)) * (((k : ℝ) ^ (-t) : ℝ) : ℂ)
      = -logDeriv χ.LFunction ((1 + t : ℝ) : ℂ) := by
  have hs : 1 < (((1 + t : ℝ) : ℂ)).re := by simpa using ht
  have e1 : ∑' k : ℕ, (χ (k : ZMod N) * (vonMangoldt k : ℂ) / (k : ℂ)) * (((k : ℝ) ^ (-t) : ℝ) : ℂ)
      = LSeries (↗χ * ↗Λ) ((1 + t : ℝ) : ℂ) := by
    unfold LSeries
    exact tsum_congr fun k => (bt4_series_eq N χ t ht k).symm
  rw [e1, DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs, logDeriv_apply, neg_div]
  have hev : (fun z : ℂ => LSeries (↗χ) z) =ᶠ[𝓝 ((1 + t : ℝ) : ℂ)] χ.LFunction := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds hs] with z hz
    exact (DirichletCharacter.LFunction_eq_LSeries χ hz).symm
  rw [hev.deriv_eq, (DirichletCharacter.LFunction_eq_LSeries χ hs).symm]

open ArithmeticFunction in
/-- **B2.** Identification de la limite : si `Σ_{k ≤ n} ψ(k)Λ(k)/k → b` (ψ non principal),
alors `b = −L'/L(1, ψ)`. -/
theorem bt4_nonprincipal_identification {N : ℕ} [NeZero N] {ψ : DirichletCharacter ℂ N}
    (hψ : ψ ≠ 1) {b : ℂ}
    (hb : Tendsto (fun n : ℕ => ∑ k ∈ Ioc 0 n, ψ (k : ZMod N) * (vonMangoldt k : ℂ) / (k : ℂ))
      atTop (𝓝 b)) :
    b = -logDeriv ψ.LFunction 1 := by
  set c : ℕ → ℂ := fun k => ψ (k : ZMod N) * (vonMangoldt k : ℂ) / (k : ℂ) with hc
  have hlim := bt4_abel c b hb (fun t ht => bt4_summable_twist ψ t ht)
  have hdiff : Differentiable ℂ ψ.LFunction := DirichletCharacter.differentiable_LFunction hψ
  have hne : ψ.LFunction 1 ≠ 0 := DirichletCharacter.LFunction_apply_one_ne_zero hψ
  have hcl : ContinuousAt (logDeriv ψ.LFunction) 1 := by
    have h1 : ContinuousAt (deriv ψ.LFunction) 1 := (hdiff.analyticAt 1).deriv.continuousAt
    have h2 : ContinuousAt ψ.LFunction 1 := hdiff.continuous.continuousAt
    have : logDeriv ψ.LFunction = fun z => deriv ψ.LFunction z / ψ.LFunction z := by
      funext z; exact logDeriv_apply _ _
    rw [this]
    exact h1.div h2 hne
  have hg : Tendsto (fun t : ℝ => -logDeriv ψ.LFunction ((1 + t : ℝ) : ℂ)) (𝓝[>] 0)
      (𝓝 (-logDeriv ψ.LFunction 1)) := by
    have hc1 : Tendsto (fun t : ℝ => ((1 + t : ℝ) : ℂ)) (𝓝 0) (𝓝 1) := by
      have hcc : Continuous (fun t : ℝ => ((1 + t : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp (continuous_const.add continuous_id)
      have := hcc.tendsto (0 : ℝ)
      simpa using this
    have := (hcl.tendsto.comp hc1).neg
    exact this.mono_left nhdsWithin_le_nhds
  have hlim2 : Tendsto (fun t : ℝ => ∑' k : ℕ, c k * (((k : ℝ) ^ (-t) : ℝ) : ℂ)) (𝓝[>] 0)
      (𝓝 (-logDeriv ψ.LFunction 1)) := by
    refine hg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (bt4_tsum_twist ψ t ht).symm
  exact tendsto_nhds_unique hlim hlim2


open DirichletCharacter in
theorem bt4_trivchar_logDeriv (M : ℕ) [NeZero M] (t : ℝ) (ht : 0 < t) :
    -logDeriv (LFunctionTrivChar₁ M) ((1 + t : ℝ) : ℂ)
      = -logDeriv (LFunction (1 : DirichletCharacter ℂ M)) ((1 + t : ℝ) : ℂ) - 1 / (t : ℂ) := by
  set s : ℂ := ((1 + t : ℝ) : ℂ) with hs
  have hs1 : s ≠ 1 := by
    intro h
    have : t = 0 := by
      have := congrArg Complex.re h
      simp [hs] at this
      exact this
    exact ht.ne' this
  have hs1' : s - 1 = (t : ℂ) := by simp [hs]
  have hre : 1 ≤ s.re := by simp [hs]; exact ht.le
  have hL : LFunction (1 : DirichletCharacter ℂ M) s ≠ 0 :=
    LFunction_ne_zero_of_one_le_re 1 (.inr hs1) hre
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hE : LFunctionTrivChar₁ M s = (s - 1) * LFunctionTrivChar M s := by
    simp only [LFunctionTrivChar₁, Function.update_of_ne hs1]
  rw [logDeriv_apply, logDeriv_apply, deriv_LFunctionTrivChar₁_apply_of_ne_one M hs1, hE]
  show -(((s - 1) * deriv (LFunctionTrivChar M) s + LFunctionTrivChar M s) /
      ((s - 1) * LFunctionTrivChar M s)) = -(deriv (LFunctionTrivChar M) s / LFunctionTrivChar M s) - 1 / (t : ℂ)
  have hL' : LFunctionTrivChar M s ≠ 0 := hL
  rw [hs1']
  field_simp
  ring


theorem bt4_zeta_term (t : ℝ) (ht : 0 < t) (k : ℕ) :
    1 / (k : ℂ) ^ ((1 + t : ℝ) : ℂ) = (((1 / (k : ℝ) : ℝ)) : ℂ) * (((k : ℝ) ^ (-t) : ℝ) : ℂ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have : ((1 + t : ℝ) : ℂ) ≠ 0 := by
      have : (1 + t : ℝ) ≠ 0 := by positivity
      exact_mod_cast this
    rw [Nat.cast_zero, Complex.zero_cpow this]; simp
  · have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    have hkr : (0 : ℝ) < k := by exact_mod_cast hk
    rw [Complex.ofReal_cpow hkr.le, Complex.ofReal_natCast, Complex.ofReal_neg, Complex.cpow_neg,
      Complex.ofReal_add, Complex.ofReal_one, Complex.cpow_add _ _ hk0, Complex.cpow_one]
    push_cast
    field_simp

theorem bt4_summable_harm (t : ℝ) (ht : 0 < t) :
    Summable (fun k : ℕ => (((1 / (k : ℝ) : ℝ)) : ℂ) * (((k : ℝ) ^ (-t) : ℝ) : ℂ)) := by
  have h : Summable (fun k : ℕ => (k : ℝ) ^ (-(1 + t))) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have h2 : ∀ k : ℕ, (((1 / (k : ℝ) : ℝ)) : ℂ) * (((k : ℝ) ^ (-t) : ℝ) : ℂ)
      = (((k : ℝ) ^ (-(1 + t)) : ℝ) : ℂ) := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have : -(1 + t) ≠ 0 := by intro h; linarith
      have h0 : (0 : ℝ) ^ (-(1 + t)) = 0 := Real.zero_rpow this
      rw [Nat.cast_zero, h0]; simp
    · have hkr : (0 : ℝ) < k := by exact_mod_cast hk
      rw [← Complex.ofReal_mul, Real.rpow_neg hkr.le, Real.rpow_neg hkr.le,
        Real.rpow_add hkr, Real.rpow_one]
      congr 1
      field_simp
  simp_rw [h2]
  exact Complex.summable_ofReal.mpr h

theorem bt4_tsum_harm (t : ℝ) (ht : 0 < t) :
    ∑' k : ℕ, (((1 / (k : ℝ) : ℝ)) : ℂ) * (((k : ℝ) ^ (-t) : ℝ) : ℂ)
      = riemannZeta ((1 + t : ℝ) : ℂ) := by
  have hs : 1 < (((1 + t : ℝ) : ℂ)).re := by simpa using ht
  rw [zeta_eq_tsum_one_div_nat_cpow hs]
  exact tsum_congr fun k => (bt4_zeta_term t ht k).symm


open ArithmeticFunction in
/-- **B3/B4-principal.** Identification de la limite principale : si
`Σ_{k ≤ N, (k,M)=1} Λ(k)/k − log N → a'`, alors `a' = −(logDeriv entireL 1)(1)`, où
`entireL 1 = LFunctionTrivChar₁ M = (s−1)·L(s, 1_M)`. -/
theorem bt4_principal_identification (M : ℕ) [NeZero M] {a' : ℂ}
    (h : Tendsto (fun N : ℕ => bt4P M 1 N - ((Real.log N : ℝ) : ℂ)) atTop (𝓝 a')) :
    a' = -logDeriv (DirichletCharacter.LFunctionTrivChar₁ M) 1 := by
  set γ : ℝ := Real.eulerMascheroniConstant with hγ
  set c : ℕ → ℂ := fun k => (1 : DirichletCharacter ℂ M) (k : ZMod M) * (vonMangoldt k : ℂ) / (k : ℂ)
    - (((1 / (k : ℝ) : ℝ)) : ℂ) with hc
  have hharm : Tendsto (fun N : ℕ => ((harmonic N : ℝ) - Real.log N : ℝ)) atTop (𝓝 γ) :=
    Real.tendsto_harmonic_sub_log
  have hpart : Tendsto (fun N : ℕ => ∑ k ∈ Ioc 0 N, c k) atTop (𝓝 (a' - (γ : ℂ))) := by
    have h2 := h.sub ((Complex.continuous_ofReal.tendsto γ).comp hharm)
    refine h2.congr fun N => ?_
    simp only [Function.comp, hc]
    rw [Finset.sum_sub_distrib]
    have hh : ∑ k ∈ Ioc 0 N, (((1 / (k : ℝ) : ℝ)) : ℂ) = ((harmonic N : ℝ) : ℂ) := by
      have e : Ioc 0 N = Finset.Icc 1 N := by ext k; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
      rw [e, harmonic_eq_sum_Icc]
      push_cast
      simp
    rw [hh]
    simp only [bt4P]
    push_cast
    ring
  have hsum : ∀ t : ℝ, 0 < t → Summable (fun k : ℕ => c k * (((k : ℝ) ^ (-t) : ℝ) : ℂ)) := by
    intro t ht
    have := (bt4_summable_twist (1 : DirichletCharacter ℂ M) t ht).sub (bt4_summable_harm t ht)
    refine this.congr fun k => ?_
    simp only [hc]; ring
  have hlim := bt4_abel c (a' - (γ : ℂ)) hpart hsum
  set E := DirichletCharacter.LFunctionTrivChar₁ M with hE
  have hdiff : Differentiable ℂ E := DirichletCharacter.differentiable_LFunctionTrivChar₁ M
  have hne : E 1 ≠ 0 := DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero M
  have hcl : ContinuousAt (logDeriv E) 1 := by
    have h1 : ContinuousAt (deriv E) 1 := (hdiff.analyticAt 1).deriv.continuousAt
    have h2 : ContinuousAt E 1 := hdiff.continuous.continuousAt
    have : logDeriv E = fun z => deriv E z / E z := by
      funext z; exact logDeriv_apply _ _
    rw [this]
    exact h1.div h2 hne
  have hg : Tendsto (fun t : ℝ => -logDeriv E ((1 + t : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 (-logDeriv E 1)) := by
    have hc1 : Tendsto (fun t : ℝ => ((1 + t : ℝ) : ℂ)) (𝓝 0) (𝓝 1) := by
      have hcc : Continuous (fun t : ℝ => ((1 + t : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp (continuous_const.add continuous_id)
      have := hcc.tendsto (0 : ℝ)
      simpa using this
    have := (hcl.tendsto.comp hc1).neg
    exact this.mono_left nhdsWithin_le_nhds
  -- ζ(1+t) − 1/t → γ
  have hz : Tendsto (fun t : ℝ => riemannZeta ((1 + t : ℝ) : ℂ) - 1 / (t : ℂ)) (𝓝[>] 0) (𝓝 (γ : ℂ)) := by
    have hmap : Tendsto (fun t : ℝ => ((1 + t : ℝ) : ℂ)) (𝓝[>] 0) (𝓝[≠] 1) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hcc : Continuous (fun t : ℝ => ((1 + t : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.comp (continuous_const.add continuous_id)
        have := (hcc.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        simpa using this
      · filter_upwards [self_mem_nhdsWithin] with t ht
        intro h1
        have : t = 0 := by
          have := congrArg Complex.re h1
          simpa using this
        exact (ne_of_gt ht) this
    have := tendsto_riemannZeta_sub_one_div.comp hmap
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [Function.comp]
  have hlim2 : Tendsto (fun t : ℝ => ∑' k : ℕ, c k * (((k : ℝ) ^ (-t) : ℝ) : ℂ) +
      (riemannZeta ((1 + t : ℝ) : ℂ) - 1 / (t : ℂ))) (𝓝[>] 0) (𝓝 (-logDeriv E 1)) := by
    refine hg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : (0 : ℝ) < t := ht
    have e1 : ∑' k : ℕ, c k * (((k : ℝ) ^ (-t) : ℝ) : ℂ)
        = -logDeriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ M)) ((1 + t : ℝ) : ℂ)
          - riemannZeta ((1 + t : ℝ) : ℂ) := by
      rw [← bt4_tsum_twist (1 : DirichletCharacter ℂ M) t ht0, ← bt4_tsum_harm t ht0,
        ← Summable.tsum_sub (bt4_summable_twist _ t ht0) (bt4_summable_harm t ht0)]
      refine tsum_congr fun k => ?_
      simp only [hc]; ring
    rw [e1, bt4_trivchar_logDeriv M t ht0]
    ring
  have hlim3 := hlim.add hz
  have := tendsto_nhds_unique hlim3 hlim2
  have h4 : a' - (γ : ℂ) + (γ : ℂ) = a' := by ring
  rw [h4] at this
  exact this

end PartB

section PartC
variable (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M]

theorem bt4P_one (N : ℕ) :
    bt4P M 1 N = (((∑ k ∈ Ioc 0 N, Lam k / (k : ℝ))
      - ∑ k ∈ (Ioc 0 N).filter (fun k => ¬ Nat.Coprime k M), Lam k / (k : ℝ) : ℝ) : ℂ) := by
  have e : ∑ k ∈ Ioc 0 N, Lam k / (k : ℝ)
      = ∑ k ∈ (Ioc 0 N).filter (fun k => Nat.Coprime k M), Lam k / (k : ℝ)
        + ∑ k ∈ (Ioc 0 N).filter (fun k => ¬ Nat.Coprime k M), Lam k / (k : ℝ) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [e, add_sub_cancel_right]
  simp only [bt4P]
  push_cast
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases h : Nat.Coprime n M
  · have hu : IsUnit (n : ZMod M) := (ZMod.isUnit_iff_coprime n M).mpr h
    rw [if_pos h, MulChar.one_apply hu]; ring
  · have hu : ¬ IsUnit (n : ZMod M) := fun hh => h ((ZMod.isUnit_iff_coprime n M).mp hh)
    rw [if_neg h, MulChar.map_nonunit _ hu]; simp

theorem bt4_entireL_one : @entireL M _ 1 = DirichletCharacter.LFunctionTrivChar₁ M := by
  unfold entireL; rw [if_pos rfl]

theorem bt4_entireL_ne {ξ : DirichletCharacter ℂ M} (h : ξ ≠ 1) :
    @entireL M _ ξ = ξ.LFunction := by
  unfold entireL; rw [if_neg h]

/-- **B4.** Sous (ha), (hb), (hb'), (hc) — avec `d ≠ 2` premier avec `M` —, la limite `ℓ` est nulle :
`primeError d M x → 0`.  Les limites d'entrée sont identifiées (Abel + Mathlib) comme
`−L̃'/L̃(1, ·)` ; `logDerivMean` est exactement la combinaison correspondante, moins `1/φ(M)`. -/
theorem bt4_limit_eq_zero (hd2 : d ≠ 2) (hcop : M.Coprime d) {a : ℝ}
    {bP bQ : DirichletCharacter ℂ M → ℂ} (h : BT4Inputs d M a bP bQ) :
    bt4Limit d M a bP bQ = 0 := by
  obtain ⟨ha, hb, hb', hc⟩ := h
  have hφ : ((Nat.totient M : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))).ne'
  -- identifications
  have hP : ∀ ξ : DirichletCharacter ℂ M, ξ ≠ 1 →
      bP ξ = -logDeriv (@entireL M _ ξ) 1 := by
    intro ξ hξ
    rw [bt4_entireL_ne M hξ]
    exact bt4_nonprincipal_identification hξ (hb ξ hξ)
  have hQ : ∀ ξ : DirichletCharacter ℂ M, bQ ξ = -logDeriv (entireL (quadTwist ξ d)) 1 := by
    intro ξ
    have hne := own_quadTwist_ne_one ξ d hd2 hcop
    rw [bt4_entireL_ne _ hne]
    exact bt4_nonprincipal_identification hne (hb' ξ)
  have h1 : Tendsto (fun N : ℕ => bt4P M 1 N - ((Real.log N : ℝ) : ℂ)) atTop
      (𝓝 (((a - ∑' k, bt4nc M k : ℝ)) : ℂ)) := by
    have ha' : Tendsto (fun N : ℕ => ∑ k ∈ Ioc 0 N, Lam k / (k : ℝ) - Real.log N) atTop (𝓝 a) := by
      have := ha.comp tendsto_natCast_atTop_atTop
      refine this.congr fun N => ?_
      have hIcc : Icc 1 N = Ioc 0 N := by ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
      simp only [Function.comp, Nat.floor_natCast, hIcc]
    have h2 := ha'.sub (bt4nc_tendsto M)
    have h3 := (Complex.continuous_ofReal.tendsto _).comp h2
    refine h3.congr fun N => ?_
    simp only [Function.comp]
    rw [bt4P_one]
    push_cast
    ring
  have hprin : (((a - ∑' k, bt4nc M k : ℝ)) : ℂ) = -logDeriv (@entireL M _ 1) 1 := by
    rw [bt4_entireL_one]
    exact bt4_principal_identification M h1
  have hexpr : ((Nat.totient M : ℕ) : ℂ)⁻¹ *
      ((a : ℂ) - ((∑' k, bt4nc M k : ℝ) : ℂ)
        + ∑ ξ ∈ (univ : Finset (DirichletCharacter ℂ M)).erase 1, bP ξ
        - ∑ ξ : DirichletCharacter ℂ M, bQ ξ)
      = logDerivMean d M 1 + (((1 / (Nat.totient M : ℝ) : ℝ)) : ℂ) := by
    have hS : ∑ ξ ∈ (univ : Finset (DirichletCharacter ℂ M)).erase 1, bP ξ
        = -∑ ξ ∈ (univ : Finset (DirichletCharacter ℂ M)).erase 1, logDeriv (@entireL M _ ξ) 1 := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun ξ hξ => hP ξ (Finset.ne_of_mem_erase hξ)
    have hT : ∑ ξ : DirichletCharacter ℂ M, bQ ξ
        = -∑ ξ : DirichletCharacter ℂ M, logDeriv (entireL (quadTwist ξ d)) 1 := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun ξ _ => hQ ξ
    have hsplit : ∑ ξ : DirichletCharacter ℂ M, logDeriv (@entireL M _ ξ) 1
        = logDeriv (@entireL M _ 1) 1
          + ∑ ξ ∈ (univ : Finset (DirichletCharacter ℂ M)).erase 1, logDeriv (@entireL M _ ξ) 1 :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ (1 : DirichletCharacter ℂ M))).symm
    have hcast : ((a : ℂ) - ((∑' k, bt4nc M k : ℝ) : ℂ)) = (((a - ∑' k, bt4nc M k : ℝ)) : ℂ) := by
      push_cast; ring
    rw [hcast, hprin, hS, hT]
    unfold logDerivMean
    rw [Finset.sum_sub_distrib, hsplit]
    have : (((1 / (Nat.totient M : ℝ) : ℝ)) : ℂ) = ((Nat.totient M : ℕ) : ℂ)⁻¹ := by
      push_cast; simp
    rw [this]
    field_simp
    ring
  unfold bt4Limit
  rw [hexpr, Complex.add_re, Complex.ofReal_re]
  ring


/-- **B4-bis.** Sous les mêmes hypothèses, `primeError d M x → 0`. -/
theorem bt4_primeError_tendsto_zero (hd2 : d ≠ 2) (hcop : M.Coprime d) {a : ℝ}
    {bP bQ : DirichletCharacter ℂ M → ℂ} (h : BT4Inputs d M a bP bQ) :
    Tendsto (fun x : ℝ => primeError d M x) atTop (𝓝 0) := by
  have := bt4_primeError_tendsto_of_bundle d M h
  rwa [bt4_limit_eq_zero d M hd2 hcop h] at this

/-- **B4-ter.** Au premier de raccord de rang `n+1` : `primeError d M (p_{n+1}) → 0`. -/
theorem bt4_junction_tendsto_zero (hd2 : d ≠ 2) (hcop : M.Coprime d) {a : ℝ}
    {bP bQ : DirichletCharacter ℂ M → ℂ} (h : BT4Inputs d M a bP bQ) :
    Tendsto (fun n : ℕ => primeError d M ((RHV3Lean.fnPrimeAtRank (n + 1) : ℕ) : ℝ)) atTop (𝓝 0) :=
  (bt4_primeError_tendsto_zero d M hd2 hcop h).comp bt4_junction_prime_tendsto

/-- **B4-quater.** Pour tout `ε > 0`, il existe `n₀` tel que tout porteur OFF `K` de rang `K.n ≥ n₀`
vérifie `|primeError d M (p_{K.n+1})| < ε`. -/
theorem bt4_offCarrier_primeError_small (hd2 : d ≠ 2) (hcop : M.Coprime d) {a : ℝ}
    {bP bQ : DirichletCharacter ℂ M → ℂ} (h : BT4Inputs d M a bP bQ) (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ K : RHV6Fresh.OffCarrier, n₀ ≤ K.n →
      |primeError d M ((RHV3Lean.fnPrimeAtRank (K.n + 1) : ℕ) : ℝ)| < ε := by
  obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.mp (bt4_junction_tendsto_zero d M hd2 hcop h) ε hε
  refine ⟨n₀, fun K hK => ?_⟩
  have := hn₀ K.n hK
  rwa [Real.dist_eq, sub_zero] at this

end PartC


theorem bt4_parameters_d_ne_two (P : Parameters) : P.d ≠ 2 := by
  have hN : 18480 ∣ P.N₀ := P.dvd_N₀
  have hN0 : 0 < P.N₀ := Nat.pos_of_ne_zero (NeZero.ne P.N₀)
  have hN1 : 18480 ≤ P.N₀ := Nat.le_of_dvd hN0 hN
  intro h
  have h6 : P.N₀ ∣ 6 := by have := P.d_congr.1; rw [h] at this; simpa using this
  have := Nat.le_of_dvd (by norm_num) h6
  omega

theorem bt4_parameters_coprime (P : Parameters) : P.N₀.Coprime P.d := by
  have hd2 := bt4_parameters_d_ne_two P
  refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd P.d_prime).2 ?_)
  intro hdN
  have h1 : P.d ∣ 2 * (P.d + 1) := hdN.trans P.d_congr.1
  have h2 : P.d ∣ 2 := by
    have e : 2 * (P.d + 1) = 2 * P.d + 2 := by ring
    rw [e] at h1
    exact (Nat.dvd_add_right (dvd_mul_left P.d 2)).mp h1
  have := (Nat.prime_dvd_prime_iff_eq P.d_prime Nat.prime_two).mp h2
  exact hd2 this

/-- **Énoncé final (conditionnel aux trois entrées analytiques).** Pour les paramètres de classe `InClass`,
sous (ha), (hb), (hb'), (hc) à `M = N₀`, `primeError P.d P.N₀ (p_{n+1}) → 0` quand `n → ∞`. -/
theorem bt4_class_junction_tendsto_zero (q : ℕ) [NeZero q] (dd : Nat.Primes) (hd : InClass q dd)
    {a : ℝ} {bP bQ : DirichletCharacter ℂ (classParameters q dd hd).N₀ → ℂ}
    (h : BT4Inputs (classParameters q dd hd).d (classParameters q dd hd).N₀ a bP bQ) :
    Tendsto (fun n : ℕ => primeError (classParameters q dd hd).d (classParameters q dd hd).N₀
        ((RHV3Lean.fnPrimeAtRank (n + 1) : ℕ) : ℝ)) atTop (𝓝 0) :=
  bt4_junction_tendsto_zero _ _ (bt4_parameters_d_ne_two _) (bt4_parameters_coprime _) h

end RHClosure

assert_avoids RHClosure.bt4_primeError_tendsto_of_inputs : star_inequality exists_data eventually_primeError_le_rpow New.grh riemannHypothesis
assert_avoids RHClosure.bt4_primeError_tendsto_at_junction : star_inequality exists_data eventually_primeError_le_rpow New.grh riemannHypothesis
assert_avoids RHClosure.bt4_offCarrier_close_to_limit : star_inequality exists_data eventually_primeError_le_rpow New.grh riemannHypothesis
assert_avoids RHClosure.bt4_class_junction_tendsto : star_inequality exists_data eventually_primeError_le_rpow New.grh riemannHypothesis
assert_avoids RHClosure.bt4_abel : star_inequality exists_data eventually_primeError_le_rpow New.grh riemannHypothesis
assert_avoids RHClosure.bt4_nonprincipal_identification : star_inequality exists_data eventually_primeError_le_rpow New.grh riemannHypothesis
assert_avoids RHClosure.bt4_principal_identification : star_inequality exists_data eventually_primeError_le_rpow New.grh riemannHypothesis
assert_avoids RHClosure.bt4_limit_eq_zero : star_inequality exists_data eventually_primeError_le_rpow New.grh riemannHypothesis
assert_avoids RHClosure.bt4_primeError_tendsto_zero : star_inequality exists_data eventually_primeError_le_rpow New.grh riemannHypothesis
assert_avoids RHClosure.bt4_junction_tendsto_zero : star_inequality exists_data eventually_primeError_le_rpow New.grh riemannHypothesis
assert_avoids RHClosure.bt4_offCarrier_primeError_small : star_inequality exists_data eventually_primeError_le_rpow New.grh riemannHypothesis
assert_avoids RHClosure.bt4_class_junction_tendsto_zero : star_inequality exists_data eventually_primeError_le_rpow New.grh riemannHypothesis

#print axioms RHClosure.bt4_primeError_tendsto_of_inputs
#print axioms RHClosure.bt4_primeError_tendsto_at_junction
#print axioms RHClosure.bt4_offCarrier_close_to_limit
#print axioms RHClosure.bt4_class_junction_tendsto
#print axioms RHClosure.bt4_abel
#print axioms RHClosure.bt4_nonprincipal_identification
#print axioms RHClosure.bt4_principal_identification
#print axioms RHClosure.bt4_limit_eq_zero
#print axioms RHClosure.bt4_primeError_tendsto_zero
#print axioms RHClosure.bt4_junction_tendsto_zero
#print axioms RHClosure.bt4_offCarrier_primeError_small
#print axioms RHClosure.bt4_class_junction_tendsto_zero

audit_external RHClosure.bt4_primeError_tendsto_of_inputs
audit_external RHClosure.bt4_primeError_tendsto_at_junction
audit_external RHClosure.bt4_offCarrier_close_to_limit
audit_external RHClosure.bt4_class_junction_tendsto
audit_external RHClosure.bt4_abel
audit_external RHClosure.bt4_nonprincipal_identification
audit_external RHClosure.bt4_principal_identification
audit_external RHClosure.bt4_limit_eq_zero
audit_external RHClosure.bt4_primeError_tendsto_zero
audit_external RHClosure.bt4_junction_tendsto_zero
audit_external RHClosure.bt4_offCarrier_primeError_small
audit_external RHClosure.bt4_class_junction_tendsto_zero
