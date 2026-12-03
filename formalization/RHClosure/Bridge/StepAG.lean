import Bridge.StepAF

/-!
# E498 (AG) : la forme exacte de la somme au raccord sortant ; le dépassement porté par (valeur, pente sortante)

Pré-enregistrement : `RHV6Fresh/PREENREGISTREMENT_E498_ETAPE_4_AU_RACCORD_SORTANT_20261203.md`.
La somme `lambdaSum`, le reste exact `primeError` et le critère de Landau sont de Levent Alpöge avec Claude
(paquet externe GRH, Apache 2.0). AG1 à AG3 ne dépendent que des définitions externes dépliées (aucun théorème
externe) ; ils ne contiennent aucun zéro. AG4 dépend du critère de Landau externe (`not_classCeiling_of_zero`) :
il localise le dépassement au-delà de toute échelle, ce n'est pas l'étape 4 sans leur code. Ni `New.grh`, ni
`riemannHypothesis`, ni `eventually_primeError_le_rpow` ne sont appelés ; AG4 n'utilise ni
`no_off_carrier_by_own_assembly` ni `riemannHypothesis_by_own_assembly`.
-/

open DirichletCharacter Real Finset Filter Data Parameters ZMod Module RHV3Lean

namespace RHClosure

/-- **AG1.** Si aucun poids de la classe ne tombe sur un entier de `]p, x]`, alors le reste en `x` s'écrit exactement
par la valeur en `p`, la pente sortante `lambdaSum 1 p` et le terme logarithmique. -/
theorem primeError_exact_from_junction (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] {p x : ℝ}
    (hp : 0 < p) (hpx : p ≤ x)
    (hvan : ∀ ν : ℕ, p < ν → (ν : ℝ) ≤ x → lambdaClass d M ν = 0) :
    primeError d M x = primeError d M p + (1 - p / x) * lambdaSum d M 1 p -
      Real.log (x / p) / (Nat.totient M : ℝ) := by
  have hx : 0 < x := lt_of_lt_of_le hp hpx
  have hsub : Icc 1 ⌊p⌋₊ ⊆ Icc 1 ⌊x⌋₊ := Finset.Icc_subset_Icc le_rfl (Nat.floor_le_floor hpx)
  have hzero : ∀ k ∈ Icc 1 ⌊x⌋₊, k ∉ Icc 1 ⌊p⌋₊ → lambdaClass d M k = 0 := by
    intro k hk hk'
    rw [Finset.mem_Icc] at hk hk'
    have h1 : p < k := by
      by_contra h
      push_neg at h
      exact hk' ⟨hk.1, Nat.le_floor h⟩
    have h2 : (k : ℝ) ≤ x := (Nat.le_floor_iff hx.le).1 hk.2
    exact hvan k h1 h2
  have hA : ∀ r : ℕ, ∑ k ∈ Icc 1 ⌊x⌋₊, lambdaClass d M k / (k : ℝ) * (k : ℝ) ^ r =
      ∑ k ∈ Icc 1 ⌊p⌋₊, lambdaClass d M k / (k : ℝ) * (k : ℝ) ^ r := fun r ↦
    (Finset.sum_subset hsub (fun k hk hk' ↦ by simp [hzero k hk hk'])).symm
  have hpp : p * p⁻¹ = 1 := mul_inv_cancel₀ hp.ne'
  have key : ∀ A0 A1 Lx Lp κ φ : ℝ,
      A0 / x ^ (0 : ℕ) - A1 / x ^ (1 : ℕ) - Lx / φ - κ =
        (A0 / p ^ (0 : ℕ) - A1 / p ^ (1 : ℕ) - Lp / φ - κ) + (1 - p / x) * (A1 / p ^ (1 : ℕ)) -
          (Lx - Lp) / φ := by
    intro A0 A1 Lx Lp κ φ
    simp only [pow_zero, pow_one, div_one]
    first
      | linear_combination (A1 * x⁻¹) * hpp
      | (field_simp; ring)
      | field_simp
  unfold primeError lambdaSum
  rw [hA 0, hA 1, Real.log_div hx.ne' hp.ne']
  exact key _ _ _ _ _ _

/-- **AG2.** Même situation : borne supérieure de `primeError` en `x` par la valeur en `p` et la pente sortante
`lambdaSum 1 p − 1/φ(M)`. -/
theorem primeError_le_junction_value_and_slope (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] {p x : ℝ}
    (hp : 0 < p) (hpx : p ≤ x)
    (hvan : ∀ ν : ℕ, p < ν → (ν : ℝ) ≤ x → lambdaClass d M ν = 0) :
    primeError d M x ≤ primeError d M p +
      (1 - p / x) * (lambdaSum d M 1 p - 1 / (Nat.totient M : ℝ)) := by
  have hx : 0 < x := lt_of_lt_of_le hp hpx
  have hφ : (0 : ℝ) < (Nat.totient M : ℝ) := by
    exact_mod_cast Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne M))
  have e1 := primeError_exact_from_junction d M hp hpx hvan
  have hl : 1 - p / x ≤ Real.log (x / p) := by
    have := Real.one_sub_inv_le_log_of_pos (div_pos hx hp)
    rwa [inv_div] at this
  have hl' : (1 - p / x) / (Nat.totient M : ℝ) ≤ Real.log (x / p) / (Nat.totient M : ℝ) := by
    gcongr
  have e2 : (1 - p / x) * (lambdaSum d M 1 p - 1 / (Nat.totient M : ℝ)) =
      (1 - p / x) * lambdaSum d M 1 p - (1 - p / x) / (Nat.totient M : ℝ) := by ring
  rw [e2, e1]
  linarith

/-- **AG3.** Tout dépassement `B < primeError d M x` à une échelle `x` de la cellule est porté par la valeur en `p`
et la pente sortante. -/
theorem excess_carried_by_junction (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] {p x : ℝ}
    (hp : 0 < p) (hpx : p ≤ x)
    (hvan : ∀ ν : ℕ, p < ν → (ν : ℝ) ≤ x → lambdaClass d M ν = 0) {B : ℝ}
    (hB : B < primeError d M x) :
    B < primeError d M p + (1 - p / x) * (lambdaSum d M 1 p - 1 / (Nat.totient M : ℝ)) :=
  lt_of_lt_of_le hB (primeError_le_junction_value_and_slope d M hp hpx hvan)

/-- Premier conjunct de `ClassCeiling` pour tout premier de la classe (aucun plafond n'intervient ; même preuve que
dans `classCeiling_by_own_assembly`). -/
theorem class_prime_shape (q : ℕ) [NeZero q] (d : Nat.Primes)
    (h : d = (9240 * q - 1 : ZMod (18480 * q))) : d.1 % 8 = 7 ∧ (18480 * q).Coprime d := by
  let P := mk _ d ⟨q, rfl⟩ d.2 (by
    simp [← natCast_eq_zero_iff, h]; norm_cast; simp [↓natCast_eq_zero_iff, ← mul_assoc,
      mul_dvd_mul_iff_right])
  exact ⟨P.instHeegD.2, (P.coprime_N₁_d 0).coprime_mul_right⟩

/-- **AG4.** Un porteur OFF force le dépassement au-delà de toute échelle : il existe `θ < 0` et un premier `d` de la
classe (`q = 1`) tels que, pour tous `C > 0` et `X`, il existe `x ≥ X` avec `C·x^θ < primeError d 18480 x`.
Dépend du critère de Landau externe (`not_classCeiling_of_zero`). Aucun plafond n'est utilisé. -/
theorem offCarrier_forces_excess_beyond_junction (K : RHV6Fresh.OffCarrier) :
    ∃ θ : ℝ, θ < 0 ∧ ∃ d : Nat.Primes, d = (9240 * 1 - 1 : ZMod (18480 * 1)) ∧
      ∀ C : ℝ, 0 < C → ∀ X : ℝ, ∃ x : ℝ, X ≤ x ∧ C * x ^ θ < primeError d (18480 * 1) x := by
  obtain ⟨hζ, hre, hlt⟩ := OffCarrier_mirror_zero K
  set ρ := RHV6Fresh.zeroPoint (RHV6Fresh.mirrorMember K.zero) with hρdef
  obtain ⟨β, β', hβ'half, hββ', hρβ⟩ : ∃ β β' : ℝ, 1 / 2 < β' ∧ β' < β ∧ β < ρ.re :=
    ⟨1 / 2 + (ρ.re - 1 / 2) / 2, 1 / 2 + (ρ.re - 1 / 2) / 4, by linarith, by linarith, by linarith⟩
  have hβ : (1 / 2 : ℝ) < β := lt_trans hβ'half hββ'
  have h1 : ρ ≠ 1 := fun h ↦ by rw [h] at hlt; simp at hlt
  have hnot := not_classCeiling_of_zero 1 hβ _ ρ hρβ (entireL_zero_of_zeta_zero hζ h1)
  have hex : ∃ d : Nat.Primes, d = (9240 * 1 - 1 : ZMod (18480 * 1)) ∧
      ¬ ∀ᶠ x in atTop, primeError d (18480 * 1) x ≤ x ^ (β - 1) := by
    by_contra hno
    apply hnot
    intro d hd
    refine ⟨class_prime_shape 1 d hd, ?_⟩
    by_contra hev
    exact hno ⟨d, hd, hev⟩
  obtain ⟨d, hd, hnev⟩ := hex
  have hfreq : ∃ᶠ x in atTop, x ^ (β - 1) < primeError d (18480 * 1) x := by
    have := Filter.not_eventually.1 hnev
    exact this.mono (fun x hx ↦ not_le.1 hx)
  refine ⟨β' - 1, by linarith, d, hd, ?_⟩
  intro C hC X
  have hev : ∀ᶠ x : ℝ in atTop, X ≤ x ∧ 1 ≤ x ∧ C ≤ x ^ (β - β') := by
    filter_upwards [eventually_ge_atTop X, eventually_ge_atTop (1 : ℝ),
      (tendsto_rpow_atTop (sub_pos.2 hββ')).eventually_ge_atTop C] with x ha hb hc
    exact ⟨ha, hb, hc⟩
  obtain ⟨x, hxf, ha, hb, hc⟩ := (hfreq.and_eventually hev).exists
  refine ⟨x, ha, ?_⟩
  have hx0 : 0 < x := by linarith
  have hsplit : x ^ (β - 1) = x ^ (β - β') * x ^ (β' - 1) := by
    rw [← Real.rpow_add hx0]; congr 1; ring
  calc C * x ^ (β' - 1) ≤ x ^ (β - β') * x ^ (β' - 1) :=
        mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hx0.le _)
    _ = x ^ (β - 1) := hsplit.symm
    _ < _ := hxf

end RHClosure

assert_avoids RHClosure.primeError_exact_from_junction : New.grh riemannHypothesis eventually_primeError_le_rpow IsPolar.landau
assert_avoids RHClosure.primeError_le_junction_value_and_slope : New.grh riemannHypothesis eventually_primeError_le_rpow IsPolar.landau
assert_avoids RHClosure.excess_carried_by_junction : New.grh riemannHypothesis eventually_primeError_le_rpow IsPolar.landau
assert_avoids RHClosure.offCarrier_forces_excess_beyond_junction : New.grh riemannHypothesis eventually_primeError_le_rpow RHClosure.no_off_carrier_by_own_assembly RHClosure.riemannHypothesis_by_own_assembly

#print axioms RHClosure.primeError_exact_from_junction
#print axioms RHClosure.primeError_le_junction_value_and_slope
#print axioms RHClosure.excess_carried_by_junction
#print axioms RHClosure.offCarrier_forces_excess_beyond_junction
