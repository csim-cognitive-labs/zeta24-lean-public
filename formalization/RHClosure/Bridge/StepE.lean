import Bridge.StepD

/-!
# E483 : la somme et le plafond d'Alpöge et Claude ramenés à nos rencontres

Leur plafond `primeError ≤ x^{8ε−1/2}` vaut pour tout `x` assez grand : il vaut donc à toute rencontre
`M_n = p_{n+1}` de rang assez grand. Le plafond (`eventually_primeError_le_rpow`) et le critère de Landau
(`entireL_ne_zero_of_primeError_le`) sont **leurs** théorèmes (paquet externe `GRH`, Apache 2.0). Notre part : la
forme de la somme (noyau `x/ν − 1`), la spécialisation aux rencontres, le porteur OFF et la localisation après son
premier partagé. Ni `New.grh` ni `riemannHypothesis` ne sont appelés.
-/

open DirichletCharacter Real Finset Filter Data Parameters ZMod Module RHV3Lean

namespace RHClosure

/-- La classe de premiers `d ≡ N₀/2 − 1 (mod N₀)`, `N₀ = 18480 q` (même texte que dans `ClassCeiling`). -/
def InClass (q : ℕ) [NeZero q] (d : Nat.Primes) : Prop :=
  d = (9240 * q - 1 : ZMod (18480 * q))

/-! ## E1 : la forme de la somme -/

/-- **E1.** Leur somme, multipliée par `x`, est une somme sur `ν ≤ x` de noyau `x/ν − 1` : le noyau de notre
`chebyshevSum`, avec leurs poids `λ(ν)`. -/
theorem classSum_eq (d : ℕ) [Fact d.Prime] (M : ℕ) {x : ℝ} (hx : 0 < x) :
    x * (lambdaSum d M 0 x - lambdaSum d M 1 x) =
      ∑ k ∈ Icc 1 ⌊x⌋₊, lambdaClass d M k * (x / k - 1) := by
  have key : ∀ k ∈ Icc 1 ⌊x⌋₊, lambdaClass d M k / (k : ℝ) * (k : ℝ) = lambdaClass d M k := fun k hk ↦ by
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hk).1; omega)
    field_simp
  have e : x * ((∑ k ∈ Icc 1 ⌊x⌋₊, lambdaClass d M k) / x) = ∑ k ∈ Icc 1 ⌊x⌋₊, lambdaClass d M k := by
    field_simp
  simp only [lambdaSum, pow_zero, pow_one, mul_one, div_one]
  rw [Finset.sum_congr rfl key, mul_sub, e, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-! ## E2, E3 : le plafond aux rencontres -/

/-- Les points de rencontre `M_n = p_{n+1}` tendent vers l'infini. -/
theorem meetings_tendsto : Tendsto (fun n : ℕ ↦ ((fnPrimeAtRank (n + 1) : ℕ) : ℝ)) atTop atTop := by
  have h : StrictMono (fun n : ℕ ↦ fnPrimeAtRank (n + 1)) := fun a b hab ↦ by
    unfold fnPrimeAtRank
    exact Nat.nth_strictMono Nat.infinite_setOf_prime (by omega)
  exact tendsto_natCast_atTop_atTop.comp h.tendsto_atTop

/-- **E2, plafond aux rencontres (leur théorème, spécialisé).** Pour chaque premier `d` de la classe, à toute
rencontre de rang assez grand, la somme est sous `M_n^{8ε − 1/2}`. -/
theorem classCeiling_at_meetings (q : ℕ) [NeZero q] {ε : ℝ} (hε : 0 < ε / 6 ∧ ε < 1 / 100)
    (d : Nat.Primes) (hd : InClass q d) :
    ∀ᶠ n : ℕ in atTop, primeError d (18480 * q) ((fnPrimeAtRank (n + 1) : ℕ) : ℝ) ≤
      ((fnPrimeAtRank (n + 1) : ℕ) : ℝ) ^ (8 * ε + 2⁻¹ - 1) :=
  meetings_tendsto.eventually (classCeiling q hε d hd).2

/-- **E3, plafond de la somme de noyau `M_n/ν − 1` aux rencontres.** -/
theorem classSum_ceiling_at_meetings (q : ℕ) [NeZero q] {ε : ℝ} (hε : 0 < ε / 6 ∧ ε < 1 / 100)
    (d : Nat.Primes) (hd : InClass q d) :
    ∀ᶠ n : ℕ in atTop,
      ∑ k ∈ Icc 1 ⌊((fnPrimeAtRank (n + 1) : ℕ) : ℝ)⌋₊,
          lambdaClass d (18480 * q) k * (((fnPrimeAtRank (n + 1) : ℕ) : ℝ) / k - 1) ≤
        ((fnPrimeAtRank (n + 1) : ℕ) : ℝ) *
            (Real.log ((fnPrimeAtRank (n + 1) : ℕ) : ℝ) / (Nat.totient (18480 * q) : ℝ) +
              (logDerivMean d (18480 * q) 1).re) +
          ((fnPrimeAtRank (n + 1) : ℕ) : ℝ) ^ (8 * ε + 2⁻¹) := by
  filter_upwards [classCeiling_at_meetings q hε d hd, meetings_tendsto.eventually_gt_atTop 0] with n hn hx
  have e := classSum_eq (d : ℕ) (18480 * q) hx
  have h2 : ∀ y a : ℝ, 0 < y → y * (y ^ a / y) = y ^ a := fun y a hy ↦ by field_simp
  rw [← e]
  simp only [primeError] at hn
  rw [Real.rpow_sub_one hx.ne'] at hn
  have h3 := mul_le_mul_of_nonneg_left hn hx.le
  rw [h2 _ _ hx] at h3
  linarith

/-! ## E4 : le dépassement de la somme entière, après le premier partagé du porteur -/

/-- Un zéro de `ζ` à droite de `8ε + 1/2` donne un premier `d` de la classe dont la somme dépasse `x^{8ε−1/2}` en
des `x` arbitrairement grands, au-delà de toute borne `B`. -/
theorem excess_of_zero {ε : ℝ} (hε : 0 < ε / 6 ∧ ε < 1 / 100) {ρ : ℂ} (hζ : riemannZeta ρ = 0)
    (h1 : ρ ≠ 1) (hρ : 8 * ε + 2⁻¹ < ρ.re) (B : ℝ) :
    ∃ d : Nat.Primes, InClass 1 d ∧
      ∀ A : ℝ, ∃ x : ℝ, A ≤ x ∧ B ≤ x ∧ x ^ (8 * ε + 2⁻¹ - 1) < primeError d (18480 * 1) x := by
  have hβ : (1 / 2 : ℝ) < 8 * ε + 2⁻¹ := by
    have := hε.1
    rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
    linarith
  have hnot := not_classCeiling_of_zero 1 hβ _ ρ hρ (entireL_zero_of_zeta_zero hζ h1)
  by_contra hcon
  apply hnot
  intro d hd
  refine ⟨(classCeiling 1 hε d hd).1, ?_⟩
  by_contra hev
  refine hcon ⟨d, hd, fun A ↦ ?_⟩
  obtain ⟨x, hx, hxs⟩ := ((Filter.not_eventually.mp hev).and_eventually
    (eventually_ge_atTop (max A B))).exists
  exact ⟨x, le_trans (le_max_left _ _) hxs, le_trans (le_max_right _ _) hxs, not_le.mp hx⟩

/-- **E4, dépassement après le premier partagé.** Un porteur OFF donne un premier `d` de la classe dont la somme
**entière** dépasse `x^{8ε−1/2}` en des `x` arbitrairement grands, tous au-delà de son premier partagé `M_n`. -/
theorem OffCarrier_excess_after_sharedPrime (C : RHV6Fresh.OffCarrier) :
    ∃ ε : ℝ, (0 < ε / 6 ∧ ε < 1 / 100) ∧ ∃ d : Nat.Primes, InClass 1 d ∧
      ∀ A : ℝ, ∃ x : ℝ, A ≤ x ∧ ((fnPrimeAtRank (C.n + 1) : ℕ) : ℝ) ≤ x ∧
        x ^ (8 * ε + 2⁻¹ - 1) < primeError d (18480 * 1) x := by
  obtain ⟨hζ, hre, hlt⟩ := OffCarrier_mirror_zero C
  generalize RHV6Fresh.zeroPoint (RHV6Fresh.mirrorMember C.zero) = ρ at hζ hre hlt
  have h1 : ρ ≠ 1 := fun h ↦ by rw [h] at hlt; simp at hlt
  have hε : 0 < (ρ.re - 1 / 2) / 51 / 6 ∧ (ρ.re - 1 / 2) / 51 < 1 / 100 := ⟨by linarith, by linarith⟩
  have hρ : 8 * ((ρ.re - 1 / 2) / 51) + 2⁻¹ < ρ.re := by
    rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
    linarith
  exact ⟨(ρ.re - 1 / 2) / 51, hε, excess_of_zero hε hζ h1 hρ _⟩

/-! ## E5 : la collision locale -/

/-- **E5, collision après le premier partagé.** Pour tout porteur OFF, il existerait un `x` au-delà de son premier
partagé où la même somme est à la fois sous le plafond et au-dessus. -/
theorem OffCarrier_ceiling_and_excess_collide (C : RHV6Fresh.OffCarrier) :
    ∃ (ε : ℝ) (d : Nat.Primes) (x : ℝ), ((fnPrimeAtRank (C.n + 1) : ℕ) : ℝ) ≤ x ∧
      primeError d (18480 * 1) x ≤ x ^ (8 * ε + 2⁻¹ - 1) ∧
      x ^ (8 * ε + 2⁻¹ - 1) < primeError d (18480 * 1) x := by
  obtain ⟨ε, hε, d, hd, hex⟩ := OffCarrier_excess_after_sharedPrime C
  obtain ⟨A, hA⟩ := eventually_atTop.mp (classCeiling 1 hε d hd).2
  obtain ⟨x, hAx, hM, hx⟩ := hex A
  exact ⟨ε, d, x, hM, hA x hAx, hx⟩

/-- Aucun porteur OFF : la collision est impossible. -/
theorem no_off_carrier_by_collision_after_sharedPrime : ∀ _ : RHV6Fresh.OffCarrier, False := by
  intro C
  obtain ⟨ε, d, x, _, hle, hlt⟩ := OffCarrier_ceiling_and_excess_collide C
  exact absurd hle (not_le.mpr hlt)

end RHClosure

assert_avoids RHClosure.classSum_eq : New.grh riemannHypothesis RiemannHypothesis
assert_avoids RHClosure.classCeiling_at_meetings : New.grh riemannHypothesis RiemannHypothesis
assert_avoids RHClosure.classSum_ceiling_at_meetings : New.grh riemannHypothesis RiemannHypothesis
assert_avoids RHClosure.OffCarrier_excess_after_sharedPrime : New.grh riemannHypothesis RiemannHypothesis
assert_avoids RHClosure.no_off_carrier_by_collision_after_sharedPrime : New.grh riemannHypothesis RiemannHypothesis

#print axioms RHClosure.classSum_eq
#print axioms RHClosure.classCeiling_at_meetings
#print axioms RHClosure.classSum_ceiling_at_meetings
#print axioms RHClosure.OffCarrier_excess_after_sharedPrime
#print axioms RHClosure.OffCarrier_ceiling_and_excess_collide
#print axioms RHClosure.no_off_carrier_by_collision_after_sharedPrime
