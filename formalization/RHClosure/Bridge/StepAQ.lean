import Bridge.StepAM
import Bridge.StepAN

/-!
# E501 (AQ) : la contradiction à l'échelle où plafond et dépassement se rencontrent, lue au premier partagé

Pré-enregistrement : `RHV6Fresh/PREENREGISTREMENT_E501_LA_CONTRADICTION_A_L_ECHELLE_OU_LES_DEUX_INEGALITES_SE_RENCONTRENT_20261204.md`.
Les définitions `lambdaClass`, `lambdaSum`, `primeError`, `entireL`, `chiK`, le plafond (reste exact, fenêtre, (⋆),
structure polaire) et le choix du premier `d` sont de Levent Alpöge avec Claude (paquet externe GRH, Apache 2.0).
AQ4 et AQ5 en dépendent : ce n'est pas une fermeture indépendante. Le critère d'exclusion est celui d'E500 (`StepAM`).
-/

open DirichletCharacter Real Finset Filter Data Parameters ZMod Module RHV3Lean

namespace RHClosure

/-- **AQ1.** Poids exact d'un premier dans la somme filtrée. -/
theorem lambdaClass_prime_exact (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] {m : ℕ} (hm : m.Prime) :
    lambdaClass d M m = if (m : ZMod M) = 1 then Real.log m * (1 - chiK d m) else 0 := by
  have hv : (ArithmeticFunction.vonMangoldt m : ℝ) = Real.log m :=
    ArithmeticFunction.vonMangoldt_apply_prime hm
  unfold lambdaClass
  by_cases h : (m : ZMod M) = 1
  · rw [if_pos h]
    have h1 : @ArithmeticFunction.vonMangoldt.residueClass M 1 m = Real.log m := by
      first
        | simp [ArithmeticFunction.vonMangoldt.residueClass, h, hv]
        | (rw [ArithmeticFunction.vonMangoldt.residueClass,
            Set.indicator_of_mem (show m ∈ {n : ℕ | (n : ZMod M) = 1} from h)]
           exact hv)
    rw [h1]
  · rw [if_neg h]
    have h1 : @ArithmeticFunction.vonMangoldt.residueClass M 1 m = 0 := by
      first
        | simp [ArithmeticFunction.vonMangoldt.residueClass, h]
        | (rw [ArithmeticFunction.vonMangoldt.residueClass,
            Set.indicator_of_notMem (show m ∉ {n : ℕ | (n : ZMod M) = 1} from h)])
    rw [h1, zero_mul]

/-- **AQ1b.** Le poids d'un premier est non nul si et seulement si `m ≡ 1 mod M` et `chiK d m ≠ 1`. -/
theorem lambdaClass_prime_ne_zero_iff (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] {m : ℕ} (hm : m.Prime) :
    lambdaClass d M m ≠ 0 ↔ (m : ZMod M) = 1 ∧ chiK d m ≠ 1 := by
  rw [lambdaClass_prime_exact d M hm]
  have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hm.one_lt
  have hlog : Real.log (m : ℝ) ≠ 0 := (Real.log_pos hm1).ne'
  by_cases h : (m : ZMod M) = 1
  · rw [if_pos h]
    constructor
    · intro hne
      refine ⟨h, fun hc => hne ?_⟩
      rw [hc]
      simp
    · rintro ⟨_, hc⟩ hz
      rcases mul_eq_zero.1 hz with h0 | h0
      · exact hlog h0
      · apply hc
        have h2 : ((chiK d m : ℤ) : ℝ) = 1 := by linarith
        exact_mod_cast h2
  · rw [if_neg h]
    constructor
    · intro hne
      exact absurd rfl hne
    · rintro ⟨h', _⟩
      exact absurd h' h

/-- **AQ2.** Sans poids sur `]p, x]`, le plafond `B` en `x` équivaut à une borne sur la pente sortante lue en `p`. -/
theorem ceiling_iff_outgoing_slope_bound (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] {p x B : ℝ}
    (hp : 0 < p) (hpx : p ≤ x)
    (hvan : ∀ ν : ℕ, p < ν → (ν : ℝ) ≤ x → lambdaClass d M ν = 0) :
    primeError d M x ≤ B ↔
      (1 - p / x) * lambdaSum d M 1 p ≤
        B - primeError d M p + Real.log (x / p) / (Nat.totient M : ℝ) := by
  rw [primeError_exact_from_junction d M hp hpx hvan]
  constructor <;> intro h <;> linarith

/-- **AQ3.** Dépassement à exposant choisi, par le critère d'E500. -/
theorem offCarrier_excess_own_at_exponent (K : RHV6Fresh.OffCarrier) {β β' : ℝ}
    (h1 : 1 / 2 < β') (h2 : β' < β)
    (h3 : β < (RHV6Fresh.zeroPoint (RHV6Fresh.mirrorMember K.zero)).re) :
    ∃ d : Nat.Primes, d = (9240 * 1 - 1 : ZMod (18480 * 1)) ∧
      ∀ C : ℝ, 0 < C → ∀ X : ℝ, ∃ x : ℝ, X ≤ x ∧ C * x ^ (β' - 1) < primeError d (18480 * 1) x := by
  obtain ⟨hζ, hre, hlt⟩ := OffCarrier_mirror_zero K
  set ρ := RHV6Fresh.zeroPoint (RHV6Fresh.mirrorMember K.zero) with hρdef
  have hρβ : β < ρ.re := h3
  have hβ : (1 / 2 : ℝ) < β := lt_trans h1 h2
  have hβ1 : β < 1 := by linarith
  have hρ1 : ρ ≠ 1 := fun h ↦ by rw [h] at hlt; simp at hlt
  obtain ⟨d, hd, hz⟩ := own_twist_class 1 (|ρ.im|) hβ
  have hsh := class_prime_shape 1 d hd
  have hex : ¬ ∀ᶠ x in Filter.atTop, primeError d (18480 * 1) x ≤ x ^ (β - 1) := by
    intro hev
    exact own_no_zero_of_primeError_le (d : ℕ) (18480 * 1) hsh.1 hsh.2 hβ hβ1 hρβ hz hev _
      (entireL_zero_of_zeta_zero hζ hρ1)
  have hfreq : ∃ᶠ x in Filter.atTop, x ^ (β - 1) < primeError d (18480 * 1) x := by
    have := Filter.not_eventually.1 hex
    exact this.mono (fun x hx ↦ not_le.1 hx)
  refine ⟨d, ?_, ?_⟩
  · first
      | exact hd
      | simpa using hd
  intro C hC X
  have hev : ∀ᶠ x : ℝ in Filter.atTop, X ≤ x ∧ 1 ≤ x ∧ C ≤ x ^ (β - β') := by
    filter_upwards [Filter.eventually_ge_atTop X, Filter.eventually_ge_atTop (1 : ℝ),
      (tendsto_rpow_atTop (sub_pos.2 h2)).eventually_ge_atTop C] with x ha hb hc
    exact ⟨ha, hb, hc⟩
  obtain ⟨x, hxf, ha, hb, hc⟩ := (hfreq.and_eventually hev).exists
  refine ⟨x, ha, ?_⟩
  have hx0 : 0 < x := by linarith
  have hsplit : x ^ (β - 1) = x ^ (β - β') * x ^ (β' - 1) := by
    rw [← Real.rpow_add hx0]
    congr 1
    ring
  calc C * x ^ (β' - 1) ≤ x ^ (β - β') * x ^ (β' - 1) :=
        mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hx0.le _)
    _ = x ^ (β - 1) := hsplit.symm
    _ < _ := hxf

/-- Auxiliaire : le `ε` des exposants `8ε + 1/2` et `9ε + 1/2` strictement entre `1/2` et la partie réelle du miroir. -/
theorem aq_epsilon_data (K : RHV6Fresh.OffCarrier) :
    ∃ ε : ℝ, (0 < ε / 6 ∧ ε < 1 / 100) ∧ 1 / 2 < 8 * ε + 2⁻¹ ∧
      8 * ε + 2⁻¹ < 8 * ε + 2⁻¹ + ε ∧
      8 * ε + 2⁻¹ + ε < (RHV6Fresh.zeroPoint (RHV6Fresh.mirrorMember K.zero)).re := by
  obtain ⟨_, hre, hlt⟩ := OffCarrier_mirror_zero K
  have h2inv : (2⁻¹ : ℝ) = 1 / 2 := by norm_num
  set r := (RHV6Fresh.zeroPoint (RHV6Fresh.mirrorMember K.zero)).re with hr
  refine ⟨(r - 1 / 2) / 51, ⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> linarith

/-- **AQ4.** Aucun porteur OFF, par le plafond (notre assemblage, maillons externes) et le dépassement d'E500. -/
theorem no_off_carrier_by_own_criterion : ∀ _ : RHV6Fresh.OffCarrier, False := by
  intro K
  obtain ⟨ε, hε, h1, h2, h3⟩ := aq_epsilon_data K
  obtain ⟨d, hd, hexc⟩ := offCarrier_excess_own_at_exponent K h1 h2 h3
  have hceil := (classCeiling_by_own_assembly 1 hε d hd).2
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.1 hceil
  obtain ⟨x, hx, hlt'⟩ := hexc 1 one_pos x₀
  have h4 := hx₀ x hx
  rw [one_mul] at hlt'
  exact absurd h4 (not_le.2 hlt')

/-- **AQ5.** La contradiction exposée à l'échelle `x` où plafond et dépassement se rencontrent, lue au premier
partagé `m = fnPrimeAtRank (K.n + 1)` (branche a) ou en un point de poids en aval (branche b). -/
theorem offCarrier_contradiction_at_meeting_scale (K : RHV6Fresh.OffCarrier) :
    ∃ θ : ℝ, θ < 0 ∧ ∃ d : Nat.Primes, d = (9240 * 1 - 1 : ZMod (18480 * 1)) ∧ ∃ C₀ : ℝ, 0 < C₀ ∧
      (∀ y : ℝ, 1 ≤ y → primeError d (18480 * 1) y ≤ C₀ * y ^ θ) ∧
      ∃ x : ℝ, ((fnPrimeAtRank (K.n + 1) : ℕ) : ℝ) ≤ x ∧
        C₀ * x ^ θ < primeError d (18480 * 1) x ∧ primeError d (18480 * 1) x ≤ C₀ * x ^ θ ∧
        (((∀ ν : ℕ, ((fnPrimeAtRank (K.n + 1) : ℕ) : ℝ) < ν → (ν : ℝ) ≤ x →
              lambdaClass d (18480 * 1) ν = 0) ∧
            C₀ * x ^ θ < primeError d (18480 * 1) ((fnPrimeAtRank (K.n + 1) : ℕ) : ℝ) +
              (1 - ((fnPrimeAtRank (K.n + 1) : ℕ) : ℝ) / x) *
                (lambdaSum d (18480 * 1) 1 ((fnPrimeAtRank (K.n + 1) : ℕ) : ℝ) -
                  1 / (Nat.totient (18480 * 1) : ℝ)) ∧
            (1 - ((fnPrimeAtRank (K.n + 1) : ℕ) : ℝ) / x) *
                lambdaSum d (18480 * 1) 1 ((fnPrimeAtRank (K.n + 1) : ℕ) : ℝ) ≤
              C₀ * x ^ θ - primeError d (18480 * 1) ((fnPrimeAtRank (K.n + 1) : ℕ) : ℝ) +
                Real.log (x / ((fnPrimeAtRank (K.n + 1) : ℕ) : ℝ)) / (Nat.totient (18480 * 1) : ℝ)) ∨
          (∃ p : ℕ, fnPrimeAtRank (K.n + 1) < p ∧ (p : ℝ) ≤ x ∧ IsPrimePow p ∧
            (p : ZMod (18480 * 1)) = 1 ∧ lambdaClass d (18480 * 1) p ≠ 0 ∧
            (∀ ν : ℕ, (p : ℝ) < ν → (ν : ℝ) ≤ x → lambdaClass d (18480 * 1) ν = 0) ∧
            C₀ * x ^ θ < primeError d (18480 * 1) (p : ℝ) +
              (1 - (p : ℝ) / x) *
                (lambdaSum d (18480 * 1) 1 (p : ℝ) - 1 / (Nat.totient (18480 * 1) : ℝ)) ∧
            (1 - (p : ℝ) / x) * lambdaSum d (18480 * 1) 1 (p : ℝ) ≤
              C₀ * x ^ θ - primeError d (18480 * 1) (p : ℝ) +
                Real.log (x / (p : ℝ)) / (Nat.totient (18480 * 1) : ℝ))) := by
  obtain ⟨ε, hε, h1, h2, h3⟩ := aq_epsilon_data K
  obtain ⟨d, hd, hexcAll⟩ := offCarrier_excess_own_at_exponent K h1 h2 h3
  have hceil := (classCeiling_by_own_assembly 1 hε d hd).2
  obtain ⟨C₀, hC₀, hall⟩ := ceiling_everywhere_with_constant (d : ℕ) (18480 * 1) hceil
  have h2inv : (2⁻¹ : ℝ) = 1 / 2 := by norm_num
  have hθ : 8 * ε + 2⁻¹ - 1 < 0 := by
    have := hε.2
    linarith
  refine ⟨8 * ε + 2⁻¹ - 1, hθ, d, hd, C₀, hC₀, hall, ?_⟩
  have hm1 : (1 : ℝ) ≤ ((fnPrimeAtRank (K.n + 1) : ℕ) : ℝ) := by
    first
      | exact one_le_meetingScale K.n
      | (have h5 := one_le_meetingScale K.n
         simpa [meetingScale] using h5)
  have hm0 : (0 : ℝ) < ((fnPrimeAtRank (K.n + 1) : ℕ) : ℝ) := lt_of_lt_of_le one_pos hm1
  obtain ⟨x, hX, hexc⟩ := hexcAll C₀ hC₀
    (max ((fnPrimeAtRank (K.n + 1) : ℕ) : ℝ)
      (max 1 (Real.exp (|(logDerivMean (d : ℕ) (18480 * 1) 1).re| * (Nat.totient (18480 * 1) : ℝ)))))
  have hmx : ((fnPrimeAtRank (K.n + 1) : ℕ) : ℝ) ≤ x := le_trans (le_max_left _ _) hX
  have hx1 : (1 : ℝ) ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hxk : Real.exp (|(logDerivMean (d : ℕ) (18480 * 1) 1).re| * (Nat.totient (18480 * 1) : ℝ)) ≤ x :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX
  have hx0 : (0 : ℝ) < x := by linarith
  have hB : 0 ≤ C₀ * x ^ (8 * ε + 2⁻¹ - 1) := mul_nonneg hC₀.le (Real.rpow_nonneg hx0.le _)
  obtain ⟨p, hp1, hpx, hne, hvan⟩ :=
    excess_witness_has_last_weight_point (d : ℕ) (18480 * 1) hx1 hxk hB hexc
  have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le Nat.zero_lt_one hp1)
  have hceilx := hall x hx1
  refine ⟨x, hmx, hexc, hceilx, ?_⟩
  by_cases hle : p ≤ fnPrimeAtRank (K.n + 1)
  · left
    have hvan_m : ∀ ν : ℕ, ((fnPrimeAtRank (K.n + 1) : ℕ) : ℝ) < ν → (ν : ℝ) ≤ x →
        lambdaClass (d : ℕ) (18480 * 1) ν = 0 := fun ν hν1 hν2 =>
      hvan ν (lt_of_le_of_lt (by exact_mod_cast hle) hν1) hν2
    exact ⟨hvan_m,
      excess_carried_by_junction (d : ℕ) (18480 * 1) hm0 hmx hvan_m hexc,
      (ceiling_iff_outgoing_slope_bound (d : ℕ) (18480 * 1) hm0 hmx hvan_m).1 hceilx⟩
  · right
    have hlt2 : fnPrimeAtRank (K.n + 1) < p := not_le.1 hle
    obtain ⟨hpp, hpmod⟩ := weight_point_shape (d : ℕ) (18480 * 1) hne
    exact ⟨p, hlt2, hpx, hpp, hpmod, hne, hvan,
      excess_carried_by_junction (d : ℕ) (18480 * 1) hp0 hpx hvan hexc,
      (ceiling_iff_outgoing_slope_bound (d : ℕ) (18480 * 1) hp0 hpx hvan).1 hceilx⟩

end RHClosure

assert_avoids RHClosure.lambdaClass_prime_exact : New.grh riemannHypothesis eventually_primeError_le_rpow IsPolar.landau isPolar_primeError entireL_ne_zero_of_primeError_le
assert_avoids RHClosure.lambdaClass_prime_ne_zero_iff : New.grh riemannHypothesis eventually_primeError_le_rpow IsPolar.landau isPolar_primeError entireL_ne_zero_of_primeError_le
assert_avoids RHClosure.ceiling_iff_outgoing_slope_bound : New.grh riemannHypothesis eventually_primeError_le_rpow IsPolar.landau isPolar_primeError entireL_ne_zero_of_primeError_le
assert_avoids RHClosure.offCarrier_excess_own_at_exponent : isPolar_primeError IsPolar.landau entireL_ne_zero_of_primeError_le New.grh riemannHypothesis eventually_primeError_le_rpow RHClosure.not_classCeiling_of_zero RHClosure.no_off_carrier_by_own_assembly RHClosure.riemannHypothesis_by_own_assembly RHClosure.offCarrier_forces_excess_beyond_junction
assert_avoids RHClosure.no_off_carrier_by_own_criterion : IsPolar.landau entireL_ne_zero_of_primeError_le New.grh riemannHypothesis eventually_primeError_le_rpow RHClosure.not_classCeiling_of_zero RHClosure.no_off_carrier_by_own_assembly RHClosure.riemannHypothesis_by_own_assembly RHClosure.offCarrier_forces_excess_beyond_junction
assert_avoids RHClosure.offCarrier_contradiction_at_meeting_scale : IsPolar.landau entireL_ne_zero_of_primeError_le New.grh riemannHypothesis eventually_primeError_le_rpow RHClosure.not_classCeiling_of_zero RHClosure.no_off_carrier_by_own_assembly RHClosure.riemannHypothesis_by_own_assembly RHClosure.offCarrier_forces_excess_beyond_junction

#print axioms RHClosure.lambdaClass_prime_exact
#print axioms RHClosure.lambdaClass_prime_ne_zero_iff
#print axioms RHClosure.ceiling_iff_outgoing_slope_bound
#print axioms RHClosure.offCarrier_excess_own_at_exponent
#print axioms RHClosure.no_off_carrier_by_own_criterion
#print axioms RHClosure.offCarrier_contradiction_at_meeting_scale

audit_external RHClosure.ceiling_by_own_assembly
audit_external RHClosure.own_twist_class
audit_external RHClosure.offCarrier_excess_own_at_exponent
audit_external RHClosure.no_off_carrier_by_own_criterion
audit_external RHClosure.offCarrier_contradiction_at_meeting_scale
