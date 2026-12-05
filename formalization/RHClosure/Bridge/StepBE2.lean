import Bridge.StepBE

/-!
# E505 (BE2) : estimation en moyenne de Jutila pour la série thêta gaussienne tordue par le symbole de Jacobi

Les énoncés `own_sum_sq_gaussianTheta_jacobiSym_le` et `own_sum_thetaTailIntegral_le` sont ceux des lemmes de même nom
(sans `own_`) du paquet externe GRH (Levent Alpöge avec Claude, Apache 2.0) ; ces lemmes ne sont pas appelés, aucun corps
de preuve externe n'a été lu (seules les définitions `gaussianMonomial`, `gaussianTheta`, `thetaTailIntegral` l'ont été).
Source mathématique : Jutila, « On mean values of Dirichlet polynomials with real characters », Acta Arith. 27 (1975).

Route. (1) Décroissance `g(x) ≤ A x^(-a)` du monôme gaussien (`own_norm_gaussianMonomial_le`, `x^k ≤ k! e^x`).
(2) Développement du carré : `‖θ_v‖² = θ_v conj θ_v = ∑'_{(n,m)} a_n conj a_m`, sommation finie en `v` d'abord
(`tsum_mul_tsum_of_summable_norm`, `hasSum_sum`).
(3) Somme en `v` d'un terme `(n,m)` : `∑_v J(-v | nm)` est bornée par `X ≤ T²` (cas `nm` carré ou double d'un carré) ou par
`2√(nm)(1+log nm)` (`own_norm_sum_jacobiSym_le`).
(4) Sommabilité des poids : hors diagonale `(nm)^(-1-η/2)` ; sur la diagonale, paramétrage `n = a b²`, `m = a u²`
(par pgcd et `exists_eq_pow_of_mul_eq_pow`), injection dans `ℕ+³`, `Summable.comp_injective`.
(5) Queue : Cauchy--Schwarz en `v`, puis `∫_{1/T}^∞ t^(-1-η) dt = T^η/η`, l'échange somme/intégrale se faisant sur les `v`
dont l'intégrande est intégrable (les autres ont une intégrale nulle).
-/

open Complex Real MeasureTheory Set NumberTheorySymbols

namespace RHClosure

/-! ## Décroissance du monôme gaussien -/

lemma be2_decay (j : Fin 2) {a : ℝ} (ha : 0 ≤ a) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x : ℝ, 0 < x → gaussianMonomial j x ≤ A * x ^ (-a) := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, a ≤ k := ⟨⌈a⌉₊, Nat.le_ceil a⟩
  refine ⟨3 * (1 + (Nat.factorial k : ℝ)), by positivity, fun x hx => ?_⟩
  have h1 : gaussianMonomial j x ≤ 3 * Real.exp (-x) ^ 2 := by
    have h := own_norm_gaussianMonomial_le (j := j) hx.le
    rwa [Real.norm_eq_abs, abs_of_nonneg (bb_gm_nonneg (j := j) hx.le)] at h
  have hu0 : 0 < Real.exp (-x) := Real.exp_pos _
  have hu1 : Real.exp (-x) ≤ 1 := by
    have : Real.exp (-x) ≤ Real.exp 0 := Real.exp_le_exp.2 (by linarith)
    simpa using this
  have hue : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add]
    simp
  have hxk : x ^ k ≤ (Nat.factorial k : ℝ) * Real.exp x := by
    have h := Real.pow_div_factorial_le_exp (x := x) hx.le k
    have hf : (0 : ℝ) < Nat.factorial k := by exact_mod_cast Nat.factorial_pos k
    rw [div_le_iff₀ hf] at h
    linarith
  have hxa : x ^ a ≤ 1 + (Nat.factorial k : ℝ) * Real.exp x := by
    rcases le_total x 1 with hx1 | hx1
    · have h3 := Real.rpow_le_one hx.le hx1 ha
      have h4 : 0 ≤ (Nat.factorial k : ℝ) * Real.exp x := by positivity
      linarith
    · have h2 : x ^ a ≤ x ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hk
      rw [Real.rpow_natCast] at h2
      linarith
  have hg : gaussianMonomial j x * x ^ a ≤ 3 * (1 + (Nat.factorial k : ℝ)) := by
    have hxa0 : 0 ≤ x ^ a := Real.rpow_nonneg hx.le _
    have hu2 : Real.exp (-x) ^ 2 ≤ 1 := pow_le_one₀ hu0.le hu1
    have hfu : (Nat.factorial k : ℝ) * Real.exp (-x) ≤ (Nat.factorial k : ℝ) :=
      mul_le_of_le_one_right (by positivity) hu1
    have e : Real.exp (-x) ^ 2 * Real.exp x = Real.exp (-x) := by
      calc Real.exp (-x) ^ 2 * Real.exp x = Real.exp (-x) * (Real.exp (-x) * Real.exp x) := by ring
        _ = Real.exp (-x) := by rw [hue, mul_one]
    calc gaussianMonomial j x * x ^ a
        ≤ (3 * Real.exp (-x) ^ 2) * (1 + (Nat.factorial k : ℝ) * Real.exp x) :=
          mul_le_mul h1 hxa hxa0 (by positivity)
      _ = 3 * Real.exp (-x) ^ 2 + 3 * (Nat.factorial k : ℝ) * (Real.exp (-x) ^ 2 * Real.exp x) := by ring
      _ = 3 * (Real.exp (-x) ^ 2 + (Nat.factorial k : ℝ) * Real.exp (-x)) := by rw [e]; ring
      _ ≤ 3 * (1 + (Nat.factorial k : ℝ)) := by linarith
  rw [Real.rpow_neg hx.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hx a)]
  exact hg

/-! ## Une borne logarithmique -/

lemma be2_log {η : ℝ} (hη : 0 < η) {x : ℝ} (hx : 1 ≤ x) :
    2 * Real.sqrt x * (1 + Real.log x) ≤ (2 * (1 + 2 / η)) * x ^ (1 / 2 + η / 2) := by
  have hx0 : 0 < x := by linarith
  have h1 : Real.log x ≤ x ^ (η / 2) / (η / 2) := Real.log_le_rpow_div hx0.le (by linarith)
  have h2 : 1 ≤ x ^ (η / 2) := Real.one_le_rpow hx (by linarith)
  have h3 : 1 + Real.log x ≤ x ^ (η / 2) * (1 + 2 / η) := by
    have e : x ^ (η / 2) / (η / 2) = x ^ (η / 2) * (2 / η) := by
      rw [div_eq_mul_inv, inv_div]
    rw [e] at h1
    nlinarith [h1, h2]
  rw [Real.sqrt_eq_rpow, Real.rpow_add hx0]
  have h4 : 0 ≤ x ^ (1 / 2 : ℝ) := Real.rpow_nonneg hx0.le _
  calc 2 * x ^ (1 / 2 : ℝ) * (1 + Real.log x)
      ≤ 2 * x ^ (1 / 2 : ℝ) * (x ^ (η / 2) * (1 + 2 / η)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring

/-! ## Le symbole de Jacobi : bornes triviales -/

lemma be2_norm_jac_le (a : ℤ) (b : ℕ) : ‖((jacobiSym a b : ℤ) : ℂ)‖ ≤ 1 := by
  rcases jacobiSym.trichotomy a b with h | h | h <;> simp [h]

lemma be2_sum_le_card (X b : ℕ) :
    ‖∑ v ∈ Finset.Ioc 0 X, ((jacobiSym (-(v : ℤ)) b : ℤ) : ℂ)‖ ≤ X := by
  calc ‖∑ v ∈ Finset.Ioc 0 X, ((jacobiSym (-(v : ℤ)) b : ℤ) : ℂ)‖
      ≤ ∑ v ∈ Finset.Ioc 0 X, ‖((jacobiSym (-(v : ℤ)) b : ℤ) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ v ∈ Finset.Ioc 0 X, (1 : ℝ) := Finset.sum_le_sum (fun v _ => be2_norm_jac_le _ _)
    _ = X := by simp

/-! ## Algèbre sur les exposants réels -/

lemma be2_alg {a b u : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (s : ℝ) :
    (a * b ^ 2) ^ (-s) * (a * u ^ 2) ^ (-s) = a ^ (-(2 * s)) * (b ^ (-(2 * s)) * u ^ (-(2 * s))) := by
  have e : ∀ y : ℝ, 0 < y → (y ^ 2) ^ (-s) = y ^ (-(2 * s)) := by
    intro y hy
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le]
    congr 1
    push_cast
    ring
  have ea : a ^ (-(2 * s)) = a ^ (-s) * a ^ (-s) := by
    rw [← Real.rpow_add ha]
    congr 1
    ring
  have hb2 : 0 ≤ b ^ 2 := by positivity
  have hu2 : 0 ≤ u ^ 2 := by positivity
  rw [Real.mul_rpow (x := a) (y := b ^ 2) ha.le hb2, Real.mul_rpow (x := a) (y := u ^ 2) ha.le hu2,
    e b hb, e u hu, ea]
  ring

/-! ## Poids et ensembles diagonaux -/

/-- Le poids `n^(-s) m^(-s)`. -/
noncomputable def be2_w (s : ℝ) (p : ℕ+ × ℕ+) : ℝ :=
  ((p.1 : ℕ) : ℝ) ^ (-s) * ((p.2 : ℕ) : ℝ) ^ (-s)

lemma be2_w_nonneg (s : ℝ) (p : ℕ+ × ℕ+) : 0 ≤ be2_w s p :=
  mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- L'ensemble des couples `(n,m)` avec `k n m` carré. -/
def be2_D (k : ℕ) : Set (ℕ+ × ℕ+) := {p | IsSquare (k * ((p.1 : ℕ) * (p.2 : ℕ)))}

/-- Poids de la diagonale (carrés et doubles de carrés). -/
noncomputable def be2_h1 (η : ℝ) (p : ℕ+ × ℕ+) : ℝ :=
  (be2_D 1).indicator (be2_w (1 / 2 + η)) p + (be2_D 2).indicator (be2_w (1 / 2 + η)) p

lemma be2_h1_nonneg (η : ℝ) (p : ℕ+ × ℕ+) : 0 ≤ be2_h1 η p :=
  add_nonneg (Set.indicator_nonneg (fun q _ => be2_w_nonneg _ q) p)
    (Set.indicator_nonneg (fun q _ => be2_w_nonneg _ q) p)

lemma be2_h1_ge (η : ℝ) (p : ℕ+ × ℕ+)
    (h : IsSquare ((p.1 : ℕ) * (p.2 : ℕ)) ∨ IsSquare (2 * ((p.1 : ℕ) * (p.2 : ℕ)))) :
    be2_w (1 / 2 + η) p ≤ be2_h1 η p := by
  have n1 : 0 ≤ (be2_D 1).indicator (be2_w (1 / 2 + η)) p :=
    Set.indicator_nonneg (fun q _ => be2_w_nonneg _ q) p
  have n2 : 0 ≤ (be2_D 2).indicator (be2_w (1 / 2 + η)) p :=
    Set.indicator_nonneg (fun q _ => be2_w_nonneg _ q) p
  unfold be2_h1
  rcases h with h | h
  · have hp : p ∈ be2_D 1 := by
      show IsSquare (1 * ((p.1 : ℕ) * (p.2 : ℕ)))
      rw [one_mul]
      exact h
    rw [Set.indicator_of_mem hp]
    linarith
  · have hp : p ∈ be2_D 2 := h
    rw [Set.indicator_of_mem hp]
    linarith

lemma be2_sum_pnat {p : ℝ} (hp : p < -1) : Summable (fun n : ℕ+ => ((n : ℕ) : ℝ) ^ p) :=
  (Real.summable_nat_rpow.2 hp).comp_injective PNat.coe_injective

lemma be2_summable_w {b : ℝ} (hb : 1 < b) : Summable (be2_w b) := by
  have h := be2_sum_pnat (p := -b) (by linarith)
  exact Summable.mul_of_nonneg h h (fun n => Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (fun n => Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- Paramétrage des couples dont le produit est un carré. -/
lemma be2_param {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (h : IsSquare (n * m)) :
    ∃ a b u : ℕ, 0 < a ∧ 0 < b ∧ 0 < u ∧ n = a * b ^ 2 ∧ m = a * u ^ 2 := by
  obtain ⟨g, n', m', hg, hcop, hn', hm'⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left m hn)
  obtain ⟨s, hs⟩ := h
  have hs2 : g ^ 2 ∣ s ^ 2 := ⟨n' * m', by
    calc s ^ 2 = s * s := by ring
      _ = n * m := hs.symm
      _ = g ^ 2 * (n' * m') := by rw [hn', hm']; ring⟩
  have hgs : g ∣ s := (Nat.pow_dvd_pow_iff (by norm_num)).1 hs2
  obtain ⟨s', rfl⟩ := hgs
  have h3 : (n' * m') * g ^ 2 = s' ^ 2 * g ^ 2 := by
    calc (n' * m') * g ^ 2 = n * m := by rw [hn', hm']; ring
      _ = g * s' * (g * s') := hs
      _ = s' ^ 2 * g ^ 2 := by ring
  have hnm : n' * m' = s' ^ 2 := Nat.eq_of_mul_eq_mul_right (by positivity) h3
  have hu1 : IsUnit (GCDMonoid.gcd n' m') := by
    rw [Nat.isUnit_iff]
    first
    | exact hcop
    | exact Nat.Coprime.gcd_eq_one hcop
  have hu2 : IsUnit (GCDMonoid.gcd m' n') := by
    rw [Nat.isUnit_iff]
    first
    | exact hcop.symm
    | exact Nat.Coprime.gcd_eq_one hcop.symm
  obtain ⟨b, hb⟩ := exists_eq_pow_of_mul_eq_pow (c := s') (k := 2) hu1 hnm
  obtain ⟨u, hu⟩ := exists_eq_pow_of_mul_eq_pow (c := s') (k := 2) hu2 (by rw [mul_comm]; exact hnm)
  have hb0 : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h0 | h0
    · exfalso
      rw [h0] at hb
      simp at hb
      rw [hb] at hn'
      omega
    · exact h0
  have hu0 : 0 < u := by
    rcases Nat.eq_zero_or_pos u with h0 | h0
    · exfalso
      rw [h0] at hu
      simp at hu
      rw [hu] at hm'
      omega
    · exact h0
  refine ⟨g, b, u, hg, hb0, hu0, ?_, ?_⟩
  · rw [hn', hb]
    ring
  · rw [hm', hu]
    ring

lemma be2_param_k {k n m : ℕ} (hk : 0 < k) (hn : 0 < n) (hm : 0 < m) (h : IsSquare (k * (n * m))) :
    ∃ a b u : ℕ, 0 < a ∧ 0 < b ∧ 0 < u ∧ k * n = a * b ^ 2 ∧ m = a * u ^ 2 :=
  be2_param (Nat.mul_pos hk hn) hm (by rwa [← mul_assoc] at h)

lemma be2_ind_eq (s : ℝ) {k : ℕ} (hk : 0 < k) (n m a b u : ℕ+)
    (h1 : k * (n : ℕ) = (a : ℕ) * (b : ℕ) ^ 2) (h2 : (m : ℕ) = (a : ℕ) * (u : ℕ) ^ 2) :
    be2_w s (n, m) = ((k : ℝ) ^ (-s))⁻¹ * (((a : ℕ) : ℝ) ^ (-(2 * s)) *
      (((b : ℕ) : ℝ) ^ (-(2 * s)) * ((u : ℕ) : ℝ) ^ (-(2 * s)))) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hn0 : (0 : ℝ) < ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
  have ha0 : (0 : ℝ) < ((a : ℕ) : ℝ) := by exact_mod_cast a.pos
  have hb0 : (0 : ℝ) < ((b : ℕ) : ℝ) := by exact_mod_cast b.pos
  have hu0 : (0 : ℝ) < ((u : ℕ) : ℝ) := by exact_mod_cast u.pos
  have r1 : (k : ℝ) * ((n : ℕ) : ℝ) = ((a : ℕ) : ℝ) * ((b : ℕ) : ℝ) ^ 2 := by exact_mod_cast h1
  have r2 : ((m : ℕ) : ℝ) = ((a : ℕ) : ℝ) * ((u : ℕ) : ℝ) ^ 2 := by exact_mod_cast h2
  have hkne : (k : ℝ) ^ (-s) ≠ 0 := (Real.rpow_pos_of_pos hk0 _).ne'
  have e : ((n : ℕ) : ℝ) ^ (-s)
      = ((k : ℝ) ^ (-s))⁻¹ * (((a : ℕ) : ℝ) * ((b : ℕ) : ℝ) ^ 2) ^ (-s) := by
    rw [← r1, Real.mul_rpow hk0.le hn0.le, ← mul_assoc, inv_mul_cancel₀ hkne, one_mul]
  show ((n : ℕ) : ℝ) ^ (-s) * ((m : ℕ) : ℝ) ^ (-s) = _
  rw [e, r2, mul_assoc, be2_alg ha0 hb0 hu0 s]

/-- Le poids sur les triplets `(a,b,u)`. -/
noncomputable def be2_F (s : ℝ) (z : ℕ+ × ℕ+ × ℕ+) : ℝ :=
  ((z.1 : ℕ) : ℝ) ^ (-(2 * s)) * (((z.2.1 : ℕ) : ℝ) ^ (-(2 * s)) * ((z.2.2 : ℕ) : ℝ) ^ (-(2 * s)))

set_option maxHeartbeats 1600000 in
lemma be2_F_summable {s : ℝ} (hs : 1 / 2 < s) : Summable (be2_F s) := by
  have hf : Summable (fun n : ℕ+ => ((n : ℕ) : ℝ) ^ (-(2 * s))) := be2_sum_pnat (by linarith)
  have hnn : ∀ n : ℕ+, 0 ≤ ((n : ℕ) : ℝ) ^ (-(2 * s)) :=
    fun n => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hF2 : Summable (fun q : ℕ+ × ℕ+ =>
      ((q.1 : ℕ) : ℝ) ^ (-(2 * s)) * ((q.2 : ℕ) : ℝ) ^ (-(2 * s))) :=
    Summable.mul_of_nonneg hf hf (fun n => hnn n) (fun n => hnn n)
  exact Summable.mul_of_nonneg hf hF2 (fun n => hnn n) (fun q => mul_nonneg (hnn _) (hnn _))

lemma be2_choice {k : ℕ} (hk : 0 < k) : ∃ ι : ℕ+ × ℕ+ → ℕ+ × ℕ+ × ℕ+, ∀ p ∈ be2_D k,
    k * (p.1 : ℕ) = ((ι p).1 : ℕ) * ((ι p).2.1 : ℕ) ^ 2 ∧
      (p.2 : ℕ) = ((ι p).1 : ℕ) * ((ι p).2.2 : ℕ) ^ 2 := by
  have hsurj : ∀ p : ℕ+ × ℕ+, p ∈ be2_D k → ∃ z : ℕ+ × ℕ+ × ℕ+,
      k * (p.1 : ℕ) = (z.1 : ℕ) * (z.2.1 : ℕ) ^ 2 ∧ (p.2 : ℕ) = (z.1 : ℕ) * (z.2.2 : ℕ) ^ 2 := by
    intro p hp
    obtain ⟨a, b, u, ha, hb, hu, h1, h2⟩ := be2_param_k hk p.1.pos p.2.pos hp
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩, ⟨u, hu⟩), h1, h2⟩
  choose! ι hι using hsurj
  exact ⟨ι, hι⟩

lemma be2_choice_inj {k : ℕ} (hk : 0 < k) {ι : ℕ+ × ℕ+ → ℕ+ × ℕ+ × ℕ+}
    (hι : ∀ p ∈ be2_D k, k * (p.1 : ℕ) = ((ι p).1 : ℕ) * ((ι p).2.1 : ℕ) ^ 2 ∧
      (p.2 : ℕ) = ((ι p).1 : ℕ) * ((ι p).2.2 : ℕ) ^ 2) : Set.InjOn ι (be2_D k) := by
  intro p hp q hq hpq
  have h1 := (hι p hp).1
  have h2 := (hι q hq).1
  have h3 := (hι p hp).2
  have h4 := (hι q hq).2
  rw [hpq] at h1 h3
  have hn : (p.1 : ℕ) = (q.1 : ℕ) := Nat.eq_of_mul_eq_mul_left hk (h1.trans h2.symm)
  have hm : (p.2 : ℕ) = (q.2 : ℕ) := h3.trans h4.symm
  exact Prod.ext (PNat.coe_injective hn) (PNat.coe_injective hm)

set_option maxHeartbeats 1600000 in
lemma be2_summable_ind {s : ℝ} (hs : 1 / 2 < s) {k : ℕ} (hk : 0 < k) :
    Summable ((be2_D k).indicator (be2_w s)) := by
  have hF := be2_F_summable hs
  obtain ⟨ι, hι⟩ := be2_choice hk
  have hinj := be2_choice_inj hk hι
  have hinj' : Function.Injective (fun p : be2_D k => ι p.1) :=
    fun p q h => Subtype.ext (hinj p.2 q.2 h)
  have hS : Summable (be2_w s ∘ ((↑) : be2_D k → ℕ+ × ℕ+)) := by
    have hsum := (hF.mul_left (((k : ℝ) ^ (-s))⁻¹)).comp_injective hinj'
    refine hsum.congr (fun p => ?_)
    obtain ⟨⟨n, m⟩, hq⟩ := p
    obtain ⟨h1, h2⟩ := hι (n, m) hq
    exact (be2_ind_eq s hk n m (ι (n, m)).1 (ι (n, m)).2.1 (ι (n, m)).2.2 h1 h2).symm
  exact summable_subtype_iff_indicator.1 hS

lemma be2_summable_h1 {η : ℝ} (hη : 0 < η) : Summable (be2_h1 η) := by
  unfold be2_h1
  exact (be2_summable_ind (s := 1 / 2 + η) (by linarith) (k := 1) one_pos).add
    (be2_summable_ind (s := 1 / 2 + η) (by linarith) (k := 2) two_pos)

/-! ## Le terme général -/

/-- Le terme `c(n) J(-v | n) g(n t)` de la série thêta. -/
noncomputable def be2_a (j : Fin 2) (c : ℕ → ℂ) (t : ℝ) (v : ℕ) (n : ℕ+) : ℂ :=
  c n * ((jacobiSym (-(v : ℤ)) n : ℤ) : ℂ) * ((gaussianMonomial j (((n : ℕ) : ℝ) * t) : ℝ) : ℂ)

lemma be2_theta_eq (j : Fin 2) (c : ℕ → ℂ) (t : ℝ) (v : ℕ) :
    gaussianTheta j (fun n ↦ c n * (J(-v | n) : ℂ)) t = ∑' n : ℕ+, be2_a j c t v n := rfl

lemma be2_prod_decay (j : Fin 2) {A a : ℝ} (hA : 0 ≤ A)
    (hd : ∀ x : ℝ, 0 < x → gaussianMonomial j x ≤ A * x ^ (-a)) {t : ℝ} (ht : 0 < t) (n m : ℕ+) :
    gaussianMonomial j (((n : ℕ) : ℝ) * t) * gaussianMonomial j (((m : ℕ) : ℝ) * t) ≤
      A ^ 2 * t ^ (-(2 * a)) * (((n : ℕ) : ℝ) ^ (-a) * ((m : ℕ) : ℝ) ^ (-a)) := by
  have hn0 : (0 : ℝ) < ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
  have hm0 : (0 : ℝ) < ((m : ℕ) : ℝ) := by exact_mod_cast m.pos
  have hx : 0 < ((n : ℕ) : ℝ) * t := mul_pos hn0 ht
  have hy : 0 < ((m : ℕ) : ℝ) * t := mul_pos hm0 ht
  have h1 := hd _ hx
  have h2 := hd _ hy
  have hgg : gaussianMonomial j (((n : ℕ) : ℝ) * t) * gaussianMonomial j (((m : ℕ) : ℝ) * t) ≤
      (A * (((n : ℕ) : ℝ) * t) ^ (-a)) * (A * (((m : ℕ) : ℝ) * t) ^ (-a)) :=
    mul_le_mul h1 h2 (bb_gm_nonneg (j := j) hy.le) (mul_nonneg hA (Real.rpow_nonneg hx.le _))
  refine hgg.trans (le_of_eq ?_)
  rw [Real.mul_rpow hn0.le ht.le, Real.mul_rpow hm0.le ht.le]
  have e : t ^ (-(2 * a)) = t ^ (-a) * t ^ (-a) := by
    rw [← Real.rpow_add ht]
    congr 1
    ring
  rw [e]
  ring

lemma be2_pair_bound (j : Fin 2) (c : ℕ → ℂ) (hc : ∀ n, ‖c n‖ ≤ 1) {t : ℝ} (ht : 0 < t) (X : ℕ)
    (n m : ℕ+) :
    ‖∑ v ∈ Finset.Ioc 0 X, be2_a j c t v n * starRingEnd ℂ (be2_a j c t v m)‖ ≤
      ‖∑ v ∈ Finset.Ioc 0 X, ((jacobiSym (-(v : ℤ)) ((n : ℕ) * (m : ℕ)) : ℤ) : ℂ)‖ *
        (gaussianMonomial j (((n : ℕ) : ℝ) * t) * gaussianMonomial j (((m : ℕ) : ℝ) * t)) := by
  have hn : (n : ℕ) ≠ 0 := n.ne_zero
  have hm : (m : ℕ) ≠ 0 := m.ne_zero
  have hterm : ∀ v ∈ Finset.Ioc 0 X, be2_a j c t v n * starRingEnd ℂ (be2_a j c t v m) =
      (c n * starRingEnd ℂ (c m) * ((gaussianMonomial j (((n : ℕ) : ℝ) * t) *
        gaussianMonomial j (((m : ℕ) : ℝ) * t) : ℝ) : ℂ)) *
        ((jacobiSym (-(v : ℤ)) ((n : ℕ) * (m : ℕ)) : ℤ) : ℂ) := by
    intro v _
    rw [jacobiSym.mul_right' _ hn hm]
    simp only [be2_a, map_mul, Complex.conj_ofReal, map_intCast]
    push_cast
    ring
  have hg0 : 0 ≤ gaussianMonomial j (((n : ℕ) : ℝ) * t) * gaussianMonomial j (((m : ℕ) : ℝ) * t) :=
    mul_nonneg (bb_gm_nonneg (j := j) (by positivity)) (bb_gm_nonneg (j := j) (by positivity))
  have hcc : ‖c n * starRingEnd ℂ (c m) * ((gaussianMonomial j (((n : ℕ) : ℝ) * t) *
      gaussianMonomial j (((m : ℕ) : ℝ) * t) : ℝ) : ℂ)‖ ≤
      gaussianMonomial j (((n : ℕ) : ℝ) * t) * gaussianMonomial j (((m : ℕ) : ℝ) * t) := by
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hg0]
    calc ‖c n‖ * ‖c m‖ * (gaussianMonomial j (((n : ℕ) : ℝ) * t) * gaussianMonomial j (((m : ℕ) : ℝ) * t))
        ≤ 1 * 1 * (gaussianMonomial j (((n : ℕ) : ℝ) * t) * gaussianMonomial j (((m : ℕ) : ℝ) * t)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul (hc n) (hc m) (norm_nonneg _) zero_le_one) hg0
      _ = _ := by ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, norm_mul]
  calc ‖c n * starRingEnd ℂ (c m) * ((gaussianMonomial j (((n : ℕ) : ℝ) * t) *
        gaussianMonomial j (((m : ℕ) : ℝ) * t) : ℝ) : ℂ)‖ *
        ‖∑ v ∈ Finset.Ioc 0 X, ((jacobiSym (-(v : ℤ)) ((n : ℕ) * (m : ℕ)) : ℤ) : ℂ)‖
      ≤ (gaussianMonomial j (((n : ℕ) : ℝ) * t) * gaussianMonomial j (((m : ℕ) : ℝ) * t)) *
        ‖∑ v ∈ Finset.Ioc 0 X, ((jacobiSym (-(v : ℤ)) ((n : ℕ) * (m : ℕ)) : ℤ) : ℂ)‖ :=
        mul_le_mul_of_nonneg_right hcc (norm_nonneg _)
    _ = _ := mul_comm _ _

/-- Le terme `(n,m)` : borne ponctuelle (diagonale triviale / hors diagonale par Pólya--Vinogradov). -/
lemma be2_core {η : ℝ} (hη : 0 < η) (j : Fin 2) {A1 A2 : ℝ} (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2)
    (hd1 : ∀ x : ℝ, 0 < x → gaussianMonomial j x ≤ A1 * x ^ (-(1 / 2 + η)))
    (hd2 : ∀ x : ℝ, 0 < x → gaussianMonomial j x ≤ A2 * x ^ (-(3 / 2 + η)))
    {T t : ℝ} (ht0 : 0 < t) {X : ℕ} (hX : (X : ℝ) ≤ T ^ 2) (c : ℕ → ℂ) (hc : ∀ n, ‖c n‖ ≤ 1)
    (p : ℕ+ × ℕ+) :
    ‖∑ v ∈ Finset.Ioc 0 X, be2_a j c t v p.1 * starRingEnd ℂ (be2_a j c t v p.2)‖ ≤
      T ^ 2 * (A1 ^ 2 * t ^ (-1 - 2 * η)) * be2_h1 η p +
        (2 * (1 + 2 / η) * A2 ^ 2 * t ^ (-3 - 2 * η)) * be2_w (1 + η / 2) p := by
  obtain ⟨n, m⟩ := p
  try dsimp only
  have hn0 : (0 : ℝ) < ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
  have hm0 : (0 : ℝ) < ((m : ℕ) : ℝ) := by exact_mod_cast m.pos
  have hpair := be2_pair_bound j c hc ht0 X n m
  have hgg1 := be2_prod_decay j hA1 hd1 ht0 n m
  have hgg2 := be2_prod_decay j hA2 hd2 ht0 n m
  have hg0 : 0 ≤ gaussianMonomial j (((n : ℕ) : ℝ) * t) * gaussianMonomial j (((m : ℕ) : ℝ) * t) :=
    mul_nonneg (bb_gm_nonneg (j := j) (by positivity)) (bb_gm_nonneg (j := j) (by positivity))
  have e1 : (-(2 * (1 / 2 + η)) : ℝ) = -1 - 2 * η := by ring
  have e2 : (-(2 * (3 / 2 + η)) : ℝ) = -3 - 2 * η := by ring
  rw [e1] at hgg1
  rw [e2] at hgg2
  have hα1 : 0 ≤ T ^ 2 * (A1 ^ 2 * t ^ (-1 - 2 * η)) := by positivity
  have hα2 : 0 ≤ 2 * (1 + 2 / η) * A2 ^ 2 * t ^ (-3 - 2 * η) := by positivity
  have hw2 : 0 ≤ be2_w (1 + η / 2) (n, m) := be2_w_nonneg _ _
  have hh1 : 0 ≤ be2_h1 η (n, m) := be2_h1_nonneg _ _
  by_cases hD : IsSquare ((n : ℕ) * (m : ℕ)) ∨ IsSquare (2 * ((n : ℕ) * (m : ℕ)))
  · have hS : ‖∑ v ∈ Finset.Ioc 0 X, ((jacobiSym (-(v : ℤ)) ((n : ℕ) * (m : ℕ)) : ℤ) : ℂ)‖ ≤ T ^ 2 :=
      (be2_sum_le_card X _).trans hX
    have h2 := be2_h1_ge η (n, m) hD
    calc _ ≤ _ := hpair
      _ ≤ T ^ 2 * (gaussianMonomial j (((n : ℕ) : ℝ) * t) * gaussianMonomial j (((m : ℕ) : ℝ) * t)) :=
          mul_le_mul_of_nonneg_right hS hg0
      _ ≤ T ^ 2 * (A1 ^ 2 * t ^ (-1 - 2 * η) * be2_w (1 / 2 + η) (n, m)) :=
          mul_le_mul_of_nonneg_left hgg1 (by positivity)
      _ = (T ^ 2 * (A1 ^ 2 * t ^ (-1 - 2 * η))) * be2_w (1 / 2 + η) (n, m) := by ring
      _ ≤ (T ^ 2 * (A1 ^ 2 * t ^ (-1 - 2 * η))) * be2_h1 η (n, m) :=
          mul_le_mul_of_nonneg_left h2 hα1
      _ ≤ _ := le_add_of_nonneg_right (mul_nonneg hα2 hw2)
  · have hD1 : ¬ IsSquare ((n : ℕ) * (m : ℕ)) := fun h => hD (Or.inl h)
    have hD2 : ¬ IsSquare (2 * ((n : ℕ) * (m : ℕ))) := fun h => hD (Or.inr h)
    have hnm : (n : ℕ) * (m : ℕ) ≠ 0 := Nat.mul_ne_zero n.ne_zero m.ne_zero
    have hjac := own_norm_sum_jacobiSym_le hnm hD1 hD2 X
    rw [Nat.cast_mul] at hjac
    have hx1 : (1 : ℝ) ≤ ((n : ℕ) : ℝ) * ((m : ℕ) : ℝ) := by
      have h1 : (1 : ℝ) ≤ ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
      have h2 : (1 : ℝ) ≤ ((m : ℕ) : ℝ) := by exact_mod_cast m.pos
      nlinarith
    have hlog := be2_log hη hx1
    have hS : ‖∑ v ∈ Finset.Ioc 0 X, ((jacobiSym (-(v : ℤ)) ((n : ℕ) * (m : ℕ)) : ℤ) : ℂ)‖ ≤
        2 * (1 + 2 / η) * (((n : ℕ) : ℝ) ^ (1 / 2 + η / 2) * ((m : ℕ) : ℝ) ^ (1 / 2 + η / 2)) := by
      rw [← Real.mul_rpow hn0.le hm0.le]
      exact hjac.trans hlog
    have hpow : (((n : ℕ) : ℝ) ^ (1 / 2 + η / 2) * ((m : ℕ) : ℝ) ^ (1 / 2 + η / 2)) *
        (((n : ℕ) : ℝ) ^ (-(3 / 2 + η)) * ((m : ℕ) : ℝ) ^ (-(3 / 2 + η)))
        = be2_w (1 + η / 2) (n, m) := by
      have e : ∀ x : ℝ, 0 < x → x ^ (1 / 2 + η / 2) * x ^ (-(3 / 2 + η)) = x ^ (-(1 + η / 2)) := by
        intro x hx
        rw [← Real.rpow_add hx]
        congr 1
        ring
      show _ = ((n : ℕ) : ℝ) ^ (-(1 + η / 2)) * ((m : ℕ) : ℝ) ^ (-(1 + η / 2))
      rw [← e _ hn0, ← e _ hm0]
      ring
    have h3 : ‖∑ v ∈ Finset.Ioc 0 X, ((jacobiSym (-(v : ℤ)) ((n : ℕ) * (m : ℕ)) : ℤ) : ℂ)‖ *
        (gaussianMonomial j (((n : ℕ) : ℝ) * t) * gaussianMonomial j (((m : ℕ) : ℝ) * t)) ≤
        (2 * (1 + 2 / η) * (((n : ℕ) : ℝ) ^ (1 / 2 + η / 2) * ((m : ℕ) : ℝ) ^ (1 / 2 + η / 2))) *
        (A2 ^ 2 * t ^ (-3 - 2 * η) *
          (((n : ℕ) : ℝ) ^ (-(3 / 2 + η)) * ((m : ℕ) : ℝ) ^ (-(3 / 2 + η)))) :=
      mul_le_mul hS hgg2 hg0 (by positivity)
    have h4 : (2 * (1 + 2 / η) * (((n : ℕ) : ℝ) ^ (1 / 2 + η / 2) * ((m : ℕ) : ℝ) ^ (1 / 2 + η / 2))) *
        (A2 ^ 2 * t ^ (-3 - 2 * η) *
          (((n : ℕ) : ℝ) ^ (-(3 / 2 + η)) * ((m : ℕ) : ℝ) ^ (-(3 / 2 + η))))
        = (2 * (1 + 2 / η) * A2 ^ 2 * t ^ (-3 - 2 * η)) * be2_w (1 + η / 2) (n, m) := by
      rw [← hpow]
      ring
    calc _ ≤ _ := hpair
      _ ≤ _ := h3
      _ = _ := h4
      _ ≤ _ := le_add_of_nonneg_left (mul_nonneg hα1 hh1)

set_option maxHeartbeats 1600000 in
lemma be2_hsn (j : Fin 2) (c : ℕ → ℂ) (hc : ∀ n, ‖c n‖ ≤ 1) {t : ℝ} (ht : 0 < t) (v : ℕ) :
    Summable (fun n : ℕ+ => ‖be2_a j c t v n‖) := by
  have hc' : ∀ n : ℕ, ‖c n * ((jacobiSym (-(v : ℤ)) n : ℤ) : ℂ)‖ ≤ 1 := by
    intro n
    rw [norm_mul]
    calc ‖c n‖ * ‖((jacobiSym (-(v : ℤ)) n : ℤ) : ℂ)‖ ≤ 1 * 1 :=
          mul_le_mul (hc n) (be2_norm_jac_le _ _) (norm_nonneg _) zero_le_one
      _ = 1 := by norm_num
  have h := (own_summable_and_norm_gaussianTheta_le (j := j)
    (c := fun n : ℕ => c n * ((jacobiSym (-(v : ℤ)) n : ℤ) : ℂ)) hc' ht).1
  have h2 : Summable (fun n : ℕ+ => be2_a j c t v n) := h
  exact summable_norm_iff.2 h2

lemma be2_hsn' (j : Fin 2) (c : ℕ → ℂ) (hc : ∀ n, ‖c n‖ ≤ 1) {t : ℝ} (ht : 0 < t) (v : ℕ) :
    Summable (fun n : ℕ+ => ‖starRingEnd ℂ (be2_a j c t v n)‖) := by
  have h := be2_hsn j c hc ht v
  exact h.congr (fun n => (Complex.norm_conj _).symm)

set_option maxHeartbeats 1600000 in
lemma be2_hsq (j : Fin 2) (c : ℕ → ℂ) (hc : ∀ n, ‖c n‖ ≤ 1) {t : ℝ} (ht : 0 < t) (v : ℕ) :
    ((‖gaussianTheta j (fun n ↦ c n * (J(-v | n) : ℂ)) t‖ ^ 2 : ℝ) : ℂ)
      = ∑' p : ℕ+ × ℕ+, be2_a j c t v p.1 * starRingEnd ℂ (be2_a j c t v p.2) := by
  have hsn := be2_hsn j c hc ht v
  have hsn' := be2_hsn' j c hc ht v
  have h1 : ((‖gaussianTheta j (fun n ↦ c n * (J(-v | n) : ℂ)) t‖ ^ 2 : ℝ) : ℂ) =
      gaussianTheta j (fun n ↦ c n * (J(-v | n) : ℂ)) t *
        starRingEnd ℂ (gaussianTheta j (fun n ↦ c n * (J(-v | n) : ℂ)) t) := by
    rw [Complex.ofReal_pow]
    exact (Complex.mul_conj' _).symm
  have h2 : starRingEnd ℂ (∑' n : ℕ+, be2_a j c t v n) = ∑' n : ℕ+, starRingEnd ℂ (be2_a j c t v n) :=
    Complex.conj_tsum _
  rw [h1, be2_theta_eq j c t v, h2]
  exact tsum_mul_tsum_of_summable_norm hsn hsn'

set_option maxHeartbeats 1600000 in
/-- Développement du carré : somme finie en `v` échangée avec la série double. -/
lemma be2_expand (j : Fin 2) (c : ℕ → ℂ) (hc : ∀ n, ‖c n‖ ≤ 1) {t : ℝ} (ht : 0 < t) (X : ℕ) :
    ((∑ v ∈ Finset.Ioc 0 X, ‖gaussianTheta j (fun n ↦ c n * (J(-v | n) : ℂ)) t‖ ^ 2 : ℝ) : ℂ) =
      ∑' p : ℕ+ × ℕ+, ∑ v ∈ Finset.Ioc 0 X,
        be2_a j c t v p.1 * starRingEnd ℂ (be2_a j c t v p.2) := by
  have hsp : ∀ v : ℕ, Summable (fun p : ℕ+ × ℕ+ =>
      be2_a j c t v p.1 * starRingEnd ℂ (be2_a j c t v p.2)) :=
    fun v => summable_mul_of_summable_norm (be2_hsn j c hc ht v) (be2_hsn' j c hc ht v)
  rw [Complex.ofReal_sum]
  refine (Finset.sum_congr rfl (fun v _ => be2_hsq j c hc ht v)).trans ?_
  exact ((hasSum_sum (f := fun (v : ℕ) (p : ℕ+ × ℕ+) =>
    be2_a j c t v p.1 * starRingEnd ℂ (be2_a j c t v p.2)) (s := Finset.Ioc 0 X)
    (fun v _ => (hsp v).hasSum)).tsum_eq).symm

/-! ## La queue -/

lemma be2_tail_abs (f : ℕ → ℝ → ℝ) (hf0 : ∀ v t, 0 ≤ f v t) (X : ℕ) {r : ℝ} (H : ℝ → ℝ)
    (hH : IntegrableOn H (Ioi r)) (hpt : ∀ t ∈ Ioi r, ∑ v ∈ Finset.Ioc 0 X, f v t ≤ H t) :
    ∑ v ∈ Finset.Ioc 0 X, ∫ t in Ioi r, f v t ≤ ∫ t in Ioi r, H t := by
  classical
  have h1 : ∑ v ∈ Finset.Ioc 0 X, ∫ t in Ioi r, f v t =
      ∑ v ∈ (Finset.Ioc 0 X).filter (fun v => Integrable (f v) (volume.restrict (Ioi r))),
        ∫ t in Ioi r, f v t := by
    symm
    apply Finset.sum_filter_of_ne
    intro v _ hv
    by_contra hni
    exact hv (integral_undef hni)
  rw [h1]
  have h2 : ∑ v ∈ (Finset.Ioc 0 X).filter (fun v => Integrable (f v) (volume.restrict (Ioi r))),
        ∫ t in Ioi r, f v t =
      ∫ t in Ioi r, ∑ v ∈ (Finset.Ioc 0 X).filter
        (fun v => Integrable (f v) (volume.restrict (Ioi r))), f v t :=
    (integral_finsetSum _ (fun v hv => (Finset.mem_filter.1 hv).2)).symm
  rw [h2]
  refine integral_mono_of_nonneg ?_ hH ?_
  · exact Filter.Eventually.of_forall (fun t => Finset.sum_nonneg (fun v _ => hf0 v t))
  · refine ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => ?_)
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun v _ _ => hf0 v t)).trans (hpt t ht)

lemma be2_tail_pt {η : ℝ} {a : ℕ → ℝ} (ha : ∀ v, 0 ≤ a v) {X : ℕ} {T t C1 D : ℝ}
    (hX : (X : ℝ) ≤ T ^ 2) (ht0 : 0 < t) (hD0 : 0 ≤ D) (hDsq : D ^ 2 = C1)
    (hsq : ∑ v ∈ Finset.Ioc 0 X, a v ^ 2 ≤ C1 * (T ^ 2 * t ^ (-1 - 2 * η))) :
    ∑ v ∈ Finset.Ioc 0 X, a v / Real.sqrt t ≤ D * T ^ 2 * t ^ (-1 - η) := by
  have hcs : (∑ v ∈ Finset.Ioc 0 X, a v) ^ 2 ≤ (X : ℝ) * ∑ v ∈ Finset.Ioc 0 X, a v ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.Ioc 0 X) (f := a)
    simpa using h
  have hq0 : 0 ≤ t ^ (-1 - 2 * η) := Real.rpow_nonneg ht0.le _
  have hsum_nn : 0 ≤ ∑ v ∈ Finset.Ioc 0 X, a v ^ 2 := Finset.sum_nonneg (fun v _ => sq_nonneg _)
  have hS2 : (∑ v ∈ Finset.Ioc 0 X, a v) ^ 2 ≤ T ^ 2 * (C1 * (T ^ 2 * t ^ (-1 - 2 * η))) :=
    hcs.trans (mul_le_mul hX hsq hsum_nn (by positivity))
  have e : (t ^ (-(1 / 2) - η)) ^ 2 = t ^ (-1 - 2 * η) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
    congr 1
    push_cast
    ring
  have hE : (D * T ^ 2 * t ^ (-(1 / 2) - η)) ^ 2 = T ^ 2 * (C1 * (T ^ 2 * t ^ (-1 - 2 * η))) := by
    calc (D * T ^ 2 * t ^ (-(1 / 2) - η)) ^ 2
        = D ^ 2 * T ^ 2 * T ^ 2 * (t ^ (-(1 / 2) - η)) ^ 2 := by ring
      _ = _ := by rw [e, hDsq]; ring
  have hE0 : 0 ≤ D * T ^ 2 * t ^ (-(1 / 2) - η) := by positivity
  have hS0 : 0 ≤ ∑ v ∈ Finset.Ioc 0 X, a v := Finset.sum_nonneg (fun v _ => ha v)
  have hSE : ∑ v ∈ Finset.Ioc 0 X, a v ≤ D * T ^ 2 * t ^ (-(1 / 2) - η) := by
    by_contra hlt
    have hlt' := not_le.1 hlt
    nlinarith [mul_pos (sub_pos.2 hlt')
      (by linarith : 0 < (∑ v ∈ Finset.Ioc 0 X, a v) + D * T ^ 2 * t ^ (-(1 / 2) - η))]
  have hsqrt0 : 0 < Real.sqrt t := Real.sqrt_pos.2 ht0
  have hE_div : D * T ^ 2 * t ^ (-(1 / 2) - η) / Real.sqrt t = D * T ^ 2 * t ^ (-1 - η) := by
    rw [Real.sqrt_eq_rpow, mul_div_assoc, ← Real.rpow_sub ht0,
      show (-(1 / 2) - η - 1 / 2 : ℝ) = -1 - η by ring]
  calc ∑ v ∈ Finset.Ioc 0 X, a v / Real.sqrt t = (∑ v ∈ Finset.Ioc 0 X, a v) / Real.sqrt t :=
        (Finset.sum_div _ _ _).symm
    _ ≤ D * T ^ 2 * t ^ (-(1 / 2) - η) / Real.sqrt t := by gcongr
    _ = _ := hE_div

variable (j : Fin 2) {η : ℝ}

/-- Mean value estimate (Jutila). -/
theorem own_sum_sq_gaussianTheta_jacobiSym_le (hη : 0 < η) : ∃ C, ∀ T > (0 : ℝ), ∀ t ≥ T⁻¹,
    ∀ X : ℕ, X ≤ T ^ 2 → ∀ c : ℕ → ℂ, (∀ n, ‖c n‖ ≤ 1) → ∑ v ∈ Finset.Ioc 0 X,
    ‖gaussianTheta j (fun n ↦ c n * J(-v | n)) t‖ ^ 2 ≤ C * (T ^ 2 * t ^ (-1 - 2 * η)) := by
  obtain ⟨A1, hA1, hd1⟩ := be2_decay j (a := 1 / 2 + η) (by positivity)
  obtain ⟨A2, hA2, hd2⟩ := be2_decay j (a := 3 / 2 + η) (by positivity)
  have hs1 : Summable (be2_h1 η) := be2_summable_h1 hη
  have hs2 : Summable (be2_w (1 + η / 2)) := be2_summable_w (by linarith)
  refine ⟨A1 ^ 2 * (∑' p, be2_h1 η p) + 2 * (1 + 2 / η) * A2 ^ 2 * (∑' p, be2_w (1 + η / 2) p), ?_⟩
  intro T hT t ht X hX c hc
  have ht0 : 0 < t := lt_of_lt_of_le (inv_pos.2 hT) ht
  have hX' : (X : ℝ) ≤ T ^ 2 := hX
  have hBd : HasSum (fun p : ℕ+ × ℕ+ => T ^ 2 * (A1 ^ 2 * t ^ (-1 - 2 * η)) * be2_h1 η p +
      (2 * (1 + 2 / η) * A2 ^ 2 * t ^ (-3 - 2 * η)) * be2_w (1 + η / 2) p)
      (T ^ 2 * (A1 ^ 2 * t ^ (-1 - 2 * η)) * (∑' p, be2_h1 η p) +
        (2 * (1 + 2 / η) * A2 ^ 2 * t ^ (-3 - 2 * η)) * (∑' p, be2_w (1 + η / 2) p)) :=
    (hs1.hasSum.mul_left _).add (hs2.hasSum.mul_left _)
  have hnorm := tsum_of_norm_bounded hBd
    (fun p => be2_core hη j hA1 hA2 hd1 hd2 ht0 hX' c hc p)
  rw [← be2_expand j c hc ht0 X] at hnorm
  have hR0 : 0 ≤ ∑ v ∈ Finset.Ioc 0 X, ‖gaussianTheta j (fun n ↦ c n * (J(-v | n) : ℂ)) t‖ ^ 2 :=
    Finset.sum_nonneg (fun v _ => sq_nonneg _)
  rw [Complex.norm_real, Real.norm_of_nonneg hR0] at hnorm
  have hle : t ^ (-3 - 2 * η) ≤ T ^ 2 * t ^ (-1 - 2 * η) := by
    have e : t ^ (-3 - 2 * η) = (t ^ 2)⁻¹ * t ^ (-1 - 2 * η) := by
      rw [show (-3 - 2 * η : ℝ) = -2 + (-1 - 2 * η) by ring, Real.rpow_add ht0,
        Real.rpow_neg ht0.le, Real.rpow_two]
    rw [e]
    have h1 : (T⁻¹) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (inv_nonneg.2 hT.le) ht 2
    have h2 : (t ^ 2)⁻¹ ≤ T ^ 2 := by
      calc (t ^ 2)⁻¹ ≤ ((T⁻¹) ^ 2)⁻¹ := inv_anti₀ (by positivity) h1
        _ = T ^ 2 := by rw [inv_pow, inv_inv]
    exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg ht0.le _)
  have hS2 : 0 ≤ ∑' p, be2_w (1 + η / 2) p := tsum_nonneg (fun p => be2_w_nonneg _ p)
  have hk2 : 0 ≤ 2 * (1 + 2 / η) * A2 ^ 2 * (∑' p, be2_w (1 + η / 2) p) :=
    mul_nonneg (by positivity) hS2
  have h5 := mul_le_mul_of_nonneg_left hle hk2
  calc _ ≤ _ := hnorm
    _ ≤ _ := by nlinarith [h5]

/-- Tail integral estimate. -/
theorem own_sum_thetaTailIntegral_le (hη : 0 < η) : ∃ C, ∀ T > (0 : ℝ), ∀ X : ℕ, X ≤ T ^ 2 →
    ∀ c : ℕ → ℂ, (∀ n, ‖c n‖ ≤ 1) →
    ∑ v ∈ Finset.Ioc 0 X, thetaTailIntegral j (fun n ↦ c n * J(-v | n)) T⁻¹ ≤ C * T ^ (2 + η) := by
  obtain ⟨C0, hC0⟩ := own_sum_sq_gaussianTheta_jacobiSym_le j hη
  obtain ⟨C1, hC1nn, hC1⟩ : ∃ C1 : ℝ, 0 ≤ C1 ∧ C0 ≤ C1 := ⟨max C0 0, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨D, hD0, hDsq⟩ : ∃ D : ℝ, 0 ≤ D ∧ D ^ 2 = C1 :=
    ⟨Real.sqrt C1, Real.sqrt_nonneg _, Real.sq_sqrt hC1nn⟩
  refine ⟨D / η, ?_⟩
  intro T hT X hX c hc
  have hr0 : 0 < T⁻¹ := inv_pos.2 hT
  have hpt : ∀ t ∈ Ioi T⁻¹, ∑ v ∈ Finset.Ioc 0 X,
      (fun (v : ℕ) (t : ℝ) => ‖gaussianTheta j (fun n ↦ c n * (J(-v | n) : ℂ)) t‖ / Real.sqrt t) v t
      ≤ (fun t : ℝ => D * T ^ 2 * t ^ (-1 - η)) t := by
    intro t ht
    have ht' : T⁻¹ ≤ t := le_of_lt ht
    have ht0 : 0 < t := lt_trans hr0 ht
    have hsq := hC0 T hT t ht' X hX c hc
    have hq0 : 0 ≤ T ^ 2 * t ^ (-1 - 2 * η) := by positivity
    have hsq' : ∑ v ∈ Finset.Ioc 0 X, ‖gaussianTheta j (fun n ↦ c n * (J(-v | n) : ℂ)) t‖ ^ 2
        ≤ C1 * (T ^ 2 * t ^ (-1 - 2 * η)) :=
      hsq.trans (mul_le_mul_of_nonneg_right hC1 hq0)
    exact be2_tail_pt (η := η) (a := fun v => ‖gaussianTheta j (fun n ↦ c n * (J(-v | n) : ℂ)) t‖)
      (fun v => norm_nonneg _) hX ht0 hD0 hDsq hsq'
  have hH : IntegrableOn (fun t : ℝ => D * T ^ 2 * t ^ (-1 - η)) (Ioi T⁻¹) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) hr0).const_mul _
  have hmain := be2_tail_abs
    (fun (v : ℕ) (t : ℝ) => ‖gaussianTheta j (fun n ↦ c n * (J(-v | n) : ℂ)) t‖ / Real.sqrt t)
    (fun v t => div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) X
    (fun t : ℝ => D * T ^ 2 * t ^ (-1 - η)) hH hpt
  have hint : ∫ t in Ioi T⁻¹, D * T ^ 2 * t ^ (-1 - η) = D / η * T ^ (2 + η) := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hr0]
    have e : (-1 - η + 1 : ℝ) = -η := by ring
    rw [e, Real.inv_rpow hT.le, Real.rpow_neg hT.le, inv_inv, neg_div_neg_eq,
      Real.rpow_add hT, Real.rpow_two]
    ring
  exact hmain.trans (le_of_eq hint)

#print axioms RHClosure.own_sum_sq_gaussianTheta_jacobiSym_le
#print axioms RHClosure.own_sum_thetaTailIntegral_le

end RHClosure

assert_avoids RHClosure.own_sum_sq_gaussianTheta_jacobiSym_le : norm_mul_moebius_le_one quadTwist_apply quadTwist_ne_one prod_euler_factor_ne_zero exists_isPrimitive_changeLevel_eq norm_sum_jacobiSym_le sum_sq_gaussianTheta_jacobiSym_le sum_thetaTailIntegral_le norm_gaussSum_of_isPrimitive polya_vinogradov norm_gaussianMonomial_le summable_and_norm_gaussianTheta_le New.grh riemannHypothesis eventually_primeError_le_rpow
assert_avoids RHClosure.own_sum_thetaTailIntegral_le : norm_mul_moebius_le_one quadTwist_apply quadTwist_ne_one prod_euler_factor_ne_zero exists_isPrimitive_changeLevel_eq norm_sum_jacobiSym_le sum_sq_gaussianTheta_jacobiSym_le sum_thetaTailIntegral_le norm_gaussSum_of_isPrimitive polya_vinogradov norm_gaussianMonomial_le summable_and_norm_gaussianTheta_le New.grh riemannHypothesis eventually_primeError_le_rpow
