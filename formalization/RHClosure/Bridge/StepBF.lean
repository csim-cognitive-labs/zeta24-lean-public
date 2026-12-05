import Bridge.StepBD
import Bridge.StepBE2
import Bridge.StepAK
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# E505 (BF) : densité des zéros des tordues quadratiques (Jutila) et choix du premier `d`, par nos preuves

Les énoncés `own_zero_density_quadTwist` et `own_exists_entireL_quadTwist_ne_zero` sont ceux des théorèmes de même
nom (sans `own_`) du paquet externe GRH (Levent Alpöge avec Claude, Apache 2.0) ; ces théorèmes ne sont pas appelés,
aucun corps de preuve externe n'a été lu (seules les définitions `gaussianMonomial`, `gaussianTheta`,
`thetaTailIntegral`, `gaussianMellin`, `chiK`, `quadTwist`, `entireL` l'ont été).

Routes.
BF1 : arithmétique. Pour `d ≡ 7 [8]` premier et `n ≥ 1`, `(n/d) = J(-d | n)` (décomposition `n = 2^k m`, réciprocité
quadratique pour `m` impair). Valeurs de `quadTwist ψ d` en `n` et en `-1`.
BF2 : `quadTwist ψ d` est primitif de niveau `M d` si `ψ` est primitif de niveau `M` premier à `d` (conducteurs et
`conductor_mul_dvd_lcm_conductor`). `quadTwist (changeLevel f ψ) d = changeLevel (quadTwist ψ d)`, d'où
`entireL (quadTwist ξ d) s = 0 ⇒ L(quadTwist ψ d, s) = 0` (facteurs d'Euler non nuls).
BF3 : la revendication : un zéro `s` (`Re s ≥ 1/2 + 9 η`, `|Im s| ≤ y`) force soit `‖Γ_j(s)‖² ≤ C / T^{2η}` (trois lignes),
soit `T^{2η} < θ-queue(ψ J(-d|·)) + θ-queue(ψ μ J(-d|·))` ; avec la minoration de `|Γ_j|` sur le compact, la seconde
alternative a lieu pour `x` grand ; sommation sur `d ≤ x` par `own_sum_thetaTailIntegral_le`, `T² = M x`.
BF4 : choix du premier : si aucun `d` de la classe ne convient, les `d` premiers de la classe sont majorés par
`∑_ξ #bad_ξ = O(x^{1-η/2})`, ce qui contredit la divergence de `∑ Λ(p)/p` sur la classe (Mathlib, Dirichlet) via
`LSeriesSummable_of_sum_norm_bigO_and_nonneg`.
-/

open Filter Asymptotics Finset NumberTheorySymbols ArithmeticFunction.Moebius

namespace RHClosure

/-! ## Énoncé des trois lignes pour une constante donnée -/

/-- Énoncé de `own_three_lines_bound_of_LFunction_eq_zero` (StepBD) pour une constante `C` donnée. -/
abbrev bf_ThreeLines (j : Fin 2) (C : ℝ) : Prop :=
  ∀ {η T : ℝ} {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {s : ℂ}, 0 < η → χ.IsPrimitive →
  χ ≠ 1 → χ (-1) = (-1) ^ j.1 → 0 < T → (q : ℝ) ≤ T ^ 2 →
  thetaTailIntegral j (χ ·) T⁻¹ + thetaTailIntegral j (fun n ↦ χ n * μ n) T⁻¹ ≤ T ^ (2 * η) →
  χ.LFunction s = 0 → 1 / 2 + 9 * η ≤ s.re → s.re ≤ 1 →
  ‖gaussianMellin j s‖ ^ 2 ≤ C / T ^ (2 * η)

theorem bf_threeLines (j : Fin 2) : ∃ C, bf_ThreeLines j C :=
  own_three_lines_bound_of_LFunction_eq_zero j

/-! ## BF1 : arithmétique de `(n/d)` -/

lemma bf_leg_odd (d : ℕ) [Fact d.Prime] (hd4 : d % 4 = 3) {m : ℕ} (hm : Odd m) :
    legendreSym d (m : ℤ) = J(-(d : ℤ) | m) := by
  have hd2 : Odd d := Nat.odd_iff.2 (Nat.odd_of_mod_four_eq_three hd4)
  have hl := jacobiSym.legendreSym.to_jacobiSym d (m : ℤ)
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hm) with h1 | h3
  · rw [jacobiSym.neg _ hm, ZMod.χ₄_nat_one_mod_four h1,
      jacobiSym.quadratic_reciprocity_one_mod_four' hd2 h1, one_mul, hl]
  · rw [jacobiSym.neg _ hm, ZMod.χ₄_nat_three_mod_four h3,
      jacobiSym.quadratic_reciprocity_three_mod_four hd4 h3, hl]
    ring

lemma bf_leg_eq_jacobi (d : ℕ) [Fact d.Prime] (hd : d % 8 = 7) {n : ℕ} (hn : n ≠ 0) :
    legendreSym d (n : ℤ) = J(-(d : ℤ) | n) := by
  have hd4 : d % 4 = 3 := by omega
  have hd2 : d ≠ 2 := by omega
  have hd2' : d % 2 = 1 := by omega
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn
  have hm0 : m ≠ 0 := (Odd.pos hm).ne'
  have h2 : legendreSym d 2 = 1 := by
    rw [legendreSym.at_two (p := d) hd2, ZMod.χ₈_nat_eq_if_mod_eight]
    simp [hd, hd2']
  have hpow : ∀ k : ℕ, legendreSym d ((2 : ℤ) ^ k) = 1 := by
    intro k
    induction k with
    | zero => first | simpa using legendreSym.at_one (p := d) | simp [legendreSym]
    | succ k ih => rw [pow_succ, legendreSym.mul, ih, h2, mul_one]
  have hJ2 : J(-(d : ℤ) | 2) = 1 := by
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [← jacobiSym.legendreSym.to_jacobiSym 2]
    have h1 : (d : ZMod 2) = 1 := by
      have := (ZMod.natCast_eq_natCast_iff' d 1 2).2 (by omega)
      simpa using this
    have h3 : ((-(d : ℤ) : ℤ) : ZMod 2) = 1 := by
      push_cast
      rw [h1]
      first | decide | exact CharTwo.neg_eq 1 | simp
    first
      | (unfold legendreSym; rw [h3]; exact MulChar.map_one _)
      | simp [legendreSym, h3]
  have h2k : J(-(d : ℤ) | 2 ^ k) = 1 := by rw [jacobiSym.pow_right, hJ2, one_pow]
  push_cast
  rw [legendreSym.mul, hpow, one_mul,
    jacobiSym.mul_right' _ (pow_ne_zero k two_ne_zero) hm0, h2k, one_mul]
  exact bf_leg_odd d hd4 hm

/-- La valeur de `quadTwist ψ d` en un entier `n ≥ 1`. -/
lemma bf_coeff {M : ℕ} [NeZero M] (ψ : DirichletCharacter ℂ M) (d : ℕ) [Fact d.Prime]
    (hd : d % 8 = 7) {n : ℕ} (hn : n ≠ 0) :
    quadTwist ψ d (n : ZMod (M * d)) = ψ (n : ZMod M) * ((J(-(d : ℤ) | n) : ℤ) : ℂ) := by
  have h := own_quadTwist_apply ψ d (n : ℤ)
  simp only [Int.cast_natCast] at h
  rw [h, bf_leg_eq_jacobi d hd hn]

/-- La valeur de `quadTwist ψ d` en `-1`. -/
lemma bf_parity {M : ℕ} [NeZero M] (ψ : DirichletCharacter ℂ M) (d : ℕ) [Fact d.Prime]
    (hd : d % 8 = 7) : quadTwist ψ d (-1 : ZMod (M * d)) = - ψ (-1 : ZMod M) := by
  have h := own_quadTwist_apply ψ d (-1 : ℤ)
  have hl : legendreSym d (-1) = -1 := by
    rw [legendreSym.at_neg_one (p := d) (by omega)]
    exact ZMod.χ₄_nat_three_mod_four (by omega)
  simp only [Int.cast_neg, Int.cast_one, hl] at h
  rw [h]
  ring

/-- Égalité des intégrales de queue pour des coefficients égaux en `n ≠ 0`. -/
lemma bf_tail_congr (j : Fin 2) {c c' : ℕ → ℂ} (h : ∀ n : ℕ, n ≠ 0 → c n = c' n) (r : ℝ) :
    thetaTailIntegral j c r = thetaTailIntegral j c' r := by
  have hg : ∀ t : ℝ, gaussianTheta j c t = gaussianTheta j c' t := by
    intro t
    unfold gaussianTheta
    refine tsum_congr (fun n => ?_)
    rw [h (n : ℕ) n.pos.ne']
  first
    | simp only [thetaTailIntegral, hg]
    | (unfold thetaTailIntegral; simp only [hg])

/-! ## BF2 : primitivité de `quadTwist ψ d` -/

/-- Le caractère de Legendre `(·/d)` de niveau `d`, à valeurs complexes. -/
noncomputable def bf_eps (d : ℕ) [Fact d.Prime] : DirichletCharacter ℂ d :=
  (chiK d).ringHomComp (algebraMap ℤ ℂ)

lemma bf_quadTwist_eq {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (d : ℕ) [Fact d.Prime] :
    quadTwist χ d = DirichletCharacter.changeLevel (Nat.dvd_mul_right N d) χ *
      DirichletCharacter.changeLevel (Nat.dvd_mul_left d N) (bf_eps d) := rfl

lemma bf_eps_ne_one (d : ℕ) [Fact d.Prime] (hd : d ≠ 2) : bf_eps d ≠ 1 := by
  intro h
  haveI : NeZero d := ⟨(Fact.out : d.Prime).ne_zero⟩
  apply own_quadTwist_ne_one (1 : DirichletCharacter ℂ 1) d hd (Nat.coprime_one_left d)
  rw [bf_quadTwist_eq, h]
  simp

lemma bf_conductor_eps (d : ℕ) [Fact d.Prime] (hd : d ≠ 2) : (bf_eps d).conductor = d := by
  haveI : NeZero d := ⟨(Fact.out : d.Prime).ne_zero⟩
  have hne := bf_eps_ne_one d hd
  have hdvd := DirichletCharacter.conductor_dvd_level (χ := bf_eps d)
  rcases (Nat.dvd_prime (Fact.out : d.Prime)).1 hdvd with h1 | h2
  · exact absurd ((DirichletCharacter.eq_one_iff_conductor_eq_one (χ := bf_eps d)).2 h1) hne
  · exact h2

lemma bf_primitive {M : ℕ} [NeZero M] (ψ : DirichletCharacter ℂ M) (hψ : ψ.IsPrimitive) (d : ℕ)
    [Fact d.Prime] (hd : d ≠ 2) (hMd : M.Coprime d) : (quadTwist ψ d).IsPrimitive := by
  haveI : NeZero d := ⟨(Fact.out : d.Prime).ne_zero⟩
  obtain ⟨ψ', hψ'⟩ : ∃ ψ' : DirichletCharacter ℂ (M * d),
      ψ' = DirichletCharacter.changeLevel (Nat.dvd_mul_right M d) ψ := ⟨_, rfl⟩
  obtain ⟨ε', hε'⟩ : ∃ ε' : DirichletCharacter ℂ (M * d),
      ε' = DirichletCharacter.changeLevel (Nat.dvd_mul_left d M) (bf_eps d) := ⟨_, rfl⟩
  have hc1 : ψ'.conductor = M := by
    rw [hψ', DirichletCharacter.conductor_changeLevel]
    exact hψ
  have hc2 : ε'.conductor = d := by
    rw [hε', DirichletCharacter.conductor_changeLevel]
    exact bf_conductor_eps d hd
  have hχ : quadTwist ψ d = ψ' * ε' := by
    rw [hψ', hε']
    exact bf_quadTwist_eq ψ d
  have hcd : (quadTwist ψ d).conductor ∣ M * d :=
    DirichletCharacter.conductor_dvd_level (χ := quadTwist ψ d)
  have hε'eq : ε' = quadTwist ψ d * ψ'⁻¹ := by
    first
      | (rw [hχ, mul_comm ψ' ε', mul_assoc, mul_inv_cancel, mul_one])
      | (rw [hχ]; simp [mul_comm, mul_left_comm, mul_assoc])
  have hψ'eq : ψ' = quadTwist ψ d * ε'⁻¹ := by
    first
      | (rw [hχ, mul_assoc, mul_inv_cancel, mul_one])
      | (rw [hχ]; simp [mul_comm, mul_left_comm, mul_assoc])
  have hd1 : d ∣ (quadTwist ψ d).conductor.lcm M := by
    have h := DirichletCharacter.conductor_mul_dvd_lcm_conductor (quadTwist ψ d) ψ'⁻¹
    rw [← hε'eq, DirichletCharacter.conductor_inv, hc1, hc2] at h
    exact h
  have hd2 : d ∣ (quadTwist ψ d).conductor := by
    have h3 : d ∣ (quadTwist ψ d).conductor * M :=
      hd1.trans (Nat.lcm_dvd (Nat.dvd_mul_right _ _) (Nat.dvd_mul_left _ _))
    rcases (Nat.Prime.dvd_mul (Fact.out : d.Prime)).1 h3 with h | h
    · exact h
    · exact absurd h ((Nat.Prime.coprime_iff_not_dvd (Fact.out : d.Prime)).1 hMd.symm)
  have hM1 : M ∣ (quadTwist ψ d).conductor.lcm d := by
    have h := DirichletCharacter.conductor_mul_dvd_lcm_conductor (quadTwist ψ d) ε'⁻¹
    rw [← hψ'eq, DirichletCharacter.conductor_inv, hc1, hc2] at h
    exact h
  have hM2 : M ∣ (quadTwist ψ d).conductor := by
    have h3 : M ∣ (quadTwist ψ d).conductor * d :=
      hM1.trans (Nat.lcm_dvd (Nat.dvd_mul_right _ _) (Nat.dvd_mul_left _ _))
    exact hMd.dvd_of_dvd_mul_right h3
  have hMd2 : M * d ∣ (quadTwist ψ d).conductor := Nat.Coprime.mul_dvd_of_dvd_of_dvd hMd hM2 hd2
  show (quadTwist ψ d).conductor = M * d
  exact Nat.dvd_antisymm hcd hMd2

lemma bf_quadTwist_changeLevel {N M : ℕ} [NeZero N] [NeZero M] (f : M ∣ N)
    (ψ : DirichletCharacter ℂ M) (d : ℕ) [Fact d.Prime] :
    quadTwist (DirichletCharacter.changeLevel f ψ) d =
      DirichletCharacter.changeLevel (mul_dvd_mul_right f d) (quadTwist ψ d) := by
  first
    | (rw [bf_quadTwist_eq, bf_quadTwist_eq, map_mul, ← DirichletCharacter.changeLevel_trans,
        ← DirichletCharacter.changeLevel_trans, ← DirichletCharacter.changeLevel_trans])
    | (simp only [bf_quadTwist_eq, map_mul, ← DirichletCharacter.changeLevel_trans])

lemma bf_L_zero {N M : ℕ} [NeZero N] [NeZero M] (f : M ∣ N) (ψ : DirichletCharacter ℂ M) (d : ℕ)
    [Fact d.Prime] (hd : d ≠ 2) (hN : N.Coprime d) (hM : M.Coprime d) {s : ℂ} (hs : s.re ≠ 0)
    (h : entireL (quadTwist (DirichletCharacter.changeLevel f ψ) d) s = 0) :
    (quadTwist ψ d).LFunction s = 0 := by
  haveI : NeZero d := ⟨(Fact.out : d.Prime).ne_zero⟩
  have hne : quadTwist (DirichletCharacter.changeLevel f ψ) d ≠ 1 :=
    own_quadTwist_ne_one _ d hd hN
  have hne' : quadTwist ψ d ≠ 1 := own_quadTwist_ne_one ψ d hd hM
  unfold entireL at h
  rw [if_neg hne, bf_quadTwist_changeLevel f ψ d,
    DirichletCharacter.LFunction_changeLevel (mul_dvd_mul_right f d) (quadTwist ψ d)
      (Or.inl hne')] at h
  rcases mul_eq_zero.1 h with h1 | h1
  · exact h1
  · exact absurd h1 (own_prod_euler_factor_ne_zero (quadTwist ψ d) hs)

/-! ## BF3 : la revendication et la densité -/

/-- La somme des deux intégrales de queue associée à `d`. -/
noncomputable def bfF {M : ℕ} (ψ : DirichletCharacter ℂ M) (j : Fin 2) (T : ℝ) (v : ℕ) : ℝ :=
  thetaTailIntegral j (fun n : ℕ => ψ (n : ZMod M) * ((J(-(v : ℤ) | n) : ℤ) : ℂ)) T⁻¹ +
  thetaTailIntegral j
    (fun n : ℕ => (ψ (n : ZMod M) * ((μ n : ℤ) : ℂ)) * ((J(-(v : ℤ) | n) : ℤ) : ℂ)) T⁻¹

lemma bfF_nonneg {M : ℕ} (ψ : DirichletCharacter ℂ M) (j : Fin 2) (T : ℝ) (v : ℕ) :
    0 ≤ bfF ψ j T v :=
  add_nonneg (bd_tail_nonneg _ _) (bd_tail_nonneg _ _)

lemma bf_claim {M : ℕ} [NeZero M] (ψ : DirichletCharacter ℂ M) (hψ : ψ.IsPrimitive) (j : Fin 2)
    (hj : ψ (-1) = -(-1) ^ j.1) {C : ℝ} (hC : bf_ThreeLines j C) {η : ℝ} (hη : 0 < η)
    (d : ℕ) [Fact d.Prime] (hd : d % 8 = 7) (hMd : M.Coprime d) {T : ℝ} (hT : 0 < T)
    (hdT : ((M * d : ℕ) : ℝ) ≤ T ^ 2) {s : ℂ} (hs1 : 1 / 2 + 9 * η ≤ s.re) (hs2 : s.re ≤ 1)
    (hL : (quadTwist ψ d).LFunction s = 0) :
    ‖gaussianMellin j s‖ ^ 2 ≤ C / T ^ (2 * η) ∨ T ^ (2 * η) < bfF ψ j T d := by
  haveI : NeZero d := ⟨(Fact.out : d.Prime).ne_zero⟩
  have hd2 : d ≠ 2 := by omega
  by_cases h : bfF ψ j T d ≤ T ^ (2 * η)
  · left
    have e1 : thetaTailIntegral j (fun n : ℕ => (quadTwist ψ d) (n : ZMod (M * d))) T⁻¹ =
        thetaTailIntegral j (fun n : ℕ => ψ (n : ZMod M) * ((J(-(d : ℤ) | n) : ℤ) : ℂ)) T⁻¹ :=
      bf_tail_congr j (fun n hn => bf_coeff ψ d hd hn) _
    have e2 : thetaTailIntegral j
        (fun n : ℕ => (quadTwist ψ d) (n : ZMod (M * d)) * ((μ n : ℤ) : ℂ)) T⁻¹ =
        thetaTailIntegral j
          (fun n : ℕ => (ψ (n : ZMod M) * ((μ n : ℤ) : ℂ)) * ((J(-(d : ℤ) | n) : ℤ) : ℂ)) T⁻¹ :=
      bf_tail_congr j (fun n hn => by rw [bf_coeff ψ d hd hn]; ring) _
    have h' : thetaTailIntegral j
        (fun n : ℕ => ψ (n : ZMod M) * ((J(-(d : ℤ) | n) : ℤ) : ℂ)) T⁻¹ +
        thetaTailIntegral j
          (fun n : ℕ => (ψ (n : ZMod M) * ((μ n : ℤ) : ℂ)) * ((J(-(d : ℤ) | n) : ℤ) : ℂ)) T⁻¹
        ≤ T ^ (2 * η) := h
    refine hC (χ := quadTwist ψ d) hη (bf_primitive ψ hψ d hd2 hMd)
      (own_quadTwist_ne_one ψ d hd2 hMd) ?_ hT hdT ?_ hL hs1 hs2
    · rw [bf_parity ψ d hd, hj]
      ring
    · first
        | (rw [e1, e2]; exact h')
        | (linarith [h', e1, e2])
  · right
    exact not_le.1 h

open Classical in
/-- Les `d ≤ x` premiers, `≡ 7 [8]`, premiers au niveau, ayant un zéro tordu dans le rectangle. -/
noncomputable def bfBad {N : ℕ} [NeZero N] (ξ : DirichletCharacter ℂ N) (η y : ℝ) (x : ℕ) :
    Finset ℕ :=
  {d ∈ Finset.Ioc 0 x | ∃ _ : Fact d.Prime, d % 8 = 7 ∧ N.Coprime d ∧
    ∃ s : ℂ, 1 / 2 + 9 * η ≤ s.re ∧ |s.im| ≤ y ∧ entireL (quadTwist ξ d) s = 0}

theorem bf_density {N M : ℕ} [NeZero N] [NeZero M] (f : M ∣ N) (ψ : DirichletCharacter ℂ M)
    (hψ : ψ.IsPrimitive) {η : ℝ} (hη : 0 < η) (y : ℝ) :
    (fun x : ℕ ↦ ((bfBad (DirichletCharacter.changeLevel f ψ) η y x).card : ℝ))
      =O[atTop] fun x : ℕ ↦ (x : ℝ) ^ (1 - η / 2) := by
  obtain ⟨j, hj⟩ : ∃ j : Fin 2, ψ (-1) = -(-1) ^ j.1 := by
    rcases ψ.even_or_odd with he | ho
    · have he' : ψ (-1) = 1 := he
      exact ⟨1, by simp [he']⟩
    · have ho' : ψ (-1) = -1 := ho
      exact ⟨0, by simp [ho']⟩
  obtain ⟨C₃, hC₃⟩ := bf_threeLines j
  obtain ⟨c, hc, hcK⟩ : ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 1 → |s.im| ≤ y →
      c ≤ ‖gaussianMellin j s‖ := by
    have hK : IsCompact (Complex.reProdIm (Set.Icc (1 / 2 : ℝ) 1) (Set.Icc (-y) y)) :=
      Metric.isCompact_of_isClosed_isBounded (isClosed_Icc.reProdIm isClosed_Icc)
        ((Metric.isBounded_Icc _ _).reProdIm (Metric.isBounded_Icc _ _))
    obtain ⟨c, hc, hcK⟩ := own_exists_pos_le_norm_gaussianMellin (j := j) hK (fun s hs => by
      have hs' := Complex.mem_reProdIm.1 hs
      have h1 : 1 / 2 ≤ s.re := (Set.mem_Icc.1 hs'.1).1
      show 0 < s.re
      linarith)
    refine ⟨c, hc, fun s h1 h2 h3 => hcK s ?_⟩
    have h4 := abs_le.1 h3
    exact Complex.mem_reProdIm.2 ⟨Set.mem_Icc.2 ⟨h1, h2⟩, Set.mem_Icc.2 ⟨h4.1, h4.2⟩⟩
  obtain ⟨C₁, hC₁⟩ := own_sum_thetaTailIntegral_le j hη
  have hxη := ((tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop).eventually_gt_atTop
    (C₃ / c ^ 2)
  refine Asymptotics.IsBigO.of_bound (2 * C₁ * (M : ℝ) ^ (1 - η / 2)) ?_
  filter_upwards [hxη, Filter.eventually_ge_atTop 1] with x hx1 hx2
  have hx1' : C₃ / c ^ 2 < (x : ℝ) ^ η := hx1
  have hx0 : (1 : ℝ) ≤ x := by exact_mod_cast hx2
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne M)
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (M : ℝ) * x := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by
    have := mul_le_mul hM1 hx0 zero_le_one (by linarith : (0 : ℝ) ≤ M)
    rw [hA]
    linarith
  have hA0 : 0 < A := by linarith
  have hxA : (x : ℝ) ≤ A := by
    rw [hA]
    nlinarith [mul_nonneg (sub_nonneg.2 hM1) (by linarith : (0 : ℝ) ≤ x)]
  obtain ⟨T, hT0, hT2, hTe, hTe2⟩ : ∃ T : ℝ, 0 < T ∧ T ^ 2 = A ∧ T ^ (2 * η) = A ^ η ∧
      T ^ (2 + η) = A ^ (1 + η / 2) := by
    refine ⟨Real.sqrt A, Real.sqrt_pos.2 hA0, Real.sq_sqrt hA0.le, ?_, ?_⟩
    · rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hA0.le]
      congr 1
      ring
    · rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hA0.le]
      congr 1
      ring
  have hApos : 0 < A ^ η := Real.rpow_pos_of_pos hA0 _
  have hbad : ∀ d ∈ bfBad (DirichletCharacter.changeLevel f ψ) η y x, A ^ η < bfF ψ j T d := by
    intro d hd
    obtain ⟨hdI, hfact, hd8, hcop, s, hs1, hs2, hz⟩ := Finset.mem_filter.1 hd
    obtain ⟨hd0, hdx⟩ := Finset.mem_Ioc.1 hdI
    haveI := hfact
    have hd2 : d ≠ 2 := by omega
    have hMd : M.Coprime d := Nat.Coprime.coprime_dvd_left f hcop
    have hpos : (0 : ℝ) < 1 / 2 + 9 * η := by positivity
    have hsre : 0 < s.re := by linarith
    have hlt1 : s.re ≤ 1 := by
      by_contra hcon
      exact own_entireL_ne_zero_of_one_le_re _ (le_of_lt (not_le.1 hcon)) hz
    have hL := bf_L_zero f ψ d hd2 hcop hMd hsre.ne' hz
    have hdT : ((M * d : ℕ) : ℝ) ≤ T ^ 2 := by
      rw [hT2, hA]
      push_cast
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hdx) (Nat.cast_nonneg M)
    rcases bf_claim ψ hψ j hj hC₃ hη d hd8 hMd hT0 hdT hs1 hlt1 hL with h | h
    · exfalso
      have hsK := hcK s (by linarith) hlt1 hs2
      have h1 : c ^ 2 ≤ ‖gaussianMellin j s‖ ^ 2 := pow_le_pow_left₀ hc.le hsK 2
      have h2 : C₃ < (x : ℝ) ^ η * c ^ 2 := (div_lt_iff₀ (pow_pos hc 2)).1 hx1'
      have h2' : (x : ℝ) ^ η ≤ A ^ η := Real.rpow_le_rpow (by linarith) hxA hη.le
      have h2'' : C₃ < c ^ 2 * A ^ η :=
        calc C₃ < (x : ℝ) ^ η * c ^ 2 := h2
          _ ≤ A ^ η * c ^ 2 := mul_le_mul_of_nonneg_right h2' (sq_nonneg c)
          _ = c ^ 2 * A ^ η := mul_comm _ _
      have h3 : C₃ / A ^ η < c ^ 2 := (div_lt_iff₀ hApos).2 h2''
      rw [hTe] at h
      linarith
    · rwa [hTe] at h
  have hsub : bfBad (DirichletCharacter.changeLevel f ψ) η y x ⊆ Finset.Ioc 0 x :=
    fun d hd => (Finset.mem_filter.1 hd).1
  have hsum : ∑ v ∈ Finset.Ioc 0 x, bfF ψ j T v ≤ 2 * (C₁ * T ^ (2 + η)) := by
    have hxT : (x : ℝ) ≤ T ^ 2 := by
      rw [hT2]
      exact hxA
    have h1 := hC₁ T hT0 x hxT (fun n : ℕ => ψ (n : ZMod M))
      (fun n => DirichletCharacter.norm_le_one ψ _)
    have h2 := hC₁ T hT0 x hxT (fun n : ℕ => ψ (n : ZMod M) * ((μ n : ℤ) : ℂ))
      (fun n => own_norm_mul_moebius_le_one ψ n)
    have h3 : ∑ v ∈ Finset.Ioc 0 x, bfF ψ j T v =
        ∑ v ∈ Finset.Ioc 0 x, thetaTailIntegral j
          (fun n : ℕ => ψ (n : ZMod M) * ((J(-(v : ℤ) | n) : ℤ) : ℂ)) T⁻¹ +
        ∑ v ∈ Finset.Ioc 0 x, thetaTailIntegral j
          (fun n : ℕ => (ψ (n : ZMod M) * ((μ n : ℤ) : ℂ)) * ((J(-(v : ℤ) | n) : ℤ) : ℂ)) T⁻¹ := by
      simp only [bfF, Finset.sum_add_distrib]
    rw [h3]
    calc _ ≤ C₁ * T ^ (2 + η) + C₁ * T ^ (2 + η) := add_le_add h1 h2
      _ = 2 * (C₁ * T ^ (2 + η)) := by ring
  have hcard : ((bfBad (DirichletCharacter.changeLevel f ψ) η y x).card : ℝ) * A ^ η ≤
      ∑ v ∈ Finset.Ioc 0 x, bfF ψ j T v := by
    calc ((bfBad (DirichletCharacter.changeLevel f ψ) η y x).card : ℝ) * A ^ η
        = ∑ _d ∈ bfBad (DirichletCharacter.changeLevel f ψ) η y x, A ^ η := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ d ∈ bfBad (DirichletCharacter.changeLevel f ψ) η y x, bfF ψ j T d :=
          Finset.sum_le_sum (fun d hd => (hbad d hd).le)
      _ ≤ ∑ v ∈ Finset.Ioc 0 x, bfF ψ j T v :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => bfF_nonneg ψ j T v)
  have hmain : ((bfBad (DirichletCharacter.changeLevel f ψ) η y x).card : ℝ) ≤
      2 * C₁ * A ^ (1 - η / 2) := by
    have h1 := hcard.trans hsum
    rw [hTe2] at h1
    have e : A ^ (1 + η / 2) = A ^ (1 - η / 2) * A ^ η := by
      rw [← Real.rpow_add hA0]
      congr 1
      ring
    have h2 : ((bfBad (DirichletCharacter.changeLevel f ψ) η y x).card : ℝ) * A ^ η ≤
        (2 * C₁ * A ^ (1 - η / 2)) * A ^ η := by
      calc _ ≤ 2 * (C₁ * A ^ (1 + η / 2)) := h1
        _ = (2 * C₁ * A ^ (1 - η / 2)) * A ^ η := by rw [e]; ring
    exact le_of_mul_le_mul_right h2 hApos
  have h4 : A ^ (1 - η / 2) = (M : ℝ) ^ (1 - η / 2) * (x : ℝ) ^ (1 - η / 2) := by
    rw [hA]
    exact Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  calc _ ≤ 2 * C₁ * A ^ (1 - η / 2) := hmain
    _ = _ := by rw [h4]; ring

/-! ## Énoncé 1 : densité des zéros (Jutila) -/

open Classical in
/-- Zero-density bound for quadratic twists (Jutila). -/
theorem own_zero_density_quadTwist {N : ℕ} [NeZero N] (ξ : DirichletCharacter ℂ N) {η : ℝ}
    (hη : 0 < η) (y : ℝ) :
    (fun x : ℕ ↦ (#{d ∈ Finset.Ioc 0 x | ∃ _ : Fact d.Prime, d % 8 = 7 ∧ N.Coprime d ∧
      ∃ s : ℂ, 1 / 2 + 9 * η ≤ s.re ∧ |s.im| ≤ y ∧ entireL (quadTwist ξ d) s = 0} : ℝ))
    =O[Filter.atTop] fun x ↦ (x : ℝ) ^ (1 - η / 2) := by
  obtain ⟨M, f, ψ, hM, hψ, rfl⟩ := own_exists_isPrimitive_changeLevel_eq ξ
  haveI := hM
  exact bf_density f ψ hψ hη y

/-! ## BF4 : choix du premier `d` -/

lemma bf_f_le {N : ℕ} (a : ZMod N) {k n : ℕ} (hk : k ≤ n) :
    (if k.Prime then ArithmeticFunction.vonMangoldt.residueClass a k else 0) ≤
      if (k.Prime ∧ (k : ZMod N) = a) then Real.log n else 0 := by
  classical
  by_cases hp : k.Prime
  · by_cases hka : (k : ZMod N) = a
    · have h1 : ArithmeticFunction.vonMangoldt.residueClass a k = Real.log k := by
        simp [ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_apply, hka,
          ArithmeticFunction.vonMangoldt_apply_prime hp]
      rw [if_pos hp, if_pos (show k.Prime ∧ (k : ZMod N) = a from ⟨hp, hka⟩), h1]
      exact Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hk)
    · have h1 : ArithmeticFunction.vonMangoldt.residueClass a k = 0 := by
        simp [ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_apply, hka]
      rw [if_pos hp, h1, if_neg (show ¬ (k.Prime ∧ (k : ZMod N) = a) from fun h => hka h.2)]
  · rw [if_neg hp, if_neg (show ¬ (k.Prime ∧ (k : ZMod N) = a) from fun h => hp h.1)]

lemma bf_S_le {N : ℕ} (a : ZMod N) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, (if k.Prime then ArithmeticFunction.vonMangoldt.residueClass a k else 0))
      ≤ (((Finset.Icc 1 n).filter (fun k : ℕ => k.Prime ∧ (k : ZMod N) = a)).card : ℝ) * Real.log n := by
  classical
  calc (∑ k ∈ Finset.Icc 1 n,
        (if k.Prime then ArithmeticFunction.vonMangoldt.residueClass a k else 0))
      ≤ ∑ k ∈ Finset.Icc 1 n, (if (k.Prime ∧ (k : ZMod N) = a) then Real.log n else 0) :=
        Finset.sum_le_sum (fun k hk => bf_f_le a (Finset.mem_Icc.1 hk).2)
    _ = (((Finset.Icc 1 n).filter (fun k : ℕ => k.Prime ∧ (k : ZMod N) = a)).card : ℝ) * Real.log n := by
        first
          | rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          | simp [Finset.sum_ite]

/-- Zero-density bound ⇒ existence of a good prime in the class. -/
theorem own_exists_entireL_quadTwist_ne_zero {N : ℕ} [NeZero N] {β : ℝ} (y : ℝ) {a : ZMod N}
    (hβ : 1 / 2 < β) (ha : IsUnit a)
    (H : ∀ d : Nat.Primes, (d : ZMod N) = a → d.1 % 8 = 7 ∧ N.Coprime d) :
    ∃ d : Nat.Primes, (d : ZMod N) = a ∧ ∀ (ξ : DirichletCharacter ℂ N) (s : ℂ),
      β ≤ s.re → |s.im| ≤ y → entireL (quadTwist ξ d) s ≠ 0 := by
  classical
  by_contra hno
  have hno' : ∀ d : Nat.Primes, (d : ZMod N) = a → ∃ (ξ : DirichletCharacter ℂ N) (s : ℂ),
      β ≤ s.re ∧ |s.im| ≤ y ∧ entireL (quadTwist ξ d) s = 0 := by
    intro d hd
    by_contra hcon
    apply hno
    exact ⟨d, hd, fun ξ s h1 h2 h3 => hcon ⟨ξ, s, h1, h2, h3⟩⟩
  obtain ⟨η, hη, hη1, hηβ⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ 9 * η ≤ β - 1 / 2 := by
    refine ⟨min ((β - 1 / 2) / 9) 1, lt_min (by linarith) one_pos, min_le_right _ _, ?_⟩
    have := min_le_left ((β - 1 / 2) / 9) 1
    linarith
  have hbig : ∀ ξ : DirichletCharacter ℂ N, (fun x : ℕ => ((bfBad ξ η y x).card : ℝ))
      =O[atTop] fun x : ℕ => (x : ℝ) ^ (1 - η / 2) := by
    intro ξ
    exact own_zero_density_quadTwist ξ hη y
  choose B hB using fun ξ : DirichletCharacter ℂ N => (hbig ξ).bound
  have hall : ∀ᶠ x : ℕ in atTop, ∀ ξ : DirichletCharacter ℂ N,
      ‖((bfBad ξ η y x).card : ℝ)‖ ≤ B ξ * ‖(x : ℝ) ^ (1 - η / 2)‖ :=
    Filter.eventually_all.2 hB
  have hpi : ∀ᶠ x : ℕ in atTop,
      (((Finset.Icc 1 x).filter (fun k : ℕ => k.Prime ∧ (k : ZMod N) = a)).card : ℝ) ≤
        (∑ ξ, B ξ) * (x : ℝ) ^ (1 - η / 2) := by
    filter_upwards [hall] with x hx
    have hsubset : (Finset.Icc 1 x).filter (fun k : ℕ => k.Prime ∧ (k : ZMod N) = a) ⊆
        Finset.univ.biUnion (fun ξ : DirichletCharacter ℂ N => bfBad ξ η y x) := by
      intro p hp
      obtain ⟨hpI, hpp, hpa⟩ := Finset.mem_filter.1 hp
      obtain ⟨hp1, hpx⟩ := Finset.mem_Icc.1 hpI
      obtain ⟨ξ, s, hs1, hs2, hz⟩ := hno' ⟨p, hpp⟩ hpa
      obtain ⟨h8, hcop⟩ := H ⟨p, hpp⟩ hpa
      rw [Finset.mem_biUnion]
      refine ⟨ξ, Finset.mem_univ _, ?_⟩
      refine Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨hp1, hpx⟩, ⟨⟨hpp⟩, h8, hcop, s, ?_, hs2, hz⟩⟩
      linarith
    have h1 : ((Finset.Icc 1 x).filter (fun k : ℕ => k.Prime ∧ (k : ZMod N) = a)).card ≤
        ∑ ξ : DirichletCharacter ℂ N, (bfBad ξ η y x).card :=
      (Finset.card_le_card hsubset).trans Finset.card_biUnion_le
    have h2 : (((Finset.Icc 1 x).filter (fun k : ℕ => k.Prime ∧ (k : ZMod N) = a)).card : ℝ) ≤
        ∑ ξ : DirichletCharacter ℂ N, ((bfBad ξ η y x).card : ℝ) := by
      exact_mod_cast h1
    calc _ ≤ ∑ ξ : DirichletCharacter ℂ N, ((bfBad ξ η y x).card : ℝ) := h2
      _ ≤ ∑ ξ : DirichletCharacter ℂ N, B ξ * ‖(x : ℝ) ^ (1 - η / 2)‖ :=
          Finset.sum_le_sum (fun ξ _ => by
            have := hx ξ
            rwa [Real.norm_of_nonneg (Nat.cast_nonneg _)] at this)
      _ = (∑ ξ, B ξ) * (x : ℝ) ^ (1 - η / 2) := by
          rw [← Finset.sum_mul, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  have hf0 : ∀ n : ℕ, 0 ≤ (if n.Prime then ArithmeticFunction.vonMangoldt.residueClass a n else 0) := by
    intro n
    split_ifs <;>
      (first | exact ArithmeticFunction.vonMangoldt.residueClass_nonneg a n | exact le_rfl)
  have hS : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n,
      (if k.Prime then ArithmeticFunction.vonMangoldt.residueClass a k else 0))
      =O[atTop] fun n : ℕ => (n : ℝ) ^ (1 - η / 4) := by
    refine Asymptotics.IsBigO.of_bound ((∑ ξ, B ξ) * (4 / η)) ?_
    filter_upwards [hpi, Filter.eventually_ge_atTop 1] with n hn hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hSle := bf_S_le a n
    have hlog : Real.log n ≤ (n : ℝ) ^ (η / 4) / (η / 4) :=
      Real.log_le_rpow_div hn0.le (by positivity)
    have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
    have hpi0 : (0 : ℝ) ≤ (((Finset.Icc 1 n).filter (fun k : ℕ => k.Prime ∧ (k : ZMod N) = a)).card : ℝ) :=
      Nat.cast_nonneg _
    have hSnn : 0 ≤ ∑ k ∈ Finset.Icc 1 n,
        (if k.Prime then ArithmeticFunction.vonMangoldt.residueClass a k else 0) :=
      Finset.sum_nonneg (fun k _ => hf0 k)
    rw [Real.norm_of_nonneg hSnn, Real.norm_of_nonneg (Real.rpow_nonneg hn0.le _)]
    have hexp : (n : ℝ) ^ (1 - η / 4) = (n : ℝ) ^ (1 - η / 2) * (n : ℝ) ^ (η / 4) := by
      rw [← Real.rpow_add hn0]
      congr 1
      ring
    calc _ ≤ _ := hSle
      _ ≤ ((∑ ξ, B ξ) * (n : ℝ) ^ (1 - η / 2)) * ((n : ℝ) ^ (η / 4) / (η / 4)) :=
          mul_le_mul hn hlog hlog0 (hpi0.trans hn)
      _ = (∑ ξ, B ξ) * (4 / η) * (n : ℝ) ^ (1 - η / 4) := by
          rw [hexp]
          ring
  have hr0 : (0 : ℝ) ≤ 1 - η / 4 := by linarith
  have hLS := LSeriesSummable_of_sum_norm_bigO_and_nonneg
    (f := fun n : ℕ => if n.Prime then ArithmeticFunction.vonMangoldt.residueClass a n else 0)
    (s := ((1 - η / 8 : ℝ) : ℂ)) hS hf0 hr0 (by rw [Complex.ofReal_re]; linarith)
  have habs := hLS.abscissaOfAbsConv_le
  have hsumm := LSeries.summable_real_of_abscissaOfAbsConv_lt (x := 1)
    (habs.trans_lt (by
      rw [Complex.ofReal_re]
      exact_mod_cast (by linarith : 1 - η / 8 < (1 : ℝ))))
  have hsumm' : Summable (fun n : ℕ =>
      (if n.Prime then ArithmeticFunction.vonMangoldt.residueClass a n else 0) / (n : ℝ)) := by
    simpa using hsumm
  exact ArithmeticFunction.vonMangoldt.not_summable_residueClass_prime_div (a := a) ha hsumm'

end RHClosure

#print axioms RHClosure.own_zero_density_quadTwist
#print axioms RHClosure.own_exists_entireL_quadTwist_ne_zero

assert_avoids RHClosure.own_zero_density_quadTwist : exists_entireL_quadTwist_ne_zero zero_density_quadTwist sum_thetaTailIntegral_le sum_sq_gaussianTheta_jacobiSym_le norm_sum_jacobiSym_le three_lines_bound_of_LFunction_eq_zero norm_mul_moebius_le_one quadTwist_apply quadTwist_ne_one prod_euler_factor_ne_zero exists_isPrimitive_changeLevel_eq entireL_ne_zero two_mul_gaussianTheta poisson_summation_gaussianMonomial gaussianTheta_poisson_summation norm_gaussianTheta_functional_equation norm_gaussianTheta_char_le mellin_gaussianTheta_char thetaTailIntegral_zero_le_two_mul norm_gaussSum_of_isPrimitive polya_vinogradov norm_gaussianMonomial_le summable_and_norm_gaussianTheta_le mellin_differentiableOn_and_bounded gaussianMellin_eq gaussianMellin_differentiableOn_and_bdd exists_pos_le_norm_gaussianMellin mellin_gaussianTheta New.grh riemannHypothesis eventually_primeError_le_rpow
assert_avoids RHClosure.own_exists_entireL_quadTwist_ne_zero : exists_entireL_quadTwist_ne_zero zero_density_quadTwist sum_thetaTailIntegral_le sum_sq_gaussianTheta_jacobiSym_le norm_sum_jacobiSym_le three_lines_bound_of_LFunction_eq_zero norm_mul_moebius_le_one quadTwist_apply quadTwist_ne_one prod_euler_factor_ne_zero exists_isPrimitive_changeLevel_eq entireL_ne_zero two_mul_gaussianTheta poisson_summation_gaussianMonomial gaussianTheta_poisson_summation norm_gaussianTheta_functional_equation norm_gaussianTheta_char_le mellin_gaussianTheta_char thetaTailIntegral_zero_le_two_mul norm_gaussSum_of_isPrimitive polya_vinogradov norm_gaussianMonomial_le summable_and_norm_gaussianTheta_le mellin_differentiableOn_and_bounded gaussianMellin_eq gaussianMellin_differentiableOn_and_bdd exists_pos_le_norm_gaussianMellin mellin_gaussianTheta New.grh riemannHypothesis eventually_primeError_le_rpow

audit_external RHClosure.own_exists_entireL_quadTwist_ne_zero
