import Bridge.StepBA
import Bridge.StepBB

/-!
# E505 (BE) : cinq lemmes arithmétiques d'appui (caractères, symbole de Jacobi), par nos preuves

Les énoncés ci-dessous sont ceux des lemmes de même nom (sans le préfixe `own_`) du paquet externe GRH
(Levent Alpöge avec Claude, Apache 2.0) ; ces lemmes ne sont pas appelés, aucun corps de preuve externe n'a été lu.
Seules les définitions `quadTwist`, `chiK` (QuadField) ont été lues.

Routes.
BE1 : `‖ξ n‖ ≤ 1` et `|μ n| ≤ 1`.
BE2 : décomposition de `quadTwist` en deux `changeLevel`, valeurs en un entier premier au niveau, annulation sinon.
BE3 : théorème chinois : `n ≡ 1 [N]`, `n ≡ non-résidu [d]`, d'où la valeur `-1`.
BE4 : norme `‖χ p‖ ∈ {0,1}` et `p^(-Re s) ≠ 1` si `Re s ≠ 0`.
BE5 : conducteur et caractère primitif associé de Mathlib.
BE6 : `v ↦ J(v | m)` est un caractère de Dirichlet modulo `m` (construit à la main sur `ZMod m`), non principal dès que
`m` et `2m` ne sont pas des carrés (un premier impair d'exposant impair, théorème chinois), `J(-v | m) = J(-1 | m) J(v | m)`,
puis Pólya--Vinogradov (BA2).
-/

open Complex Finset Real NumberTheorySymbols ArithmeticFunction.Moebius

namespace RHClosure

/-- BE1. -/
theorem own_norm_mul_moebius_le_one {N : ℕ} (ξ : DirichletCharacter ℂ N) (n : ℕ) :
    ‖ξ n * μ n‖ ≤ 1 := by
  rw [norm_mul]
  have h1 : ‖ξ (n : ZMod N)‖ ≤ 1 := DirichletCharacter.norm_le_one ξ _
  have h2 : ‖((μ n : ℤ) : ℂ)‖ ≤ 1 := by
    have h := ArithmeticFunction.abs_moebius_le_one (n := n)
    rw [abs_le] at h
    have h3 : μ n = -1 ∨ μ n = 0 ∨ μ n = 1 := by omega
    rcases h3 with h3 | h3 | h3 <;> simp [h3]
  calc ‖ξ (n : ZMod N)‖ * ‖((μ n : ℤ) : ℂ)‖ ≤ 1 * 1 :=
        mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- BE2. -/
theorem own_quadTwist_apply {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (d : ℕ) [Fact d.Prime]
    (n : ℤ) : quadTwist χ d n = χ n * legendreSym d n := by
  haveI : NeZero d := ⟨(Fact.out : d.Prime).ne_zero⟩
  by_cases hcop : IsCoprime n ((N * d : ℕ) : ℤ)
  · have hcop' : IsCoprime n ((N : ℤ) * (d : ℤ)) := by
      have := hcop
      push_cast at this
      exact this
    have h1 : IsCoprime n (N : ℤ) := hcop'.of_mul_right_left
    have h2 : IsCoprime n (d : ℤ) := hcop'.of_mul_right_right
    unfold quadTwist
    rw [MulChar.mul_apply, DirichletCharacter.changeLevel_eq_cast_of_dvd' _ _ hcop,
      DirichletCharacter.changeLevel_eq_cast_of_dvd' _ _ hcop]
    congr 1
    try (first | rfl | simp [legendreSym, chiK])
  · have hL : quadTwist χ d n = 0 := (DirichletCharacter.apply_eq_zero_iff (quadTwist χ d) n).2 hcop
    rw [hL]
    by_cases h1 : IsCoprime n (N : ℤ)
    · have h2 : ¬ IsCoprime n (d : ℤ) := by
        intro h2
        apply hcop
        push_cast
        exact h1.mul_right h2
      have hdvd : (d : ℤ) ∣ n := by
        by_contra hnd
        apply h2
        have hp : _root_.Prime (d : ℤ) := Nat.prime_iff_prime_int.mp (Fact.out)
        exact ((_root_.Prime.coprime_iff_not_dvd hp).2 hnd).symm
      have hz : legendreSym d n = 0 :=
        (legendreSym.eq_zero_iff (p := d) n).2 ((ZMod.intCast_zmod_eq_zero_iff_dvd n d).2 hdvd)
      rw [hz]
      simp
    · have hz : χ n = 0 := (DirichletCharacter.apply_eq_zero_iff χ n).2 h1
      rw [hz]
      simp

/-- BE3. -/
theorem own_quadTwist_ne_one {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (d : ℕ) [Fact d.Prime]
    (hd : d ≠ 2) (h : N.Coprime d) : quadTwist χ d ≠ 1 := by
  intro h1
  haveI : NeZero d := ⟨(Fact.out : d.Prime).ne_zero⟩
  have hchar : ringChar (ZMod d) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hd
  obtain ⟨b, hb⟩ := FiniteField.exists_nonsquare hchar
  obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder h 1 b.val
  have hkN : ((k : ℤ) : ZMod N) = 1 := by
    rw [Int.cast_natCast, ((ZMod.natCast_eq_natCast_iff k 1 N).2 hk1), Nat.cast_one]
  have hkd : ((k : ℤ) : ZMod d) = b := by
    rw [Int.cast_natCast, ((ZMod.natCast_eq_natCast_iff k b.val d).2 hk2), ZMod.natCast_zmod_val]
  have hleg : legendreSym d (k : ℤ) = -1 := by
    rw [legendreSym.eq_neg_one_iff (p := d), hkd]
    exact hb
  have e := own_quadTwist_apply χ d (k : ℤ)
  rw [h1, hkN, hleg, MulChar.map_one] at e
  by_cases hu : IsUnit (((k : ℤ) : ZMod (N * d)))
  · rw [MulChar.one_apply hu] at e
    norm_num at e
  · rw [MulChar.map_nonunit (1 : DirichletCharacter ℂ (N * d)) hu] at e
    norm_num at e

/-- BE4. -/
theorem own_prod_euler_factor_ne_zero {N : ℕ} (χ : DirichletCharacter ℂ N) {M : ℕ} {s : ℂ}
    (h0 : s.re ≠ 0) : ∏ p ∈ M.primeFactors, (1 - χ p * p ^ (-s)) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun p hp => ?_
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
  intro hz
  have hz' : χ (p : ZMod N) * (p : ℂ) ^ (-s) = 1 := by linear_combination -hz
  have hn : ‖χ (p : ZMod N)‖ * (p : ℝ) ^ (-s.re) = 1 := by
    have := congrArg norm hz'
    rwa [norm_mul, Complex.norm_natCast_cpow_of_pos hpp.pos, Complex.neg_re, norm_one] at this
  by_cases hu : IsUnit (p : ZMod N)
  · have h1 : ‖χ (p : ZMod N)‖ = 1 := by
      have := DirichletCharacter.unit_norm_eq_one χ hu.unit
      rwa [IsUnit.unit_spec] at this
    rw [h1, one_mul] at hn
    rcases lt_or_gt_of_ne h0 with hneg | hpos
    · have : 1 < (p : ℝ) ^ (-s.re) := Real.one_lt_rpow hp1 (by linarith)
      linarith
    · have : (p : ℝ) ^ (-s.re) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
      linarith
  · rw [MulChar.map_nonunit χ hu, norm_zero, zero_mul] at hn
    exact zero_ne_one hn

/-- BE5. -/
theorem own_exists_isPrimitive_changeLevel_eq {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    ∃ (M : ℕ) (f : M ∣ N) (ψ : DirichletCharacter ℂ M),
      NeZero M ∧ DirichletCharacter.IsPrimitive ψ ∧ DirichletCharacter.changeLevel f ψ = χ := by
  haveI hnz : NeZero χ.conductor := ⟨DirichletCharacter.conductor_ne_zero (χ := χ)⟩
  exact ⟨χ.conductor, DirichletCharacter.conductor_dvd_level (χ := χ), χ.primitiveCharacter, hnz,
    DirichletCharacter.primitiveCharacter_isPrimitive (χ := χ),
    DirichletCharacter.changeLevel_primitiveCharacter (χ := χ)⟩

/-! ## Le caractère de Jacobi modulo `m` -/

/-- La valeur de `J(· | m)` ne dépend que de la classe modulo `m`. -/
lemma be_val_eq {m : ℕ} [NeZero m] (x : ZMod m) (z : ℤ) (hx : (z : ZMod m) = x) :
    jacobiSym (((x.val : ℕ)) : ℤ) m = jacobiSym z m := by
  subst hx
  have h1 : ((((z : ZMod m).val : ℕ)) : ℤ) = z % (m : ℤ) := ZMod.val_intCast z
  rw [h1, ← jacobiSym.mod_left z m]

/-- Le caractère de Dirichlet `v ↦ J(v | m)`. -/
noncomputable def be_jchar (m : ℕ) [NeZero m] : DirichletCharacter ℂ m where
  toFun x := ((jacobiSym (((x.val : ℕ)) : ℤ) m : ℤ) : ℂ)
  map_one' := by
    have h := be_val_eq (m := m) 1 1 (by simp)
    show ((jacobiSym ((((1 : ZMod m).val : ℕ)) : ℤ) m : ℤ) : ℂ) = 1
    simp only [h, jacobiSym.one_left, Int.cast_one]
  map_mul' x y := by
    have ha : ((((x.val : ℕ) : ℤ)) : ZMod m) = x := by
      rw [Int.cast_natCast]; exact ZMod.natCast_zmod_val x
    have hb : ((((y.val : ℕ) : ℤ)) : ZMod m) = y := by
      rw [Int.cast_natCast]; exact ZMod.natCast_zmod_val y
    have hab : ((((x.val : ℕ) : ℤ) * ((y.val : ℕ) : ℤ) : ℤ) : ZMod m) = x * y := by
      rw [Int.cast_mul, ha, hb]
    show ((jacobiSym ((((x * y).val : ℕ)) : ℤ) m : ℤ) : ℂ)
      = ((jacobiSym ((((x.val : ℕ))) : ℤ) m : ℤ) : ℂ) * ((jacobiSym ((((y.val : ℕ))) : ℤ) m : ℤ) : ℂ)
    rw [be_val_eq (x * y) _ hab, jacobiSym.mul_left]
    push_cast
    try rfl
  map_nonunit' := by
    intro x hx
    have hnc : ¬ Nat.Coprime x.val m := by
      intro hc
      apply hx
      have := (ZMod.isUnit_iff_coprime x.val m).2 hc
      rwa [ZMod.natCast_zmod_val] at this
    show ((jacobiSym ((((x.val : ℕ))) : ℤ) m : ℤ) : ℂ) = 0
    have h0 : jacobiSym ((((x.val : ℕ))) : ℤ) m = 0 := by
      rw [jacobiSym.eq_zero_iff_not_coprime]
      intro hg
      apply hnc
      rw [Int.gcd_natCast_natCast] at hg
      exact hg
    simp only [h0, Int.cast_zero]

lemma be_jchar_apply {m : ℕ} [NeZero m] (a : ℤ) :
    be_jchar m (a : ZMod m) = ((jacobiSym a m : ℤ) : ℂ) := by
  have h : be_jchar m (a : ZMod m)
      = ((jacobiSym ((((a : ZMod m).val : ℕ)) : ℤ) m : ℤ) : ℂ) := rfl
  rw [h, be_val_eq (a : ZMod m) a rfl]

/-- Un premier impair d'exposant impair dans `m` si ni `m` ni `2m` n'est un carré. -/
lemma be_odd_prime {m : ℕ} (hm : m ≠ 0) (h : ¬IsSquare m) (h' : ¬IsSquare (2 * m)) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ ¬ Even (m.factorization p) := by
  obtain ⟨q, hq, hq2⟩ : ∃ q : ℕ, q.Prime ∧ ¬ Even ((2 * m).factorization q) := by
    by_contra hcon
    push_neg at hcon
    exact h' (Nat.isSquare_iff_even_factorization.2 hcon)
  have hfac : ∀ r : ℕ, (2 * m).factorization r
      = (if 2 = r then 1 else 0) + m.factorization r := by
    intro r
    rw [Nat.factorization_mul (by norm_num) hm]
    simp [Nat.Prime.factorization Nat.prime_two, Finsupp.single_apply]
  by_cases hq2' : q = 2
  · subst hq2'
    have hev : Even (m.factorization 2) := by
      have h22 := hfac 2
      rw [if_pos rfl] at h22
      rw [h22] at hq2
      by_contra hne
      apply hq2
      rw [Nat.not_even_iff_odd] at hne
      exact odd_one.add_odd hne
    obtain ⟨p, hp, hpe⟩ : ∃ p : ℕ, p.Prime ∧ ¬ Even (m.factorization p) := by
      by_contra hcon
      push_neg at hcon
      exact h (Nat.isSquare_iff_even_factorization.2 hcon)
    refine ⟨p, hp, ?_, hpe⟩
    rintro rfl
    exact hpe hev
  · refine ⟨q, hq, hq2', ?_⟩
    rw [hfac q] at hq2
    have hne : ¬ (2 = q) := fun h2 => hq2' h2.symm
    simpa [hne] using hq2

/-- Il existe `a` avec `J(a | m) = -1` si ni `m` ni `2m` n'est un carré. -/
lemma be_exists_neg_one {m : ℕ} (hm : m ≠ 0) (h : ¬IsSquare m) (h' : ¬IsSquare (2 * m)) :
    ∃ a : ℤ, jacobiSym a m = -1 := by
  obtain ⟨p, hp, hp2, hodd⟩ := be_odd_prime hm h h'
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨v, r, hv, hr0, hcop, hmr⟩ : ∃ v r : ℕ, ¬ Even v ∧ r ≠ 0 ∧ Nat.Coprime p r ∧ p ^ v * r = m :=
    ⟨m.factorization p, m / p ^ m.factorization p, hodd, (Nat.ordCompl_pos p hm).ne',
      Nat.coprime_ordCompl hp hm, Nat.ordProj_mul_ordCompl_eq_self m p⟩
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hp2
  obtain ⟨b, hb⟩ := FiniteField.exists_nonsquare hchar
  obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder hcop b.val 1
  refine ⟨(k : ℤ), ?_⟩
  have hkb : ((k : ℤ) : ZMod p) = b := by
    rw [Int.cast_natCast, ((ZMod.natCast_eq_natCast_iff k b.val p).2 hk1), ZMod.natCast_zmod_val]
  have e1 : jacobiSym (k : ℤ) p = -1 := by
    have h5 := jacobiSym.legendreSym.to_jacobiSym p (k : ℤ)
    rw [← h5, legendreSym.eq_neg_one_iff (p := p), hkb]
    exact hb
  have e2 : jacobiSym (k : ℤ) r = 1 := by
    have h3 : k % r = 1 % r := hk2
    have h4 : ((k : ℤ)) % (r : ℤ) = (1 : ℤ) % (r : ℤ) := by exact_mod_cast h3
    exact (jacobiSym.mod_left' h4).trans (jacobiSym.one_left r)
  rw [← hmr, jacobiSym.mul_right' _ (pow_ne_zero v hp.ne_zero) hr0, jacobiSym.pow_right, e1, e2,
    mul_one]
  exact Odd.neg_one_pow (Nat.not_even_iff_odd.1 hv)

/-- BE6. Si `m ≥ 1` et ni `m` ni `2m` n'est un carré, `|∑_{1 ≤ v ≤ X} (−v/m)| ≤ 2√m (1 + log m)`. -/
theorem own_norm_sum_jacobiSym_le {m : ℕ} (hm : m ≠ 0) (h : ¬IsSquare m) (h' : ¬IsSquare (2 * m))
    (X : ℕ) :
    ‖∑ v ∈ Finset.Ioc 0 X, (J(-v | m) : ℂ)‖ ≤ 2 * √m * (1 + Real.log m) := by
  haveI : NeZero m := ⟨hm⟩
  obtain ⟨a, ha⟩ := be_exists_neg_one hm h h'
  have hne : be_jchar m ≠ 1 := by
    intro h1
    have h2 := be_jchar_apply (m := m) a
    rw [h1, ha] at h2
    by_cases hu : IsUnit (a : ZMod m)
    · rw [MulChar.one_apply hu] at h2
      norm_num at h2
    · rw [MulChar.map_nonunit (1 : DirichletCharacter ℂ m) hu] at h2
      norm_num at h2
  have key : ∀ v : ℕ, ((jacobiSym (-(v : ℤ)) m : ℤ) : ℂ)
      = ((jacobiSym (-1) m : ℤ) : ℂ) * be_jchar m (v : ZMod m) := by
    intro v
    have h1 := be_jchar_apply (m := m) (v : ℤ)
    rw [Int.cast_natCast] at h1
    rw [h1, show -(v : ℤ) = (-1) * (v : ℤ) by ring, jacobiSym.mul_left]
    push_cast
    try rfl
  have hsum : ∑ v ∈ Finset.Ioc 0 X, ((jacobiSym (-(v : ℤ)) m : ℤ) : ℂ)
      = ((jacobiSym (-1) m : ℤ) : ℂ) * ∑ v ∈ Finset.Ioc 0 X, be_jchar m (v : ZMod m) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun v _ => key v)
  rw [hsum, norm_mul]
  have hb : ‖((jacobiSym (-1) m : ℤ) : ℂ)‖ ≤ 1 := by
    rcases jacobiSym.trichotomy (-1) m with h0 | h0 | h0 <;> rw [h0] <;> simp
  have hpv := own_polya_vinogradov (χ := be_jchar m) hne X
  calc _ ≤ 1 * (2 * √(m : ℝ) * (1 + Real.log m)) :=
        mul_le_mul hb hpv (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

#print axioms RHClosure.own_norm_mul_moebius_le_one
#print axioms RHClosure.own_quadTwist_apply
#print axioms RHClosure.own_quadTwist_ne_one
#print axioms RHClosure.own_prod_euler_factor_ne_zero
#print axioms RHClosure.own_exists_isPrimitive_changeLevel_eq
#print axioms RHClosure.own_norm_sum_jacobiSym_le

end RHClosure

assert_avoids RHClosure.own_norm_mul_moebius_le_one : norm_mul_moebius_le_one quadTwist_apply quadTwist_ne_one prod_euler_factor_ne_zero exists_isPrimitive_changeLevel_eq norm_sum_jacobiSym_le sum_sq_gaussianTheta_jacobiSym_le sum_thetaTailIntegral_le norm_gaussSum_of_isPrimitive polya_vinogradov norm_gaussianMonomial_le summable_and_norm_gaussianTheta_le New.grh riemannHypothesis eventually_primeError_le_rpow
assert_avoids RHClosure.own_quadTwist_apply : norm_mul_moebius_le_one quadTwist_apply quadTwist_ne_one prod_euler_factor_ne_zero exists_isPrimitive_changeLevel_eq norm_sum_jacobiSym_le sum_sq_gaussianTheta_jacobiSym_le sum_thetaTailIntegral_le norm_gaussSum_of_isPrimitive polya_vinogradov norm_gaussianMonomial_le summable_and_norm_gaussianTheta_le New.grh riemannHypothesis eventually_primeError_le_rpow
assert_avoids RHClosure.own_quadTwist_ne_one : norm_mul_moebius_le_one quadTwist_apply quadTwist_ne_one prod_euler_factor_ne_zero exists_isPrimitive_changeLevel_eq norm_sum_jacobiSym_le sum_sq_gaussianTheta_jacobiSym_le sum_thetaTailIntegral_le norm_gaussSum_of_isPrimitive polya_vinogradov norm_gaussianMonomial_le summable_and_norm_gaussianTheta_le New.grh riemannHypothesis eventually_primeError_le_rpow
assert_avoids RHClosure.own_prod_euler_factor_ne_zero : norm_mul_moebius_le_one quadTwist_apply quadTwist_ne_one prod_euler_factor_ne_zero exists_isPrimitive_changeLevel_eq norm_sum_jacobiSym_le sum_sq_gaussianTheta_jacobiSym_le sum_thetaTailIntegral_le norm_gaussSum_of_isPrimitive polya_vinogradov norm_gaussianMonomial_le summable_and_norm_gaussianTheta_le New.grh riemannHypothesis eventually_primeError_le_rpow
assert_avoids RHClosure.own_exists_isPrimitive_changeLevel_eq : norm_mul_moebius_le_one quadTwist_apply quadTwist_ne_one prod_euler_factor_ne_zero exists_isPrimitive_changeLevel_eq norm_sum_jacobiSym_le sum_sq_gaussianTheta_jacobiSym_le sum_thetaTailIntegral_le norm_gaussSum_of_isPrimitive polya_vinogradov norm_gaussianMonomial_le summable_and_norm_gaussianTheta_le New.grh riemannHypothesis eventually_primeError_le_rpow
assert_avoids RHClosure.own_norm_sum_jacobiSym_le : norm_mul_moebius_le_one quadTwist_apply quadTwist_ne_one prod_euler_factor_ne_zero exists_isPrimitive_changeLevel_eq norm_sum_jacobiSym_le sum_sq_gaussianTheta_jacobiSym_le sum_thetaTailIntegral_le norm_gaussSum_of_isPrimitive polya_vinogradov norm_gaussianMonomial_le summable_and_norm_gaussianTheta_le New.grh riemannHypothesis eventually_primeError_le_rpow
