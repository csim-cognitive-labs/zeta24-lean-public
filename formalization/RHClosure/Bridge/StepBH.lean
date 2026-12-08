import Bridge.StepAK
import New.Data.Magnitudes

/-!
# E507 (BH) : les lemmes de structure sur les places par nos preuves

Sept énoncés `own_…` ont l'énoncé des lemmes de même nom (sans `own_`) de `New/Data/Different.lean` et
`New/Data/Magnitudes.lean` du paquet externe GRH (Levent Alpöge avec Claude, Apache 2.0). Les définitions externes
(`Parameters`, `Data`, `placeClass`, `placeOfInt`, `placeMulEquiv`, `towerDeg`, `P.E`) sont gardées ; les lemmes
externes ne sont pas appelés : Mathlib et les lemmes de ce fichier seulement. L'énoncé 7 est la projection du champ
`thick_eq_neg_one_mod` de `Data`.
-/

open Polynomial Finset

namespace RHClosure

theorem own_expand_pow_cyclotomic {p N : ℕ} (h : p.Prime) (e : p ∣ N) (k : ℕ) (R : Type*) [CommRing R] :
    expand R (p ^ k) (cyclotomic N R) = cyclotomic (N * p ^ k) R := by
  induction k with
  | zero =>
    first
      | simp only [pow_zero, mul_one, Polynomial.expand_one_apply]
      | simp only [pow_zero, mul_one, Polynomial.expand_one, AlgHom.coe_id, id_eq]
      | simp
  | succ k ih =>
    have this : N * p ^ (k + 1) = N * p ^ k * p := by ring
    rw [this, pow_succ', Polynomial.expand_mul, ih,
      Polynomial.cyclotomic_expand_eq_cyclotomic h (Dvd.dvd.mul_right e _) R]

theorem own_N₀_ge (P : Parameters) : 18480 ≤ P.N₀ :=
  Nat.le_of_dvd (Nat.pos_of_dvd_of_pos P.d_congr.1 (by omega)) P.dvd_N₀

theorem own_lt_d (P : Parameters) : 64 < P.d := by
  have h1 := own_N₀_ge P
  have h2 : P.N₀ ≤ 2 * (P.d + 1) := Nat.le_of_dvd (by omega) P.d_congr.1
  omega

theorem own_one_ne_neg_one (P : Parameters) : (1 : ZMod P.N₀) ≠ -1 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod P.N₀) = 0 := by
    push_cast
    linear_combination h
  have h3 := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 P.N₀).1 h2)
  have := own_N₀_ge P
  omega

theorem own_N₁_pos (P : Parameters) (s : ℕ) : 0 < P.N₁ s := by
  have h := own_N₀_ge P
  show 0 < P.N₀ * (3 ^ (Nat.log 3 s + 5) * 2 ^ s)
  exact Nat.mul_pos (by omega) (Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num) _))

theorem own_isUnit_of_isCoprime {P : Parameters} {s : ℕ} {ν : ℤ} (h : IsCoprime ν (P.N₀ : ℤ)) :
    IsUnit ((ν : ℤ) : ZMod (P.N₁ s)) := by
  have h2 : (2 : ℤ) ∣ (P.N₀ : ℤ) := by
    exact_mod_cast (Nat.dvd_trans (by norm_num) P.dvd_N₀ : 2 ∣ P.N₀)
  have h3 : (3 : ℤ) ∣ (P.N₀ : ℤ) := by
    exact_mod_cast (Nat.dvd_trans (by norm_num) P.dvd_N₀ : 3 ∣ P.N₀)
  have c2 : IsCoprime ν ((2 : ℤ) ^ s) := (h.of_isCoprime_of_dvd_right h2).pow_right
  have c3 : IsCoprime ν ((3 : ℤ) ^ (Nat.log 3 s + 5)) := (h.of_isCoprime_of_dvd_right h3).pow_right
  have hN0 : P.N₁ s = P.N₀ * (3 ^ (Nat.log 3 s + 5) * 2 ^ s) := rfl
  have hN : ((P.N₁ s : ℕ) : ℤ) = (P.N₀ : ℤ) * (3 ^ (Nat.log 3 s + 5) * 2 ^ s) := by
    exact_mod_cast hN0
  rw [ZMod.coe_int_isUnit_iff_isCoprime, hN]
  exact (h.mul_right (c3.mul_right c2)).symm

theorem own_placeClass_val_of_unit {P : Parameters} {s : ℕ} {ν : ℤ}
    (hu : IsUnit ((ν : ℤ) : ZMod (P.N₁ s))) {m : ℕ} (d : m ∣ P.N₁ s) :
    (@Parameters.placeClass P s m d (P.placeOfInt s ν)).1 = ν := by
  have e : P.placeOfInt s ν = (P.placeMulEquiv s).symm hu.unit := by
    unfold Parameters.placeOfInt
    exact dif_pos hu
  have e2 : @Parameters.placeClass P s m d ((P.placeMulEquiv s).symm hu.unit) =
      ZMod.unitsMap d hu.unit := by
    unfold Parameters.placeClass
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
  rw [e, e2, ZMod.unitsMap_val, IsUnit.unit_spec]
  first
    | exact map_intCast (ZMod.castHom d (ZMod m)) ν
    | exact ZMod.cast_intCast d ν

variable {P : Parameters} {s : ℕ} {ν : ℤ}

/-- Énoncé de `Parameters.expand_towerDeg_cyclotomic`. -/
theorem own_expand_towerDeg_cyclotomic :
    expand ℂ (towerDeg s) (cyclotomic P.N₀ ℂ) = cyclotomic (P.N₁ s) ℂ := by
  have h2 : 2 ∣ P.N₀ := Nat.dvd_trans (by norm_num) P.dvd_N₀
  have h3 : 3 ∣ P.N₀ := Nat.dvd_trans (by norm_num) P.dvd_N₀
  have hN : P.N₁ s = P.N₀ * 2 ^ s * 3 ^ (Nat.log 3 s + 5) := by
    show P.N₀ * (3 ^ (Nat.log 3 s + 5) * 2 ^ s) = _
    ring
  have hT : towerDeg s = 3 ^ (Nat.log 3 s + 5) * 2 ^ s := rfl
  rw [hN, hT, Polynomial.expand_mul, own_expand_pow_cyclotomic Nat.prime_two h2 s ℂ,
    own_expand_pow_cyclotomic Nat.prime_three (Dvd.dvd.mul_right h3 _) _ ℂ]

/-- Énoncé de `Parameters.card_infinitePlace_E`. -/
theorem own_card_infinitePlace_E (s : ℕ) :
    numInfPlaces (P.E s) = towerDeg s * P.N₀.totient := by
  haveI : NeZero (P.N₁ s) := ⟨(own_N₁_pos P s).ne'⟩
  have h1 : numInfPlaces (P.E s) = Fintype.card (ZMod (P.N₁ s))ˣ :=
    Fintype.card_congr (P.placeMulEquiv s).toEquiv
  rw [h1, ZMod.card_units_eq_totient, ← Polynomial.natDegree_cyclotomic (P.N₁ s) ℂ,
    ← own_expand_towerDeg_cyclotomic (P := P) (s := s), Polynomial.natDegree_expand,
    Polynomial.natDegree_cyclotomic]
  exact Nat.mul_comm _ _

/-- Énoncé de `Parameters.card_placeClass_eq`. -/
theorem own_card_placeClass_eq (d : P.N₀ ∣ P.N₁ s) :
    #{v | @Parameters.placeClass P s P.N₀ d v = 1} = towerDeg s := by
  haveI : NeZero (P.N₁ s) := ⟨(own_N₁_pos P s).ne'⟩
  haveI : NeZero P.N₀ := ⟨by have := own_N₀_ge P; omega⟩
  have hsurj : Function.Surjective (@Parameters.placeClass P s P.N₀ d) :=
    (ZMod.unitsMap_surjective d).comp (P.placeMulEquiv s).surjective
  have h1 : #{v | @Parameters.placeClass P s P.N₀ d v = 1} =
      Nat.card (@Parameters.placeClass P s P.N₀ d).ker := by
    calc #{v | @Parameters.placeClass P s P.N₀ d v = 1}
        = Fintype.card {v // @Parameters.placeClass P s P.N₀ d v = 1} := (Fintype.card_subtype _).symm
      _ = Nat.card {v // @Parameters.placeClass P s P.N₀ d v = 1} := Nat.card_eq_fintype_card.symm
      _ = Nat.card (@Parameters.placeClass P s P.N₀ d).ker :=
          Nat.card_congr (Equiv.subtypeEquivRight fun v => MonoidHom.mem_ker.symm)
  have h2 := Subgroup.card_mul_index (@Parameters.placeClass P s P.N₀ d).ker
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 hsurj, Subgroup.card_top] at h2
  have h3 : Fintype.card (P.Φ s) = towerDeg s * P.N₀.totient :=
    own_card_infinitePlace_E (P := P) s
  rw [Nat.card_eq_fintype_card (α := (ZMod P.N₀)ˣ), ZMod.card_units_eq_totient P.N₀,
    Nat.card_eq_fintype_card (α := P.Φ s), h3] at h2
  rw [h1]
  exact Nat.eq_of_mul_eq_mul_right (Nat.totient_pos.2 (by have := own_N₀_ge P; omega)) h2

/-- Énoncé de `Parameters.placeClass_placeOfInt`. -/
theorem own_placeClass_placeOfInt (h : IsCoprime ν P.N₀) {m : ℕ} {d : m ∣ P.N₁ s} :
    (@Parameters.placeClass P s m d (P.placeOfInt s ν)).1 = ν :=
  own_placeClass_val_of_unit (own_isUnit_of_isCoprime h) d

/-- Énoncé de `Parameters.pow_d_ne_neg_one`. -/
theorem own_pow_d_ne_neg_one (n : ℕ) : (P.d : ZMod P.N₀) ^ n ≠ -1 := by
  have hlt := own_lt_d P
  obtain ⟨t, ht⟩ : Odd P.d := P.d_prime.odd_of_ne_two (by omega)
  have h0 : 2 * ((P.d : ZMod P.N₀) + 1) = 0 := by
    have := (ZMod.natCast_eq_zero_iff (2 * (P.d + 1)) P.N₀).2 P.d_congr.1
    push_cast at this
    exact this
  have hD : (P.d : ZMod P.N₀) = 2 * (t : ZMod P.N₀) + 1 := by
    have := congrArg (Nat.cast : ℕ → ZMod P.N₀) ht
    push_cast at this
    exact this
  have hsq : (P.d : ZMod P.N₀) ^ 2 = 1 := by
    linear_combination (t : ZMod P.N₀) * h0 + ((P.d : ZMod P.N₀) + 1) * hD
  intro h
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hp : (P.d : ZMod P.N₀) ^ n = 1 := by
      rw [hm, ← two_mul, pow_mul, hsq, one_pow]
    rw [hp] at h
    exact own_one_ne_neg_one P h
  · have hp : (P.d : ZMod P.N₀) ^ n = (P.d : ZMod P.N₀) := by
      rw [hm, pow_succ, pow_mul, hsq, one_pow, one_mul]
    rw [hp] at h
    have h1 : ((P.d + 1 : ℕ) : ZMod P.N₀) = 0 := by
      push_cast
      linear_combination h
    exact P.d_congr.2 ((ZMod.natCast_eq_zero_iff _ _).1 h1)

/-- Énoncé de `Parameters.placeClass_placeOfInt_eq_neg_one`. -/
theorem own_placeClass_placeOfInt_eq_neg_one (d : P.N₀ ∣ P.N₁ s) :
    @Parameters.placeClass P s P.N₀ d (P.placeOfInt s ν) = -1 ↔ (ν : ZMod P.N₀) = -1 := by
  constructor
  · intro h
    by_cases hu : IsUnit ((ν : ℤ) : ZMod (P.N₁ s))
    · have h1 := own_placeClass_val_of_unit hu d
      rw [h] at h1
      first
        | exact h1.symm
        | (rw [Units.val_neg, Units.val_one] at h1; exact h1.symm)
    · exfalso
      have e : P.placeOfInt s ν = 1 := by
        unfold Parameters.placeOfInt
        exact dif_neg hu
      rw [e, map_one] at h
      apply own_one_ne_neg_one P
      first
        | exact congrArg Units.val h
        | (have h' := congrArg Units.val h
           rw [Units.val_neg, Units.val_one, Units.val_one] at h'
           exact h')
  · intro h
    have hu0 : IsUnit ((ν : ℤ) : ZMod P.N₀) := by
      rw [h]
      exact isUnit_one.neg
    have hc : IsCoprime ν (P.N₀ : ℤ) := ((ZMod.coe_int_isUnit_iff_isCoprime ν P.N₀).1 hu0).symm
    apply Units.ext
    rw [own_placeClass_placeOfInt (s := s) hc (d := d)]
    first
      | exact h
      | (rw [Units.val_neg, Units.val_one]; exact h)

/-- Énoncé de `Data.placeClass_of_thick` : projection du champ `thick_eq_neg_one_mod`. -/
theorem own_placeClass_of_thick (D : Data P) : ∀ σ ∈ D.thick, P.placeClass ⟨_, rfl⟩ σ = -1 :=
  D.thick_eq_neg_one_mod _ ⟨_, rfl⟩

end RHClosure

#print axioms RHClosure.own_expand_towerDeg_cyclotomic
#print axioms RHClosure.own_card_infinitePlace_E
#print axioms RHClosure.own_card_placeClass_eq
#print axioms RHClosure.own_placeClass_placeOfInt
#print axioms RHClosure.own_pow_d_ne_neg_one
#print axioms RHClosure.own_placeClass_placeOfInt_eq_neg_one
#print axioms RHClosure.own_placeClass_of_thick

assert_avoids RHClosure.own_expand_towerDeg_cyclotomic : Parameters.expand_towerDeg_cyclotomic Parameters.card_infinitePlace_E Parameters.card_placeClass_eq Parameters.placeClass_placeOfInt Parameters.pow_d_ne_neg_one Parameters.placeClass_placeOfInt_eq_neg_one Data.placeClass_of_thick
assert_avoids RHClosure.own_card_infinitePlace_E : Parameters.expand_towerDeg_cyclotomic Parameters.card_infinitePlace_E Parameters.card_placeClass_eq Parameters.placeClass_placeOfInt Parameters.pow_d_ne_neg_one Parameters.placeClass_placeOfInt_eq_neg_one Data.placeClass_of_thick
assert_avoids RHClosure.own_card_placeClass_eq : Parameters.expand_towerDeg_cyclotomic Parameters.card_infinitePlace_E Parameters.card_placeClass_eq Parameters.placeClass_placeOfInt Parameters.pow_d_ne_neg_one Parameters.placeClass_placeOfInt_eq_neg_one Data.placeClass_of_thick
assert_avoids RHClosure.own_placeClass_placeOfInt : Parameters.expand_towerDeg_cyclotomic Parameters.card_infinitePlace_E Parameters.card_placeClass_eq Parameters.placeClass_placeOfInt Parameters.pow_d_ne_neg_one Parameters.placeClass_placeOfInt_eq_neg_one Data.placeClass_of_thick
assert_avoids RHClosure.own_pow_d_ne_neg_one : Parameters.expand_towerDeg_cyclotomic Parameters.card_infinitePlace_E Parameters.card_placeClass_eq Parameters.placeClass_placeOfInt Parameters.pow_d_ne_neg_one Parameters.placeClass_placeOfInt_eq_neg_one Data.placeClass_of_thick
assert_avoids RHClosure.own_placeClass_placeOfInt_eq_neg_one : Parameters.expand_towerDeg_cyclotomic Parameters.card_infinitePlace_E Parameters.card_placeClass_eq Parameters.placeClass_placeOfInt Parameters.pow_d_ne_neg_one Parameters.placeClass_placeOfInt_eq_neg_one Data.placeClass_of_thick
assert_avoids RHClosure.own_placeClass_of_thick : Parameters.expand_towerDeg_cyclotomic Parameters.card_infinitePlace_E Parameters.card_placeClass_eq Parameters.placeClass_placeOfInt Parameters.pow_d_ne_neg_one Parameters.placeClass_placeOfInt_eq_neg_one Data.placeClass_of_thick

audit_external RHClosure.own_expand_towerDeg_cyclotomic
audit_external RHClosure.own_card_infinitePlace_E
audit_external RHClosure.own_card_placeClass_eq
audit_external RHClosure.own_placeClass_placeOfInt
audit_external RHClosure.own_pow_d_ne_neg_one
audit_external RHClosure.own_placeClass_placeOfInt_eq_neg_one
audit_external RHClosure.own_placeClass_of_thick
