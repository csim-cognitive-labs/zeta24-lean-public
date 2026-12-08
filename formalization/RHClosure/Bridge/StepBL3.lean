import Bridge.StepAK
import New.Endgame.ShortAndEnough

/-!
# E513 (BL3) : rationnel a normes prescrites par nos preuves

`own_exists_rat_log_eq_and_padic_norm_eq` a l'enonce de `exists_rat_log_eq_and_padic_norm_eq`
(New/Endgame/ShortAndEnough.lean). q = ∏ l ^ (g l) ; normes de `ℂ_[l]` (Mathlib).
-/

namespace RHClosure

lemma own_norm_natCast_padic (l : ℕ) [Fact l.Prime] (n : ℕ) (h : ¬ l ∣ n) : ‖(n : ℂ_[l])‖ = 1 := by
  have h1 : ‖(n : ℂ_[l])‖ = ‖(n : ℚ_[l])‖ := by
    have h' := PadicComplex.norm_extends' (p := l) (n : ℚ_[l])
    first
      | (simpa using h')
      | (rw [← h']; congr 1; simp)
      | (rw [← h']; norm_cast)
  have h2 : ‖(n : ℚ_[l])‖ = padicNorm l (n : ℚ) := by
    have h' := Padic.eq_padicNorm (p := l) (n : ℚ)
    first
      | exact_mod_cast h'
      | simpa using h'
  rw [h1, h2]
  exact_mod_cast (padicNorm.nat_eq_one_iff (p := l) n).2 h

/-- Énoncé de `exists_rat_log_eq_and_padic_norm_eq`. -/
theorem own_exists_rat_log_eq_and_padic_norm_eq (T : Finset ℕ) (g : ℕ → ℤ) (hT : ∀ l ∈ T, l.Prime)
    (h : ∀ l ∉ T, g l = 0) : ∃ q : ℚ, 0 < q ∧ Real.log q = ∑ l ∈ T, g l * Real.log l ∧
    ∀ l [Fact l.Prime], ‖(q : ℂ_[l])‖ = ‖(l : ℂ_[l])‖ ^ g l := by
  refine ⟨∏ l ∈ T, (l : ℚ) ^ g l, ?_, ?_, ?_⟩
  · exact Finset.prod_pos (fun l hl => zpow_pos (Nat.cast_pos.2 (hT l hl).pos) _)
  · have hcast : (((∏ l ∈ T, (l : ℚ) ^ g l : ℚ)) : ℝ) = ∏ l ∈ T, (l : ℝ) ^ g l := by
      rw [Rat.cast_prod]
      refine Finset.prod_congr rfl (fun l _ => ?_)
      rw [Rat.cast_zpow, Rat.cast_natCast]
    rw [hcast, Real.log_prod (fun l hl => zpow_ne_zero _ (Nat.cast_ne_zero.2 (hT l hl).ne_zero))]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [Real.log_zpow]
  · intro l _
    have hlp : l.Prime := Fact.out
    have hq : (((∏ l' ∈ T, (l' : ℚ) ^ g l' : ℚ)) : ℂ_[l]) = ∏ l' ∈ T, (l' : ℂ_[l]) ^ g l' := by
      rw [Rat.cast_prod]
      refine Finset.prod_congr rfl (fun x _ => ?_)
      rw [Rat.cast_zpow, Rat.cast_natCast]
    rw [hq, norm_prod, Finset.prod_congr rfl (fun (x : ℕ) _ => norm_zpow (x : ℂ_[l]) (g x))]
    exact Finset.prod_eq_single l
      (fun b hb hbl => by
        have hb' := hT b hb
        have hnd : ¬ l ∣ b := fun hd => hbl ((Nat.prime_dvd_prime_iff_eq hlp hb').1 hd).symm
        rw [own_norm_natCast_padic l b hnd, _root_.one_zpow])
      (fun hl => by rw [h l hl, zpow_zero])

end RHClosure

#print axioms RHClosure.own_exists_rat_log_eq_and_padic_norm_eq

assert_avoids RHClosure.own_exists_rat_log_eq_and_padic_norm_eq : exists_rat_log_eq_and_padic_norm_eq

audit_external RHClosure.own_exists_rat_log_eq_and_padic_norm_eq
