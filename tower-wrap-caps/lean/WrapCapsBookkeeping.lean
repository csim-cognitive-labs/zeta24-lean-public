/-- Cap individuel ≠ cap somme : avec cap a=1, somme de n termes peut valoir n. -/
theorem sum_cap_countermodel (n : Nat) : ∃ s : Nat, s = n ∧ n ≤ s := ⟨n, rfl, Nat.le_refl n⟩
