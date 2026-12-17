-- Bookkeeping abstrait, aucun axiome, pas RH.
theorem tail_le_budget (first tail budget : Nat) (h : first + tail ≤ budget) :
    tail ≤ budget - first := by omega
theorem duplicate_exceeds (budget w : Nat) (hw : 0 < w) :
    budget < budget + w := by omega
theorem energy_terms_nonneg (x y : Nat) : 0 ≤ x*x + y*y := Nat.zero_le _
