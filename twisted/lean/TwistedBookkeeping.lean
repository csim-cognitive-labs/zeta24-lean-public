-- Bookkeeping abstrait famille tordue, aucun axiome, pas RH.
theorem twisted_tail_le (first tail budget : Nat) (h : first + tail ≤ budget) :
    tail ≤ budget - first := by omega
theorem dilution_positive (phi x : Nat) (hphi : 0 < phi) (hx : 0 < x) :
    0 < phi * x := Nat.mul_pos hphi hx
theorem off_excess_breaks_ceiling (ceiling excess : Nat) (h : ceiling < excess) :
    ¬ excess ≤ ceiling := by omega
theorem selection_countermodel (budget w : Nat) (hw : 0 < w) :
    budget < budget + w := by omega
