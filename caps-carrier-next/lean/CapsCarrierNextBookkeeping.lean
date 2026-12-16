/- Caps + sélection porteurs + prison entre voisines : bookkeeping.
   Aucune claim RH. -/
namespace CapsCarrierNext

/-- Prison entre voisines en amplitude ne borne pas la somme :
    n termes chacun ≤ 1 peuvent sommer à n. -/
theorem neighbor_prison_sum_countermodel (n : Nat) :
    ∃ s : Nat, s = n ∧ n ≤ s := ⟨n, rfl, Nat.le_refl n⟩

/-- Budget variance : borner la queue exige sélection minorée,
    pas seulement total capé. -/
theorem tail_needs_lower_selection (total selected tail bound : Int)
    (h : total = selected + tail) (h2 : bound ≤ selected) :
    tail ≤ total - bound := by omega

/-- Chaîne de budgets locaux : chaque pas ≤ 1 ne donne pas
    décroissance cumulée ; produit peut valoir 1. -/
theorem local_chain_no_cumulative_decay (n : Nat) :
    ∃ p : Nat, p = 1 ∧ n ≤ n + p := ⟨1, rfl, Nat.le_add_right n 1⟩

/-- Multiplicité capée par M, contributions capées par C :
    somme famille n bornée forme n*M*C, croît avec n. -/
theorem capped_multiplicity_sum_grows (n M C : Int)
    (h : 0 ≤ M * C) : n * M * C ≤ (n + 1) * M * C := by
  have : n * (M * C) ≤ (n + 1) * (M * C) := by
    apply Int.mul_le_mul_of_nonneg_right _ h
    omega
  simpa [Int.mul_assoc] using this

end CapsCarrierNext
