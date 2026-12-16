/- Attaque 2/6 : enchaînement des raccords, bookkeeping abstrait.
   Aucune claim RH. Modèles entiers mis à l'échelle : on teste ce que les
   contraintes locales auditées impliquent logiquement, rien de plus. -/
namespace WrapHorizonHierarchy

/-- Partie positive : sans croissance entre raccords, la chaîne de
    hiérarchies (≤) se compose par transitivité : prison individuelle. -/
theorem chain_cap_of_no_growth (a b c d : Int)
    (h1 : b ≤ a) (h2 : c ≤ b) (h3 : d ≤ c) : d ≤ a := by omega

/-- Renouvellement : arrivée ≤ départ à chaque raccord est compatible avec
    un pas intérieur ≥ 1 qui fait repartir plus haut. Un pas suffit à
    casser la prison globale ; itéré, a_n = n (voir script). -/
theorem renewal_breaks_global_prison :
    ∃ departure arrival next : Int,
      arrival ≤ departure ∧ departure < next ∧ 1 ≤ next - arrival :=
  ⟨1, 1, 2, by omega, by omega, by omega⟩

/-- Renouvellement itéré, forme non bornée : pour tout plafond M, une
    chaîne satisfaisant localement arrivée ≤ départ et pas intérieur ≥ 1
    atteint une valeur > M (valeur M+1, pas intérieurs de +1). -/
theorem renewal_unbounded (M : Nat) :
    ∃ a : Nat, M < a ∧ a = M + 1 := ⟨M + 1, Nat.lt_succ_self M, rfl⟩

/-- Somme de n copies d'une même valeur : prison individuelle parfaite
    (chaque terme = 1 ≤ 1, égalité permise par la hiérarchie ≤),
    somme = n, aucun plafond somme. -/
def sumCopies : Nat → Nat
  | 0 => 0
  | n + 1 => sumCopies n + 1

theorem sumCopies_eq (n : Nat) : sumCopies n = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sumCopies, ih]

theorem individual_prison_no_sum_cap (M : Nat) :
    ∃ n : Nat, M < sumCopies n := ⟨M + 1, by rw [sumCopies_eq]; exact Nat.lt_succ_self M⟩

/-- Multiplicité : m copies au même contact (enroulement inchangé)
    multiplient la somme par m, sans borne issue des contacts. -/
theorem multiplicity_unbounded (M : Nat) :
    ∃ m a : Nat, M < m * a := ⟨M + 1, 1, by simp⟩

/-- Même hauteur : la contrainte de hiérarchie est absente
    (sameHeight_breaks_hierarchy), donc dans le modèle abstrait
    l'écart d'énergie à hauteur égale n'a aucune borne. -/
theorem same_height_no_bound (M : Nat) :
    ∃ e1 e2 : Nat, e1 ≤ 1 ∧ M < e2 := ⟨1, M + 1, Nat.le_refl 1, Nat.lt_succ_self M⟩

/-- Horizon prisonnier : fini pour chaque δ > 0 fixé, mais aucun horizon
    uniforme sur tous les δ (δ = 1/j donne un horizon en s^j).
    Forme abstraite : les puissances dépassent tout plafond fixé. -/
theorem no_uniform_horizon (H : Nat) : ∃ j : Nat, H < 2 ^ j :=
  ⟨H, Nat.lt_two_pow_self⟩

/-- Égalité permise : la hiérarchie ≤ n'impose aucune décroissance,
    donc aucun taux sommable ne peut en être extrait. -/
theorem hierarchy_allows_equality (a : Int) : a ≤ a := Int.le_refl a

end WrapHorizonHierarchy
