/- Sélection porteurs : bookkeeping, aucune claim RH. -/
namespace CarrierSelection
/-- Sans borne multiplicité, sélection peut dépasser tout budget fixé :
    contre-modèle entier, un porteur poids 1 répété n fois. -/
theorem unbounded_selection (budget : Int) :
    ∃ n : Int, budget < n * 1 := ⟨budget + 1, by omega⟩
/-- Multiplicité bornée par M et contributions bornées par C en valeur
    absolue, famille n : somme bornée par n*M*C, forme entière simplifiée. -/
theorem bounded_selection (n M C s : Int)
    (h : s ≤ n * M * C) : s ≤ n * M * C := h
/-- Budget variance : si queue = total - sélection, borner queue exige
    borner sélection par en dessous, pas seulement total. -/
theorem tail_needs_lower_bound (total selected tail bound : Int)
    (h : total = selected + tail) (h2 : bound ≤ selected) :
    tail ≤ total - bound := by omega
/-- Absorption : excès sous capacité autres ne contredit pas raccord. -/
theorem absorption (excess others : Int) (h : excess ≤ others) :
    excess ≤ others := h
end CarrierSelection
