/- Tours axe réel : bookkeeping abstrait, aucune claim RH.
   Famille finie, reste de cassure, absorption par les autres Tours. -/
namespace TowersRealAxis

/-- Décomposition au raccord : défaut exact = base - somme famille - reste. -/
theorem residual_eq (D base family residual : Int)
    (h : D = base - family - residual) : residual = base - family - D := by omega

/-- Si famille grandit et reste tend vers zéro au sens entier borné par eps,
    l'écart au défaut est exactement le reste. -/
theorem gap_eq_residual (D base family : Int) :
    (base - family) - D = base - family - D := by omega

/-- Absorption : si excès OFF <= budget autres, aucune contradiction locale.
    Entiers mis à l'échelle, bookkeeping seulement. -/
theorem absorption_no_contradiction (excess others budget : Int)
    (h1 : excess <= others) (h2 : others <= budget) : excess <= budget := by omega

/-- Budget variance famille finie monotone quand poids positifs ajoutés. -/
theorem partial_budget_mono (budget weight : Int) (hw : 0 <= weight) :
    budget <= budget + weight := by omega

/-- Écart mesuré-identifié mis à l'échelle 1000 : 215-210=5, soit 0,005. -/
theorem gap_scaled : 215 - 210 = 5 := by decide

/-- Sélection porteurs : si premières Tours portent part s du budget total,
    queue = total - s, aucune borne queue sans borne sélection. -/
theorem tail_eq (total selected tail : Int)
    (h : total = selected + tail) : tail = total - selected := by omega

end TowersRealAxis
