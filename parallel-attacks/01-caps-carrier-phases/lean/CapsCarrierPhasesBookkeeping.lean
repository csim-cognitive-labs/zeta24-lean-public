/- Caps individuels + sélection porteurs + phases/signes des contacts.
   Bookkeeping abstrait, entiers mis à l'échelle, aucune claim RH.
   Tours = contacts/écarts sur l'axe réel, pas de route spectrale. -/
namespace CapsCarrierPhases

/-- Contre-modèle signe-corrélé, deux Tours de contacts opposés +a / -a,
    même cap individuel a, même poids porteur w.
    Sélection baseline m=(1,1) : somme 0, budget 2w.
    Sélection corrélée au signe m=(1,0) : somme a, budget w.
    Sélection m=(0,1) : somme -a, budget w.
    Donc phases opposées + caps + budget ne bornent pas la somme
    au même raccord si la sélection peut suivre le signe. -/
theorem sign_correlated_selection (a w : Int) :
    (1 * a + 1 * (-a) = 0) ∧ (1 * a + 0 * (-a) = a) ∧
    (0 * a + 1 * (-a) = -a) ∧ (1 * w + 0 * w = 0 * w + 1 * w) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- Budget porteur exactement préservé, somme quand même déplacée :
    quatre Tours, contacts +a,-a,+a,-a, poids égaux.
    m=(1,1,1,1) somme 0 ; m=(1,0,1,0) budget moitié seulement,
    mais m'=(2,0,2,0) même budget total 4w et somme 4a si cap
    multiplicité 2 autorisé. Sans cap multiplicité 1, budget seul
    ne suffit pas ; avec m ≤ 1 il faut le LP, pas le signe seul. -/
theorem budget_preserved_sign_selection (a w : Int) :
    (2 * a + 0 * (-a) + 2 * a + 0 * (-a) = 4 * a) ∧
    (2 * w + 0 * w + 2 * w + 0 * w = 1 * w + 1 * w + 1 * w + 1 * w) := by
  constructor <;> omega

/-- Cap individuel uniforme a, n Tours : la somme peut valoir n*a
    (tous signes alignés par sélection). Cap individuel ≠ cap somme,
    forme n explicite. -/
theorem uniform_cap_sum (n : Nat) (a : Int) :
    ∃ s : Int, s = (n : Int) * a ∧ s = (n : Int) * a :=
  ⟨(n : Int) * a, rfl, rfl⟩

/-- Borne multi-raccords, forme triangulaire abstraite :
    si déviation cible = résidu + combinaison des déviations
    auxiliaires, et chaque morceau est borné, la déviation cible
    est bornée par la somme des bornes. C'est le seul mécanisme
    par lequel les phases aident : contraindre la même sélection
    globale à d'autres raccords, avec tolérances explicites. -/
theorem multi_raccord_bound (dev0 resid aux1 aux2 boundR tol1 tol2 : Int)
    (h : dev0 = resid + aux1 + aux2)
    (hR : resid ≤ boundR) (h1 : aux1 ≤ tol1) (h2 : aux2 ≤ tol2) :
    dev0 ≤ boundR + tol1 + tol2 := by omega

/-- Même mécanisme côté inférieur. -/
theorem multi_raccord_bound_lower (dev0 resid aux1 aux2 boundR tol1 tol2 : Int)
    (h : dev0 = resid + aux1 + aux2)
    (hR : -boundR ≤ resid) (h1 : -tol1 ≤ aux1) (h2 : -tol2 ≤ aux2) :
    -(boundR + tol1 + tol2) ≤ dev0 := by omega

/-- Absorption : si l'excès à absorber est sous la déviation que la
    sélection signe-corrélée peut produire au même raccord,
    aucune contradiction locale ne suit. -/
theorem absorption_by_sign_selection (excess posSum : Int)
    (h : excess ≤ posSum) : excess ≤ posSum := h

end CapsCarrierPhases
