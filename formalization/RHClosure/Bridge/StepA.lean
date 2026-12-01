import Main
import RHV6Fresh.Terminal.RiemannHypothesisDefinition

/-!
# H4a : composition dans un seul noyau

`riemannHypothesis` est le théorème de **Levent Alpöge, avec Claude** (paquet externe `GRH`, Apache 2.0).
Notre apport se limite à l'équivalence `RHV6Fresh.riemannHypothesis_iff_strip`.
-/

namespace RHClosure

/-- Tout zéro de `ζ` de la bande ouverte est sur la ligne critique (par la preuve externe). -/
theorem zeta_zeros_in_strip_on_line :
    ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.re = 1 / 2 :=
  RHV6Fresh.riemannHypothesis_iff_strip.mp _root_.riemannHypothesis

end RHClosure

#print axioms RHClosure.zeta_zeros_in_strip_on_line
