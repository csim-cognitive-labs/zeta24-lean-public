/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV6Fresh.Terminal.InverseReading

/-! E370-C. Composition exacte des fenêtres du reste : télescopage, sans loi de
compensation supplémentaire. -/
namespace RHV6Fresh

theorem spectral_window_composition {a b c : ℕ} :
    remainderBetween a c = remainderBetween a b + remainderBetween b c := by
  symm
  exact remainderBetween_chain a b c

theorem spectral_window_composition_zero {a b : ℕ} : remainderBetween a a = 0 := by
  unfold remainderBetween
  ring

#print axioms spectral_window_composition
#print axioms spectral_window_composition_zero
end RHV6Fresh
