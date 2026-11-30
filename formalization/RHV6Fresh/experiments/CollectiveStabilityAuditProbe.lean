/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV6Fresh.Terminal.RemainderEnergy
import RHV6Fresh.Terminal.CompensationRigidity
import RHV6Fresh.Terminal.PairInteraction
import RHV6Fresh.Terminal.RemainderRepresentation

/-! Read-only audit of existing declarations. No new closure theorem. -/
open RHV6Fresh
#check smoothedRemainder_eq_tsum_residueTerm
#check vonMangoldt_sq_sum_linear
#check compensation_closure_verdict
#check remainder_sqrt_growth_of_riemannHypothesis
#check collectiveBudget_iff_following_onLine
#check ownCellEnergyDensity_flat_iff
#check referenceCross_sign_changes
#check cpow_series_growth_fibre_zero
#print axioms smoothedRemainder_eq_tsum_residueTerm
#print axioms vonMangoldt_sq_sum_linear
#print axioms compensation_closure_verdict
#print axioms remainder_sqrt_growth_of_riemannHypothesis
#print axioms collectiveBudget_iff_following_onLine
#print axioms ownCellEnergyDensity_flat_iff
#print axioms referenceCross_sign_changes
#print axioms cpow_series_growth_fibre_zero
