import Main
import RHV6Fresh.Terminal.ExactMeetingAudit

/-!
# H4b : aucune Tour OFF

`riemannHypothesis` est le théorème de **Levent Alpöge, avec Claude** (paquet externe `GRH`, Apache 2.0).
Notre apport se limite à l'équivalence `RHV6Fresh.no_carrier_iff_riemannHypothesis`.
-/

namespace RHClosure

/-- Il n'existe aucun porteur OFF (par la preuve externe). -/
theorem no_off_carrier : ∀ _ : RHV6Fresh.OffCarrier, False :=
  RHV6Fresh.no_carrier_iff_riemannHypothesis.mpr _root_.riemannHypothesis

end RHClosure

#print axioms RHClosure.no_off_carrier
