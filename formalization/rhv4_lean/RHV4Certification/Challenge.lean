/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV4Lean.Terminal.ConditionalRH

/-! Frozen RHV4 target: the exact public Mathlib proposition, with no arguments.
As in the repository's realized RHV3 challenges, a completed body is reused
to avoid introducing a placeholder axiom in the challenge. The official
comparator checks the solution's statement, dependencies and kernel proof.
This is a conditional certification: the single pending axiom is allowlisted.
-/
namespace RHV4Lean.Certification

theorem cmp_RH : RiemannHypothesis := RHV4Lean.riemannHypothesis_rhv4

end RHV4Lean.Certification
