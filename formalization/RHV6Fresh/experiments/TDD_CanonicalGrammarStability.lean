/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV6Fresh.Grammar.Mod6Rigidity

/-! E363: TDD des invariants canoniques observés par E358–E362.
Les comptages de fenêtres ne sont pas des axiomes Lean. -/
namespace RHV6Fresh

theorem canonical_gap_class_of_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp3 : 3 < p) (hq3 : 3 < q) (hpq : p ≤ q) :
    gapClass6 p q = 0 ∨ gapClass6 p q = 2 ∨ gapClass6 p q = 4 :=
  gapClass6_mem (prime_goodMod6 p hp hp3) (prime_goodMod6 q hq hq3) hpq

theorem canonical_nonzero_transition_alternation {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp3 : 3 < p) (hq3 : 3 < q) (hr3 : 3 < r)
    (hpq : p ≤ q) (hqr : q ≤ r)
    (h₁ : gapClass6 p q ≠ 0) (h₂ : gapClass6 q r ≠ 0) :
    gapClass6 p q ≠ gapClass6 q r :=
  primeGapClass6_alternates hp hq hr hp3 hq3 hr3 hpq hqr h₁ h₂

#print axioms canonical_gap_class_of_primes
#print axioms canonical_nonzero_transition_alternation
end RHV6Fresh
