/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV6Fresh.Grammar.Mod6Rigidity
import RHV6Fresh.Terminal.PrimeGrammarQuantitative

/-!
# TDD E355--E357 — grammaire des fenêtres fixes

Ce TDD porte uniquement les invariants exacts réutilisés par les expériences :
classes modulo six, alternance des transitions non nulles et additivité du
reste entre fenêtres. Les fréquences, similarités et règles d'ordre mesurées
par E355--E357 ne sont pas introduites comme axiomes.
-/

namespace RHV6Fresh

open RHV3Lean ArithmeticFunction

theorem fixed_window_prime_gap_class_in_grammar
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp3 : 3 < p) (hq3 : 3 < q)
    (hpq : p ≤ q) :
    gapClass6 p q = 0 ∨ gapClass6 p q = 2 ∨ gapClass6 p q = 4 := by
  exact gapClass6_mem (prime_goodMod6 p hp hp3) (prime_goodMod6 q hq hq3) hpq

theorem fixed_window_nonzero_transitions_alternate
    {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp3 : 3 < p) (hq3 : 3 < q) (hr3 : 3 < r)
    (hpq : p ≤ q) (hqr : q ≤ r)
    (h₁ : gapClass6 p q ≠ 0) (h₂ : gapClass6 q r ≠ 0) :
    gapClass6 p q ≠ gapClass6 q r := by
  exact primeGapClass6_alternates hp hq hr hp3 hq3 hr3 hpq hqr h₁ h₂

theorem fixed_window_remainder_raccord
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    windowResidual a c = windowResidual a b + windowResidual b c := by
  unfold windowResidual
  exact (Finset.sum_Ico_consecutive gapResidual hab hbc).symm

/- La condition de stabilité critique reste volontairement explicite :
les observations de 5000 écarts ne la démontrent pas. -/
def FixedWindowCriticalCandidate (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ m : ℕ,
    |windowResidual 0 m + 2 - Real.log (fnPrimeAtRank m)| ≤
      C * Real.sqrt (fnPrimeAtRank m) * Real.log (fnPrimeAtRank m) ^ 2

theorem fixed_window_critical_candidate_implies_RH
    (h : FixedWindowCriticalCandidate C) : RiemannHypothesis := by
  exact riemannHypothesis_of_cumulative_residual_bound ⟨C, h.2⟩

#print axioms fixed_window_prime_gap_class_in_grammar
#print axioms fixed_window_nonzero_transitions_alternate
#print axioms fixed_window_remainder_raccord
#print axioms fixed_window_critical_candidate_implies_RH

end RHV6Fresh
