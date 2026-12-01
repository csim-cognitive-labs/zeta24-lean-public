/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV3Lean.Objects.TowerGrammarMorphism

/-!
# Exact obstruction to the proposed universal rank-successor theorem

`TTowerMemberTransition` stores two members and two states but no passage,
consecutivity, or event-consumption law.  Consequently it admits reflexive
values, on which `memberPrimeRank right = memberPrimeRank left + 1` is false.
-/

namespace RHV4Lean

open RHV3Lean

def reflexiveTowerTransition
    {z : TUpperNonTrivialZetaZero} (S : TTrueHarmonicTowerState z) :
    TTowerMemberTransition where
  zLeft := z
  zRight := z
  SLeft := S
  SRight := S

theorem thm_reflexiveTransition_not_memberPrimeRank_succ
    {z : TUpperNonTrivialZetaZero} (S : TTrueHarmonicTowerState z) :
    ¬ memberPrimeRank (reflexiveTowerTransition S).SRight =
      memberPrimeRank (reflexiveTowerTransition S).SLeft + 1 := by
  simp only [reflexiveTowerTransition]
  omega

/-- Hence the requested theorem cannot have the stated domain
`TTowerMemberTransition`: every inhabitant of `TTrueHarmonicTowerState z`
would immediately generate a counterexample. -/
theorem thm_no_universal_memberPrimeRank_succ
    {z : TUpperNonTrivialZetaZero} (S : TTrueHarmonicTowerState z) :
    ¬ (∀ Tr : TTowerMemberTransition,
      memberPrimeRank Tr.SRight = memberPrimeRank Tr.SLeft + 1) := by
  intro hUniversal
  exact thm_reflexiveTransition_not_memberPrimeRank_succ S
    (hUniversal (reflexiveTowerTransition S))

end RHV4Lean
