/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV4Lean.Prime.ContactProgression
import RHV4Lean.Tower.TowerOfTrueZero

namespace RHV4Lean
open RHV3Lean

/-- Successive complete events in the existing canonical prime history. -/
def GrammarNext (e eNext : TPrimeGapEvent) : Prop := eNext = e.next

/-- The events are read from the two genuine members by the existing M9 map. -/
def TowerSatisfiesNext (z w : TUpperNonTrivialZetaZero) : Prop :=
  GrammarNext (memberGrammarRightEvent z) (memberGrammarRightEvent w)

/-- Inter-Tower separation at the common reference stage, never an internal step.
At equal height the signed difference is independent of the common stage. -/
noncomputable def interMemberLogSeparation (z w : TUpperNonTrivialZetaZero) : ℝ :=
  |(trueTowerOf w).logIncidence 0 - (trueTowerOf z).logIncidence 0|

noncomputable def requiredInterMemberProgression (z : TUpperNonTrivialZetaZero) : ℝ :=
  Real.pi / rZeroHeight z.1

theorem thm_preOff_requiredFlexibleProgression (z : TUpperNonTrivialZetaZero) :
    requiredInterMemberProgression z = Real.pi / rZeroHeight z.1 := rfl

/-- SOURCE_LEMMA: thm_memberGrammarRank_succ_of_passage.
ASSUMPTION_MAP: the actual consecutive zero passage and positive endpoints.
CONCLUSION_MAP: equality of the actual next prime events, by event extensionality.
EXTRA_SCIENTIFIC_PREMISE = 0. No contact is identified with a prime. -/
theorem thm_authenticPair_mustSatisfyNext
    (z w : TUpperNonTrivialZetaZero)
    (hConsecutive : PZeroMembersConsecutive z.1 w.1) :
    TowerSatisfiesNext z w := by
  apply TPrimeGapEvent.ext
  exact thm_memberGrammarRank_succ_of_passage ⟨z.1, w.1, hConsecutive⟩ z.2 w.2

end RHV4Lean
