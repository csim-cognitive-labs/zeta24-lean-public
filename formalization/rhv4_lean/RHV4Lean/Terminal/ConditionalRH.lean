/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV4Lean.Pending.ExperimentalInterMemberPiOverT
import RHV4Lean.Off.InterMemberSeparation
import RHV4Lean.Off.OffSameHeightPassage
import RHV4Lean.Terminal.Universalization

namespace RHV4Lean
open RHV3Lean

theorem thm_sameHeightPair_cannotSatisfyNext
    (z w : TUpperNonTrivialZetaZero)
    (hConsecutive : PZeroMembersConsecutive z.1 w.1)
    (hHeight : rZeroHeight w.1 = rZeroHeight z.1) :
    ¬ TowerSatisfiesNext z w := by
  intro hGrammar
  have hlt := thm_sameHeight_interMemberSeparation_lt_fullStep z w hHeight
  have hle := thm_preOff_progression_necessary z w hConsecutive hGrammar hHeight
  exact (not_lt_of_ge hle) hlt

/-- The mirror creates a nontrivial finite fibre. Its existing extraction
produces an actual consecutive pair, to which M9 and the sole premise apply.
No global adjacency of the original mirror pair is assumed. -/
theorem thm_offMirror_grammaticalIncompatibility
    (z : TUpperNonTrivialZetaZero) (hOff : PIsOffCriticalLine z.1) : False := by
  obtain ⟨P, hPositive, hHeight, _⟩ :=
    thm_rhv4_off_exists_positive_sameHeight_distinctRadial_passage ⟨z, hOff⟩
  let a : TUpperNonTrivialZetaZero := ⟨P.zEarlierMember, hPositive⟩
  have hLater : 0 < rZeroHeight P.zLaterMember := by rw [hHeight]; exact hPositive
  let b : TUpperNonTrivialZetaZero := ⟨P.zLaterMember, hLater⟩
  exact thm_sameHeightPair_cannotSatisfyNext a b P.hConsecutive hHeight
    (thm_authenticPair_mustSatisfyNext a b P.hConsecutive)

theorem thm_noOff (z : TUpperNonTrivialZetaZero) : ¬ PIsOffCriticalLine z.1 :=
  thm_offMirror_grammaticalIncompatibility z

theorem thm_genuineZero_onCriticalLine (z : TUpperNonTrivialZetaZero) :
    rZeroRadialPosition z.1 = (1 : ℝ) / 2 := by
  by_contra h
  exact thm_noOff z h

theorem riemannHypothesis_rhv4 : RiemannHypothesis :=
  riemannHypothesis_of_rhv4_allUpperCentral thm_genuineZero_onCriticalLine

end RHV4Lean
