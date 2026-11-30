/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV5Fresh.Tower.M9AuthenticContacts
import RHV5Fresh.Off.IntrinsicContactTransport
import RHV5Fresh.Off.ExactMirrorDisplacement
import RHV5Fresh.Prime.ContactProgression

/-!
Deux vrais membres, deux occurrences M9, deux sélections recalculées.
L'écart effectif contient le déplacement de phase ET la différence des adresses
calculées. La borne de phase seule n'est pas une borne sur l'écart effectif.
-/

namespace RHV5Fresh
open RHV3Lean

theorem authentic_mirror_occurrences_distinct (z : TUpperNonTrivialZetaZero)
    (hOff : rZeroRadialPosition z.1 ≠ (1 : ℝ) / 2) :
    memberMZOccurrence (zUpperMirrorZero z) ≠ memberMZOccurrence z := by
  intro h
  have heq := thm_M9_memberOccurrence_injective h
  exact thm_offCriticalLine_mirror_distinct hOff (Subtype.ext_iff.mp heq)

theorem authentic_mirror_contacts_distinct (z : TUpperNonTrivialZetaZero)
    (hOff : rZeroRadialPosition z.1 ≠ (1 : ℝ) / 2) :
    (authenticStateFromZero z).contactMinus ≠
      (authenticStateFromZero (zUpperMirrorZero z)).contactMinus :=
  thm_effectiveMirror_contactMinus_ne (authenticStateFromZero z)
    (authenticStateFromZero (zUpperMirrorZero z)) hOff

theorem authentic_mirror_transport (z : TUpperNonTrivialZetaZero)
    (hOff : rZeroRadialPosition z.1 ≠ (1 : ℝ) / 2) :
    Real.log (authenticStateFromZero (zUpperMirrorZero z)).contactPlus -
        Real.log (authenticStateFromZero z).contactPlus =
        contactLogDisplacement (authenticStateFromZero z)
          (authenticStateFromZero (zUpperMirrorZero z)) ∧
      contactLogDisplacement (authenticStateFromZero z)
        (authenticStateFromZero (zUpperMirrorZero z)) ≠ 0 := by
  have h := thm_effectiveMirror_transport (authenticStateFromZero z)
    (authenticStateFromZero (zUpperMirrorZero z)) hOff
  exact ⟨h.1, h.2.1⟩

theorem authentic_mirror_displacement_exact (z : TUpperNonTrivialZetaZero) :
    contactLogDisplacement (authenticStateFromZero z)
        (authenticStateFromZero (zUpperMirrorZero z)) =
      mirrorPhaseDisplacement z +
        ((selectedAddress (zUpperMirrorZero z) : ℝ) - (selectedAddress z : ℝ)) *
          (Real.pi / rZeroHeight z.1) := by
  change Real.log (authenticStateFromZero (zUpperMirrorZero z)).contactMinus -
    Real.log (authenticStateFromZero z).contactMinus = _
  rw [authenticContactMinus_eq_incidence, authenticContactMinus_eq_incidence,
    (trueTowerOf (zUpperMirrorZero z)).incidence_eq, (trueTowerOf z).incidence_eq,
    Real.log_exp, Real.log_exp,
    (trueTowerOf (zUpperMirrorZero z)).logIncidence_eq,
    (trueTowerOf z).logIncidence_eq, thm_trueTower_phase, thm_trueTower_phase]
  change (Real.arctan (rZeroHeight (zMirrorZero z.1) /
      rZeroRadialPosition (zMirrorZero z.1)) + _) / rZeroHeight (zMirrorZero z.1) - _ = _
  rw [thm_mirror_sameHeight, thm_mirror_radialPosition]
  unfold mirrorPhaseDisplacement
  ring

/-- Voisinage arithmétique produit sans confondre cellule et bloc singleton. -/
theorem authentic_occurrence_successor {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1) :
    memberMZOccurrence w = fnPrimeSuccessor (nZeroSourceIndex z.1) :=
  thm_M9_memberOccurrence_succ_of_passage ⟨z.1, w.1, hc⟩ z.2 w.2

theorem authentic_passage_positive {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1) :
    0 < (memberMZOccurrence w : ℝ) - (memberMZOccurrence z : ℝ) := by
  have hi := thm_zeroSourceIndex_succ_of_consecutive z.2 hc
  have hp : memberMZOccurrence z < memberMZOccurrence w := by
    rw [thm_M9_memberOccurrence_eq_canonicalAnchor,
      thm_M9_memberOccurrence_eq_canonicalAnchor,
      thm_M9_canonicalAnchor_eq_primeAtZeroSourceIndex,
      thm_M9_canonicalAnchor_eq_primeAtZeroSourceIndex]
    exact thm_primeAtRank_strictMono (by omega)
  exact sub_pos.mpr (by exact_mod_cast hp)

end RHV5Fresh
