/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV5Fresh.Off.EffectiveMirror

/-!
Transport intrinsèque entre états fournis, sans adresse ni synchronisation.
La largeur impose une translation commune des deux logarithmes. Le miroir OFF
impose que cette translation soit non nulle, pas qu'elle soit nulle. Aucun état
authentique ni raccord à une occurrence arithmétique n'est supposé construit ici.
-/

namespace RHV5Fresh
open RHV3Lean

noncomputable def contactLogDisplacement
    {z w : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z) (W : TTrueHarmonicTowerState w) : ℝ :=
  Real.log (effectiveContactMinus W) - Real.log (effectiveContactMinus S)

theorem thm_sameHeight_contact_transport
    {z w : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z) (W : TTrueHarmonicTowerState w)
    (hHeight : rZeroHeight w.1 = rZeroHeight z.1) :
    Real.log (effectiveContactPlus W) - Real.log (effectiveContactPlus S) =
      contactLogDisplacement S W := by
  have hs := S.consecutive_width
  have hw := W.consecutive_width
  rw [hHeight] at hw
  change Real.log W.contactPlus - Real.log S.contactPlus =
    Real.log W.contactMinus - Real.log S.contactMinus
  linarith

theorem thm_contact_transport_reverse
    {z w : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z) (W : TTrueHarmonicTowerState w) :
    contactLogDisplacement W S = -contactLogDisplacement S W := by
  unfold contactLogDisplacement
  ring

theorem thm_sameHeight_zero_transport_iff_same_left
    {z w : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z) (W : TTrueHarmonicTowerState w) :
    contactLogDisplacement S W = 0 ↔
      effectiveContactMinus S = effectiveContactMinus W := by
  constructor
  · intro h
    have he := congrArg Real.exp (sub_eq_zero.mp h)
    simpa only [Real.exp_log (thm_effectiveContactMinus_positive S),
      Real.exp_log (thm_effectiveContactMinus_positive W)] using he.symm
  · intro h
    unfold contactLogDisplacement
    rw [h, sub_self]

theorem thm_effectiveMirror_transport_ne_zero
    {z : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z)
    (W : TTrueHarmonicTowerState (zUpperMirrorZero z))
    (hOff : rZeroRadialPosition z.1 ≠ (1 : ℝ) / 2) :
    contactLogDisplacement S W ≠ 0 := by
  intro h
  exact thm_effectiveMirror_contactMinus_ne S W hOff
    ((thm_sameHeight_zero_transport_iff_same_left S W).mp h)

theorem thm_effectiveMirror_transport
    {z : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z)
    (W : TTrueHarmonicTowerState (zUpperMirrorZero z))
    (hOff : rZeroRadialPosition z.1 ≠ (1 : ℝ) / 2) :
    Real.log (effectiveContactPlus W) - Real.log (effectiveContactPlus S) =
        contactLogDisplacement S W ∧
      contactLogDisplacement S W ≠ 0 ∧
      contactLogDisplacement W S = -contactLogDisplacement S W :=
  ⟨thm_sameHeight_contact_transport S W (thm_mirror_sameHeight z.1),
    thm_effectiveMirror_transport_ne_zero S W hOff,
    thm_contact_transport_reverse S W⟩

end RHV5Fresh
