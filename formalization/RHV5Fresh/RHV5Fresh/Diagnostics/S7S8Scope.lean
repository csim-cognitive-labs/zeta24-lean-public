/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV5Fresh.Global.M9Port
import RHV5Fresh.Zeta.TrueOffMirror
import RHV5Fresh.Terminal.ConditionalRH
import RHV5Fresh.Terminal.Universalization

/-!
# Diagnostiques S7–S9 : rigidité de M9 et équivalence RH

**S8 (rigidité de M9)** : un membre OFF de la ligne critique possède un miroir de
même hauteur mais d'occurrence différente. Compilée par injectivité M9.

**S7 (restriction S8 au miroir OFF)** : la propriété « tout membre OFF a un miroir
OFF de même hauteur et même occurrence » est équivalente à RH par S8 ; elle traduit
l'absence de membres OFF.

**S9 (composition S8–S7)** : la conjonction de S8 et de l'hypothèse S7 est
contradictoire.
-/

namespace RHV5Fresh

open RHV3Lean

/-- **S8** : un membre OFF possède un miroir de même hauteur mais d'occurrence
différente. La rigidité de M9 (injectivité de l'occurrence) interdit au miroir de
partager l'occurrence du membre original, bien qu'il soit distinct dans le zéro. -/
theorem thm_S8_offMirror_notSamePrime (z : TUpperNonTrivialZetaZero)
    (hOff : PIsOffCriticalLine z.1) :
    ∃ m : TUpperNonTrivialZetaZero,
      m ≠ z ∧
      rZeroHeight m.1 = rZeroHeight z.1 ∧
      memberMZOccurrence m ≠ memberMZOccurrence z := by
  obtain ⟨m, hne, hH, _⟩ := trueOffMirror z hOff
  refine Exists.intro m ?_
  refine And.intro hne (And.intro hH ?_)
  intro hSame
  have : m = z := thm_M9_memberOccurrence_injective hSame
  exact hne this

/-- **S7** : la propriété « tout membre OFF de la ligne critique possède un miroir
OFF de même hauteur et même occurrence » est équivalente à RH. Sous cette hypothèse,
la rigidité M9 (injectivité) rend impossible l'existence d'un tel miroir distinct.
Donc aucun membre ne peut être OFF, et tous les membres supérieurs sont centraux.
Sous RH, tous les membres supérieurs sont centraux (aucun OFF), ce qui rend
l'hypothèse vacuously true. -/
theorem thm_S7_offMirrorSamePrime_iff_riemannHypothesis :
    (∀ z : TUpperNonTrivialZetaZero,
      PIsOffCriticalLine z.1 →
      ∃ m : TUpperNonTrivialZetaZero,
        m ≠ z ∧
        rZeroHeight m.1 = rZeroHeight z.1 ∧
        memberMZOccurrence m = memberMZOccurrence z) ↔
    RiemannHypothesis := by
  constructor
  · intro hHyp
    have hNoOff : ∀ z : TUpperNonTrivialZetaZero, ¬ PIsOffCriticalLine z.1 := by
      intro z hOff
      obtain ⟨m, hne, hH, hSame⟩ := hHyp z hOff
      exact hne (thm_M9_memberOccurrence_injective hSame)
    have hAllCentral : ∀ z : TUpperNonTrivialZetaZero,
        rZeroRadialPosition z.1 = (1 : ℝ) / 2 := by
      intro z
      by_contra hne
      exact hNoOff z hne
    exact riemannHypothesis_of_rhv4_allUpperCentral hAllCentral
  · intro hRH z hOff
    exfalso
    have : rZeroRadialPosition z.1 = (1 : ℝ) / 2 :=
      thm_upperCentral_of_riemannHypothesis hRH z
    exact hOff this

/-- **S9** : la conjonction de S8 (rigidité M9) et de l'hypothèse S7 est
contradictoire. -/
theorem thm_S9_offMirror_terminal (z : TUpperNonTrivialZetaZero)
    (hOff : PIsOffCriticalLine z.1)
    (hSame : ∀ m : TUpperNonTrivialZetaZero,
      m ≠ z →
      rZeroHeight m.1 = rZeroHeight z.1 →
      memberMZOccurrence m = memberMZOccurrence z) :
    False := by
  obtain ⟨m, hne, hH, hne'⟩ := thm_S8_offMirror_notSamePrime z hOff
  exact hne' (hSame m hne hH)

end RHV5Fresh
