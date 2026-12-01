/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV5Fresh.Off.M9AuthenticMirror

/-!
Portée de la tentative M : succession des occurrences et recul des contacts
ne comparent pas les mêmes quantités. Aucun recul effectif n'est postulé ici.
Les prémisses des lemmes de portée ci-dessous ne sont pas des lois terminales.
-/

namespace RHV5Fresh.Diagnostics
open RHV3Lean

/-- Si le sommet recule malgré la succession, les deux occurrences sont dans
la cellule du premier membre. La succession seule n'exclut pas ce cas. -/
theorem authentic_retreat_localizes_both_occurrences
    {z w : TUpperNonTrivialZetaZero}
    (hc : PZeroMembersConsecutive z.1 w.1)
    (hretreat : (authenticStateFromZero w).contactPlus ≤
      (authenticStateFromZero z).contactPlus) :
    (authenticStateFromZero z).contactMinus ≤ (memberMZOccurrence z : ℝ) ∧
    (memberMZOccurrence z : ℝ) < (memberMZOccurrence w : ℝ) ∧
    (memberMZOccurrence w : ℝ) < (authenticStateFromZero z).contactPlus := by
  exact ⟨(authentic_occurrence_localized z).1,
    sub_pos.mp (authentic_passage_positive hc),
    lt_of_lt_of_le (authentic_occurrence_localized w).2 hretreat⟩

/-- La contradiction de localisation nécessite une exclusion du successeur
hors de la cellule initiale. Cette exclusion n'est pas produite par ce lemme. -/
theorem authentic_retreat_excludes_successor_beyond_cell
    {z w : TUpperNonTrivialZetaZero}
    (hretreat : (authenticStateFromZero w).contactPlus ≤
      (authenticStateFromZero z).contactPlus) :
    ¬ (authenticStateFromZero z).contactPlus ≤ (memberMZOccurrence w : ℝ) := by
  intro hexit
  exact (not_lt_of_ge (le_trans hretreat hexit))
    (authentic_occurrence_localized w).2

/-- Identité sur les contacts effectivement sélectionnés : le signe de la
phase seule ne donne pas celui du transport effectif. -/
theorem authentic_mirror_retreat_iff_corrected_phase
    (z : TUpperNonTrivialZetaZero) :
    contactLogDisplacement (authenticStateFromZero z)
      (authenticStateFromZero (zUpperMirrorZero z)) < 0 ↔
    mirrorPhaseDisplacement z +
      ((selectedAddress (zUpperMirrorZero z) : ℝ) - (selectedAddress z : ℝ)) *
        (Real.pi / rZeroHeight z.1) < 0 := by
  rw [authentic_mirror_displacement_exact]

end RHV5Fresh.Diagnostics

#print axioms RHV5Fresh.Diagnostics.authentic_retreat_localizes_both_occurrences
#print axioms RHV5Fresh.Diagnostics.authentic_retreat_excludes_successor_beyond_cell
#print axioms RHV5Fresh.Diagnostics.authentic_mirror_retreat_iff_corrected_phase

-- Première implication proposée non produite : uniquement vérification du TYPE.
#check (∀ z : RHV3Lean.TUpperNonTrivialZetaZero,
  RHV3Lean.rZeroRadialPosition z.1 ≠ (1 : ℝ) / 2 →
  RHV3Lean.PZeroMembersConsecutive z.1 (RHV3Lean.zUpperMirrorZero z).1 →
  RHV5Fresh.contactLogDisplacement (RHV5Fresh.authenticStateFromZero z)
    (RHV5Fresh.authenticStateFromZero (RHV3Lean.zUpperMirrorZero z)) < 0)
