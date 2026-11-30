/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV5Fresh.Global.M9Port
import RHV5Fresh.Prime.HeightEventPrimeGap
import RHV5Fresh.Zeta.TrueOffMirror

/-!
# La loi de fibre : la fibre de hauteur porte l'occurrence `M^Z = M`

Transformation de la prémisse (2026-09-18). La loi de sortie de cellule (A10,
existentielle sur des états) est remplacée par la loi énoncée sur le **transport**
membre → fibre → occurrence dans `M^Z` : deux membres de la même fibre de hauteur
portent la **même occurrence** dans `M^Z`. Tout ce qui l'entoure est compilé sans
hypothèse : `M^Z = M` (M9a), l'unicité de l'occurrence par membre (injectivité), son
avance au premier suivant sur tout passage consécutif, et le fait que le nœud de
hauteur (grammaire d'événements de hauteur) est commun à toute la fibre.

Portée exacte, compilée ici : cette loi équivaut à « deux membres de même hauteur
sont le même membre » (`thm_fibreOccurrenceLaw_iff_fibreSingleton`). Elle n'est ni
prouvée ni réfutée dans ce dépôt ; elle est portée dans la signature du terminal.
-/

namespace RHV5Fresh
open RHV3Lean

/-- **Loi de fibre** : la fibre de hauteur porte l'occurrence `M^Z = M`. -/
def PFibreOccurrenceLaw : Prop :=
  ∀ z w : TUpperNonTrivialZetaZero,
    rZeroHeight w.1 = rZeroHeight z.1 → memberMZOccurrence w = memberMZOccurrence z

/-- Sous la loi de fibre, même hauteur ⇒ même membre (par unicité M9 de l'occurrence). -/
theorem thm_fibreLaw_sameHeight_sameMember (h : PFibreOccurrenceLaw)
    {z w : TUpperNonTrivialZetaZero} (hH : rZeroHeight w.1 = rZeroHeight z.1) : w = z :=
  thm_M9_memberOccurrence_injective (h z w hH)

/-- Portée exacte de la loi : elle équivaut à « chaque fibre de hauteur est un singleton ». -/
theorem thm_fibreOccurrenceLaw_iff_fibreSingleton :
    PFibreOccurrenceLaw ↔
      ∀ z w : TUpperNonTrivialZetaZero, rZeroHeight w.1 = rZeroHeight z.1 → w = z := by
  constructor
  · intro h z w hH; exact thm_fibreLaw_sameHeight_sameMember h hH
  · intro h z w hH; rw [h z w hH]

/-- Forme « soudure » : si l'occurrence de chaque membre est celle de son nœud de
hauteur, la loi de fibre tient. -/
theorem thm_fibreLaw_of_heightNodeWeld
    (hweld : ∀ z : TUpperNonTrivialZetaZero,
      memberMZOccurrence z = nHeightEventMZOccurrence (heightEventOf z)) :
    PFibreOccurrenceLaw := by
  intro z w hH
  rw [hweld z, hweld w]
  exact thm_rhv4_betaChange_does_not_increment_primeEvent hH

/-- La soudure au nœud de hauteur est exactement l'égalité des deux index. -/
theorem thm_heightNodeWeld_iff_indices_eq (z : TUpperNonTrivialZetaZero) :
    memberMZOccurrence z = nHeightEventMZOccurrence (heightEventOf z) ↔
      nZeroSourceIndex z.1 = nZeroHeightEventIndex (tZeroHeightEvent z) := by
  rw [thm_M9_memberOccurrence_eq_canonicalAnchor, thm_M9_canonicalAnchor_eq_primeAtZeroSourceIndex,
    heightEventOf, thm_heightEventMZOccurrence_eq_canonicalPrime_unconditional,
    nHeightEventCanonicalPrime]
  exact ⟨fun h => thm_primeAtRank_injective h, fun h => by rw [h]⟩

/-- Sous la loi de fibre, aucun membre n'est hors de la ligne critique : le miroir
d'un membre OFF est un membre distinct de la même fibre. -/
theorem thm_noOff_of_fibreOccurrenceLaw (h : PFibreOccurrenceLaw)
    (z : TUpperNonTrivialZetaZero) : ¬ PIsOffCriticalLine z.1 := by
  intro hOff
  obtain ⟨m, hne, hH, _⟩ := trueOffMirror z hOff
  exact hne (thm_fibreLaw_sameHeight_sameMember h hH)

end RHV5Fresh
