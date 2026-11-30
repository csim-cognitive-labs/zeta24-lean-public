/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV5Fresh.Core.Zeta

/-!
# Core/Passage — Passages consécutifs : ancres et index

Deux zéros consécutifs forment un passage. Ce module fournit l'interface simple
pour convertir un passage en paire de zéros supérieurs, et dérive l'avance d'index.

Aucun premier, aucune Tour. Les passages forment le lien entre deux zéros successifs.
-/

namespace RHV3Lean.TZeroPassage

/-- Extrémité d'entrée comme membre supérieur, dès que sa hauteur est positive. -/
def earlierUpper (P : TZeroPassage) (h : 0 < rZeroHeight P.zEarlierMember) :
    TUpperNonTrivialZetaZero := ⟨P.zEarlierMember, h⟩

/-- Extrémité de sortie comme membre supérieur, dès que sa hauteur est positive. -/
def laterUpper (P : TZeroPassage) (h : 0 < rZeroHeight P.zLaterMember) :
    TUpperNonTrivialZetaZero := ⟨P.zLaterMember, h⟩

end RHV3Lean.TZeroPassage

namespace RHV5Fresh
open RHV3Lean

/-- Le successeur dans un passage consécutif a une hauteur strictement positive dès que
le prédécesseur en a une. -/
theorem thm_passage_laterHeight_pos (P : TZeroPassage) (h : 0 < rZeroHeight P.zEarlierMember) :
    0 < rZeroHeight P.zLaterMember := by
  have hprec := P.hConsecutive.1
  rw [thm_zeroMemberPrecedes_iff_height_radial_lex P.zEarlierMember P.zLaterMember] at hprec
  rcases hprec with hlt | ⟨heq, _hrad⟩
  · linarith
  · rw [← heq]; exact h

/-- Dans un passage consécutif, l'index du successeur vaut celui du prédécesseur plus un. -/
theorem thm_passage_index_succ' (P : TZeroPassage) (h : 0 < rZeroHeight P.zEarlierMember) :
    nZeroSourceIndex P.zLaterMember = nZeroSourceIndex P.zEarlierMember + 1 :=
  thm_zeroSourceIndex_succ_of_consecutive h P.hConsecutive

end RHV5Fresh
