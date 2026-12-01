/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV3Lean.Objects.CountingRigidity
import RHV3Lean.Objects.TrueTowerState

/-!
# RHV4 — bloc premier lu par un état de contacts

Cette couche remplace la lecture singleton universelle par la lecture exacte déjà
produite par `CountingRigidity`: une cellule de contacts détermine deux rangs de
bord et donc un bloc fini de premiers de cardinal variable.

Aucune hypothèse `count = 1`, aucun rang cible, aucun premier cible et aucune
occurrence M9 n'entrent dans les définitions.
-/

namespace RHV5Fresh

open RHV3Lean

/-- Rang lu au bord gauche de la cellule propre d'un état de contacts. -/
noncomputable def contactBlockLeftRank
    {z : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z) : ℕ :=
  nCellLeftEdgeRank S.terminalCell

/-- Rang lu au bord droit de la cellule propre d'un état de contacts. -/
noncomputable def contactBlockRightRank
    {z : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z) : ℕ :=
  nCellRightEdgeRank S.terminalCell

/-- Nombre exact de premiers trouvés dans la cellule propre. -/
noncomputable def contactPrimeBlockCount
    {z : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z) : ℕ :=
  nCellFoundCount S.terminalCell

/-- Le cardinal du bloc est exactement la différence des rangs lus aux bords. -/
theorem thm_contactPrimeBlock_count_eq_rankDifference
    {z : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z) :
    contactPrimeBlockCount S =
      contactBlockRightRank S - contactBlockLeftRank S := by
  exact thm_cellFoundCount_eq_edgeRankDifference S.terminalCell

/-- Un premier canonique appartient à la cellule exactement lorsque son rang
appartient à l'intervalle de rangs lu aux deux contacts. -/
theorem thm_contactPrimeBlock_primeAtRank_iff_between
    {z : TUpperNonTrivialZetaZero}
    (S : TTrueHarmonicTowerState z) (nRank : ℕ) :
    fnPrimeAtRank nRank ∈ sAlgebraicIntervalFoundPrimes S.terminalCell ↔
      contactBlockLeftRank S ≤ nRank ∧
        nRank < contactBlockRightRank S := by
  exact thm_foundPrime_iff_rank_between S.terminalCell nRank

/-- La lecture du bloc ne déplace pas les contacts : deux cellules ayant les
mêmes bords ont les mêmes rangs, le même cardinal et le même premier central
lorsqu'il est défini par la couche historique de comptage. -/
theorem thm_contactPrimeBlock_readOnly
    {z₁ z₂ : TUpperNonTrivialZetaZero}
    (S₁ : TTrueHarmonicTowerState z₁)
    (S₂ : TTrueHarmonicTowerState z₂)
    (hMinus : S₁.contactMinus = S₂.contactMinus)
    (hPlus : S₁.contactPlus = S₂.contactPlus) :
    contactBlockLeftRank S₁ = contactBlockLeftRank S₂ ∧
      contactBlockRightRank S₁ = contactBlockRightRank S₂ ∧
        contactPrimeBlockCount S₁ = contactPrimeBlockCount S₂ := by
  have h := thm_countingReads_doesNotMoveContacts
    (tLeftInterval := S₁.terminalCell)
    (tRightInterval := S₂.terminalCell)
    hMinus hPlus
  exact ⟨h.1, h.2.1, h.2.2.1⟩

end RHV5Fresh
