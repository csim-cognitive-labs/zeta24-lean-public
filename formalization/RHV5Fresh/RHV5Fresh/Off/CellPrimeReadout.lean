/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV5Fresh.Off.HistoricalCellRecovery
import RHV5Fresh.Off.OrientedCell

/-!
# Lecture première intrinsèque d'une cellule et frontière M

Ce module teste le raccord terminal proposé en séparant trois assertions :

* le recul géométrique des deux contacts au même étage, déjà conséquence de la
  géométrie miroir ;
* la lecture arithmétique d'une cellule déjà donnée ;
* la soudure de cette lecture à l'occurrence `M^Z` du membre.

`primeReadFromTowerCell` vaut `0` si aucun événement premier n'a été franchi et,
sinon, le dernier premier canonique correspondant au rang `orientedReading`.
La définition ne choisit ni l'étage ni les contacts.
-/

namespace RHV5Fresh

open RHV3Lean

/-- Pour `β < 1/2`, le contact inférieur du miroir recule à tout étage commun. -/
theorem off_mirror_tower_retreat_sameStage
    (z : TUpperNonTrivialZetaZero)
    (hβ : rZeroRadialPosition z.1 < (1 : ℝ) / 2)
    (k : ℤ) :
    Real.log (contactMinusAt (zUpperMirrorZero z) k) <
      Real.log (contactMinusAt z k) := by
  have hshift := thm_mirrorPhaseDisplacement_eq_contactShift z k
  have hneg : mirrorPhaseDisplacement z < 0 :=
    (thm_mirrorPhaseDisplacement_neg_iff z).2 hβ
  linarith

/-- Le même recul vaut pour le contact supérieur. -/
theorem off_mirror_tower_retreat_sameStage_plus
    (z : TUpperNonTrivialZetaZero)
    (hβ : rZeroRadialPosition z.1 < (1 : ℝ) / 2)
    (k : ℤ) :
    Real.log (contactPlusAt (zUpperMirrorZero z) k) <
      Real.log (contactPlusAt z k) := by
  change
    Real.log (contactMinusAt (zUpperMirrorZero z) (k + 1)) <
      Real.log (contactMinusAt z (k + 1))
  exact off_mirror_tower_retreat_sameStage z hβ (k + 1)

/-- Dernier premier franchi par la cellule orientée. La valeur `0` signifie
qu'aucun premier n'a été franchi. Cette lecture intervient après la production
de la cellule et ne sélectionne aucun étage. -/
noncomputable def primeReadFromTowerCell
    (z : TUpperNonTrivialZetaZero) (k : ℤ) : ℕ :=
  if orientedReading z k = 0 then 0
  else fnPrimeAtRank (orientedReading z k - 1)

theorem primeReadFromTowerCell_eq_zero_iff
    (z : TUpperNonTrivialZetaZero) (k : ℤ) :
    primeReadFromTowerCell z k = 0 ↔ orientedReading z k = 0 := by
  unfold primeReadFromTowerCell
  by_cases h : orientedReading z k = 0
  · simp [h]
  · simp only [h, if_false]
    constructor
    · intro hp
      exact absurd hp (ne_of_gt (thm_primeAtRank_pos _))
    · intro hz
      exact hz.elim

/-- Raccord exact du lecteur local avec `M^Z`: lire l'occurrence du membre est
équivalent à lire son rang de comptage. Cette équivalence ne prétend pas que la
cellule d'un étage arbitraire réalise cette égalité. -/
theorem primeReadFromTowerCell_eq_memberOccurrence_iff
    (z : TUpperNonTrivialZetaZero) (k : ℤ) :
    primeReadFromTowerCell z k = memberMZOccurrence z ↔
      orientedReading z k = nEdgePrimeRank (memberMZOccurrence z : ℝ) := by
  rw [thm_edgeRank_occurrence]
  unfold primeReadFromTowerCell
  by_cases h0 : orientedReading z k = 0
  · rw [if_pos h0]
    constructor
    · intro heq
      exact ((Nat.ne_of_gt (thm_memberOccurrence_prime z).pos) heq.symm).elim
    · intro heq
      rw [h0] at heq
      omega
  · rw [if_neg h0, thm_memberOccurrence_eq_primeAtRank]
    constructor
    · intro h
      have hr : orientedReading z k - 1 = nZeroSourceIndex z.1 :=
        thm_primeAtRank_injective h
      omega
    · intro h
      congr 1
      omega

/-- La soudure des deux lectures, au même étage, aux deux occurrences propres
est incompatible avec un vrai membre OFF. C'est la composition mécanique du
lecteur avec la géométrie orientée et `M^Z=M`. -/
theorem off_mirror_sameStage_reads_own_occurrences_impossible
    (z : TUpperNonTrivialZetaZero)
    (hOff : PIsOffCriticalLine z.1)
    (k : ℤ) :
    ¬ (primeReadFromTowerCell z k = memberMZOccurrence z ∧
      primeReadFromTowerCell (zUpperMirrorZero z) k =
        memberMZOccurrence (zUpperMirrorZero z)) := by
  rintro ⟨hz, hm⟩
  have hz' := (primeReadFromTowerCell_eq_memberOccurrence_iff z k).mp hz
  have hm' :=
    (primeReadFromTowerCell_eq_memberOccurrence_iff (zUpperMirrorZero z) k).mp hm
  exact thm_off_mirror_weld_false z hOff (j := k) (k := k) le_rfl
    (fun _ => ⟨hz', hm'⟩) (fun _ => ⟨hz', hm'⟩)

/-- Une égalité brute des deux lecteurs ne les identifie à aucune occurrence.
Si on ajoute les deux raccords à `M^Z`, on obtient précisément la collision
réfutée par la distinction des occurrences miroir. -/
theorem off_mirror_equal_cell_read_cannot_be_both_own_occurrences
    (z : TUpperNonTrivialZetaZero)
    (hOff : PIsOffCriticalLine z.1)
    (k : ℤ)
    (hSame : primeReadFromTowerCell z k =
      primeReadFromTowerCell (zUpperMirrorZero z) k) :
    ¬ (primeReadFromTowerCell z k = memberMZOccurrence z ∧
      primeReadFromTowerCell (zUpperMirrorZero z) k =
        memberMZOccurrence (zUpperMirrorZero z)) := by
  rintro ⟨hz, hm⟩
  have hOccurrence : memberMZOccurrence z =
      memberMZOccurrence (zUpperMirrorZero z) := by
    rw [← hz, ← hm]
    exact hSame
  exact thm_e60_common_pivot_presupposes_collision z hOff hOccurrence

end RHV5Fresh

#print axioms RHV5Fresh.off_mirror_tower_retreat_sameStage
#print axioms RHV5Fresh.off_mirror_tower_retreat_sameStage_plus
#print axioms RHV5Fresh.primeReadFromTowerCell_eq_memberOccurrence_iff
#print axioms RHV5Fresh.off_mirror_sameStage_reads_own_occurrences_impossible

-- Frontière exacte : le type est vérifié, aucun terme ni axiome n'est introduit.
#check (∀ z : RHV3Lean.TUpperNonTrivialZetaZero,
  RHV3Lean.PIsOffCriticalLine z.1 →
  ∃ k : ℤ,
    RHV5Fresh.primeReadFromTowerCell z k = RHV5Fresh.memberMZOccurrence z ∧
    RHV5Fresh.primeReadFromTowerCell (RHV3Lean.zUpperMirrorZero z) k =
      RHV5Fresh.memberMZOccurrence (RHV3Lean.zUpperMirrorZero z))
