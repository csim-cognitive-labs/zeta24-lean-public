/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RhGapCriterion.Round26B4GrammarVoiceRow

/-!
# Round 26-CI — adaptateur grammaire première vers le canal Q

Ce fichier relie le noyau abstrait `Round26CHTwoLockAlgebra` à la grammaire première déjà
compilée. Il ne contient aucune hypothèse analytique nouvelle.

L'objet clé est `grammarWeight`, qui vaut `-1,0,+1`. Son carré vaut exactement l'indicateur
`0/1` d'une colonne de changement de famille : famille 0 -> 0, familles 2/4 -> 1.
Ainsi le canal `Q` de E059/E061 est exactement le complément de la variation quadratique des
places de changement. Aucune propriété de densité asymptotique de ces places n'est supposée.
-/

namespace RhGap

noncomputable section

/-- Indicateur entier d'une place de changement de la grammaire première. -/
def grammarChangeIndicator (n k : ℕ) : ℤ :=
  if gnat (n + k) % 6 = 0 then 0 else 1

/-- Le carré du poids grammatical est exactement l'indicateur de changement. -/
theorem grammarWeight_sq_eq_changeIndicator
    (n k : ℕ) (h : 2 ≤ n + k) :
    grammarWeight n k ^ 2 = grammarChangeIndicator n k := by
  have hc := gnat_class_even (show 1 ≤ n + k by omega)
  rcases hc with h0 | h2 | h4
  · rw [grammarWeight_eq_family_signed n k h]
    simp [grammarChangeIndicator, h0]
  · rw [grammarWeight_eq_family_signed n k h]
    simp [grammarChangeIndicator, h2]
  · rw [grammarWeight_eq_family_signed n k h]
    simp [grammarChangeIndicator, h4]

/-- Signe adjacent canonique dérivé de l'indicateur de changement : `+1` sur maintenance,
`-1` sur changement. -/
def grammarAdjacentSign (n k : ℕ) : ℤ :=
  1 - 2 * grammarChangeIndicator n k

/-- Le signe adjacent est exactement `1 - 2 * grammarWeight²`. -/
theorem grammarAdjacentSign_eq_one_sub_two_weight_sq
    (n k : ℕ) (h : 2 ≤ n + k) :
    grammarAdjacentSign n k = 1 - 2 * grammarWeight n k ^ 2 := by
  unfold grammarAdjacentSign
  rw [grammarWeight_sq_eq_changeIndicator n k h]

/-- Une colonne de maintenance donne le signe `+1`. -/
theorem grammarAdjacentSign_eq_one_of_family_zero
    (n k : ℕ) (h0 : gnat (n + k) % 6 = 0) :
    grammarAdjacentSign n k = 1 := by
  simp [grammarAdjacentSign, grammarChangeIndicator, h0]

/-- Une colonne de famille 2 donne le signe `-1`. -/
theorem grammarAdjacentSign_eq_neg_one_of_family_two
    (n k : ℕ) (h2 : gnat (n + k) % 6 = 2) :
    grammarAdjacentSign n k = -1 := by
  have h20 : gnat (n + k) % 6 ≠ 0 := by omega
  simp [grammarAdjacentSign, grammarChangeIndicator, h20]

/-- Une colonne de famille 4 donne le signe `-1`. -/
theorem grammarAdjacentSign_eq_neg_one_of_family_four
    (n k : ℕ) (h4 : gnat (n + k) % 6 = 4) :
    grammarAdjacentSign n k = -1 := by
  have h40 : gnat (n + k) % 6 ≠ 0 := by omega
  simp [grammarAdjacentSign, grammarChangeIndicator, h40]

end

end RhGap
