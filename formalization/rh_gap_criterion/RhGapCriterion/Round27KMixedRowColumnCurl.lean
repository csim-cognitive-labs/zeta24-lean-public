/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.Round27JOrderedRowPrefixRectangle
import RhGapCriterion.SemanticPairAssemblyWindow

/-!
# Round 27-K — circulation mixte du vrai rectangle ligne × colonne

Ce module réalise H11 comme objet algébrique exact, puis l'instancie sur le vrai couple miroir
et les deux vraies arêtes du `PairAssemblyWindow`. Il n'assume jamais que la circulation est
nulle. Au contraire, il prouve exactement ce que signifierait une telle annulation : le défaut
de ligne serait identique sur deux colonnes adjacentes; dans le vrai assembly, le défaut de la
première arête serait alors propagé à la seconde.

Ceci transforme H11 en sonde falsifiable et évite toute lecture abusive de
`double_refinement_commutes`.
-/

open Complex Finset

noncomputable section

namespace RhGap

/-- Différence source-sensitive entre deux lignes dans une colonne réelle. -/
noncomputable def sourceRowDifference
    (ρ σ : {z : ℂ // IsNontrivialZetaZero z}) (n k : ℕ) : ℂ :=
  zeroPrimeStepContribution ρ n k - zeroPrimeStepContribution σ n k

/-- Circulation discrète du rectangle minimal `2 lignes × 2 colonnes adjacentes`. -/
noncomputable def mixedRowColumnCurl
    (ρ σ : {z : ℂ // IsNontrivialZetaZero z}) (n k : ℕ) : ℂ :=
  zeroPrimeStepContribution ρ n k
    + zeroPrimeStepContribution σ n (k + 1)
    - zeroPrimeStepContribution ρ n (k + 1)
    - zeroPrimeStepContribution σ n k

/-- Identité algébrique fondamentale : le curl est la variation de la différence de lignes. -/
theorem mixedRowColumnCurl_eq_rowDifference_sub
    (ρ σ : {z : ℂ // IsNontrivialZetaZero z}) (n k : ℕ) :
    mixedRowColumnCurl ρ σ n k
      = sourceRowDifference ρ σ n k - sourceRowDifference ρ σ n (k + 1) := by
  unfold mixedRowColumnCurl sourceRowDifference
  ring

/-- Échanger les deux lignes change le signe de la circulation. -/
theorem mixedRowColumnCurl_swap
    (ρ σ : {z : ℂ // IsNontrivialZetaZero z}) (n k : ℕ) :
    mixedRowColumnCurl σ ρ n k = - mixedRowColumnCurl ρ σ n k := by
  unfold mixedRowColumnCurl
  ring

/-- Deux lignes identiques ont une circulation nulle. -/
theorem mixedRowColumnCurl_self
    (ρ : {z : ℂ // IsNontrivialZetaZero z}) (n k : ℕ) :
    mixedRowColumnCurl ρ ρ n k = 0 := by
  unfold mixedRowColumnCurl
  ring

/-- Une circulation nulle est EXACTEMENT la constance de la différence de lignes sur les deux
colonnes adjacentes. Ceci n'est pas une loi première; c'est la sémantique exacte de H11. -/
theorem mixedRowColumnCurl_eq_zero_iff_rowDifference_eq
    (ρ σ : {z : ℂ // IsNontrivialZetaZero z}) (n k : ℕ) :
    mixedRowColumnCurl ρ σ n k = 0
      ↔ sourceRowDifference ρ σ n k = sourceRowDifference ρ σ n (k + 1) := by
  rw [mixedRowColumnCurl_eq_rowDifference_sub, sub_eq_zero]

/-- Le même curl peut être lu exactement dans les différences successives des préfixes H3 du
vrai ordre, dès que les deux vraies lignes ont été localisées par Round27I. -/
theorem OrderedPositiveMirrorPairWitness.mixedCurl_eq_prefixStep_curl
    {T : ℝ} {ρ : {z : ℂ // IsNontrivialZetaZero z}}
    (W : OrderedPositiveMirrorPairWitness T ρ) (n k : ℕ) :
    mixedRowColumnCurl ρ (reflectConjZero ρ) n k
      = constellationOrderedRowPrefixStep T n k W.zeroIndex
        + constellationOrderedRowPrefixStep T n (k + 1) W.mirrorIndex
        - constellationOrderedRowPrefixStep T n (k + 1) W.zeroIndex
        - constellationOrderedRowPrefixStep T n k W.mirrorIndex := by
  obtain ⟨hz0, hm0⟩ := W.prefixSteps_exact n k
  obtain ⟨hz1, hm1⟩ := W.prefixSteps_exact n (k + 1)
  rw [hz0, hm0, hz1, hm1]
  rfl

namespace LocalizedMirrorPairPrimeWeldCase

variable {T : ℝ} (W : LocalizedMirrorPairPrimeWeldCase T)

/-- H11 instanciée sur les DEUX vraies arêtes du bloc d'assemblage pair-spécifique. -/
noncomputable def pairAssemblyMixedCurl : ℂ :=
  mixedRowColumnCurl W.zero (reflectConjZero W.zero) W.assemblyBlock.pStart 0

/-- Le défaut source-sensitive de la première arête est une différence de lignes non nulle. -/
theorem pairAssembly_first_rowDifference_ne_zero :
    sourceRowDifference W.zero (reflectConjZero W.zero) W.assemblyBlock.pStart 0 ≠ 0 := by
  intro hzero
  apply W.pairCouplingDefect_on_first_assembly_edge
  unfold sourceRowDifference at hzero
  exact sub_eq_zero.mp hzero

/-- Lecture exacte de l'hypothèse `curl=0` sur le vrai bloc : la différence de lignes de la
première arête est égale à celle de la seconde. -/
theorem pairAssembly_curl_eq_zero_iff_adjacent_rowDifference_eq :
    W.pairAssemblyMixedCurl = 0
      ↔ sourceRowDifference W.zero (reflectConjZero W.zero) W.assemblyBlock.pStart 0
        = sourceRowDifference W.zero (reflectConjZero W.zero) W.assemblyBlock.pStart 1 := by
  unfold pairAssemblyMixedCurl
  simpa using mixedRowColumnCurl_eq_zero_iff_rowDifference_eq
    W.zero (reflectConjZero W.zero) W.assemblyBlock.pStart 0

/-- Fait important pour l'audit de force : si une future loi prime-only imposait `curl=0`, elle
ne supprimerait PAS le défaut déjà présent; elle le PROPAGERAIT à la seconde arête. -/
theorem pairAssembly_curl_zero_propagates_defect_to_second_edge
    (hcurl : W.pairAssemblyMixedCurl = 0) :
    RowContributionDefect W.zero (reflectConjZero W.zero) W.assemblyBlock.pStart 1 := by
  have heq := W.pairAssembly_curl_eq_zero_iff_adjacent_rowDifference_eq.mp hcurl
  have hfirst := W.pairAssembly_first_rowDifference_ne_zero
  have hsecond :
      sourceRowDifference W.zero (reflectConjZero W.zero) W.assemblyBlock.pStart 1 ≠ 0 := by
    intro hz
    apply hfirst
    rw [heq, hz]
  unfold RowContributionDefect
  intro hsame
  apply hsecond
  unfold sourceRowDifference
  rw [hsame]
  simp

/-- Réciproquement, si une vraie loi de bord prime-only forçait l'égalité des deux lignes sur
la seconde arête, alors le vrai curl du bloc serait nécessairement non nul à cause du défaut de
la première arête. -/
theorem pairAssembly_curl_ne_zero_of_second_edge_rows_equal
    (hsecond :
      zeroPrimeStepContribution W.zero W.assemblyBlock.pStart 1
        = zeroPrimeStepContribution (reflectConjZero W.zero) W.assemblyBlock.pStart 1) :
    W.pairAssemblyMixedCurl ≠ 0 := by
  intro hcurl
  have hdef := W.pairAssembly_curl_zero_propagates_defect_to_second_edge hcurl
  exact hdef hsecond

end LocalizedMirrorPairPrimeWeldCase

end RhGap

#print axioms RhGap.mixedRowColumnCurl_eq_rowDifference_sub
#print axioms RhGap.mixedRowColumnCurl_swap
#print axioms RhGap.mixedRowColumnCurl_self
#print axioms RhGap.mixedRowColumnCurl_eq_zero_iff_rowDifference_eq
#print axioms RhGap.OrderedPositiveMirrorPairWitness.mixedCurl_eq_prefixStep_curl
#print axioms RhGap.LocalizedMirrorPairPrimeWeldCase.pairAssembly_first_rowDifference_ne_zero
#print axioms RhGap.LocalizedMirrorPairPrimeWeldCase.pairAssembly_curl_eq_zero_iff_adjacent_rowDifference_eq
#print axioms RhGap.LocalizedMirrorPairPrimeWeldCase.pairAssembly_curl_zero_propagates_defect_to_second_edge
#print axioms RhGap.LocalizedMirrorPairPrimeWeldCase.pairAssembly_curl_ne_zero_of_second_edge_rows_equal
