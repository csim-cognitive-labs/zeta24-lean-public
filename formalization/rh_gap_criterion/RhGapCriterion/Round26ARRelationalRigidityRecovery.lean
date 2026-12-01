/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.CoupledRigidGrammar
import RhGapCriterion.Round26B4LosslessRigiditySpine
import RhGapCriterion.Round26B4OrderedGapPositionInterface
import RhGapCriterion.Round26B4OrbitInternalDefect
import RhGapCriterion.Round26B4ReflectedPairLabelledTransport
import RhGapCriterion.PrimeDeterminedZeroRecovery
import RhGapCriterion.ZeroPrimeIntruderExclusion

/-!
# Tour 10AR — récupération de la rigidité relationnelle réellement compilée

Ce module remplace le diagnostic terminal fondé sur un simple empilement de champs par une
composition explicite des théorèmes relationnels déjà présents dans le corpus.

Il ne crée aucune nouvelle grammaire, aucun nouvel alphabet, aucun placement `Φ`, aucun axiome
et aucune hypothèse équivalente à RH. La seule nouvelle `def` est un `Prop` qui nomme la
conjonction récupérée.

Deux faits sont distingués formellement :

1. sous `Re ρ ≠ 1/2`, le même vrai zéro, son réfléchi, sa collision de hauteur, une vraie
   colonne première, les lois grammaticales de cette colonne, la séparation complexe LEFT/RIGHT,
   le transport LEFT/RIGHT/REST et les deux déterminations globales sont simultanément présents ;
2. puisque toutes ces clauses sont des conséquences de l'hypothèse hors ligne, leur simple
   conjonction n'ajoute aucune force logique à cette hypothèse. La fermeture terminale doit donc
   consommer une contrainte indépendante réellement prouvée, et non seulement ré-empiler les
   conséquences déjà obtenues de `hoff`.

Aucune conclusion RH n'est revendiquée ici.
-/

open Complex Finset ComplexConjugate

noncomputable section

namespace RhGap

/-- Un défaut de la paire réfléchie existe sur une colonne canonique située dans la zone
`n ≥ 2`, où toutes les lois grammaticales de `Basic.lean` et le poids grammatical signé sont
applicables sans cas initiaux.

La preuve n'utilise aucune propriété nouvelle : si les deux lignes avaient les mêmes
incréments à partir de `2`, leur différence de résidus serait constante à partir de `p 2` ;
la non-bornitude déjà compilée de cette différence donne la contradiction. Les indices `0` et
`1` sont exclus en choisissant un seuil supérieur ou égal aux trois premières normes. -/
theorem offline_orbit_internal_defect_ge_two
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    ∃ j : ℕ, 2 ≤ j ∧
      zeroPrimeStepContribution ρ j 0
        ≠ zeroPrimeStepContribution (reflectConjZero ρ) j 0 := by
  have hre0 : 0 < (ρ : ℂ).re := (isNontrivialZetaZero_re_mem_Ioo ρ.property).1
  have hre1 : (ρ : ℂ).re < 1 := (isNontrivialZetaZero_re_mem_Ioo ρ.property).2
  by_contra hnone
  have hstep : ∀ j : ℕ, 2 ≤ j →
      zeroPrimeStepContribution ρ j 0
        = zeroPrimeStepContribution (reflectConjZero ρ) j 0 := by
    intro j hj
    by_contra hne
    exact hnone ⟨j, hj, hne⟩
  let D : ℕ → ℂ := fun j =>
    nontrivialZeroResidueTerm (p j) ρ
      - nontrivialZeroResidueTerm (p j) (reflectConjZero ρ)
  have hrec : ∀ j : ℕ, 2 ≤ j → D (j + 1) = D j := by
    intro j hj
    have h := hstep j hj
    unfold zeroPrimeStepContribution at h
    simp only [Nat.add_zero] at h
    dsimp [D]
    linear_combination h
  have hconst : ∀ j : ℕ, 2 ≤ j → D j = D 2 := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => rfl
    | succ j hj ih =>
        rw [hrec j hj, ih]
  have hσ : reflectConjZero ρ
      = (⟨1 - conj (ρ : ℂ), isNontrivialZetaZero_reflectConj ρ.property hre0 hre1⟩
          : {ρ : ℂ // IsNontrivialZetaZero ρ}) := Subtype.ext rfl
  let M : ℝ := max ‖D 0‖ (max ‖D 1‖ ‖D 2‖)
  have h0 : ‖D 0‖ ≤ M := by
    dsimp [M]
    exact le_max_left _ _
  have h1 : ‖D 1‖ ≤ M := by
    dsimp [M]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have h2 : ‖D 2‖ ≤ M := by
    dsimp [M]
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨j, hj⟩ := reflected_residue_difference_unbounded hre0 hre1 hoff M
  have hj' : M < ‖D j‖ := by
    rw [← hσ] at hj
    simpa [D] using hj
  have hj2 : 2 ≤ j := by
    by_contra hnot
    have hjcases : j = 0 ∨ j = 1 := by omega
    rcases hjcases with rfl | rfl
    · exact (not_lt_of_ge h0) hj'
    · exact (not_lt_of_ge h1) hj'
  rw [hconst j hj2] at hj'
  exact (not_lt_of_ge h2) hj'

/-- **Dichotomie exacte sur la colonne défaillante.** Un défaut réfléchi peut être choisi
après les cas initiaux. Sur cette même colonne, la grammaire canonique impose exactement l'une
des deux situations :

* famille `0` : maintenance, donc `grammarWeight = 0` ; le poids grammatical annule la lecture
  de la différence individuelle sur cette colonne ;
* famille `2` ou `4` : `grammarWeight ≠ 0`, donc le défaut individuel se transporte
  exactement dans `grammarVoiceStep` par
  `rowContributionDefect_grammarVoiceStep_iff_of_weight_ne_zero`.

Ce théorème ne dit pas qu'une colonne défaillante de famille `2/4` existe toujours. Il localise
exactement ce qui est déjà forcé et ce qui ne l'est pas. -/
theorem offline_defect_column_grammar_dichotomy
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    ∃ n : ℕ, 2 ≤ n ∧
      RowContributionDefect ρ (reflectConjZero ρ) n 0 ∧
      ((gnat n % 6 = 0 ∧ grammarWeight n 0 = 0) ∨
        ((gnat n % 6 = 2 ∨ gnat n % 6 = 4) ∧
          grammarWeight n 0 ≠ 0 ∧
          grammarVoiceStep ρ n 0 ≠ grammarVoiceStep (reflectConjZero ρ) n 0)) := by
  obtain ⟨n, hn, hdef⟩ := offline_orbit_internal_defect_ge_two hoff
  have hfamily : gnat n % 6 = 0 ∨ gnat n % 6 = 2 ∨ gnat n % 6 = 4 :=
    gap_mod6_exhaustive (by omega : 1 ≤ n)
  have hweight :
      grammarWeight n 0
        = (if gnat n % 6 = 4 then (1 : ℤ) else 0)
          - (if gnat n % 6 = 2 then (1 : ℤ) else 0) := by
    simpa using grammarWeight_eq_family_signed n 0 (by simpa using hn)
  refine ⟨n, hn, hdef, ?_⟩
  rcases hfamily with h0 | h2 | h4
  · left
    refine ⟨h0, ?_⟩
    rw [hweight, h0]
    norm_num
  · right
    have hw : grammarWeight n 0 ≠ 0 := by
      rw [hweight, h2]
      norm_num
    refine ⟨Or.inl h2, hw, ?_⟩
    exact (rowContributionDefect_grammarVoiceStep_iff_of_weight_ne_zero
      ρ (reflectConjZero ρ) n 0 hw).2 hdef
  · right
    have hw : grammarWeight n 0 ≠ 0 := by
      rw [hweight, h4]
      norm_num
    refine ⟨Or.inr h4, hw, ?_⟩
    exact (rowContributionDefect_grammarVoiceStep_iff_of_weight_ne_zero
      ρ (reflectConjZero ρ) n 0 hw).2 hdef

/-- La conjonction relationnelle effectivement récupérée sur un vrai membre hors ligne.
Elle conserve dans le même énoncé : identité du membre, réflexion, hauteur, ordre, gap interne,
colonne première défaillante située après les cas initiaux, lois grammaticales de CETTE colonne,
la dichotomie exacte maintenance/transport par poids, séparation LEFT/RIGHT, transport jusqu'aux
évaluations premières, détermination premiers→zéros et `M^Z=M`.

Aucune clause n'est une prémisse de recherche : `relational_rigidity_recovery` les décharge
toutes depuis les théorèmes existants. -/
def RelationalRigidityBundle
    (T : ℝ) (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : Prop :=
  reflectConjZero ρ ≠ ρ ∧
  zeroHeight (reflectConjZero ρ) = zeroHeight ρ ∧
  zetaZeroMultiplicity ((reflectConjZero ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ)
    = zetaZeroMultiplicity (ρ : ℂ) ∧
  zeroOrderKey (reflectConjZero ρ) ≠ zeroOrderKey ρ ∧
  (∃ i : ℕ, orderedInternalGapWithNext T i = some 0) ∧
  (∃ n : ℕ, 2 ≤ n ∧
    RowContributionDefect ρ (reflectConjZero ρ) n 0 ∧
    (gnat n % 6 = 0 ∨ gnat n % 6 = 2 ∨ gnat n % 6 = 4) ∧
    ((gnat n % 6 = 0 ↔ p (n + 1) % 6 = p n % 6) ∧
      (gnat n % 6 = 2 ↔ (p n % 6 = 5 ∧ p (n + 1) % 6 = 1)) ∧
      (gnat n % 6 = 4 ↔ (p n % 6 = 1 ∧ p (n + 1) % 6 = 5))) ∧
    grammarWeight n 0
      = (if gnat n % 6 = 4 then (1 : ℤ) else 0)
        - (if gnat n % 6 = 2 then (1 : ℤ) else 0)) ∧
  (∃ n : ℕ, 2 ≤ n ∧
    RowContributionDefect ρ (reflectConjZero ρ) n 0 ∧
    ((gnat n % 6 = 0 ∧ grammarWeight n 0 = 0) ∨
      ((gnat n % 6 = 2 ∨ gnat n % 6 = 4) ∧
        grammarWeight n 0 ≠ 0 ∧
        grammarVoiceStep ρ n 0 ≠ grammarVoiceStep (reflectConjZero ρ) n 0))) ∧
  (∃ n : ℕ, 2 ≤ n ∧
    primitivePsiPart (reflectedPairLeftPrimitive ρ) (n : ℝ)
      ≠ primitivePsiPart (reflectedPairRightPrimitive ρ) (n : ℝ)) ∧
  (∀ j : ℕ,
    (chebyshevθ ⌊(p j : ℝ)⌋₊ : ℝ)
      = primitiveThetaPart (reflectedPairLeftPrimitive ρ) (p j : ℝ)
        + primitiveThetaPart (reflectedPairRightPrimitive ρ) (p j : ℝ)
        + primitiveThetaPart (reflectedPairRestPrimitive ρ) (p j : ℝ)) ∧
  (∀ (F : ℂ → ℂ), IsPrimeDeterminedZetaContinuation F →
    primeDeterminedZeroSource F = canonicalZetaZeroSource) ∧
  (∀ (F : ℂ → ℂ) (hF : IsPrimeDeterminedZetaContinuation F) (n k : ℕ),
    zeroConstellationWindow (primeDeterminedZeroSource F) T n k
      = zeroConstellationWindow canonicalZetaZeroSource T n k) ∧
  (∀ n k : ℕ,
    completeGrammarBlockOf zerosPrimeCount zerosPrimePosition zerosPrimeGap n k
      = completeGrammarBlockOf piCount p gnat n k)

/-- **Phase relationnelle fermée.** Toutes les composantes du bundle sont obtenues sur le
même vrai zéro hors ligne, sans nouvelle hypothèse. -/
theorem relational_rigidity_recovery
    {T : ℝ} {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (hρ : ρ ∈ positiveRepresentatives T)
    (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    RelationalRigidityBundle T ρ := by
  obtain ⟨hreflect, hheight, hmult, _hconstellation, horder, _hscale, _hcolumn, hpsi⟩ :=
    lossless_offline_rigidity_spine hoff
  have hzeroGap : ∃ i : ℕ, orderedInternalGapWithNext T i = some 0 :=
    exists_position_with_zero_internal_gap_of_off_critical_line T ⟨ρ, hρ, hoff⟩
  obtain ⟨n, hn, hdef⟩ := offline_orbit_internal_defect_ge_two hoff
  have hfamily : gnat n % 6 = 0 ∨ gnat n % 6 = 2 ∨ gnat n % 6 = 4 :=
    gap_mod6_exhaustive (by omega : 1 ≤ n)
  have hprojection :
      (gnat n % 6 = 0 ↔ p (n + 1) % 6 = p n % 6) ∧
      (gnat n % 6 = 2 ↔ (p n % 6 = 5 ∧ p (n + 1) % 6 = 1)) ∧
      (gnat n % 6 = 4 ↔ (p n % 6 = 1 ∧ p (n + 1) % 6 = 5)) :=
    class_projection_complete hn
  have hweight :
      grammarWeight n 0
        = (if gnat n % 6 = 4 then (1 : ℤ) else 0)
          - (if gnat n % 6 = 2 then (1 : ℤ) else 0) := by
    simpa using grammarWeight_eq_family_signed n 0 (by simpa using hn)
  have hdichotomy := offline_defect_column_grammar_dichotomy hoff
  refine ⟨hreflect, hheight, hmult, horder, hzeroGap,
    ⟨n, hn, hdef, hfamily, hprojection, hweight⟩,
    hdichotomy, hpsi, ?_, ?_, ?_, ?_⟩
  · intro j
    exact chebyshev_theta_at_prime_eq_left_add_right_add_rest j hoff
  · intro F hF
    exact primeDeterminedZeroSource_eq_canonical F hF
  · intro F hF n k
    exact prime_determined_zero_window_eq_canonical_any_length F hF T n k
  · intro n k
    exact zero_completeGrammarBlock_eq_prime_completeGrammarBlock n k

/-- **Le bundle n'ajoute aucune force logique à l'hypothèse hors ligne.** Pour toute
conclusion `Q`, demander `Q` sous `hoff` et le bundle est équivalent à demander `Q` sous
`hoff` seul, puisque le bundle est déjà un théorème de `hoff`.

Ce résultat ne dit pas que RH est impossible à fermer avec le corpus. Il interdit seulement
de présenter l'empilement de ces conséquences comme une prémisse indépendante nouvelle. -/
theorem relational_bundle_no_strength_gain
    (Q : ℝ → {ρ : ℂ // IsNontrivialZetaZero ρ} → Prop) :
    (∀ T ρ, ρ ∈ positiveRepresentatives T → (ρ : ℂ).re ≠ 1 / 2 →
        RelationalRigidityBundle T ρ → Q T ρ)
      ↔
    (∀ T ρ, ρ ∈ positiveRepresentatives T → (ρ : ℂ).re ≠ 1 / 2 → Q T ρ) := by
  constructor
  · intro h T ρ hρ hoff
    exact h T ρ hρ hoff (relational_rigidity_recovery hρ hoff)
  · intro h T ρ hρ hoff _
    exact h T ρ hρ hoff

/-- La forme `Q := False` rend explicite le statut du but terminal : exclure une
configuration hors ligne portant le bundle est exactement aussi fort qu'exclure la
configuration hors ligne elle-même. -/
theorem relational_bundle_exclusion_iff_offline_exclusion :
    (∀ T ρ, ρ ∈ positiveRepresentatives T → (ρ : ℂ).re ≠ 1 / 2 →
        RelationalRigidityBundle T ρ → False)
      ↔
    (∀ T ρ, ρ ∈ positiveRepresentatives T → (ρ : ℂ).re ≠ 1 / 2 → False) :=
  relational_bundle_no_strength_gain (fun _ _ => False)

/-- Une exclusion indépendante du bundle resterait suffisante pour la ligne critique globale.
Ce théorème ne fournit pas cette exclusion ; il fixe seulement proprement l'interface de sortie. -/
theorem rh_of_relational_bundle_exclusion
    (hexcl : ∀ T ρ, ρ ∈ positiveRepresentatives T → (ρ : ℂ).re ≠ 1 / 2 →
      RelationalRigidityBundle T ρ → False) :
    ∀ ρ : ℂ, IsNontrivialZetaZero ρ → ρ.re = 1 / 2 := by
  apply bounded_critical_line_gives_global
  intro T ρ hρ
  by_contra hoff
  exact hexcl T ρ hρ hoff (relational_rigidity_recovery hρ hoff)

#print axioms RhGap.offline_orbit_internal_defect_ge_two
#print axioms RhGap.offline_defect_column_grammar_dichotomy
#print axioms RhGap.relational_rigidity_recovery
#print axioms RhGap.relational_bundle_no_strength_gain
#print axioms RhGap.relational_bundle_exclusion_iff_offline_exclusion
#print axioms RhGap.rh_of_relational_bundle_exclusion

end RhGap
