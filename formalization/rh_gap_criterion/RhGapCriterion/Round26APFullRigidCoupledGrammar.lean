/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.Round26AORigidCoupledGrammar
import RhGapCriterion.ZeroPrimeCompleteGrammarOccurrences

/-!
# Tour 10AP — grammaire couplée avec le faisceau COMPLET des rigidités déjà compilées

`Round26AORigidCoupledGrammar` a remis dans un même type les primitives de constellation,
le bloc premier rigide, l'encodage zéros→premiers, la table zéro×transition et le pont collectif.
Ce fichier renforce cet objet : les grandes FORCES grammaticales déjà démontrées ne restent plus
à l'extérieur du type.

Sont injectés comme obligations de construction :

* EXACTEMENT quatre transformations primitives, exhaustives et disjointes ;
* fermeture du méta-pattern fini `Q={1,5}`, familles `{0,2,4}`, projection mutuelle ;
* alternance obligatoire du squelette des changements `2/4` entre maintenances `0` ;
* ordre strict et primalité de toutes les occurrences du bloc ;
* bord d'entrée/sortie et loi de déséquilibre `#4-#2` ;
* rang/densité exact, ordre strict des rangs, champ `θ` exact et son incrément ;
* successions ordonnées de transitions/familles/patterns de TOUTE largeur ;
* égalité des ensembles d'occurrences entre histoire reconstruite et histoire première ;
* transport global ordre/densité/innovation/modes ;
* transport universel de TOUTE construction déterministe des positions/gaps/comptages.

Aucune de ces clauses n'est une hypothèse de recherche. L'instance canonique les décharge
uniquement par des théorèmes déjà compilés. Le but est qu'un objet prétendant être la grammaire
active NE PUISSE PLUS être construit en oubliant l'une de ces rigidités.

Les anciens `zeroMemberState`, `zeroMemberTransition`, `zeroFamilyOf` et
`ZeroConstellationGrammarBlock` restent exclus de la grammaire active.
-/

noncomputable section

open Complex Finset BigOperators

namespace RhGap

/-- La grammaire couplée complète : le noyau 10AO PLUS toutes les forces combinatoires,
d'ordre, de densité, d'occurrences et de méta-pattern déjà certifiées. -/
structure FullRigidCoupledZeroPrimeGrammar (T : ℝ) (n K : ℕ) where
  core : RigidCoupledZeroPrimeGrammar T n K

  /-- EXACTEMENT quatre transformations primitives sur chaque colonne. -/
  transition_partition : ∀ i : Fin K,
    (core.primeTransition i = Transform6.tau11 ∨
      core.primeTransition i = Transform6.tau15 ∨
      core.primeTransition i = Transform6.tau51 ∨
      core.primeTransition i = Transform6.tau55) ∧
    ∀ τ₁ τ₂ : Transform6,
      core.primeTransition i = τ₁ → core.primeTransition i = τ₂ → τ₁ = τ₂

  /-- Méta-pattern fini : deux états, trois classes, et détermination mutuelle
  classe↔transition à CHAQUE position du bloc. -/
  meta_pattern_finite : ∀ i : Fin K,
    ((p (n + i.1) % 6 = 1 ∨ p (n + i.1) % 6 = 5) ∧
      (p (n + i.1 + 1) % 6 = 1 ∨ p (n + i.1 + 1) % 6 = 5)) ∧
    (gnat (n + i.1) % 6 = 0 ∨ gnat (n + i.1) % 6 = 2 ∨
      gnat (n + i.1) % 6 = 4) ∧
    ((gnat (n + i.1) % 6 = 0 ↔ p (n + i.1 + 1) % 6 = p (n + i.1) % 6) ∧
      (gnat (n + i.1) % 6 = 2 ↔
        (p (n + i.1) % 6 = 5 ∧ p (n + i.1 + 1) % 6 = 1)) ∧
      (gnat (n + i.1) % 6 = 4 ↔
        (p (n + i.1) % 6 = 1 ∧ p (n + i.1 + 1) % 6 = 5)))

  /-- Le squelette non-maintenance alterne obligatoirement 2/4. -/
  family_change_skeleton_alternates :
    ∀ {i j : ℕ}, i < j →
      gnat (n + i) % 6 ≠ 0 →
      gnat (n + j) % 6 ≠ 0 →
      (∀ t, i < t → t < j → gnat (n + t) % 6 = 0) →
      (gnat (n + i) % 6 = 2 ∧ gnat (n + j) % 6 = 4) ∨
      (gnat (n + i) % 6 = 4 ∧ gnat (n + j) % 6 = 2)

  /-- Toutes les positions du pattern sont de vrais nombres premiers. -/
  block_occurrences_prime : ∀ i : Fin K, Nat.Prime (core.primePattern.position i)

  /-- L'ordre interne du pattern est strictement celui de l'histoire première. -/
  block_order_strict : ∀ i j : Fin K, i.1 < j.1 →
    core.primePattern.position i < core.primePattern.position j

  /-- Le bord de sortie rejoint exactement l'entrée du bloc suivant. -/
  adjacent_boundary : blockExitState n K = blockEntryState (n + K)

  /-- Le déséquilibre 4−2 est complètement déterminé par les deux états de bord. -/
  family_boundary_law :
    (changeCount 4 n K : ℤ) - (changeCount 2 n K : ℤ)
      = stateWeight (blockExitState n K) - stateWeight (blockEntryState n)

  /-- En particulier, le déséquilibre absolu des familles 4/2 est ≤ 1. -/
  family_imbalance_le_one :
    |(changeCount 4 n K : ℤ) - (changeCount 2 n K : ℤ)| ≤ 1

  /-- La densité de rang n'est pas libre : elle vaut exactement le rang réel. -/
  rank_density_exact : ∀ i : Fin K,
    core.prime.block.globalDensity i = n + i.1 + 1

  /-- La densité de rang est donc strictement croissante avec l'ordre des colonnes. -/
  rank_density_strict : ∀ i j : Fin K, i.1 < j.1 →
    core.prime.block.globalDensity i < core.prime.block.globalDensity j

  /-- Le champ de densité θ est exactement le θ canonique au même rang. -/
  theta_density_exact : ∀ i : Fin K,
    core.prime.block.globalDensityTheta i = θm (n + i.1)

  /-- Loi d'incrément de θ à l'intérieur du bloc. -/
  theta_density_step : ∀ (i : ℕ) (hi : i + 1 < K),
    core.prime.block.globalDensityTheta ⟨i + 1, hi⟩
      = core.prime.block.globalDensityTheta ⟨i, by omega⟩
        + Real.log (core.prime.block.positions ⟨i, by omega⟩)

  /-- Succession ordonnée exacte des transitions. -/
  transition_succession_exact :
    core.prime.block.transitionOrder = transitionSuccession p n K

  /-- Succession ordonnée exacte des familles. -/
  family_succession_exact :
    core.prime.block.familyOrder = familySuccession gnat n K

  /-- Les patterns ne sont pas limités à une fenêtre de largeur 1 : toute largeur `w`
  possède sa succession ordonnée canonique. -/
  patternSuccessionAll : (w : ℕ) → List (PatternShape w)
  pattern_succession_exact : ∀ w,
    patternSuccessionAll w = patternSuccession p gnat n K w

  /-- Cross-history : successions ordonnées identiques depuis l'histoire reconstruite. -/
  reconstructed_transition_succession :
    transitionSuccession zerosPrimePosition n K = transitionSuccession p n K
  reconstructed_family_succession :
    familySuccession zerosPrimeGap n K = familySuccession gnat n K
  reconstructed_pattern_succession : ∀ w,
    patternSuccession zerosPrimePosition zerosPrimeGap n K w
      = patternSuccession p gnat n K w

  /-- Occurrences : ensembles de positions d'apparition EXACTEMENT identiques. -/
  pattern_occurrence_transport : ∀ (w : ℕ) (S : PatternShape w),
    patternOccurrenceSet zerosPrimePosition zerosPrimeGap w S
      = patternOccurrenceSet p gnat w S
  family_occurrence_transport : ∀ (w : ℕ) (f : Fin w → ℕ),
    familyOccurrenceSet zerosPrimeGap w f = familyOccurrenceSet gnat w f
  transition_occurrence_transport : ∀ (w : ℕ) (L : List Transform6),
    transitionOccurrenceSet zerosPrimePosition w L = transitionOccurrenceSet p w L

  /-- Ordre global reconstruit = ordre premier, sans perte. -/
  reconstructed_order :
    zerosPrimePosition = p ∧ StrictMono zerosPrimePosition ∧
      (∀ m : ℕ, zerosPrimeGap m = gnat m)

  /-- Densités globales : π, θ, ψ reconstruites sont exactement canoniques. -/
  reconstructed_density :
    (∀ m : ℕ, zerosPrimeCount m = piCount m) ∧
    (∀ x : ℝ, zeroReconstructedPiReal x = piReal x) ∧
    (∀ m : ℕ, zeroReconstructedTheta m = θm m) ∧
    (∀ x : ℝ, 2 ≤ x → zeroReconstructedPsi x = Chebyshev.psi x)

  /-- Innovation de gap : coordonnée et résidu restent exactement visibles. -/
  reconstructed_gap_innovation : ∀ m : ℕ,
    (zerosPrimeGap m : ℝ) - Real.log (zerosPrimePosition m)
      = (gnat m : ℝ) - Real.log (p m)

  /-- Modes du méta-pattern complet transportés exactement. -/
  reconstructed_modes : ∀ m : ℕ,
    zeroReconstructedTmode m = Tmode m ∧
    zeroReconstructedBmode m = Bmode m ∧
    zeroReconstructedOmode m = Omode m

  /-- Portée universelle : TOUT objet déterministe issu des positions/gaps est le même
  des deux côtés. -/
  universal_position_gap_transport :
    ∀ {α : Type} (F : (ℕ → ℕ) → (ℕ → ℕ) → α),
      F zerosPrimePosition zerosPrimeGap = F p gnat

  /-- Même portée avec le comptage : couvre rang/densité et toute extension future. -/
  universal_count_position_gap_transport :
    ∀ {α : Type} (F : (ℕ → ℕ) → (ℕ → ℕ) → (ℕ → ℕ) → α),
      F zerosPrimeCount zerosPrimePosition zerosPrimeGap = F piCount p gnat

/-- Construction canonique. Aucune clause de rigidité n'est postulée : chacune est fournie
par un théorème déjà présent dans le dépôt. -/
def canonicalFullRigidCoupledZeroPrimeGrammar
    (T : ℝ) (n K : ℕ) (hn : 2 ≤ n) : FullRigidCoupledZeroPrimeGrammar T n K where
  core := canonicalRigidCoupledZeroPrimeGrammar T n K hn

  transition_partition := by
    intro i
    have htr :
        (canonicalRigidCoupledZeroPrimeGrammar T n K hn).primeTransition i
          = transformOf (p (n + i.1) % 6) (p (n + i.1 + 1) % 6) := by
      rfl
    rw [htr]
    exact transform_partition (by omega)

  meta_pattern_finite := by
    intro i
    exact meta_pattern_grammar_finite n hn K i i.2

  family_change_skeleton_alternates := by
    intro i j hij hi hj hbetween
    exact real_block_change_skeleton_alternates hn hij hi hj hbetween

  block_occurrences_prime := by
    intro i
    exact realOrderedBlock_occurrences_prime n K i

  block_order_strict := by
    intro i j hij
    exact realOrderedBlock_order_strictMono n K i j hij

  adjacent_boundary := real_blocks_adjacent_boundary n K

  family_boundary_law := real_block_change_imbalance_boundary n K hn

  family_imbalance_le_one := real_block_change_imbalance_le_one n K hn

  rank_density_exact := by
    intro i
    exact prime_completeGrammarBlock_globalDensity_eq_rank n K i

  rank_density_strict := by
    intro i j hij
    have hi :
        (canonicalRigidCoupledZeroPrimeGrammar T n K hn).prime.block.globalDensity i
          = n + i.1 + 1 :=
      prime_completeGrammarBlock_globalDensity_eq_rank n K i
    have hj :
        (canonicalRigidCoupledZeroPrimeGrammar T n K hn).prime.block.globalDensity j
          = n + j.1 + 1 :=
      prime_completeGrammarBlock_globalDensity_eq_rank n K j
    rw [hi, hj]
    omega

  theta_density_exact := by
    intro i
    exact prime_completeGrammarBlock_globalDensityTheta_eq_thetaM piCount n K i

  theta_density_step := by
    intro i hi
    have hsucc : θm (n + i + 1) = θm (n + i) + Real.log (p (n + i)) := θm_succ (n + i)
    have hleft :
        (canonicalRigidCoupledZeroPrimeGrammar T n K hn).prime.block.globalDensityTheta
            ⟨i + 1, hi⟩
          = θm (n + (i + 1)) :=
      prime_completeGrammarBlock_globalDensityTheta_eq_thetaM piCount n K ⟨i + 1, hi⟩
    have hright :
        (canonicalRigidCoupledZeroPrimeGrammar T n K hn).prime.block.globalDensityTheta
            ⟨i, by omega⟩
          = θm (n + i) :=
      prime_completeGrammarBlock_globalDensityTheta_eq_thetaM piCount n K ⟨i, by omega⟩
    have hpos :
        (canonicalRigidCoupledZeroPrimeGrammar T n K hn).prime.block.positions
            ⟨i, by omega⟩
          = p (n + i) := rfl
    rw [hleft, hright, hpos, ← add_assoc]
    exact hsucc

  transition_succession_exact := rfl
  family_succession_exact := rfl

  patternSuccessionAll := fun w => patternSuccession p gnat n K w
  pattern_succession_exact := by intro w; rfl

  reconstructed_transition_succession :=
    (zero_prime_finite_ordered_succession_eq).1 n K
  reconstructed_family_succession :=
    (zero_prime_finite_ordered_succession_eq).2.1 n K
  reconstructed_pattern_succession := by
    intro w
    exact (zero_prime_finite_ordered_succession_eq).2.2 n K w

  pattern_occurrence_transport := by
    intro w S
    exact zero_prime_pattern_occurrence_set_eq w S
  family_occurrence_transport := by
    intro w f
    exact zero_prime_family_occurrence_set_eq w f
  transition_occurrence_transport := by
    intro w L
    exact zero_prime_transition_occurrence_set_eq w L

  reconstructed_order := zero_reconstructed_order_eq
  reconstructed_density := zero_reconstructed_density_fields_eq
  reconstructed_gap_innovation := zero_reconstructed_gap_innovation_eq
  reconstructed_modes := zero_reconstructed_modes_eq
  universal_position_gap_transport := zero_reconstructed_any_derived_object_eq
  universal_count_position_gap_transport := zero_reconstructed_any_count_position_gap_object_eq

/-- La limitation à quatre transformations est maintenant une propriété INTRINSÈQUE de
l'objet actif. -/
theorem FullRigidCoupledZeroPrimeGrammar.only_four_transitions
    {T : ℝ} {n K : ℕ} (G : FullRigidCoupledZeroPrimeGrammar T n K) (i : Fin K) :
    G.core.primeTransition i = Transform6.tau11 ∨
      G.core.primeTransition i = Transform6.tau15 ∨
      G.core.primeTransition i = Transform6.tau51 ∨
      G.core.primeTransition i = Transform6.tau55 :=
  (G.transition_partition i).1

/-- Le squelette 2/4 n'est plus une loi externe : toute instance du type la porte. -/
theorem FullRigidCoupledZeroPrimeGrammar.change_skeleton_alternates
    {T : ℝ} {n K : ℕ} (G : FullRigidCoupledZeroPrimeGrammar T n K)
    {i j : ℕ} (hij : i < j)
    (hi : gnat (n + i) % 6 ≠ 0) (hj : gnat (n + j) % 6 ≠ 0)
    (hbetween : ∀ t, i < t → t < j → gnat (n + t) % 6 = 0) :
    (gnat (n + i) % 6 = 2 ∧ gnat (n + j) % 6 = 4) ∨
      (gnat (n + i) % 6 = 4 ∧ gnat (n + j) % 6 = 2) :=
  G.family_change_skeleton_alternates hij hi hj hbetween

/-- Le paquet local de méta-pattern est directement extractible de l'objet. -/
theorem FullRigidCoupledZeroPrimeGrammar.has_finite_metapattern
    {T : ℝ} {n K : ℕ} (G : FullRigidCoupledZeroPrimeGrammar T n K) (i : Fin K) :
    ((p (n + i.1) % 6 = 1 ∨ p (n + i.1) % 6 = 5) ∧
      (p (n + i.1 + 1) % 6 = 1 ∨ p (n + i.1 + 1) % 6 = 5)) ∧
    (gnat (n + i.1) % 6 = 0 ∨ gnat (n + i.1) % 6 = 2 ∨
      gnat (n + i.1) % 6 = 4) ∧
    ((gnat (n + i.1) % 6 = 0 ↔ p (n + i.1 + 1) % 6 = p (n + i.1) % 6) ∧
      (gnat (n + i.1) % 6 = 2 ↔
        (p (n + i.1) % 6 = 5 ∧ p (n + i.1 + 1) % 6 = 1)) ∧
      (gnat (n + i.1) % 6 = 4 ↔
        (p (n + i.1) % 6 = 1 ∧ p (n + i.1 + 1) % 6 = 5))) :=
  G.meta_pattern_finite i

/-- Sous hypothèse hors ligne, le MÊME objet pleinement rigide porte le gap nul de
constellation. Cette fois toutes les forces ci-dessus restent présentes simultanément. -/
theorem FullRigidCoupledZeroPrimeGrammar.offline_forces_zero_gap
    {T : ℝ} {n K : ℕ} (G : FullRigidCoupledZeroPrimeGrammar T n K)
    (hoff : ∃ ρ ∈ positiveRepresentatives T, (ρ : ℂ).re ≠ 1 / 2) :
    ∃ g ∈ G.core.zeroGaps, g = 0 :=
  G.core.offline_forces_zero_gap hoff

#print axioms RhGap.canonicalFullRigidCoupledZeroPrimeGrammar
#print axioms RhGap.FullRigidCoupledZeroPrimeGrammar.only_four_transitions
#print axioms RhGap.FullRigidCoupledZeroPrimeGrammar.change_skeleton_alternates
#print axioms RhGap.FullRigidCoupledZeroPrimeGrammar.has_finite_metapattern
#print axioms RhGap.FullRigidCoupledZeroPrimeGrammar.offline_forces_zero_gap

end RhGap
