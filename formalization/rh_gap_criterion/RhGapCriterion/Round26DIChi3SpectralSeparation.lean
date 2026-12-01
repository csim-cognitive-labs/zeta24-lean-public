/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Anthropic
-/
import RhGapCriterion.Round26DHTowerSpectralCharacter
import RhGapCriterion.Round26DFChebyshevGrammarWelding
import RhGapCriterion.Round26B4ProjectedAnnularAccumulation

/-!
# Tour 10CV / Round 26-DI — la coordonnée `χ₃` et la base spectrale des quatre secteurs

`CLAUDE.md` fixe depuis le début que la transformation spectrale exacte sépare une
composante *commune* (portée par `ζ`) d'une composante *différentielle* (portée par
`L(s,χ₃)`).  Cette séparation n'était réalisée nulle part dans le dépôt : aucune
coordonnée `χ₃` n'existait, et la brique qui la porte — `RhGap.sigma`, définie dans
`Round26DF` comme `1 - 2·φ` — n'avait jamais été identifiée comme le caractère.

Ce module effectue exactement ce recoupement.

* `sectorChi3Coord v = v τ11 + v τ15 - v τ51 - v τ55` est la coordonnée différentielle.
* Elle vaut exactement `sectorGlobalCoord v - 2 · sectorStateCoord v` : elle vit donc
  dans le plan engendré par les deux coordonnées déjà compilées, mais c'est la
  combinaison dont les coefficients sont le caractère de `p_n` modulo `6`.
* `{global, cross, coboundary, χ₃}` est une base : les quatre secteurs se
  reconstruisent exactement, avec `τ11 = (G - X + C₃ - B)/2` et
  `τ55 = (G - X - C₃ + B)/2`.  C'est la base spectrale annoncée par l'architecture :
  `G` porte le canal `ζ`, `C₃` le canal différentiel, `X`/`B` les deux directions
  propres de la grammaire.
* `sum_chi3Weight_grammarTransformIndicator_eq_sigma` identifie le poids de la
  coordonnée au signe `sigma n` déjà compilé dans `Round26DF`.
* La réalisation de Dirichlet et la soudure au caractère de tour `Round26DH` sont
  compilées pour `Re s > 1`.

Aucune borne, aucune sous-linéarité, aucune annulation n'est supposée ni revendiquée :
les sommes partielles de `sigma` sont mesurées sous-linéaires expérimentalement, mais
ce fait n'est PAS un théorème de ce module et n'est utilisé nulle part.
-/

open Real Complex Filter
open scoped Topology BigOperators

noncomputable section

namespace RhGap

/-! ### La coordonnée différentielle -/

/-- Poids de la coordonnée différentielle : le caractère non trivial modulo `6` évalué
sur l'état SOURCE de la transition. -/
def grammarChi3Weight : Transform6 → ℝ
  | Transform6.tau11 => 1
  | Transform6.tau15 => 1
  | Transform6.tau51 => -1
  | Transform6.tau55 => -1

/-- Coordonnée différentielle du vecteur sectoriel : la composante que `ζ` seul ne voit
pas dans la partie commune. -/
noncomputable def sectorChi3Coord (v : Transform6 → ℂ) : ℂ :=
  v Transform6.tau11 + v Transform6.tau15 - v Transform6.tau51 - v Transform6.tau55

/-- La coordonnée différentielle est exactement `global - 2 · state`. -/
theorem sectorChi3Coord_eq_global_sub_two_state (v : Transform6 → ℂ) :
    sectorChi3Coord v = sectorGlobalCoord v - 2 * sectorStateCoord v := by
  unfold sectorChi3Coord sectorGlobalCoord sectorStateCoord
  ring

/-- Écriture de la coordonnée différentielle comme somme pondérée par le caractère. -/
theorem sectorChi3Coord_eq_weighted_sum (v : Transform6 → ℂ) :
    sectorChi3Coord v = ∑ τ : Transform6, (grammarChi3Weight τ : ℂ) * v τ := by
  rw [transform6_sum_expand]
  unfold sectorChi3Coord grammarChi3Weight
  norm_num
  ring

/-! ### `{global, cross, coboundary, χ₃}` est une base spectrale -/

theorem sector_tau11_from_spectral_basis (v : Transform6 → ℂ) :
    v Transform6.tau11
      = (sectorGlobalCoord v - sectorCrossCoord v
          + sectorChi3Coord v - sectorCoboundaryCoord v) / 2 := by
  unfold sectorGlobalCoord sectorCrossCoord sectorChi3Coord sectorCoboundaryCoord
  ring

theorem sector_tau55_from_spectral_basis (v : Transform6 → ℂ) :
    v Transform6.tau55
      = (sectorGlobalCoord v - sectorCrossCoord v
          - sectorChi3Coord v + sectorCoboundaryCoord v) / 2 := by
  unfold sectorGlobalCoord sectorCrossCoord sectorChi3Coord sectorCoboundaryCoord
  ring

/-- **Base spectrale.**  Les quatre secteurs grammaticaux sont exactement déterminés par
la coordonnée globale (canal `ζ`), la coordonnée différentielle (canal `χ₃`) et les deux
coordonnées propres de la grammaire (cross et cobord).  Aucune information n'est perdue
dans ce changement de base. -/
theorem sector_eq_of_spectral_basis_coords_eq
    {v w : Transform6 → ℂ}
    (hg : sectorGlobalCoord v = sectorGlobalCoord w)
    (hx : sectorCrossCoord v = sectorCrossCoord w)
    (hb : sectorCoboundaryCoord v = sectorCoboundaryCoord w)
    (h3 : sectorChi3Coord v = sectorChi3Coord w) :
    v = w := by
  funext τ
  cases τ
  · rw [sector_tau11_from_spectral_basis v, sector_tau11_from_spectral_basis w, hg, hx, hb, h3]
  · rw [sector_tau15_from_cross_coboundary v, sector_tau15_from_cross_coboundary w, hx, hb]
  · rw [sector_tau51_from_cross_coboundary v, sector_tau51_from_cross_coboundary w, hx, hb]
  · rw [sector_tau55_from_spectral_basis v, sector_tau55_from_spectral_basis w, hg, hx, hb, h3]

/-! ### Le poids de la coordonnée EST le signe `sigma` déjà compilé -/

/-- **Recoupement.**  Le poids de la coordonnée différentielle, contracté contre
l'indicateur de transition réalisé, est exactement le signe `sigma n = 1 - 2·φ n`
défini dans `Round26DF`.  La brique du caractère existait donc déjà dans le dépôt :
elle n'avait jamais été reliée à une coordonnée sectorielle. -/
theorem sum_chi3Weight_grammarTransformIndicator_eq_sigma
    {n : ℕ} (hn : 2 ≤ n) :
    ∑ τ : Transform6, grammarChi3Weight τ * grammarTransformIndicator τ n = sigma n := by
  have hs := prime_mod6_state hn
  have ht := prime_mod6_state (le_trans hn (Nat.le_succ n))
  rw [transform6_sum_expand]
  unfold grammarChi3Weight grammarTransformIndicator sigma phi grammarPotentialV2 transformOf
  rcases hs with hs | hs <;> rcases ht with ht | ht <;>
    simp [hs, ht] <;> norm_num

/-! ### Réalisation de Dirichlet et soudure au caractère de tour -/

/-- Coefficient différentiel réalisé à l'indice `n` : le caractère contracté contre
l'indicateur de transition.  Par `sum_chi3Weight_grammarTransformIndicator_eq_sigma`,
c'est exactement `sigma n` dès que `2 ≤ n`. -/
noncomputable def grammarChi3Coeff (n : ℕ) : ℝ :=
  ∑ τ : Transform6, grammarChi3Weight τ * grammarTransformIndicator τ n

theorem grammarChi3Coeff_eq_sigma {n : ℕ} (hn : 2 ≤ n) :
    grammarChi3Coeff n = sigma n :=
  sum_chi3Weight_grammarTransformIndicator_eq_sigma hn

/-- La coordonnée différentielle des quatre séries sectorielles est exactement la série
de Dirichlet première tordue par le caractère, pour `Re s > 1`. -/
theorem sectorChi3Coord_grammarSectorPrimeDirichlet
    {s : ℂ} (hs : 1 < s.re) :
    sectorChi3Coord (fun τ => grammarSectorPrimeDirichlet τ s)
      = ∑' n : ℕ, (grammarChi3Coeff n : ℂ) * primeDirichletWeight s n := by
  have hbase : ∀ τ : Transform6,
      HasSum (fun n : ℕ => (grammarTransformIndicator τ n : ℂ) * primeDirichletWeight s n)
        (grammarSectorPrimeDirichlet τ s) := by
    intro τ
    have hsummable :
        Summable (fun n : ℕ =>
          (grammarTransformIndicator τ n : ℂ) * primeDirichletWeight s n) := by
      refine (grammarSectorPrimeDirichlet_summable_re_gt_one τ hs).congr (fun n => ?_)
      simp [primeDirichletWeight, mul_assoc]
    have := hsummable.hasSum
    rwa [← grammarSectorPrimeDirichlet_eq_tsum_weight τ s] at this
  have H := ((hbase Transform6.tau11).add (hbase Transform6.tau15)).sub
    ((hbase Transform6.tau51).add (hbase Transform6.tau55))
  have hfun : (fun n : ℕ => (grammarChi3Coeff n : ℂ) * primeDirichletWeight s n)
      = fun n : ℕ =>
        ((grammarTransformIndicator Transform6.tau11 n : ℂ) * primeDirichletWeight s n
          + (grammarTransformIndicator Transform6.tau15 n : ℂ) * primeDirichletWeight s n)
        - ((grammarTransformIndicator Transform6.tau51 n : ℂ) * primeDirichletWeight s n
          + (grammarTransformIndicator Transform6.tau55 n : ℂ) * primeDirichletWeight s n) := by
    funext n
    unfold grammarChi3Coeff
    rw [transform6_sum_expand]
    unfold grammarChi3Weight
    push_cast
    ring
  have hcoord : sectorChi3Coord (fun τ => grammarSectorPrimeDirichlet τ s)
      = (grammarSectorPrimeDirichlet Transform6.tau11 s
          + grammarSectorPrimeDirichlet Transform6.tau15 s)
        - (grammarSectorPrimeDirichlet Transform6.tau51 s
          + grammarSectorPrimeDirichlet Transform6.tau55 s) := by
    unfold sectorChi3Coord
    ring
  rw [hcoord, hfun, H.tsum_eq]

/-- **Soudure DH → DI.**  La coordonnée différentielle est une somme pondérée par le
caractère des poids de von Mangoldt fois le caractère de tour.  Le multiplicateur
`towerCharacter` est donc littéralement le même dans les quatre coordonnées ; seules les
signatures de coefficients diffèrent. -/
theorem sectorChi3Coord_eq_tsum_towerCharacter
    {s : ℂ} (hs : 1 < s.re) :
    sectorChi3Coord (fun τ => grammarSectorPrimeDirichlet τ s)
      = ∑' n : ℕ, (grammarChi3Coeff n : ℂ)
          * (((Real.log (p n : ℝ) * ((p n : ℝ) ^ (-(1 / 2) : ℝ)) : ℝ) : ℂ)
              * towerCharacter (p n : ℝ) s) := by
  rw [sectorChi3Coord_grammarSectorPrimeDirichlet hs]
  exact tsum_congr fun n => by
    rw [primeDirichletWeight_eq_vonMangoldt_mul_towerCharacter]

/-! ### Épinglage du vecteur de résidus

Les deux énoncés suivants sont de l'algèbre linéaire exacte sur un vecteur sectoriel
abstrait `r`.  Ils ne supposent l'existence d'aucun zéro, ne construisent aucune
continuation, et n'affirment la régularité d'aucun canal : la régularité du cobord et de
`χ₃` est une HYPOTHÈSE portée par l'énoncé, jamais une prémisse cachée.  Leur intérêt est
de mesurer exactement ce que ces deux régularités coûteraient : le vecteur des quatre
résidus passe de quatre paramètres libres à un seul. -/

/-- **Épinglage.**  Si les coordonnées cobord et `χ₃` d'un vecteur sectoriel s'annulent et
que sa coordonnée globale vaut `-1` — la valeur du résidu de `-ζ'/ζ` en un zéro simple —
alors les quatre composantes sont appariées deux à deux et la coordonnée d'état vaut
exactement `-1/2`. -/
theorem sector_residue_pinned
    {r : Transform6 → ℂ}
    (hb : sectorCoboundaryCoord r = 0)
    (h3 : sectorChi3Coord r = 0)
    (hg : sectorGlobalCoord r = -1) :
    r Transform6.tau51 = r Transform6.tau15
      ∧ r Transform6.tau55 = r Transform6.tau11
      ∧ r Transform6.tau11 + r Transform6.tau15 = -(1 / 2)
      ∧ sectorStateCoord r = -(1 / 2) := by
  unfold sectorCoboundaryCoord at hb
  unfold sectorChi3Coord at h3
  unfold sectorGlobalCoord at hg
  have e51 : r Transform6.tau51 = r Transform6.tau15 := by linear_combination -hb
  have e55 : r Transform6.tau55 = r Transform6.tau11 := by linear_combination hb - h3
  have e11 : r Transform6.tau11 + r Transform6.tau15 = -(1 / 2) := by
    linear_combination (hg + h3) / 2
  refine ⟨e51, e55, e11, ?_⟩
  unfold sectorStateCoord
  linear_combination (hg - h3) / 2

/-- **Un seul paramètre libre.**  Sous les mêmes hypothèses, le vecteur sectoriel entier
est déterminé par sa seule composante `τ15`.  La régularité simultanée du cobord et de
`χ₃` réduit donc l'espace des vecteurs de résidus admissibles de dimension quatre à
dimension un. -/
theorem sector_residue_one_parameter
    {r : Transform6 → ℂ}
    (hb : sectorCoboundaryCoord r = 0)
    (h3 : sectorChi3Coord r = 0)
    (hg : sectorGlobalCoord r = -1) :
    r = fun τ => match τ with
      | Transform6.tau11 => -(1 / 2) - r Transform6.tau15
      | Transform6.tau15 => r Transform6.tau15
      | Transform6.tau51 => r Transform6.tau15
      | Transform6.tau55 => -(1 / 2) - r Transform6.tau15 := by
  obtain ⟨h51, h55, h11, -⟩ := sector_residue_pinned hb h3 hg
  funext τ
  cases τ
  · change r Transform6.tau11 = -(1 / 2) - r Transform6.tau15
    linear_combination h11
  · rfl
  · exact h51
  · change r Transform6.tau55 = -(1 / 2) - r Transform6.tau15
    rw [h55]
    linear_combination h11

/-- Conséquence : la coordonnée `cross` du vecteur de résidus est exactement le double de
la composante libre.  C'est donc `cross` — et rien d'autre — qui porte toute la latitude
restante. -/
theorem sector_residue_cross_eq_two_mul_free
    {r : Transform6 → ℂ}
    (hb : sectorCoboundaryCoord r = 0)
    (h3 : sectorChi3Coord r = 0)
    (hg : sectorGlobalCoord r = -1) :
    sectorCrossCoord r = 2 * r Transform6.tau15 := by
  obtain ⟨h51, -, -, -⟩ := sector_residue_pinned hb h3 hg
  unfold sectorCrossCoord
  linear_combination h51

end RhGap
