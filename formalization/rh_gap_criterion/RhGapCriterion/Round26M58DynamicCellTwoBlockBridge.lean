/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Claude Opus 5
-/
import RhGapCriterion.Round26Round27RHClosure
import RhGapCriterion.Round26M57TwoBlockTerminalCoercivity

/-!
# Tour 10D — pont CELLULAIRE ↔ BLOC CANONIQUE, et recomposition pondérée

## Objet sémantique réalisé

L'objet sémantique est le **porteur d'une voix sur une cellule d'échelle** : la portion de
l'histoire réelle des premiers lue entre deux ruptures d'échelle consécutives. Ce fichier
établit que ce porteur cellulaire **est** le bloc d'échelle canonique — même bord gauche, même
bord droit, mêmes indices — puis transporte la coercivité à deux blocs (Tour 10C) sur chaque
cellule, et recompose l'ensemble avec les poids cellulaires, qui sont positifs.

## RECTIFICATION DE PORTÉE — le faux collapse `max` seul

La certification antérieure a affirmé qu'« aucune représentation en carrés de
`dynamicPairwiseInnovationForm` n'existe ». **C'EST FAUX.** Le théorème
`dynamic_pairwise_innovation_form_eq_cell_sum` (déjà compilé, `Round26Round27RHClosure.lean`,
SANS aucune hypothèse sur `U`) donne exactement

```text
∑_{i,j} (dynamicInnovationBlock i j)² · (1/a(i,j) − 1/b(i,j))
  = dynamicPairwiseInnovationForm U.
```

La dépendance du noyau fermé en `min m n` ET `max m n` interdit seulement un effondrement
selon `max` SEUL ; elle ne réfute pas la représentation cellulaire positive. Statuts :

```text
DYNAMIC_PAIRWISE_CELL_SQUARE_REPRESENTATION_EXISTS = true
DYNAMIC_PAIRWISE_MAX_ONLY_COLLAPSE_AVAILABLE       = false
DYNAMIC_PAIRWISE_MAX_ONLY_COLLAPSE_REQUIRED        = false
```

Le théorème `dynamicPairwiseInnovationForm_eq_prefix_square_telescope` sous forme `max` seul
n'est PAS tenté, et ne doit pas l'être.

## Ce que ce fichier prouve (inconditionnel, sans `sorry`/`admit`/nouvel axiome)

1. `dynamicPairCellWeight_nonneg` — les poids cellulaires sont positifs, SANS hypothèse.
2. `dynamicPairwiseInnovationForm_nonneg` — via la représentation cellulaire en carrés,
   PAS via la positivité entrée par entrée du noyau développé.
3. `dynamicInnovationBlock_eq_blockInnovationPrefix` — l'interface entre les deux
   architectures, gravée.
4. `dynamic_cell_canonical_endpoints` — géométrie exacte d'une cellule non dégénérée.
5. `dynamic_cell_scale_block_eq_Ico` — la cellule EST le bloc d'échelle canonique.
6. `canonical_left_endpoint_mono` — monotonie des bords gauches canoniques, sans RH.
7. `dynamic_cell_two_block_coercivity` — Tour 10C transporté sur la cellule, avec `hmy`
   DÉCHARGÉ.
8. `dynamicPairwiseInnovationForm_le_weighted_two_block_energy` — recomposition pondérée.
9. `dynamicPairCellWeight_row_sum_le` — multiplicité UNIFORME `1/exp U` par ligne `i`.

## LIMITATION EXACTE — sens des inégalités

La coercivité est `préfixe² ≤ énergie`. Le §9 en déduit une MAJORATION de
`dynamicPairwiseInnovationForm` par une somme pondérée d'énergies de blocs — le sens est
préservé, aucune inversion. Mais les énergies de blocs majorantes ne sont elles-mêmes bornées
NULLE PART : la recomposition remplace un objet non contrôlé par une somme d'objets non
contrôlés. **Ce n'est pas une fermeture de B4.** Aucune contraction de coefficient `< 1`
n'apparaît, et aucune majoration sous-exponentielle n'en découle.
-/

noncomputable section

namespace RhGap

open Finset

/-! ## 1. Positivité des poids cellulaires -/

/-- **Poids cellulaire positif.** AUCUNE hypothèse : `scaleSubBreak` est toujours `≥ exp U > 0`
(`scaleSubBreak_mem_window`) et croissante en `j` (`scaleSubBreak_step_nonneg`). -/
theorem dynamicPairCellWeight_nonneg (U : ℝ) (i j : ℕ) :
    0 ≤ 1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1) := by
  have hpos : 0 < scaleSubBreak U i j :=
    lt_of_lt_of_le (Real.exp_pos U) (scaleSubBreak_mem_window U i j).1
  have hstep : scaleSubBreak U i j ≤ scaleSubBreak U i (j + 1) := scaleSubBreak_step_nonneg U i j
  have := one_div_le_one_div_of_le hpos hstep
  linarith

/-- **Cellule dégénérée : le poids est nul.** -/
theorem dynamicPairCellWeight_eq_zero_of_degenerate {U : ℝ} {i j : ℕ}
    (hdeg : scaleSubBreak U i j = scaleSubBreak U i (j + 1)) :
    1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1) = 0 := by
  rw [hdeg]; ring

/-- **Positivité de la forme pairwise dynamique.** Obtenue par la REPRÉSENTATION CELLULAIRE EN
CARRÉS, non par la positivité entrée par entrée du noyau développé (laquelle ne suffirait pas,
les produits `innovationJ m * innovationJ n` changeant de signe). -/
theorem dynamicPairwiseInnovationForm_nonneg (U : ℝ) :
    0 ≤ dynamicPairwiseInnovationForm U := by
  rw [← dynamic_pairwise_innovation_form_eq_cell_sum U]
  refine Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => ?_))
  exact mul_nonneg (sq_nonneg _) (dynamicPairCellWeight_nonneg U i j)

/-! ## 2. Interface cellule ↔ préfixe de bloc -/

/-- **INTERFACE GRAVÉE (Tour 10D §5).** Le bloc d'innovation dynamique d'une cellule EST le
préfixe de bloc du Tour 10A–10C. Définitionnel, mais désormais nommé : c'est le point de
raccord entre l'architecture cellulaire (`Round26Round27RHClosure`) et l'architecture des
blocs canoniques (`Round26M57*`). -/
theorem dynamicInnovationBlock_eq_blockInnovationPrefix (i j : ℕ) :
    dynamicInnovationBlock i j = blockInnovationPrefix (j + 1) (i + 1) := rfl

/-! ## 3. Géométrie canonique d'une cellule non dégénérée -/

/-- **Bornes premières exactes d'une cellule non dégénérée.** Les quatre encadrements demandés
au Tour 10D §6, plus `j ≤ i`. Tout est déjà disponible : seule la composition manquait. -/
theorem dynamic_cell_canonical_endpoints {U : ℝ} {i j : ℕ}
    (hcell : scaleSubBreak U i j < scaleSubBreak U i (j + 1)) :
    (p (i + 1) : ℝ) ≤ scaleSubBreak U i j
      ∧ scaleSubBreak U i (j + 1) ≤ (p (i + 2) : ℝ)
      ∧ (p (j + 1) : ℝ) ≤ scaleSubBreak U i j / 4
      ∧ scaleSubBreak U i (j + 1) / 4 ≤ (p (j + 2) : ℝ)
      ∧ j ≤ i := by
  obtain ⟨hwl, hwr⟩ := scaleSubBreak_nontrivial_bounds hcell
  have houter : windowBreak U i < windowBreak U (i + 1) := by linarith
  obtain ⟨hpl, hpr⟩ := windowBreak_nontrivial_prime_bounds houter
  obtain ⟨hil, hir⟩ := scaleSubBreak_nontrivial_prime_bounds hcell
  refine ⟨by linarith, by linarith, by linarith, by linarith,
    scaleSubBreak_nontrivial_inner_index_le_outer_index hcell⟩

/-- **La cellule EST le bloc d'échelle canonique.** Pour une cellule non dégénérée de
paramètre `x = a(i,j)`, l'ensemble d'indices canonique
`{n : x/4 < p(n+1) ≤ x}` est EXACTEMENT `Ico (j+1) (i+1)`.

Aucune nouvelle définition de bloc n'est introduite : `scaleBlockIndex` est l'indicateur
canonique déjà utilisé par `scale_block_aT_eq_innovation_sum_add_boundary`. -/
theorem dynamic_cell_scale_block_eq_Ico {U : ℝ} {i j : ℕ}
    (hcell : scaleSubBreak U i j < scaleSubBreak U i (j + 1)) :
    (Finset.range (Nat.floor (scaleSubBreak U i j) + 1)).filter
        (scaleBlockIndex (scaleSubBreak U i j))
      = Finset.Ico (j + 1) (i + 1) := by
  obtain ⟨hOL, hOR, hIL, hIR, _hji⟩ := dynamic_cell_canonical_endpoints hcell
  set a : ℝ := scaleSubBreak U i j with hadef
  have hstep : a ≤ scaleSubBreak U i (j + 1) := le_of_lt hcell
  -- borne droite : `p (n+1) ≤ a ↔ n ≤ i`
  have hright : ∀ n : ℕ, (p (n + 1) : ℝ) ≤ a ↔ n ≤ i := by
    intro n
    constructor
    · intro hn
      by_contra hcon
      push_neg at hcon
      have : (p (i + 2) : ℝ) ≤ (p (n + 1) : ℝ) := by
        exact_mod_cast p_strictMono.monotone (by omega : i + 2 ≤ n + 1)
      linarith
    · intro hn
      have : (p (n + 1) : ℝ) ≤ (p (i + 1) : ℝ) := by
        exact_mod_cast p_strictMono.monotone (by omega : n + 1 ≤ i + 1)
      linarith
  -- borne gauche : `a/4 < p (n+1) ↔ j + 1 ≤ n`
  have hleft : ∀ n : ℕ, a / 4 < (p (n + 1) : ℝ) ↔ j + 1 ≤ n := by
    intro n
    constructor
    · intro hn
      by_contra hcon
      push_neg at hcon
      have : (p (n + 1) : ℝ) ≤ (p (j + 1) : ℝ) := by
        exact_mod_cast p_strictMono.monotone (by omega : n + 1 ≤ j + 1)
      linarith
    · intro hn
      have hmono : (p (j + 2) : ℝ) ≤ (p (n + 1) : ℝ) := by
        exact_mod_cast p_strictMono.monotone (by omega : j + 2 ≤ n + 1)
      linarith
  -- le majorant `⌊a⌋` n'est jamais contraignant sur le bloc
  have hfloor : ∀ n : ℕ, n ≤ i → n < Nat.floor a + 1 := by
    intro n hn
    have hp : (p (n + 1) : ℝ) ≤ a := (hright n).mpr hn
    have hge : ((n + 3 : ℕ) : ℝ) ≤ (p (n + 1) : ℝ) := by
      exact_mod_cast p_ge_add_two (n + 1)
    have hna : (n : ℝ) ≤ a := by push_cast at hge ⊢; linarith
    have : n ≤ Nat.floor a := Nat.le_floor (by exact_mod_cast hna)
    omega
  ext n
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, scaleBlockIndex, ← hadef]
  constructor
  · rintro ⟨_, hl, hr⟩
    exact ⟨(hleft n).mp hl, Nat.lt_succ_of_le ((hright n).mp hr)⟩
  · rintro ⟨hl, hr⟩
    have hni : n ≤ i := by omega
    exact ⟨hfloor n hni, (hleft n).mpr hl, (hright n).mpr hni⟩

/-! ## 4. Bords gauches canoniques : existence et monotonie -/

/-- **Existence du bord gauche canonique d'un paramètre.** Obtenu par le lemme générique
`downClosed_filter_eq_range` déjà compilé : l'ensemble `{n : p(n+1) ≤ x/4}` est fermé par le
bas (stricte monotonie de `p`), donc c'est un `range`. Aucune nouvelle définition n'est
introduite : l'énoncé est existentiel. -/
theorem exists_canonical_left_endpoint (x : ℝ) :
    ∃ m : ℕ, ∀ n : ℕ, n < m ↔ (p (n + 1) : ℝ) ≤ x / 4 := by
  classical
  have hdown : ∀ n n' : ℕ, (p (n + 1) : ℝ) ≤ x / 4 → n' ≤ n → (p (n' + 1) : ℝ) ≤ x / 4 := by
    intro n n' hn hn'
    have hmono : (p (n' + 1) : ℝ) ≤ (p (n + 1) : ℝ) :=
      Nat.cast_le.mpr (p_strictMono.monotone (Nat.add_le_add_right hn' 1))
    linarith
  obtain ⟨m, hm⟩ := downClosed_filter_eq_range (N := Nat.ceil (x / 4))
    (P := fun n => (p (n + 1) : ℝ) ≤ x / 4) hdown
  refine ⟨m, fun n => ?_⟩
  rw [← Finset.mem_range, ← hm, Finset.mem_filter, Finset.mem_range]
  refine ⟨fun h => h.2, fun hn => ⟨?_, hn⟩⟩
  have hge : ((n + 3 : ℕ) : ℝ) ≤ (p (n + 1) : ℝ) := by exact_mod_cast p_ge_add_two (n + 1)
  have hceil : x / 4 ≤ (Nat.ceil (x / 4) : ℝ) := Nat.le_ceil _
  push_cast at hge
  have hnN : (n : ℝ) ≤ (Nat.ceil (x / 4) : ℝ) := by linarith
  have : n ≤ Nat.ceil (x / 4) := by exact_mod_cast hnN
  omega

/-- **Famille des bords gauches canoniques des paramètres étendus `p(i+2)`.** -/
theorem exists_canonical_left_endpoint_family :
    ∃ e : ℕ → ℕ, ∀ i n : ℕ, n < e i ↔ (p (n + 1) : ℝ) ≤ (p (i + 2) : ℝ) / 4 := by
  choose e he using fun i : ℕ => exists_canonical_left_endpoint ((p (i + 2) : ℝ))
  exact ⟨e, he⟩

/-- **Monotonie des bords gauches canoniques (Tour 10D §7).** Si `x₁ ≤ x₂`, le bord gauche
canonique de `x₁` est `≤` celui de `x₂`. Aucune hypothèse de force RH ; pure monotonie du
seuil. -/
theorem canonical_left_endpoint_mono {m₁ m₂ : ℕ} {x₁ x₂ : ℝ} (hx : x₁ ≤ x₂)
    (h₁ : ∀ n : ℕ, n < m₁ ↔ (p (n + 1) : ℝ) ≤ x₁ / 4)
    (h₂ : ∀ n : ℕ, n < m₂ ↔ (p (n + 1) : ℝ) ≤ x₂ / 4) :
    m₁ ≤ m₂ := by
  by_contra hcon
  push_neg at hcon
  have hp : (p (m₂ + 1) : ℝ) ≤ x₁ / 4 := (h₁ m₂).mp hcon
  have : (p (m₂ + 1) : ℝ) ≤ x₂ / 4 := by linarith
  exact absurd ((h₂ m₂).mpr this) (lt_irrefl m₂)

/-- **`hmy` DÉCHARGÉ sur une cellule dynamique.** Le bord gauche `j+1` de la cellule est
inférieur au bord gauche canonique du paramètre étendu `x' = p(i+2)` : la cellule non
dégénérée fournit `4·p(j+1) ≤ a ≤ b ≤ p(i+2)`, donc `p(j+1) ≤ x'/4`. -/
theorem dynamic_cell_left_endpoint_le {U : ℝ} {i j my' : ℕ}
    (hcell : scaleSubBreak U i j < scaleSubBreak U i (j + 1))
    (hmy' : ∀ n : ℕ, n < my' ↔ (p (n + 1) : ℝ) ≤ (p (i + 2) : ℝ) / 4) :
    j + 1 ≤ my' := by
  obtain ⟨_, hOR, hIL, _, _⟩ := dynamic_cell_canonical_endpoints hcell
  have hstep : scaleSubBreak U i j ≤ scaleSubBreak U i (j + 1) := le_of_lt hcell
  have : (p (j + 1) : ℝ) ≤ (p (i + 2) : ℝ) / 4 := by linarith
  exact (hmy' j).mpr this

/-! ## 5. Coercivité cellulaire à deux blocs -/

/-- **COERCIVITÉ CELLULAIRE À DEUX BLOCS (cible du Tour 10D §8).** Sur toute cellule
d'échelle NON DÉGÉNÉRÉE, le carré du bloc d'innovation dynamique est majoré par la combinaison
des deux énergies pairwise : celle du bloc initial au paramètre `a(i,j)`, et celle du bloc
prolongé au paramètre `p(i+2)`.

L'hypothèse `hmy` du corollaire canonique du Tour 10C est ici DÉCHARGÉE
(`dynamic_cell_left_endpoint_le`) ; l'hypothèse d'activité l'est aussi, par la saturation du
bord droit `p(i+1) ≤ a`.

SENS : c'est une MINORATION des énergies par le carré du bloc, jamais l'inverse. -/
theorem dynamic_cell_two_block_coercivity {U : ℝ} {i j my' : ℕ}
    (hcell : scaleSubBreak U i j < scaleSubBreak U i (j + 1))
    (hmy' : ∀ n : ℕ, n < my' ↔ (p (n + 1) : ℝ) ≤ (p (i + 2) : ℝ) / 4) :
    (dynamicInnovationBlock i j) ^ 2
      ≤ 2 * scaleBlockPairEnergy (scaleSubBreak U i j) (j + 1) (i + 1)
        + 2 * scaleBlockPairEnergy ((p (i + 2) : ℝ)) my' (i + 2) := by
  obtain ⟨hOL, _, _, _, _⟩ := dynamic_cell_canonical_endpoints hcell
  have hmy : j + 1 ≤ my' := dynamic_cell_left_endpoint_le hcell hmy'
  have hactive : ∀ k, k < i → (p (k + 2) : ℝ) ≤ scaleSubBreak U i j := by
    intro k hk
    have : (p (k + 2) : ℝ) ≤ (p (i + 1) : ℝ) := by
      exact_mod_cast p_strictMono.monotone (by omega : k + 2 ≤ i + 1)
    linarith
  rw [dynamicInnovationBlock_eq_blockInnovationPrefix]
  exact canonical_terminal_prefix_two_block_coercivity (scaleSubBreak U i j) hmy hactive hmy'

/-! ## 6. Recomposition pondérée -/

/-- **RECOMPOSITION PONDÉRÉE (cible du Tour 10D §9).** La forme pairwise dynamique complète est
majorée par la somme, pondérée par les poids cellulaires POSITIFS, des coercivités à deux blocs
de chaque cellule. Les cellules dégénérées contribuent exactement `0` des deux côtés.

Aucune hypothèse sur `U` : la représentation cellulaire est inconditionnelle, et la coercivité
cellulaire ne dépend que de la non-dégénérescence de la cellule.

AUCUNE INVERSION DU SENS DES INÉGALITÉS. Mais aussi : AUCUNE FERMETURE. Le membre de droite
n'est borné nulle part ; il remplace un objet non contrôlé par une somme d'objets non
contrôlés. -/
theorem dynamicPairwiseInnovationForm_le_weighted_two_block_energy
    (U : ℝ) {e : ℕ → ℕ}
    (he : ∀ i n : ℕ, n < e i ↔ (p (n + 1) : ℝ) ≤ (p (i + 2) : ℝ) / 4) :
    dynamicPairwiseInnovationForm U
      ≤ ∑ i ∈ Finset.range (canonicalTHorizon (U + Real.log 2)),
          ∑ j ∈ Finset.range (canonicalTHorizon U),
            (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1))
              * (2 * scaleBlockPairEnergy (scaleSubBreak U i j) (j + 1) (i + 1)
                  + 2 * scaleBlockPairEnergy ((p (i + 2) : ℝ)) (e i) (i + 2)) := by
  rw [← dynamic_pairwise_innovation_form_eq_cell_sum U]
  refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
  rcases lt_or_eq_of_le (scaleSubBreak_step_nonneg U i j) with hcell | hdeg
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_left
      (dynamic_cell_two_block_coercivity hcell (he i))
      (dynamicPairCellWeight_nonneg U i j)
  · rw [dynamicPairCellWeight_eq_zero_of_degenerate hdeg]
    simp

/-! ## 7. Multiplicité : la ligne `i` a un poids total UNIFORMÉMENT borné -/

/-- **Télescopage exact du poids cellulaire sur une ligne.** -/
theorem dynamicPairCellWeight_row_sum_eq (U : ℝ) (i J : ℕ) :
    ∑ j ∈ Finset.range J,
        (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1))
      = 1 / scaleSubBreak U i 0 - 1 / scaleSubBreak U i J :=
  Finset.sum_range_sub' (fun j => 1 / scaleSubBreak U i j) J

/-- **MULTIPLICITÉ UNIFORME (Tour 10D §10).** Le poids cellulaire total d'une ligne `i` est
majoré par `1/exp U`, UNIFORMÉMENT en `i` et en la longueur `J` de la ligne. Le terme de bloc
prolongé, qui ne dépend que de `i`, apparaît donc dans la recomposition pondérée avec une
masse totale bornée par `1/exp U` — c'est le seul recouvrement borné réellement compilé.

Aucune borne sur l'écart premier maximal n'est supposée. -/
theorem dynamicPairCellWeight_row_sum_le (U : ℝ) (i J : ℕ) :
    ∑ j ∈ Finset.range J,
        (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1))
      ≤ 1 / Real.exp U := by
  rw [dynamicPairCellWeight_row_sum_eq U i J]
  have h0 : Real.exp U ≤ scaleSubBreak U i 0 := (scaleSubBreak_mem_window U i 0).1
  have hJpos : 0 < scaleSubBreak U i J :=
    lt_of_lt_of_le (Real.exp_pos U) (scaleSubBreak_mem_window U i J).1
  have hle : 1 / scaleSubBreak U i 0 ≤ 1 / Real.exp U :=
    one_div_le_one_div_of_le (Real.exp_pos U) h0
  have hnn : 0 ≤ 1 / scaleSubBreak U i J := le_of_lt (by positivity)
  linarith

/-- **Le terme de bloc PROLONGÉ se factorise exactement sur chaque ligne.** Sa contribution
totale est `(poids total de la ligne) × 2 × E_prolongée(i)`, avec un poids total borné par
`1/exp U` (`dynamicPairCellWeight_row_sum_le`).

Le terme de bloc INITIAL, lui, NE se factorise PAS : son paramètre `scaleSubBreak U i j` varie
avec `j`. Aucun regroupement n'est donc disponible de ce côté — c'est une limitation
compilée, pas une omission. -/
theorem extended_block_term_row_factorisation (U : ℝ) (e : ℕ → ℕ) (i J : ℕ) :
    ∑ j ∈ Finset.range J,
        (1 / scaleSubBreak U i j - 1 / scaleSubBreak U i (j + 1))
          * (2 * scaleBlockPairEnergy ((p (i + 2) : ℝ)) (e i) (i + 2))
      = (1 / scaleSubBreak U i 0 - 1 / scaleSubBreak U i J)
          * (2 * scaleBlockPairEnergy ((p (i + 2) : ℝ)) (e i) (i + 2)) := by
  rw [← Finset.sum_mul, dynamicPairCellWeight_row_sum_eq U i J]

end RhGap

/-!
## Audit d'axiomes — Tour 10D
-/

#print axioms RhGap.dynamicPairCellWeight_nonneg
#print axioms RhGap.dynamicPairCellWeight_eq_zero_of_degenerate
#print axioms RhGap.dynamicPairwiseInnovationForm_nonneg
#print axioms RhGap.dynamicInnovationBlock_eq_blockInnovationPrefix
#print axioms RhGap.dynamic_cell_canonical_endpoints
#print axioms RhGap.dynamic_cell_scale_block_eq_Ico
#print axioms RhGap.exists_canonical_left_endpoint
#print axioms RhGap.exists_canonical_left_endpoint_family
#print axioms RhGap.canonical_left_endpoint_mono
#print axioms RhGap.dynamic_cell_left_endpoint_le
#print axioms RhGap.dynamic_cell_two_block_coercivity
#print axioms RhGap.dynamicPairwiseInnovationForm_le_weighted_two_block_energy
#print axioms RhGap.dynamicPairCellWeight_row_sum_eq
#print axioms RhGap.dynamicPairCellWeight_row_sum_le
#print axioms RhGap.extended_block_term_row_factorisation
