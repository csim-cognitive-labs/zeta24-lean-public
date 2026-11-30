/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Anthropic
-/
import RhGapCriterion.Round26B4ConstellationRefinementTable

/-!
# Tour 26-B4 — vue ordonnée dérivée de la constellation

Ce module construit une PRÉSENTATION ORDONNÉE DÉRIVÉE de la constellation canonique
`heightConstellation T` déjà compilée dans `Round26B4ConstellationRefinementTable.lean`. Le
finset canonique utilisé pour toutes les sommes n'est PAS remplacé : `heightConstellation`
reste l'unique objet servant aux projections collectives (`heightConstellation_sum_eq_canonical`
etc.). Ce module se contente d'exhiber, pour les représentants de partie imaginaire strictement
positive, une LISTE triée par un ordre canonique dérivé — hauteur (`im`) croissante d'abord,
partie réelle (`re`) croissante en cas d'égalité de hauteur.

Le départage par `re` rend cet ordre TOTAL sans jamais supposer `Re ρ = 1/2` : aucun énoncé de
ce fichier ne fixe, ne suppose ni n'utilise la position de la partie réelle d'un zéro sur la
droite critique. Aucun énoncé ici ne prouve RH, ne borne `B4`, ni ne fixe de région sans zéro :
c'est une réorganisation ordonnée, sans perte, de l'objet canonique déjà compilé.
-/

noncomputable section

open Complex Finset
open scoped List

namespace RhGap

/-! ## 1. La clé d'ordre canonique et l'ordre dérivé -/

/-- Clé d'ordre canonique d'un zéro : hauteur (`im`) d'abord, partie réelle (`re`) en
départage. Le départage rend l'ordre total SANS supposer `Re ρ = 1/2`. -/
noncomputable def zeroOrderKey (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : Lex (ℝ × ℝ) :=
  toLex ((ρ : ℂ).im, (ρ : ℂ).re)

/-- `zeroOrderKey` est injective : elle détermine entièrement `ρ`, hauteur et départage
compris. La preuve remonte de l'égalité des clés à l'égalité des paires (`toLex_inj`), puis à
l'égalité des parties imaginaire et réelle, puis (`Complex.ext`) à l'égalité des valeurs
complexes, puis (`Subtype.ext`) à l'égalité des zéros comme éléments du sous-type. -/
theorem zeroOrderKey_injective : Function.Injective zeroOrderKey := by
  intro ρ σ hkey
  have hpair : ((ρ : ℂ).im, (ρ : ℂ).re) = ((σ : ℂ).im, (σ : ℂ).re) := toLex_inj.mp hkey
  have him : (ρ : ℂ).im = (σ : ℂ).im := congrArg Prod.fst hpair
  have hre : (ρ : ℂ).re = (σ : ℂ).re := congrArg Prod.snd hpair
  exact Subtype.ext (Complex.ext hre him)

/-- Ordre canonique dérivé sur les zéros : `ρ` précède `σ` ssi la clé d'ordre de `ρ` précède
(au sens large) celle de `σ`. -/
def ZeroLe (ρ σ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : Prop := zeroOrderKey ρ ≤ zeroOrderKey σ

instance : DecidableRel ZeroLe :=
  fun ρ σ => inferInstanceAs (Decidable (zeroOrderKey ρ ≤ zeroOrderKey σ))

instance : IsTrans {ρ : ℂ // IsNontrivialZetaZero ρ} ZeroLe :=
  ⟨fun _ _ _ hab hbc => le_trans hab hbc⟩

/-- Antisymétrie de l'ordre dérivé. C'est le fait mathématiquement porteur de cette
construction : l'antisymétrie de l'ordre lexicographique sur les clés, combinée à l'injectivité
de `zeroOrderKey`, force `ρ = σ`. -/
instance : Std.Antisymm ZeroLe :=
  ⟨fun ρ σ hab hba => zeroOrderKey_injective (le_antisymm hab hba)⟩

instance : Std.Total ZeroLe :=
  ⟨fun ρ σ => le_total (zeroOrderKey ρ) (zeroOrderKey σ)⟩

/-! ## 2. Représentants positifs et vue ordonnée -/

/-- Représentants de hauteur strictement positive de la constellation. -/
noncomputable def positiveRepresentatives (T : ℝ) : Finset {ρ : ℂ // IsNontrivialZetaZero ρ} :=
  (heightConstellation T).filter (fun ρ => 0 < (ρ : ℂ).im)

/-- Vue ordonnée dérivée : représentants positifs triés par (`Im` croissant, puis `Re`
croissant en cas d'égalité). -/
noncomputable def orderedPositiveRepresentatives (T : ℝ) :
    List {ρ : ℂ // IsNontrivialZetaZero ρ} :=
  (positiveRepresentatives T).sort ZeroLe

/-! ## 3. T1 — appartenance -/

/-- **T1** Appartenance à la vue ordonnée : hauteur strictement positive et hauteur bornée. Le
fait que chaque élément soit un zéro non trivial authentique est porté par le sous-type
lui-même — il n'y a rien de plus à prouver à ce sujet. -/
theorem mem_orderedPositiveRepresentatives
    {T : ℝ} {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}} :
    ρ ∈ orderedPositiveRepresentatives T ↔ 0 < (ρ : ℂ).im ∧ |(ρ : ℂ).im| < T := by
  unfold orderedPositiveRepresentatives positiveRepresentatives
  rw [Finset.mem_sort, Finset.mem_filter, mem_heightConstellation, and_comm]

/-- **T1 (corollaire)** Forme lisible sans valeur absolue : la hauteur positive est
strictement encadrée par `0` et `T`. -/
theorem mem_orderedPositiveRepresentatives_iff_lt
    {T : ℝ} {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}} :
    ρ ∈ orderedPositiveRepresentatives T ↔ 0 < (ρ : ℂ).im ∧ (ρ : ℂ).im < T := by
  rw [mem_orderedPositiveRepresentatives]
  constructor
  · rintro ⟨hpos, hlt⟩
    rw [abs_of_pos hpos] at hlt
    exact ⟨hpos, hlt⟩
  · rintro ⟨hpos, hlt⟩
    rw [abs_of_pos hpos]
    exact ⟨hpos, hlt⟩

/-! ## 4. T2 — tri strict -/

/-- **T2** La vue ordonnée est STRICTEMENT triée par la clé d'ordre : `Sorted ZeroLe` combiné
à l'absence de doublon (`sort_nodup`) exclut l'égalité des clés entre voisins adjacents dans la
relation `Pairwise`, ce qui promeut `≤` en `<` via l'injectivité de `zeroOrderKey`. -/
theorem orderedPositiveRepresentatives_pairwise_lt (T : ℝ) :
    (orderedPositiveRepresentatives T).Pairwise
      (fun ρ σ => zeroOrderKey ρ < zeroOrderKey σ) := by
  have hsorted : (orderedPositiveRepresentatives T).Pairwise ZeroLe :=
    Finset.pairwise_sort _ ZeroLe
  have hnodup : (orderedPositiveRepresentatives T).Nodup :=
    Finset.sort_nodup _ ZeroLe
  refine (hsorted.and hnodup).imp ?_
  rintro ρ σ ⟨hle, hne⟩
  exact lt_of_le_of_ne hle (fun hkeyeq => hne (zeroOrderKey_injective hkeyeq))

/-- **T2 (conséquence lisible)** Deux entrées voisines de la vue ordonnée diffèrent
strictement : ou bien la seconde a une hauteur strictement plus grande, ou bien les deux ont la
même hauteur et la seconde a une partie réelle strictement plus grande. -/
theorem orderedPositiveRepresentatives_pairwise_lt_human (T : ℝ) :
    (orderedPositiveRepresentatives T).Pairwise
      (fun (ρ σ : {ρ : ℂ // IsNontrivialZetaZero ρ}) => (ρ : ℂ).im < (σ : ℂ).im
        ∨ ((ρ : ℂ).im = (σ : ℂ).im ∧ (ρ : ℂ).re < (σ : ℂ).re)) := by
  refine (orderedPositiveRepresentatives_pairwise_lt T).imp ?_
  intro ρ σ hkey
  unfold zeroOrderKey at hkey
  rw [Prod.Lex.toLex_lt_toLex] at hkey
  exact hkey

/-! ## 5. T3 — absence de doublon -/

/-- **T3** La vue ordonnée n'a pas de doublon. -/
theorem orderedPositiveRepresentatives_nodup (T : ℝ) :
    (orderedPositiveRepresentatives T).Nodup :=
  Finset.sort_nodup _ ZeroLe

/-! ## 6. T4 — complétude -/

/-- **T4** La vue ordonnée contient EXACTEMENT les représentants positifs : ni plus, ni
moins. -/
theorem orderedPositiveRepresentatives_toFinset (T : ℝ) :
    (orderedPositiveRepresentatives T).toFinset = positiveRepresentatives T :=
  Finset.sort_toFinset _ ZeroLe

/-! ## 7. T5 — appariement conjugué -/

/-- **T5** Pour tout `ρ` de la vue ordonnée, le zéro conjugué appartient à
`heightConstellation T` et en est un membre DISTINCT. Les deux zéros conjugués restent des
entrées individuelles et complexes : aucune moyenne, aucune partie réelle doublée. -/
theorem orderedPositiveRepresentatives_conjugate_distinct
    {T : ℝ} {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}} (hρ : ρ ∈ orderedPositiveRepresentatives T) :
    ∃ σ ∈ heightConstellation T, σ ≠ ρ ∧ (σ : ℂ) = (starRingEnd ℂ) (ρ : ℂ) := by
  rw [mem_orderedPositiveRepresentatives] at hρ
  obtain ⟨hpos, hlt⟩ := hρ
  have hmem : ρ ∈ heightConstellation T := mem_heightConstellation.mpr hlt
  exact conjugate_rows_distinct ρ hmem (ne_of_gt hpos)

/-! ## 8. T6 — même famille de zéros que la table non ordonnée -/

/-- **T6** Tout zéro de la constellation apparaît, soit directement dans la vue ordonnée (s'il
est de hauteur positive), soit par son conjugué (s'il est de hauteur négative — le conjugué est
alors de hauteur positive et reste dans la constellation par `mem_heightConstellation`).
**Énoncé INCONDITIONNEL** : il n'y a pas de troisième cas et pas d'hypothèse `im ≠ 0` à fournir.
`nontrivial_zeta_zero_im_ne_zero` (`ZetaRealAxisNonvanishing.lean`) prouve, sans condition, que
tout élément du sous-type `{ρ : ℂ // IsNontrivialZetaZero ρ}` a `(ρ : ℂ).im ≠ 0` ; ce fait est
déchargé en interne ici, il n'est donc plus nécessaire de le supposer en hypothèse. Il n'y a pas
de zéro non trivial de partie imaginaire nulle : aucun zéro n'est non couvert. -/
theorem heightConstellation_mem_ordered_or_conjugate
    {T : ℝ} {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}} (hρ : ρ ∈ heightConstellation T) :
    ρ ∈ orderedPositiveRepresentatives T
      ∨ (⟨(starRingEnd ℂ) (ρ : ℂ), (isNontrivialZetaZero_conj_iff (ρ : ℂ)).mpr ρ.property⟩ :
          {ρ : ℂ // IsNontrivialZetaZero ρ}) ∈ orderedPositiveRepresentatives T := by
  have him : (ρ : ℂ).im ≠ 0 := nontrivial_zeta_zero_im_ne_zero ρ.property
  rw [mem_heightConstellation] at hρ
  rcases lt_or_gt_of_ne him with hneg | hpos
  · right
    rw [mem_orderedPositiveRepresentatives]
    refine ⟨?_, ?_⟩
    · simpa using (neg_pos.mpr hneg)
    · simpa [Complex.conj_im, abs_neg] using hρ
  · left
    rw [mem_orderedPositiveRepresentatives]
    exact ⟨hpos, hρ⟩

/-! ## 9. T7 — les sommes canoniques sont inchangées -/

/-- **T7a** Sommer une fonction sur la liste ordonnée coïncide exactement avec la sommer sur
les représentants positifs (l'ensemble canonique, non ordonné) : la présentation ordonnée ne
change AUCUNE somme. -/
theorem orderedPositiveRepresentatives_sum_eq
    {β : Type*} [AddCommMonoid β] (T : ℝ) (f : {ρ : ℂ // IsNontrivialZetaZero ρ} → β) :
    ((orderedPositiveRepresentatives T).map f).sum = ∑ ρ ∈ positiveRepresentatives T, f ρ := by
  have hperm : orderedPositiveRepresentatives T ~ (positiveRepresentatives T).toList :=
    Finset.sort_perm_toList _ ZeroLe
  rw [(hperm.map f).sum_eq, Finset.sum_map_toList]

/-- **T7b** L'ensemble canonique des représentants positifs est un sous-ensemble de la
constellation canonique `heightConstellation T`, laquelle n'est ni remplacée ni modifiée par
cette vue ordonnée. -/
theorem positiveRepresentatives_subset_heightConstellation (T : ℝ) :
    positiveRepresentatives T ⊆ heightConstellation T :=
  Finset.filter_subset _ _

/-! ## 10. Appariement conjugué CONSTRUIT — `conjugateMate` -/

/-- Le zéro conjugué de `ρ`, construit comme une fonction totale (et non seulement affirmé
exister). C'est la même construction que celle déjà utilisée ponctuellement dans
`conjugate_rows_distinct` et `heightConstellation_conj_mem`, ici érigée en application. -/
noncomputable def conjugateMate (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    {ρ : ℂ // IsNontrivialZetaZero ρ} :=
  ⟨(starRingEnd ℂ) (ρ : ℂ), (isNontrivialZetaZero_conj_iff (ρ : ℂ)).mpr ρ.property⟩

/-- La valeur complexe sous-jacente de `conjugateMate ρ` est exactement `conj ρ`. -/
theorem conjugateMate_coe (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    (conjugateMate ρ : ℂ) = (starRingEnd ℂ) (ρ : ℂ) := rfl

/-- `conjugateMate` est une involution : appliquer la conjugaison deux fois rend le zéro
d'origine. -/
theorem conjugateMate_involutive : Function.Involutive conjugateMate := by
  intro ρ
  apply Subtype.ext
  show (starRingEnd ℂ) ((starRingEnd ℂ) (ρ : ℂ)) = (ρ : ℂ)
  rw [Complex.conj_conj]

/-- `conjugateMate` est injective : conséquence immédiate de l'involutivité. -/
theorem conjugateMate_injective : Function.Injective conjugateMate :=
  conjugateMate_involutive.injective

/-- `conjugateMate ρ` est TOUJOURS distinct de `ρ` : aucun zéro non trivial n'est son propre
conjugué, puisqu'aucun n'a de partie imaginaire nulle
(`nontrivial_zeta_zero_im_ne_zero`). -/
theorem conjugateMate_ne_self (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    conjugateMate ρ ≠ ρ := by
  intro heq
  have hc : (starRingEnd ℂ) (ρ : ℂ) = (ρ : ℂ) := by
    have hcoe := congrArg (fun x : {ρ : ℂ // IsNontrivialZetaZero ρ} => (x : ℂ)) heq
    simpa [conjugateMate_coe] using hcoe
  exact nontrivial_zeta_zero_im_ne_zero ρ.property (Complex.conj_eq_iff_im.mp hc)

/-- `conjugateMate` renverse le signe de la hauteur (`im`). -/
theorem conjugateMate_im (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    (conjugateMate ρ : ℂ).im = -(ρ : ℂ).im := by
  rw [conjugateMate_coe, Complex.conj_im]

/-- `conjugateMate` préserve l'appartenance à `heightConstellation T` : seule la valeur
absolue de la hauteur compte. -/
theorem conjugateMate_mem_heightConstellation
    {T : ℝ} {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}} (hρ : ρ ∈ heightConstellation T) :
    conjugateMate ρ ∈ heightConstellation T := by
  rw [mem_heightConstellation] at hρ ⊢
  rw [conjugateMate_im, abs_neg]
  exact hρ

/-! ## 11. Décomposition complète de la constellation canonique -/

/-- Représentants de hauteur strictement négative de la constellation. -/
noncomputable def negativeRepresentatives (T : ℝ) : Finset {ρ : ℂ // IsNontrivialZetaZero ρ} :=
  (heightConstellation T).filter (fun ρ => (ρ : ℂ).im < 0)

/-- Les représentants positifs et négatifs sont disjoints (une hauteur ne peut être à la fois
strictement positive et strictement négative). -/
theorem heightConstellation_disjoint_pos_neg (T : ℝ) :
    Disjoint (positiveRepresentatives T) (negativeRepresentatives T) := by
  rw [Finset.disjoint_left]
  intro ρ hpos hneg
  unfold positiveRepresentatives at hpos
  unfold negativeRepresentatives at hneg
  rw [Finset.mem_filter] at hpos hneg
  linarith [hpos.2, hneg.2]

/-- **Décomposition complète.** La constellation canonique est EXACTEMENT la réunion des
représentants positifs et négatifs : il n'y a pas de troisième catégorie, puisqu'aucun zéro non
trivial n'a de hauteur nulle (`nontrivial_zeta_zero_im_ne_zero`). C'est ici que la fausse
« lacune » de la section précédente disparaît complètement : elle n'était qu'une hypothèse
inutile. -/
theorem heightConstellation_eq_pos_union_neg (T : ℝ) :
    heightConstellation T = positiveRepresentatives T ∪ negativeRepresentatives T := by
  ext ρ
  rw [Finset.mem_union]
  unfold positiveRepresentatives negativeRepresentatives
  rw [Finset.mem_filter, Finset.mem_filter]
  constructor
  · intro hρ
    have him : (ρ : ℂ).im ≠ 0 := nontrivial_zeta_zero_im_ne_zero ρ.property
    rcases lt_or_gt_of_ne him with hneg | hpos
    · exact Or.inr ⟨hρ, hneg⟩
    · exact Or.inl ⟨hρ, hpos⟩
  · rintro (⟨hρ, _⟩ | ⟨hρ, _⟩) <;> exact hρ

/-- Les représentants négatifs sont exactement l'image des représentants positifs par
`conjugateMate` : la structure de la conjugaison, pas seulement son existence ponctuelle. -/
theorem negativeRepresentatives_eq_image (T : ℝ) :
    negativeRepresentatives T = (positiveRepresentatives T).image conjugateMate := by
  ext ρ
  simp only [Finset.mem_image, negativeRepresentatives, positiveRepresentatives,
    Finset.mem_filter]
  constructor
  · rintro ⟨hρmem, hneg⟩
    refine ⟨conjugateMate ρ, ?_, conjugateMate_involutive ρ⟩
    refine ⟨conjugateMate_mem_heightConstellation hρmem, ?_⟩
    rw [conjugateMate_im]
    linarith
  · rintro ⟨σ, ⟨hσmem, hσpos⟩, hσeq⟩
    rw [← hσeq]
    refine ⟨conjugateMate_mem_heightConstellation hσmem, ?_⟩
    rw [conjugateMate_im]
    linarith

/-! ## 12. L'identité somme-par-paire -/

/-- **Le théorème central de ce module.** Sommer sur la constellation canonique complète
équivaut exactement à sommer, sur les seuls représentants positifs, la somme de `f` en `ρ` et de
`f` en son conjugué `conjugateMate ρ`. Ceci PROUVE (et ne fait plus seulement affirmer) que la
décomposition en paires conjuguées est une recomposition sans perte de la somme canonique
complète. -/
theorem heightConstellation_sum_eq_pair_sum
    {β : Type*} [AddCommMonoid β] (T : ℝ) (f : {ρ : ℂ // IsNontrivialZetaZero ρ} → β) :
    ∑ ρ ∈ heightConstellation T, f ρ
      = ∑ ρ ∈ positiveRepresentatives T, (f ρ + f (conjugateMate ρ)) := by
  rw [heightConstellation_eq_pos_union_neg T,
      Finset.sum_union (heightConstellation_disjoint_pos_neg T),
      negativeRepresentatives_eq_image T,
      Finset.sum_image (fun ρ _ σ _ h => conjugateMate_injective h)]
  rw [← Finset.sum_add_distrib]

/-! ## 13. La convention `2·Re` de l'expérience est certifiée -/

/-- Le terme résiduel individuel de `conjugateMate ρ` est exactement le conjugué du terme
résiduel individuel de `ρ` : reformulation de `nontrivialZeroResidueTerm_conj`
(`Round26B4ConstellationRefinementTable.lean`) à travers `conjugateMate`. -/
theorem nontrivialZeroResidueTerm_conjugateMate {x : ℝ} (hx : 0 < x)
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    nontrivialZeroResidueTerm x (conjugateMate ρ)
      = (starRingEnd ℂ) (nontrivialZeroResidueTerm x ρ) :=
  (nontrivialZeroResidueTerm_conj hx ρ).symm

/-- **La projection collective canonique EST le pliage `2·Re` de l'expérience sur les
représentants positifs.** Ceci est une IDENTITÉ EXACTE, pas une approximation : ce qu'elle
oublie n'est pas de la précision, mais la distinction entre `ρ` et son conjugué
`conjugateMate ρ` — deux zéros distincts (`conjugateMate_ne_self`) dont seule la somme
`f ρ + f (conjugateMate ρ) = 2 · Re (f ρ)` est retenue. Voir aussi
`collective_projection_im_eq_zero` : la projection collective est réelle, cohérent avec le fait
qu'elle s'écrive comme une somme de réels `2 · Re (…)`. -/
theorem collective_projection_eq_two_re_over_positive {x : ℝ} (hx : 0 < x) (T : ℝ) :
    ∑ ρ ∈ heightConstellation T, nontrivialZeroResidueTerm x ρ
      = ∑ ρ ∈ positiveRepresentatives T, (2 * ((nontrivialZeroResidueTerm x ρ).re : ℂ)) := by
  rw [heightConstellation_sum_eq_pair_sum T (nontrivialZeroResidueTerm x)]
  apply Finset.sum_congr rfl
  intro ρ _
  rw [nontrivialZeroResidueTerm_conjugateMate hx ρ, Complex.add_conj]
  push_cast
  ring

end RhGap
