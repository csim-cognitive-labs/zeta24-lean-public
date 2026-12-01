/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Anthropic
-/
import RhGapCriterion.Round26B4RealBlockVoiceExhibition

/-!
# Tour 26-B4 — table étiquetée de raffinement de la constellation (zéro × transition première)

Ce module construit la TABLE ÉTIQUETÉE dont les lignes sont indexées par les zéros de la
constellation de hauteur `T` (`heightConstellation T`, alias transparent de l'objet canonique
`nontrivialZetaZerosByHeightSubtypeFinset`, promu en public dans
`ZetaNontrivialZeroResidueSeriesP4_5.lean`) et dont les colonnes sont indexées par les
transitions premières consécutives `p (n+k) → p (n+k+1)`.

L'objet `blockZeroContribution` de `Round26B4RealBlockVoiceExhibition.lean` ne retient, pour un
bloc pris seul, que ses deux bornes (`blockZeroContribution_boundary_only`). Ce fait est
DÉFINITIONNEL (différence des deux termes de bord) et sa portée est DÉGÉNÉRÉE : l'injectivité de
la suite des premiers force deux blocs canoniques de mêmes bornes à être le MÊME bloc
(`no_distinct_same_boundary_blocks`), si bien qu'il ne compare jamais deux blocs réels distincts.
La table étiquetée construite ici est strictement plus fine pour une raison indépendante : chaque
case individuelle (`constellationRefinementEntry`) est recouvrable à partir de la famille de
raffinement complète (`entry_recovers_from_table`), alors qu'un total de bloc isolé ne l'est pas
par définition. On établit en outre que la projection collective sur toute une constellation est
invariante par conjugaison globale, donc RÉELLE (`collective_projection_im_eq_zero`) : elle ne
peut donc jamais se substituer aux lignes complexes étiquetées de la table. On établit :

* la double monotonie de la table sous extension de hauteur (`T`) et sous raffinement (`k`) ;
* le carré de commutation exact entre ces deux extensions (`double_refinement_commutes`) ;
* la projection collective (somme sur toute une ligne / colonne / bloc) et son lien exact avec
  la somme complexe canonique déjà compilée (`heightConstellation_sum_eq_canonical`) ;
* des théorèmes adversariaux de portée (constellation vide en dessous de `0`, distinction du
  zéro et de son conjugué comme lignes distinctes, non-récupérabilité du total de ligne seul).

Aucun énoncé ici ne prouve RH, ne borne `B4`, ni ne fixe de région sans zéro : c'est une
réorganisation étiquetée, sans perte, de la formule explicite déjà compilée.
-/

noncomputable section

open Complex Finset

namespace RhGap

/-! ## 1. La constellation et l'entrée de table -/

/-- Constellation canonique de hauteur `T` : alias transparent de l'objet existant. -/
noncomputable def heightConstellation (T : ℝ) :
    Finset {ρ : ℂ // IsNontrivialZetaZero ρ} :=
  nontrivialZetaZerosByHeightSubtypeFinset T

/-- Contribution individuelle exacte de `ρ` sur la transition première `p(n+k) → p(n+k+1)`. -/
noncomputable def zeroPrimeStepContribution
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (n k : ℕ) : ℂ :=
  nontrivialZeroResidueTerm (p (n + k + 1)) ρ
    - nontrivialZeroResidueTerm (p (n + k)) ρ

/-- Domaine étiqueté de la table : lignes = zéros de la constellation, colonnes = transitions. -/
noncomputable def constellationRefinementDomain (T : ℝ) (k : ℕ) :
    Finset ({ρ : ℂ // IsNontrivialZetaZero ρ} × ℕ) :=
  (heightConstellation T) ×ˢ (Finset.range k)

/-- Entrée de la table en une case étiquetée. Indépendante de `T` et de `k`. -/
noncomputable def constellationRefinementEntry
    (n : ℕ) (x : {ρ : ℂ // IsNontrivialZetaZero ρ} × ℕ) : ℂ :=
  zeroPrimeStepContribution x.1 n x.2

/-- `heightConstellation` ne duplique pas l'objet canonique : coïncidence définitionnelle. -/
theorem heightConstellation_eq (T : ℝ) :
    heightConstellation T = nontrivialZetaZerosByHeightSubtypeFinset T := rfl

/-! ## 2. T1–T2 — appartenance et monotonie en hauteur -/

/-- **T1** Appartenance à la constellation : condition de hauteur uniquement, la moitié
`IsNontrivialZetaZero` étant déjà portée par le sous-type lui-même. -/
theorem mem_heightConstellation
    {T : ℝ} {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}} :
    ρ ∈ heightConstellation T ↔ |(ρ : ℂ).im| < T :=
  mem_nontrivialZetaZerosByHeightSubtypeFinset

/-- **T2** La constellation croît (au sens large) avec la hauteur. -/
theorem heightConstellation_mono
    {T T' : ℝ} (h : T ≤ T') :
    heightConstellation T ⊆ heightConstellation T' := by
  intro ρ hρ
  rw [mem_heightConstellation] at hρ ⊢
  linarith

/-! ## 3. T3 — réalité des colonnes premières -/

/-- **T3a** La borne gauche d'une transition est un nombre premier. -/
theorem refinementColumn_left_prime (n t : ℕ) : Nat.Prime (p (n + t)) :=
  p_prime (n + t)

/-- **T3b** La borne droite d'une transition est un nombre premier. -/
theorem refinementColumn_right_prime (n t : ℕ) : Nat.Prime (p (n + t + 1)) :=
  p_prime (n + t + 1)

/-- **T3c** Une transition est strictement croissante. -/
theorem refinementColumn_strictMono (n t : ℕ) : p (n + t) < p (n + t + 1) :=
  p_strictMono (by omega)

/-- **T3d** Deux colonnes distinctes de la même ligne sont ordonnées comme leurs indices. -/
theorem refinementColumn_order (n t u : ℕ) (h : t < u) : p (n + t) < p (n + u) :=
  p_strictMono (by omega)

/-! ## 4. T4–T5 — l'entrée est l'incrément du bloc, et la ligne se télescope -/

/-- **T4** L'entrée de table est exactement l'incrément du bloc premier réel. -/
theorem zeroPrimeStepContribution_eq_block_step
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (n k : ℕ) :
    zeroPrimeStepContribution ρ n k
      = blockZeroContribution ρ n (k + 1) - blockZeroContribution ρ n k :=
  (blockZeroContribution_step ρ n k).symm

/-- **T5 (cas `k = 0`)** Ligne vide : somme nulle, bloc trivial. -/
theorem row_telescoping_zero (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (n : ℕ) :
    (∑ t ∈ Finset.range 0, zeroPrimeStepContribution ρ n t) = 0
      ∧ blockZeroContribution ρ n 0 = 0 := by
  refine ⟨by simp, ?_⟩
  unfold blockZeroContribution
  simp

/-- **T5 (cas `k = 1`)** Ligne à une seule transition. -/
theorem row_telescoping_one (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (n : ℕ) :
    (∑ t ∈ Finset.range 1, zeroPrimeStepContribution ρ n t)
      = blockZeroContribution ρ n 1 := by
  simp [zeroPrimeStepContribution, blockZeroContribution]

/-- **T5** La ligne complète d'une constellation se télescope exactement dans le bloc. -/
theorem row_telescoping
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (n k : ℕ) :
    (∑ t ∈ Finset.range k, zeroPrimeStepContribution ρ n t)
      = blockZeroContribution ρ n k := by
  induction k with
  | zero => exact (row_telescoping_zero ρ n).2 ▸ (row_telescoping_zero ρ n).1
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, zeroPrimeStepContribution_eq_block_step]
    ring

/-! ## 5. T6 — raffinement du domaine par colonne -/

/-- **T6a** Le domaine à `k+1` colonnes est le domaine à `k` colonnes union la nouvelle
colonne, à hauteur fixée. -/
theorem constellationRefinementDomain_succ (T : ℝ) (k : ℕ) :
    constellationRefinementDomain T (k + 1)
      = constellationRefinementDomain T k ∪ (heightConstellation T ×ˢ ({k} : Finset ℕ)) := by
  unfold constellationRefinementDomain
  rw [Finset.range_add_one, Finset.insert_eq, Finset.union_comm ({k} : Finset ℕ),
    Finset.product_union]

/-- **T6b** Le domaine croît (au sens large) avec le nombre de colonnes, à hauteur fixée. -/
theorem constellationRefinementDomain_mono_col
    (T : ℝ) {k k' : ℕ} (h : k ≤ k') :
    constellationRefinementDomain T k ⊆ constellationRefinementDomain T k' := by
  apply Finset.product_subset_product (Finset.Subset.refl _)
  exact Finset.range_subset_range.mpr h

/-- **T6c** Lemme DÉFINITIONNEL (preuve `rfl`) de présentation : `constellationRefinementEntry`
n'a `T` et `k` NI comme arguments ni comme paramètres implicites — sa signature les exclut
purement et simplement. « L'indépendance en `T` et `k` » énoncée ici n'est donc pas un résultat
arithmétique : c'est un fait de signature, immédiat par déroulement des définitions. -/
theorem constellationRefinementEntry_indep
    (n : ℕ) (x : {ρ : ℂ // IsNontrivialZetaZero ρ} × ℕ) :
    constellationRefinementEntry n x = zeroPrimeStepContribution x.1 n x.2 := rfl

/-! ## 6. T7 — extension en hauteur -/

/-- **T7a** Le domaine croît (au sens large) avec la hauteur, à nombre de colonnes fixé. -/
theorem constellationRefinementDomain_mono_row
    {T T' : ℝ} (h : T ≤ T') (k : ℕ) :
    constellationRefinementDomain T k ⊆ constellationRefinementDomain T' k :=
  Finset.product_subset_product (heightConstellation_mono h) (Finset.Subset.refl _)

/-- **T7b** L'intersection du domaine étendu en hauteur avec le domaine original le restitue
exactement. -/
theorem constellationRefinementDomain_height_restrict
    {T T' : ℝ} (h : T ≤ T') (k : ℕ) :
    constellationRefinementDomain T' k ∩ constellationRefinementDomain T k
      = constellationRefinementDomain T k :=
  Finset.inter_eq_right.mpr (constellationRefinementDomain_mono_row h k)

/-! ## 7. T8 — le carré de commutation exact -/

/-- **T8a** Fait de treillis AU NIVEAU DU DOMAINE (l'ensemble d'index) SEULEMENT : les deux
extensions à un pas hors de `domain T k` — extension de hauteur seule, raffinement seul — se
rejoignent exactement en `domain T k`. Il ne s'agit pas d'une identité arithmétique sur les
entrées de la table et ce fait ne fournit par lui-même aucune borne nouvelle. -/
theorem double_refinement_commutes
    {T T' : ℝ} (h : T ≤ T') (k : ℕ) :
    constellationRefinementDomain T' k ∩ constellationRefinementDomain T (k + 1)
      = constellationRefinementDomain T k := by
  apply Finset.ext
  intro x
  simp only [constellationRefinementDomain, Finset.mem_inter, Finset.mem_product,
    Finset.mem_range]
  constructor
  · rintro ⟨⟨-, hk'⟩, ⟨hρ, -⟩⟩
    exact ⟨hρ, hk'⟩
  · rintro ⟨hρ, hk⟩
    exact ⟨⟨heightConstellation_mono h hρ, hk⟩, ⟨hρ, by omega⟩⟩

/-- **T8b** Fait de treillis AU NIVEAU DU DOMAINE (l'ensemble d'index) SEULEMENT : l'union des
deux extensions à un pas hors de `domain T k` est contenue dans le domaine doublement étendu.
Comme T8a, ceci ne porte aucune identité arithmétique sur les entrées et ne fournit aucune
borne nouvelle. -/
theorem double_refinement_union_le
    {T T' : ℝ} (h : T ≤ T') (k : ℕ) :
    constellationRefinementDomain T' k ∪ constellationRefinementDomain T (k + 1)
      ⊆ constellationRefinementDomain T' (k + 1) := by
  apply Finset.union_subset
  · exact constellationRefinementDomain_mono_col T' (Nat.le_succ k)
  · exact constellationRefinementDomain_mono_row h (k + 1)

/-! ## 8. T9–T10 — projections collectives -/

/-- **T9** Projection collective sur une colonne : la somme sur la constellation de l'entrée
se sépare exactement en la différence des deux sommes collectives de bord. -/
theorem collective_column_projection
    (T : ℝ) (n k : ℕ) :
    (∑ ρ ∈ heightConstellation T, zeroPrimeStepContribution ρ n k)
      = (∑ ρ ∈ heightConstellation T, nontrivialZeroResidueTerm (p (n + k + 1)) ρ)
        - (∑ ρ ∈ heightConstellation T, nontrivialZeroResidueTerm (p (n + k)) ρ) := by
  rw [← Finset.sum_sub_distrib]
  rfl

/-- **T10** Forme "table" : la somme sur tout le domaine étiqueté coïncide avec la somme des
blocs sur la constellation. -/
theorem collective_block_projection
    (T : ℝ) (n k : ℕ) :
    (∑ x ∈ constellationRefinementDomain T k, constellationRefinementEntry n x)
      = ∑ ρ ∈ heightConstellation T, blockZeroContribution ρ n k := by
  unfold constellationRefinementDomain constellationRefinementEntry
  rw [Finset.sum_product]
  exact Finset.sum_congr rfl (fun ρ _ => row_telescoping ρ n k)

/-- **T10** Forme "décomposition par colonnes" : la somme sur tout le domaine étiqueté
coïncide avec la somme, sur chaque colonne, des projections collectives. -/
theorem collective_block_projection_columns
    (T : ℝ) (n k : ℕ) :
    (∑ x ∈ constellationRefinementDomain T k, constellationRefinementEntry n x)
      = ∑ t ∈ Finset.range k, ∑ ρ ∈ heightConstellation T, zeroPrimeStepContribution ρ n t := by
  unfold constellationRefinementDomain constellationRefinementEntry
  rw [Finset.sum_product_right]

/-- **T10b** Lien exact avec la somme complexe canonique déjà compilée : la projection
collective sur la constellation coïncide avec la somme des résidus canoniques sur
`nontrivialZetaZerosByHeightFinset`. -/
theorem heightConstellation_sum_eq_canonical (x T : ℝ) :
    (∑ ρ ∈ heightConstellation T, nontrivialZeroResidueTerm x ρ)
      = ∑ ρ ∈ nontrivialZetaZerosByHeightFinset T,
          -(zetaZeroMultiplicity ρ : ℂ) * Perron.f x ρ :=
  (nontrivial_height_complex_sum_eq_subtype_sum x T).symm

/-! ## 9. Théorèmes adversariaux et de portée -/

/-- La constellation est vide pour toute hauteur non strictement positive. -/
theorem heightConstellation_empty_of_nonpos {T : ℝ} (hT : T ≤ 0) :
    heightConstellation T = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro ρ hρ
  rw [mem_heightConstellation] at hρ
  have : (0:ℝ) ≤ |(ρ : ℂ).im| := abs_nonneg _
  linarith

/-- Le domaine étiqueté à zéro colonne est toujours vide. -/
theorem constellationRefinementDomain_zero (T : ℝ) :
    constellationRefinementDomain T 0 = ∅ := by
  unfold constellationRefinementDomain
  simp

/-- Le domaine étiqueté est vide pour toute hauteur non strictement positive, quel que soit
le nombre de colonnes. -/
theorem constellationRefinementDomain_empty_of_nonpos
    {T : ℝ} (hT : T ≤ 0) (k : ℕ) :
    constellationRefinementDomain T k = ∅ := by
  unfold constellationRefinementDomain
  rw [heightConstellation_empty_of_nonpos hT]
  simp

/-- Un zéro non trivial d'ordonnée imaginaire non nulle appartenant à la constellation admet
son conjugué comme MEMBRE DISTINCT de la même constellation : les deux zéros conjugués
occupent des LIGNES DIFFÉRENTES de la table. -/
theorem conjugate_rows_distinct
    {T : ℝ} (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (hρ : ρ ∈ heightConstellation T)
    (him : (ρ : ℂ).im ≠ 0) :
    ∃ σ ∈ heightConstellation T, σ ≠ ρ ∧ (σ : ℂ) = (starRingEnd ℂ) (ρ : ℂ) := by
  have hconjzero : IsNontrivialZetaZero ((starRingEnd ℂ) (ρ : ℂ)) :=
    (isNontrivialZetaZero_conj_iff (ρ : ℂ)).mpr ρ.property
  refine ⟨⟨(starRingEnd ℂ) (ρ : ℂ), hconjzero⟩, ?_, ?_, rfl⟩
  · rw [mem_heightConstellation] at hρ ⊢
    simpa [Complex.conj_im, abs_neg] using hρ
  · intro heq
    have hval : (starRingEnd ℂ) (ρ : ℂ) = (ρ : ℂ) :=
      congrArg (fun z : {ρ : ℂ // IsNontrivialZetaZero ρ} => (z : ℂ)) heq
    have himeq : -(ρ : ℂ).im = (ρ : ℂ).im := by
      have hcongr := congrArg Complex.im hval
      simpa [Complex.conj_im] using hcongr
    apply him
    linarith

/-- Théorème VRAI mais de portée DÉGÉNÉRÉE : ses hypothèses (mêmes premiers de bord) ne sont
jamais satisfaites par deux lignes `(n₁, k₁) ≠ (n₂, k₂)` distinctes —
`no_distinct_same_boundary_blocks` le montre, conséquence directe de l'injectivité de `p`.
Ce théorème ne démontre donc PAS
l'aveuglement à l'ordre intérieur par comparaison de deux lignes réelles différentes ; le fait
substantiel qu'il encode — un total de ligne est une différence de deux termes de bord — est
DÉFINITIONNEL (`row_telescoping` + `blockZeroContribution`). La table étiquetée reste strictement
plus fine pour une raison indépendante : elle retient chaque entrée individuelle
(`entry_recovers_from_table`), que le total seul ne permet pas de reconstituer. -/
theorem row_total_is_boundary_only
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (n₁ k₁ n₂ k₂ : ℕ)
    (hstart : p n₁ = p n₂) (hend : p (n₁ + k₁) = p (n₂ + k₂)) :
    (∑ t ∈ Finset.range k₁, zeroPrimeStepContribution ρ n₁ t)
      = ∑ t ∈ Finset.range k₂, zeroPrimeStepContribution ρ n₂ t := by
  rw [row_telescoping, row_telescoping]
  exact blockZeroContribution_boundary_only ρ n₁ k₁ n₂ k₂ hstart hend

/-- L'entrée individuelle EST recouvrable à partir de la famille de raffinement complète : la
différence de deux totaux de ligne consécutifs restitue exactement l'entrée. C'est le sens
précis dans lequel la famille retient strictement plus qu'un total de bloc isolé. -/
theorem entry_recovers_from_table
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (n k : ℕ) :
    zeroPrimeStepContribution ρ n k
      = (∑ t ∈ Finset.range (k + 1), zeroPrimeStepContribution ρ n t)
        - (∑ t ∈ Finset.range k, zeroPrimeStepContribution ρ n t) := by
  rw [row_telescoping, row_telescoping, zeroPrimeStepContribution_eq_block_step]

/-! ## 10. Portée dégénérée du négatif de bord -/

/-- **Portée exacte de V7.** L'injectivité de la suite des premiers force deux blocs de mêmes
premiers de bord à être le MÊME bloc : les hypothèses de `blockZeroContribution_boundary_only`
et de `row_total_is_boundary_only` ne peuvent jamais être satisfaites par deux blocs canoniques
distincts. -/
theorem boundary_hyps_force_equal_blocks
    (n₁ k₁ n₂ k₂ : ℕ) (hstart : p n₁ = p n₂) (hend : p (n₁ + k₁) = p (n₂ + k₂)) :
    n₁ = n₂ ∧ k₁ = k₂ := by
  have hinj : Function.Injective p := p_strictMono.injective
  have hn : n₁ = n₂ := hinj hstart
  have hk : n₁ + k₁ = n₂ + k₂ := hinj hend
  exact ⟨hn, by omega⟩

/-- **Théorème de vacuité.** Il n'existe AUCUN couple de blocs premiers canoniques distincts
partageant les deux mêmes premiers de bord. Le « négatif de bord » ne démontre donc pas
l'aveuglement à l'ordre par comparaison de deux blocs réels différents. -/
theorem no_distinct_same_boundary_blocks :
    ¬ ∃ (n₁ k₁ n₂ k₂ : ℕ),
        p n₁ = p n₂ ∧ p (n₁ + k₁) = p (n₂ + k₂) ∧ (n₁, k₁) ≠ (n₂, k₂) := by
  rintro ⟨n₁, k₁, n₂, k₂, hs, he, hne⟩
  obtain ⟨hn, hk⟩ := boundary_hyps_force_equal_blocks n₁ k₁ n₂ k₂ hs he
  exact hne (by rw [hn, hk])

/-! ## 11. La projection collective est conjugate-symétrique -/

/-- Le terme individuel se conjugue exactement sur le zéro conjugué. -/
theorem nontrivialZeroResidueTerm_conj
    {x : ℝ} (hx : 0 < x) (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    (starRingEnd ℂ) (nontrivialZeroResidueTerm x ρ)
      = nontrivialZeroResidueTerm x
          ⟨(starRingEnd ℂ) (ρ : ℂ), (isNontrivialZetaZero_conj_iff (ρ : ℂ)).mpr ρ.property⟩ := by
  unfold nontrivialZeroResidueTerm
  rw [map_mul, map_neg, map_natCast, zetaZeroMultiplicity_conj ρ.property.1,
      perronKernel_conj hx]

/-- **Involution de conjugaison sur la constellation.** Elle préserve l'appartenance à
`heightConstellation T` : seule la valeur absolue de la partie imaginaire compte. -/
private theorem heightConstellation_conj_mem
    {T : ℝ} {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}} (hρ : ρ ∈ heightConstellation T) :
    (⟨(starRingEnd ℂ) (ρ : ℂ), (isNontrivialZetaZero_conj_iff (ρ : ℂ)).mpr ρ.property⟩ :
        {ρ : ℂ // IsNontrivialZetaZero ρ}) ∈ heightConstellation T := by
  rw [mem_heightConstellation] at hρ ⊢
  simpa [Complex.conj_im, abs_neg] using hρ

/-- **La projection collective sur la constellation est invariante par conjugaison globale** :
la somme des termes individuels est fixée par `conj`, donc elle est RÉELLE. -/
theorem collective_projection_conj_invariant {x : ℝ} (hx : 0 < x) (T : ℝ) :
    (starRingEnd ℂ) (∑ ρ ∈ heightConstellation T, nontrivialZeroResidueTerm x ρ)
      = ∑ ρ ∈ heightConstellation T, nontrivialZeroResidueTerm x ρ := by
  rw [map_sum]
  apply Finset.sum_nbij'
    (fun ρ : {ρ : ℂ // IsNontrivialZetaZero ρ} => (⟨(starRingEnd ℂ) (ρ : ℂ),
      (isNontrivialZetaZero_conj_iff (ρ : ℂ)).mpr ρ.property⟩ :
        {ρ : ℂ // IsNontrivialZetaZero ρ}))
    (fun ρ : {ρ : ℂ // IsNontrivialZetaZero ρ} => (⟨(starRingEnd ℂ) (ρ : ℂ),
      (isNontrivialZetaZero_conj_iff (ρ : ℂ)).mpr ρ.property⟩ :
        {ρ : ℂ // IsNontrivialZetaZero ρ}))
  · intro ρ hρ
    exact heightConstellation_conj_mem hρ
  · intro ρ hρ
    exact heightConstellation_conj_mem hρ
  · intro ρ _
    apply Subtype.ext
    simp
  · intro ρ _
    apply Subtype.ext
    simp
  · intro ρ hρ
    exact nontrivialZeroResidueTerm_conj hx ρ

/-- **La projection collective sur la constellation est réelle** : sa partie imaginaire est
nulle. Corollaire immédiat de `collective_projection_conj_invariant` via
`Complex.conj_eq_iff_im`. -/
theorem collective_projection_im_eq_zero {x : ℝ} (hx : 0 < x) (T : ℝ) :
    (∑ ρ ∈ heightConstellation T, nontrivialZeroResidueTerm x ρ).im = 0 :=
  Complex.conj_eq_iff_im.mp (collective_projection_conj_invariant hx T)

end RhGap
