/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Claude Opus 5
-/
import RhGapCriterion.Round26B4ConstellationReflectionInvolution
import RhGapCriterion.ChebyshevThetaAbelBridge

/-!
# Tour 10O — transport étiqueté de la paire réfléchie-conjuguée de même hauteur

Ce module traite EXCLUSIVEMENT la paire

```text
paire A = {ρ, 1 - conj ρ}
```

c'est-à-dire la paire portée par `reflectConjZero`, celle qui possède la différence propre
déjà prouvée par `reflected_offline_rows_have_contribution_defect`. Il ne la remplace jamais
par la paire de conjugaison `{ρ, conj ρ}` utilisée par `offlineZeroOrbitFinset` : cette
dernière n'apparaît nulle part ci-dessous.

## Ce qui est prouvé

* **§1 (collision locale étiquetée).** Un membre hors de la ligne critique produit une
  transition première exacte où deux lignes étiquetées DISTINCTES portent les MÊMES écart,
  transition, bloc de pattern, famille et poids premiers, tout en ayant des entrées
  individuelles DIFFÉRENTES. Ce n'est pas une contradiction : c'est une collision locale
  étiquetée. L'unicité de l'entrée sous la donnée première n'est pas prouvée ici, et aucun
  théorème du dépôt ne la prouve (voir §6).
* **§2 (paire A étiquetée).** La paire est construite comme un objet fini dont les deux
  entrées ne sont jamais fusionnées par définition, avec sa distinction hors ligne, son
  cardinal exact `2`, l'appartenance de ses membres aux zéros non triviaux et leur égalité
  de hauteur.
* **§3 (décomposition exacte en deux membres plus le reste).** La somme totale sur TOUS les
  zéros non triviaux s'écrit exactement `LEFT + RIGHT + REST`, les deux membres restant
  séparés et le reste étant défini EXPLICITEMENT comme la somme sur le complément — jamais
  par soustraction, donc sans jamais contenir la conclusion.
* **§4 (transport séparé).** Une couche générique indexée par une primitive complexe
  arbitraire propage `LEFT`, `RIGHT` et `REST` séparément jusqu'à `psi`, au comptage
  pondéré, au comptage premier et à `theta`, sans fusion prématurée. Les faits
  d'intégrabilité sont établis pour la primitive générique, donc valides pour chacune des
  trois composantes.
* **§5 (consommation de la différence).** Les deux composantes transportées restent
  distinctes jusqu'au dernier niveau complexe. On identifie EXACTEMENT le premier opérateur
  qui peut détruire leur différence.

## Ce qui N'EST PAS prouvé

Aucun énoncé n'utilise l'hypothèse de Riemann, une hypothèse de non-compensation, une
sous-exponentialité, `B4`, ou une propriété équivalente à la ligne critique. Aucun théorème
ci-dessous ne démontre qu'un membre hors de la ligne critique modifie la sortie totale : la
somme totale est inconditionnellement égale à l'histoire première, et ce module ne le
contredit pas.
-/

open Complex Finset ComplexConjugate MeasureTheory

noncomputable section

namespace RhGap

/-! ## §1 — La collision locale étiquetée déjà disponible

Rien n'est reprouvé ici : `reflected_offline_rows_have_contribution_defect` fournit la
différence, `rowContributionDefect_refinementEntry_iff` la transporte à l'entrée de la table
étiquetée, et `crosswalk_labels_row_independent` / `crosswalk_family_row_independent`
fournissent l'égalité des étiquettes premières.
-/

/-- La ligne étiquetée du réfléchi-conjugué au sens de `reflectConjZero` est exactement la
ligne utilisée par `reflected_offline_rows_have_contribution_defect`. Coïncidence
définitionnelle, énoncée pour rendre la composition lisible. -/
theorem reflectConjZero_eq_anonymous
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (hre0 : 0 < (ρ : ℂ).re) (hre1 : (ρ : ℂ).re < 1) :
    reflectConjZero ρ
      = ⟨1 - conj (ρ : ℂ), isNontrivialZetaZero_reflectConj ρ.property hre0 hre1⟩ :=
  Subtype.ext rfl

/-- **§1.a — Différence d'entrées dans la table étiquetée.** Un zéro non trivial hors de la
ligne critique et son réfléchi-conjugué occupent deux lignes DISTINCTES de la table de
raffinement et il existe une colonne première exacte où leurs ENTRÉES individuelles
diffèrent. Composition directe de `reflected_offline_rows_have_contribution_defect`,
`rowContributionDefect_refinementEntry_iff` et `reflectConjZero_ne_self_iff`. -/
theorem offline_member_gives_labelled_table_entry_defect
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (hre0 : 0 < (ρ : ℂ).re) (hre1 : (ρ : ℂ).re < 1) (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    reflectConjZero ρ ≠ ρ ∧
      ∃ n : ℕ,
        RowContributionDefect ρ (reflectConjZero ρ) n 0 ∧
        constellationRefinementEntry n (ρ, 0)
          ≠ constellationRefinementEntry n (reflectConjZero ρ, 0) := by
  refine ⟨reflectConjZero_ne_self_iff.mpr hoff, ?_⟩
  obtain ⟨n, hn⟩ := reflected_offline_rows_have_contribution_defect hre0 hre1 hoff
  have hdef : RowContributionDefect ρ (reflectConjZero ρ) n 0 := by
    rw [reflectConjZero_eq_anonymous hre0 hre1]
    exact hn
  exact ⟨n, hdef, (rowContributionDefect_refinementEntry_iff ρ (reflectConjZero ρ) n 0).mpr hdef⟩

/-- **§1.b — Collision locale étiquetée, forme crosswalk complète.** Deux cases du crosswalk
placées dans la MÊME colonne première, portées par deux lignes ordonnées distinctes qui sont
exactement les deux membres de la paire A, sont des cases DIFFÉRENTES, portent les MÊMES
écart, transition, bloc de pattern et poids premiers, appartiennent à la MÊME famille
canonique, et pourtant leurs entrées individuelles DIFFÈRENT.

Ce théorème ne prouve PAS que la donnée première détermine une entrée unique : il exhibe au
contraire une collision locale étiquetée compatible avec les étiquettes premières. -/
theorem reflected_pair_cells_same_labels_different_entries
    {T : ℝ} {K n : ℕ}
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (a b : ConstellationPrimePatternCrosswalkCell T K)
    (hrow : a.rowIndex ≠ b.rowIndex)
    (hcol : a.column = b.column)
    (ha : crosswalkMember a = ρ)
    (hb : crosswalkMember b = reflectConjZero ρ)
    (hdef : RowContributionDefect ρ (reflectConjZero ρ) n a.column) :
    a ≠ b ∧
      crosswalkPrimeGap n a = crosswalkPrimeGap n b ∧
      crosswalkTransition n a = crosswalkTransition n b ∧
      crosswalkPatternBlock n a = crosswalkPatternBlock n b ∧
      crosswalkGrammarWeight n a = crosswalkGrammarWeight n b ∧
      ((∃! c, c ∈ ({0, 2, 4} : Finset ℕ) ∧ crosswalkPrimeGap n a % 6 = c) ↔
        (∃! c, c ∈ ({0, 2, 4} : Finset ℕ) ∧ crosswalkPrimeGap n b % 6 = c)) ∧
      crosswalkRefinementEntry n a ≠ crosswalkRefinementEntry n b := by
  obtain ⟨hgap, htrans, hblock, hweight⟩ := crosswalk_labels_row_independent (n := n) a b hcol
  refine ⟨crosswalk_distinct_positions_give_distinct_cells hrow, hgap, htrans, hblock, hweight,
    crosswalk_family_row_independent (n := n) a b hcol, ?_⟩
  rw [crosswalk_refinementEntry_eq, crosswalk_refinementEntry_eq, ha, hb, ← hcol]
  exact hdef

/-! ## §2 — La paire A comme objet fini étiqueté

Les deux entrées sont conservées séparément : `reflectedPairLeft` et `reflectedPairRight` ne
sont jamais fusionnées par définition, et `reflectedPairMember` les indexe par `Fin 2` en
conservant l'ordre.
-/

/-- Premier membre étiqueté de la paire A. -/
def reflectedPairLeft (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    {ρ : ℂ // IsNontrivialZetaZero ρ} := ρ

/-- Second membre étiqueté de la paire A : le réfléchi-conjugué de même hauteur. -/
def reflectedPairRight (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    {ρ : ℂ // IsNontrivialZetaZero ρ} := reflectConjZero ρ

/-- **Indexation ordonnée des deux membres.** L'ordre des deux entrées est conservé : `0`
désigne le membre de départ, `1` son réfléchi-conjugué. Aucune somme n'intervient. -/
def reflectedPairMember (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (i : Fin 2) :
    {ρ : ℂ // IsNontrivialZetaZero ρ} :=
  if i = 0 then reflectedPairLeft ρ else reflectedPairRight ρ

@[simp] theorem reflectedPairMember_zero (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    reflectedPairMember ρ 0 = reflectedPairLeft ρ := rfl

@[simp] theorem reflectedPairMember_one (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    reflectedPairMember ρ 1 = reflectedPairRight ρ := rfl

/-- Support fini de la paire A. Il n'est utilisé que comme domaine de sommation ; les deux
membres restent nommés séparément partout ailleurs. -/
def reflectedPairFinset (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    Finset {ρ : ℂ // IsNontrivialZetaZero ρ} :=
  {reflectedPairLeft ρ, reflectedPairRight ρ}

/-- **REFLECTED_PAIR_DISTINCT_OFFLINE.** Les deux membres de la paire A sont distincts
exactement lorsque le membre de départ est hors de la ligne critique. -/
theorem reflectedPair_left_ne_right_iff
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}} :
    reflectedPairLeft ρ ≠ reflectedPairRight ρ ↔ (ρ : ℂ).re ≠ 1 / 2 := by
  unfold reflectedPairLeft reflectedPairRight
  constructor
  · intro h
    exact reflectConjZero_ne_self_iff.mp (fun hc => h hc.symm)
  · intro h hc
    exact (reflectConjZero_ne_self_iff.mpr h) hc.symm

/-- **REFLECTED_PAIR_DISTINCT_OFFLINE** (forme directe). -/
theorem reflectedPair_left_ne_right
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}} (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    reflectedPairLeft ρ ≠ reflectedPairRight ρ :=
  reflectedPair_left_ne_right_iff.mpr hoff

/-- **REFLECTED_PAIR_CARD_EQ_TWO_OFFLINE.** Hors de la ligne critique le support de la paire A
a exactement deux éléments : la paire ne dégénère jamais en un singleton. -/
theorem reflectedPair_card_eq_two
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}} (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    (reflectedPairFinset ρ).card = 2 :=
  Finset.card_pair (reflectedPair_left_ne_right hoff)

/-- **REFLECTED_PAIR_MEMBERS_ARE_NONTRIVIAL_ZEROS.** Les deux membres sont de véritables
zéros non triviaux de zêta. -/
theorem reflectedPair_members_are_nontrivial_zeros
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (i : Fin 2) :
    IsNontrivialZetaZero ((reflectedPairMember ρ i : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ) :=
  (reflectedPairMember ρ i).property

/-- **REFLECTED_PAIR_MEMBERS_HAVE_SAME_HEIGHT.** Les deux membres ont exactement la même
hauteur : c'est le contenu de `reflectConjZero_zeroHeight`. -/
theorem reflectedPair_members_have_same_height
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (i : Fin 2) :
    zeroHeight (reflectedPairMember ρ i) = zeroHeight ρ := by
  fin_cases i
  · rfl
  · exact reflectConjZero_zeroHeight ρ

/-- Conséquence immédiate : les deux membres nommés partagent la hauteur. -/
theorem reflectedPair_right_height_eq_left
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    zeroHeight (reflectedPairRight ρ) = zeroHeight (reflectedPairLeft ρ) :=
  reflectConjZero_zeroHeight ρ

/-- Les deux membres ont aussi la même multiplicité analytique. -/
theorem reflectedPair_members_have_same_multiplicity
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    zetaZeroMultiplicity ((reflectedPairRight ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ)
      = zetaZeroMultiplicity ((reflectedPairLeft ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ) :=
  reflectConjZero_multiplicity ρ

/-- La paire A vit entièrement dans la constellation de son membre de départ : elle ne sort
jamais de la constellation étudiée. -/
theorem reflectedPairFinset_subset_heightConstellation
    {T : ℝ} {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}} (hρ : ρ ∈ heightConstellation T) :
    reflectedPairFinset ρ ⊆ heightConstellation T := by
  intro τ hτ
  rcases Finset.mem_insert.mp hτ with h | h
  · exact h ▸ hρ
  · rw [Finset.mem_singleton] at h
    exact h ▸ reflectConjZero_mem_heightConstellation.mpr hρ

/-- Somme sur le support de la paire A : elle se scinde exactement en les deux membres
nommés, hors de la ligne critique. Aucune fusion n'est introduite par définition. -/
theorem reflectedPairFinset_sum
    {M : Type*} [AddCommMonoid M]
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}} (hoff : (ρ : ℂ).re ≠ 1 / 2)
    (f : {ρ : ℂ // IsNontrivialZetaZero ρ} → M) :
    (∑ τ ∈ reflectedPairFinset ρ, f τ) = f (reflectedPairLeft ρ) + f (reflectedPairRight ρ) :=
  Finset.sum_pair (reflectedPair_left_ne_right hoff)

/-! ## §3 — Décomposition exacte : membre gauche + membre droit + reste

Le reste est défini EXPLICITEMENT comme la somme sur le complément du support de la paire A,
jamais par soustraction : il ne peut donc contenir aucune conclusion. Aucun terme n'est perdu,
la sommabilité absolue déjà prouvée fournissant `Summable.sum_add_tsum_subtype_compl`.
-/

/-- Le reste exact de la paire A : la somme sur le complément de son support. -/
def reflectedPairRest (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (x : ℝ) : ℂ :=
  ∑' τ : {τ : {ρ : ℂ // IsNontrivialZetaZero ρ} // τ ∉ reflectedPairFinset ρ},
    nontrivialZeroResidueTerm x (τ : {ρ : ℂ // IsNontrivialZetaZero ρ})

/-- **Décomposition support/reste, forme brute.** La somme totale sur tous les zéros non
triviaux est exactement la somme sur le support de la paire A plus le reste. -/
theorem tsum_eq_reflectedPairFinset_add_rest
    {x : ℝ} (hx : 1 < x) (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    (∑' τ : {ρ : ℂ // IsNontrivialZetaZero ρ}, nontrivialZeroResidueTerm x τ)
      = (∑ τ ∈ reflectedPairFinset ρ, nontrivialZeroResidueTerm x τ)
        + reflectedPairRest ρ x :=
  ((nontrivial_zero_residue_series_summable hx).sum_add_tsum_subtype_compl
    (reflectedPairFinset ρ)).symm

/-- **`tsum_eq_reflectedPair_left_add_right_add_rest` — la décomposition étiquetée exacte.**
La somme totale sur TOUS les zéros non triviaux est exactement

```text
terme du premier membre de la paire A
+ terme du second membre de la paire A
+ somme sur le complément
```

Les deux membres sont conservés SÉPARÉMENT, le reste est explicite, aucun terme n'est perdu
et aucune hypothèse supplémentaire n'est utilisée en dehors de `1 < x` et de la position hors
ligne (qui sert uniquement à garantir que la paire a bien deux éléments distincts). -/
theorem tsum_eq_reflectedPair_left_add_right_add_rest
    {x : ℝ} (hx : 1 < x)
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}} (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    (∑' τ : {ρ : ℂ // IsNontrivialZetaZero ρ}, nontrivialZeroResidueTerm x τ)
      = nontrivialZeroResidueTerm x (reflectedPairLeft ρ)
        + nontrivialZeroResidueTerm x (reflectedPairRight ρ)
        + reflectedPairRest ρ x := by
  rw [tsum_eq_reflectedPairFinset_add_rest hx ρ,
    reflectedPairFinset_sum hoff (fun τ => nontrivialZeroResidueTerm x τ)]


/-! ## §4 — Transport séparé de `LEFT`, `RIGHT` et `REST`

La chaîne linéaire déjà compilée pour la paire historique `{ρ, conj ρ}` n'utilise jamais
aucune propriété de son support fini : elle ne dépend de la paire QUE par la primitive
complexe `x ↦ x · (somme des termes de résidu sur le support)`. On la généralise donc ici à
une primitive complexe ARBITRAIRE `P : ℝ → ℂ`. Cette généralisation est légitime — elle
n'ajoute aucune hypothèse et ne retire aucune conclusion — et c'est elle qui permet
d'instancier la chaîne SÉPARÉMENT sur `LEFT`, sur `RIGHT` et sur `REST`, sans jamais
substituer la paire historique à la paire A.

La paire historique `{ρ, conj ρ}` n'apparaît nulle part dans cette section.
-/

/-- Niveau `psi` : différence finie canonique de la primitive `P`. -/
def primitivePsiPart (P : ℝ → ℂ) (t : ℝ) : ℂ :=
  P (⌊t⌋₊ + 1) - P ⌊t⌋₊

/-- Niveau comptage pondéré : transport d'Abel canonique de `primitivePsiPart P`. -/
def primitiveWeightedPart (P : ℝ → ℂ) (x : ℝ) : ℝ :=
  (Real.log x)⁻¹ * (primitivePsiPart P x).re
    - ∫ t in (2:ℝ)..x, (-t⁻¹ / Real.log t ^ 2) * (primitivePsiPart P t).re

/-- Niveau comptage premier : inversion de Möbius finie canonique. -/
def primitivePrimeCountPart (P : ℝ → ℂ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 (canonicalPiCutoff x),
    ((ArithmeticFunction.moebius m : ℝ) / m) *
      primitiveWeightedPart P (x ^ (1 / (m : ℝ) : ℝ))

/-- Niveau `theta` : sommation d'Abel canonique de `primitivePrimeCountPart P`. -/
def primitiveThetaPart (P : ℝ → ℂ) (x : ℝ) : ℝ :=
  Real.log x * primitivePrimeCountPart P x
    - ∫ t in (2:ℝ)..x, t⁻¹ * primitivePrimeCountPart P t

/-! ### §4.1 — La couche générique restitue exactement les objets canoniques -/

/-- La couche générique, appliquée à la primitive canonique, EST `psiRecoveredFromZeros`. -/
theorem primitivePsiPart_smoothedZeroPrimitive :
    primitivePsiPart smoothedZeroPrimitive = psiRecoveredFromZeros := rfl

/-- La couche générique, appliquée à la primitive canonique, EST `zerosWeightedCount`. -/
theorem primitiveWeightedPart_smoothedZeroPrimitive :
    primitiveWeightedPart smoothedZeroPrimitive = zerosWeightedCount := rfl

/-- La couche générique, appliquée à la primitive canonique, EST `zerosPrimeCountReal`. -/
theorem primitivePrimeCountPart_smoothedZeroPrimitive :
    primitivePrimeCountPart smoothedZeroPrimitive = zerosPrimeCountReal := rfl

/-- La couche générique, appliquée à la primitive canonique, EST `chebyshevθ` : c'est
exactement le pont d'Abel classique déjà compilé. -/
theorem primitiveThetaPart_smoothedZeroPrimitive {x : ℝ} (hx : 2 ≤ x) :
    primitiveThetaPart smoothedZeroPrimitive x = (chebyshevθ ⌊x⌋₊ : ℝ) :=
  (chebyshevθ_eq_zerosPrimeCountReal_abel_raw hx).symm

/-! ### §4.2 — Faits d'intégrabilité pour une primitive arbitraire -/

/-- Le noyau d'Abel `-t⁻¹/log(t)²` est continu sur `[2,x]`. -/
theorem weightedKernel_continuousOn {x : ℝ} (hx : 2 ≤ x) :
    ContinuousOn (fun t : ℝ => -t⁻¹ / Real.log t ^ 2) (Set.Icc (2 : ℝ) x) :=
  offlineOrbitWeightedKernel_continuousOn hx

/-- **Intégrabilité générique au niveau `psi`.** Pour toute primitive complexe `P` et tout
noyau continu `K`, la fonction `t ↦ K t · Re(primitivePsiPart P t)` est intégrable sur
`[a,b]` : `primitivePsiPart P` est une fonction en escalier de `⌊t⌋₊`, donc
`intervalIntegrable_kernel_mul_floor_comp` s'applique sans aucune hypothèse sur `P`. -/
theorem intervalIntegrable_kernel_mul_primitivePsiPart
    {a b : ℝ} (hab : a ≤ b) (P : ℝ → ℂ) (K : ℝ → ℝ)
    (hK : ContinuousOn K (Set.Icc a b)) :
    IntervalIntegrable (fun t => K t * (primitivePsiPart P t).re) volume a b :=
  intervalIntegrable_kernel_mul_floor_comp hab
    (fun n => (P ((n : ℕ) + 1) - P (n : ℕ)).re) K hK

/-- Cas du noyau d'Abel. -/
theorem intervalIntegrable_weightedKernel_primitivePsiPart
    {x : ℝ} (hx : 2 ≤ x) (P : ℝ → ℂ) :
    IntervalIntegrable
      (fun t => (-t⁻¹ / Real.log t ^ 2) * (primitivePsiPart P t).re) volume 2 x :=
  intervalIntegrable_kernel_mul_primitivePsiPart hx P
    (fun t => -t⁻¹ / Real.log t ^ 2) (weightedKernel_continuousOn hx)

/-- La primitive d'Abel de `primitivePsiPart P` est continue sur `[2,x]`. -/
theorem continuousOn_primitiveWeightedPrimitive
    {x : ℝ} (hx : 2 ≤ x) (P : ℝ → ℂ) :
    ContinuousOn
      (fun y => ∫ s in (2 : ℝ)..y, (-s⁻¹ / Real.log s ^ 2) * (primitivePsiPart P s).re)
      (Set.Icc (2 : ℝ) x) := by
  have hInt := intervalIntegrable_weightedKernel_primitivePsiPart hx P
  have hIntOn : IntegrableOn
      (fun t => (-t⁻¹ / Real.log t ^ 2) * (primitivePsiPart P t).re)
      (Set.uIcc (2 : ℝ) x) volume := by
    rw [Set.uIcc_of_le hx]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hx).mp hInt
  have := intervalIntegral.continuousOn_primitive_interval hIntOn
  rwa [Set.uIcc_of_le hx] at this

/-- **Intégrabilité générique de la version rééchelonnée.** Port exact, pour une primitive
arbitraire, de `intervalIntegrable_inv_mul_offlineOrbitWeightedPart_rpow`. -/
theorem intervalIntegrable_inv_mul_primitiveWeightedPart_rpow
    {x : ℝ} (hx : 2 ≤ x) {m : ℕ} (hm : m ∈ Finset.Icc 1 (canonicalPiCutoff x)) (P : ℝ → ℂ) :
    IntervalIntegrable
      (fun t => t⁻¹ * primitiveWeightedPart P (t ^ (1 / (m : ℝ) : ℝ)))
      volume ((2 : ℝ) ^ m) x := by
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hmcut : m ≤ canonicalPiCutoff x := (Finset.mem_Icc.mp hm).2
  have hx1 : (1 : ℝ) ≤ x := le_trans (by norm_num) hx
  have hpow_le_x : (2 : ℝ) ^ m ≤ x := (mem_canonicalPiCutoff_iff_pow_le hx1 hm1).mp hmcut
  have hφmem : ∀ t ∈ Set.Icc ((2:ℝ)^m) x, t ^ (1 / (m : ℝ) : ℝ) ∈ Set.Icc (2:ℝ) x := by
    intro t ht
    have ht2m : (2:ℝ)^m ≤ t := ht.1
    have ht1 : (1:ℝ) ≤ t := le_trans (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) ht2m
    exact ⟨rpow_one_div_ge_two_of_pow_le hm1 ht2m, rpow_one_div_le_of_le ht1 ht.2 hm1⟩
  have hφcont : ContinuousOn (fun t : ℝ => t ^ (1 / (m : ℝ) : ℝ)) (Set.Icc ((2:ℝ)^m) x) := by
    intro t ht
    have ht0 : (0:ℝ) < t := lt_of_lt_of_le (by positivity) ht.1
    exact (Real.continuousAt_rpow_const t (1/(m:ℝ)) (Or.inl ht0.ne')).continuousWithinAt
  have hK1cont : ContinuousOn
      (fun t : ℝ => t⁻¹ * (Real.log (t ^ (1 / (m : ℝ) : ℝ)))⁻¹) (Set.Icc ((2:ℝ)^m) x) := by
    intro t ht
    have ht0 : (0:ℝ) < t := lt_of_lt_of_le (by positivity) ht.1
    have htne : t ≠ 0 := ht0.ne'
    have hφge2 := (hφmem t ht).1
    have hrpow_pos : (0:ℝ) < t ^ (1 / (m : ℝ) : ℝ) := lt_of_lt_of_le (by norm_num) hφge2
    have hrpow_ne : t ^ (1 / (m : ℝ) : ℝ) ≠ 0 := hrpow_pos.ne'
    have hor : t ≠ 0 ∨ (0:ℝ) ≤ 1 / (m : ℝ) := Or.inl htne
    have hlogne : Real.log (t ^ (1 / (m : ℝ) : ℝ)) ≠ 0 :=
      Real.log_ne_zero_of_pos_of_ne_one (by linarith) (by linarith)
    have : ContinuousAt (fun t : ℝ => t⁻¹ * (Real.log (t ^ (1 / (m : ℝ) : ℝ)))⁻¹) t := by
      fun_prop (disch := assumption)
    exact this.continuousWithinAt
  have hpiece1 : IntervalIntegrable
      (fun t => (t⁻¹ * (Real.log (t ^ (1 / (m : ℝ) : ℝ)))⁻¹)
        * (primitivePsiPart P (t ^ (1 / (m : ℝ) : ℝ))).re)
      volume ((2:ℝ)^m) x := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hpow_le_x]
    have := intervalIntegrable_kernel_mul_floor_continuous_comp hpow_le_x
      (fun n => (P ((n : ℕ) + 1) - P (n : ℕ)).re)
      (fun t => t⁻¹ * (Real.log (t ^ (1 / (m : ℝ) : ℝ)))⁻¹)
      (fun t : ℝ => t ^ (1 / (m : ℝ) : ℝ)) hK1cont hφcont
    rwa [intervalIntegrable_iff_integrableOn_Icc_of_le hpow_le_x] at this
  have hpiece2cont : ContinuousOn
      (fun t : ℝ =>
        t⁻¹ *
          ∫ s in (2:ℝ)..(t ^ (1 / (m : ℝ) : ℝ)),
            (-s⁻¹ / Real.log s ^ 2) * (primitivePsiPart P s).re)
      (Set.Icc ((2:ℝ)^m) x) := by
    have hinvcont : ContinuousOn (fun t : ℝ => t⁻¹) (Set.Icc ((2:ℝ)^m) x) := by
      intro t ht
      have ht0 : (0:ℝ) < t := lt_of_lt_of_le (by positivity) ht.1
      exact (continuousAt_inv₀ ht0.ne').continuousWithinAt
    exact hinvcont.mul
      (ContinuousOn.comp (continuousOn_primitiveWeightedPrimitive hx P) hφcont hφmem)
  have hpiece2 : IntervalIntegrable
      (fun t =>
        t⁻¹ *
          ∫ s in (2:ℝ)..(t ^ (1 / (m : ℝ) : ℝ)),
            (-s⁻¹ / Real.log s ^ 2) * (primitivePsiPart P s).re)
      volume ((2:ℝ)^m) x :=
    hpiece2cont.intervalIntegrable_of_Icc hpow_le_x
  have heq : (fun t => t⁻¹ * primitiveWeightedPart P (t ^ (1 / (m : ℝ) : ℝ)))
      = (fun t => (t⁻¹ * (Real.log (t ^ (1 / (m : ℝ) : ℝ)))⁻¹)
          * (primitivePsiPart P (t ^ (1 / (m : ℝ) : ℝ))).re
        - t⁻¹ *
          ∫ s in (2:ℝ)..(t ^ (1 / (m : ℝ) : ℝ)),
            (-s⁻¹ / Real.log s ^ 2) * (primitivePsiPart P s).re) := by
    funext t
    unfold primitiveWeightedPart
    ring
  rw [heq]
  exact hpiece1.sub hpiece2

/-- Terme de Möbius de la zone active, pour une primitive arbitraire. -/
def activePrimitiveMobiusTerm (P : ℝ → ℂ) (m : ℕ) (t : ℝ) : ℝ :=
  if m ≤ canonicalPiCutoff t then
    ((ArithmeticFunction.moebius m : ℝ) / m) *
      primitiveWeightedPart P (t ^ (1 / (m : ℝ) : ℝ))
  else 0

/-- Port exact, pour une primitive arbitraire, de
`intervalIntegrable_inv_mul_activeOfflineOrbitMobiusTerm`. -/
theorem intervalIntegrable_inv_mul_activePrimitiveMobiusTerm
    {x : ℝ} (hx : 2 ≤ x) {m : ℕ} (hm : m ∈ Finset.Icc 1 (canonicalPiCutoff x)) (P : ℝ → ℂ) :
    IntervalIntegrable (fun t => t⁻¹ * activePrimitiveMobiusTerm P m t) volume 2 x := by
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hmcut : m ≤ canonicalPiCutoff x := (Finset.mem_Icc.mp hm).2
  have hx1 : (1 : ℝ) ≤ x := le_trans (by norm_num) hx
  have hpow_le_x : (2 : ℝ) ^ m ≤ x := (mem_canonicalPiCutoff_iff_pow_le hx1 hm1).mp hmcut
  have h2le2m : (2:ℝ) ≤ (2:ℝ)^m := by
    calc (2:ℝ) = (2:ℝ)^1 := (pow_one 2).symm
      _ ≤ (2:ℝ)^m := pow_le_pow_right₀ (by norm_num) hm1
  have hzero_piece : IntervalIntegrable
      (fun t => t⁻¹ * activePrimitiveMobiusTerm P m t) volume 2 ((2:ℝ)^m) := by
    have hEqOn : Set.EqOn (fun t => t⁻¹ * activePrimitiveMobiusTerm P m t)
        (fun _ => (0:ℝ)) (Set.Ioo (2:ℝ) ((2:ℝ)^m)) := by
      intro t ht
      show t⁻¹ * activePrimitiveMobiusTerm P m t = 0
      unfold activePrimitiveMobiusTerm
      rw [if_neg]
      · ring
      · intro hcontra
        have ht1 : (1:ℝ) ≤ t := le_trans (by norm_num) ht.1.le
        have h2m_le_t := (mem_canonicalPiCutoff_iff_pow_le ht1 hm1).mp hcontra
        linarith [ht.2]
    have huIoo : Set.uIoo (2:ℝ) ((2:ℝ)^m) = Set.Ioo (2:ℝ) ((2:ℝ)^m) := by
      unfold Set.uIoo
      rw [min_eq_left h2le2m, max_eq_right h2le2m]
    have hfg : Set.EqOn (fun _ : ℝ => (0:ℝ))
        (fun t => t⁻¹ * activePrimitiveMobiusTerm P m t) (Set.uIoo (2:ℝ) ((2:ℝ)^m)) := by
      rw [huIoo]; exact hEqOn.symm
    exact (intervalIntegrable_const (c := (0:ℝ))).congr_uIoo hfg
  have hactive_piece : IntervalIntegrable
      (fun t => t⁻¹ * activePrimitiveMobiusTerm P m t) volume ((2:ℝ)^m) x := by
    have hbase := intervalIntegrable_inv_mul_primitiveWeightedPart_rpow hx hm P
    have hEqOn : Set.EqOn
        (fun t => ((ArithmeticFunction.moebius m : ℝ) / m) *
          (t⁻¹ * primitiveWeightedPart P (t ^ (1 / (m:ℝ) : ℝ))))
        (fun t => t⁻¹ * activePrimitiveMobiusTerm P m t)
        (Set.uIcc ((2:ℝ)^m) x) := by
      intro t ht
      rw [Set.uIcc_of_le hpow_le_x] at ht
      have ht1 : (1:ℝ) ≤ t := le_trans (le_trans (by norm_num) h2le2m) ht.1
      have hcond : m ≤ canonicalPiCutoff t :=
        (mem_canonicalPiCutoff_iff_pow_le ht1 hm1).mpr ht.1
      show ((ArithmeticFunction.moebius m : ℝ) / m) *
          (t⁻¹ * primitiveWeightedPart P (t ^ (1 / (m:ℝ) : ℝ)))
        = t⁻¹ * activePrimitiveMobiusTerm P m t
      unfold activePrimitiveMobiusTerm
      rw [if_pos hcond]
      ring
    exact (hbase.const_mul ((ArithmeticFunction.moebius m : ℝ) / m)).congr
      (hEqOn.mono Set.uIoc_subset_uIcc)
  exact hzero_piece.trans hactive_piece

/-- Réécriture à support fixe du comptage premier générique. -/
theorem primitivePrimeCountPart_eq_fixed_cutoff
    {x t : ℝ} (_hx : 2 ≤ x) (ht : t ∈ Set.Icc (2 : ℝ) x) (P : ℝ → ℂ) :
    primitivePrimeCountPart P t
      = ∑ m ∈ Finset.Icc 1 (canonicalPiCutoff x),
          if m ≤ canonicalPiCutoff t then
            ((ArithmeticFunction.moebius m : ℝ) / m) *
              primitiveWeightedPart P (t ^ (1 / (m : ℝ) : ℝ))
          else 0 := by
  have ht1 : (1 : ℝ) ≤ t := le_trans (by norm_num) ht.1
  have hsub : canonicalPiCutoff t ≤ canonicalPiCutoff x := canonicalPiCutoff_mono ht1 ht.2
  have hFinsetEq : Finset.Icc 1 (canonicalPiCutoff t)
      = (Finset.Icc 1 (canonicalPiCutoff x)).filter (fun m => m ≤ canonicalPiCutoff t) := by
    ext m
    rw [Finset.mem_Icc, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hm1, hmt⟩; exact ⟨⟨hm1, le_trans hmt hsub⟩, hmt⟩
    · rintro ⟨⟨hm1, _⟩, hmt⟩; exact ⟨hm1, hmt⟩
  unfold primitivePrimeCountPart
  rw [hFinsetEq, Finset.sum_filter]

/-- **Intégrabilité générique au niveau du comptage premier.** -/
theorem intervalIntegrable_inv_mul_primitivePrimeCountPart
    {x : ℝ} (hx : 2 ≤ x) (P : ℝ → ℂ) :
    IntervalIntegrable (fun t => t⁻¹ * primitivePrimeCountPart P t) volume 2 x := by
  have hEqOn : Set.EqOn (fun t => t⁻¹ * primitivePrimeCountPart P t)
      (fun t => ∑ m ∈ Finset.Icc 1 (canonicalPiCutoff x),
        t⁻¹ * activePrimitiveMobiusTerm P m t)
      (Set.Icc (2:ℝ) x) := by
    intro t ht
    show t⁻¹ * primitivePrimeCountPart P t
      = ∑ m ∈ Finset.Icc 1 (canonicalPiCutoff x), t⁻¹ * activePrimitiveMobiusTerm P m t
    rw [primitivePrimeCountPart_eq_fixed_cutoff hx ht P, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro m _
    unfold activePrimitiveMobiusTerm
    rfl
  have hsum : IntervalIntegrable
      (fun t => ∑ m ∈ Finset.Icc 1 (canonicalPiCutoff x),
        t⁻¹ * activePrimitiveMobiusTerm P m t)
      volume 2 x := by
    have h := IntervalIntegrable.sum (Finset.Icc 1 (canonicalPiCutoff x))
      (f := fun m t => t⁻¹ * activePrimitiveMobiusTerm P m t)
      (fun m hm => intervalIntegrable_inv_mul_activePrimitiveMobiusTerm hx hm P)
    rwa [Finset.sum_fn] at h
  have hsub : Set.uIoc (2:ℝ) x ⊆ Set.Icc (2:ℝ) x := by
    rw [Set.uIoc_of_le hx]; exact Set.Ioc_subset_Icc_self
  exact hsum.congr (hEqOn.symm.mono hsub)

/-! ### §4.3 — Additivité et congruence de la couche générique

Chaque niveau est ADDITIF en la primitive, et ne dépend de la primitive que par ses valeurs
en les points `> 1`. Ce sont les deux seuls faits nécessaires pour transporter trois
composantes nommées séparément.
-/

theorem primitivePsiPart_add (P Q : ℝ → ℂ) (t : ℝ) :
    primitivePsiPart (fun y => P y + Q y) t
      = primitivePsiPart P t + primitivePsiPart Q t := by
  unfold primitivePsiPart
  ring

theorem primitiveWeightedPart_add {x : ℝ} (hx : 2 ≤ x) (P Q : ℝ → ℂ) :
    primitiveWeightedPart (fun y => P y + Q y) x
      = primitiveWeightedPart P x + primitiveWeightedPart Q x := by
  have hP := intervalIntegrable_weightedKernel_primitivePsiPart hx P
  have hQ := intervalIntegrable_weightedKernel_primitivePsiPart hx Q
  have hint :
      (∫ t in (2:ℝ)..x,
          (-t⁻¹ / Real.log t ^ 2) * (primitivePsiPart (fun y => P y + Q y) t).re)
        = (∫ t in (2:ℝ)..x, (-t⁻¹ / Real.log t ^ 2) * (primitivePsiPart P t).re)
          + (∫ t in (2:ℝ)..x, (-t⁻¹ / Real.log t ^ 2) * (primitivePsiPart Q t).re) := by
    rw [← intervalIntegral.integral_add hP hQ]
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    show (-t⁻¹ / Real.log t ^ 2) * (primitivePsiPart (fun y => P y + Q y) t).re
      = (-t⁻¹ / Real.log t ^ 2) * (primitivePsiPart P t).re
        + (-t⁻¹ / Real.log t ^ 2) * (primitivePsiPart Q t).re
    rw [primitivePsiPart_add, Complex.add_re]
    ring
  unfold primitiveWeightedPart
  rw [hint, primitivePsiPart_add, Complex.add_re]
  ring

theorem primitivePrimeCountPart_add {x : ℝ} (hx : 2 ≤ x) (P Q : ℝ → ℂ) :
    primitivePrimeCountPart (fun y => P y + Q y) x
      = primitivePrimeCountPart P x + primitivePrimeCountPart Q x := by
  unfold primitivePrimeCountPart
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  rw [primitiveWeightedPart_add (rpow_one_div_ge_two_of_mem_canonical_cutoff hx hm) P Q]
  ring

theorem primitiveThetaPart_add {x : ℝ} (hx : 2 ≤ x) (P Q : ℝ → ℂ) :
    primitiveThetaPart (fun y => P y + Q y) x
      = primitiveThetaPart P x + primitiveThetaPart Q x := by
  have hP := intervalIntegrable_inv_mul_primitivePrimeCountPart hx P
  have hQ := intervalIntegrable_inv_mul_primitivePrimeCountPart hx Q
  have hint :
      (∫ t in (2:ℝ)..x, t⁻¹ * primitivePrimeCountPart (fun y => P y + Q y) t)
        = (∫ t in (2:ℝ)..x, t⁻¹ * primitivePrimeCountPart P t)
          + (∫ t in (2:ℝ)..x, t⁻¹ * primitivePrimeCountPart Q t) := by
    rw [← intervalIntegral.integral_add hP hQ]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le hx] at ht
    show t⁻¹ * primitivePrimeCountPart (fun y => P y + Q y) t
      = t⁻¹ * primitivePrimeCountPart P t + t⁻¹ * primitivePrimeCountPart Q t
    rw [primitivePrimeCountPart_add ht.1 P Q]
    ring
  unfold primitiveThetaPart
  rw [hint, primitivePrimeCountPart_add hx P Q]
  ring

theorem primitivePsiPart_congr {P Q : ℝ → ℂ}
    (h : ∀ y : ℝ, 1 < y → P y = Q y) {t : ℝ} (ht : 2 ≤ t) :
    primitivePsiPart P t = primitivePsiPart Q t := by
  have hfl : 2 ≤ ⌊t⌋₊ := Nat.le_floor ht
  have h2 : (1 : ℝ) < (⌊t⌋₊ : ℝ) := by
    have : (2:ℝ) ≤ (⌊t⌋₊:ℝ) := by exact_mod_cast hfl
    linarith
  have h1 : (1 : ℝ) < (⌊t⌋₊ : ℝ) + 1 := by linarith
  unfold primitivePsiPart
  rw [h _ h1, h _ h2]

theorem primitiveWeightedPart_congr {P Q : ℝ → ℂ}
    (h : ∀ y : ℝ, 1 < y → P y = Q y) {x : ℝ} (hx : 2 ≤ x) :
    primitiveWeightedPart P x = primitiveWeightedPart Q x := by
  have hint :
      (∫ t in (2:ℝ)..x, (-t⁻¹ / Real.log t ^ 2) * (primitivePsiPart P t).re)
        = ∫ t in (2:ℝ)..x, (-t⁻¹ / Real.log t ^ 2) * (primitivePsiPart Q t).re := by
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le hx] at ht
    show (-t⁻¹ / Real.log t ^ 2) * (primitivePsiPart P t).re
      = (-t⁻¹ / Real.log t ^ 2) * (primitivePsiPart Q t).re
    rw [primitivePsiPart_congr h ht.1]
  unfold primitiveWeightedPart
  rw [hint, primitivePsiPart_congr h hx]

theorem primitivePrimeCountPart_congr {P Q : ℝ → ℂ}
    (h : ∀ y : ℝ, 1 < y → P y = Q y) {x : ℝ} (hx : 2 ≤ x) :
    primitivePrimeCountPart P x = primitivePrimeCountPart Q x := by
  unfold primitivePrimeCountPart
  refine Finset.sum_congr rfl (fun m hm => ?_)
  rw [primitiveWeightedPart_congr h (rpow_one_div_ge_two_of_mem_canonical_cutoff hx hm)]

theorem primitiveThetaPart_congr {P Q : ℝ → ℂ}
    (h : ∀ y : ℝ, 1 < y → P y = Q y) {x : ℝ} (hx : 2 ≤ x) :
    primitiveThetaPart P x = primitiveThetaPart Q x := by
  have hint :
      (∫ t in (2:ℝ)..x, t⁻¹ * primitivePrimeCountPart P t)
        = ∫ t in (2:ℝ)..x, t⁻¹ * primitivePrimeCountPart Q t := by
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le hx] at ht
    show t⁻¹ * primitivePrimeCountPart P t = t⁻¹ * primitivePrimeCountPart Q t
    rw [primitivePrimeCountPart_congr h ht.1]
  unfold primitiveThetaPart
  rw [hint, primitivePrimeCountPart_congr h hx]

/-! ### §4.4 — Les trois primitives nommées de la paire A

`LEFT`, `RIGHT` et `REST` sont trois primitives complexes DISTINCTES et explicitement
nommées. Aucune n'est définie par soustraction d'une autre.
-/

/-- Primitive attachée à UN membre étiqueté : elle ne contient jamais l'autre membre. -/
def reflectedPairMemberPrimitive (τ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (x : ℝ) : ℂ :=
  (x : ℂ) * nontrivialZeroResidueTerm x τ

/-- `LEFT` : la primitive du premier membre de la paire A. -/
def reflectedPairLeftPrimitive (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (x : ℝ) : ℂ :=
  reflectedPairMemberPrimitive (reflectedPairLeft ρ) x

/-- `RIGHT` : la primitive du second membre de la paire A. -/
def reflectedPairRightPrimitive (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (x : ℝ) : ℂ :=
  reflectedPairMemberPrimitive (reflectedPairRight ρ) x

/-- `REST` : la primitive du complément exact, fond spectral inclus. Définie EXPLICITEMENT
comme la somme sur le complément du support de la paire A, jamais par soustraction. -/
def reflectedPairRestPrimitive (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (x : ℝ) : ℂ :=
  (x : ℂ) * (smoothedZeroBackground x + reflectedPairRest ρ x)

/-- **Décomposition exacte de la primitive canonique en trois composantes nommées.** -/
theorem smoothedZeroPrimitive_eq_left_add_right_add_rest
    {x : ℝ} (hx : 1 < x)
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}} (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    smoothedZeroPrimitive x
      = (reflectedPairLeftPrimitive ρ x + reflectedPairRightPrimitive ρ x)
        + reflectedPairRestPrimitive ρ x := by
  have hform : smoothedZeroFormula x
      = smoothedZeroBackground x
        + ∑' τ : {ρ : ℂ // IsNontrivialZetaZero ρ}, nontrivialZeroResidueTerm x τ := rfl
  unfold smoothedZeroPrimitive reflectedPairLeftPrimitive reflectedPairRightPrimitive
    reflectedPairMemberPrimitive reflectedPairRestPrimitive
  rw [hform, tsum_eq_reflectedPair_left_add_right_add_rest hx hoff]
  ring

/-- Forme fonctionnelle de la décomposition, utilisable par les lemmes de congruence. -/
theorem smoothedZeroPrimitive_eq_sum_of_gt_one
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}} (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    ∀ y : ℝ, 1 < y →
      smoothedZeroPrimitive y
        = (fun z => (reflectedPairLeftPrimitive ρ z + reflectedPairRightPrimitive ρ z)
            + reflectedPairRestPrimitive ρ z) y :=
  fun y hy => smoothedZeroPrimitive_eq_left_add_right_add_rest hy hoff

/-! ### §4.5 — Les trois étiquettes propagées séparément à chaque niveau

À chaque niveau les TROIS composantes `LEFT`, `RIGHT`, `REST` restent nommées séparément :
ni `LEFT + RIGHT`, ni la somme totale ne sont substituées à elles.
-/

/-- **`REFLECTED_PAIR_PROPAGATED_TO_PSI`.** -/
theorem psiRecoveredFromZeros_eq_left_add_right_add_rest
    {t : ℝ} (ht : 2 ≤ t)
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}} (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    psiRecoveredFromZeros t
      = primitivePsiPart (reflectedPairLeftPrimitive ρ) t
        + primitivePsiPart (reflectedPairRightPrimitive ρ) t
        + primitivePsiPart (reflectedPairRestPrimitive ρ) t := by
  rw [← primitivePsiPart_smoothedZeroPrimitive,
    primitivePsiPart_congr (smoothedZeroPrimitive_eq_sum_of_gt_one hoff) ht,
    primitivePsiPart_add, primitivePsiPart_add]

/-- **`REFLECTED_PAIR_PROPAGATED_TO_WEIGHTED_COUNT`.** -/
theorem zerosWeightedCount_eq_left_add_right_add_rest
    {x : ℝ} (hx : 2 ≤ x)
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}} (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    zerosWeightedCount x
      = primitiveWeightedPart (reflectedPairLeftPrimitive ρ) x
        + primitiveWeightedPart (reflectedPairRightPrimitive ρ) x
        + primitiveWeightedPart (reflectedPairRestPrimitive ρ) x := by
  rw [← primitiveWeightedPart_smoothedZeroPrimitive,
    primitiveWeightedPart_congr (smoothedZeroPrimitive_eq_sum_of_gt_one hoff) hx,
    primitiveWeightedPart_add hx, primitiveWeightedPart_add hx]

/-- **`REFLECTED_PAIR_PROPAGATED_TO_PRIME_COUNT`.** -/
theorem zerosPrimeCountReal_eq_left_add_right_add_rest
    {x : ℝ} (hx : 2 ≤ x)
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}} (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    zerosPrimeCountReal x
      = primitivePrimeCountPart (reflectedPairLeftPrimitive ρ) x
        + primitivePrimeCountPart (reflectedPairRightPrimitive ρ) x
        + primitivePrimeCountPart (reflectedPairRestPrimitive ρ) x := by
  rw [← primitivePrimeCountPart_smoothedZeroPrimitive,
    primitivePrimeCountPart_congr (smoothedZeroPrimitive_eq_sum_of_gt_one hoff) hx,
    primitivePrimeCountPart_add hx, primitivePrimeCountPart_add hx]

/-- **`REFLECTED_PAIR_PROPAGATED_TO_THETA`.** La fonction `theta` de Tchebychev, objet
arithmétique indexé par les nombres premiers, se décompose exactement en les trois
composantes étiquetées de la paire A. Aucune des trois n'est fusionnée avec une autre. -/
theorem chebyshev_theta_eq_left_add_right_add_rest
    {x : ℝ} (hx : 2 ≤ x)
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}} (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    (chebyshevθ ⌊x⌋₊ : ℝ)
      = primitiveThetaPart (reflectedPairLeftPrimitive ρ) x
        + primitiveThetaPart (reflectedPairRightPrimitive ρ) x
        + primitiveThetaPart (reflectedPairRestPrimitive ρ) x := by
  rw [← primitiveThetaPart_smoothedZeroPrimitive hx,
    primitiveThetaPart_congr (smoothedZeroPrimitive_eq_sum_of_gt_one hoff) hx,
    primitiveThetaPart_add hx, primitiveThetaPart_add hx]

/-- **`REFLECTED_PAIR_PROPAGATED_TO_PRIME_EVALUATIONS`.** Évaluation aux hauteurs premières
canoniques : les trois composantes étiquetées atteignent séparément un objet arithmétique
indexé par les nombres premiers eux-mêmes. C'est le terminus du transport étiqueté. -/
theorem chebyshev_theta_at_prime_eq_left_add_right_add_rest
    (j : ℕ)
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}} (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    (chebyshevθ ⌊(p j : ℝ)⌋₊ : ℝ)
      = primitiveThetaPart (reflectedPairLeftPrimitive ρ) (p j : ℝ)
        + primitiveThetaPart (reflectedPairRightPrimitive ρ) (p j : ℝ)
        + primitiveThetaPart (reflectedPairRestPrimitive ρ) (p j : ℝ) :=
  chebyshev_theta_eq_left_add_right_add_rest
    (by exact_mod_cast two_le_p j) hoff

/-! ## §5 — Consommation de la différence prouvée avant toute réunion

La différence propre de la paire A est consommée ici, AVANT que les trois composantes ne
soient réunies. On établit jusqu'où exactement `LEFT` et `RIGHT` restent prouvablement
distinctes, puis on identifie EXACTEMENT le premier opérateur de la chaîne qui détruit
l'accès à cette distinction.
-/

/-- **§5.a — La différence des deux membres est non bornée au niveau des primitives.**
Transport direct de `reflected_residue_difference_unbounded` : le facteur `x` de la
primitive ne peut que l'amplifier, puisque tout premier canonique est `≥ 2`. -/
theorem reflectedPair_primitive_difference_unbounded
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (hre0 : 0 < (ρ : ℂ).re) (hre1 : (ρ : ℂ).re < 1) (hoff : (ρ : ℂ).re ≠ 1 / 2)
    (M : ℝ) :
    ∃ j : ℕ,
      M < ‖reflectedPairLeftPrimitive ρ (p j : ℝ)
            - reflectedPairRightPrimitive ρ (p j : ℝ)‖ := by
  obtain ⟨j, hj⟩ := reflected_residue_difference_unbounded hre0 hre1 hoff M
  refine ⟨j, ?_⟩
  have hright : reflectedPairRight ρ
      = ⟨1 - conj (ρ : ℂ), isNontrivialZetaZero_reflectConj ρ.property hre0 hre1⟩ :=
    reflectConjZero_eq_anonymous hre0 hre1
  have hval : reflectedPairLeftPrimitive ρ (p j : ℝ) - reflectedPairRightPrimitive ρ (p j : ℝ)
      = ((p j : ℝ) : ℂ) *
        (nontrivialZeroResidueTerm (p j : ℝ) ρ
          - nontrivialZeroResidueTerm (p j : ℝ)
              ⟨1 - conj (ρ : ℂ), isNontrivialZetaZero_reflectConj ρ.property hre0 hre1⟩) := by
    unfold reflectedPairLeftPrimitive reflectedPairRightPrimitive reflectedPairMemberPrimitive
      reflectedPairLeft
    rw [hright]
    ring
  rw [hval, norm_mul]
  have hp2 : (2 : ℝ) ≤ (p j : ℝ) := by exact_mod_cast two_le_p j
  have hnorm : ‖((p j : ℝ) : ℂ)‖ = (p j : ℝ) := by
    rw [Complex.ofReal_natCast, Complex.norm_natCast]
  rw [hnorm]
  nlinarith [norm_nonneg (nontrivialZeroResidueTerm (p j : ℝ) ρ
    - nontrivialZeroResidueTerm (p j : ℝ)
        ⟨1 - conj (ρ : ℂ), isNontrivialZetaZero_reflectConj ρ.property hre0 hre1⟩)]

/-- **§5.b — `LEFT ≠ RIGHT` au niveau `psi`, DERNIER niveau complexe étiqueté.** Il existe un
entier `n ≥ 2` où les deux composantes transportées de la paire A diffèrent encore. La preuve
consomme la différence propre déjà acquise : si les deux niveaux `psi` coïncidaient partout,
la différence des primitives serait CONSTANTE par télescopage, ce que contredit sa
non-bornitude le long des premiers canoniques. -/
theorem reflectedPair_psi_separated
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (hre0 : 0 < (ρ : ℂ).re) (hre1 : (ρ : ℂ).re < 1) (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    ∃ n : ℕ, 2 ≤ n ∧
      primitivePsiPart (reflectedPairLeftPrimitive ρ) (n : ℝ)
        ≠ primitivePsiPart (reflectedPairRightPrimitive ρ) (n : ℝ) := by
  by_contra hcon
  push_neg at hcon
  set D : ℝ → ℂ :=
    fun x => reflectedPairLeftPrimitive ρ x - reflectedPairRightPrimitive ρ x with hD
  have hstep : ∀ n : ℕ, 2 ≤ n → D ((n : ℝ) + 1) = D (n : ℝ) := by
    intro n hn
    have h := hcon n hn
    unfold primitivePsiPart at h
    rw [Nat.floor_natCast] at h
    have : reflectedPairLeftPrimitive ρ ((n : ℝ) + 1)
        - reflectedPairLeftPrimitive ρ (n : ℝ)
      = reflectedPairRightPrimitive ρ ((n : ℝ) + 1)
        - reflectedPairRightPrimitive ρ (n : ℝ) := h
    rw [hD]
    simp only
    linear_combination this
  have hconst : ∀ n : ℕ, 2 ≤ n → D (n : ℝ) = D ((2 : ℕ) : ℝ) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      rw [hcast, hstep n hn, ih]
  obtain ⟨j, hj⟩ := reflectedPair_primitive_difference_unbounded hre0 hre1 hoff
    ‖D ((2 : ℕ) : ℝ)‖
  have hpj : 2 ≤ p j := two_le_p j
  have : D ((p j : ℕ) : ℝ) = D ((2 : ℕ) : ℝ) := hconst (p j) hpj
  rw [hD] at this
  simp only at this hj
  rw [this] at hj
  exact lt_irrefl _ hj

/-! ### §5.c — Le premier opérateur qui détruit l'accès à la différence

Le niveau `psi` est le DERNIER niveau où `LEFT ≠ RIGHT` est prouvé. L'opérateur suivant de la
chaîne canonique est `Complex.re`, appliqué à l'intérieur de `primitiveWeightedPart`. Cet
opérateur n'est pas injectif : la séparation complexe déjà acquise ne se transporte donc pas
automatiquement au-delà de lui.

Aucune des deux propositions ci-dessous n'est prouvée, et aucune n'est utilisée comme
hypothèse dans un théorème de ce module.
-/

/-- `Complex.re` — le premier opérateur non injectif de la chaîne après le niveau `psi`. -/
theorem complex_re_not_injective : ¬ Function.Injective Complex.re := by
  intro h
  have : (Complex.I : ℂ) = 0 := h (by simp)
  simpa using congrArg Complex.im this

/-- **Obligation exacte restante, niveau `psi` réel.** La séparation des parties réelles des
deux composantes transportées. NON PROUVÉE : sa preuve demanderait un contrôle de la phase
des deux modes le long des points d'évaluation, qui n'existe nulle part dans ce dépôt. Elle
n'est utilisée comme hypothèse dans AUCUN théorème. -/
def ReflectedPairRealPsiSeparation (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : Prop :=
  ∃ n : ℕ, 2 ≤ n ∧
    (primitivePsiPart (reflectedPairLeftPrimitive ρ) (n : ℝ)).re
      ≠ (primitivePsiPart (reflectedPairRightPrimitive ρ) (n : ℝ)).re

/-- **Obligation exacte restante, niveau du comptage pondéré.** NON PROUVÉE, non utilisée. -/
def ReflectedPairWeightedSeparation (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : Prop :=
  ∃ x : ℝ, 2 ≤ x ∧
    primitiveWeightedPart (reflectedPairLeftPrimitive ρ) x
      ≠ primitiveWeightedPart (reflectedPairRightPrimitive ρ) x

/-- **Portée exacte de §5.b.** La séparation complexe prouvée n'entraîne PAS, par elle-même,
la séparation réelle : c'est exactement le contenu de la non-injectivité de `Complex.re`. Ce
théorème borne honnêtement ce que §5.b établit. -/
theorem complex_separation_does_not_give_real_separation :
    ∃ z w : ℂ, z ≠ w ∧ z.re = w.re :=
  ⟨Complex.I, 0, by simpa using Complex.I_ne_zero, by simp⟩

/-! ## §6 — Audit d'unicité du côté premier

Recherche effectuée dans tout le dépôt : aucun théorème n'établit que la donnée première
complète détermine une entrée étiquetée unique. Les seuls résultats de détermination partant
du côté premier sont `primes_determine_zeta_meromorphic_continuation` et
`primes_determine_nontrivial_zero_multiset` : ils déterminent l'ENSEMBLE des zéros non
triviaux et leurs multiplicités, jamais une entrée étiquetée individuelle, et ils sont
explicitement compatibles avec la présence d'un membre hors de la ligne critique. Les seuls
énoncés `∃!` du dépôt portent sur des ÉTIQUETTES de colonne (famille de l'écart modulo `6`,
relation de transition), jamais sur une entrée.

La signature manquante est donc énoncée ci-dessous comme PROPOSITION NOMMÉE, sans preuve et
sans être supposée nulle part.
-/

/-- **`FIRST_MISSING_LEAN_SIGNATURE`.** L'unicité première : deux membres de la constellation
portant, sur une même transition première, les mêmes étiquettes premières canoniques —
écart, transition, bloc de pattern, famille et poids — porteraient nécessairement la même
entrée individuelle.

Cette proposition est FAUSSE ou VRAIE, on l'ignore. Elle n'est ni prouvée, ni supposée, ni
utilisée dans ce module. Si elle était prouvée indépendamment, elle entrerait immédiatement
en collision avec `reflected_pair_cells_same_labels_different_entries`. -/
def PrimeSideLabelledEntryUniqueness : Prop :=
  ∀ (T : ℝ) (K n : ℕ) (a b : ConstellationPrimePatternCrosswalkCell T K),
    crosswalkPrimeGap n a = crosswalkPrimeGap n b →
    crosswalkTransition n a = crosswalkTransition n b →
    crosswalkPatternBlock n a = crosswalkPatternBlock n b →
    crosswalkGrammarWeight n a = crosswalkGrammarWeight n b →
    crosswalkRefinementEntry n a = crosswalkRefinementEntry n b

/-- **Collision conditionnelle exacte.** SI l'unicité première ci-dessus était prouvée
indépendamment, ALORS aucun zéro non trivial ne pourrait se trouver hors de la ligne
critique tout en ayant deux lignes crosswalk distinctes dans une même colonne.

Ce théorème n'affirme RIEN sur la ligne critique : son hypothèse `PrimeSideLabelledEntryUniqueness`
n'est prouvée nulle part. Il est énoncé uniquement pour rendre exacte la valeur stratégique de
la signature manquante. -/
theorem offline_member_contradicts_prime_side_uniqueness
    (huniq : PrimeSideLabelledEntryUniqueness)
    {T : ℝ} {K n : ℕ}
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (a b : ConstellationPrimePatternCrosswalkCell T K)
    (hrow : a.rowIndex ≠ b.rowIndex)
    (hcol : a.column = b.column)
    (ha : crosswalkMember a = ρ)
    (hb : crosswalkMember b = reflectConjZero ρ)
    (hdef : RowContributionDefect ρ (reflectConjZero ρ) n a.column) :
    False := by
  obtain ⟨-, hgap, htrans, hblock, hweight, -, hentry⟩ :=
    reflected_pair_cells_same_labels_different_entries a b hrow hcol ha hb hdef
  exact hentry (huniq T K n a b hgap htrans hblock hweight)

/-- **`NON_RESTAURATION` — seconde signature manquante.** Le reste exact ne peut pas restaurer
la sortie totale après la différence de la paire A. NON PROUVÉE, non supposée. Énoncée pour
mémoire : la décomposition `LEFT + RIGHT + REST` compilée en §4 est inconditionnellement
compatible avec l'égalité totale, donc elle ne la contredit jamais par elle-même. -/
def ReflectedPairRestNonRestoration (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : Prop :=
  ∃ x : ℝ, 2 ≤ x ∧
    primitiveThetaPart (reflectedPairRestPrimitive ρ) x
      ≠ (chebyshevθ ⌊x⌋₊ : ℝ)
        - primitiveThetaPart (reflectedPairLeftPrimitive ρ) x
        - primitiveThetaPart (reflectedPairRightPrimitive ρ) x

/-- **Portée exacte, et refus explicite d'un faux verrou.** La seconde signature manquante
telle qu'écrite est RÉFUTÉE par la décomposition compilée : le reste restaure toujours
exactement la sortie totale. Ce théorème est enregistré précisément pour empêcher qu'une
future mission ne prenne `ReflectedPairRestNonRestoration` pour une route ouverte. -/
theorem not_reflectedPairRestNonRestoration
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}} (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    ¬ ReflectedPairRestNonRestoration ρ := by
  rintro ⟨x, hx, hne⟩
  exact hne (by rw [chebyshev_theta_eq_left_add_right_add_rest hx hoff]; ring)

/-! ## §7 — Point de départ compilé de la prochaine hypothèse

Le reste de la paire A n'est pas libre. Le support de la paire A est stable par l'involution
`reflectConjZero`, qui échange exactement ses deux membres ; par conséquent son COMPLÉMENT est
lui aussi stable, et l'involution y agit sans échanger `LEFT` et `RIGHT`, puisqu'aucun des deux
ne s'y trouve.

C'est une dissymétrie exacte entre les trois composantes : l'involution ÉCHANGE `LEFT` et
`RIGHT`, et STABILISE `REST`. Ce fait n'est pas une hypothèse de non-compensation. Il est
compilé ici pour que la mission suivante parte d'un théorème et non d'une question.
-/

/-- L'involution échange exactement les deux membres de la paire A. -/
theorem reflectConjZero_swaps_reflectedPair
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    reflectConjZero (reflectedPairLeft ρ) = reflectedPairRight ρ ∧
      reflectConjZero (reflectedPairRight ρ) = reflectedPairLeft ρ :=
  ⟨rfl, reflectConjZero_involutive ρ⟩

/-- Le support de la paire A est stable par l'involution. -/
theorem reflectedPairFinset_stable_under_reflectConjZero
    {ρ τ : {ρ : ℂ // IsNontrivialZetaZero ρ}} (hτ : τ ∈ reflectedPairFinset ρ) :
    reflectConjZero τ ∈ reflectedPairFinset ρ := by
  unfold reflectedPairFinset at hτ ⊢
  rcases Finset.mem_insert.mp hτ with h | h
  · subst h
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  · rw [Finset.mem_singleton] at h
    subst h
    rw [show reflectConjZero (reflectedPairRight ρ) = reflectedPairLeft ρ from
      reflectConjZero_involutive ρ]
    exact Finset.mem_insert_self _ _

/-- **Le complément du support de la paire A est lui aussi stable par l'involution.** C'est
la contrainte structurelle exacte qui pèse sur `REST` et que ni `LEFT` ni `RIGHT` ne
partagent. -/
theorem reflectedPairRest_domain_stable_under_reflectConjZero
    {ρ τ : {ρ : ℂ // IsNontrivialZetaZero ρ}} (hτ : τ ∉ reflectedPairFinset ρ) :
    reflectConjZero τ ∉ reflectedPairFinset ρ := by
  intro hmem
  apply hτ
  have := reflectedPairFinset_stable_under_reflectConjZero hmem
  rwa [reflectConjZero_involutive τ] at this

/-- **Obligation exacte de la prochaine hypothèse.** La stabilité ci-dessus contraint-elle la
contribution du reste au point d'être incompatible avec la différence déjà prouvée entre
`LEFT` et `RIGHT` ? NON PROUVÉE, non supposée. -/
def ReflectedPairRestSymmetryConstraint (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : Prop :=
  ∀ x : ℝ, 1 < x →
    reflectedPairRest ρ x
      = ∑' τ : {τ : {ρ : ℂ // IsNontrivialZetaZero ρ} // τ ∉ reflectedPairFinset ρ},
          nontrivialZeroResidueTerm x
            (reflectConjZero (τ : {ρ : ℂ // IsNontrivialZetaZero ρ}))

end RhGap

/-!
## Audit d'axiomes
-/

#print axioms RhGap.offline_member_gives_labelled_table_entry_defect
#print axioms RhGap.reflected_pair_cells_same_labels_different_entries
#print axioms RhGap.reflectedPair_left_ne_right_iff
#print axioms RhGap.reflectedPair_card_eq_two
#print axioms RhGap.reflectedPair_members_are_nontrivial_zeros
#print axioms RhGap.reflectedPair_members_have_same_height
#print axioms RhGap.reflectedPair_members_have_same_multiplicity
#print axioms RhGap.reflectedPairFinset_subset_heightConstellation
#print axioms RhGap.tsum_eq_reflectedPairFinset_add_rest
#print axioms RhGap.tsum_eq_reflectedPair_left_add_right_add_rest
#print axioms RhGap.primitivePsiPart_smoothedZeroPrimitive
#print axioms RhGap.primitiveWeightedPart_smoothedZeroPrimitive
#print axioms RhGap.primitivePrimeCountPart_smoothedZeroPrimitive
#print axioms RhGap.primitiveThetaPart_smoothedZeroPrimitive
#print axioms RhGap.intervalIntegrable_kernel_mul_primitivePsiPart
#print axioms RhGap.continuousOn_primitiveWeightedPrimitive
#print axioms RhGap.intervalIntegrable_inv_mul_primitiveWeightedPart_rpow
#print axioms RhGap.intervalIntegrable_inv_mul_activePrimitiveMobiusTerm
#print axioms RhGap.intervalIntegrable_inv_mul_primitivePrimeCountPart
#print axioms RhGap.primitivePsiPart_add
#print axioms RhGap.primitiveWeightedPart_add
#print axioms RhGap.primitivePrimeCountPart_add
#print axioms RhGap.primitiveThetaPart_add
#print axioms RhGap.primitivePsiPart_congr
#print axioms RhGap.primitiveWeightedPart_congr
#print axioms RhGap.primitivePrimeCountPart_congr
#print axioms RhGap.primitiveThetaPart_congr
#print axioms RhGap.smoothedZeroPrimitive_eq_left_add_right_add_rest
#print axioms RhGap.psiRecoveredFromZeros_eq_left_add_right_add_rest
#print axioms RhGap.zerosWeightedCount_eq_left_add_right_add_rest
#print axioms RhGap.zerosPrimeCountReal_eq_left_add_right_add_rest
#print axioms RhGap.chebyshev_theta_eq_left_add_right_add_rest
#print axioms RhGap.chebyshev_theta_at_prime_eq_left_add_right_add_rest
#print axioms RhGap.reflectedPair_primitive_difference_unbounded
#print axioms RhGap.reflectedPair_psi_separated
#print axioms RhGap.complex_re_not_injective
#print axioms RhGap.complex_separation_does_not_give_real_separation
#print axioms RhGap.offline_member_contradicts_prime_side_uniqueness
#print axioms RhGap.not_reflectedPairRestNonRestoration
#print axioms RhGap.reflectConjZero_swaps_reflectedPair
#print axioms RhGap.reflectedPairFinset_stable_under_reflectConjZero
#print axioms RhGap.reflectedPairRest_domain_stable_under_reflectConjZero
