/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Anthropic
-/
import RhGapCriterion.PrimeDeterminesZetaAndZeros
import RhGapCriterion.Round26B4ConstellationReflectionInvolution
import RhGapCriterion.ZeroPrimeCompleteGrammarBridge

/-!
# Tour 10T — la grammaire complète des zéros déterminée par l'histoire des nombres premiers

Ce module construit l'AUTRE moitié du dispositif. Le Tour 10S avait établi la
direction

```text
histoire complète des zéros non triviaux → histoire complète des nombres premiers
```

sous la forme `zero_completeGrammarBlock_eq_prime_completeGrammarBlock`. Ce module
établit la direction inverse

```text
histoire complète des nombres premiers → grammaire complète des zéros non triviaux
```

Le point de départ est `primes_determine_nontrivial_zero_multiset` : toute
continuation `F` déterminée par le produit d'Euler des nombres premiers a
EXACTEMENT le même ensemble de zéros non triviaux que `riemannZeta`, avec les mêmes
multiplicités. Ce module transforme cette détermination extensionnelle en une
égalité d'objets grammaticaux complets.

## Architecture

Une seule définition générique, paramétrée par une `ZeroSource` (un prédicat
d'appartenance sur `ℂ` et une fonction de multiplicité sur `ℂ`), puis deux
spécialisations : la source canonique `canonicalZetaZeroSource` et la source
déterminée par les premiers `primeDeterminedZeroSource F`. Aucun objet existant
n'est modifié ; aucune signature existante ne change.

Le levier est que les deux sources sont ÉGALES comme objets
(`primeDeterminedZeroSource_eq_canonical`), donc toute fonction de la source
transporte par `congrArg`. C'est exactement le schéma déjà utilisé au Tour 10S
(`zero_reconstructed_any_count_position_gap_object_eq`), transposé au côté zéros.

## Choix des types : aucun sous-type sur le côté générique

Tous les objets génériques vivent sur `ℂ`, `Finset ℂ` et `List ℂ`, jamais sur le
sous-type `{ρ : ℂ // IsNontrivialZetaZero ρ}`. Le prédicat n'est donc jamais un
INDICE DE TYPE, seulement un ARGUMENT, ce qui rend le transport une simple
réécriture de terme, sans `cast`, sans `HEq` et sans motif dépendant. Les objets
canoniques du dépôt (`heightConstellation`, `positiveRepresentatives`,
`orderedPositiveRepresentatives`) restent inchangés et sont reliés à la définition
générique par les théorèmes de spécialisation de la §5.

## Portée exacte : ce module ne prouve pas RH

Rien ici ne prouve, ne suppose, ni n'utilise la position de la partie réelle d'un
zéro sur la droite critique. Le théorème central est un théorème de
DÉTERMINATION : la donnée des nombres premiers fixe la grammaire complète des
zéros. Il est universel en `T`, `n`, `k` et ne reçoit aucune hypothèse au-delà de
`IsPrimeDeterminedZetaContinuation F`. `rh_claimed = false`.
-/

open Complex Finset

noncomputable section

namespace RhGap

/-! ## §1 — La source de zéros

Une `ZeroSource` réunit les deux seules données dont dépend toute la grammaire des
zéros : QUELS nombres complexes sont des zéros, et AVEC QUELLE multiplicité. -/

/-- La source de zéros : le prédicat d'appartenance et la fonction de multiplicité,
tous deux sur `ℂ`. Aucun sous-type n'apparaît, de sorte que le prédicat reste un
argument et jamais un indice de type. -/
structure ZeroSource where
  /-- Prédicat : `ρ` est un zéro de cette source. -/
  member : ℂ → Prop
  /-- Multiplicité de `ρ`, normalisée à `0` hors du prédicat. -/
  mult : ℂ → ℕ

/-- Multiplicité canonique normalisée : la multiplicité analytique de `riemannZeta`
sur les zéros non triviaux, et `0` partout ailleurs. La normalisation est ce qui
permet une égalité de FONCTIONS sur `ℂ` tout entier, alors que
`analyticOrderNatAt F` et `zetaZeroMultiplicity` ne coïncident QUE sur les zéros
non triviaux. -/
def canonicalZeroMultiplicity (ρ : ℂ) : ℕ :=
  open Classical in
  if IsNontrivialZetaZero ρ then zetaZeroMultiplicity ρ else 0

/-- Multiplicité normalisée du côté déterminé par les premiers : l'ordre analytique
de `F` sur les zéros non triviaux de `F`, et `0` partout ailleurs. -/
def primeDeterminedZeroMultiplicity (F : ℂ → ℂ) (ρ : ℂ) : ℕ :=
  open Classical in
  if IsNontrivialZeroOf F ρ then analyticOrderNatAt F ρ else 0

/-- La source canonique : les zéros non triviaux de `riemannZeta` avec leur
multiplicité analytique. -/
def canonicalZetaZeroSource : ZeroSource where
  member := IsNontrivialZetaZero
  mult := canonicalZeroMultiplicity

/-- La source déterminée par l'histoire des nombres premiers : les zéros non
triviaux d'une continuation `F` fixée par le produit d'Euler des premiers, avec
leur ordre analytique. Sa définition ne mentionne ni `IsNontrivialZetaZero`, ni
`zetaZeroMultiplicity`, ni `riemannZeta` : elle est écrite uniquement avec
`IsNontrivialZeroOf F` et `analyticOrderNatAt F`. -/
def primeDeterminedZeroSource (F : ℂ → ℂ) : ZeroSource where
  member := IsNontrivialZeroOf F
  mult := primeDeterminedZeroMultiplicity F

/-! ## §2 — Les deux égalités de transport

Ces deux égalités sont les seules choses à prouver. Tout le reste du module en
descend par `congrArg`. -/

/-- **Égalité des prédicats d'appartenance.** Le prédicat « être un zéro non
trivial de `F` » et le prédicat « être un zéro non trivial de `riemannZeta` » sont
la MÊME fonction `ℂ → Prop`. Obtenu par `funext`/`propext` depuis la première
composante de `primes_determine_nontrivial_zero_multiset`, elle-même conséquence de
la continuation méromorphe déterminée par le produit d'Euler. -/
theorem primeDeterminedZeroMember_eq
    (F : ℂ → ℂ) (hF : IsPrimeDeterminedZetaContinuation F) :
    IsNontrivialZeroOf F = IsNontrivialZetaZero :=
  funext fun ρ => propext ((primes_determine_nontrivial_zero_multiset F hF).1 ρ)

/-- **Égalité des multiplicités normalisées.** Les deux fonctions de multiplicité
coïncident sur `ℂ` TOUT ENTIER, et pas seulement sur les zéros : sur un zéro par la
seconde composante de `primes_determine_nontrivial_zero_multiset`, hors des zéros
parce que les deux normalisations valent `0` — et elles valent `0` aux mêmes points
exactement, par l'égalité des prédicats. -/
theorem primeDeterminedZeroMultiplicity_eq
    (F : ℂ → ℂ) (hF : IsPrimeDeterminedZetaContinuation F) :
    primeDeterminedZeroMultiplicity F = canonicalZeroMultiplicity := by
  classical
  have hpred := primes_determine_nontrivial_zero_multiset F hF
  funext ρ
  unfold primeDeterminedZeroMultiplicity canonicalZeroMultiplicity
  by_cases hρ : IsNontrivialZetaZero ρ
  · rw [if_pos ((hpred.1 ρ).mpr hρ), if_pos hρ]
    exact hpred.2 ρ hρ
  · rw [if_neg (fun h => hρ ((hpred.1 ρ).mp h)), if_neg hρ]

/-- **Les deux sources sont le MÊME objet.** C'est la forme compacte des deux
égalités précédentes : l'histoire des nombres premiers ne détermine pas seulement
l'ensemble des zéros et leurs multiplicités séparément, elle détermine la source
elle-même comme un unique objet. -/
theorem primeDeterminedZeroSource_eq_canonical
    (F : ℂ → ℂ) (hF : IsPrimeDeterminedZetaContinuation F) :
    primeDeterminedZeroSource F = canonicalZetaZeroSource := by
  unfold primeDeterminedZeroSource canonicalZetaZeroSource
  rw [primeDeterminedZeroMember_eq F hF, primeDeterminedZeroMultiplicity_eq F hF]

/-! ## §3 — Le théorème de transport universel

Analogue exact, du côté zéros, de `zero_reconstructed_any_count_position_gap_object_eq`
du Tour 10S. -/

/-- **Transport universel (vérifié machine).** Pour TOUT constructeur déterministe
`G` d'un objet quelconque à partir d'une source de zéros, l'objet construit depuis
la source déterminée par les premiers EST l'objet construit depuis la source
canonique. Ce théorème n'est pas un `rfl` : il transporte le long de l'égalité de
sources, elle-même obtenue depuis la détermination par le produit d'Euler. -/
theorem prime_determined_any_zero_source_object_eq
    (F : ℂ → ℂ) (hF : IsPrimeDeterminedZetaContinuation F)
    {α : Sort*} (G : ZeroSource → α) :
    G (primeDeterminedZeroSource F) = G canonicalZetaZeroSource :=
  congrArg G (primeDeterminedZeroSource_eq_canonical F hF)

/-! ## §4 — La constellation générique bornée et ordonnée

Tous les objets sont des fonctions de la source. Aucun n'utilise
`IsNontrivialZetaZero`, `heightConstellation`, `positiveRepresentatives` ni
`orderedPositiveRepresentatives` dans son corps. -/

/-- Ensemble des zéros de la source de hauteur bornée par `T`. -/
def zeroHeightSet (S : ZeroSource) (T : ℝ) : Set ℂ :=
  {ρ | S.member ρ ∧ |ρ.im| < T}

/-- Constellation bornée générique. La définition est TOTALE : lorsque l'ensemble
des zéros de hauteur bornée n'est pas fini, elle vaut `∅`. La finitude n'est donc
jamais une hypothèse du théorème central ; elle est établie séparément, pour la
source canonique, en §5. -/
def zeroHeightFinset (S : ZeroSource) (T : ℝ) : Finset ℂ :=
  open Classical in
  if h : (zeroHeightSet S T).Finite then h.toFinset else ∅

/-- Représentants de hauteur strictement positive de la constellation générique. -/
def zeroPositiveMembers (S : ZeroSource) (T : ℝ) : Finset ℂ :=
  open Classical in
  (zeroHeightFinset S T).filter (fun ρ => 0 < ρ.im)

/-- Clé d'ordre canonique au niveau de `ℂ` : hauteur (`im`) d'abord, partie réelle
(`re`) en départage. C'est la MÊME clé que `zeroOrderKey` du Tour 26-B4, écrite sur
`ℂ` au lieu du sous-type ; le départage rend l'ordre total SANS jamais supposer
`Re ρ = 1/2`. -/
def complexZeroOrderKey (ρ : ℂ) : Lex (ℝ × ℝ) := toLex (ρ.im, ρ.re)

/-- `complexZeroOrderKey` est injective : la clé détermine entièrement le nombre
complexe. -/
theorem complexZeroOrderKey_injective : Function.Injective complexZeroOrderKey := by
  intro ρ σ hkey
  have hpair : (ρ.im, ρ.re) = (σ.im, σ.re) := toLex_inj.mp hkey
  exact Complex.ext (congrArg Prod.snd hpair) (congrArg Prod.fst hpair)

/-- Ordre canonique dérivé sur `ℂ`, restreint en pratique aux zéros. -/
def ComplexZeroLe (ρ σ : ℂ) : Prop := complexZeroOrderKey ρ ≤ complexZeroOrderKey σ

instance : DecidableRel ComplexZeroLe :=
  fun ρ σ => inferInstanceAs (Decidable (complexZeroOrderKey ρ ≤ complexZeroOrderKey σ))

instance : IsTrans ℂ ComplexZeroLe := ⟨fun _ _ _ hab hbc => le_trans hab hbc⟩

instance : Std.Antisymm ComplexZeroLe :=
  ⟨fun _ _ hab hba => complexZeroOrderKey_injective (le_antisymm hab hba)⟩

instance : Std.Total ComplexZeroLe :=
  ⟨fun ρ σ => le_total (complexZeroOrderKey ρ) (complexZeroOrderKey σ)⟩

/-- Antisymétrie explicite de l'ordre générique, sous la forme consommée par
`List.Perm.eq_of_pairwise`. -/
theorem complexZeroLe_antisymm {ρ σ : ℂ} (hab : ComplexZeroLe ρ σ) (hba : ComplexZeroLe σ ρ) :
    ρ = σ :=
  complexZeroOrderKey_injective (le_antisymm hab hba)

/-- Vue ordonnée générique : les représentants positifs triés par hauteur croissante,
puis partie réelle croissante en cas d'égalité de hauteur. -/
def zeroOrderedMembers (S : ZeroSource) (T : ℝ) : List ℂ :=
  (zeroPositiveMembers S T).sort ComplexZeroLe

/-- Fenêtre de la constellation générique : `k` membres consécutifs de la vue
ordonnée à partir du rang `n`. -/
def zeroConstellationWindow (S : ZeroSource) (T : ℝ) (n k : ℕ) : List ℂ :=
  ((zeroOrderedMembers S T).drop n).take k

/-- Comptage canonique des zéros de la source jusqu'à la hauteur `t`. C'est la
fonction de comptage des ZÉROS, pas un rang : elle compte les membres des deux
signes de hauteur et n'augmente pas nécessairement d'une unité à chaque membre. -/
def zeroCountUpTo (S : ZeroSource) (t : ℝ) : ℕ := (zeroHeightFinset S t).card

/-! ## §5 — Spécialisation canonique : la définition générique n'est pas vide

Ces théorèmes relient la définition générique aux objets canoniques déjà compilés
du dépôt. Ils garantissent que le théorème central de la §8 ne compare pas deux
objets vides. Aucune signature existante n'est modifiée. -/

/-- L'ensemble générique de la source canonique EST l'ensemble canonique de
troncature en hauteur déjà compilé. -/
theorem zeroHeightSet_canonical (T : ℝ) :
    zeroHeightSet canonicalZetaZeroSource T = nontrivialZetaZerosByHeight T := rfl

/-- L'ensemble générique de la source canonique est fini : la finitude n'est pas
supposée, elle est celle déjà compilée pour les zéros non triviaux. -/
theorem zeroHeightSet_canonical_finite (T : ℝ) :
    (zeroHeightSet canonicalZetaZeroSource T).Finite :=
  nontrivialZetaZerosByHeight_finite T

/-- La constellation bornée générique de la source canonique EST le finset canonique
`nontrivialZetaZerosByHeightFinset` : la branche `∅` de la définition totale n'est
jamais prise du côté canonique. -/
theorem zeroHeightFinset_canonical (T : ℝ) :
    zeroHeightFinset canonicalZetaZeroSource T = nontrivialZetaZerosByHeightFinset T := by
  classical
  rw [zeroHeightFinset, dif_pos (zeroHeightSet_canonical_finite T)]
  ext ρ
  simp [nontrivialZetaZerosByHeightFinset, zeroHeightSet, canonicalZetaZeroSource,
    nontrivialZetaZerosByHeight]

/-- Appartenance à la constellation bornée générique canonique : être un zéro non
trivial et être de hauteur bornée. -/
theorem mem_zeroHeightFinset_canonical {T : ℝ} {ρ : ℂ} :
    ρ ∈ zeroHeightFinset canonicalZetaZeroSource T ↔
      IsNontrivialZetaZero ρ ∧ |ρ.im| < T := by
  rw [zeroHeightFinset_canonical, mem_nontrivialZetaZerosByHeightFinset]

/-- Les représentants positifs génériques canoniques sont exactement les valeurs
complexes des représentants positifs canoniques du Tour 26-B4. -/
theorem zeroPositiveMembers_canonical (T : ℝ) :
    zeroPositiveMembers canonicalZetaZeroSource T
      = (positiveRepresentatives T).image
          (fun ρ : {ρ : ℂ // IsNontrivialZetaZero ρ} => (ρ : ℂ)) := by
  classical
  ext ρ
  simp only [zeroPositiveMembers, Finset.mem_filter, mem_zeroHeightFinset_canonical,
    Finset.mem_image]
  constructor
  · rintro ⟨⟨hz, hT⟩, hpos⟩
    refine ⟨⟨ρ, hz⟩, ?_, rfl⟩
    rw [positiveRepresentatives, Finset.mem_filter, mem_heightConstellation]
    exact ⟨hT, hpos⟩
  · rintro ⟨σ, hσ, rfl⟩
    rw [positiveRepresentatives, Finset.mem_filter, mem_heightConstellation] at hσ
    exact ⟨⟨σ.property, hσ.1⟩, hσ.2⟩

/-- **Appartenance à la vue ordonnée générique canonique.** Les membres de la
constellation générique sont EXACTEMENT les zéros non triviaux authentiques de
hauteur strictement comprise entre `0` et `T`. Ce théorème est la garantie de
non-vacuité : la vue ordonnée générique n'est pas une liste vide, ni une liste
d'objets arbitraires. -/
theorem mem_zeroOrderedMembers_canonical {T : ℝ} {ρ : ℂ} :
    ρ ∈ zeroOrderedMembers canonicalZetaZeroSource T ↔
      IsNontrivialZetaZero ρ ∧ 0 < ρ.im ∧ ρ.im < T := by
  classical
  rw [zeroOrderedMembers, Finset.mem_sort, zeroPositiveMembers, Finset.mem_filter,
    mem_zeroHeightFinset_canonical]
  constructor
  · rintro ⟨⟨hz, hT⟩, hpos⟩
    exact ⟨hz, hpos, by rwa [abs_of_pos hpos] at hT⟩
  · rintro ⟨hz, hpos, hT⟩
    exact ⟨⟨hz, by rwa [abs_of_pos hpos]⟩, hpos⟩

/-- **La vue ordonnée générique canonique EST la vue ordonnée canonique du Tour
26-B4.** L'ordre générique sur `ℂ` et l'ordre canonique `ZeroLe` sur le sous-type
sont la même clé `(im, re)` ; les deux listes ont donc les mêmes éléments, sont
toutes deux sans doublon et toutes deux triées, donc elles sont égales. Aucun objet
existant n'est modifié : la définition générique est reliée, pas substituée. -/
theorem zeroOrderedMembers_canonical (T : ℝ) :
    zeroOrderedMembers canonicalZetaZeroSource T
      = (orderedPositiveRepresentatives T).map
          (fun ρ : {ρ : ℂ // IsNontrivialZetaZero ρ} => (ρ : ℂ)) := by
  classical
  have hval : Function.Injective (fun ρ : {ρ : ℂ // IsNontrivialZetaZero ρ} => (ρ : ℂ)) :=
    fun _ _ h => Subtype.ext h
  have hperm : List.Perm (zeroOrderedMembers canonicalZetaZeroSource T)
      ((orderedPositiveRepresentatives T).map
        (fun ρ : {ρ : ℂ // IsNontrivialZetaZero ρ} => (ρ : ℂ))) := by
    refine List.perm_of_nodup_nodup_toFinset_eq (Finset.sort_nodup _ _)
      ((Finset.sort_nodup _ _).map hval) ?_
    ext ρ
    rw [List.mem_toFinset, List.mem_toFinset, List.mem_map, zeroOrderedMembers,
      Finset.mem_sort, zeroPositiveMembers_canonical, Finset.mem_image]
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      exact ⟨σ, by rwa [orderedPositiveRepresentatives, Finset.mem_sort], rfl⟩
    · rintro ⟨σ, hσ, rfl⟩
      rw [orderedPositiveRepresentatives, Finset.mem_sort] at hσ
      exact ⟨σ, hσ, rfl⟩
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ hab hba => complexZeroLe_antisymm hab hba)
    (Finset.pairwise_sort _ _) ?_ hperm
  exact List.pairwise_map.mpr (Finset.pairwise_sort _ ZeroLe)

/-! ## §6 — L'état de membre, les quatre transitions, les patterns et les familles
des zéros

Le dépôt ne contenait AUCUNE transition, AUCUN pattern et AUCUNE famille définis
sur les zéros eux-mêmes : les seuls objets grammaticaux existants portaient sur les
nombres premiers (`p`, `gnat`) ou sur les suites premières reconstruites
(`zerosPrimePosition`, `zerosPrimeGap`). Cette section construit les objets
manquants, en respectant les trois contraintes : une transition dépend RÉELLEMENT
de deux membres consécutifs, elle conserve l'identité des membres, et elle ne
réutilise aucune étiquette calculée depuis une suite première.

Aucune cinquième transition n'est introduite : le type d'arrivée est EXACTEMENT
`Transform6`, le type des quatre transformations primitives déjà compilé, et le
classificateur est EXACTEMENT `transformOf` déjà compilé. Aucun seuil n'est
introduit, aucun paramètre n'est ajusté sur une expérience finie. -/

/-- Réflexion canonique au niveau de `ℂ` : `ρ ↦ 1 - conj ρ`. C'est la valeur
complexe de l'involution `reflectConjZero` déjà compilée au Tour 26-B4. -/
def complexReflectConj (ρ : ℂ) : ℂ := 1 - (starRingEnd ℂ) ρ

/-- **État canonique d'un membre.** Un membre est dans l'état `1` s'il est point
fixe de la réflexion canonique, et dans l'état `5` sinon. C'est le seul invariant
binaire d'un membre disponible dans le dépôt qui soit intrinsèque au zéro,
sans seuil et sans paramètre appris. Les deux valeurs `1` et `5` sont choisies pour
que le classificateur canonique `transformOf` s'applique VERBATIM, sans introduire
de seconde classification. -/
def zeroMemberState (ρ : ℂ) : ℕ :=
  open Classical in
  if complexReflectConj ρ = ρ then 1 else 5

/-- L'état d'un membre ne prend que les deux valeurs `1` et `5`. -/
theorem zeroMemberState_eq_one_or_five (ρ : ℂ) :
    zeroMemberState ρ = 1 ∨ zeroMemberState ρ = 5 := by
  classical
  unfold zeroMemberState
  by_cases h : complexReflectConj ρ = ρ
  · exact Or.inl (if_pos h)
  · exact Or.inr (if_neg h)

/-- **Garde de non-circularité (Tour 10X).** L'état canonique d'un membre vaut `1`
EXACTEMENT lorsque ce membre est sur la droite critique. `zeroMemberState` est donc
une INFORMATION TERMINALE : c'est un détecteur du statut d'un membre sous la
symétrie, jamais une loi indépendante dont on pourrait déduire la droite critique.

Toute la descendance grammaticale de cet état — `zeroMemberTransition`,
`zeroTransitionSuccession`, `zeroPatternShapeOf`, `zeroFamilyOf` — hérite de cette
qualification : ces objets sont des descripteurs ou des détecteurs, et supposer
l'un d'eux revient à supposer la conclusion terminale. -/
theorem zeroMemberState_eq_one_iff_critical_line (ρ : ℂ) :
    zeroMemberState ρ = 1 ↔ ρ.re = 1 / 2 := by
  classical
  rw [← reflect_conj_eq_self_iff ρ]
  unfold zeroMemberState complexReflectConj
  by_cases h : 1 - (starRingEnd ℂ) ρ = ρ <;> simp [h]

/-- Contraposée exacte du garde : l'état vaut `5` exactement hors droite critique. -/
theorem zeroMemberState_eq_five_iff_off_critical_line (ρ : ℂ) :
    zeroMemberState ρ = 5 ↔ ρ.re ≠ 1 / 2 := by
  classical
  constructor
  · intro h5 hre
    have : (1 : ℕ) = 5 := ((zeroMemberState_eq_one_iff_critical_line ρ).mpr hre).symm.trans h5
    exact absurd this (by norm_num)
  · intro hoff
    rcases zeroMemberState_eq_one_or_five ρ with h1 | h5
    · exact absurd ((zeroMemberState_eq_one_iff_critical_line ρ).mp h1) hoff
    · exact h5

/-- **Transition entre deux membres consécutifs.** Elle dépend des DEUX membres :
c'est la transformation canonique `transformOf` appliquée au couple de leurs états.
Elle n'est calculée depuis aucune suite première. -/
def zeroMemberTransition (ρ σ : ℂ) : Transform6 :=
  transformOf (zeroMemberState ρ) (zeroMemberState σ)

/-- **La classification est déterministe et comporte exactement quatre
transitions.** Pour tout couple de membres il existe une unique transition, et
c'est l'une des quatre transformations primitives — jamais une cinquième. -/
theorem zeroMemberTransition_exactly_four (ρ σ : ℂ) :
    (zeroMemberTransition ρ σ = Transform6.tau11 ∨
      zeroMemberTransition ρ σ = Transform6.tau15 ∨
      zeroMemberTransition ρ σ = Transform6.tau51 ∨
      zeroMemberTransition ρ σ = Transform6.tau55) ∧
    ∃! τ : Transform6, zeroMemberTransition ρ σ = τ := by
  classical
  refine ⟨?_, ⟨zeroMemberTransition ρ σ, rfl, fun τ hτ => hτ.symm⟩⟩
  unfold zeroMemberTransition transformOf
  split_ifs <;> simp

/-- **La transition dépend réellement des deux membres.** Si deux membres ont des
états distincts, permuter leur ordre change la transition : la classification n'est
donc pas une fonction d'un seul membre, et n'est pas constante. -/
theorem zeroMemberTransition_depends_on_both (ρ σ : ℂ)
    (h : zeroMemberState ρ ≠ zeroMemberState σ) :
    zeroMemberTransition ρ σ ≠ zeroMemberTransition σ ρ := by
  classical
  rcases zeroMemberState_eq_one_or_five ρ with hρ | hρ <;>
    rcases zeroMemberState_eq_one_or_five σ with hσ | hσ <;>
      simp_all [zeroMemberTransition, transformOf]

/-- **Le garde remonte à la transition (Tour 10X).** La transition d'un membre avec
lui-même vaut `tau11` EXACTEMENT lorsque ce membre est sur la droite critique. La
classification des transitions est donc, elle aussi, une information terminale :
elle lit le statut du membre sous la symétrie, elle ne le contraint pas. -/
theorem zeroMemberTransition_self_eq_tau11_iff_critical_line (ρ : ℂ) :
    zeroMemberTransition ρ ρ = Transform6.tau11 ↔ ρ.re = 1 / 2 := by
  classical
  rw [zeroMemberTransition,
    (transformOf_edge_correspondence (zeroMemberState_eq_one_or_five ρ)
      (zeroMemberState_eq_one_or_five ρ)).1, and_self]
  exact zeroMemberState_eq_one_iff_critical_line ρ

/-- Succession ordonnée des transitions internes de la fenêtre de la constellation :
la transition de chaque couple de membres CONSÉCUTIFS de la vue ordonnée. -/
def zeroTransitionSuccession (S : ZeroSource) (T : ℝ) (n k : ℕ) : List Transform6 :=
  List.zipWith zeroMemberTransition
    (zeroConstellationWindow S T n k)
    (zeroConstellationWindow S T n k).tail

/-- **Pattern d'une fenêtre de zéros** : les écarts de hauteur internes et les
transitions internes, dans leur ordre. C'est la projection qui oublie où la fenêtre
commence ; c'est ce que signifie « le même pattern » pour les zéros. -/
structure ZeroPatternShape where
  /-- Les écarts de hauteur successifs de la fenêtre. -/
  gaps : List ℝ
  /-- Les transitions successives de la fenêtre. -/
  relations : List Transform6

instance : DecidableEq Transform6 := inferInstance

/-- Les hauteurs de la fenêtre, dans l'ordre. -/
def zeroConstellationWindowHeights (S : ZeroSource) (T : ℝ) (n k : ℕ) : List ℝ :=
  (zeroConstellationWindow S T n k).map Complex.im

/-- Les écarts de hauteur internes de la fenêtre. -/
def zeroConstellationWindowGaps (S : ZeroSource) (T : ℝ) (n k : ℕ) : List ℝ :=
  List.zipWith (fun a b => b - a)
    (zeroConstellationWindowHeights S T n k)
    (zeroConstellationWindowHeights S T n k).tail

/-- Le pattern de la fenêtre, construit depuis les écarts et les transitions
INTERNES des zéros. -/
def zeroPatternShapeOf (S : ZeroSource) (T : ℝ) (n k : ℕ) : ZeroPatternShape where
  gaps := zeroConstellationWindowGaps S T n k
  relations := zeroTransitionSuccession S T n k

/-- **Famille d'une fenêtre.** Un unique classificateur appliqué au pattern : la
succession de ses transitions. Il n'existe pas une famille pour la source
déterminée par les premiers et une autre pour les zéros canoniques — c'est la même
définition, appliquée deux fois. -/
def zeroFamilyOf (P : ZeroPatternShape) : List Transform6 := P.relations

/-- Succession ordonnée des familles des `k` fenêtres de largeur `w` à partir du
rang `n`. -/
def zeroFamilySuccession (S : ZeroSource) (T : ℝ) (n k w : ℕ) : List (List Transform6) :=
  (List.range k).map (fun i => zeroFamilyOf (zeroPatternShapeOf S T (n + i) w))

/-- Succession ordonnée des patterns des `k` fenêtres de largeur `w` à partir du
rang `n`. -/
def zeroPatternSuccession (S : ZeroSource) (T : ℝ) (n k w : ℕ) : List ZeroPatternShape :=
  (List.range k).map (fun i => zeroPatternShapeOf S T (n + i) w)

/-! ## §7 — L'objet unique de grammaire complète des zéros -/

/-- **L'objet unique de grammaire complète d'une fenêtre de constellation de
zéros.** Il réunit dans une seule structure : les membres ordonnés et leurs valeurs
complexes, leurs hauteurs, leurs multiplicités, leurs symétries, leurs écarts de
hauteur, leurs transitions, leur pattern, leur famille, leur entrée, leur sortie,
l'ordre des membres, des transitions, des patterns et des familles, le comptage
global par hauteur et la grammaire complète de la fenêtre. -/
structure ZeroConstellationGrammarBlock where
  /-- Les membres ordonnés de la fenêtre, avec leur valeur complexe exacte. -/
  members : List ℂ
  /-- Les hauteurs des membres. -/
  heights : List ℝ
  /-- Les multiplicités des membres. -/
  multiplicities : List ℕ
  /-- Les symétries : l'image de chaque membre par la réflexion canonique. -/
  symmetries : List ℂ
  /-- Les écarts de hauteur internes. -/
  gaps : List ℝ
  /-- Les transitions internes, entre membres consécutifs. -/
  transitions : List Transform6
  /-- Le pattern de la fenêtre. -/
  pattern : ZeroPatternShape
  /-- La famille de la fenêtre. -/
  family : List Transform6
  /-- Le membre d'entrée de la fenêtre. -/
  entry : Option ℂ
  /-- Le membre de sortie de la fenêtre. -/
  exitMember : Option ℂ
  /-- L'ordre des membres : la vue ordonnée elle-même. -/
  memberOrder : List ℂ
  /-- L'ordre des transitions. -/
  transitionOrder : List Transform6
  /-- L'ordre des patterns. -/
  patternOrder : List ZeroPatternShape
  /-- L'ordre des familles. -/
  familyOrder : List (List Transform6)
  /-- Le comptage global des zéros à la hauteur de chaque membre. -/
  globalDensity : List ℕ

/-- **Constructeur unique de l'objet de grammaire complète des zéros**, paramétré
par la source de zéros, la borne de hauteur, la position initiale et la longueur.
Chaque champ réutilise un constructeur de la §6 ; aucun n'introduit de seconde
classification. -/
def zeroConstellationGrammarBlockOf
    (S : ZeroSource) (T : ℝ) (n k : ℕ) : ZeroConstellationGrammarBlock where
  members        := zeroConstellationWindow S T n k
  heights        := zeroConstellationWindowHeights S T n k
  multiplicities := (zeroConstellationWindow S T n k).map S.mult
  symmetries     := (zeroConstellationWindow S T n k).map complexReflectConj
  gaps           := zeroConstellationWindowGaps S T n k
  transitions    := zeroTransitionSuccession S T n k
  pattern        := zeroPatternShapeOf S T n k
  family         := zeroFamilyOf (zeroPatternShapeOf S T n k)
  entry          := (zeroConstellationWindow S T n k).head?
  exitMember     := (zeroConstellationWindow S T n k).getLast?
  memberOrder    := zeroOrderedMembers S T
  transitionOrder := zeroTransitionSuccession S T n k
  patternOrder   := zeroPatternSuccession S T n k 1
  familyOrder    := zeroFamilySuccession S T n k 1
  globalDensity  := (zeroConstellationWindowHeights S T n k).map (zeroCountUpTo S)

/-! ## §7′ — Portée exacte du champ `globalDensity`

Le dépôt ne contenait aucun objet de comptage des zéros par hauteur ; `zeroCountUpTo`
est ce comptage, défini comme le cardinal de la constellation bornée. Ce n'est ni un
rang, ni une moyenne, ni un score, ni une densité apprise : c'est le nombre exact de
zéros de la source de hauteur bornée par `t`. Il compte les membres des DEUX signes
de hauteur, et n'augmente donc pas d'une unité par membre de la vue ordonnée — il ne
se réduit pas au rang. Ce n'est pas non plus une densité asymptotique : aucun rapport
et aucune limite n'est formé. -/

/-- Le comptage global des zéros est croissant au sens large en la hauteur, pour la
source canonique. La monotonie n'est PAS énoncée pour une source arbitraire : la
définition générique est totale et retombe sur `∅` en l'absence de finitude, si bien
qu'une source quelconque peut avoir une constellation vide au-delà d'une hauteur et
non vide en deçà. Du côté canonique la finitude est acquise à toute hauteur, et la
monotonie est celle déjà compilée pour `nontrivialZetaZerosByHeightFinset`. -/
theorem zeroCountUpTo_canonical_mono {t u : ℝ} (h : t ≤ u) :
    zeroCountUpTo canonicalZetaZeroSource t ≤ zeroCountUpTo canonicalZetaZeroSource u := by
  unfold zeroCountUpTo
  rw [zeroHeightFinset_canonical, zeroHeightFinset_canonical]
  exact Finset.card_le_card (nontrivialZetaZerosByHeightFinset_mono h)

/-- Le comptage global des zéros déterminé par les premiers est lui aussi croissant :
transport direct du théorème canonique par l'égalité des sources. -/
theorem zeroCountUpTo_prime_determined_mono
    (F : ℂ → ℂ) (hF : IsPrimeDeterminedZetaContinuation F) {t u : ℝ} (h : t ≤ u) :
    zeroCountUpTo (primeDeterminedZeroSource F) t
      ≤ zeroCountUpTo (primeDeterminedZeroSource F) u := by
  rw [prime_determined_any_zero_source_object_eq F hF (fun S => zeroCountUpTo S t),
    prime_determined_any_zero_source_object_eq F hF (fun S => zeroCountUpTo S u)]
  exact zeroCountUpTo_canonical_mono h

/-! ## §8 — Le théorème central du Tour 10T -/

/-- **Théorème central du Tour 10T (vérifié machine).** Pour toute continuation `F`
déterminée par l'histoire des nombres premiers, pour toute borne de hauteur `T`,
pour toute position `n` et pour toute longueur `k`, la grammaire complète de la
constellation de zéros déterminée par `F` est EXACTEMENT égale à la grammaire
complète de la constellation canonique des zéros non triviaux.

Le théorème ne reçoit en hypothèse aucune des conclusions : ni mêmes membres, ni
mêmes hauteurs, ni mêmes multiplicités, ni mêmes écarts, ni mêmes transitions, ni
mêmes patterns, ni mêmes familles, ni même grammaire. Toutes ces égalités sont
DÉDUITES de `primes_determine_zeta_meromorphic_continuation` et
`primes_determine_nontrivial_zero_multiset`. Aucune hypothèse de Riemann, aucune
hypothèse sur la ligne critique. -/
theorem prime_determined_zero_complete_grammar_eq_canonical
    (F : ℂ → ℂ) (hF : IsPrimeDeterminedZetaContinuation F)
    (T : ℝ) (n k : ℕ) :
    zeroConstellationGrammarBlockOf (primeDeterminedZeroSource F) T n k
      = zeroConstellationGrammarBlockOf canonicalZetaZeroSource T n k :=
  prime_determined_any_zero_source_object_eq F hF
    (fun S => zeroConstellationGrammarBlockOf S T n k)

/-! ## §9 — Les projections obligatoires

Toutes descendent du théorème central par `congrArg`. Il n'existe aucune seconde
chaîne de preuve. -/

/-- Mêmes membres complexes. -/
theorem prime_determined_zero_members_eq_canonical
    (F : ℂ → ℂ) (hF : IsPrimeDeterminedZetaContinuation F) (T : ℝ) (n k : ℕ) :
    (zeroConstellationGrammarBlockOf (primeDeterminedZeroSource F) T n k).members
      = (zeroConstellationGrammarBlockOf canonicalZetaZeroSource T n k).members :=
  congrArg (fun B => B.members) (prime_determined_zero_complete_grammar_eq_canonical F hF T n k)

/-- Mêmes hauteurs. -/
theorem prime_determined_zero_heights_eq_canonical
    (F : ℂ → ℂ) (hF : IsPrimeDeterminedZetaContinuation F) (T : ℝ) (n k : ℕ) :
    (zeroConstellationGrammarBlockOf (primeDeterminedZeroSource F) T n k).heights
      = (zeroConstellationGrammarBlockOf canonicalZetaZeroSource T n k).heights :=
  congrArg (fun B => B.heights) (prime_determined_zero_complete_grammar_eq_canonical F hF T n k)

/-- Mêmes multiplicités. -/
theorem prime_determined_zero_multiplicities_eq_canonical
    (F : ℂ → ℂ) (hF : IsPrimeDeterminedZetaContinuation F) (T : ℝ) (n k : ℕ) :
    (zeroConstellationGrammarBlockOf (primeDeterminedZeroSource F) T n k).multiplicities
      = (zeroConstellationGrammarBlockOf canonicalZetaZeroSource T n k).multiplicities :=
  congrArg (fun B => B.multiplicities)
    (prime_determined_zero_complete_grammar_eq_canonical F hF T n k)

/-- Mêmes symétries. -/
theorem prime_determined_zero_symmetries_eq_canonical
    (F : ℂ → ℂ) (hF : IsPrimeDeterminedZetaContinuation F) (T : ℝ) (n k : ℕ) :
    (zeroConstellationGrammarBlockOf (primeDeterminedZeroSource F) T n k).symmetries
      = (zeroConstellationGrammarBlockOf canonicalZetaZeroSource T n k).symmetries :=
  congrArg (fun B => B.symmetries)
    (prime_determined_zero_complete_grammar_eq_canonical F hF T n k)

/-- Mêmes écarts de hauteur. -/
theorem prime_determined_zero_gaps_eq_canonical
    (F : ℂ → ℂ) (hF : IsPrimeDeterminedZetaContinuation F) (T : ℝ) (n k : ℕ) :
    (zeroConstellationGrammarBlockOf (primeDeterminedZeroSource F) T n k).gaps
      = (zeroConstellationGrammarBlockOf canonicalZetaZeroSource T n k).gaps :=
  congrArg (fun B => B.gaps) (prime_determined_zero_complete_grammar_eq_canonical F hF T n k)

/-- Mêmes transitions. -/
theorem prime_determined_zero_transitions_eq_canonical
    (F : ℂ → ℂ) (hF : IsPrimeDeterminedZetaContinuation F) (T : ℝ) (n k : ℕ) :
    (zeroConstellationGrammarBlockOf (primeDeterminedZeroSource F) T n k).transitions
      = (zeroConstellationGrammarBlockOf canonicalZetaZeroSource T n k).transitions :=
  congrArg (fun B => B.transitions)
    (prime_determined_zero_complete_grammar_eq_canonical F hF T n k)

/-- Mêmes patterns. -/
theorem prime_determined_zero_patterns_eq_canonical
    (F : ℂ → ℂ) (hF : IsPrimeDeterminedZetaContinuation F) (T : ℝ) (n k : ℕ) :
    (zeroConstellationGrammarBlockOf (primeDeterminedZeroSource F) T n k).pattern
      = (zeroConstellationGrammarBlockOf canonicalZetaZeroSource T n k).pattern :=
  congrArg (fun B => B.pattern) (prime_determined_zero_complete_grammar_eq_canonical F hF T n k)

/-- Mêmes familles. -/
theorem prime_determined_zero_families_eq_canonical
    (F : ℂ → ℂ) (hF : IsPrimeDeterminedZetaContinuation F) (T : ℝ) (n k : ℕ) :
    (zeroConstellationGrammarBlockOf (primeDeterminedZeroSource F) T n k).family
      = (zeroConstellationGrammarBlockOf canonicalZetaZeroSource T n k).family :=
  congrArg (fun B => B.family) (prime_determined_zero_complete_grammar_eq_canonical F hF T n k)

/-- Mêmes entrées. -/
theorem prime_determined_zero_entry_eq_canonical
    (F : ℂ → ℂ) (hF : IsPrimeDeterminedZetaContinuation F) (T : ℝ) (n k : ℕ) :
    (zeroConstellationGrammarBlockOf (primeDeterminedZeroSource F) T n k).entry
      = (zeroConstellationGrammarBlockOf canonicalZetaZeroSource T n k).entry :=
  congrArg (fun B => B.entry) (prime_determined_zero_complete_grammar_eq_canonical F hF T n k)

/-- Mêmes sorties. -/
theorem prime_determined_zero_exit_eq_canonical
    (F : ℂ → ℂ) (hF : IsPrimeDeterminedZetaContinuation F) (T : ℝ) (n k : ℕ) :
    (zeroConstellationGrammarBlockOf (primeDeterminedZeroSource F) T n k).exitMember
      = (zeroConstellationGrammarBlockOf canonicalZetaZeroSource T n k).exitMember :=
  congrArg (fun B => B.exitMember)
    (prime_determined_zero_complete_grammar_eq_canonical F hF T n k)

/-- Même ordre des membres. -/
theorem prime_determined_zero_member_order_eq_canonical
    (F : ℂ → ℂ) (hF : IsPrimeDeterminedZetaContinuation F) (T : ℝ) (n k : ℕ) :
    (zeroConstellationGrammarBlockOf (primeDeterminedZeroSource F) T n k).memberOrder
      = (zeroConstellationGrammarBlockOf canonicalZetaZeroSource T n k).memberOrder :=
  congrArg (fun B => B.memberOrder)
    (prime_determined_zero_complete_grammar_eq_canonical F hF T n k)

/-- Même ordre des transitions. -/
theorem prime_determined_zero_transition_order_eq_canonical
    (F : ℂ → ℂ) (hF : IsPrimeDeterminedZetaContinuation F) (T : ℝ) (n k : ℕ) :
    (zeroConstellationGrammarBlockOf (primeDeterminedZeroSource F) T n k).transitionOrder
      = (zeroConstellationGrammarBlockOf canonicalZetaZeroSource T n k).transitionOrder :=
  congrArg (fun B => B.transitionOrder)
    (prime_determined_zero_complete_grammar_eq_canonical F hF T n k)

/-- Même ordre des patterns. -/
theorem prime_determined_zero_pattern_order_eq_canonical
    (F : ℂ → ℂ) (hF : IsPrimeDeterminedZetaContinuation F) (T : ℝ) (n k : ℕ) :
    (zeroConstellationGrammarBlockOf (primeDeterminedZeroSource F) T n k).patternOrder
      = (zeroConstellationGrammarBlockOf canonicalZetaZeroSource T n k).patternOrder :=
  congrArg (fun B => B.patternOrder)
    (prime_determined_zero_complete_grammar_eq_canonical F hF T n k)

/-- Même ordre des familles. -/
theorem prime_determined_zero_family_order_eq_canonical
    (F : ℂ → ℂ) (hF : IsPrimeDeterminedZetaContinuation F) (T : ℝ) (n k : ℕ) :
    (zeroConstellationGrammarBlockOf (primeDeterminedZeroSource F) T n k).familyOrder
      = (zeroConstellationGrammarBlockOf canonicalZetaZeroSource T n k).familyOrder :=
  congrArg (fun B => B.familyOrder)
    (prime_determined_zero_complete_grammar_eq_canonical F hF T n k)

/-- Même densité globale. -/
theorem prime_determined_zero_global_density_eq_canonical
    (F : ℂ → ℂ) (hF : IsPrimeDeterminedZetaContinuation F) (T : ℝ) (n k : ℕ) :
    (zeroConstellationGrammarBlockOf (primeDeterminedZeroSource F) T n k).globalDensity
      = (zeroConstellationGrammarBlockOf canonicalZetaZeroSource T n k).globalDensity :=
  congrArg (fun B => B.globalDensity)
    (prime_determined_zero_complete_grammar_eq_canonical F hF T n k)

/-! ## §10 — Apparitions, successions et ordre complet -/

/-- Mêmes positions d'apparition des patterns : pour toute largeur, l'ensemble des
positions initiales où un pattern donné apparaît est le même des deux côtés. -/
theorem prime_determined_zero_pattern_occurrence_eq
    (F : ℂ → ℂ) (hF : IsPrimeDeterminedZetaContinuation F) (T : ℝ) (w : ℕ)
    (P : ZeroPatternShape) :
    {n : ℕ | zeroPatternShapeOf (primeDeterminedZeroSource F) T n w = P}
      = {n : ℕ | zeroPatternShapeOf canonicalZetaZeroSource T n w = P} :=
  prime_determined_any_zero_source_object_eq F hF
    (fun S => {n : ℕ | zeroPatternShapeOf S T n w = P})

/-- Mêmes positions d'apparition des familles. -/
theorem prime_determined_zero_family_occurrence_eq
    (F : ℂ → ℂ) (hF : IsPrimeDeterminedZetaContinuation F) (T : ℝ) (w : ℕ)
    (f : List Transform6) :
    {n : ℕ | zeroFamilyOf (zeroPatternShapeOf (primeDeterminedZeroSource F) T n w) = f}
      = {n : ℕ | zeroFamilyOf (zeroPatternShapeOf canonicalZetaZeroSource T n w) = f} :=
  prime_determined_any_zero_source_object_eq F hF
    (fun S => {n : ℕ | zeroFamilyOf (zeroPatternShapeOf S T n w) = f})

/-- Même ordre d'apparition des patterns : la succession ordonnée finie des patterns
est la même des deux côtés, pour toute position et toute longueur. -/
theorem prime_determined_zero_pattern_succession_eq
    (F : ℂ → ℂ) (hF : IsPrimeDeterminedZetaContinuation F) (T : ℝ) (n k w : ℕ) :
    zeroPatternSuccession (primeDeterminedZeroSource F) T n k w
      = zeroPatternSuccession canonicalZetaZeroSource T n k w :=
  prime_determined_any_zero_source_object_eq F hF
    (fun S => zeroPatternSuccession S T n k w)

/-- Même ordre d'apparition des familles. -/
theorem prime_determined_zero_family_succession_eq
    (F : ℂ → ℂ) (hF : IsPrimeDeterminedZetaContinuation F) (T : ℝ) (n k w : ℕ) :
    zeroFamilySuccession (primeDeterminedZeroSource F) T n k w
      = zeroFamilySuccession canonicalZetaZeroSource T n k w :=
  prime_determined_any_zero_source_object_eq F hF
    (fun S => zeroFamilySuccession S T n k w)

/-- Mêmes successions finies de transitions. -/
theorem prime_determined_zero_transition_succession_eq
    (F : ℂ → ℂ) (hF : IsPrimeDeterminedZetaContinuation F) (T : ℝ) (n k : ℕ) :
    zeroTransitionSuccession (primeDeterminedZeroSource F) T n k
      = zeroTransitionSuccession canonicalZetaZeroSource T n k :=
  prime_determined_any_zero_source_object_eq F hF
    (fun S => zeroTransitionSuccession S T n k)

/-- Même vue ordonnée complète de la constellation, pour toute borne de hauteur. -/
theorem prime_determined_zero_ordered_members_eq
    (F : ℂ → ℂ) (hF : IsPrimeDeterminedZetaContinuation F) (T : ℝ) :
    zeroOrderedMembers (primeDeterminedZeroSource F) T
      = zeroOrderedMembers canonicalZetaZeroSource T :=
  prime_determined_any_zero_source_object_eq F hF (fun S => zeroOrderedMembers S T)

/-- Même comptage global des zéros par hauteur, pour toute hauteur. -/
theorem prime_determined_zero_count_eq
    (F : ℂ → ℂ) (hF : IsPrimeDeterminedZetaContinuation F) (t : ℝ) :
    zeroCountUpTo (primeDeterminedZeroSource F) t = zeroCountUpTo canonicalZetaZeroSource t :=
  prime_determined_any_zero_source_object_eq F hF (fun S => zeroCountUpTo S t)

/-! ## §11 — L'équivalence canonique des membres, à valeur complexe conservée

Le côté générique du module n'utilise aucun sous-type. L'équivalence de sous-types
demandée par la mission est néanmoins construite ici, explicitement, et son
théorème de conservation de la valeur complexe est un `rfl`. -/

/-- **Équivalence canonique des membres.** Le sous-type des zéros non triviaux de
`F` et le sous-type des zéros non triviaux de `riemannZeta` sont canoniquement
équivalents. L'équivalence n'est pas obtenue par une permutation arbitraire : le
membre est identifié par sa VALEUR COMPLEXE elle-même. -/
def primeDeterminedZeroEquiv
    (F : ℂ → ℂ) (hF : IsPrimeDeterminedZetaContinuation F) :
    {ρ : ℂ // IsNontrivialZeroOf F ρ} ≃ {ρ : ℂ // IsNontrivialZetaZero ρ} :=
  Equiv.subtypeEquivRight (primes_determine_nontrivial_zero_multiset F hF).1

/-- **La valeur complexe du membre transporté ne change pas.** Vérifié par `rfl`.
C'est ce qui conserve automatiquement la partie réelle, la hauteur, l'appartenance
à une borne de hauteur, l'ordre par hauteur puis départage, et toutes les symétries
déjà vraies pour les zéros canoniques. -/
@[simp] theorem primeDeterminedZeroEquiv_coe
    (F : ℂ → ℂ) (hF : IsPrimeDeterminedZetaContinuation F)
    (ρ : {ρ : ℂ // IsNontrivialZeroOf F ρ}) :
    ((primeDeterminedZeroEquiv F hF ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ) = (ρ : ℂ) := rfl

/-- La multiplicité est transportée par la seconde composante de
`primes_determine_nontrivial_zero_multiset` : l'ordre analytique de `F` en un membre
est la multiplicité canonique de son image. -/
theorem primeDeterminedZeroMultiplicity_transport
    (F : ℂ → ℂ) (hF : IsPrimeDeterminedZetaContinuation F)
    (ρ : {ρ : ℂ // IsNontrivialZeroOf F ρ}) :
    analyticOrderNatAt F (ρ : ℂ)
      = zetaZeroMultiplicity ((primeDeterminedZeroEquiv F hF ρ :
          {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ) :=
  (primes_determine_nontrivial_zero_multiset F hF).2 (ρ : ℂ)
    ((primes_determine_nontrivial_zero_multiset F hF).1 (ρ : ℂ) |>.mp ρ.property)

/-! ## §12 — Le paquet terminal du Tour 10T -/

/-- **Paquet terminal du Tour 10T (vérifié machine).** Rassemble en une seule
conjonction le théorème central et toutes ses projections, universellement en `T`,
`n`, `k` et `w`, sous la seule hypothèse que `F` est une continuation déterminée par
l'histoire des nombres premiers. Aucune hypothèse de Riemann. -/
theorem prime_determined_zero_grammar_bridge
    (F : ℂ → ℂ) (hF : IsPrimeDeterminedZetaContinuation F) :
    (∀ T : ℝ, ∀ n k : ℕ,
      zeroConstellationGrammarBlockOf (primeDeterminedZeroSource F) T n k
        = zeroConstellationGrammarBlockOf canonicalZetaZeroSource T n k) ∧
    (∀ T : ℝ, zeroOrderedMembers (primeDeterminedZeroSource F) T
        = zeroOrderedMembers canonicalZetaZeroSource T) ∧
    (∀ t : ℝ, zeroCountUpTo (primeDeterminedZeroSource F) t
        = zeroCountUpTo canonicalZetaZeroSource t) ∧
    (∀ T : ℝ, ∀ n k : ℕ, zeroTransitionSuccession (primeDeterminedZeroSource F) T n k
        = zeroTransitionSuccession canonicalZetaZeroSource T n k) ∧
    (∀ T : ℝ, ∀ n k w : ℕ, zeroPatternSuccession (primeDeterminedZeroSource F) T n k w
        = zeroPatternSuccession canonicalZetaZeroSource T n k w) ∧
    (∀ T : ℝ, ∀ n k w : ℕ, zeroFamilySuccession (primeDeterminedZeroSource F) T n k w
        = zeroFamilySuccession canonicalZetaZeroSource T n k w) :=
  ⟨fun T n k => prime_determined_zero_complete_grammar_eq_canonical F hF T n k,
   fun T => prime_determined_zero_ordered_members_eq F hF T,
   fun t => prime_determined_zero_count_eq F hF t,
   fun T n k => prime_determined_zero_transition_succession_eq F hF T n k,
   fun T n k w => prime_determined_zero_pattern_succession_eq F hF T n k w,
   fun T n k w => prime_determined_zero_family_succession_eq F hF T n k w⟩

end RhGap

/-!
## Audit d'axiomes — garde de non-circularité du Tour 10X
-/

#print axioms RhGap.zeroMemberState_eq_one_iff_critical_line
#print axioms RhGap.zeroMemberState_eq_five_iff_off_critical_line
#print axioms RhGap.zeroMemberTransition_self_eq_tau11_iff_critical_line
