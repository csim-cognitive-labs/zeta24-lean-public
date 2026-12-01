/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RhGapCriterion.ZeroReconstructedMetaPattern
import RhGapCriterion.Round26B4RealOrderedBlockCarrier
import RhGapCriterion.Round26B4ReflectedPairLabelledTransport

/-!
# Tour 10P — clôture négative exacte de la route grammaticale du verrou 2

Ce module ne construit aucun pont. Il n'utilise `M^Z = M` que comme acquis, sous sa
forme universelle déjà compilée `zero_reconstructed_any_derived_object_eq`.

Il répond à la question du verrou 2 :

```text
un membre hors de la ligne critique impose-t-il dans la grammaire complète
reconstruite depuis les zéros une transition, un pattern, une famille, une entrée,
une sortie ou un ordre impossible dans l'histoire réelle des premiers ?
```

La réponse compilée ici est NON, et elle est exacte : la route entière est réfutée.

La cause unique est visible dans la preuve de
`zero_reconstructed_any_derived_object_eq` : elle réécrit le long de
`zerosPrimePosition = p` et `zerosPrimeGap = gnat`, deux égalités de FONCTIONS
établies SANS aucune hypothèse sur la localisation des zéros
(`zeros_prime_count_eq_prime_count` est inconditionnelle). L'histoire reconstruite
n'est donc pas seulement égale à l'histoire première : elle est CONSTANTE en la
configuration des zéros. Aucune hypothèse portant sur un membre ne peut agir dessus.

Conséquences prouvées ci-dessous :

* §1 toute propriété de l'histoire reconstruite est équivalente à la même propriété
  de l'histoire première (insensibilité universelle) ;
* §2 l'implication exigée par le verrou 2 est ÉQUIVALENTE à RH elle-même, pour tout
  objet dérivé et tout défaut candidat — elle n'est donc jamais strictement plus
  faible que RH, ce qui interdit la signature terminale non circulaire demandée ;
* §3 chaque loi grammaticale nommée (bord, alternance, jonction, ordre, famille)
  vaut VERBATIM du côté reconstruit, donc n'est jamais violée : H2, H3, H4, H5 sont
  réfutées ;
* §4 aucune propriété grammaticale ne sépare les deux membres de la paire réfléchie :
  H1 est réfutée.

Claim boundary : rien ici ne prouve RH et rien ici ne la réfute. Ce sont des
théorèmes d'INSENSIBILITÉ et d'ÉQUIVALENCE de route. `rh_claimed = false`.
-/

open Finset BigOperators

noncomputable section

namespace RhGap

/-! ## §1 — Insensibilité universelle de l'histoire reconstruite -/

/-- **(G1) Insensibilité universelle.** Pour tout constructeur déterministe `F` des
suites reconstruites et toute propriété `P`, la propriété vaut de l'objet reconstruit
si et seulement si elle vaut de l'objet premier canonique.

Ce n'est pas une nouvelle construction de `M^Z = M` : c'est la lecture
propositionnelle de l'égalité universelle déjà compilée. -/
theorem zero_reconstructed_grammatical_property_iff
    {α : Type} (F : (ℕ → ℕ) → (ℕ → ℕ) → α) (P : α → Prop) :
    P (F zerosPrimePosition zerosPrimeGap) ↔ P (F p gnat) := by
  rw [zero_reconstructed_any_derived_object_eq F]

/-- **(G2) Insensibilité universelle, version comptage.** Même énoncé pour les
constructeurs dépendant en plus du comptage reconstruit. -/
theorem zero_reconstructed_count_grammatical_property_iff
    {α : Type} (F : (ℕ → ℕ) → (ℕ → ℕ) → (ℕ → ℕ) → α) (P : α → Prop) :
    P (F zerosPrimeCount zerosPrimePosition zerosPrimeGap) ↔ P (F piCount p gnat) := by
  rw [zero_reconstructed_any_count_position_gap_object_eq F]

/-! ## §2 — La route grammaticale est exactement RH

Le verrou 2 demande une implication

```text
membre hors ligne → défaut grammatical dans M^Z
```

composée avec une loi première interdisant ce défaut dans `M`. Les deux théorèmes
suivants montrent que cette implication n'est jamais strictement plus faible que
l'absence de membre hors ligne, c'est-à-dire que RH.
-/

/-- **(G3) La route grammaticale est équivalente à l'absence du membre visé.** Soit
`F` un constructeur déterministe quelconque de l'histoire reconstruite, `D` un défaut
candidat quelconque, et `hprime` la loi première exacte qui interdit ce défaut dans
l'histoire canonique. Alors l'implication demandée par le verrou 2 est ÉQUIVALENTE à
la négation universelle de l'hypothèse `Off`.

Énoncé volontairement générique en `Off` : aucune propriété particulière de la
localisation n'est utilisée, ce qui montre que l'obstruction ne tient pas au choix de
l'hypothèse hors ligne. -/
theorem grammatical_defect_route_equivalent_to_absence
    {α : Type} (F : (ℕ → ℕ) → (ℕ → ℕ) → α) (D : α → Prop)
    (hprime : ¬ D (F p gnat))
    {ι : Type} (Off : ι → Prop) :
    (∀ z : ι, Off z → D (F zerosPrimePosition zerosPrimeGap)) ↔ (∀ z : ι, ¬ Off z) := by
  constructor
  · intro h z hz
    exact hprime ((zero_reconstructed_grammatical_property_iff F D).mp (h z hz))
  · intro h z hz
    exact absurd hz (h z)

/-- **(G4) FORME TERMINALE — l'obligation du verrou 2 EST RH.** Instanciation de (G3)
à l'hypothèse hors ligne réelle. Le membre de droite est exactement l'énoncé « tout
zéro non trivial est sur la ligne critique ».

Autrement dit : toute signature Lean de la forme

```text
IsNontrivialZetaZero ρ → ρ.re ≠ 1/2 → GrammaticalDefect ρ
```

où `GrammaticalDefect` est une propriété de l'histoire reconstruite interdite par une
loi première compilée, est ÉQUIVALENTE à RH — jamais strictement plus faible. Le
critère B du verrou 2 (signature terminale non circulaire et plus faible que RH) est
donc inatteignable sur cette route. -/
theorem offline_grammatical_defect_is_exactly_rh
    {α : Type} (F : (ℕ → ℕ) → (ℕ → ℕ) → α) (D : α → Prop)
    (hprime : ¬ D (F p gnat)) :
    (∀ ρ : {ρ : ℂ // IsNontrivialZetaZero ρ},
        (ρ : ℂ).re ≠ 1 / 2 → D (F zerosPrimePosition zerosPrimeGap))
      ↔ (∀ ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}, (ρ : ℂ).re = 1 / 2) := by
  constructor
  · intro h ρ
    by_contra hne
    exact hprime ((zero_reconstructed_grammatical_property_iff F D).mp (h ρ hne))
  · intro h ρ hne
    exact absurd (h ρ) hne

/-- **(G5) Aucune hypothèse sur un membre ne modifie l'histoire reconstruite.** Forme
la plus dépouillée de l'obstruction : sous n'importe quelle hypothèse `H` portant sur
n'importe quel zéro, l'objet dérivé reste le même objet. L'hypothèse est donc
inutilisable. -/
theorem derived_object_invariant_under_any_zero_hypothesis
    {α : Type} (F : (ℕ → ℕ) → (ℕ → ℕ) → α)
    (H : {ρ : ℂ // IsNontrivialZetaZero ρ} → Prop)
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (_hH : H ρ) :
    F zerosPrimePosition zerosPrimeGap = F p gnat :=
  zero_reconstructed_any_derived_object_eq F

/-! ## §3 — Les lois grammaticales nommées valent VERBATIM du côté reconstruit

H2 (rupture de bord), H3 (rupture d'assemblage), H4 (rupture d'ordre) et H5
(incompatibilité de famille) demandaient toutes qu'une loi compilée sur `p`/`gnat`
soit violée du côté reconstruit. Les théorèmes suivants montrent que chacune de ces
lois est au contraire vraie du côté reconstruit, avec la même portée.
-/

/-- État de bord d'ENTRÉE calculé depuis les positions reconstruites. -/
def zeroReconstructedBlockEntryState (n : ℕ) : ℕ := zerosPrimePosition n % 6

/-- État de bord de SORTIE calculé depuis les positions reconstruites. -/
def zeroReconstructedBlockExitState (n k : ℕ) : ℕ := zerosPrimePosition (n + k) % 6

/-- Comptage de pas de famille `c` calculé depuis les gaps reconstruits. -/
def zeroReconstructedChangeCount (c n k : ℕ) : ℕ :=
  ((Finset.range k).filter (fun i => zerosPrimeGap (n + i) % 6 = c)).card

theorem zeroReconstructed_blockEntryState_eq (n : ℕ) :
    zeroReconstructedBlockEntryState n = blockEntryState n := by
  unfold zeroReconstructedBlockEntryState blockEntryState
  rw [zeros_prime_positions_eq_prime_positions]

theorem zeroReconstructed_blockExitState_eq (n k : ℕ) :
    zeroReconstructedBlockExitState n k = blockExitState n k := by
  unfold zeroReconstructedBlockExitState blockExitState
  rw [zeros_prime_positions_eq_prime_positions]

theorem zeroReconstructed_changeCount_eq (c n k : ℕ) :
    zeroReconstructedChangeCount c n k = changeCount c n k := by
  unfold zeroReconstructedChangeCount changeCount
  have hfilter :
      (range k).filter (fun i => zerosPrimeGap (n + i) % 6 = c) =
        (range k).filter (fun i => gnat (n + i) % 6 = c) := by
    apply Finset.filter_congr
    intro i _
    rw [zeros_prime_gaps_eq_prime_gaps]
  rw [hfilter]

/-- **(G6) H2 RÉFUTÉE — la loi de bord vaut verbatim du côté reconstruit.**
L'imbalance de familles calculée sur les gaps reconstruits est exactement déterminée
par les deux états de bord reconstruits. Aucune entrée ni sortie supplémentaire,
manquante ou incompatible n'est imposée. -/
theorem zeroReconstructed_block_change_imbalance_boundary (n k : ℕ) (hn : 2 ≤ n) :
    (zeroReconstructedChangeCount 4 n k : ℤ) - (zeroReconstructedChangeCount 2 n k : ℤ)
      = stateWeight (zeroReconstructedBlockExitState n k)
        - stateWeight (zeroReconstructedBlockEntryState n) := by
  rw [zeroReconstructed_changeCount_eq, zeroReconstructed_changeCount_eq,
    zeroReconstructed_blockExitState_eq, zeroReconstructed_blockEntryState_eq]
  exact real_block_change_imbalance_boundary n k hn

/-- **(G7) H2 RÉFUTÉE (suite) — l'alternance du squelette vaut verbatim du côté
reconstruit.** -/
theorem zeroReconstructed_change_skeleton_alternates
    {n : ℕ} (hn : 2 ≤ n) {i j : ℕ} (hij : i < j)
    (hi : zerosPrimeGap (n + i) % 6 ≠ 0) (hj : zerosPrimeGap (n + j) % 6 ≠ 0)
    (hbetween : ∀ t, i < t → t < j → zerosPrimeGap (n + t) % 6 = 0) :
    (zerosPrimeGap (n + i) % 6 = 2 ∧ zerosPrimeGap (n + j) % 6 = 4)
      ∨ (zerosPrimeGap (n + i) % 6 = 4 ∧ zerosPrimeGap (n + j) % 6 = 2) := by
  have hgap : zerosPrimeGap = gnat := funext zeros_prime_gaps_eq_prime_gaps
  rw [hgap] at hi hj hbetween ⊢
  exact real_block_change_skeleton_alternates hn hij hi hj hbetween

/-- **(G8) H3 RÉFUTÉE — la loi de jonction vaut verbatim du côté reconstruit.** Le
bloc reconstruit joint se restreint exactement à ses deux moitiés reconstruites :
aucune scission, fusion, duplication ni inversion n'est imposée. -/
theorem zeroReconstructed_blocks_join_eq (n k₁ k₂ : ℕ) :
    (∀ i : Fin k₁, ∀ h : i.1 < k₁ + k₂,
        (patternBlockOf zerosPrimePosition zerosPrimeGap n (k₁ + k₂)).position ⟨i.1, h⟩
          = (patternBlockOf zerosPrimePosition zerosPrimeGap n k₁).position i
      ∧ (patternBlockOf zerosPrimePosition zerosPrimeGap n (k₁ + k₂)).gap ⟨i.1, h⟩
          = (patternBlockOf zerosPrimePosition zerosPrimeGap n k₁).gap i
      ∧ (patternBlockOf zerosPrimePosition zerosPrimeGap n (k₁ + k₂)).relation ⟨i.1, h⟩
          = (patternBlockOf zerosPrimePosition zerosPrimeGap n k₁).relation i)
  ∧ (∀ i : Fin k₂, ∀ h : k₁ + i.1 < k₁ + k₂,
        (patternBlockOf zerosPrimePosition zerosPrimeGap n (k₁ + k₂)).position ⟨k₁ + i.1, h⟩
          = (patternBlockOf zerosPrimePosition zerosPrimeGap (n + k₁) k₂).position i
      ∧ (patternBlockOf zerosPrimePosition zerosPrimeGap n (k₁ + k₂)).gap ⟨k₁ + i.1, h⟩
          = (patternBlockOf zerosPrimePosition zerosPrimeGap (n + k₁) k₂).gap i
      ∧ (patternBlockOf zerosPrimePosition zerosPrimeGap n (k₁ + k₂)).relation ⟨k₁ + i.1, h⟩
          = (patternBlockOf zerosPrimePosition zerosPrimeGap (n + k₁) k₂).relation i) := by
  rw [zero_reconstructed_pattern_object_eq, zero_reconstructed_pattern_object_eq,
    zero_reconstructed_pattern_object_eq]
  exact real_blocks_join_eq n k₁ k₂

/-- **(G9) H4 RÉFUTÉE — l'ordre reconstruit est strict, unique et porté par de vrais
premiers.** Aucun rang ne porte deux états grammaticaux distincts et l'ordre reste
strictement croissant. -/
theorem zeroReconstructed_order_strict_and_prime (n k : ℕ) :
    (∀ i : Fin k,
        Nat.Prime ((patternBlockOf zerosPrimePosition zerosPrimeGap n k).position i))
    ∧ (∀ i j : Fin k, i.1 < j.1 →
        (patternBlockOf zerosPrimePosition zerosPrimeGap n k).position i
          < (patternBlockOf zerosPrimePosition zerosPrimeGap n k).position j)
    ∧ StrictMono zerosPrimePosition := by
  rw [zero_reconstructed_pattern_object_eq]
  exact ⟨realOrderedBlock_occurrences_prime n k,
    fun i j hij => realOrderedBlock_order_strictMono n k i j hij,
    zero_reconstructed_order_eq.2.1⟩

/-- **(G10) H5 RÉFUTÉE — la succession de familles reconstruite est celle de
l'histoire première.** Tout classificateur déterministe de famille, toute transition
entre familles et tout ordre de familles construits sur l'histoire reconstruite
coïncident avec ceux de l'histoire première : aucune appartenance ni succession
absente de l'histoire première n'est imposée. -/
theorem zeroReconstructed_family_succession_eq
    {K : Type} (C : (ℕ → ℕ) → (ℕ → ℕ) → K)
    {β : Type} (Osucc : (ℕ → ℕ) → (ℕ → ℕ) → β) :
    C zerosPrimePosition zerosPrimeGap = C p gnat
    ∧ Osucc zerosPrimePosition zerosPrimeGap = Osucc p gnat
    ∧ (∀ n : ℕ, 1 ≤ n → ∃! c, c ∈ ({0, 2, 4} : Finset ℕ) ∧ zerosPrimeGap n % 6 = c) :=
  ⟨zero_reconstructed_family_classifier_eq C,
    zero_reconstructed_order_constructor_eq Osucc,
    zero_reconstructed_families_eq⟩

/-! ## §4 — H1 réfutée : aucune propriété grammaticale ne sépare les deux membres

La paire réfléchie possède bien deux membres distincts hors de la ligne critique
(`reflectedPair_left_ne_right`) et leurs entrées individuelles diffèrent
(`offline_member_gives_labelled_table_entry_defect`). Le théorème suivant montre que
cette distinction ne franchit jamais la frontière vers la grammaire produite.
-/

/-- **(G11) H1 RÉFUTÉE — la grammaire reconstruite ne sépare pas les deux membres.**
Pour toute propriété `P` d'un objet dérivé quelconque de l'histoire reconstruite, la
valeur de vérité est la même sur les deux membres de la paire réfléchie, y compris
hors de la ligne critique où ces deux membres sont prouvés distincts.

La preuve est `Iff.rfl` : c'est précisément le contenu mathématique de la réfutation.
L'objet grammatical ne prend pas le membre en argument, donc aucune duplication de
lignes ne peut produire deux occurrences grammaticales distinctes à un même rang. La
duplication reste confinée à l'entrée individuelle, qui n'est pas un objet
grammatical. -/
theorem no_grammatical_property_separates_reflected_pair
    {α : Type} (F : (ℕ → ℕ) → (ℕ → ℕ) → α) (P : α → Prop)
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (_hoff : (ρ : ℂ).re ≠ 1 / 2) :
    ((fun _ : {ρ : ℂ // IsNontrivialZetaZero ρ} =>
          P (F zerosPrimePosition zerosPrimeGap)) (reflectedPairLeft ρ)
      ↔ (fun _ : {ρ : ℂ // IsNontrivialZetaZero ρ} =>
          P (F zerosPrimePosition zerosPrimeGap)) (reflectedPairRight ρ)) :=
  Iff.rfl

/-- **(G12) Dichotomie exacte — la différence propre reste hors de la grammaire.**
Composition terminale, dans un seul énoncé, de ce que le membre hors ligne produit
réellement et de ce qu'il ne produit pas :

* les deux membres sont distincts ;
* il existe une colonne première exacte où leurs ENTRÉES individuelles diffèrent ;
* et pourtant tout objet dérivé de l'histoire reconstruite est identique à l'objet
  premier canonique.

C'est la forme exacte de la réfutation de la route : la différence propre existe, mais
elle vit strictement du côté de l'entrée individuelle, jamais du côté de la
transition, du pattern, de la famille, du bord ou de l'ordre. -/
theorem offline_difference_stays_outside_the_grammar
    {α : Type} (F : (ℕ → ℕ) → (ℕ → ℕ) → α)
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (hre0 : 0 < (ρ : ℂ).re) (hre1 : (ρ : ℂ).re < 1) (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    reflectConjZero ρ ≠ ρ
    ∧ (∃ n : ℕ,
        constellationRefinementEntry n (ρ, 0)
          ≠ constellationRefinementEntry n (reflectConjZero ρ, 0))
    ∧ F zerosPrimePosition zerosPrimeGap = F p gnat := by
  obtain ⟨hne, n, _hdef, hentry⟩ :=
    offline_member_gives_labelled_table_entry_defect hre0 hre1 hoff
  exact ⟨hne, ⟨n, hentry⟩, zero_reconstructed_any_derived_object_eq F⟩

/-! ## §5 — Décision terminale du verrou 2, route grammaticale

```text
GRAMMATICAL_ROUTE_FOR_LOCK_2 = CLOSED_NEGATIVELY
```

(G4) montre que toute obligation de la forme demandée par le verrou 2 est équivalente
à RH. Une route dont la première signature manquante est RH elle-même ne fournit
aucune réduction. La route grammaticale est donc close négativement, à portée exacte :

* elle est close pour TOUT constructeur déterministe `F` de l'histoire reconstruite ;
* elle est close pour TOUT défaut candidat `D` interdit par une loi première ;
* elle n'est PAS close pour les objets qui ne sont pas des fonctions de l'histoire
  reconstruite — hauteurs, écarts de hauteur, entrées individuelles — mais ceux-ci ne
  sont pas des objets grammaticaux et aucune loi première ne les contraint.

L'obligation mathématique terminale réellement restante n'est donc pas grammaticale.
-/

/-- **(G13) Énoncé récapitulatif de la clôture négative.** Pour tout constructeur
déterministe et tout défaut candidat interdit par une loi première, l'implication du
verrou 2 est équivalente à RH ET l'objet reconstruit est inconditionnellement égal à
l'objet premier. Aucune des deux composantes ne dépend du choix de `F` ou de `D`. -/
theorem lock_two_grammatical_route_closed_negatively
    {α : Type} (F : (ℕ → ℕ) → (ℕ → ℕ) → α) (D : α → Prop)
    (hprime : ¬ D (F p gnat)) :
    (F zerosPrimePosition zerosPrimeGap = F p gnat)
    ∧ ((∀ ρ : {ρ : ℂ // IsNontrivialZetaZero ρ},
            (ρ : ℂ).re ≠ 1 / 2 → D (F zerosPrimePosition zerosPrimeGap))
          ↔ (∀ ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}, (ρ : ℂ).re = 1 / 2)) :=
  ⟨zero_reconstructed_any_derived_object_eq F,
    offline_grammatical_defect_is_exactly_rh F D hprime⟩

end RhGap

end
