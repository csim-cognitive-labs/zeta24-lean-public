/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Anthropic
-/
import RhGapCriterion.ZeroPrimeGrammarCapture

/-!
# Round 27-A — contexte zéro local réel et défaut canonique du couple miroir

Ce module ouvre la réimplémentation sémantique → mathématique → Lean. Il implémente
exactement les §§24–35 de `docs/RH_STRATEGIE_SEMANTIQUE.md`.

## Défaut réparé (audit A)

`Round26FR.carrier_pair_localizes_captured_true_pair` ne prouvait que l'appartenance du vrai
couple à `zeroHeightFinset P.capture.source T`, c'est-à-dire à la TRANCHE GLOBALE de hauteur,
et non au contexte local effectivement utilisé. La fenêtre de rang `(n,k)` de
`zeroConstellationGrammarBlockOf` ne possède aucun théorème d'appartenance pour un zéro
arbitraire : rien ne dit qu'un vrai zéro quelconque est le membre de rang `2` de la vue
ordonnée.

La réparation ne consiste pas à ajouter une hypothèse, mais à choisir le contexte local que la
sémantique demande réellement. Le §25 dit : « Deux membres distincts peuvent partager la même
hauteur. Cette situation devient essentielle dans le couple miroir. » Le contexte local du
couple est donc la **fibre de hauteur de la constellation**, pas une fenêtre de rang.
L'appartenance des deux membres y est alors un THÉORÈME, non un vœu.

## Défaut réparé (audit F)

Le dépôt possédait des détecteurs de collision côté constellation et des détecteurs radiaux
côté opérateur, mais aucun objet commun. `MirrorPairDefect` est cet objet. Il porte le vrai
couple, la **différence propre** signée (§35) et l'écart vertical, et il en dérive DEUX
projections distinctes :

* la manifestation de constellation — collision/répétition de hauteur (§§31–33) ;
* la manifestation radiale signée `d` / `−d` (§52).

`mirrorPairDefect_projections_never_identified` interdit explicitement l'erreur dénoncée par
l'audit : écart vertical nul et défaut radial ne sont JAMAIS la même valeur dès que le couple
est distinct.

Aucun champ terminal : ni `Re ρ = 1/2`, ni égalité orientée, ni normalité.
-/

open Complex Finset

noncomputable section

namespace RhGap

/-! ## §1 — la fibre de hauteur de la constellation (§25) -/

/-- **La fibre de hauteur de la constellation.** Les membres de la constellation bornée par
`T` qui occupent exactement la hauteur `γ`. C'est le contexte local du §25 : le lieu où deux
membres distincts peuvent se rencontrer. -/
def constellationHeightFiber (S : ZeroSource) (T γ : ℝ) : Finset ℂ :=
  open Classical in
  (zeroHeightFinset S T).filter (fun z => z.im = γ)

theorem mem_constellationHeightFiber {S : ZeroSource} {T γ : ℝ} {z : ℂ} :
    z ∈ constellationHeightFiber S T γ ↔ z ∈ zeroHeightFinset S T ∧ z.im = γ := by
  classical
  simp [constellationHeightFiber]

/-- Lecture canonique de la fibre : vrai zéro non trivial, hauteur bornée, hauteur exacte. -/
theorem mem_constellationHeightFiber_canonical {T γ : ℝ} {z : ℂ} :
    z ∈ constellationHeightFiber canonicalZetaZeroSource T γ ↔
      (IsNontrivialZetaZero z ∧ |z.im| < T) ∧ z.im = γ := by
  rw [mem_constellationHeightFiber, mem_zeroHeightFinset_canonical]

/-- La fibre est incluse dans la tranche de hauteur : le contexte local est bien une portion
de la constellation, jamais un objet extérieur. -/
theorem constellationHeightFiber_subset (S : ZeroSource) (T γ : ℝ) :
    constellationHeightFiber S T γ ⊆ zeroHeightFinset S T := by
  intro z hz
  exact (mem_constellationHeightFiber.mp hz).1

/-! ## §2 — le contexte zéro local (§24, §43) -/

/-- **Le contexte zéro local d'un vrai membre.**

Contrairement à une fenêtre de rang `(n,k)`, ce contexte est déterminé par le membre lui-même :
c'est la fibre de hauteur qui le contient. L'appartenance du membre ET de son miroir y est
donc prouvable sans hypothèse supplémentaire — c'est exactement ce que l'audit A exigeait. -/
structure LocalZeroContext (T : ℝ) where
  /-- Le vrai membre individuel de la constellation. -/
  zero : {z : ℂ // IsNontrivialZetaZero z}
  /-- Il appartient à la constellation bornée par `T`. -/
  height_lt : |(zero : ℂ).im| < T
  /-- Les membres du contexte local. -/
  members : Finset ℂ
  /-- Le contexte local EST la fibre de hauteur du membre. -/
  members_eq : members = constellationHeightFiber canonicalZetaZeroSource T (zero : ℂ).im

/-- Le contexte local canonique d'un vrai membre de la constellation. -/
def canonicalLocalZeroContext {T : ℝ} (ρ : {z : ℂ // IsNontrivialZetaZero z})
    (hT : |(ρ : ℂ).im| < T) : LocalZeroContext T where
  zero := ρ
  height_lt := hT
  members := constellationHeightFiber canonicalZetaZeroSource T (ρ : ℂ).im
  members_eq := rfl

namespace LocalZeroContext

variable {T : ℝ} (L : LocalZeroContext T)

/-- **TEST WINDOW-MEMBERSHIP (1/2).** Le vrai membre appartient RÉELLEMENT au contexte local
effectivement utilisé, pas seulement à la tranche globale de hauteur. -/
theorem zero_mem_members : (L.zero : ℂ) ∈ L.members := by
  rw [L.members_eq, mem_constellationHeightFiber_canonical]
  exact ⟨⟨L.zero.property, L.height_lt⟩, rfl⟩

/-- Le miroir appartient à la même constellation bornée. -/
theorem mirror_height_lt :
    |((reflectConjZero L.zero : {z : ℂ // IsNontrivialZetaZero z}) : ℂ).im| < T := by
  rw [reflectConjZero_im]; exact L.height_lt

/-- **TEST WINDOW-MEMBERSHIP (2/2).** Le partenaire miroir appartient RÉELLEMENT au MÊME
contexte local. C'est la propriété que l'audit A avait déclarée non prouvée. -/
theorem mirror_mem_members :
    ((reflectConjZero L.zero : {z : ℂ // IsNontrivialZetaZero z}) : ℂ) ∈ L.members := by
  rw [L.members_eq, mem_constellationHeightFiber_canonical]
  exact ⟨⟨(reflectConjZero L.zero).property, L.mirror_height_lt⟩, reflectConjZero_im L.zero⟩

/-- Tout membre du contexte local a exactement la hauteur du membre : le contexte est bien une
tranche horizontale de la constellation (§25). -/
theorem mem_members_height {z : ℂ} (hz : z ∈ L.members) : z.im = (L.zero : ℂ).im := by
  rw [L.members_eq, mem_constellationHeightFiber_canonical] at hz
  exact hz.2

/-- Tout membre du contexte local est un vrai zéro non trivial : aucun intrus. -/
theorem mem_members_isZero {z : ℂ} (hz : z ∈ L.members) : IsNontrivialZetaZero z := by
  rw [L.members_eq, mem_constellationHeightFiber_canonical] at hz
  exact hz.1.1

/-- Le contexte local est inclus dans la constellation bornée : provenance collective
conservée (§24). -/
theorem members_subset :
    L.members ⊆ zeroHeightFinset canonicalZetaZeroSource T := by
  rw [L.members_eq]; exact constellationHeightFiber_subset _ _ _

end LocalZeroContext

/-! ## §3 — le couple miroir et sa différence propre (§§29–35) -/

/-- **`MirrorPairDefect` — l'objet commun du couple miroir (§30, §35).**

Champs de DONNÉES uniquement. Il porte le vrai couple, la **différence propre** signée
`radial = Re ρ − 1/2` et l'**écart vertical** `verticalGap`. Ces deux quantités sont des
champs SÉPARÉS et ne sont jamais identifiées : ce sont deux manifestations du même objet.

Aucune conclusion terminale n'y figure : `radial` peut valoir n'importe quel réel. -/
structure MirrorPairDefect where
  /-- Le vrai membre. -/
  zero : {z : ℂ // IsNontrivialZetaZero z}
  /-- Son partenaire miroir réel. -/
  mirror : {z : ℂ // IsNontrivialZetaZero z}
  /-- La différence propre signée du couple (§35). -/
  radial : ℝ
  /-- L'écart vertical interne du couple dans la constellation (§33). -/
  verticalGap : ℝ
  /-- Le miroir est le réfléchi canonique du membre (§29). -/
  mirror_eq : mirror = reflectConjZero zero
  /-- La différence propre est la déviation radiale du membre. -/
  radial_eq : radial = (zero : ℂ).re - 1 / 2
  /-- L'écart vertical est la différence des hauteurs du couple. -/
  verticalGap_eq : verticalGap = (mirror : ℂ).im - (zero : ℂ).im

/-- Le défaut canonique de tout vrai membre. Il existe inconditionnellement : sa seule
existence ne porte donc aucune force terminale. -/
def canonicalMirrorPairDefect (ρ : {z : ℂ // IsNontrivialZetaZero z}) : MirrorPairDefect where
  zero := ρ
  mirror := reflectConjZero ρ
  radial := (ρ : ℂ).re - 1 / 2
  verticalGap := ((reflectConjZero ρ : {z : ℂ // IsNontrivialZetaZero z}) : ℂ).im - (ρ : ℂ).im
  mirror_eq := rfl
  radial_eq := rfl
  verticalGap_eq := rfl

namespace MirrorPairDefect

variable (D : MirrorPairDefect)

/-- **Projection constellation 1 (§31) — collision de hauteur.** Les deux membres du couple
occupent exactement la même hauteur. Inconditionnel. -/
theorem same_height : (D.mirror : ℂ).im = (D.zero : ℂ).im := by
  rw [D.mirror_eq]; exact reflectConjZero_im D.zero

/-- **Projection constellation 2 (§33) — écart vertical interne nul.** -/
theorem verticalGap_eq_zero : D.verticalGap = 0 := by
  rw [D.verticalGap_eq, D.same_height]; ring

/-- **Projection radiale (§52) — déviations opposées.** Le miroir porte exactement la
différence propre opposée. -/
theorem mirror_radial : (D.mirror : ℂ).re - 1 / 2 = -D.radial := by
  rw [D.mirror_eq, reflectConjZero_re, D.radial_eq]; ring

/-- Le couple est distinct exactement lorsque la différence propre est non nulle (§30). -/
theorem distinct_iff_radial_ne_zero :
    (D.mirror : ℂ) ≠ (D.zero : ℂ) ↔ D.radial ≠ 0 := by
  rw [D.mirror_eq, D.radial_eq]
  have hiff : ((reflectConjZero D.zero : {z : ℂ // IsNontrivialZetaZero z}) : ℂ)
      = (D.zero : ℂ) ↔ (D.zero : ℂ).re = 1 / 2 := by
    rw [← Subtype.ext_iff]
    exact reflectConjZero_eq_self_iff
  constructor
  · intro h hd
    exact h (hiff.mpr (by linarith))
  · intro h hEq
    exact h (by have := hiff.mp hEq; linarith)

/-- **INTERDICTION EXPLICITE (audit F).** Écart vertical nul et défaut radial ne sont JAMAIS
la même valeur dès que le couple est distinct. Les deux manifestations sont deux projections
du même objet, elles ne sont pas numériquement identifiées. -/
theorem projections_never_identified (h : D.radial ≠ 0) :
    D.verticalGap = 0 ∧ D.radial ≠ D.verticalGap := by
  refine ⟨D.verticalGap_eq_zero, ?_⟩
  rw [D.verticalGap_eq_zero]
  exact h

/-- **Projection constellation 3 (§32) — répétition de hauteur.** Dans le contexte local, un
couple distinct produit au moins deux membres à la même hauteur. C'est le trouble collectif du
§34, dérivé du défaut et non postulé. -/
theorem two_le_localContext_card {T : ℝ} (L : LocalZeroContext T)
    (hzero : L.zero = D.zero) (h : D.radial ≠ 0) : 2 ≤ L.members.card := by
  classical
  have hz : (D.zero : ℂ) ∈ L.members := by rw [← hzero]; exact L.zero_mem_members
  have hm : (D.mirror : ℂ) ∈ L.members := by
    rw [D.mirror_eq, ← hzero]; exact L.mirror_mem_members
  have hne : (D.mirror : ℂ) ≠ (D.zero : ℂ) := D.distinct_iff_radial_ne_zero.mpr h
  have hsub : ({(D.zero : ℂ), (D.mirror : ℂ)} : Finset ℂ) ⊆ L.members := by
    intro z hzm
    rcases Finset.mem_insert.mp hzm with rfl | hzm'
    · exact hz
    · rw [Finset.mem_singleton] at hzm'; rw [hzm']; exact hm
  have hcard : ({(D.zero : ℂ), (D.mirror : ℂ)} : Finset ℂ).card = 2 := by
    rw [Finset.card_insert_of_notMem (by simpa using hne.symm), Finset.card_singleton]
  calc (2 : ℕ) = ({(D.zero : ℂ), (D.mirror : ℂ)} : Finset ℂ).card := hcard.symm
    _ ≤ L.members.card := Finset.card_le_card hsub

/-- Le couple appartient réellement au contexte local du membre : la persistance part d'une
appartenance prouvée, pas d'une déclaration. -/
theorem pair_mem_localContext {T : ℝ} (L : LocalZeroContext T) (hzero : L.zero = D.zero) :
    (D.zero : ℂ) ∈ L.members ∧ (D.mirror : ℂ) ∈ L.members := by
  refine ⟨by rw [← hzero]; exact L.zero_mem_members, ?_⟩
  rw [D.mirror_eq, ← hzero]; exact L.mirror_mem_members

end MirrorPairDefect

/-- Le défaut canonique existe pour tout vrai membre, sans hypothèse : aucune force
terminale n'est portée par son existence. -/
theorem canonicalMirrorPairDefect_exists (ρ : {z : ℂ // IsNontrivialZetaZero z}) :
    ∃ D : MirrorPairDefect, D.zero = ρ ∧ D.radial = (ρ : ℂ).re - 1 / 2 :=
  ⟨canonicalMirrorPairDefect ρ, rfl, rfl⟩

end RhGap

#check @RhGap.constellationHeightFiber
#check @RhGap.LocalZeroContext.zero_mem_members
#check @RhGap.LocalZeroContext.mirror_mem_members
#check @RhGap.MirrorPairDefect
#check @RhGap.MirrorPairDefect.projections_never_identified
#check @RhGap.MirrorPairDefect.two_le_localContext_card
