/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Claude Opus 5
-/
import RhGapCriterion.Round26B4GrammarSpectralSectors

/-!
# Tour 10E — vacuité certifiée de l'interface des secteurs grammaticaux

## Objet sémantique réalisé

Le **rôle** d'un secteur de la grammaire. Ce fichier prouve que l'interface actuelle ne
contraint AUCUN rôle : elle est habitable par un objet arithmétiquement absurde.

## Ce que ce fichier prouve (NÉGATIF de portée exacte)

La structure `GrammarSectorMeromorphicFamilyAt` porte le champ `agreesOnRightHalfPlane` comme
une simple donnée `Prop`, jamais requise. Conséquence prouvée ici :

* `grammarSectorFamily_admits_arithmetically_empty_witness` — la famille est habitable par un
  témoin où TOUT le résidu est concentré sur `tau11`, les trois autres secteurs étant
  identiquement nuls. Configuration arithmétiquement absurde, que l'interface accepte ;
* `globalCoord_does_not_bound_sectorEnergy` et `grammarSectorFamily_sectorEnergy_unbounded` —
  la coordonnée globale ne borne pas l'énergie de secteur, qui est non bornée sur la famille.

**Conséquence normative** : tout théorème de la forme
`(F : GrammarSectorMeromorphicFamilyAt ρ) → …` est non vide mais ne porte AUCUNE information
sur la grammaire réelle. L'organe doit être construit avant de pouvoir mordre.

Contenu **DÉPLACÉ** (non dupliqué) depuis
`Round26B4TerminalArithmeticClosurePrototype.lean`. Inconditionnel, zéro `sorry`, zéro
`admit`, aucun nouvel axiome.
-/

noncomputable section

open Finset Filter Complex Asymptotics MeasureTheory
open scoped BigOperators Topology

namespace RhGap

/-! ## §26.5 — Certification du défaut d'interface des secteurs grammaticaux

Raisonnement sémantique (maître §26.4-§26.5) : la couche spectrale NOMME les quatre secteurs
de la grammaire mais n'exige rien qui les rattache à l'arithmétique — le champ
`agreesOnRightHalfPlane` est un `Prop` porté comme donnée, jamais requis.

Traduction mathématique, prouvée ci-dessous : la famille est habitable par un objet où TOUT
le résidu est concentré sur `tau11` et les trois autres secteurs sont identiquement nuls.
Configuration arithmétiquement absurde, que l'interface accepte.

Conséquence : tout théorème de la forme `(F : GrammarSectorMeromorphicFamilyAt ρ) → …` est
non vide mais ne porte AUCUNE information sur la grammaire réelle. L'organe doit être
construit avant de pouvoir mordre. -/

noncomputable def sectorSimplePole (c ρ : ℂ) : ℂ → ℂ := fun s => c / (s - ρ)

theorem sectorSimplePole_meromorphicAt (c ρ : ℂ) :
    MeromorphicAt (sectorSimplePole c ρ) ρ := by
  unfold sectorSimplePole
  exact (analyticAt_const (v := c)).meromorphicAt.div
    ((analyticAt_id.sub analyticAt_const).meromorphicAt)

theorem residue_sectorSimplePole (c ρ : ℂ) : residue (sectorSimplePole c ρ) ρ = c := by
  unfold residue sectorSimplePole
  refine Filter.Tendsto.limUnder_eq ?_
  have heq : (fun z : ℂ => (z - ρ) * (c / (z - ρ)))
      =ᶠ[nhdsWithin ρ {ρ}ᶜ] (fun _ : ℂ => c) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hne : z - ρ ≠ 0 := sub_ne_zero.mpr hz
    field_simp
  exact Filter.Tendsto.congr' heq.symm tendsto_const_nhds

theorem residue_const_zero (ρ : ℂ) : residue (fun _ : ℂ => (0 : ℂ)) ρ = 0 := by
  unfold residue
  refine Filter.Tendsto.limUnder_eq ?_
  simpa using (tendsto_const_nhds : Filter.Tendsto (fun _ : ℂ => (0 : ℂ)) _ (nhds 0))

theorem sum_transform6_expand (f : Transform6 → ℂ) :
    ∑ τ : Transform6, f τ
      = f Transform6.tau11 + f Transform6.tau15
        + f Transform6.tau51 + f Transform6.tau55 := by
  show f Transform6.tau11 + (f Transform6.tau15
      + (f Transform6.tau51 + (f Transform6.tau55 + 0))) = _
  ring

/-- **Le témoin arithmétiquement vide.** Tout le résidu sur `tau11`, zéro ailleurs. -/
noncomputable def emptyGrammarSectorFamily (ρ : ℂ) : GrammarSectorMeromorphicFamilyAt ρ where
  sector := fun τ =>
    match τ with
    | Transform6.tau11 =>
        { continuation := sectorSimplePole (explicitNonzeroScaleFourResidue ρ) ρ
          meromorphicAt := sectorSimplePole_meromorphicAt _ _
          agreesOnRightHalfPlane := True }
    | _ =>
        { continuation := fun _ => 0
          meromorphicAt := (analyticAt_const).meromorphicAt
          agreesOnRightHalfPlane := True }
  residue_sum_eq_global := by
    have h11 : residue (sectorSimplePole (explicitNonzeroScaleFourResidue ρ) ρ) ρ
        = explicitNonzeroScaleFourResidue ρ := residue_sectorSimplePole _ _
    have h0 := residue_const_zero ρ
    rw [sum_transform6_expand]
    simp [h11, h0]

/-- **Conséquence certifiée.** L'interface est habitée, donc les théorèmes de la couche
spectrale ne sont pas vides — mais elle l'est par un objet où trois des quatre secteurs de
la grammaire sont identiquement nuls. Aucune hypothèse `F` ne porte donc d'information
arithmétique sur la grammaire réelle. -/
theorem grammarSectorFamily_admits_arithmetically_empty_witness (ρ : ℂ) :
    Nonempty (GrammarSectorMeromorphicFamilyAt ρ) :=
  ⟨emptyGrammarSectorFamily ρ⟩

/-! ## §26.5bis — Défaut FORT de l'interface : la donnée globale ne contrôle rien

Le témoin vide du checkpoint 31 établit seulement que le TYPE n'entraîne pas l'ancrage
arithmétique. Il n'établit PAS que les théorèmes universels en `F` soient vides : ceux-ci
restent valides et s'appliqueront aux secteurs réels une fois construits.

Le défaut décisif est prouvé ici, strictement plus fort : à résidu global canonique FIXÉ,
l'énergie sectorielle d'une famille légitime peut dépasser toute borne. Comme
`grammarZeroModeEnergy ρ v U = grammarResidueEnergy v * exp(2*(ρ.re-1/2)*U)`, l'énergie
grammaticale est donc elle aussi non bornée à donnée globale fixée.

Conséquence : AUCUN projecteur borné de la donnée globale vers l'énergie sectorielle ne peut
exister pour cette interface. Cette étape, envisagée comme prochaine, est réfutée. -/

theorem sum_transform6_expand_real (f : Transform6 → ℝ) :
    ∑ τ : Transform6, f τ
      = f Transform6.tau11 + f Transform6.tau15
        + f Transform6.tau51 + f Transform6.tau55 := by
  show f Transform6.tau11 + (f Transform6.tau15
      + (f Transform6.tau51 + (f Transform6.tau55 + 0))) = _
  ring

/-- Vecteur sectoriel de somme `c`, d'énergie au moins `t²`. -/
noncomputable def spreadSectorVector (c : ℂ) (t : ℝ) : Transform6 → ℂ := fun τ =>
  match τ with
  | Transform6.tau11 => c + (t : ℂ)
  | Transform6.tau15 => -(t : ℂ)
  | _ => 0

theorem spreadSectorVector_globalCoord (c : ℂ) (t : ℝ) :
    sectorGlobalCoord (spreadSectorVector c t) = c := by
  unfold sectorGlobalCoord spreadSectorVector
  ring

theorem spreadSectorVector_energy_ge (c : ℂ) (t : ℝ) :
    t ^ 2 ≤ grammarResidueEnergy (spreadSectorVector c t) := by
  unfold grammarResidueEnergy
  rw [sum_transform6_expand_real]
  have hnorm : ‖(-(t : ℂ))‖ ^ 2 = t ^ 2 := by
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp only [spreadSectorVector, norm_zero]
  rw [hnorm]
  nlinarith [sq_nonneg ‖c + (t : ℂ)‖]

/-- **Défaut fort, niveau vecteur.** -/
theorem globalCoord_does_not_bound_sectorEnergy (c : ℂ) (M : ℝ) :
    ∃ v : Transform6 → ℂ,
      sectorGlobalCoord v = c ∧ M ≤ grammarResidueEnergy v := by
  refine ⟨spreadSectorVector c (max M 1), spreadSectorVector_globalCoord c _, ?_⟩
  have h := spreadSectorVector_energy_ge c (max M 1)
  have h1 : (1:ℝ) ≤ max M 1 := le_max_right _ _
  have hM : M ≤ max M 1 := le_max_left _ _
  nlinarith [h, h1, hM]

/-- La famille correspondante : deux pôles simples opposés, deux secteurs nuls. -/
noncomputable def spreadSectorFamily (ρ : ℂ) (t : ℝ) :
    GrammarSectorMeromorphicFamilyAt ρ where
  sector := fun τ =>
    match τ with
    | Transform6.tau11 =>
        { continuation :=
            sectorSimplePole (explicitNonzeroScaleFourResidue ρ + (t : ℂ)) ρ
          meromorphicAt := sectorSimplePole_meromorphicAt _ _
          agreesOnRightHalfPlane := True }
    | Transform6.tau15 =>
        { continuation := sectorSimplePole (-(t : ℂ)) ρ
          meromorphicAt := sectorSimplePole_meromorphicAt _ _
          agreesOnRightHalfPlane := True }
    | _ =>
        { continuation := fun _ => 0
          meromorphicAt := (analyticAt_const).meromorphicAt
          agreesOnRightHalfPlane := True }
  residue_sum_eq_global := by
    rw [sum_transform6_expand]
    simp only [residue_sectorSimplePole, residue_const_zero]
    ring

theorem spreadSectorFamily_residue (ρ : ℂ) (t : ℝ) :
    grammarSpectralResidue (spreadSectorFamily ρ t)
      = spreadSectorVector (explicitNonzeroScaleFourResidue ρ) t := by
  funext τ
  cases τ <;>
    simp [grammarSpectralResidue, grammarSectorResidue, spreadSectorFamily,
      spreadSectorVector, residue_sectorSimplePole, residue_const_zero]

/-- **Défaut fort, niveau FAMILLE.** À résidu global canonique inchangé, l'énergie
sectorielle d'une famille légitime peut dépasser toute borne. -/
theorem grammarSectorFamily_sectorEnergy_unbounded (ρ : ℂ) (M : ℝ) :
    ∃ F : GrammarSectorMeromorphicFamilyAt ρ,
      M ≤ grammarResidueEnergy (grammarSpectralResidue F) := by
  refine ⟨spreadSectorFamily ρ (max M 1), ?_⟩
  rw [spreadSectorFamily_residue]
  have h := spreadSectorVector_energy_ge (explicitNonzeroScaleFourResidue ρ) (max M 1)
  have h1 : (1:ℝ) ≤ max M 1 := le_max_right _ _
  have hM : M ≤ max M 1 := le_max_left _ _
  nlinarith [h, h1, hM]


/-! ## Axiom audit -/

end RhGap

/-!
## Audit d'axiomes — Tour 10E
-/

#print axioms RhGap.grammarSectorFamily_admits_arithmetically_empty_witness
#print axioms RhGap.globalCoord_does_not_bound_sectorEnergy
#print axioms RhGap.grammarSectorFamily_sectorEnergy_unbounded
