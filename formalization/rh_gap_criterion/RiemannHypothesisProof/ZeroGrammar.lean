/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
# GRAMMAIRE INTERNE RÉELLE DES VRAIS ZÉROS

Autorité : `docs/RH_STRATEGIE_SEMANTIQUE.md` §§11–13, §§20–21, §§25–27.

`ZeroGrammar` est exactement le `ZeroConstellationGrammarBlock` canonique construit depuis
`canonicalZetaZeroSource`.  Ce fichier ne redéfinit aucune transition, aucun pattern, aucune
famille et aucun ordre.  En particulier :

* `FamilyForZero` n'est jamais le quartet fonctionnel ;
* un gap GZ n'est jamais une différence ad hoc entre deux arguments arbitraires ;
* la collision OFF est l'entrée réelle `0` de la constellation ordonnée ;
* GZ reste distinct de `EncZ` et de la grammaire première `M`.
-/
import RiemannHypothesisProof.ZeroSymmetries
import RhGapCriterion.ScientificRebuild20260829.ActualFiberedGrammar
import RhGapCriterion.ScientificRebuild20260829.SameEventSingletonPassage

noncomputable section

namespace RiemannHypothesisProof

/-- La source complète n'est pas reconstruite ici : c'est la source canonique déjà utilisée
par le corpus zéro→premier. -/
abbrev CompleteNonTrivialZeroSource := RhGap.canonicalZetaZeroSource

/-- Le type public de la grammaire des zéros EST l'objet canonique existant. -/
abbrev ZeroGrammar := RhGap.ZeroConstellationGrammarBlock

/-- GZ complet à la coupure `T`, sans proxy premier. -/
noncomputable def ZeroGrammarAt (T : ℝ) : ZeroGrammar :=
  RhGap.ScientificRebuild20260829.actualZeroGrammar T

/-- Fenêtre GZ canonique. -/
noncomputable def ZeroGrammarWindow (T : ℝ) (start length : ℕ) : ZeroGrammar :=
  RhGap.zeroConstellationGrammarBlockOf RhGap.canonicalZetaZeroSource T start length

/-- Projections publiques : ce sont littéralement les champs du GZ canonique. -/
noncomputable def ZeroMembers (T : ℝ) : List ℂ := (ZeroGrammarAt T).members
noncomputable def ZeroHeights (T : ℝ) : List ℝ := (ZeroGrammarAt T).heights
noncomputable def ZeroMultiplicities (T : ℝ) : List ℕ := (ZeroGrammarAt T).multiplicities
noncomputable def ZeroSymmetries (T : ℝ) : List ℂ := (ZeroGrammarAt T).symmetries
noncomputable def GapForZero (T : ℝ) : List ℝ := (ZeroGrammarAt T).gaps
noncomputable def TransitionForZero (T : ℝ) := (ZeroGrammarAt T).transitions
noncomputable def PatternForZero (T : ℝ) := (ZeroGrammarAt T).pattern
noncomputable def FamilyForZero (T : ℝ) := (ZeroGrammarAt T).family
noncomputable def EntryForZero (T : ℝ) := (ZeroGrammarAt T).entry
noncomputable def ExitForZero (T : ℝ) := (ZeroGrammarAt T).exitMember
noncomputable def OrderForZero (T : ℝ) := (ZeroGrammarAt T).memberOrder
noncomputable def TransitionOrderForZero (T : ℝ) := (ZeroGrammarAt T).transitionOrder
noncomputable def PatternOrderForZero (T : ℝ) := (ZeroGrammarAt T).patternOrder
noncomputable def FamilyOrderForZero (T : ℝ) := (ZeroGrammarAt T).familyOrder

/-- Les gaps publics sont exactement les écarts réels de la constellation ordonnée. -/
theorem GapForZero_eq_constellationGaps (T : ℝ) :
    GapForZero T = RhGap.constellationGaps T := by
  exact RhGap.ScientificRebuild20260829.actualZeroGrammar_gaps_eq_constellationGaps T

/-- Les membres publics sont exactement les vrais représentants ordonnés. -/
theorem ZeroMembers_eq_orderedPositiveRepresentatives (T : ℝ) :
    ZeroMembers T =
      (RhGap.orderedPositiveRepresentatives T).map (fun z => (z : ℂ)) := by
  exact RhGap.ScientificRebuild20260829.actualZeroGrammar_members_eq_ordered T

/-- La vraie lecture positionnelle d'un gap GZ. -/
noncomputable def ZeroGapAt (T : ℝ) (i : ℕ) : Option ℝ :=
  RhGap.orderedInternalGapWithNext T i

/-- Un OFF positif produit un passage GZ réel nul dans la fibre de hauteur du membre et de son
vrai miroir.  Aucun objet premier n'intervient dans ce théorème. -/
theorem NonCentralFunctionalMirrorCreatesZeroHeightGap
    (T : ℝ) (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (hmem : rho ∈ RhGap.positiveRepresentatives T)
    (hoff : (rho : ℂ).re ≠ 1 / 2) :
    ∃ P : RhGap.ScientificRebuild20260829.MirrorFiberPassageWitness T rho,
      ZeroGapAt T P.gapIndex = some 0 := by
  obtain ⟨P⟩ :=
    RhGap.ScientificRebuild20260829.mirrorFiberPassageWitness_exists T rho hmem hoff
  exact ⟨P, P.orderedGap_eq_zero⟩

/-- Forme champ `gaps` : le passage nul est effectivement une entrée du GZ canonique. -/
theorem NonCentralFunctionalMirrorCreatesActualGZGap
    (T : ℝ) (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (hmem : rho ∈ RhGap.positiveRepresentatives T)
    (hoff : (rho : ℂ).re ≠ 1 / 2) :
    ∃ i : ℕ, ∃ hi : i < (GapForZero T).length, (GapForZero T)[i]'hi = 0 := by
  obtain ⟨P, hP⟩ := NonCentralFunctionalMirrorCreatesZeroHeightGap T rho hmem hoff
  have hi : P.gapIndex < (RhGap.constellationGaps T).length := P.gapIndex_lt_GZ
  have hread := RhGap.constellationGaps_getElem_eq_orderedInternalGapWithNext T P.gapIndex hi
  have hP' : RhGap.orderedInternalGapWithNext T P.gapIndex = some 0 := by
    simpa [ZeroGapAt] using hP
  have hz : (RhGap.constellationGaps T)[P.gapIndex]'hi = 0 := by
    rw [hP'] at hread
    exact Option.some.inj hread.symm
  rw [GapForZero_eq_constellationGaps]
  exact ⟨P.gapIndex, hi, hz⟩

/-- La conclusion propre du maître.  Ce n'est jamais une prémisse d'un theorem terminal. -/
def ZeroNonTrivialIsCentral : Prop :=
  ∀ rho : ℂ, ZeroNonTrivial rho → BetaForZero rho = 1 / 2

end RiemannHypothesisProof
