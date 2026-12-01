/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
# MÊME PASSAGE GRAMMATICAL — COMPOSITION CANONIQUE

Autorité : `docs/RH_STRATEGIE_SEMANTIQUE.md` →
`docs/RH_STRATEGIE_MATHEMATIQUE.md` → `docs/RH_LEAN_DEMONSTRATION.md`.

Ce module réexpose sous le vocabulaire actif les faits déjà démontrés sur UN même membre OFF :

* le vrai passage GZ produit par le miroir est une entrée nulle ;
* le contexte même-événement conserve le membre et son miroir ;
* les vrais contacts relisent exactement l'identité du membre ;
* le canal von Mangoldt reconstruit le gap premier canonique de la même place ;
* cette place première est strictement positive.

Les anciens objets `Fiber`, `Raccord`, `Weld`, etc. ne sont utilisés qu'à l'intérieur des corps de
preuve. Ils ne deviennent pas une seconde ontologie publique.

Ce fichier n'ajoute aucune hypothèse de nullité, aucune égalité numérique `DeltaGamma = Deltap`,
aucune injectivité membre→pivot et aucune prémisse équivalente à RH.
-/
import RiemannHypothesisProof.HarmonicTower
import RiemannHypothesisProof.PrimeEnvironment
import RiemannHypothesisProof.PrimeGrammarStrictPositivity
import RiemannHypothesisProof.PrimeHistoryFromZeros
import RiemannHypothesisProof.Universalisation
import RhGapCriterion.ScientificRebuild20260829.MirrorGapEventConstruction
import RhGapCriterion.ScientificRebuild20260829.ActualFiberedGrammar

noncomputable section

namespace RiemannHypothesisProof

/-- Un passage réel de la grammaire zéro est seulement un index correctement borné dans le champ
canonique `GapForZero T`. Il ne contient aucune donnée première. -/
structure ZeroGrammarPassage (T : ℝ) where
  index : ℕ
  index_lt : index < (GapForZero T).length

namespace ZeroGrammarPassage

/-- Valeur réelle du passage dans GZ. -/
def gap {T : ℝ} (E : ZeroGrammarPassage T) : ℝ :=
  (GapForZero T)[E.index]'E.index_lt

/-- Propriété grammaticale de nullité côté GZ. -/
def IsNull {T : ℝ} (E : ZeroGrammarPassage T) : Prop := E.gap = 0

end ZeroGrammarPassage

/-- OFF produit réellement un passage nul dans le GZ canonique. Le type historique utilisé dans
la preuve d'existence est totalement caché de l'énoncé public. -/
theorem NonCentralFunctionalMirrorCreatesActualZeroGrammarNullPassage
    (T : ℝ) (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (hmem : rho ∈ RhGap.positiveRepresentatives T)
    (hoff : (rho : ℂ).re ≠ 1 / 2) :
    ∃ E : ZeroGrammarPassage T, E.IsNull := by
  obtain ⟨i, hi, hz⟩ :=
    NonCentralFunctionalMirrorCreatesActualGZGap T rho hmem hoff
  exact ⟨⟨i, hi⟩, hz⟩

/-- Forme positionnelle : le passage OFF réel est également lisible par `ZeroGapAt`. -/
theorem NonCentralFunctionalMirrorCreatesActualZeroGapReadout
    (T : ℝ) (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (hmem : rho ∈ RhGap.positiveRepresentatives T)
    (hoff : (rho : ℂ).re ≠ 1 / 2) :
    ∃ i : ℕ, ZeroGapAt T i = some 0 := by
  obtain ⟨P⟩ := NonCentralFunctionalMirrorCreatesZeroHeightGap T rho hmem hoff
  exact ⟨P.gapIndex, P.orderedGap_eq_zero⟩

/-- Les données même-événement déjà construites donnent simultanément le vrai passage zéro nul
et une place de l'histoire première dont le gap canonique est strictement positif. Les deux
indices restent dans leurs histoires respectives ; aucune égalité de rang n'est affirmée. -/
theorem NonCentralMirrorHasActualNullZeroPassageAndPositivePrimePlace
    (T : ℝ) (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (hmem : rho ∈ RhGap.positiveRepresentatives T)
    (hoff : (rho : ℂ).re ≠ 1 / 2) :
    ∃ zeroIndex primeIndex : ℕ,
      ZeroGapAt T zeroIndex = some 0 ∧
      GapForPrimeFromZeros primeIndex = GapForPrime primeIndex ∧
      0 < GapForPrime primeIndex := by
  obtain ⟨E⟩ :=
    RhGap.ScientificRebuild20260829.fiberedMirrorGapEntry_exists T rho hmem hoff
  refine ⟨E.zeroGapIndex, E.primeGapIndex, ?_, ?_, ?_⟩
  · exact E.zeroGap
  · exact ZerosReconstructGapForPrime E.primeGapIndex
  · exact GapForPrime_pos E.primeGapIndex

/-- Sur le même contexte construit, les contacts tangentiels relisent exactement Beta et Gamma
du membre fourni. C'est la forme membre-sensible du transport, sans sélecteur public. -/
theorem NonCentralMirrorSameEventContactsRecoverMember
    (T : ℝ) (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (hmem : rho ∈ RhGap.positiveRepresentatives T)
    (hoff : (rho : ℂ).re ≠ 1 / 2) :
    ∃ (C : ContactPairForZero) (stage : ℕ),
      1 ≤ stage ∧
      BetaFromContacts C stage = (rho : ℂ).re ∧
      GammaFromContacts C stage = (rho : ℂ).im := by
  obtain ⟨E⟩ :=
    RhGap.ScientificRebuild20260829.fiberedMirrorGapEntry_exists T rho hmem hoff
  let C : ContactPairForZero :=
    (RhGap.trueZeroTangentContact rho E.contactIndex,
      RhGap.trueZeroTangentStageRight rho E.contactIndex E.stage)
  have hrec := E.contact_pair_recovers_member
  refine ⟨C, E.stage, E.stage_pos, ?_, ?_⟩
  · simpa [C, BetaFromContacts] using hrec.1
  · simpa [C, GammaFromContacts] using hrec.2

/-- Le même événement porte l'égalité exacte entre le gap premier reconstruit depuis les zéros et
le gap premier canonique. Ceci est la rigidité von Mangoldt locale, pas un transfert du gap GZ. -/
theorem NonCentralMirrorSameEventVonMangoldtGapLock
    (T : ℝ) (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (hmem : rho ∈ RhGap.positiveRepresentatives T)
    (hoff : (rho : ℂ).re ≠ 1 / 2) :
    ∃ primeIndex : ℕ,
      GapForPrimeFromZeros primeIndex = GapForPrime primeIndex ∧
      0 < GapForPrimeFromZeros primeIndex := by
  obtain ⟨E⟩ :=
    RhGap.ScientificRebuild20260829.fiberedMirrorGapEntry_exists T rho hmem hoff
  refine ⟨E.primeGapIndex, ZerosReconstructGapForPrime E.primeGapIndex, ?_⟩
  exact PrimeHistoryFromZerosInheritsStrictPositivity E.primeGapIndex

/-- EncZ=M est verrouillé sur le bloc même-événement construit. L'énoncé n'expose pas le type
historique du contexte. -/
theorem NonCentralMirrorSameEventPrimeGrammarIsCanonical
    (T : ℝ) (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (hmem : rho ∈ RhGap.positiveRepresentatives T)
    (hoff : (rho : ℂ).re ≠ 1 / 2) :
    ∃ n k : ℕ, PrimeGrammarFromZeros n k = PrimeGrammarAt n k := by
  obtain ⟨E⟩ :=
    RhGap.ScientificRebuild20260829.fiberedMirrorGapEntry_exists T rho hmem hoff
  exact ⟨E.event.block.pStart, E.event.block.pLen,
    ZerosReconstructWholePrimeGrammar E.event.block.pStart E.event.block.pLen⟩

/--
Frontière formelle exacte du terminal : si la propriété grammaticale "ce même passage est nul"
est conservée par la représentation même-événement, la positivité première donne immédiatement
la contradiction. Ce théorème ne reçoit pas cette propriété comme un champ d'un objet et ne la
prétend pas déjà prouvée.
-/
theorem False_of_SamePassageNullityFidelity
    {T : ℝ} {rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}}
    (E : RhGap.ScientificRebuild20260829.FiberedMirrorGapEntry T rho)
    (hfid : E.ZeroEntryIsNull ↔ E.PrimeEntryIsNull) : False :=
  E.false_of_fiberedGapNullityFidelity hfid

/-- Nom canonique de la loi terminale à DERIVER par composition. Le corps est seulement un alias
transparent vers la proposition interne existante ; aucune preuve n'est introduite ici. -/
def SamePassageGrammaticalRelationIsPreserved : Prop :=
  RhGap.ScientificRebuild20260829.FiberedMZEqM

/-- Si la composition même-passage est fournie, tout zéro non trivial est central. -/
theorem ZeroNonTrivialIsCentral_of_SamePassageGrammaticalRelationIsPreserved
    (H : SamePassageGrammaticalRelationIsPreserved) : ZeroNonTrivialIsCentral := by
  intro rho hrho
  have hRH : RiemannHypothesis :=
    RhGap.ScientificRebuild20260829.riemannHypothesis_of_fiberedMZEqM H
  exact hRH rho hrho.isZero hrho.notZeroTrivial hrho.ne_one

/-- Pont terminal vers l'énoncé Mathlib, conditionnel exactement sur la composition même-passage. -/
theorem RiemannHypothesis_of_SamePassageGrammaticalRelationIsPreserved
    (H : SamePassageGrammaticalRelationIsPreserved) : RiemannHypothesis :=
  riemannHypothesis_of_ZeroNonTrivialIsCentral
    (ZeroNonTrivialIsCentral_of_SamePassageGrammaticalRelationIsPreserved H)

/-!
Audit de force : la proposition précédente ne doit jamais être utilisée comme une prémisse
"gratuite". Sous RH elle est vacuement vraie, puisqu'il n'existe aucun membre OFF. Cette direction
sert uniquement à vérifier qu'un futur constructeur ne cache pas RH dans ses arguments.
-/
theorem SamePassageGrammaticalRelationIsPreserved_of_RiemannHypothesis
    (hRH : RiemannHypothesis) : SamePassageGrammaticalRelationIsPreserved := by
  intro T rho hmem hoff
  have hhalf : (rho : ℂ).re = 1 / 2 :=
    hRH (rho : ℂ) rho.property.1 rho.property.2.1 rho.property.2.2
  exact (hoff hhalf).elim

/-- Certificat de force, non utilisé dans la preuve terminale. -/
theorem SamePassageGrammaticalRelationIsPreserved_iff_RiemannHypothesis :
    SamePassageGrammaticalRelationIsPreserved ↔ RiemannHypothesis :=
  ⟨RiemannHypothesis_of_SamePassageGrammaticalRelationIsPreserved,
    SamePassageGrammaticalRelationIsPreserved_of_RiemannHypothesis⟩

end RiemannHypothesisProof
