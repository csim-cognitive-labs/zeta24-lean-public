/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.Round26ANGrammarRigidityRestoration
import RhGapCriterion.Round26B4OrderedGapPositionInterface
import RhGapCriterion.Round26B4ConstellationPrimeHistoryBridge
import RhGapCriterion.Round26B4GrammarVoiceRow
import RhGapCriterion.ZeroPrimeGrammarCapture

/-!
# Tour 10AO — grammaire zéro-premier couplée, avec rigidités intrinsèques

Ce module remplace l'architecture « deux grammaires libres puis un pont » par un seul
objet couplé dont les lois déjà démontrées sont des champs de preuve obligatoires.

IMPORTANT :

* `ZeroConstellationGrammarBlock`, `zeroMemberState`, `zeroMemberTransition` et
  `zeroFamilyOf` ne sont PAS utilisés comme grammaire dans ce module ;
* les seules données côté zéros reprises sont les primitives canoniques non controversées :
  vrais zéros, ordre, hauteurs, écarts de hauteur et fenêtre ordonnée ;
* le côté premier n'est jamais un `CompleteGrammarBlock` nu : il est emballé avec son
  certificat `GrammarRigid` ;
* le lien zéro → premier est porté par l'encodeur canonique issu du canal complet des zéros ;
* le lien zéro × transition première est porté par la table complexe étiquetée ;
* le lien collectif complet est porté par l'identité exacte
  `tsum_zeroPrimeStepContribution_eq_prime_history_increment`.

Aucune loi nouvelle n'est supposée pour obtenir l'instance canonique. Tous les champs de
preuve sont déchargés par des théorèmes déjà compilés. En particulier, ce module ne pose PAS
comme champ une égalité entre un écart de hauteur et un écart premier : cette égalité n'est
pas démontrée et ne doit pas être injectée artificiellement.

L'objectif de cette reconstruction est de rendre impossible la construction d'un objet
« grammatical » qui oublierait silencieusement les lois connues. Toute future rigidité
croisée devra être ajoutée comme champ de preuve à CET objet et sa construction canonique
devra alors être démontrée.
-/

noncomputable section

open Complex Finset BigOperators

namespace RhGap

/-- Un bloc premier grammatical n'est plus accepté nu : il porte avec lui la preuve qu'il
satisfait les rigidités canoniques déjà démontrées et la preuve qu'il EST le bloc premier
canonique. Ainsi un triplet arbitraire accepté par `completeGrammarBlockOf` ne peut pas être
promu ici sans démontrer les lois. -/
structure RigidPrimeGrammarBlock (n K : ℕ) where
  block : CompleteGrammarBlock n K
  canonical : block = completeGrammarBlockOf piCount p gnat n K
  rigid : GrammarRigid block

/-- Instance canonique du bloc premier rigide. -/
def canonicalRigidPrimeGrammarBlock (n K : ℕ) (hn : 2 ≤ n) :
    RigidPrimeGrammarBlock n K where
  block := completeGrammarBlockOf piCount p gnat n K
  canonical := rfl
  rigid := prime_completeGrammarBlock_rigid n K hn

/-- La rigidité d'un bloc premier rigide est une donnée intrinsèque de l'objet, pas un
théorème extérieur à retrouver après coup. -/
theorem RigidPrimeGrammarBlock.has_rigidity {n K : ℕ}
    (B : RigidPrimeGrammarBlock n K) : GrammarRigid B.block :=
  B.rigid

/-- La classe du gap et la transition du bloc se déterminent mutuellement dans tout bloc
promu comme `RigidPrimeGrammarBlock`. -/
theorem RigidPrimeGrammarBlock.class_projection {n K : ℕ}
    (B : RigidPrimeGrammarBlock n K) (i : Fin K) :
    (B.block.gaps i % 6 = 0 ↔ blockState B.block (i.1 + 1) = blockState B.block i.1) ∧
    (B.block.gaps i % 6 = 2 ↔
      (blockState B.block i.1 = 5 ∧ blockState B.block (i.1 + 1) = 1)) ∧
    (B.block.gaps i % 6 = 4 ↔
      (blockState B.block i.1 = 1 ∧ blockState B.block (i.1 + 1) = 5)) :=
  B.rigid.class_projection i

/--
L'objet grammatical actif : un seul organisme contenant simultanément

* la constellation positive ordonnée et ses hauteurs ;
* ses écarts successifs de hauteur ;
* le bloc premier rigide ;
* la preuve que ce bloc est exactement encodé par le canal COMPLET des vrais zéros ;
* la table zéro × transition première ;
* la pondération grammaticale de chaque cellule ;
* l'identité collective exacte reliant la somme sur tous les zéros à l'incrément de
  l'histoire première.

Les champs `*_eq_*` ne sont pas décoratifs : ils empêchent les composantes de varier
indépendamment. Une instance n'existe que si ces recollements sont prouvés.
-/
structure RigidCoupledZeroPrimeGrammar (T : ℝ) (n K : ℕ) where
  /-- Domaine où les lois de grammaire première sont valides sans cas exceptionnels 2,3. -/
  prime_start_ge_two : 2 ≤ n

  prime : RigidPrimeGrammarBlock n K

  source_encodes_prime :
    encodeZeroGrammar canonicalZetaZeroSource n K = prime.block

  zeroRows : List {ρ : ℂ // IsNontrivialZetaZero ρ}
  zeroRows_eq_canonical : zeroRows = orderedPositiveRepresentatives T

  zeroHeights : List ℝ
  zeroHeights_from_rows : zeroHeights = zeroRows.map zeroHeight

  zeroGaps : List ℝ
  zeroGaps_from_heights :
    zeroGaps = List.zipWith (fun a b => b - a) zeroHeights zeroHeights.tail

  zeroRows_ordered :
    zeroRows.Pairwise
      (fun ρ σ => (ρ : ℂ).im < (σ : ℂ).im ∨
        ((ρ : ℂ).im = (σ : ℂ).im ∧ (ρ : ℂ).re < (σ : ℂ).re))

  zeroGaps_nonneg : ∀ g ∈ zeroGaps, 0 ≤ g

  /-- La vue positionnelle n'est pas un champ indépendant : elle est reliée au même tableau
  de gaps de hauteur de l'objet. -/
  internalGapWithNext : Fin zeroRows.length → Option ℝ
  internalGapWithNext_exact : ∀ r,
    internalGapWithNext r = orderedInternalGapWithNext T r.1
  internalGap_matches_zeroGaps : ∀ r (hr : r.1 < zeroGaps.length),
    internalGapWithNext r = some (zeroGaps[r.1]'hr)

  primeGap : Fin K → ℕ
  primeGap_exact : primeGap = prime.block.gaps

  primeTransition : Fin K → Transform6
  primeTransition_exact : primeTransition = prime.block.transitions

  primePattern : PatternBlock n K
  primePattern_exact : primePattern = prime.block.pattern

  primeFamily : Fin K → ℕ
  primeFamily_exact : primeFamily = prime.block.family

  tableEntry : Fin zeroRows.length → Fin K → ℂ
  tableEntry_exact : ∀ r c,
    tableEntry r c = zeroPrimeStepContribution (zeroRows.get r) n c.1

  weightedEntry : Fin zeroRows.length → Fin K → ℂ
  weightedEntry_exact : ∀ r c,
    weightedEntry r c = (grammarWeight n c.1 : ℂ) * tableEntry r c

  totalColumnBridge : ∀ c : Fin K,
    (∑' ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}, zeroPrimeStepContribution ρ n c.1)
      = (smoothedVonMangoldtSum ((p (n + c.1 + 1) : ℕ) : ℝ)
          - smoothedZeroBackground ((p (n + c.1 + 1) : ℕ) : ℝ))
        - (smoothedVonMangoldtSum ((p (n + c.1) : ℕ) : ℝ)
          - smoothedZeroBackground ((p (n + c.1) : ℕ) : ℝ))

/-- L'instance canonique existe sans aucune hypothèse RH. Toutes les rigidités et tous les
recollements sont fournis par des théorèmes déjà compilés. -/
def canonicalRigidCoupledZeroPrimeGrammar
    (T : ℝ) (n K : ℕ) (hn : 2 ≤ n) : RigidCoupledZeroPrimeGrammar T n K where
  prime_start_ge_two := hn
  prime := canonicalRigidPrimeGrammarBlock n K hn
  source_encodes_prime := by
    simpa [canonicalRigidPrimeGrammarBlock] using
      (encodeZeroGrammar_canonical_eq_prime_grammar n K)
  zeroRows := orderedPositiveRepresentatives T
  zeroRows_eq_canonical := rfl
  zeroHeights := constellationHeights T
  zeroHeights_from_rows := rfl
  zeroGaps := constellationGaps T
  zeroGaps_from_heights := rfl
  zeroRows_ordered := by
    have h := orderedPositiveRepresentatives_pairwise_lt_human T
    simp only [List.bind_eq_flatMap]
    show List.Pairwise _
      (List.flatMap (fun (a : {ρ : ℂ // IsNontrivialZetaZero ρ}) => [a.val])
        (orderedPositiveRepresentatives T))
    rw [← List.map_eq_flatMap]
    exact List.pairwise_map.mpr h
  zeroGaps_nonneg := constellationGaps_nonneg T
  internalGapWithNext := fun r => orderedInternalGapWithNext T r.1
  internalGapWithNext_exact := by intro r; rfl
  internalGap_matches_zeroGaps := by
    intro r hr
    exact constellationGaps_getElem_eq_orderedInternalGapWithNext T r.1 hr
  primeGap := (completeGrammarBlockOf piCount p gnat n K).gaps
  primeGap_exact := rfl
  primeTransition := (completeGrammarBlockOf piCount p gnat n K).transitions
  primeTransition_exact := rfl
  primePattern := (completeGrammarBlockOf piCount p gnat n K).pattern
  primePattern_exact := rfl
  primeFamily := (completeGrammarBlockOf piCount p gnat n K).family
  primeFamily_exact := rfl
  tableEntry := fun r c =>
    zeroPrimeStepContribution ((orderedPositiveRepresentatives T).get r) n c.1
  tableEntry_exact := by intro r c; rfl
  weightedEntry := fun r c =>
    (grammarWeight n c.1 : ℂ) *
      zeroPrimeStepContribution ((orderedPositiveRepresentatives T).get r) n c.1
  weightedEntry_exact := by intro r c; rfl
  totalColumnBridge := by
    intro c
    exact tsum_zeroPrimeStepContribution_eq_prime_history_increment n c.1

/-- Les labels `gap`, transition, pattern et famille sont reliés DANS le même objet, et le
couplage classe↔transition est hérité du certificat de rigidité intrinsèque. -/
theorem RigidCoupledZeroPrimeGrammar.prime_class_projection
    {T : ℝ} {n K : ℕ} (G : RigidCoupledZeroPrimeGrammar T n K) (i : Fin K) :
    (G.primeGap i % 6 = 0 ↔ blockState G.prime.block (i.1 + 1) = blockState G.prime.block i.1) ∧
    (G.primeGap i % 6 = 2 ↔
      (blockState G.prime.block i.1 = 5 ∧ blockState G.prime.block (i.1 + 1) = 1)) ∧
    (G.primeGap i % 6 = 4 ↔
      (blockState G.prime.block i.1 = 1 ∧ blockState G.prime.block (i.1 + 1) = 5)) := by
  rw [show G.primeGap i = G.prime.block.gaps i from congrFun G.primeGap_exact i]
  exact G.prime.class_projection i

/-- Les gaps premiers du même organisme sont strictement non nuls. -/
theorem RigidCoupledZeroPrimeGrammar.primeGap_ne_zero
    {T : ℝ} {n K : ℕ} (G : RigidCoupledZeroPrimeGrammar T n K) (i : Fin K) :
    G.primeGap i ≠ 0 := by
  rw [show G.primeGap i = G.prime.block.gaps i from congrFun G.primeGap_exact i,
      G.prime.canonical]
  exact gnat_ne_zero (n + i.1)

/-- Le pattern premier stocké par l'organisme porte exactement le même gap que son label de
colonne. -/
theorem RigidCoupledZeroPrimeGrammar.pattern_gap_eq
    {T : ℝ} {n K : ℕ} (G : RigidCoupledZeroPrimeGrammar T n K) (i : Fin K) :
    G.primePattern.gap i = G.primeGap i := by
  rw [G.primePattern_exact, congrFun G.primeGap_exact i, G.prime.canonical]
  rfl

/-- Le pattern premier stocké par l'organisme porte exactement la même transition que son
label de colonne. -/
theorem RigidCoupledZeroPrimeGrammar.pattern_transition_eq
    {T : ℝ} {n K : ℕ} (G : RigidCoupledZeroPrimeGrammar T n K) (i : Fin K) :
    G.primePattern.relation i = G.primeTransition i := by
  rw [G.primePattern_exact, congrFun G.primeTransition_exact i, G.prime.canonical]
  rfl

/-- La famille n'est pas libre : elle est exactement la classe du gap du même bloc. -/
theorem RigidCoupledZeroPrimeGrammar.family_eq_gap_class
    {T : ℝ} {n K : ℕ} (G : RigidCoupledZeroPrimeGrammar T n K) (i : Fin K) :
    G.primeFamily i = G.primeGap i % 6 := by
  rw [congrFun G.primeFamily_exact i, congrFun G.primeGap_exact i, G.prime.canonical]
  rfl

/-- Le poids utilisé par la table est lui aussi contraint par la famille du gap du même bloc. -/
theorem RigidCoupledZeroPrimeGrammar.grammarWeight_eq_family_signed
    {T : ℝ} {n K : ℕ} (G : RigidCoupledZeroPrimeGrammar T n K) (i : Fin K) :
    grammarWeight n i.1
      = (if G.primeGap i % 6 = 4 then (1 : ℤ) else 0)
        - (if G.primeGap i % 6 = 2 then (1 : ℤ) else 0) := by
  have hgap : G.primeGap i = gnat (n + i.1) := by
    rw [congrFun G.primeGap_exact i, G.prime.canonical]
    rfl
  rw [hgap]
  exact RhGap.grammarWeight_eq_family_signed n i.1
    (by have := G.prime_start_ge_two; omega)

/-- Chaque case pondérée est une vraie case zéro×transition première du même organisme. -/
theorem RigidCoupledZeroPrimeGrammar.weightedEntry_eq_grammarVoiceStep
    {T : ℝ} {n K : ℕ} (G : RigidCoupledZeroPrimeGrammar T n K)
    (r : Fin G.zeroRows.length) (c : Fin K) :
    G.weightedEntry r c = grammarVoiceStep (G.zeroRows.get r) n c.1 := by
  rw [G.weightedEntry_exact r c, G.tableEntry_exact r c]
  rfl

/-- Le défaut collectif de hauteur forcé par une hypothèse hors ligne apparaît à l'intérieur
DU MÊME objet qui porte simultanément la rigidité première et le pont total vers l'histoire
première. Ce théorème ne prétend pas encore que ce défaut contredit une colonne première. -/
theorem RigidCoupledZeroPrimeGrammar.offline_forces_zero_gap
    {T : ℝ} {n K : ℕ} (G : RigidCoupledZeroPrimeGrammar T n K)
    (hoff : ∃ ρ ∈ positiveRepresentatives T, (ρ : ℂ).re ≠ 1 / 2) :
    ∃ g ∈ G.zeroGaps, g = 0 := by
  have hcanon : G.zeroGaps = constellationGaps T := by
    calc
      G.zeroGaps = List.zipWith (fun a b => b - a) G.zeroHeights G.zeroHeights.tail :=
        G.zeroGaps_from_heights
      _ = List.zipWith (fun a b => b - a)
          (G.zeroRows.map zeroHeight) (G.zeroRows.map zeroHeight).tail := by
            rw [G.zeroHeights_from_rows]
      _ = constellationGaps T := by
            rw [G.zeroRows_eq_canonical]
            rfl
  rw [hcanon]
  exact exists_zero_gap_of_off_critical_line T hoff

/-- Snapshot de rigidité : sous l'hypothèse hors ligne, le même organisme contient
simultanément un gap de hauteur nul, des gaps premiers tous non nuls et la loi
classe↔transition. Ce n'est PAS encore une contradiction : le prochain théorème devra exploiter
une rigidité croisée supplémentaire, et cette rigidité devra être ajoutée comme champ prouvé de
`RigidCoupledZeroPrimeGrammar`, jamais comme hypothèse libre. -/
theorem rigid_coupled_offline_snapshot
    (T : ℝ) (n K : ℕ) (hn : 2 ≤ n)
    (hoff : ∃ ρ ∈ positiveRepresentatives T, (ρ : ℂ).re ≠ 1 / 2) :
    let G := canonicalRigidCoupledZeroPrimeGrammar T n K hn
    (∃ g ∈ G.zeroGaps, g = 0) ∧
    (∀ i : Fin K, G.primeGap i ≠ 0) ∧
    (∀ i : Fin K,
      (G.primeGap i % 6 = 0 ↔ blockState G.prime.block (i.1 + 1) = blockState G.prime.block i.1) ∧
      (G.primeGap i % 6 = 2 ↔
        (blockState G.prime.block i.1 = 5 ∧ blockState G.prime.block (i.1 + 1) = 1)) ∧
      (G.primeGap i % 6 = 4 ↔
        (blockState G.prime.block i.1 = 1 ∧ blockState G.prime.block (i.1 + 1) = 5))) := by
  dsimp only
  refine ⟨
    (canonicalRigidCoupledZeroPrimeGrammar T n K hn).offline_forces_zero_gap hoff,
    ?_, ?_⟩
  · intro i
    exact (canonicalRigidCoupledZeroPrimeGrammar T n K hn).primeGap_ne_zero i
  · intro i
    exact (canonicalRigidCoupledZeroPrimeGrammar T n K hn).prime_class_projection i

#print axioms RhGap.canonicalRigidPrimeGrammarBlock
#print axioms RhGap.canonicalRigidCoupledZeroPrimeGrammar
#print axioms RhGap.RigidCoupledZeroPrimeGrammar.prime_class_projection
#print axioms RhGap.RigidCoupledZeroPrimeGrammar.primeGap_ne_zero
#print axioms RhGap.RigidCoupledZeroPrimeGrammar.pattern_gap_eq
#print axioms RhGap.RigidCoupledZeroPrimeGrammar.pattern_transition_eq
#print axioms RhGap.RigidCoupledZeroPrimeGrammar.family_eq_gap_class
#print axioms RhGap.RigidCoupledZeroPrimeGrammar.grammarWeight_eq_family_signed
#print axioms RhGap.RigidCoupledZeroPrimeGrammar.weightedEntry_eq_grammarVoiceStep
#print axioms RhGap.RigidCoupledZeroPrimeGrammar.offline_forces_zero_gap
#print axioms RhGap.rigid_coupled_offline_snapshot

end RhGap
