# SUMMARY — Phase A (collecte mécanique, 2026-09-29)

## INCIDENTS

- RHV5Fresh: oleans PÉRIMÉS avant l'audit : `lake build` a reconstruit ~455 s (PASS). Les fichiers de `.lake/build` sont SUIVIS par git : `git status` montre désormais des modifications (`formalization/RHV5Fresh/.lake/build/...`), non commitées (consigne : ne pas commiter).
- Import conjoint : les doublons de noms de THÉORÈMES entre modules ne lèvent pas d'erreur (seule une copie est gardée) ; ceux de définitions lèvent une erreur. Traités par rondes séparées (voir ci-dessous) ; contrôle final `miss_check.txt` : 0 déclaration source absente.
- RHV6Fresh: 51 oleans orphelins (source absente) dans .lake/build, exclus de l'extraction
- rhv3_lean: module Certification.Solution (Comparator Solution) shares theorem names with its Challenge; extracted in its own round (a joint import silently keeps only one copy)
- rhv2_fresh: 1 oleans orphelins (source absente) dans .lake/build, exclus de l'extraction
- rhv2_fresh: module Certification.SemanticSolution (Comparator Solution) shares theorem names with its Challenge; extracted in its own round (a joint import silently keeps only one copy)
- rhv2_fresh: module Certification.Solution (Comparator Solution) shares theorem names with its Challenge; extracted in its own round (a joint import silently keeps only one copy)
- rhv4_lean: sorryAx dans `RHV4Lean.riemannHypothesis_rhv4`
- rhv4_lean: sorryAx dans `RHV4Lean.thm_genuineZero_onCriticalLine`
- rhv4_lean: sorryAx dans `RHV4Lean.thm_grammarNext_implies_minimalQuantumSeparation`
- rhv4_lean: sorryAx dans `RHV4Lean.thm_noOff`
- rhv4_lean: sorryAx dans `RHV4Lean.thm_offInterlacing_grammarRankSucc_incompatible`
- rhv4_lean: sorryAx dans `RHV4Lean.thm_offMirror_grammaticalIncompatibility`
- rhv4_lean: sorryAx dans `RHV4Lean.thm_preOff_progression_necessary`
- rhv4_lean: sorryAx dans `RHV4Lean.thm_sameHeightPair_cannotSatisfyNext`
- rhv4_lean: 1 warnings « declaration uses sorry » dans le log de build: warning: RHV4Lean/Pending/ExperimentalInterMemberPiOverT.lean:21:8: declaration uses `sorry`
- rhv4_lean: module NON COMPILÉ RHV4Certification.Challenge (NON COMPILÉ (source plus récent))
- rhv4_lean: module NON COMPILÉ RHV4Certification.Solution (NON COMPILÉ (source plus récent))
- rhv4_lean: 10 oleans orphelins (source absente) dans .lake/build, exclus de l'extraction
- rhv4_lean: TERME FERMÉ RiemannHypothesis `RHV4Lean.riemannHypothesis_rhv4` axiomes=['propext', 'Quot.sound', 'Classical.choice', 'sorryAx']
- RHV5Fresh: 2 oleans orphelins (source absente) dans .lake/build, exclus de l'extraction
- rh_gap_criterion: 7 théorèmes dépendent d'axiomes non standard (4 axiomes distincts, tous de la forme `*.native_decide.ax_*` = native_decide/ofReduceBool ? : OUI) ; liste complète: data/rh_gap_criterion_nonstandard_axioms.tsv ; axiomes: RhGap.ScientificRebuild20260828.allConstraints_length._native.native_decide.ax_1_1; RhGap.ScientificRebuild20260828.allConstraints_nodup._native.native_decide.ax_1_1; RhGap.ScientificRebuild20260828.constraintEvidenceCoverage_length._native.native_decide.ax_1_1; RhGap.ScientificRebuild20260828.constraintPhaseCoverage_length._native.native_decide.ax_1_1
- rh_gap_criterion: module NON COMPILÉ RiemannHypothesisProof (NON COMPILÉ (source plus récent))
- rh_gap_criterion: module NON COMPILÉ RiemannHypothesisProof.CompletedZetaZeroBound (NON COMPILÉ (source plus récent))
- rh_gap_criterion: module NON COMPILÉ RiemannHypothesisProof.ContactPrimeBlockOverlap (NON COMPILÉ (olean absent))
- rh_gap_criterion: module NON COMPILÉ RiemannHypothesisProof.HarmonicTower (NON COMPILÉ (source plus récent))
- rh_gap_criterion: module NON COMPILÉ RiemannHypothesisProof.PrimeHistory (NON COMPILÉ (source plus récent))
- rh_gap_criterion: module NON COMPILÉ RiemannHypothesisProof.RHV2ContactPrimeReadout (NON COMPILÉ (olean absent))
- rh_gap_criterion: module NON COMPILÉ RiemannHypothesisProof.RHV2FirstThreePrimeStage (NON COMPILÉ (olean absent))
- rh_gap_criterion: module NON COMPILÉ RiemannHypothesisProof.RHV2ForwardPrimeWindow (NON COMPILÉ (olean absent))
- rh_gap_criterion: module NON COMPILÉ RiemannHypothesisProof.RHV2GrammarFragment (NON COMPILÉ (source plus récent))
- rh_gap_criterion: module NON COMPILÉ RiemannHypothesisProof.RHV2Master (NON COMPILÉ (source plus récent))
- rh_gap_criterion: module NON COMPILÉ RiemannHypothesisProof.RHV2PivotFreeThreePrimeLocalization (NON COMPILÉ (olean absent))
- rh_gap_criterion: module NON COMPILÉ RiemannHypothesisProof.RHV2ThreeZeroOverlap (NON COMPILÉ (source plus récent))
- rh_gap_criterion: module NON COMPILÉ RiemannHypothesisProof.RHV2TwoZeroPrimeBridge (NON COMPILÉ (olean absent))
- rh_gap_criterion: module NON COMPILÉ RiemannHypothesisProof.Universalisation (NON COMPILÉ (source plus récent))
- rh_gap_criterion: module NON COMPILÉ RiemannHypothesisProof.ZeroGrammar (NON COMPILÉ (source plus récent))
- rh_gap_criterion: 14 oleans orphelins (source absente) dans .lake/build, exclus de l'extraction
- rh_gap_criterion: import conflict (duplicate decl) at RhGapCriterion.ScientificRebuild20260828.E44LocalVonMangoldtPivot: 18 module(s) moved to a separate extraction round
- rh_gap_criterion: module RhGapCriterion.Round26B4PromotedPrototypeLemmas shares theorem names with another module (Comparator Challenge/Solution or duplicate names); extracted in its own round (a joint import silently keeps only one copy)
- rh_gap_criterion: module RhGapCriterion.ScientificRebuild20260829.SemanticMasterTerminal shares theorem names with another module (Comparator Challenge/Solution or duplicate names); extracted in its own round (a joint import silently keeps only one copy)
- rh_gap_criterion: module RhGapCriterion.ZeroPrimeIntruderExclusion shares theorem names with another module (Comparator Challenge/Solution or duplicate names); extracted in its own round (a joint import silently keeps only one copy)

Outils: `DumpTheorems.lean` (extracteur), `modules.py`, `run_extract.py`, `build_all.sh`, `summarize.py`. Données: `data/`.

## RHV6Fresh

- Build (`lake build`, cibles par défaut): PASS ; 3895 jobs ; RHV6Fresh exit=0 secs=6 ; lignes error: 0 ; warnings sorry: 0
- Modules sources: 62 ; compilés: 62 ; NON COMPILÉ: 0 ; oleans orphelins (sans source): 51
- Théorèmes extraits: 742 (grep source `theorem|lemma` sur modules compilés: 720) ; définitions/structures/inductifs/axiomes: 141
- avec sorryAx: 0 ; axiomes non standard: 0 (déclarations `axiom` dans le projet: 0) ; mentions_RH: 43 ; théorèmes privés: 10
- Orphelins: 51 (liste dans RHV6Fresh_modules.tsv)
- mentions_RH par catégorie: iff: 26, RH en hypothèse/ailleurs: 7, conclusion RH: 10

| théorème | catégorie | hyp_count | axiomes | module |
|---|---|---|---|---|
| `RHV6Fresh.allNontrivial_onLine_iff_riemannHypothesis` | iff | 0 | propext,Quot.sound,Classical.choice | RHV6Fresh.Terminal.StabilityCriteria |
| `RHV6Fresh.clock_agree_iff_riemannHypothesis` | iff | 0 | propext,Quot.sound,Classical.choice | RHV6Fresh.Terminal.TwoClocks |
| `RHV6Fresh.energyBalance_iff_riemannHypothesis` | iff | 0 | propext,Quot.sound,Classical.choice | RHV6Fresh.Terminal.HorizontalExclusion |
| `RHV6Fresh.fixedLocusSelection_iff_riemannHypothesis` | iff | 0 | propext,Quot.sound,Classical.choice | RHV6Fresh.Terminal.FixedLocusParity |
| `RHV6Fresh.grammarByHeight_iff_riemannHypothesis` | iff | 0 | propext,Quot.sound,Classical.choice | RHV6Fresh.Terminal.GrammarForcesStop |
| `RHV6Fresh.grammarsAgree_iff_riemannHypothesis` | iff | 0 | propext,Quot.sound,Classical.choice | RHV6Fresh.Terminal.EventHeightProgression |
| `RHV6Fresh.heightProgression_iff_riemannHypothesis` | iff | 0 | propext,Quot.sound,Classical.choice | RHV6Fresh.Terminal.EventHeightProgression |
| `RHV6Fresh.horizontalExclusion_iff_riemannHypothesis` | iff | 0 | propext,Quot.sound,Classical.choice | RHV6Fresh.Terminal.HorizontalExclusion |
| `RHV6Fresh.interTowerExcess_pos_iff_riemannHypothesis` | iff | 0 | propext,Quot.sound,Classical.choice | RHV6Fresh.Terminal.InterTowerExcess |
| `RHV6Fresh.interTowerExcess_pos_of_grammar_iff_riemannHypothesis` | iff | 0 | propext,Quot.sound,Classical.choice | RHV6Fresh.Terminal.InterTowerExcess |
| `RHV6Fresh.localReading_iff_riemannHypothesis` | iff | 1 | propext,Quot.sound,Classical.choice | RHV6Fresh.Terminal.LocalReading |
| `RHV6Fresh.localReading_of_riemannHypothesis` | RH en hypothèse/ailleurs | 1 | propext,Quot.sound,Classical.choice | RHV6Fresh.Terminal.LocalReading |
| `RHV6Fresh.mirrorEventIdentity_iff_riemannHypothesis` | iff | 0 | propext,Quot.sound,Classical.choice | RHV6Fresh.Terminal.MirrorEventCollision |
| `RHV6Fresh.mirrorTransport_iff_riemannHypothesis` | iff | 0 | propext,Quot.sound,Classical.choice | RHV6Fresh.Terminal.MirrorEventCollision |
| `RHV6Fresh.noNullPassage_iff_riemannHypothesis` | iff | 0 | propext,Quot.sound,Classical.choice | RHV6Fresh.Terminal.InterTowerExcess |
| `RHV6Fresh.occurrences_agree_iff_riemannHypothesis` | iff | 0 | propext,Quot.sound,Classical.choice | RHV6Fresh.Terminal.EventHeightProgression |
| `RHV6Fresh.offPassages_heightProgression_iff_riemannHypothesis` | iff | 0 | propext,Quot.sound,Classical.choice | RHV6Fresh.Terminal.EventHeightProgression |
| `RHV6Fresh.offPassages_interTowerExcess_pos_iff_riemannHypothesis` | iff | 0 | propext,Quot.sound,Classical.choice | RHV6Fresh.Terminal.InterTowerExcess |
| `RHV6Fresh.passage_height_lt_of_riemannHypothesis` | RH en hypothèse/ailleurs | 1 | propext,Quot.sound,Classical.choice | RHV6Fresh.Terminal.EventHeightProgression |
| `RHV6Fresh.pastOnLine_all_iff_riemannHypothesis` | iff | 0 | propext,Quot.sound,Classical.choice | RHV6Fresh.Terminal.CriticalityCharacterization |
| `RHV6Fresh.premise_ladder_tfae` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RHV6Fresh.Terminal.RayCapture |
| `RHV6Fresh.reflectedEquivariance_iff_riemannHypothesis` | iff | 0 | propext,Quot.sound,Classical.choice | RHV6Fresh.Terminal.ReflectedTransition |
| `RHV6Fresh.reflectedReading_iff_riemannHypothesis` | iff | 0 | propext,Quot.sound,Classical.choice | RHV6Fresh.Terminal.ReflectedObligation |
| `RHV6Fresh.regimeCapture_iff_riemannHypothesis` | iff | 1 | propext,Quot.sound,Classical.choice | RHV6Fresh.Terminal.RegimeCapture |
| `RHV6Fresh.regimeCapture_of_riemannHypothesis` | RH en hypothèse/ailleurs | 1 | propext,Quot.sound,Classical.choice | RHV6Fresh.Terminal.RegimeCapture |
| `RHV6Fresh.riemannHypothesis_iff_noLowerSide` | iff | 0 | propext,Quot.sound,Classical.choice | RHV6Fresh.Terminal.ReadingArithmetic |
| `RHV6Fresh.riemannHypothesis_of_PHeightProgression` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RHV6Fresh.Terminal.ReverseEngineeredClosure |
| `RHV6Fresh.riemannHypothesis_of_energyBalance` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RHV6Fresh.Terminal.HorizontalExclusion |
| `RHV6Fresh.riemannHypothesis_of_hReaches_is_vacuous` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RHV6Fresh.Terminal.ReverseEngineeredClosure |
| `RHV6Fresh.riemannHypothesis_of_localReading` | conclusion RH | 2 | propext,Quot.sound,Classical.choice | RHV6Fresh.Terminal.LocalReading |
| `RHV6Fresh.riemannHypothesis_of_noLowerSide` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RHV6Fresh.Terminal.Universalization |
| `RHV6Fresh.riemannHypothesis_of_noNullPassage` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RHV6Fresh.Terminal.InterTowerExcess |
| `RHV6Fresh.riemannHypothesis_of_noOff` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RHV6Fresh.Terminal.Universalization |
| `RHV6Fresh.riemannHypothesis_of_regimeCapture` | conclusion RH | 2 | propext,Quot.sound,Classical.choice | RHV6Fresh.Terminal.RegimeCapture |
| `RHV6Fresh.riemannHypothesis_of_verticalEnergyPush` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RHV6Fresh.Terminal.VerticalEnergyPush |
| `RHV6Fresh.scanConstraint_of_riemannHypothesis` | RH en hypothèse/ailleurs | 1 | propext,Quot.sound,Classical.choice | RHV6Fresh.Terminal.FixedLocusParity |
| `RHV6Fresh.sourceIndex_eq_heightEventIndex_of_riemannHypothesis` | RH en hypothèse/ailleurs | 1 | propext,Quot.sound,Classical.choice | RHV6Fresh.Terminal.EventHeightProgression |
| `RHV6Fresh.verticalEnergyPush_iff_riemannHypothesis` | iff | 0 | propext,Quot.sound,Classical.choice | RHV6Fresh.Terminal.VerticalEnergyPush |
| `RHV6Fresh.verticalEnergyPush_of_riemannHypothesis` | RH en hypothèse/ailleurs | 1 | propext,Quot.sound,Classical.choice | RHV6Fresh.Terminal.VerticalEnergyPush |
| `RHV6Fresh.weilPairPositivity_zeta_iff_riemannHypothesis` | iff | 0 | propext,Quot.sound,Classical.choice | RHV6Fresh.Terminal.StabilityCriteria |
| `RHV6Fresh.xiRealZeros_iff_riemannHypothesis` | iff | 0 | propext,Quot.sound,Classical.choice | RHV6Fresh.Terminal.StabilityCriteria |
| `RHV6Fresh.zeroInsertionDepth_iff_riemannHypothesis` | iff | 0 | propext,Quot.sound,Classical.choice | RHV6Fresh.Terminal.RayCapture |
| `RHV6Fresh.zeroSideWindow_zeta_nonneg_of_riemannHypothesis` | RH en hypothèse/ailleurs | 1 | propext,Quot.sound,Classical.choice | RHV6Fresh.Terminal.StabilityCriteria |

## rhv3_lean

- Build (`lake build`, cibles par défaut): PASS ; 3867 jobs ; rhv3_lean exit=0 secs=25 ; lignes error: 0 ; warnings sorry: 0
- Modules sources: 168 ; compilés: 168 ; NON COMPILÉ: 0 ; oleans orphelins (sans source): 0
- Théorèmes extraits: 2146 (grep source `theorem|lemma` sur modules compilés: 2116) ; définitions/structures/inductifs/axiomes: 515
- avec sorryAx: 0 ; axiomes non standard: 0 (déclarations `axiom` dans le projet: 0) ; mentions_RH: 12 ; théorèmes privés: 145
- Incidents d'import: rhv3_lean: module Certification.Solution (Comparator Solution) shares theorem names with its Challenge; extracted in its own round (a joint import silently keeps only one copy)
- mentions_RH par catégorie: conclusion RH: 11, RH en hypothèse/ailleurs: 1

| théorème | catégorie | hyp_count | axiomes | module |
|---|---|---|---|---|
| `RHV3Lean.Certification.cmp_C7_riemannHypothesis_of_allUpperOnCriticalLine` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | Certification.Challenge |
| `RHV3Lean.Certification.cmp_Y_riemannHypothesis_consumer` | conclusion RH | 2 | propext,Quot.sound,Classical.choice | Certification.Challenge |
| `RHV3Lean.riemannHypothesis_of_samePrimeCollision` | conclusion RH | 2 | propext,Quot.sound,Classical.choice | RHV3Lean.Objects.SamePrimeCollision |
| `RHV3Lean.thm_riemannHypothesis` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RHV3Lean.Objects.CanonicalRiemannHypothesis |
| `RHV3Lean.thm_riemannHypothesis_of_T1_T2_mirrorCollision` | conclusion RH | 3 | propext,Quot.sound,Classical.choice | RHV3Lean.Objects.OffMirrorCollisionViaCanonicalSuccession |
| `RHV3Lean.thm_riemannHypothesis_of_allUpperOnCriticalLine` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RHV3Lean.Objects.Universalization |
| `RHV3Lean.thm_riemannHypothesis_of_named_mirrorCollision` | conclusion RH | 2 | propext,Quot.sound,Classical.choice | RHV3Lean.Objects.SamePrimeCollision |
| `RHV3Lean.thm_riemannHypothesis_of_sameReconstructedPrime_alone` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RHV3Lean.Objects.CanonicalRiemannHypothesis |
| `RHV3Lean.thm_zeroNullityToPrimeDiagonal_implies_riemannHypothesis` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RHV3Lean.Objects.TerminalCoreStrength |
| `RHV3Lean.thm_zeroRadialPosition_half_of_riemannHypothesis` | RH en hypothèse/ailleurs | 1 | propext,Quot.sound,Classical.choice | RHV3Lean.Objects.TrueZero |
| `RHV3Lean.Certification.cmp_C7_riemannHypothesis_of_allUpperOnCriticalLine` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | Certification.Solution |
| `RHV3Lean.Certification.cmp_Y_riemannHypothesis_consumer` | conclusion RH | 2 | propext,Quot.sound,Classical.choice | Certification.Solution |

## rhv2_fresh

- Build (`lake build`, cibles par défaut): PASS ; 3804 jobs ; rhv2_fresh exit=0 secs=5 ; lignes error: 0 ; warnings sorry: 0
- Modules sources: 119 ; compilés: 119 ; NON COMPILÉ: 0 ; oleans orphelins (sans source): 1
- Théorèmes extraits: 1408 (grep source `theorem|lemma` sur modules compilés: 1323) ; définitions/structures/inductifs/axiomes: 486
- avec sorryAx: 0 ; axiomes non standard: 0 (déclarations `axiom` dans le projet: 0) ; mentions_RH: 56 ; théorèmes privés: 86
- Incidents d'import: rhv2_fresh: module Certification.SemanticSolution (Comparator Solution) shares theorem names with its Challenge; extracted in its own round (a joint import silently keeps only one copy); rhv2_fresh: module Certification.Solution (Comparator Solution) shares theorem names with its Challenge; extracted in its own round (a joint import silently keeps only one copy)
- Orphelins: 1 (liste dans rhv2_fresh_modules.tsv)
- mentions_RH par catégorie: conclusion RH: 39, iff: 10, RH en hypothèse/ailleurs: 7

| théorème | catégorie | hyp_count | axiomes | module |
|---|---|---|---|---|
| `RHV2Fresh.CertificationSemanticFinal.comparator_semantic_final_RH_from_exact_passage_relations` | conclusion RH | 4 | propext,Quot.sound,Classical.choice | Certification.SemanticChallenge |
| `RHV2Fresh.DirectCanonicalProducerRoute.RiemannHypothesis_of_canonicalGeometry` | conclusion RH | 2 | propext,Quot.sound,Classical.choice | RHV2Fresh.Master.DirectMasterTranscription |
| `RHV2Fresh.RHV2Definitive.riemannHypothesis_of_acquiredInput` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RHV2Fresh.Master.Definitive.RiemannHypothesis |
| `RHV2Fresh.RHV2Definitive.riemannHypothesis_of_centralAcquiredInput` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RHV2Fresh.Master.DefinitiveCentralAlignment |
| `RHV2Fresh.RHV2Definitive.riemannHypothesis_of_centralObservables` | conclusion RH | 4 | propext,Quot.sound,Classical.choice | RHV2Fresh.Master.LocalLawReduction |
| `RHV2Fresh.RHV2Definitive.riemannHypothesis_of_centralTransport` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RHV2Fresh.Master.CentralMemberSensitiveTransport |
| `RHV2Fresh.RHV2Definitive.riemannHypothesis_of_centralTwoComponents` | conclusion RH | 2 | propext,Quot.sound,Classical.choice | RHV2Fresh.Master.CentralPrimeRoute |
| `RHV2Fresh.RHV2Definitive.riemannHypothesis_of_collisionReducedInput` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RHV2Fresh.Master.Definitive.StateProduction |
| `RHV2Fresh.RHV2Definitive.riemannHypothesis_of_collisionRouteInput` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RHV2Fresh.Master.Definitive.CollisionRoute |
| `RHV2Fresh.RHV2Definitive.riemannHypothesis_of_memberState_and_rpass` | conclusion RH | 2 | propext,Quot.sound,Classical.choice | RHV2Fresh.Master.CentralStateProduction |
| `RHV2Fresh.RHV2Definitive.riemannHypothesis_of_placeIndex_and_rpass` | conclusion RH | 2 | propext,Quot.sound,Classical.choice | RHV2Fresh.Master.CentralMemberSensitiveTransport |
| `RHV2Fresh.RHV2Definitive.riemannHypothesis_of_reducedInput` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RHV2Fresh.Master.Definitive.StateProduction |
| `RHV2Fresh.RHV2Definitive.riemannHypothesis_of_terminalRoute` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RHV2Fresh.Master.TerminalRoute |
| `RHV2Fresh.RHV2Definitive.riemannHypothesis_of_terminalRoute_journey` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RHV2Fresh.Master.TerminalRoute |
| `RHV2Fresh.RHV2Definitive.riemannHypothesis_of_twoComponents_journeyRoute` | conclusion RH | 2 | propext,Quot.sound,Classical.choice | RHV2Fresh.Master.TripleJourneyBridge |
| `RHV2Fresh.RHV2Definitive.thm_centralNullityConservation_iff_riemannHypothesis` | iff | 1 | propext,Quot.sound,Classical.choice | RHV2Fresh.Master.DefinitiveCentralAlignment |
| `RHV2Fresh.RHV2Definitive.thm_centralNullityConservation_of_riemannHypothesis` | RH en hypothèse/ailleurs | 1 | propext,Quot.sound,Classical.choice | RHV2Fresh.Master.DefinitiveCentralAlignment |
| `RHV2Fresh.RHV2Definitive.thm_centralRoute_supersedes_definitive_nullityConservation_iff_riemannHypothesis` | iff | 2 | propext,Quot.sound,Classical.choice | RHV2Fresh.Master.DefinitiveCentralAlignment |
| `RHV2Fresh.RHV2Definitive.thm_centralTransitionNullityPreserved_iff_riemannHypothesis` | iff | 3 | propext,Quot.sound,Classical.choice | RHV2Fresh.Master.DefinitiveCentralAlignment |
| `RHV2Fresh.RHV2Definitive.thm_existsGenuineNullPassage_of_not_riemannHypothesis` | RH en hypothèse/ailleurs | 1 | propext,Quot.sound,Classical.choice | RHV2Fresh.Master.Definitive.NullPassageEquivalence |
| `RHV2Fresh.RHV2Definitive.thm_existsOffUpperZero_of_not_riemannHypothesis` | RH en hypothèse/ailleurs | 1 | propext,Quot.sound,Classical.choice | RHV2Fresh.Master.Definitive.NullPassageEquivalence |
| `RHV2Fresh.RHV2Definitive.thm_noGenuineNullPassage_iff_riemannHypothesis` | iff | 0 | propext,Quot.sound,Classical.choice | RHV2Fresh.Master.Definitive.NullPassageEquivalence |
| `RHV2Fresh.RHV2Definitive.thm_noGenuinePassageIsNull_of_riemannHypothesis` | RH en hypothèse/ailleurs | 3 | propext,Quot.sound,Classical.choice | RHV2Fresh.Master.Definitive.NullityMeasurement |
| `RHV2Fresh.RHV2Definitive.thm_nonempty_offUpperZero_iff_not_riemannHypothesis` | iff | 0 | propext,Quot.sound,Classical.choice | RHV2Fresh.Master.Definitive.NullPassageEquivalence |
| `RHV2Fresh.RHV2Definitive.thm_nullityConservation_iff_riemannHypothesis` | iff | 1 | propext,Quot.sound,Classical.choice | RHV2Fresh.Master.Definitive.NullityMeasurement |
| `RHV2Fresh.RHV2Definitive.thm_nullityConservation_of_riemannHypothesis` | RH en hypothèse/ailleurs | 4 | propext,Quot.sound,Classical.choice | RHV2Fresh.Master.Definitive.NullityMeasurement |
| `RHV2Fresh.RHV2Definitive.thm_riemannHypothesis_of_localSuccession_and_nullity` | conclusion RH | 2 | propext,Quot.sound,Classical.choice | RHV2Fresh.Master.Definitive.NullityMeasurement |
| `RHV2Fresh.RHV2Definitive.thm_sameHeightSameCentralPrime_iff_riemannHypothesis` | iff | 1 | propext,Quot.sound,Classical.choice | RHV2Fresh.Master.Definitive.LocalSuccession |
| `RHV2Fresh.RHV2Definitive.thm_sameHeightSameCentralPrime_of_riemannHypothesis` | RH en hypothèse/ailleurs | 1 | propext,Quot.sound,Classical.choice | RHV2Fresh.Master.Definitive.LocalSuccession |
| `RHV2Fresh.RHV2Definitive.thm_transitionNullityPreserved_iff_riemannHypothesis` | iff | 2 | propext,Quot.sound,Classical.choice | RHV2Fresh.Master.Definitive.NullPassageEquivalence |
| `RHV2Fresh.RiemannHypothesis_of_closedMaster` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RHV2Fresh.Master.DirectTranscription |
| `RHV2Fresh.RiemannHypothesis_of_closedMasterMaterialized` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RHV2Fresh.Master.DirectTranscription |
| `RHV2Fresh.SixBlockM9PROV.riemannHypothesis_of_fullPreservation` | conclusion RH | 2 | propext,Quot.sound,Classical.choice | RHV2Fresh.Master.SixBlockMaterialization |
| `RHV2Fresh.TCanonicalStateProducer.riemannHypothesis_of_requirements` | conclusion RH | 4 | propext,Quot.sound,Classical.choice | RHV2Fresh.Master.CanonicalRigidityProducer |
| `RHV2Fresh.TZetaCanonicalTowerOperator.riemannHypothesis_of_canonicalSuccession` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RHV2Fresh.Master.CanonicalSuccessionT2 |
| `RHV2Fresh.TZetaCanonicalTowerOperator.riemannHypothesis_of_canonicalT1_and_succession` | conclusion RH | 2 | propext,Quot.sound,Classical.choice | RHV2Fresh.Master.CanonicalSuccessionT2 |
| `RHV2Fresh.TZetaCanonicalTowerOperator.riemannHypothesis_of_covering_order_nullity` | conclusion RH | 4 | propext,Quot.sound,Classical.choice | RHV2Fresh.Master.CanonicalSuccessionT2 |
| `RHV2Fresh.allPositivePassages_iff_riemannHypothesis` | iff | 0 | propext,Quot.sound,Classical.choice | RHV2Fresh.Master.Closure |
| `RHV2Fresh.allPrimeCorrespondences_iff_riemannHypothesis` | iff | 0 | propext,Quot.sound,Classical.choice | RHV2Fresh.Master.Closure |
| `RHV2Fresh.allUpperNontrivialZetaZerosOnCriticalLine_of_riemannHypothesis` | RH en hypothèse/ailleurs | 1 | propext,Quot.sound,Classical.choice | RHV2Fresh.Master.Closure |
| `RHV2Fresh.riemannHypothesis_of_allUpperNontrivialZetaZerosOnCriticalLine` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RHV2Fresh.Master.Universalization |
| `RHV2Fresh.riemannHypothesis_of_canonicalPrimeHistoryPreservesSamePassages` | conclusion RH | 2 | propext,Quot.sound,Classical.choice | RHV2Fresh.Master.SemanticVocabulary |
| `RHV2Fresh.riemannHypothesis_of_journeyPositivity` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RHV2Fresh.Master.JourneyPositivity |
| `RHV2Fresh.riemannHypothesis_of_pointwisePrimeCorrespondence` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RHV2Fresh.Master.Closure |
| `RHV2Fresh.riemannHypothesis_of_rigidities` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RHV2Fresh.Master.PassageRigidities |
| `RHV2Fresh.thm_closedMasterCertificate_audit` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RHV2Fresh.Master.CertificateAudit |
| `RHV2Fresh.thm_closedMaster_rh_factors_through_t2` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RHV2Fresh.Master.CertificateAudit |
| `RHV2Fresh.thm_decomposedT2_implies_riemannHypothesis` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RHV2Fresh.Master.T2StrengthAudit |
| `RHV2Fresh.thm_decomposedT2_still_RHStrength_so_must_be_derived` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RHV2Fresh.Master.T2StrengthAudit |
| `RHV2Fresh.thm_memberAttachedT2_implies_riemannHypothesis` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RHV2Fresh.Master.CertificateAudit |
| `RHV2Fresh.thm_orderAndNullity_imply_riemannHypothesis` | conclusion RH | 2 | propext,Quot.sound,Classical.choice | RHV2Fresh.Master.T2StrengthAudit |
| `RHV2Fresh.thm_riemannHypothesis_of_entryContactMonotone_placesDistinct_nullity` | conclusion RH | 4 | propext,Quot.sound,Classical.choice | RHV2Fresh.Master.SemanticProofChain |
| `RHV2Fresh.thm_riemannHypothesis_of_nullPassageOrder_and_nullity` | conclusion RH | 3 | propext,Quot.sound,Classical.choice | RHV2Fresh.Master.SemanticProofChain |
| `RHV2Fresh.thm_riemannHypothesis_of_primeHistoryPassageRelations` | conclusion RH | 4 | propext,Quot.sound,Classical.choice | RHV2Fresh.Master.SemanticProofChain |
| `RHV2Fresh.thm_riemannHypothesis_of_semanticPassagePreservation` | conclusion RH | 2 | propext,Quot.sound,Classical.choice | RHV2Fresh.Master.SemanticProofChain |
| `RHV2Fresh.CertificationSemanticFinal.comparator_semantic_final_RH_from_exact_passage_relations` | conclusion RH | 4 | propext,Quot.sound,Classical.choice | Certification.SemanticSolution |

## rhv4_lean

- Build (`lake build`, cibles par défaut): PASS ; 4007 jobs ; rhv4_lean exit=0 secs=4 ; lignes error: 0 ; warnings sorry: 1
- Modules sources: 39 ; compilés: 37 ; NON COMPILÉ: 2 ; oleans orphelins (sans source): 10
- Théorèmes extraits: 199 (grep source `theorem|lemma` sur modules compilés: 188) ; définitions/structures/inductifs/axiomes: 100
- avec sorryAx: 8 ; axiomes non standard: 0 (déclarations `axiom` dans le projet: 0) ; mentions_RH: 3 ; théorèmes privés: 0
- NON COMPILÉ: RHV4Certification.Challenge (source plus récent), RHV4Certification.Solution (source plus récent)
- Orphelins: 10 (liste dans rhv4_lean_modules.tsv)
- mentions_RH par catégorie: conclusion RH: 1, TERME FERMÉ (type exact RiemannHypothesis): 1, iff: 1

| théorème | catégorie | hyp_count | axiomes | module |
|---|---|---|---|---|
| `RHV4Lean.riemannHypothesis_of_rhv4_allUpperCentral` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RHV4Lean.Terminal.Universalization |
| `RHV4Lean.riemannHypothesis_rhv4` | TERME FERMÉ (type exact RiemannHypothesis) | 0 | propext,Quot.sound,Classical.choice,sorryAx | RHV4Lean.Terminal.ConditionalRH |
| `RHV4Lean.thm_mirrorBudgetClosure_iff_riemannHypothesis` | iff | 0 | propext,Quot.sound,Classical.choice | RHV4Lean.Terminal.MirrorBudgetObstruction |

## RHV5Fresh

- Build (`lake build`, cibles par défaut): PASS ; 4058 jobs ; RHV5Fresh exit=0 secs=455 ; lignes error: 0 ; warnings sorry: 0
- Modules sources: 87 ; compilés: 87 ; NON COMPILÉ: 0 ; oleans orphelins (sans source): 2
- Théorèmes extraits: 760 (grep source `theorem|lemma` sur modules compilés: 744) ; définitions/structures/inductifs/axiomes: 194
- avec sorryAx: 0 ; axiomes non standard: 0 (déclarations `axiom` dans le projet: 0) ; mentions_RH: 13 ; théorèmes privés: 1
- Orphelins: 2 (liste dans RHV5Fresh_modules.tsv)
- mentions_RH par catégorie: iff: 5, conclusion RH: 5, RH en hypothèse/ailleurs: 3

| théorème | catégorie | hyp_count | axiomes | module |
|---|---|---|---|---|
| `RHV5Fresh.Diagnostics.mirrorOccurrenceEquality_iff_RH` | iff | 0 | propext,Quot.sound,Classical.choice | RHV5Fresh.Diagnostics.M9AuthenticClosure |
| `RHV5Fresh.riemannHypothesis_of_cellExitLaw` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RHV5Fresh.Terminal.ConditionalRH |
| `RHV5Fresh.riemannHypothesis_of_fibreOccurrenceLaw` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RHV5Fresh.Terminal.ConditionalRH |
| `RHV5Fresh.riemannHypothesis_of_rhv4_allUpperCentral` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RHV5Fresh.Terminal.Universalization |
| `RHV5Fresh.thm_S3_heightWeld_implies_riemannHypothesis` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RHV5Fresh.Event.SameEvent |
| `RHV5Fresh.thm_S7_offMirrorSamePrime_iff_riemannHypothesis` | iff | 0 | propext,Quot.sound,Classical.choice | RHV5Fresh.Diagnostics.S7S8Scope |
| `RHV5Fresh.thm_S7_scope` | iff | 0 | propext,Quot.sound,Classical.choice | RHV5Fresh.Event.SameEvent |
| `RHV5Fresh.thm_fibreOccurrenceLaw_iff_riemannHypothesis` | iff | 0 | propext,Quot.sound,Classical.choice | RHV5Fresh.Terminal.ConditionalRH |
| `RHV5Fresh.thm_heightEventReading_weld_implies_riemannHypothesis` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RHV5Fresh.Off.HeightEventCell |
| `RHV5Fresh.thm_noSameHeightPassage_of_riemannHypothesis` | RH en hypothèse/ailleurs | 2 | propext,Quot.sound,Classical.choice | RHV5Fresh.Terminal.ConditionalRH |
| `RHV5Fresh.thm_offNoJump_forall_iff_riemannHypothesis` | iff | 0 | propext,Quot.sound,Classical.choice | RHV5Fresh.Off.TrapApplication |
| `RHV5Fresh.thm_trap_upperCentral_of_riemannHypothesis` | RH en hypothèse/ailleurs | 1 | propext,Quot.sound,Classical.choice | RHV5Fresh.Off.TrapApplication |
| `RHV5Fresh.thm_upperCentral_of_riemannHypothesis` | RH en hypothèse/ailleurs | 1 | propext,Quot.sound,Classical.choice | RHV5Fresh.Terminal.ConditionalRH |

## rh_gap_criterion

- Build (`lake build`, cibles par défaut): PASS ; 9107 jobs ; rh_gap_criterion exit=0 secs=42 ; lignes error: 0 ; warnings sorry: 0
- Modules sources: 588 ; compilés: 573 ; NON COMPILÉ: 15 ; oleans orphelins (sans source): 14
- Théorèmes extraits: 7312 (grep source `theorem|lemma` sur modules compilés: 6610) ; définitions/structures/inductifs/axiomes: 2072
- avec sorryAx: 0 ; axiomes non standard: 7 (déclarations `axiom` dans le projet: 0) ; mentions_RH: 343 ; théorèmes privés: 180
- Incidents d'import: rh_gap_criterion: import conflict (duplicate decl) at RhGapCriterion.ScientificRebuild20260828.E44LocalVonMangoldtPivot: 18 module(s) moved to a separate extraction round; rh_gap_criterion: module RhGapCriterion.Round26B4PromotedPrototypeLemmas shares theorem names with another module (Comparator Challenge/Solution or duplicate names); extracted in its own round (a joint import silently keeps only one copy); rh_gap_criterion: module RhGapCriterion.ScientificRebuild20260829.SemanticMasterTerminal shares theorem names with another module (Comparator Challenge/Solution or duplicate names); extracted in its own round (a joint import silently keeps only one copy); rh_gap_criterion: module RhGapCriterion.ZeroPrimeIntruderExclusion shares theorem names with another module (Comparator Challenge/Solution or duplicate names); extracted in its own round (a joint import silently keeps only one copy)
- NON COMPILÉ: RiemannHypothesisProof (source plus récent), RiemannHypothesisProof.CompletedZetaZeroBound (source plus récent), RiemannHypothesisProof.ContactPrimeBlockOverlap (olean absent), RiemannHypothesisProof.HarmonicTower (source plus récent), RiemannHypothesisProof.PrimeHistory (source plus récent), RiemannHypothesisProof.RHV2ContactPrimeReadout (olean absent), RiemannHypothesisProof.RHV2FirstThreePrimeStage (olean absent), RiemannHypothesisProof.RHV2ForwardPrimeWindow (olean absent), RiemannHypothesisProof.RHV2GrammarFragment (source plus récent), RiemannHypothesisProof.RHV2Master (source plus récent), RiemannHypothesisProof.RHV2PivotFreeThreePrimeLocalization (olean absent), RiemannHypothesisProof.RHV2ThreeZeroOverlap (source plus récent), RiemannHypothesisProof.RHV2TwoZeroPrimeBridge (olean absent), RiemannHypothesisProof.Universalisation (source plus récent), RiemannHypothesisProof.ZeroGrammar (source plus récent)
- Orphelins: 14 (liste dans rh_gap_criterion_modules.tsv)
- mentions_RH par catégorie: iff: 68, RH en hypothèse/ailleurs: 40, conclusion RH: 235

| théorème | catégorie | hyp_count | axiomes | module |
|---|---|---|---|---|
| `RhGap.Q1_is_generic_control` | iff | 0 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round27FField33ProducerAudit |
| `RhGap.Q5_two_orientation_compatibility_iff_rh` | iff | 0 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round27FField33ProducerAudit |
| `RhGap.ScientificRebuild20260828.FINAL_SEMANTIC_LOCK_iff_riemannHypothesis` | iff | 0 | propext,Quot.sound,Classical.choice | RhGapCriterion.ScientificRebuild20260828.FinalSemanticLockStrengthAudit |
| `RhGap.ScientificRebuild20260828.FINAL_SEMANTIC_LOCK_of_riemannHypothesis` | RH en hypothèse/ailleurs | 1 | propext,Quot.sound,Classical.choice | RhGapCriterion.ScientificRebuild20260828.FinalSemanticLockStrengthAudit |
| `RhGap.ScientificRebuild20260828.finalSemanticLockIsTerminalStrength` | iff | 0 | propext,Quot.sound,Classical.choice | RhGapCriterion.ScientificRebuild20260828.RealObjectsSpine |
| `RhGap.ScientificRebuild20260828.riemannHypothesis_of_FINAL_SEMANTIC_LOCK` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RhGapCriterion.ScientificRebuild20260828.FinalClosureTarget |
| `RhGap.ScientificRebuild20260829.fiberedMZEqM_iff_riemannHypothesis` | iff | 0 | propext,Quot.sound,Classical.choice | RhGapCriterion.ScientificRebuild20260829.MirrorGapStrengthAudit |
| `RhGap.ScientificRebuild20260829.fiberedMZEqM_of_riemannHypothesis` | RH en hypothèse/ailleurs | 1 | propext,Quot.sound,Classical.choice | RhGapCriterion.ScientificRebuild20260829.MirrorGapStrengthAudit |
| `RhGap.ScientificRebuild20260829.riemannHypothesis_mirrorGapClosure_of_fiberedMZEqM` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RhGapCriterion.ScientificRebuild20260829.MirrorGapTerminalClosure |
| `RhGap.ScientificRebuild20260829.riemannHypothesis_of_fiberedMZEqM` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RhGapCriterion.ScientificRebuild20260829.ActualFiberedGrammar |
| `RhGap.ScientificRebuild20260829.routeA_universal_fiberedMZEqM_iff_RH` | iff | 0 | propext,Quot.sound,Classical.choice | RhGapCriterion.ScientificRebuild20260829.MirrorGapFourRouteAudit |
| `RhGap.ScientificRebuild20260829.routeD_endpointAssemblyProducer_iff_RH` | iff | 0 | propext,Quot.sound,Classical.choice | RhGapCriterion.ScientificRebuild20260829.MirrorGapFourRouteAudit |
| `RhGap.ScientificRebuild20260829.routeD_universal_memberReturn_iff_RH` | iff | 0 | propext,Quot.sound,Classical.choice | RhGapCriterion.ScientificRebuild20260829.MirrorGapFourRouteAudit |
| `RhGap.ScientificRebuild20260829.terminalSocket_is_rh_strength` | iff | 0 | propext,Quot.sound,Classical.choice | RhGapCriterion.ScientificRebuild20260829.TerminalSocketForceAudit |
| `RhGap.ScientificRebuild20260901.fullQuartetOffDoubleTransitionLocalization_iff_riemannHypothesis` | iff | 0 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round27PDoubleLocalizationStrengthAudit |
| `RhGap.SemanticTransportClosure20260821.P0_iff_riemannHypothesis` | iff | 0 | propext,Quot.sound,Classical.choice | RhGapCriterion.SemanticTransportClosure20260821.ProgressiveFiberedFirstReturnClosure |
| `RhGap.SemanticTransportClosure20260821.P0_of_riemannHypothesis` | RH en hypothèse/ailleurs | 1 | propext,Quot.sound,Classical.choice | RhGapCriterion.SemanticTransportClosure20260821.ProgressiveFiberedFirstReturnClosure |
| `RhGap.SemanticTransportClosure20260821.P1_iff_riemannHypothesis` | iff | 0 | propext,Quot.sound,Classical.choice | RhGapCriterion.SemanticTransportClosure20260821.ProgressiveFiberedFirstReturnClosure |
| `RhGap.SemanticTransportClosure20260821.P1_of_riemannHypothesis` | RH en hypothèse/ailleurs | 1 | propext,Quot.sound,Classical.choice | RhGapCriterion.SemanticTransportClosure20260821.ProgressiveFiberedFirstReturnClosure |
| `RhGap.SemanticTransportClosure20260821.P2_iff_riemannHypothesis` | iff | 0 | propext,Quot.sound,Classical.choice | RhGapCriterion.SemanticTransportClosure20260821.ProgressiveFiberedFirstReturnClosureP2 |
| `RhGap.SemanticTransportClosure20260821.P2_of_riemannHypothesis` | RH en hypothèse/ailleurs | 1 | propext,Quot.sound,Classical.choice | RhGapCriterion.SemanticTransportClosure20260821.ProgressiveFiberedFirstReturnClosureP2 |
| `RhGap.SemanticTransportClosure20260821.P3_iff_riemannHypothesis` | iff | 0 | propext,Quot.sound,Classical.choice | RhGapCriterion.SemanticTransportClosure20260821.ProgressiveFiberedFirstReturnClosureP3 |
| `RhGap.SemanticTransportClosure20260821.P3_of_riemannHypothesis` | RH en hypothèse/ailleurs | 1 | propext,Quot.sound,Classical.choice | RhGapCriterion.SemanticTransportClosure20260821.ProgressiveFiberedFirstReturnClosureP3 |
| `RhGap.SemanticTransportClosure20260821.firstReturnEndpointAssemblyProducer_iff_riemannHypothesis` | iff | 0 | propext,Quot.sound,Classical.choice | RhGapCriterion.SemanticTransportClosure20260821.PreR12MemberSensitiveAssemblyBoundary |
| `RhGap.SemanticTransportClosure20260821.firstReturnEndpointAssemblyProducer_of_riemannHypothesis` | RH en hypothèse/ailleurs | 1 | propext,Quot.sound,Classical.choice | RhGapCriterion.SemanticTransportClosure20260821.PreR12MemberSensitiveAssemblyBoundary |
| `RhGap.SemanticTransportClosure20260821.masterR12Producer_iff_riemannHypothesis` | iff | 0 | propext,Quot.sound,Classical.choice | RhGapCriterion.SemanticTransportClosure20260821.MasterSemanticClosure |
| `RhGap.SemanticTransportClosure20260821.masterR12Producer_of_riemannHypothesis` | RH en hypothèse/ailleurs | 1 | propext,Quot.sound,Classical.choice | RhGapCriterion.SemanticTransportClosure20260821.MasterSemanticClosure |
| `RhGap.SemanticTransportClosure20260821.partneredNaturality_iff_riemannHypothesis` | iff | 0 | propext,Quot.sound,Classical.choice | RhGapCriterion.SemanticTransportClosure20260821.TrueZeroClosure |
| `RhGap.SemanticTransportClosure20260821.partneredNaturality_of_riemannHypothesis` | RH en hypothèse/ailleurs | 1 | propext,Quot.sound,Classical.choice | RhGapCriterion.SemanticTransportClosure20260821.TrueZeroClosure |
| `RhGap.SemanticTransportClosure20260821.r1ThroughR11ProducesR12_iff_riemannHypothesis` | iff | 0 | propext,Quot.sound,Classical.choice | RhGapCriterion.SemanticTransportClosure20260821.MasterSemanticClosure |
| `RhGap.SemanticTransportClosure20260821.riemannHypothesis_of_P0` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RhGapCriterion.SemanticTransportClosure20260821.ProgressiveFiberedFirstReturnClosure |
| `RhGap.SemanticTransportClosure20260821.riemannHypothesis_of_P1` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RhGapCriterion.SemanticTransportClosure20260821.ProgressiveFiberedFirstReturnClosure |
| `RhGap.SemanticTransportClosure20260821.riemannHypothesis_of_P2` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RhGapCriterion.SemanticTransportClosure20260821.ProgressiveFiberedFirstReturnClosureP2 |
| `RhGap.SemanticTransportClosure20260821.riemannHypothesis_of_P3` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RhGapCriterion.SemanticTransportClosure20260821.ProgressiveFiberedFirstReturnClosureP3 |
| `RhGap.SemanticTransportClosure20260821.riemannHypothesis_of_firstReturnEndpointAssemblyProducer` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RhGapCriterion.SemanticTransportClosure20260821.PreR12MemberSensitiveAssemblyBoundary |
| `RhGap.SemanticTransportClosure20260821.riemannHypothesis_of_masterR12Producer` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RhGapCriterion.SemanticTransportClosure20260821.MasterSemanticClosure |
| `RhGap.SemanticTransportClosure20260821.riemannHypothesis_of_partneredNaturality` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RhGapCriterion.SemanticTransportClosure20260821.TrueZeroClosure |
| `RhGap.allConcreteRightHalfCountsZero_iff_riemannHypothesis` | iff | 0 | propext,Quot.sound,Classical.choice | RhGapCriterion.XiAGTerminalClosureEquivalences |
| `RhGap.allConcreteRightHalfCountsZero_of_riemannHypothesis` | RH en hypothèse/ailleurs | 1 | propext,Quot.sound,Classical.choice | RhGapCriterion.XiAGTerminalClosureEquivalences |
| `RhGap.all_trueZero_cross_operators_eq_swap_iff_rh` | iff | 0 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26ELPrimeHeightCrossOperatorFiber |
| `RhGap.all_trueZero_cross_operators_normal_iff_rh` | iff | 0 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26ELPrimeHeightCrossOperatorFiber |
| `RhGap.canonicalFiberedPartnershipOrientedCoherence_iff_rh` | iff | 0 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26FSFiberedPartnershipTDDRepair |
| `RhGap.canonicalFiberedPartnershipProvenance_no_terminal_strength` | iff | 0 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26FSFiberedPartnershipTDDRepair |
| `RhGap.commonFactorWeld_everywhere_is_rh` | conclusion RH | 4 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26FBReflectedSourceAudit |
| `RhGap.core_alone_cannot_close` | iff | 0 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26EZCanonicalCarrierCore |
| `RhGap.eventuallyConcreteRightHalfCountSubunit_iff_riemannHypothesis` | iff | 0 | propext,Quot.sound,Classical.choice | RhGapCriterion.XiAGTerminalClosureEquivalences |
| `RhGap.eventually_subunit_of_riemannHypothesis` | RH en hypothèse/ailleurs | 1 | propext,Quot.sound,Classical.choice | RhGapCriterion.XiAGTerminalClosureEquivalences |
| `RhGap.fidelity_is_strictly_necessary` | iff | 0 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26ENGrammarTowerZeroFidelityObject |
| `RhGap.fidelity_is_strictly_necessary_for_partnership` | iff | 0 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round27EFiberedPartnershipTDD |
| `RhGap.h1Determinant_iff_rh` | iff | 0 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26FGSixWayTerminalSocketMatrix |
| `RhGap.h2_iff_rh` | iff | 0 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26FGSixWayTerminalSocketMatrix |
| `RhGap.h3_iff_rh` | iff | 0 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26FGSixWayTerminalSocketMatrix |
| `RhGap.h4_iff_rh` | iff | 0 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26FGSixWayTerminalSocketMatrix |
| `RhGap.h5_iff_rh` | iff | 0 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26FGSixWayTerminalSocketMatrix |
| `RhGap.h6_iff_rh` | iff | 0 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26FGSixWayTerminalSocketMatrix |
| `RhGap.idealTerminalObject_forces_rh` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26EFIdealTerminalObject |
| `RhGap.noCertifiedMirrorOffSignature_iff_riemannHypothesis` | iff | 0 | propext,Quot.sound,Classical.choice | RhGapCriterion.XiAGCertifiedMirrorOffSignature |
| `RhGap.noCertifiedMirrorOffSignature_of_riemannHypothesis` | RH en hypothèse/ailleurs | 1 | propext,Quot.sound,Classical.choice | RhGapCriterion.XiAGCertifiedMirrorOffSignature |
| `RhGap.noRightZetaZero_iff_riemannHypothesis` | iff | 0 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26ECTerminalSocketClassification |
| `RhGap.noRightZetaZero_of_riemannHypothesis` | RH en hypothèse/ailleurs | 1 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26ECTerminalSocketClassification |
| `RhGap.orientedFidelitySurface_iff_rh` | iff | 0 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26FGSixWayTerminalSocketMatrix |
| `RhGap.orientedFidelitySurface_of_rh` | RH en hypothèse/ailleurs | 1 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26FGSixWayTerminalSocketMatrix |
| `RhGap.primeChannelRegularityBudget_iff_riemannHypothesis` | iff | 0 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26ECTerminalSocketClassification |
| `RhGap.primeForcedTwoScaleRatioRecurrence_iff_riemannHypothesis` | iff | 0 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26AKPrimeForcedRatioRecurrence |
| `RhGap.primeGrammarChannelAnalyticRightOfHalf_iff_riemannHypothesis` | iff | 0 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26ECTerminalSocketClassification |
| `RhGap.primeHeightCrossClosureObject_iff_rh` | iff | 0 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26EMPrimeHeightCrossClosureObject |
| `RhGap.primeHeightSquareBridge_zero_iff_rh` | iff | 0 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26EJPrimeHeightSquareBridge |
| `RhGap.primeHeightSquareBridge_zero_of_rh` | RH en hypothèse/ailleurs | 1 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26EJPrimeHeightSquareBridge |
| `RhGap.primeScaleForcedRatioRecurrence_iff_riemannHypothesis` | iff | 0 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26AKPrimeForcedRatioRecurrence |
| `RhGap.rawRightHalfContourDecayCertificate_iff_riemannHypothesis` | iff | 0 | propext,Quot.sound,Classical.choice | RhGapCriterion.XiAGTerminalClosureEquivalences |
| `RhGap.re_eq_half_of_rh` | RH en hypothèse/ailleurs | 1 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26FGSixWayTerminalSocketMatrix |
| `RhGap.rh_is_only_conditional_here` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26EFIdealTerminalObject |
| `RhGap.rh_of_commonFactorWeld_everywhere` | conclusion RH | 4 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26EUOperatorWeldDichotomy |
| `RhGap.rh_of_h1` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26FGSixWayTerminalSocketMatrix |
| `RhGap.rh_of_h2` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26FGSixWayTerminalSocketMatrix |
| `RhGap.rh_of_h3` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26FGSixWayTerminalSocketMatrix |
| `RhGap.rh_of_h4` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26FGSixWayTerminalSocketMatrix |
| `RhGap.rh_of_h5` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26FGSixWayTerminalSocketMatrix |
| `RhGap.rh_of_h6` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26FGSixWayTerminalSocketMatrix |
| `RhGap.rh_of_orientedFidelitySurface` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26FGSixWayTerminalSocketMatrix |
| `RhGap.riemannHypothesis_of_allConcreteRightHalfCountsZero` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RhGapCriterion.XiAGTerminalClosureEquivalences |
| `RhGap.riemannHypothesis_of_budget` | conclusion RH | 2 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26DYRegularityBudgetSkeleton |
| `RhGap.riemannHypothesis_of_budgetFamily` | conclusion RH | 2 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26DZChebyshevFamilyClosure |
| `RhGap.riemannHypothesis_of_budget_unconditionalStrip` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26ECTerminalSocketClassification |
| `RhGap.riemannHypothesis_of_channel_and_rest_subexponential` | conclusion RH | 2 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26ALSpineRestGrowthReduction |
| `RhGap.riemannHypothesis_of_chebyshevFamily` | conclusion RH | 3 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26DZChebyshevFamilyClosure |
| `RhGap.riemannHypothesis_of_chebyshevFamily_only` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26EGChebyshevMellinBridge |
| `RhGap.riemannHypothesis_of_chebyshevFamily_unconditionalStrip` | conclusion RH | 2 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26ECTerminalSocketClassification |
| `RhGap.riemannHypothesis_of_fiberedPartnershipTDD` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round27EFiberedPartnershipTDD |
| `RhGap.riemannHypothesis_of_grammarTowerZeroFidelityObject` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26ENGrammarTowerZeroFidelityObject |
| `RhGap.riemannHypothesis_of_grammarTowerZeroFidelityObject_via_swap` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26ENGrammarTowerZeroFidelityObject |
| `RhGap.riemannHypothesis_of_idealTerminalObject` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26EFIdealTerminalObject |
| `RhGap.riemannHypothesis_of_noCertifiedMirrorOffSignature` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RhGapCriterion.XiAGCertifiedMirrorOffSignature |
| `RhGap.riemannHypothesis_of_noRightZetaZero` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26ECTerminalSocketClassification |
| `RhGap.riemannHypothesis_of_orientedBalance` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26EMPrimeHeightCrossClosureObject |
| `RhGap.riemannHypothesis_of_orientedFidelity_alone` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26ENGrammarTowerZeroFidelityObject |
| `RhGap.riemannHypothesis_of_primeHeightCrossClosureObject` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26EMPrimeHeightCrossClosureObject |
| `RhGap.riemannHypothesis_of_primeHeightCrossClosureObject_via_swap` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26EMPrimeHeightCrossClosureObject |
| `RhGap.riemannHypothesis_of_primeHeightSquareBridge` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26EJPrimeHeightSquareBridge |
| `RhGap.riemannHypothesis_of_primeHeightSquareBridge_reflection` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26EJPrimeHeightSquareBridge |
| `RhGap.riemannHypothesis_of_singlePrimeScaleCharacterCoincidence` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26AMPrimeScaleCharacterFaithfulness |
| `RhGap.riemannHypothesis_of_symmetric_budget` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26DYRegularityBudgetSkeleton |
| `RhGap.riemannHypothesis_of_unifiedCommonE44ContactProducer` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RhGapCriterion.TrueZeroCommonContactProducerAudit |
| `RhGap.riemannHypothesis_of_universal_mirrorBranchCoincidence` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RhGapCriterion.SemanticProofSpine |
| `RhGap.riemann_hypothesis_from_R_and_innovation_window_subexponential` | conclusion RH | 2 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26B4InnovationTerminalPremise |
| `RhGap.riemann_hypothesis_from_R_and_zero_reconstructed_innovation_window_subexponential` | conclusion RH | 2 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26B4InnovationTerminalPremise |
| `RhGap.riemann_hypothesis_from_left_half_bound` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26Round27RHClosure |
| `RhGap.riemann_hypothesis_from_midpoint_majorant_subexponential` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26B4PrimeGapExactMellinFullSandwich |
| `RhGap.riemann_hypothesis_from_prime_gap_exact_mellin_subexponential` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26B4PrimeGapExactMellinCancellation |
| `RhGap.riemann_hypothesis_from_scale_four_subexponential` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26Round27RHClosure |
| `RhGap.riemann_hypothesis_from_thetaMellin_subexponential` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26M58ScaleFourEquivalence |
| `RhGap.riemann_hypothesis_of_annular_accumulation` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26B4ProjectedAnnularAccumulation |
| `RhGap.riemann_hypothesis_of_primeForcedTwoScaleRatioRecurrence` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26AKPrimeForcedRatioRecurrence |
| `RhGap.riemann_hypothesis_of_primeScaleForcedRatioRecurrence` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26AKPrimeForcedRatioRecurrence |
| `RhGap.sectorContinuation_pointwise_not_a_lock` | iff | 0 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26FBReflectedSourceAudit |
| `RhGap.separation_32_cannot_produce_33` | iff | 0 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round27FField33ProducerAudit |
| `RhGap.singlePrimeScaleCharacterCoincidence_iff_riemannHypothesis` | iff | 0 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26AMPrimeScaleCharacterFaithfulness |
| `RhGap.singlePrimeScaleCharacterCoincidence_of_riemannHypothesis` | RH en hypothèse/ailleurs | 1 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26AMPrimeScaleCharacterFaithfulness |
| `RhGap.sixWay_matrix_is_one_reformulation` | iff | 0 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26FGSixWayTerminalSocketMatrix |
| `RhGap.strictRightDecayCertificate_iff_riemannHypothesis` | iff | 0 | propext,Quot.sound,Classical.choice | RhGapCriterion.XiAGTerminalClosureEquivalences |
| `RhGap.strictRightDecayCertificate_of_riemannHypothesis` | RH en hypothèse/ailleurs | 1 | propext,Quot.sound,Classical.choice | RhGapCriterion.XiAGTerminalClosureEquivalences |
| `RhGap.terminalImplicationForceAccounting` | iff | 1 | propext,Quot.sound,Classical.choice | RhGapCriterion.SemanticProofSpine |
| `RhGap.trueZeroLoopPowerBoundedCofinal_forces_rh` | conclusion RH | 2 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26EBTrueZeroLoopPowerBounded |
| `RhGap.trueZeroLoopPowerBounded_canonicalBlock_forces_rh` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26EBTrueZeroLoopPowerBounded |
| `RhGap.trueZeroLoopPowerBounded_canonicalBlock_iff_riemannHypothesis` | iff | 0 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26ECTerminalSocketClassification |
| `RhGap.trueZeroLoopPowerBounded_forces_rh` | conclusion RH | 2 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26EBTrueZeroLoopPowerBounded |
| `RhGap.trueZeroLoopPowerBounded_iff_rh` | iff | 1 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26EBTrueZeroLoopPowerBounded |
| `RhGap.trueZeroLoopPowerBounded_of_rh` | RH en hypothèse/ailleurs | 1 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26EBTrueZeroLoopPowerBounded |
| `RhGap.trueZeroPrimeChannelEnergyBounded_iff_riemannHypothesis` | iff | 0 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26ECTerminalSocketClassification |
| `RhGap.trueZeroPrimePowerIntervalRealization_forces_rh` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26EATrueZeroGrammarHolonomyTarget |
| `RhGap.trueZeroPrimePowerIntervalRealization_iff_rh` | iff | 0 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26EATrueZeroGrammarHolonomyTarget |
| `RhGap.trueZeroRightHalfPlane_forces_rh` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26EBTrueZeroLoopPowerBounded |
| `RhGap.trueZeroRightHalfPlane_iff_riemannHypothesis` | iff | 0 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26ECTerminalSocketClassification |
| `RhGap.trueZeroTowerTransportBounded_iff_riemannHypothesis` | iff | 0 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26ECTerminalSocketClassification |
| `RhGap.twoBaseReflectedLaurentEquality_iff_rh` | iff | 0 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round27GTwoBaseReflectedLaurentTDD |
| `RhGap.unconditional_law_produces_field33_iff_rh` | iff | 1 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round27FField33ProducerAudit |
| `RhGap.unifiedCommonE44ContactProducer_iff_riemannHypothesis` | iff | 0 | propext,Quot.sound,Classical.choice | RhGapCriterion.TrueZeroCommonContactProducerAudit |
| `RhGap.unifiedCommonE44ContactProducer_of_riemannHypothesis` | RH en hypothèse/ailleurs | 1 | propext,Quot.sound,Classical.choice | RhGapCriterion.TrueZeroCommonContactProducerAudit |
| `RhGap.unifiedKnownConstraintsProduceR12_iff_riemannHypothesis` | iff | 0 | propext,Quot.sound,Classical.choice | RhGapCriterion.UnifiedTrueZeroConstraintClosure |
| `RhGap.uniformCarrierBound_forces_rh` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26EHUniformCarrierBoundTest |
| `RhGap.uniformCarrierBound_iff_rh` | iff | 0 | propext,Quot.sound,Classical.choice | RhGapCriterion.Round26EHUniformCarrierBoundTest |
| `RhGap.universal_mirrorBranchCoincidence_iff_rh` | iff | 0 | propext,Quot.sound,Classical.choice | RhGapCriterion.SemanticProofSpine |
| `RiemannHypothesisProof.ChebyshevRelationDeterminesLocalArithmeticVariation` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.ChebyshevVonMangoldt |
| `RiemannHypothesisProof.ConjugateForZeroIsDistinctFromZeroNonTrivial` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.ZeroSymmetries |
| `RiemannHypothesisProof.ConjugateForZeroIsZeroNonTrivial` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.ZeroSymmetries |
| `RiemannHypothesisProof.ConjugateForZeroOpposesGamma` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.ZeroSymmetries |
| `RiemannHypothesisProof.ConjugateForZeroPreservesBeta` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.ZeroSymmetries |
| `RiemannHypothesisProof.ConjugateForZeroPreservesMultiplicity` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.ZeroSymmetries |
| `RiemannHypothesisProof.ContactsRecoverBeta` | conclusion RH | 3 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.ContactGeometry |
| `RiemannHypothesisProof.ContactsRecoverGamma` | conclusion RH | 3 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.ContactGeometry |
| `RiemannHypothesisProof.ContactsRecoverZeroIdentity` | conclusion RH | 4 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.ContactGeometry |
| `RiemannHypothesisProof.DistinctPrimeHistoryPositionsHavePositiveSeparation` | conclusion RH | 1 | Classical.choice,propext,Quot.sound | RiemannHypothesisProof.PrimeGrammarStrictPositivity |
| `RiemannHypothesisProof.EveryCompensatingZeroMustBelongToCompleteNonTrivialZeroSource` | conclusion RH | 2 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.TrivialZeroGeometry |
| `RiemannHypothesisProof.FunctionalMirrorComplementsBeta` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.ZeroSymmetries |
| `RiemannHypothesisProof.FunctionalMirrorEqualsZeroIffCentral` | iff | 0 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.ZeroSymmetries |
| `RiemannHypothesisProof.FunctionalMirrorForZeroIsZeroNonTrivial` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.ZeroSymmetries |
| `RiemannHypothesisProof.FunctionalMirrorIsInvolutive` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.ZeroSymmetries |
| `RiemannHypothesisProof.FunctionalMirrorPreservesGamma` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.ZeroSymmetries |
| `RiemannHypothesisProof.FunctionalMirrorPreservesMultiplicity` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.ZeroSymmetries |
| `RiemannHypothesisProof.FunctionalQuartetDoesNotModifyZeroTrivialFamily` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.TrivialZeroGeometry |
| `RiemannHypothesisProof.MultiplicityForZero_eq_canonical` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.ZeroObjects |
| `RiemannHypothesisProof.NonCentralFunctionalMirrorCannotShareSameContacts` | RH en hypothèse/ailleurs | 2 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.ContactGeometry |
| `RiemannHypothesisProof.NonCentralFunctionalMirrorIsDistinct` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.ZeroSymmetries |
| `RiemannHypothesisProof.NonCentralFunctionalQuartetHasFourDistinctZeros` | conclusion RH | 2 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.ZeroSymmetries |
| `RiemannHypothesisProof.PrimeGrammarBlockGapIsStrictlyPositive` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.PrimeGrammarStrictPositivity |
| `RiemannHypothesisProof.PrimeGrammarExcludesNullGap` | conclusion RH | 0 | Classical.choice,propext,Quot.sound | RiemannHypothesisProof.PrimeGrammarStrictPositivity |
| `RiemannHypothesisProof.PrimeGrammarGapIsStrictlyPositive` | conclusion RH | 0 | Classical.choice,propext,Quot.sound | RiemannHypothesisProof.PrimeGrammarStrictPositivity |
| `RiemannHypothesisProof.PrimeGrammarIsImmutableAndExcludesNullity` | conclusion RH | 0 | Classical.choice,propext,Quot.sound | RiemannHypothesisProof.PrimeGrammarStrictPositivity |
| `RiemannHypothesisProof.PrimeHistoryFromZerosEqualsPrimeHistory` | conclusion RH | 0 | Classical.choice,propext,Quot.sound | RiemannHypothesisProof.PrimeHistoryFromZeros |
| `RiemannHypothesisProof.PrimeHistoryFromZerosInheritsStrictPositivity` | conclusion RH | 0 | Classical.choice,propext,Quot.sound | RiemannHypothesisProof.PrimeHistoryFromZeros |
| `RiemannHypothesisProof.PrimeHistoryFromZerosPreservesDistinctPrimePositions` | conclusion RH | 1 | Classical.choice,propext,Quot.sound | RiemannHypothesisProof.PrimeHistoryFromZeros |
| `RiemannHypothesisProof.SameRealContactPairGivesSameZero` | RH en hypothèse/ailleurs | 7 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.ContactGeometry |
| `RiemannHypothesisProof.TrueNontrivialZero.gamma_pos` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.RHV2ZeroIdentity |
| `RiemannHypothesisProof.TrueNontrivialZero.isTrue` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.RHV2ZeroIdentity |
| `RiemannHypothesisProof.TrueNontrivialZero.mk.congr_simp` | conclusion RH | 3 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.RHV2ZeroIdentity |
| `RiemannHypothesisProof.VonMangoldtReconstructsGapForPrime` | conclusion RH | 0 | Classical.choice,propext,Quot.sound | RiemannHypothesisProof.ChebyshevVonMangoldt |
| `RiemannHypothesisProof.VonMangoldtReconstructsPrimeCount` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.ChebyshevVonMangoldt |
| `RiemannHypothesisProof.VonMangoldtReconstructsPrimeGrammarFamily` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.ChebyshevVonMangoldt |
| `RiemannHypothesisProof.VonMangoldtReconstructsPrimeGrammarGap` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.ChebyshevVonMangoldt |
| `RiemannHypothesisProof.VonMangoldtReconstructsPrimeGrammarPattern` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.ChebyshevVonMangoldt |
| `RiemannHypothesisProof.VonMangoldtReconstructsPrimeGrammarTransition` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.ChebyshevVonMangoldt |
| `RiemannHypothesisProof.VonMangoldtReconstructsPrimePosition` | conclusion RH | 0 | Classical.choice,propext,Quot.sound | RiemannHypothesisProof.ChebyshevVonMangoldt |
| `RiemannHypothesisProof.VonMangoldtReconstructsWholePrimeGrammar` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.ChebyshevVonMangoldt |
| `RiemannHypothesisProof.VonMangoldtRelationDeterminesPrimePosition` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.ChebyshevVonMangoldt |
| `RiemannHypothesisProof.VonMangoldtRelationDeterminesPrimePresence` | iff | 0 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.ChebyshevVonMangoldt |
| `RiemannHypothesisProof.VonMangoldtRelationRigidifiesPrimeHistory` | conclusion RH | 2 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.ChebyshevVonMangoldt |
| `RiemannHypothesisProof.ZeroMultiplicityIsIntegral` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.ZeroObjects |
| `RiemannHypothesisProof.ZeroNonTrivial.im_ne_zero` | RH en hypothèse/ailleurs | 1 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.ZeroSymmetries |
| `RiemannHypothesisProof.ZeroNonTrivial.isZero` | RH en hypothèse/ailleurs | 1 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.ZeroObjects |
| `RiemannHypothesisProof.ZeroNonTrivial.mk'` | conclusion RH | 3 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.ZeroObjects |
| `RiemannHypothesisProof.ZeroNonTrivial.ne_neg_nat` | RH en hypothèse/ailleurs | 1 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.ZeroObjects |
| `RiemannHypothesisProof.ZeroNonTrivial.ne_one` | RH en hypothèse/ailleurs | 1 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.ZeroObjects |
| `RiemannHypothesisProof.ZeroNonTrivial.notZeroTrivial` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.ZeroObjects |
| `RiemannHypothesisProof.ZeroNonTrivial.re_lt_one` | RH en hypothèse/ailleurs | 1 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.ZeroObjects |
| `RiemannHypothesisProof.ZeroNonTrivial.re_pos` | RH en hypothèse/ailleurs | 1 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.ZeroObjects |
| `RiemannHypothesisProof.ZeroNonTrivialBetaLessThanOne` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.ZeroObjects |
| `RiemannHypothesisProof.ZeroNonTrivialBetaPositive` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.ZeroObjects |
| `RiemannHypothesisProof.ZeroNonTrivialGammaNonZero` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.ZeroSymmetries |
| `RiemannHypothesisProof.ZeroNonTrivialIsNotZeroTrivial` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.ZeroObjects |
| `RiemannHypothesisProof.ZeroNonTrivialIsZeroZeta` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.ZeroObjects |
| `RiemannHypothesisProof.ZeroNonTrivialMultiplicityPositive` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.ZetaReflection |
| `RiemannHypothesisProof.ZeroNonTrivialMultiplicityPositive'` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.ZeroObjects |
| `RiemannHypothesisProof.ZeroNonTrivial_eq_canonical` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.ZeroObjects |
| `RiemannHypothesisProof.ZeroNonTrivial_of_riemannZeta_eq_zero` | conclusion RH | 3 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.CriticalStripConfinement |
| `RiemannHypothesisProof.ZeroTrivialAndZeroNonTrivialAreDisjoint` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.ZeroObjects |
| `RiemannHypothesisProof.ZeroTrivialFamilyIsFixed` | iff | 0 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.ZeroObjects |
| `RiemannHypothesisProof.ZeroTrivialFamilyIsFixedUnitBackground` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.TrivialZeroGeometry |
| `RiemannHypothesisProof.ZeroTrivialHasNoContactGeometry` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.TrivialZeroGeometry |
| `RiemannHypothesisProof.ZeroTrivialHasRealNegativeCoordinate` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.ZeroObjects |
| `RiemannHypothesisProof.ZeroTrivialHasZeroGamma` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.ZeroObjects |
| `RiemannHypothesisProof.ZeroTrivialIsFixedByConjugation` | RH en hypothèse/ailleurs | 1 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.ZeroObjects |
| `RiemannHypothesisProof.ZeroTrivialIsZeroZeta` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.ZeroObjects |
| `RiemannHypothesisProof.ZeroTrivialMirrorStaysAtZeroHeight` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.TrivialZeroGeometry |
| `RiemannHypothesisProof.ZeroTrivialMultiplicityIsOne` | RH en hypothèse/ailleurs | 1 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.TrivialZeroGeometry |
| `RiemannHypothesisProof.ZeroTrivial_eq_canonical` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.ZeroObjects |
| `RiemannHypothesisProof.ZeroTrivial_of_riemannZeta_eq_zero_of_re_nonpos` | conclusion RH | 2 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.CriticalStripConfinement |
| `RiemannHypothesisProof.ZeroZetaHasZeroValue` | RH en hypothèse/ailleurs | 1 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.ZeroObjects |
| `RiemannHypothesisProof.ZerosReconstructFamilyForPrime` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.PrimeHistoryFromZeros |
| `RiemannHypothesisProof.ZerosReconstructGapForPrime` | conclusion RH | 0 | Classical.choice,propext,Quot.sound | RiemannHypothesisProof.PrimeHistoryFromZeros |
| `RiemannHypothesisProof.ZerosReconstructPatternForPrime` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.PrimeHistoryFromZeros |
| `RiemannHypothesisProof.ZerosReconstructPrimeCount` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.PrimeHistoryFromZeros |
| `RiemannHypothesisProof.ZerosReconstructPrimePositions` | conclusion RH | 0 | Classical.choice,propext,Quot.sound | RiemannHypothesisProof.PrimeHistoryFromZeros |
| `RiemannHypothesisProof.ZerosReconstructTransitionForPrime` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.PrimeHistoryFromZeros |
| `RiemannHypothesisProof.ZerosReconstructTransitionOrderForPrime` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.PrimeHistoryFromZeros |
| `RiemannHypothesisProof.ZerosReconstructWeightedPrimeCount` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.PrimeHistoryFromZeros |
| `RiemannHypothesisProof.ZerosReconstructWholePrimeGrammar` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.PrimeHistoryFromZeros |
| `RiemannHypothesisProof.functionalMirror_trueNontrivialZero_beta` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.RHV2ZeroIdentity |
| `RiemannHypothesisProof.functionalMirror_trueNontrivialZero_gamma` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.RHV2ZeroIdentity |
| `RiemannHypothesisProof.noRealZetaZeroInOpenUnitSegment` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.RealSegmentNonvanishing |
| `RiemannHypothesisProof.noRealZetaZeroInOpenUnitSegment_of_completedZeta₀_norm_lt_four` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.RealSegmentNonvanishing |
| `RiemannHypothesisProof.no_member_substitution` | RH en hypothèse/ailleurs | 1 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.RHV2ZeroIdentity |
| `RiemannHypothesisProof.not_ZeroTrivial_of_re_pos` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.ZeroObjects |
| `RiemannHypothesisProof.off_member_ne_mirror` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.RHV2ZeroIdentity |
| `RiemannHypothesisProof.off_quartet_four_distinct` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.RHV2ZeroIdentity |
| `RiemannHypothesisProof.off_quartet_multiplicity_lock` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.RHV2ZeroIdentity |
| `RiemannHypothesisProof.off_upperPair_sameHeight_distinctBeta` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.RHV2ZeroIdentity |
| `RiemannHypothesisProof.same_member_all_readings` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.RHV2ZeroIdentity |
| `RiemannHypothesisProof.trivial_nontrivial_disjoint` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.RHV2ZeroIdentity |
| `RiemannHypothesisProof.trueZero_individual_identity` | conclusion RH | 0 |  | RiemannHypothesisProof.RHV2ZeroIdentity |
| `RiemannHypothesisProof.trueZero_is_source_member` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.RHV2ZeroIdentity |
| `RiemannHypothesisProof.zeroBeta_def` | conclusion RH | 0 |  | RiemannHypothesisProof.ZeroObjects |
| `RiemannHypothesisProof.zeroGamma_def` | conclusion RH | 0 |  | RiemannHypothesisProof.ZeroObjects |
| `RiemannHypothesisProof.Efac_ne_zero` | conclusion RH | 2 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.ZetaReflection |
| `RiemannHypothesisProof.analyticAt_Efac` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.ZetaReflection |
| `RiemannHypothesisProof.CanonicalContactCell.endpoint_convention_sound` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.RHV2CanonicalPrimeCell |
| `RiemannHypothesisProof.CanonicalContactCell.left_ge_two` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.RHV2CanonicalPrimeCell |
| `RiemannHypothesisProof.CanonicalContactCell.left_zero_count_floor_eq_startRank` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.RHV2CanonicalPrimeCell |
| `RiemannHypothesisProof.CanonicalContactCell.localPrimeCount_eq_three_iff_right_eq_left_add_three` | iff | 0 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.RHV2CanonicalPrimeCell |
| `RiemannHypothesisProof.CanonicalContactCell.occurrence_pair_distinct` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.RHV2VonMangoldtCellRigidity |
| `RiemannHypothesisProof.CanonicalContactCell.right_ge_two` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.RHV2CanonicalPrimeCell |
| `RiemannHypothesisProof.CanonicalContactCell.startRank_eq_floor_piReal_left` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.RHV2CanonicalPrimeCell |
| `RiemannHypothesisProof.CanonicalContactCell.three_candidate_primes` | conclusion RH | 0 | propext,Classical.choice,Quot.sound | RiemannHypothesisProof.RHV2VonMangoldtCellRigidity |
| `RiemannHypothesisProof.CanonicalContactCell.three_candidate_primes_strictly_ordered` | conclusion RH | 0 | Classical.choice,propext,Quot.sound | RiemannHypothesisProof.RHV2VonMangoldtCellRigidity |
| `RiemannHypothesisProof.CanonicalContactCell.two_candidate_gaps_positive` | conclusion RH | 0 | Classical.choice,propext,Quot.sound | RiemannHypothesisProof.RHV2VonMangoldtCellRigidity |
| `RiemannHypothesisProof.CanonicalContactCell.vonMangoldt_incomingGap_lock` | conclusion RH | 0 | Classical.choice,propext,Quot.sound | RiemannHypothesisProof.RHV2VonMangoldtCellRigidity |
| `RiemannHypothesisProof.CanonicalContactCell.vonMangoldt_leftPrime_lock` | conclusion RH | 0 | Classical.choice,propext,Quot.sound | RiemannHypothesisProof.RHV2VonMangoldtCellRigidity |
| `RiemannHypothesisProof.CanonicalContactCell.vonMangoldt_left_count_lock` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.RHV2CanonicalPrimeCell |
| `RiemannHypothesisProof.CanonicalContactCell.vonMangoldt_local_count_lock` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.RHV2CanonicalPrimeCell |
| `RiemannHypothesisProof.CanonicalContactCell.vonMangoldt_occurrence_pair_lock` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.RHV2VonMangoldtCellRigidity |
| `RiemannHypothesisProof.CanonicalContactCell.vonMangoldt_outgoingGap_lock` | conclusion RH | 0 | Classical.choice,propext,Quot.sound | RiemannHypothesisProof.RHV2VonMangoldtCellRigidity |
| `RiemannHypothesisProof.CanonicalContactCell.vonMangoldt_pivot_lock` | conclusion RH | 0 | Classical.choice,propext,Quot.sound | RiemannHypothesisProof.RHV2VonMangoldtCellRigidity |
| `RiemannHypothesisProof.CanonicalContactCell.vonMangoldt_rightPrime_lock` | conclusion RH | 0 | Classical.choice,propext,Quot.sound | RiemannHypothesisProof.RHV2VonMangoldtCellRigidity |
| `RiemannHypothesisProof.CanonicalContactCell.vonMangoldt_right_count_lock` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.RHV2CanonicalPrimeCell |
| `RiemannHypothesisProof.CanonicalPrimeEvent.centerPrime_isPrime` | conclusion RH | 0 | propext,Classical.choice,Quot.sound | RiemannHypothesisProof.CanonicalPrimeEvent |
| `RiemannHypothesisProof.CanonicalPrimeEvent.centerPrime_ofTwoTransitionStart` | conclusion RH | 0 | Classical.choice,propext,Quot.sound | RiemannHypothesisProof.CanonicalPrimeEvent |
| `RiemannHypothesisProof.CanonicalPrimeEvent.distinctEvents_haveNonNullRelation` | RH en hypothèse/ailleurs | 1 | Classical.choice,propext,Quot.sound | RiemannHypothesisProof.CanonicalPrimeEvent |
| `RiemannHypothesisProof.CanonicalPrimeEvent.eq_of_centerPrime_eq` | RH en hypothèse/ailleurs | 1 | Classical.choice,propext,Quot.sound | RiemannHypothesisProof.CanonicalPrimeEvent |
| `RiemannHypothesisProof.CanonicalPrimeEvent.piCount_centerPrime` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.CanonicalPrimeEvent |
| `RiemannHypothesisProof.CanonicalPrimeEvent.reconstructedGrammar_eq_eventGrammar` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.CanonicalPrimeEvent |
| `RiemannHypothesisProof.CanonicalPrimeEvent.relationIsNull_iff_eq` | iff | 0 | Classical.choice,propext,Quot.sound | RiemannHypothesisProof.CanonicalPrimeEvent |
| `RiemannHypothesisProof.CanonicalPrimeEvent.same_centerPrime_rigidifies_environment` | RH en hypothèse/ailleurs | 1 | Classical.choice,propext,Quot.sound | RiemannHypothesisProof.CanonicalPrimeEvent |
| `RiemannHypothesisProof.CanonicalPrimeEvent.threePrimeWindow` | conclusion RH | 0 | Classical.choice,propext,Quot.sound | RiemannHypothesisProof.CanonicalPrimeEvent |
| `RiemannHypothesisProof.CanonicalPrimeEvent.vonMangoldt_incomingGap_lock` | conclusion RH | 0 | Classical.choice,propext,Quot.sound | RiemannHypothesisProof.CanonicalPrimeEvent |
| `RiemannHypothesisProof.CanonicalPrimeEvent.vonMangoldt_outgoingGap_lock` | conclusion RH | 0 | Classical.choice,propext,Quot.sound | RiemannHypothesisProof.CanonicalPrimeEvent |
| `RiemannHypothesisProof.CanonicalPrimeEvent.vonMangoldt_position_lock` | conclusion RH | 0 | Classical.choice,propext,Quot.sound | RiemannHypothesisProof.CanonicalPrimeEvent |
| `RiemannHypothesisProof.CenterForZeroIsOccupiedByCentralPrimeForZero` | conclusion RH | 0 | Classical.choice,propext,Quot.sound | RiemannHypothesisProof.PrimeEnvironment |
| `RiemannHypothesisProof.CentralPrimeDeterminesSameEncZAndMEvent` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.PrimeEnvironment |
| `RiemannHypothesisProof.CentralPrimeForZeroBelongsToPrimeAlgebraicAxis` | conclusion RH | 0 | propext,Classical.choice,Quot.sound | RiemannHypothesisProof.PrimeEnvironment |
| `RiemannHypothesisProof.CentralPrimeForZeroBelongsToSamePrimeBlock` | conclusion RH | 0 | Classical.choice,propext,Quot.sound | RiemannHypothesisProof.PrimeBlockFirstReturn |
| `RiemannHypothesisProof.CentralPrimeForZeroIsPrime` | conclusion RH | 0 | propext,Classical.choice,Quot.sound | RiemannHypothesisProof.PrimeEnvironment |
| `RiemannHypothesisProof.CollectiveCompensationDoesNotEraseIndividualZero` | RH en hypothèse/ailleurs | 3 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.NonCompensation |
| `RiemannHypothesisProof.ContactsRecoverIndividualZeroData` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.NonCompensation |
| `RiemannHypothesisProof.FirstReturnContactsRecoverSameBeta` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.PrimeBlockFirstReturn |
| `RiemannHypothesisProof.FirstReturnContactsRecoverSameGamma` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.PrimeBlockFirstReturn |
| `RiemannHypothesisProof.FirstReturnContactsRecoverSameZero` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.PrimeBlockFirstReturn |
| `RiemannHypothesisProof.FirstReturnForPrimeHasNoEarlierSameGrammarState` | conclusion RH | 1 | Classical.choice,propext,Quot.sound | RiemannHypothesisProof.PrimeBlockFirstReturn |
| `RiemannHypothesisProof.FirstReturnForPrimeHasSameGrammarState` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.PrimeBlockFirstReturn |
| `RiemannHypothesisProof.FirstReturnForPrimeIsUnique` | RH en hypothèse/ailleurs | 2 | Classical.choice,propext,Quot.sound | RiemannHypothesisProof.PrimeBlockFirstReturn |
| `RiemannHypothesisProof.FirstReturnPreservesFunctionalMirrorDifference` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.PrimeBlockFirstReturn |
| `RiemannHypothesisProof.FirstReturnPreservesRadialDeformationForZero` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.PrimeBlockFirstReturn |
| `RiemannHypothesisProof.HarmonicTower.mk.congr_simp` | conclusion RH | 5 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.RHV2TrueContacts |
| `RiemannHypothesisProof.HarmonicTowerPreservesIndividualZeroReading` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.NonCompensation |
| `RiemannHypothesisProof.HarmonicTowerPreservesSameZeroAcrossFirstReturn` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.PrimeBlockFirstReturn |
| `RiemannHypothesisProof.IndividualZeroReadingRequiresContactRecoverability` | RH en hypothèse/ailleurs | 7 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.NonCompensation |
| `RiemannHypothesisProof.NonCentralFirstReturnCannotEraseRadialDeformation` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.PrimeBlockFirstReturn |
| `RiemannHypothesisProof.NonCentralFunctionalMirrorContradiction_of_samePassageComposition` | RH en hypothèse/ailleurs | 3 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.RiemannHypothesis |
| `RiemannHypothesisProof.NonCentralFunctionalMirrorCreatesActualZeroGapReadout` | conclusion RH | 2 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.SamePassageGrammar |
| `RiemannHypothesisProof.NonCentralMirrorHasActualNullZeroPassageAndPositivePrimePlace` | conclusion RH | 2 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.SamePassageGrammar |
| `RiemannHypothesisProof.NonCentralMirrorSameEventContactsRecoverMember` | conclusion RH | 2 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.SamePassageGrammar |
| `RiemannHypothesisProof.NonCentralMirrorSameEventPrimeGrammarIsCanonical` | conclusion RH | 2 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.SamePassageGrammar |
| `RiemannHypothesisProof.NonCentralMirrorSameEventVonMangoldtGapLock` | conclusion RH | 2 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.SamePassageGrammar |
| `RiemannHypothesisProof.PrimeBlockContainsSuccessivePrimes` | conclusion RH | 0 | propext,Classical.choice,Quot.sound | RiemannHypothesisProof.PrimeBlockFirstReturn |
| `RiemannHypothesisProof.PrimeBlockDeterminesMaintenancesAndChanges` | iff | 0 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.PrimeBlockFirstReturn |
| `RiemannHypothesisProof.PrimeBlockDeterminesOrder` | conclusion RH | 0 | Classical.choice,propext,Quot.sound | RiemannHypothesisProof.PrimeBlockFirstReturn |
| `RiemannHypothesisProof.PrimeBlockDeterminesPatternsAndFamilies` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.PrimeBlockFirstReturn |
| `RiemannHypothesisProof.PrimeBlockDeterminesTransitions` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.PrimeBlockFirstReturn |
| `RiemannHypothesisProof.PrimeEnvironmentIncomingGapPositive` | conclusion RH | 0 | Classical.choice,propext,Quot.sound | RiemannHypothesisProof.PrimeEnvironment |
| `RiemannHypothesisProof.PrimeEnvironmentOutgoingGapPositive` | conclusion RH | 0 | Classical.choice,propext,Quot.sound | RiemannHypothesisProof.PrimeEnvironment |
| `RiemannHypothesisProof.PrimeHistoryDeterminesFirstReturnForPrime` | conclusion RH | 0 | Classical.choice,propext,Quot.sound | RiemannHypothesisProof.PrimeBlockFirstReturn |
| `RiemannHypothesisProof.PrimeHistoryDeterminesPrimeBlock` | conclusion RH | 0 | Classical.choice,propext,Quot.sound | RiemannHypothesisProof.PrimeBlockFirstReturn |
| `RiemannHypothesisProof.PrimeHistoryFirstReturnRestoresGrammarState` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.PrimeBlockFirstReturn |
| `RiemannHypothesisProof.RiemannHypothesis_of_SamePassageGrammaticalRelationIsPreserved` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.SamePassageGrammar |
| `RiemannHypothesisProof.RiemannHypothesis_proved_of_samePassageComposition` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.RiemannHypothesis |
| `RiemannHypothesisProof.SameCentralPrimeDeterminesSamePrimeEnvironment` | conclusion RH | 1 | Classical.choice,propext,Quot.sound | RiemannHypothesisProof.PrimeEnvironment |
| `RiemannHypothesisProof.SameCentralPrimeDeterminesSamePrimeEvent` | RH en hypothèse/ailleurs | 1 | Classical.choice,propext,Quot.sound | RiemannHypothesisProof.PrimeEnvironment |
| `RiemannHypothesisProof.SamePassageGrammaticalRelationIsPreserved_iff_RiemannHypothesis` | iff | 0 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.SamePassageGrammar |
| `RiemannHypothesisProof.SamePassageGrammaticalRelationIsPreserved_of_RiemannHypothesis` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.SamePassageGrammar |
| `RiemannHypothesisProof.TwoTransitionPrimeBlockHasUniqueCentralPrime` | conclusion RH | 3 | propext,Classical.choice,Quot.sound | RiemannHypothesisProof.PrimeBlockFirstReturn |
| `RiemannHypothesisProof.ZeroGrammarPassage.index_lt` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.SamePassageGrammar |
| `RiemannHypothesisProof.ZeroIdentityIsPreservedAcrossWholeProof` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.NonCompensation |
| `RiemannHypothesisProof.ZeroNonTrivialIsCentral_of_SamePassageGrammaticalRelationIsPreserved` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.SamePassageGrammar |
| `RiemannHypothesisProof.ZeroNonTrivialIsCentral_proved_of_samePassageComposition` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.RiemannHypothesis |
| `RiemannHypothesisProof.sameHeight_distinctBeta_contacts_ne` | conclusion RH | 2 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.RHV2TrueContacts |
| `RiemannHypothesisProof.sameHeight_not_contact_identity` | conclusion RH | 2 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.RHV2TrueContacts |
| `RiemannHypothesisProof.tower_no_recentering` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.RHV2TrueContacts |
| `RiemannHypothesisProof.tower_preserves_beta` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.RHV2TrueContacts |
| `RiemannHypothesisProof.tower_preserves_gamma` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.RHV2TrueContacts |
| `RiemannHypothesisProof.tower_preserves_member` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.RHV2TrueContacts |
| `RiemannHypothesisProof.tower_preserves_off_distinction` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.RHV2TrueContacts |
| `RiemannHypothesisProof.trueContactCell_unique` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.RHV2TrueContacts |
| `RiemannHypothesisProof.trueContacts_exactly_two` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.RHV2TrueContacts |
| `RiemannHypothesisProof.trueContacts_left_ge_two` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.RHV2TrueContacts |
| `RiemannHypothesisProof.trueContacts_member_injective` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.RHV2TrueContacts |
| `RiemannHypothesisProof.trueContacts_ordered` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.RHV2TrueContacts |
| `RiemannHypothesisProof.trueContacts_recover_beta` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.RHV2TrueContacts |
| `RiemannHypothesisProof.trueContacts_recover_gamma` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.RHV2TrueContacts |
| `RiemannHypothesisProof.trueContacts_recover_member` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.RHV2TrueContacts |
| `RiemannHypothesisProof.trueContacts_right_ge_two` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.RHV2TrueContacts |
| `RiemannHypothesisProof.CanonicalContactCell.metricMidpointReadout_ge_two` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.RHV2CanonicalPrimeCell |
| `RiemannHypothesisProof.CanonicalContactCell.metricMidpointReadout_strictly_inside` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.RHV2CanonicalPrimeCell |
| `RiemannHypothesisProof.CanonicalContactCell.vonMangoldt_midpoint_count_lock` | conclusion RH | 0 | propext,Quot.sound,Classical.choice | RiemannHypothesisProof.RHV2CanonicalPrimeCell |
| `RhGap.ScientificRebuild20260829.riemannHypothesis_mirrorGapClosure_of_fiberedMZEqM` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RhGapCriterion.ScientificRebuild20260829.SemanticMasterTerminal |
| `RhGap.ScientificRebuild20260829.semanticMaster_riemannHypothesis` | conclusion RH | 1 | propext,Quot.sound,Classical.choice | RhGapCriterion.ScientificRebuild20260829.SemanticMasterTerminal |

## Contrôle grep vs extraction (RHV6Fresh et autres)

- RHV6Fresh: grep 720 ; extraits 742
- rhv3_lean: grep 2116 ; extraits 2146
- rhv2_fresh: grep 1323 ; extraits 1408
- rhv4_lean: grep 188 ; extraits 199
- RHV5Fresh: grep 744 ; extraits 760
- rh_gap_criterion: grep 6610 ; extraits 7312

Écarts expliqués (`data/miss_check.txt`, contrôle par nom après retrait des commentaires de bloc : 0 déclaration source absente de l'extraction pour les 6 projets) :
- extraits > grep : théorèmes non écrits par `theorem|lemma` dans la source — champs Prop de structures (`X.field`), `*.mk.congr_simp`, `ext_iff`, `ofNat_ctorIdx`, instances de classes Prop (`instTotal…`), théorèmes auxiliaires générés.
- grep > extraits (rhv3_lean : Solution) : les modules `Certification.Solution` rejouent les MÊMES noms que `Certification.Challenge` (Comparator) ; un import conjoint ne garde qu'une copie silencieusement (pas d'erreur pour les théorèmes en double) — extraction dédiée par module dans une ronde séparée. Même mécanisme pour 3 modules de `rh_gap_criterion` (noms de théorèmes dupliqués entre modules).
- le grep brut compte aussi des mots de prose (`theorem to`, `theorem of`… en tête de ligne de docstring).
- Les théorèmes `private` sont conservés (nom utilisateur via `privateToUserName?`, champ `private`, `full_name`).
- `deps_project` peut contenir des constantes auxiliaires `*._proof_N` (le terme de preuve les référence).

## Hors périmètre

worktrees .lean: 207

archive/ .lean: 28

RHV6Fresh/archives .lean: 0


Fichiers `.lean` isolés hors bibliothèques des projets lake (liste complète dans `data/out_of_scope.txt`): 78.
