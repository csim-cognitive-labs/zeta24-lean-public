# CROSSWALK AVANT RÉIMPLÉMENTATION — sémantique → mathématique → Lean

Date : 2026-08-19
Base auditée : `c986c54699dada3fbe478d3a5d0109ec1d41be1c`
Build de base : **green**, 8956 jobs, `sorry = 0`, `admit = 0`.
Statut : **livrable obligatoire n°1 — produit AVANT toute ligne de code neuf.**

Autorité : `docs/RH_STRATEGIE_SEMANTIQUE.md` §§1–65.
Règle : un nom Lean ne prouve jamais une correspondance. Chaque ligne « statut » ci-dessous
a été décidée en lisant le TYPE Lean effectif, pas le nom ni le docstring.

Statuts : `EXACT_REUSE`, `REUSE_WITH_EXPLICIT_WELD`, `PARTIAL`, `SEMANTIC_MISMATCH`,
`TERMINAL_OR_CIRCULAR`, `GENERIC_CONTROL`, `MISSING`,
`NOT_NEEDED_AFTER_JUSTIFIED_SEMANTIC_REFINEMENT`.

Actions : `KEEP`, `WRAP`, `GENERALIZE`, `SPECIALIZE_WITH_PROOF`, `REPLACE`, `CREATE_NEW`,
`REMOVE_FROM_ACTIVE_SPINE`.

---

## Table A — la stratégie sémantique §§5–64

### A.1 — Histoire première et grammaire complète (§§5–22)

| # | Étape / relation sémantique | Objet mathématique exact requis | Candidat Lean actuel | Statut réel | Action de réimplémentation |
|---|---|---|---|---|---|
| §5 | histoire première ordonnée, voisinages, écarts, passages, patterns, familles, successions, entrée/sortie, assemblage | suite ordonnée `p : ℕ → ℕ` + bloc grammatical complet indexé | `p = Nat.nth Nat.Prime`, `p_strictMono`, `CompleteGrammarBlock n k`, `completeGrammarBlockOf` | EXACT_REUSE | KEEP |
| §6 | membre ≠ état grammatical | `positions : Fin k → ℕ` distinct de `entry/exitState : ℕ` | `CompleteGrammarBlock.positions` vs `.entry` | EXACT_REUSE | KEEP |
| §7 | deux états fondamentaux du graphe | états `{1,5}` mod 6 | `prime_mod6_state`, `grammarPotentialV2`, `grammarPrimeStateChi3`, `sigma` | EXACT_REUSE | KEEP ; noter `sigma = grammarPrimeStateChi3` (même fonction) |
| §8 | quatre passages fondamentaux | `Transform6` à 4 constructeurs | `Transform6`, `transformOf` | EXACT_REUSE | KEEP |
| §9 | orientation : aller ≠ retour | `tau15 ≠ tau51` conservés séparément | `transformOf_edge_correspondence`, `grammarTransformIndicator` | EXACT_REUSE | KEEP |
| §10 | écart premier ≠ écart interne de constellation | `gnat : ℕ → ℕ` vs `zeroConstellationWindowGaps : List ℝ` | deux types distincts, jamais égalés | EXACT_REUSE | KEEP ; interdiction d'égalité littérale déjà respectée |
| §11 | famille primitive de passages | `family : Fin k → ℕ` (`gap % 6`) | `completeGrammarBlockOf.family` | EXACT_REUSE | KEEP |
| §12 | alternance des deux orientations | loi de retour grammatical | `prod_one_sub_two_cross`, `prod_one_sub_two_cross_of_return` | EXACT_REUSE | KEEP |
| §13 | pattern = portion locale ordonnée | `PatternBlock n k`, `PatternShape k` | `patternBlockOf`, `patternShapeOf` | EXACT_REUSE | KEEP |
| §14 | occurrence ≠ structure | `patternOrder : List (PatternShape 1)` + `positions` | `patternSuccession` | EXACT_REUSE | KEEP |
| §15 | **famille de patterns** (niveau > famille primitive) | type regroupant plusieurs `PatternShape` de même rôle | `familyOrder : List ℕ` (`gap % 6`), `familySuccession` — **famille de GAPS, pas de PATTERNS** | SEMANTIC_MISMATCH | RAFFINEMENT SÉMANTIQUE EXPLICITE (voir §I ci-dessous) : la preuve n'utilise à aucun point une classe de patterns ; le niveau §15 est déclaré **non chargé** et `familyOrder` est renommé sémantiquement « ordre des familles primitives », pas « famille de patterns ». Pas de suppression Lean. |
| §16 | succession ordonnée irremplaçable | `List` ordonnées, jamais `Finset`/multiset | `transitionOrder`, `patternOrder`, `familyOrder` | EXACT_REUSE | KEEP |
| §17 | entrée/sortie d'une portion | `entry`, `exitState` | `completeGrammarBlockOf.entry/.exitState` | EXACT_REUSE | KEEP |
| §18 | assemblage : sortie ↔ entrée du suivant | compatibilité `exitState n k = entry (n+k)` | présent par `pos (n+k) % 6` | EXACT_REUSE | KEEP ; ajouter le théorème d'assemblage explicite au nouveau spine |
| §19 | méta-pattern | organisation des patterns et retours à l'échelle supérieure | `ZeroReconstructedMetaPattern`, `Round26AN` rigidité | PARTIAL — existe, hors porteur terminal | RESOURCE_ONLY / REMOVE_FROM_ACTIVE_SPINE (aucune loi terminale ne l'utilise) |
| §20 | densité globale | occupation globale des structures | `globalDensity : Fin k → ℕ` = **rang exact** ; `globalDensityTheta` = **somme de logs**, pas une densité asymptotique | PARTIAL (nom trop fort) | KEEP le type, CORRIGER la description : « comptage/valeur locale θ », jamais « densité asymptotique » |
| §21 | grammaire première = somme de tous les niveaux | `CompleteGrammarBlock` complet | idem | EXACT_REUSE | KEEP |
| §22 | rigidité grammaticale relationnelle | `GrammarRigid` | `prime_completeGrammarBlock_rigid`, `class_projection_complete` | EXACT_REUSE | KEEP |

### A.2 — Histoire des zéros et constellation (§§23–36)

| # | Étape / relation sémantique | Objet mathématique exact requis | Candidat Lean actuel | Statut réel | Action |
|---|---|---|---|---|---|
| §23 | seconde histoire réelle : membres, ordre, hauteurs, multiplicités, symétries | `ZeroSource` + vue ordonnée | `ZeroSource`, `canonicalZetaZeroSource`, `zeroOrderedMembers` | EXACT_REUSE | KEEP |
| §24 | constellation = portion ordonnée conservant tout | `ZeroConstellationGrammarBlock` | `zeroConstellationGrammarBlockOf S T n k` | EXACT_REUSE comme grammaire ; **PARTIAL comme contexte local du couple** (fenêtre de RANG `n,k` sans théorème d'appartenance) | GENERALIZE : ajouter un contexte local **par hauteur** dont l'appartenance du couple est PROUVÉE |
| §25 | hauteur ; deux membres distincts peuvent la partager | `Im` + fibre de hauteur | `zeroHeightFinset`, `heights` | PARTIAL : aucune fibre de hauteur nommée | CREATE_NEW `constellationHeightFiber` |
| §26 | multiplicité | `S.mult` | `multiplicities` du bloc, `canonicalZeroMultiplicity` | EXACT_REUSE | KEEP |
| §27 | ligne critique = destination, jamais définitionnelle | `Re z = 1/2` absent de toute définition amont | vérifié : aucun objet de données ne la mentionne | EXACT_REUSE | KEEP |
| §28 | membre hors ligne | `(ρ:ℂ).re ≠ 1/2` comme HYPOTHÈSE locale seulement | jamais champ | EXACT_REUSE | KEEP |
| §29 | symétrie / membre miroir réel | involution `ρ ↦ 1 − conj ρ` restant vrai zéro | `reflectConjZero`, `reflectConjZero_im/_re`, `reflectConjZero_involutive` | EXACT_REUSE | KEEP |
| §30 | couple miroir = unité minimale collective | objet portant les deux membres et leur écart signé | **aucun type** — les deux membres circulent séparément | MISSING | CREATE_NEW `MirrorPairDefect` |
| §31 | collision de hauteur | `2 ≤ card` de la fibre de hauteur quand hors ligne | `Round26B4ConstellationCollisionRigidity` (sur la fenêtre de rang) | PARTIAL | REPLACE par la projection constellation de `MirrorPairDefect` |
| §32 | répétition de hauteur dans l'ordre | même hauteur, deux membres distincts | idem | PARTIAL | idem |
| §33 | écart interne nul (voisins) ; **jamais** traduit en écart premier nul | `heights[i+1] − heights[i] = 0` | `zeroConstellationWindowGaps` | EXACT_REUSE | KEEP ; ajouter le théorème de NON-identification avec le défaut radial |
| §34 | trouble collectif | conséquences nécessaires du couple | chaînes séparées | PARTIAL | WRAP dans les projections de `MirrorPairDefect` |
| §35 | **différence propre** indépendante de la représentation | invariant du couple, existant avant tout passage vers l'histoire première | `ρ.re − 1/2` apparaît seulement APRÈS le transport (`radialDefectSurface`) | MISSING comme objet amont | CREATE_NEW : `MirrorPairDefect.radial`, défini côté constellation, AVANT toute tour |
| §36 | **persistance** sous changement de niveau | chaîne typée de projections d'un seul objet | aucune chaîne | MISSING | CREATE_NEW `Round27E` : chaîne défaut → constellation → partenariat → bloc → tour → carriers → transport → radial, chaque flèche théorème |

### A.3 — Partenariat (§§37–44)

| # | Étape sémantique | Objet requis | Candidat Lean | Statut | Action |
|---|---|---|---|---|---|
| §37 | les deux histoires sont partenaires, avant tout trouble | double détermination inconditionnelle | `encodeZeroGrammar_canonical_eq_prime_grammar`, `capture_compatible_with_MZ_eq_M`, `primeDeterminedZeroSource_eq_canonical` | EXACT_REUSE | KEEP → `GlobalZeroPrimePartnership` |
| §38 | le partenariat **n'est PAS** un appariement de rangs | interdiction typée d'un indice commun | `ZeroPrimeGrammarCapture (n k)` — **le MÊME `n,k` indexe fenêtre zéro et bloc premier** | SEMANTIC_MISMATCH (violation directe) | REPLACE par `DecoupledZeroPrimeCapture` à 4 indices `zeroStart/zeroLength/primeStart/primeLength` |
| §39 | reconstruction de l'histoire première depuis les zéros | `encodeZeroGrammar` factorisé par le canal | `encodeZeroGrammar`, `encodeZeroGrammar_congr_of_channel_eq` | EXACT_REUSE | KEEP |
| §40 | détermination inverse : premiers → source des zéros | `primeDeterminedZeroSource` | `prime_determined_any_zero_source_object_eq` | EXACT_REUSE | KEEP |
| §41 | ne jamais confondre les trois histoires | trois objets distincts | `M`, `G^Z`, `M^Z` distincts et reliés par théorème | EXACT_REUSE | KEEP |
| §42 | capture déclare ce qu'elle conserve et ce qu'elle perd | structure + théorèmes de projection | `ZeroPrimeGrammarCapture` + `capture_preserves_*` | PARTIAL (indices couplés) | REPLACE (voir §38) en conservant tous les théorèmes de projection |
| §43 | **porteur commun** conservant simultanément membre, miroir, hauteur, différence propre, bloc, orientations, tour, constellation | un seul type de données | `FiberedCanonicalZeroPrimePartnership` (10EM) | PARTIAL : ne porte ni contexte local prouvé, ni bloc sélectionné, ni objet de défaut | GENERALIZE → `CanonicalLocalizedZeroPrimePartnership` |
| §44 | **partenariat fibré individuel** = localisation du partenariat global | localisation prouvée, pas juxtaposition | `FiberedCanonicalZeroPrimePartnership` + `carrier_pair_localizes_captured_true_pair` | PARTIAL : ce théorème ne prouve que l'appartenance à `zeroHeightFinset source T`, PAS à `capture.zeroSide.members` | REPLACE par une localisation dont le contexte local est celui réellement utilisé |

### A.4 — Tour harmonique, branches, bloc (§§45–55)

| # | Étape sémantique | Objet requis | Candidat Lean | Statut | Action |
|---|---|---|---|---|---|
| §45 | tour = transport du même bloc à l'intérieur du partenariat | cocycle transportant le bloc sélectionné | `towerCharacter`, `transformedZeroEdgeCocycle`, `toBlockHolonomy` | PARTIAL : les théorèmes utilisent `2 4` en dur | GENERALIZE au bloc sélectionné `(pStart, pEnd)` |
| §46 | étages : changer d'étage ≠ changer de bloc | `toBlockHolonomy M N` télescopant | `prod_transformedZeroEdgeCocycle_Ico`, `canonicalCarrier_toBlockHolonomy_eq_towerCharacter_ratio` | EXACT_REUSE (déjà générique en `M ≤ N`) | KEEP — c'est la ressource qui rend la généralisation possible |
| §47 | **deux points d'ancrage réels partagés par les deux branches** | ancres = champs du partenariat, communes | ancres implicites `2` et `4` | SEMANTIC_MISMATCH | CREATE_NEW `SelectedPrimeBlock` avec `pStart`, `pLen`, et les deux branches lues sur CES ancres |
| §48 | bloc = portion entre les ancres, avec ordre, orientations, pivot, entrée, sortie | `Finset.Ico pStart pEnd` + projections du `primeSide` | pivot FH/FI ; `Round26FLGenericPrimeCell` | PARTIAL | WRAP dans `SelectedPrimeBlock` |
| §49 | pivot interne commun aux deux orientations | membre interne partagé | `Round26FHCentralPrimePivotCarrier`, `Round26FIPivotReflectionCovarianceAudit` | RESOURCE_ONLY (déjà audité GENERIC_CONTROL au 10EF/10EL) | RESOURCE_ONLY |
| §50 | retour grammatical, aller et retour distincts | `sigma A = sigma B → ∏(1−2cross) = 1` | `prod_one_sub_two_cross_of_return` | EXACT_REUSE | KEEP ; le relier au `primeSide.entry/.exitState` du MÊME partenariat |
| §51 | **deux branches = deux projections du même partenariat localisé** | carriers construits DEPUIS `P` | `directCarrier/reflectedCarrier` + égalités `= canonicalCarrier …` | PARTIAL : égalités séparées à un objet canonique global | SPECIALIZE_WITH_PROOF : théorèmes de projection `P.capture.primeSide → carrier` |
| §52 | même hauteur, déviation latérale opposée, les DEUX conservées | `Im` commun + `d` / `−d` | `same_height` + `radialDefectSurface` | EXACT_REUSE | KEEP, rattacher à `MirrorPairDefect` |
| §53 | circulation : la boucle de cohérence est interne au même objet | tout dans un seul type | 10EM partiel | PARTIAL | GENERALIZE |
| §54 | fidélité (grammaire / constellation / tour) | trois fidélités séparées | `Round26EYCarrierFidelityRegistry` | PARTIAL | WRAP |
| §55 | la tour seule ne suffit pas ; il manque la LOI d'admissibilité | loi nonterminale | **aucune** | MISSING | recherche §5 du OPUS_PROMPT (après fermeture A→J) |

### A.5 — Verrou, TDD, fermeture (§§56–65)

| # | Étape sémantique | Objet requis | Candidat Lean | Statut | Action |
|---|---|---|---|---|---|
| §56 | le point exact : loi d'admissibilité d'une même cellule de partenariat | `Q` nonterminale ⇒ field33 | aucune | MISSING | audit `FIELD_33_PRODUCER_AUDIT.md` |
| §57 | le verrou suffit à l'universel | `∀ ρ`, contradiction | `riemannHypothesis_of_grammarTowerZeroFidelityObject` | EXACT_REUSE | KEEP |
| §58 | 33 caractéristiques = caractéristiques d'UN SEUL partenariat | `TDD (P) : Prop`, 33 champs de `P` | `GrammarTowerZeroFidelityObject` : 33 champs mais **universels ambiants** | SEMANTIC_MISMATCH | REPLACE par `FiberedPartnershipTDD (P)` |
| §59 | 33e = fidélité orientée du partenariat, DÉRIVÉE | `field33 (P)` | `orientedFidelitySurface` (global) | PARTIAL | SPECIALIZE_WITH_PROOF sur `P` |
| §60 | porteur connu, loi inconnue | — | — | conforme | — |
| §61 | caractéristiques obligatoires de la loi productrice | matrice de force | grille §10 CLAUDE.md | EXACT_REUSE | KEEP |
| §62 | TDD teste identité du porteur ET loi terminale, **sans augmenter le nombre** | 33 exactement | 33 | EXACT_REUSE du compte | KEEP le compte, REPLACE le sujet |
| §63 | un seul verrou | `OPEN_LOCK_COUNT = 1` | conforme | EXACT_REUSE | KEEP |
| §64 | énoncé du verrou : « deux réalisations orientées divergentes de la même cellule impossibles quand aucune donnée de contexte ne les distingue » | loi nonterminale | `CanonicalFiberedPartnershipOrientedCoherence` — **prouvé ↔ RH** (10EM) | TERMINAL_OR_CIRCULAR | ne jamais utiliser comme producteur ; sert de cible |
| §65 | l'unicité du contexte ≠ identité des deux orientations | — | `canonicalFiberedPartnershipOrientedCoherence_iff_rh` | EXACT_REUSE (contrôle négatif) | KEEP |

---

## Table B — les 33 propriétés du TDD

Sujet actuel : proposition ambiante universelle. Sujet cible : le partenariat localisé `P`.
« Projection de P » = le champ est énoncé sur `P.zero`, `P.block`, `P.capture`, `P.defect`
ou `P.directCarrier/reflectedCarrier`, pas sur un `∀ ρ` libre.

| # | Champ TDD actuel | Rôle sémantique | Sujet actuel | Statut | Action |
|---|---|---|---|---|---|
| 1 | `zeroCarrierSurface` | §45 tour porte le vrai membre | `∀ ρ` | PARTIAL | SPECIALIZE_WITH_PROOF sur `P.zero` |
| 2 | `individualMemberSurface` | §6/§24 individualité | `∀ ρ` | PARTIAL | idem |
| 3 | `reflectedZeroSurface` | §29 miroir réel | `∀ ρ` | PARTIAL | → `P.defect.mirror` |
| 4 | `sameHeightSurface` | §25/§52 hauteur commune | `∀ ρ` | PARTIAL | → `P.defect` |
| 5 | `reflectedRadialSurface` | §52 déviation opposée | `∀ ρ` | PARTIAL | → `P.defect.radial` / `−radial` |
| 6 | `grammarRigidSurface` | §22 | `∀ n k` | PARTIAL | → `P.block` |
| 7 | `grammarProjectionSurface` | §7/§8/§11 | ambiant | PARTIAL | → bloc de `P` |
| 8 | `grammarCompositionSurface` | §18 assemblage | ambiant | PARTIAL | → ancres de `P` |
| 9 | `grammarReturnSurface` | §50 retour | ambiant | PARTIAL | → `P.block` avec `entry/exitState` de `P.capture.primeSide` |
| 10 | `chi3GrammarSurface` | §7 | ambiant | PARTIAL | → `P.block` |
| 11 | `tau15Surface` | §9 | ambiant | PARTIAL | → transitions de `P.capture.primeSide` |
| 12 | `tau51Surface` | §9 | ambiant | PARTIAL | idem |
| 13 | `inverseTransitionSurface` | §9 bijection arête↔transformation | ambiant | EXACT_REUSE (fait de grammaire pure) | WRAP |
| 14 | `crossNonCoboundarySurface` | §9 obstruction orientée réelle | ambiant | EXACT_REUSE | WRAP |
| 15 | `fiberPairSurface` | §30 couple dans la même fibre | `∀ ρ` | PARTIAL | → `P.defect` |
| 16 | `tau15FiberSurface` | §51 branche 1 | `∀ γ σ` | PARTIAL | → `P.directFiber` |
| 17 | `tau51FiberSurface` | §51 branche 2 | `∀ γ σ` | PARTIAL | → `P.reflectedFiber` |
| 18 | `harmonicTowerSurface` | §45 | `∀ ρ` | PARTIAL | → `P.zero` |
| 19 | `towerMultiplierSurface` | §46 | `∀ γ σ` | PARTIAL | → fibres de `P` |
| 20 | `grammarTowerSupportSurface` | §46 support | ambiant | PARTIAL | → `P.block` |
| 21 | `trueZeroTransportSurface` | §47/§48 transport sur le bloc | `∀ ρ`, bloc `2 4` en dur | SEMANTIC_MISMATCH | GENERALIZE au bloc `P.block` |
| 22 | `commonTransportSurface` | §51 même quotient de tour | `∀ ρ`, `p 2`/`p 4` en dur | SEMANTIC_MISMATCH | GENERALIZE |
| 23 | `commonHeightPhaseSurface` | §52 phase de hauteur commune | `∀ ρ`, `crossBlockRatio` en dur | SEMANTIC_MISMATCH | GENERALIZE |
| 24 | `primeChannelSurface` | §39/§44 provenance première + partenariat | conjonction ambiante + `CanonicalFiberedPartnershipProvenance` | PARTIAL (réparation 10EM réelle mais insuffisante) | REPLACE par une projection directe de `P` |
| 25 | `meromorphicSurface` | §39 donnée méromorphe inconditionnelle | `∀ ρ` | PARTIAL | → `P.zero` |
| 26 | `radialDefectSurface` | §35 différence propre isolée | `∀ ρ` | PARTIAL | → `P.defect.radial`, bloc généralisé |
| 27 | `radialOperatorSurface` | §35 forme opératorielle | `∀ ρ` | PARTIAL | idem |
| 28 | `reflectionReciprocitySurface` | §29 la réflexion donne le PRODUIT | `∀ ρ` | PARTIAL | → `P` |
| 29 | `involutionSurface` | §29 involution | `∀ ρ` | PARTIAL | → `P` |
| 30 | `adjointSurface` | §54 géométrie ⋆ | `∀ ρ` | PARTIAL | → `P` |
| 31 | `ttStarSurface` | §54 | `∀ ρ` | PARTIAL | → `P` |
| 32 | `tStarTSurface` | §54 | `∀ ρ` | PARTIAL | → `P` |
| 33 | `orientedFidelitySurface` | §59 **fidélité orientée terminale** | `∀ ρ` | TERMINAL (correct) | SPECIALIZE_WITH_PROOF sur `P`, reste le SEUL champ ouvert |

**Décompte imposé : 33 exactement. Aucun champ 34. L'identité du sujet est portée par le
PARAMÈTRE `P`, pas par un champ.**

---

## Table C — table inverse : tout objet Lean de la nouvelle preuve pointe vers une étape sémantique

| Objet Lean utilisé dans la nouvelle colonne vertébrale | Étape sémantique |
|---|---|
| `p`, `gnat`, `piCount`, `CompleteGrammarBlock` | §5–§21 |
| `Transform6`, `transformOf`, `grammarTransformIndicator` | §7–§9 |
| `sigma`, `grammarPrimeStateChi3`, `cross` | §7, §50 |
| `ZeroSource`, `canonicalZetaZeroSource`, `zeroHeightFinset` | §23 |
| `zeroConstellationGrammarBlockOf` | §24 |
| `constellationHeightFiber` (**neuf**) | §25, §31, §32 |
| `reflectConjZero` | §29 |
| `MirrorPairDefect` (**neuf**) | §30, §34, §35 |
| `encodeZeroGrammar`, `capture_compatible_with_MZ_eq_M` | §39, §40 |
| `GlobalZeroPrimePartnership` (**neuf**) | §37, §38 |
| `DecoupledZeroPrimeCapture` (**neuf**) | §38, §42 |
| `LocalZeroContext` (**neuf**) | §24, §43 |
| `SelectedPrimeBlock` (**neuf**) | §47, §48 |
| `towerCharacter`, `transformedZeroEdgeCocycle`, `toBlockHolonomy` | §45, §46 |
| `CanonicalLocalizedZeroPrimePartnership` (**neuf**) | §43, §44 |
| `blockCrossOperator` (**neuf, généralisé**) | §51, §52 |
| `FiberedPartnershipTDD` (**neuf**) | §58, §62 |
| `field33` | §59 |
| `riemannHypothesis_of_…` | §57 |

### Objets Lean SANS rôle sémantique actif dans la nouvelle preuve

Classés, non insérés dans la colonne vertébrale :

| Objet | Classe |
|---|---|
| `zetaLogDerivRegularDatum`, `zetaLogDerivFirstRegularJet`, `Round26FN/FO/FP` | LOW_LEVEL_RESOURCE |
| `Corr` et `IsConnectedAdjacentCorrelationContinuation` | HISTORICAL_ROUTE (sous-route H3/H5) |
| `Round26FLGenericPrimeCell`, `Round26FH/FI` pivot | GENERIC_CONTROL |
| `Round26FGSixWayTerminalSocketMatrix` | HISTORICAL_ROUTE (six reformulations terminales) |
| `ZeroReconstructedMetaPattern`, `Round26AN` méta-pattern | LOW_LEVEL_RESOURCE (§19 non chargé) |
| lossless spine 10AJ/10AL | HISTORICAL_ROUTE |
| normalité / unitarité / auto-adjonction | conséquences DÉRIVÉES, jamais amont |

---

## Table D — décision de réutilisation par candidat (§8 du OPUS_PROMPT)

| Candidat | SEMANTIC_OBJECT | REUSE_STATUS | WHY |
|---|---|---|---|
| `CompleteGrammarBlock` | grammaire première §21 | **KEEP** | type exact, tous les niveaux §5–§21 présents |
| `ZeroConstellationGrammarBlock` | constellation §24 | **KEEP** | conserve membres, hauteurs, multiplicités, symétries, ordre, écarts |
| `ZeroPrimeGrammarCapture` | capture §42 | **REPLACE** | viole §38 : un seul couple `n,k` pour les deux côtés |
| `encodeZeroGrammar` + certificats | reconstruction §39 | **KEEP** | factorisation par le canal prouvée |
| `ZeroPrimeCompleteGrammarBridge` | §37 | **KEEP** | ressource `M^Z = M` |
| `PrimeDeterminedZeroCompleteGrammar` | §40 | **KEEP** | détermination inverse |
| `ZeroReconstructedMetaPattern` | §19 | **RESOURCE_ONLY** | §19 non chargé par la loi terminale |
| `Round26B4ConstellationPrimePatternCrosswalkCell` | §42 candidat de sélection | **RESOURCE_ONLY** | tableau rectangulaire ; ne sélectionne pas un bloc unique |
| `SemanticStructuralRaccord` / chaîne BA | §42 | **RESOURCE_ONLY** | labels indépendants de la ligne |
| lossless spine 10AJ/10AL | rigidité | **RESOURCE_ONLY** | row-blindness établie (mémoire 10AJ) |
| `Round26B4OrbitInternalDefect` | §34 | **RESOURCE_ONLY** | défaut d'orbite, pas défaut du couple |
| `Round26ANGrammarRigidityRestoration` | §22 | **KEEP** | `GrammarRigid` exact |
| `PrimeHeightCrossPairFiber` | §25 fibre commune | **KEEP** | les deux positions radiales de la même hauteur |
| `CanonicalTrueZeroTransformedGrammarCarrier` | §51 branche | **KEEP + GENERALIZE** | données pures, aucun champ Prop ; holonomie déjà générique en `M ≤ N` |
| `FiberedCanonicalZeroPrimePartnership` (FR) | §44 | **GENERALIZE** | bonne intention, contexte local et bloc non prouvés |
| `Round26FLGenericPrimeCell` | §48 | **RESOURCE_ONLY** | cellule générique, orientation-aveugle |
| pivot FH/FI | §49 | **RESOURCE_ONLY** | audité GENERIC_CONTROL |
| TDD `Round26EN` | §58 | **REPLACE** (sujet) / **KEEP** (rôles et compte) | champs universels ambiants |
| `Round26FSFiberedPartnershipTDDRepair` | §58 | **KEEP comme contrôle négatif** | `…OrientedCoherence ↔ RH` : preuve que la cible directe est terminale |
| `Round26EXCanonicalTrueZeroCarrier` | §45/§51 | **KEEP** | `toBlockHolonomy` générique = clé de la généralisation du bloc |
| `Round26ELPrimeHeightCrossOperatorFiber` | §52 | **GENERALIZE** | `crossBlockRatio` fixé à `p4/p2` |

---

## Raffinements sémantiques minimaux explicites demandés

Conformément au §1 du OPUS_PROMPT, deux raffinements sont proposés, documentés, et
**aucun ne change le sens de la démonstration** :

### R1 — §15 « famille de patterns » : niveau non chargé

La sémantique §15 décrit un niveau de regroupement de plusieurs *patterns* remplissant le
même rôle. Aucune étape §44–§64 n'en fait usage : la loi terminale porte sur les deux
orientations d'un même bloc, pas sur une classe de patterns. Lean possède `familyOrder`,
qui est l'ordre des familles **primitives d'écarts** (§11), et non le niveau §15.

Raffinement : §15 est déclaré **descriptif et non chargé** pour la fermeture actuelle.
Il n'est ni supprimé de la sémantique ni faussement implémenté. Si une future loi
productrice l'exige, il devra être implémenté par un type distinct.

### R2 — §20 « densité globale » : nommer la force réelle

Lean fournit `globalDensity i = piCount (p (n+i))` (un **rang exact**) et
`globalDensityTheta i = ∑_{m<n+i} log (p m)` (une **valeur de Chebyshev θ**). Aucun des deux
n'est une densité asymptotique. Le §20 reste valide comme « comptage/occupation globale »,
mais toute lecture asymptotique est interdite dans les rapports.

---

## Conclusion du crosswalk

```text
SEMANTIC_RELATIONS_AUDITED = 60 (§§5–64) + 33 champs TDD
EXACT_REUSE = 28
PARTIAL = 27
SEMANTIC_MISMATCH = 6      (§15, §38, §47, champs 21, 22, 23, §58)
MISSING = 5                (§30, §35, §36, §55, §56)
TERMINAL_OR_CIRCULAR = 2   (§64, champ 33)
```

Les six `SEMANTIC_MISMATCH` et les cinq `MISSING` définissent exactement le chantier de
réimplémentation. Aucune ligne de code neuf n'a été écrite avant ce tableau.
