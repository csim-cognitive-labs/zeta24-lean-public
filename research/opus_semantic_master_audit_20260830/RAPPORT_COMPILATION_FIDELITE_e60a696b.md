# RAPPORT DE COMPILATION ET DE FIDÉLITÉ SÉMANTIQUE — Opus

**Autorité sémantique** : `docs/RH_STRATEGIE_SEMANTIQUE.md` (md5 `756d2479fc401e903267f30ad38888e9`, relu intégralement §1 → `DÉMONSTRATION DE CLÔTURE RH`).
**HEAD_FINAL** : `e60a696b033107f904809f1debb93a978fe2f74c`
**Branche** : `main` uniquement. **Append-only** : ce rapport n'écrase aucun audit antérieur.

`SEMANTIC_MASTER_MODIFIED = false`

---

## 0. Identité du tour

| Élément | Valeur |
|---|---|
| `HEAD_INITIAL` | `07adcf3a81545bc4309ed64d3884139eb097d1f7` (conforme à l'attendu) |
| Local avant sync | `92e98122` — fast-forward vers `origin/main`, 11 commits audités |
| `PROPOSAL_ROOT_COMPILE` | `true` |
| `FULL_BUILD` | `true` (0 erreur sur les 3 bibliothèques) |
| `SORRY_COUNT` | `0` (compilateur ; 0 occurrence de `declaration uses 'sorry'`) |
| `ADMIT_COUNT` | `0` |
| `NEW_AXIOMS` | `0` |
| `AXIOM_LISTS` | `[propext, Classical.choice, Quot.sound]` sur les 36 théorèmes audités |

### Note importante sur le paragraphe terminal du maître

Le titre `# DÉMONSTRATION DE CLÔTURE RH` (ligne 907) est **un titre sans corps**. Le contenu
causal terminal du maître est donc le §42, dont les dix maillons numérotés sont audités ci-dessous
comme `S1..S10`. Aucune modification du maître n'a été faite pour combler ce vide.

---

## 1. Corrections de compilation de ce tour

Les fichiers du tour précédent n'avaient **jamais reçu de build local certifié**. Le build de
référence a échoué sur deux défauts **purement représentationnels** (aucun énoncé porteur touché) :

| # | Fichier | Erreur exacte | Nature | Correction |
|---|---|---|---|---|
| 1 | `PrimeEventContactBranch.lean:28,41` | `Unknown identifier RiemannHypothesisProof.contactPhase` | mauvais namespace | `contactPhase` vit dans `RiemannHypothesisProofProposal` (`TrueZeroContacts.lean`) et c'est bien celui qu'utilisent `leftContact`/`rightContact`. Requalification. |
| 2 | `InternalZeroGrammar.lean:83` | `Unknown identifier RhGap.zeroConstellationWindowGaps_canonical_full` | import manquant | Le théorème existe (`RhGapCriterion/ZeroPrimeGrammarCapture.lean:179`, namespace `RhGap`). Ajout de `import RhGapCriterion.ZeroPrimeGrammarCapture`. |

Aucune prémisse n'a été renforcée, aucun objet remplacé par une approximation.

---

## 2. AVANCÉE 1 — la localisation de branche est DÉMONTRÉE

`PrimeEventFallsInCanonicalContactCell` n'est plus une proposition ouverte.

```lean
theorem primeEvent_mem_canonicalContactCell
    (e : TrueZeroGrammarEvent) (pEvent : CanonicalPrimeEvent) (hgamma : 0 < e.gamma) :
    e.leftContact (contactBranchAtPrimeEvent e pEvent) ≤ (pEvent.centerPrime : ℝ) ∧
      (pEvent.centerPrime : ℝ) < e.rightContact (contactBranchAtPrimeEvent e pEvent) 1
```

Preuve (aucune entrée arithmétique, aucun choix) : avec `n = ⌊(γ·log p − φ)/π⌋`,
`n ≤ (γ log p − φ)/π < n+1` ; `π > 0` donne `φ + nπ ≤ γ log p < φ + (n+1)π` ; `γ > 0` donne
`(φ+nπ)/γ ≤ log p < (φ+(n+1)π)/γ` ; `exp` strictement monotone et `exp(log p) = p` (car `p ≥ 2`
comme vrai premier) concluent.

`primeEventFallsInCanonicalContactCell_holds : PrimeEventFallsInCanonicalContactCell` — compilé.
`primeEventDeterminesContactBranch_holds` — compilé.

N'utilise **ni** rang du zéro, **ni** plus-proche-premier, **ni** moyenne des contacts,
**ni** contact droit seul, **ni** `Classical.choose`.

---

## 3. AVANCÉE 2 — le décalage membre/miroir : forme exacte de §19/§28

Nouveaux théorèmes (`PrimeEventContactBranch.lean`), tous inconditionnels et compilés :

| Théorème | Contenu |
|---|---|
| `mirrorBranchCoordinate_sub_eq_offset` | La coordonnée de branche du miroir moins celle du membre vaut **exactement** `mirrorBranchOffset e`, **constante en l'échelle lue** — indépendante du premier, de la branche et de l'étage. |
| `contactPhase_functionalMirror_ne_of_offline` | Sous OFF, `contactPhase(miroir) ≠ contactPhase(membre)` (via `arctan` injective, `0 < β < 1`). |
| `mirrorBranchOffset_ne_zero_of_offline` | Sous OFF le décalage est **non nul**. |
| `mirrorBranchOffset_eq_zero_of_central` | Au centre le décalage est **exactement nul**. |
| `localZeroPrimeIncidence` | **Incidence locale DÉRIVÉE**, construite inconditionnellement pour `0 < γ`. |
| `mirrorBranch_ne_iff_floor_ne` | **Réduction exacte** du maillon manquant (voir §7). |

C'est la traduction fidèle et membre-sensible de « la déformation persiste et n'est jamais
absorbée » : elle est une **translation rigide de la grille de branches**, de pas nul exactement
au centre.

### L'incidence locale ne contient aucun champ supposé

`LocalZeroPrimeIncidence e pEvent` a six champs, **tous conclusions démontrées** :
branches déterminées (`rfl`), appartenance réelle du premier à la cellule du membre **et** à
celle du miroir (par §2), et décalage constant. Il n'y a **aucun** champ du type
`sameRelation : z.isNull ↔ p.isNull`. Aucun `eventOf` global n'est créé ; aucune injection
globale des zéros dans les premiers n'est exigée.

---

## 4. AVANCÉE 3 — audit de force : où siège exactement la force RH du terminal

Deux théorèmes d'audit nouveaux (`ZeroPrimeGrammarCorrespondence.lean`), compilés :

* `exists_eventOf_satisfying_nullityObligation` — **L2 seule est SATISFIABLE** (correspondance
  constante). L2 isolée ne porte donc **aucune** force RH.
* `obligationPair_hasRiemannHypothesisStrength` — la **conjonction** `L1 ∧ L2` entraîne
  `∀ e, e.beta = 1/2`. Toute la force RH réside dans la conjonction.

**Constat de fidélité (défaut réel identifié ce tour).**
`contactsPreserveDistinctPrimeEvents` (L1) exige
`∀ e₁ e₂, e₁.zero ≠ e₂.zero → eventOf e₁ ≠ eventOf e₂`, c'est-à-dire une **injection globale de
tous les vrais zéros dans tous les événements premiers**. Le maître n'affirme jamais cela : §12
et §13 affirment que les contacts conservent l'identité et la place grammaticale **du même
membre** — propriété strictement **locale**. Deux vrais zéros de hauteurs très différentes
peuvent parfaitement partager un même premier central. De plus la mission interdit
explicitement cette exigence. **L1 est donc `INFIDEL_TRANSLATION` par sur-généralisation**, et
son remplacement est `LocalZeroPrimeIncidence`.

Cela requalifie aussi `no_eventOf_satisfiesBothObligations_of_offlineZero` : ce n'est **pas** une
réfutation de la stratégie, c'est la mesure de l'incompatibilité d'une **traduction L1 trop
forte** avec L2 sur le couple membre/miroir.

---

## 5. AUDIT DE FIDÉLITÉ SÉMANTIQUE COMPLET — §1 à §42

Légende `Statut` : `PCF` = `PROVED_COMPILED_FAITHFUL` · `PCNW` = `PROVED_COMPILED_BUT_NOT_YET_WIRED` · `CC` = `COMPILED_CONDITIONAL` · `PR` = `PARTIAL_REPRESENTATION` · `MTB` = `MISSING_TYPED_BRIDGE` · `IT` = `INFIDEL_TRANSLATION` · `SNA` = `SUPERSEDED_NOT_ACTIVE`.
Tous les théorèmes listés compilent, axiomes `[propext, Classical.choice, Quot.sound]`, sauf mention.

| § | Objet sémantique | Traduction mathématique | Théorème Lean | Fichier | Compile | Incond. | Hypothèses | Fidélité objet | Fidél. quantif. | Fidél. causalité | Utilisé dans RH | Statut |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 1 | OFF est un point admissible ; seul le *statut de vrai zéro* est réfuté | prédicat `IsNontrivialZetaZero`, jamais un point synthétique | `TrueZeroGrammarEvent` (structure) | `TrueZeroGrammarEvent.lean` | oui | oui | — | fidèle | fidèle | fidèle | oui | `PCF` |
| 2 | tout est fixé avant la contradiction | objets définis avant toute hypothèse OFF | ordre des imports de la racine | `RiemannHypothesisProofProposal.lean` | oui | oui | — | fidèle | fidèle | fidèle | oui | `PCF` |
| 3 | vrai zéro = annulation réelle, identité individuelle | `zero : ℂ` + preuve portée par la structure | `TrueZeroGrammarEvent` | idem | oui | oui | — | fidèle | fidèle | fidèle | oui | `PCF` |
| 4–6 | zéros triviaux, fond fixe, contrôle de la Tour | régime trivial exclu du non trivial | `isNontrivialZetaZero_of_mathlib` | `RiemannHypothesisProof/…` | oui | non | `NoRealZetaZeroInOpenUnitSegment` | fidèle | fidèle | fidèle | oui | `CC` |
| 7 | zéro non trivial : β∈(0,1), γ≠0, mult>0 | `re_pos`, `re_lt_one`, `gamma_ne_zero` | `IsNontrivialZetaZero.*` | `FunctionalMirrorAndQuartet.lean` | oui | oui | — | fidèle | fidèle | fidèle | oui | `PCF` |
| 8 | conjugaison : β conservé, γ inversé | `conjugateZero` | `conjugate_sameBeta`, `conjugate_oppositeGamma` | `TrueZeroGrammarEvent.lean` | oui | oui | — | fidèle | fidèle | fidèle | partiel (quartet) | `PCNW` |
| 9 | **miroir fonctionnel obligatoire par zêta** | `functionalMirror` + zerohood préservée | `functionalMirror_isNontrivialZetaZero`, `functionalMirror_sameGamma`, `functionalMirror_complementaryBeta` | `FunctionalMirrorAndQuartet.lean` | oui | oui | — | fidèle | fidèle | fidèle | **oui** | `PCF` |
| 10 | quartet vrai, 4 membres distincts sous OFF | membre, miroir, conjugués | `functionalMirror_ne_of_offline`, `exists_partner_with_negative_gamma` | `TrueZeroGrammarEvent.lean` | oui | oui | `hoff` | fidèle | fidèle | fidèle | partiel | `PCNW` |
| 11 | **paire supérieure : relation de hauteur nulle réelle** | `zeroHeightRelationIsNull`, entrée réelle de GZ | `functionalMirror_zeroHeightRelationIsNull` ; `offlineMirror_nullGap_occursInInternalZeroGrammar` | `TrueZeroGrammarEvent.lean` ; `InternalZeroGrammar.lean` | oui | oui | `hoff`, fenêtre pleine | fidèle | fidèle | fidèle | **oui** | `PCF` |
| 12 | contacts = carte d'identité inversible du même zéro | `trueZeroContactPair` injective, Γ et β relus | `trueZeroContacts_recoverGamma`, `…recoverBeta`, `trueZeroContactPair_injective` | `TrueZeroContacts.lean` | oui | oui | `γ≠0`, `β≠0`, `0<stage` | fidèle | fidèle | fidèle | **oui** | `PCF` |
| 12b | contacts → cellule → **centre → vrai premier central** | inhabitation du centre de cellule par un premier canonique | **aucun** | — | — | — | — | — | — | — | non | **`MTB`** |
| 13 | l'identité conservée conserve aussi voisinage/écarts/place grammaticale | transport de la place grammaticale | **aucun** (seuls Γ, β, paire sont transportés) | — | — | — | — | représentation partielle | — | — | non | **`PR`** |
| 14 | même hauteur ⇏ mêmes contacts | contacts membre/miroir distincts sous OFF | `offlineMirror_leftContacts_distinct`, `TrueZeroGrammarEvent.offlineMirror_contactPairs_distinct` | `TrueZeroContacts.lean` | oui | oui | `hoff`, `0<stage` | fidèle | fidèle | fidèle | **oui** (route 2) | `PCF` |
| 15 | axe algébrique, **centre unique occupé par un vrai premier** | événement premier canonique = position dans l'histoire première | `CanonicalPrimeEvent`, `centerPrime_isPrime` | `CanonicalPrimeEvent.lean` | oui | oui | — | objet fidèle | fidèle | **causalité manquante** : l'objet existe, son *occupation du centre de la cellule du zéro* n'est pas démontrée | non | **`MTB`** |
| 15b | **branche déterminée par l'événement premier** | `p` tombe dans la cellule d'étage 1 de `contactBranchAtPrimeEvent` | **`primeEvent_mem_canonicalContactCell`** *(NOUVEAU)* | `PrimeEventContactBranch.lean` | **oui** | **oui** | `0 < γ` | fidèle | fidèle | fidèle | pas encore câblé | **`PCNW`** |
| 16 | le premier central fixe voisins, écarts, transitions, patterns, familles | dérivés de `primeIndex` | `primeBefore`, `primeAfter`, `outgoing/incomingPrimeGap`, `transition`, `pattern`, `family` | `CanonicalPrimeEvent.lean` | oui | oui | — | fidèle | fidèle | fidèle (**conditionné à §15**) | non | `PCNW` |
| 17 | tableau des informations portées par les contacts | 11 lignes | lignes « identité/Γ/β/cellule/étage » couvertes ; lignes « centre/premier central/voisinage/écarts/transitions/patterns » non | mixte | partiel | — | — | — | — | — | partiel | **`PR`** |
| 18 | Tour : transporte le même membre, conserve Γ et β | contacts d'étage, défaut radial indépendant de l'étage | `harmonicTower_radialDefectIsStageIndependent` | `HarmonicTowerContacts.lean` | oui | oui | — | fidèle | fidèle | fidèle | oui (route 2) | `PCF` |
| 19 | **déformation persiste ET devient arithmétiquement visible à étage fini** | (a) persistance ; (b) visibilité | (a) `mirrorBranchOffset_ne_zero_of_offline` *(NOUVEAU)*, `offlineMirror_deformationPersistsAtEveryStage` ; (b) `offlineMirrorContactDeformation_visibleAtFiniteStage_of_positive_gamma` | (a) `PrimeEventContactBranch.lean`, `HarmonicTowerContacts.lean` ; (b) fichier **révoqué** | (a) oui / (b) oui | (a) **oui** / (b) **non** | (b) `CanonicalPrimeSeparatesDilatedGrid`, `0<γ` | fidèle | fidèle | (b) causalité conditionnelle | (a) non câblé, (b) non | (a) `PCNW` / (b) **`CC` + `SNA`** |
| 20 | source complète des vrais zéros | `canonicalZetaZeroSource` | `internalZeroGrammar` construit dessus | `InternalZeroGrammar.lean` | oui | oui | — | fidèle | fidèle | fidèle | oui | `PCF` |
| 21 | **GZ : grammaire interne réelle et membre-sensible** | `ZeroConstellationGrammarBlock` : membres, hauteurs, multiplicités, symétries, écarts réels, transitions, patterns, familles, entrées/sorties, ordres | `internalZeroGrammar*` (11 lecteurs) ; `internalZeroGrammarGaps_eq_constellationGaps` | `InternalZeroGrammar.lean` | **oui** | oui | fenêtre pleine | fidèle | fidèle | fidèle | **oui** | `PCF` |
| 22–23 | histoire première immuable ; Chebyshev/von Mangoldt ferment la liberté | `p`, `gnat`, `piCount` canoniques ; `gnat ≠ 0` | `CanonicalPrimeGapEntry.not_isNull`, `RhGap.p_strictMono` | `DirectZeroPrimeRelationBridge.lean` | oui | oui | — | fidèle | fidèle | fidèle | **oui** | `PCF` |
| 24 | **EncZ = M** (reconstruction exacte depuis les zéros) | canal explicite/von Mangoldt → comptage → positions → écarts → bloc | `zeroSource_reconstructsCanonicalPrimeGrammar` (+ 7 conservations : positions, gaps, transitions, pattern, familles, bords, ordres) ; `zeroSource_reconstructsCanonicalWeightedPrimeCount` | `DirectCanonicalPrimeGrammar.lean`, `CompleteZeroGrammar.lean` | oui | oui | — (locale : `2 ≤ x`) | fidèle — **vérifié non-`rfl`** : `zerosPrimeCount` passe par `zerosPrimeCountReal`, le verrou est un vrai théorème | fidèle | fidèle | **oui** | `PCF` |
| 25 | **équivalence grammaticale exacte : mêmes événements, mêmes relations** | transport de la propriété « relation nulle » et du voisinage/transition/pattern/famille/ordre entre GZ et M **sur le même événement** | **aucun** ; seul substitut = hypothèse libre `zeroGrammarNullityIsPreservedInPrimeGrammar` | `ZeroPrimeGrammarCorrespondence.lean` | (déf. compile) | **non** | prémisse libre | **le prédicat n'a pas d'ancrage local ; L1 associé exige une injection globale** | trop fort (L1) | non dérivée | consommée par le terminal comme **hypothèse** | **`IT` (L1) + `MTB` (L2)** |
| 26 | les écarts ne sont pas un degré de liberté | conséquence de §24 + §25 | dépend de §25 | — | — | — | — | — | — | — | non | `MTB` |
| 27 | **contradiction 1 : collision de hauteur** | OFF → relation nulle dans GZ ; M n'en porte aucune | `offline_GZ_null_EncZ_eq_M_primeGaps_nonNull` (les trois faits, **inconditionnel**) ; `false_of_sameGrammaticalRelation_nullityPreserved` (consomme la soudure) | `DirectZeroPrimeRelationBridge.lean` | oui | oui (préterminal) | soudure requise pour conclure | fidèle | fidèle | **rupture ici** | partiellement | **`MTB`** |
| 28 | contradiction 2 : déformation des contacts | OFF → contacts distincts → incidence arithmétique différente | `offlineMirror_memberSensitiveContactSplitPersists` ; (visibilité) cf. §19(b) | `OfflineFirstReturnFalseFriend.lean` | oui | oui / (visibilité non) | `hoff`, `0<stage` | fidèle | fidèle | partielle | route 2 | `PCNW` / `CC` |
| 29 | les deux contradictions concernent le même membre | même `e` dans les deux routes | `offlineMirror_firstReturn_falseFriend` (4 conjoints sur le même `e`) | `OfflineFirstReturnFalseFriend.lean` | oui | oui | `hoff`, `0<stage`, `0<width`, retour | fidèle | fidèle | fidèle | route 2 | `PCF` |
| 30 | non-compensation individuelle | lecture membre-sensible conservée | `TrueZeroGrammarEvent.offlineMirror_contactPairs_distinct` ; `mirrorBranchOffset_ne_zero_of_offline` | `TrueZeroGrammarEvent.lean`, `PrimeEventContactBranch.lean` | oui | oui | `hoff` | fidèle | fidèle | fidèle | oui | `PCF` |
| 31 | zéros triviaux = fond fixe | régime trivial hors du non trivial | `isNontrivialZetaZero_of_mathlib` | `RiemannHypothesisProof/…` | oui | non | `hreal` | fidèle | fidèle | fidèle | oui | `CC` |
| 32 | multiplicité et recensement global | multiplicités présentes dans GZ | `internalZeroGrammarMultiplicities` | `InternalZeroGrammar.lean` | oui | oui | — | objet présent | — | **non exploité** | non | `PR` |
| 33 | bloc premier et premier retour | `IsCanonicalPrimeFirstReturn`, unicité | `IsCanonicalPrimeFirstReturn.unique`, `canonicalPrimePositions_neverReturn` | `CanonicalPrimeFirstReturn.lean` | oui | oui | — | fidèle | fidèle | fidèle | route 2 | `PCF` |
| 34 | même membre aux deux bords du premier retour | retour collectif M **et** EncZ, membre non fusionné | `canonicalPrimeFirstReturn_returnsExactGrammarState`, `zeroSourceFirstReturn_returnsExactReconstructedPrimeGrammarState`, `offlineMirror_firstReturn_falseFriend` | `OfflineFirstReturnFalseFriend.lean` | oui | oui | retour, `hoff` | fidèle | fidèle | **le paquet est explicitement non terminal** | route 2, non conclusive | `PCNW` |
| 35 | 21 acquis fermés | acquis 1–14, 18, 20 représentés ; 15 (§25) et 17 (§26) **non** ; 9 (centre premier) **non** | cf. lignes ci-dessus | — | — | — | — | — | — | — | — | `PR` |
| 36–38 | tableaux des régimes, des objets d'identité, rôle des expériences | descriptifs | — | — | — | — | — | — | — | — | — | `PR` |
| 39 | interdictions définitives | vérifiées mécaniquement §8 | scan de la clôture d'import | — | oui | — | — | — | — | — | — | `PCF` |
| 40 | 23 objets obligatoires de toute traduction | 18/23 représentés ; manquent : centre unique, vrai premier central *du zéro*, son environnement premier, conservation de la place grammaticale, visibilité arithmétique inconditionnelle | — | — | — | — | — | — | — | — | — | `PR` |
| 41 | verrou d'immutabilité | respecté | `SEMANTIC_MASTER_MODIFIED = false` | — | — | — | — | — | — | — | — | `PCF` |
| 42 | audit S1–S10 | cf. §6 ci-dessous | — | — | — | — | — | — | — | — | — | — |

---

## 6. AUDIT DU PARAGRAPHE TERMINAL (§42, dix maillons `S1..S10`)

| # | Phrase sémantique | Théorème Lean | Compile | Dépendances | Fidélité | Conclusion réellement consommée par le maillon suivant ? |
|---|---|---|---|---|---|---|
| S1 | Le membre est arbitraire ; la ligne critique n'est pas dans la définition | `TrueZeroGrammarEvent` + `IsNontrivialZetaZero` (aucun champ `β=1/2`) | oui | — | fidèle | **oui** → S2 |
| S2 | Le miroir est obligatoire par zêta ; OFF rend les deux membres distincts | `functionalMirror_isNontrivialZetaZero`, `functionalMirror_sameGamma`, `functionalMirror_complementaryBeta`, `TrueZeroGrammarEvent.functionalMirror_ne_of_offline` | oui | S1 | fidèle | **oui** → S3, S7 |
| S3 | Les contacts empêchent toute perte d'identité : Γ, β, cellule, centre, **premier canonique central**, environnement | `trueZeroContacts_recoverGamma/Beta`, `trueZeroContactPair_injective` ; **`primeEvent_mem_canonicalContactCell`** *(NOUVEAU)* | oui | S1, S2 | **partielle** — Γ, β, identité, cellule et *localisation d'un premier donné* sont acquis ; **le centre de la cellule occupé par un vrai premier n'est pas démontré** | **NON — rupture** |
| S4 | La Tour transporte le même membre ; la déformation persiste et devient arithmétiquement visible | persistance : `harmonicTower_radialDefectIsStageIndependent`, **`mirrorBranchOffset_ne_zero_of_offline`** ; visibilité : `offlineMirrorContactDeformation_visibleAtFiniteStage_of_positive_gamma` | oui | S2 | persistance fidèle ; **visibilité CONDITIONNELLE** | partiellement (route 2) |
| S5 | L'histoire première n'a aucun degré de liberté | `CanonicalPrimeGapEntry.not_isNull`, `RhGap.p_strictMono`, `gnat_ne_zero` | oui | — | fidèle | **oui** → S7 |
| S6 | La reconstruction depuis les vrais zéros retrouve exactement cette histoire (**EncZ = M**) | `zeroSource_reconstructsCanonicalPrimeGrammar` + 7 conservations | oui | S5 | fidèle, non-`rfl` | **oui** → S7 |
| S7 | **Première contradiction OFF** : relation nulle côté zéros, impossible côté premiers | `offline_GZ_null_EncZ_eq_M_primeGaps_nonNull` (les trois faits) ; conclusion via `false_of_sameGrammaticalRelation_nullityPreserved` **qui exige la soudure** | oui | S2, S3, S5, S6 | **incomplète** : les deux faits existent, leur identification comme *deux lectures de la même relation* est absente | **NON — `FIRST_UNCOMPILED_SEMANTIC_ARROW`** |
| S8 | Deuxième contradiction OFF, indépendante | `offlineMirror_firstReturn_falseFriend`, `offlineMirror_memberSensitiveContactSplitPersists` | oui | S2, S4, S6 | **non conclusive par construction** (paquet « faux ami ») | non |
| S9 | Aucune compensation ne sauve OFF | `offlineMirror_contactPairs_distinct`, `mirrorBranchOffset_ne_zero_of_offline` | oui | S2, S3 | fidèle | oui (support) |
| S10 | Universalisation : le point était quelconque, sans borne de hauteur | `riemannHypothesis_of_zeroPrimeGrammarCorrespondence` (`∀ s`, sans borne) | oui | S7 | fidèle **en forme** ; **conditionnel en force** | dépend de S7 |

```text
FINAL_SEMANTIC_PARAGRAPH_FULLY_REPRESENTED       = false
FINAL_SEMANTIC_PARAGRAPH_FULLY_COMPILED          = false
FINAL_SEMANTIC_PARAGRAPH_END_TO_END_CONNECTED    = false
FINAL_SEMANTIC_PARAGRAPH_HAS_HIDDEN_TERMINAL_PREMISE = true
```

`HAS_HIDDEN_TERMINAL_PREMISE = true` est établi **mécaniquement** par
`obligationPair_hasRiemannHypothesisStrength` : `hDistinct ∧ hNullity`, arguments libres de
`riemannHypothesis_of_zeroPrimeGrammarCorrespondence`, suffisent à eux seuls à conclure
`∀ e, e.beta = 1/2`. Ce sont donc des prémisses de force RH.

---

## 7. AUDIT DE CHAÎNE (pas seulement de stock)

| # | Conclusion Lean de l'étape | Devient réellement entrée de | Maillon compilé ? | Rupture |
|---|---|---|---|---|
| 1 | `isNontrivialZetaZero_of_mathlib` | `TrueZeroGrammarEvent` (terminal) | oui | — |
| 2 | `functionalMirror_isNontrivialZetaZero` | `TrueZeroGrammarEvent.functionalMirror` | oui | — |
| 3 | `functionalMirror_sameGamma` | `functionalMirror_zeroHeightRelationIsNull` | oui | — |
| 4 | `offline_functionalMirror_distinct` | `offlineMirror_contactPairs_distinct` | oui | — |
| 5 | `trueZeroContactPair_injective` | `TrueZeroGrammarEvent.eq_of_sameContactPair` | oui | — |
| 6 | `eq_of_sameContactPair` | `TrueZeroGrammarEvent.offlineMirror_contactPairs_distinct` | oui | — |
| 7 | `exists_position_with_zero_internal_gap_of_off_critical_line` | `offline_producesNullInternalZeroGap` **et** `offlineMirror_nullGap_occursInInternalZeroGrammar` | oui | — |
| 8 | `internalZeroGrammarGaps_eq_constellationGaps` | `offlineMirror_nullGap_occursInInternalZeroGrammar` | oui | — |
| 9 | `zeroSource_reconstructsCanonicalPrimeGrammar` | `reconstructedPrimeGrammar_alwaysCanonical` | oui | — |
| 10 | `gnat_ne_zero` | `CanonicalPrimeGapEntry.not_isNull` | oui | — |
| 11 | (7) ∧ (9) ∧ (10) | `offline_GZ_null_EncZ_eq_M_primeGaps_nonNull` | oui | — |
| 12 | **`primeEvent_mem_canonicalContactCell`** *(NOUVEAU)* | `localZeroPrimeIncidence` | oui | — |
| 13 | `mirrorBranchCoordinate_sub_eq_offset` + `mirrorBranchOffset_ne_zero_of_offline` *(NOUVEAUX)* | `offlineMirror_branchSeparation_requires_crossingPrime` | oui | — |
| **14** | **`localZeroPrimeIncidence` + `offline_GZ_null_EncZ_eq_M_primeGaps_nonNull`** | **`z.isNull ↔ p.isNull` pour l'entrée GZ et l'entrée première du MÊME événement** | **NON** | **`FIRST_UNCOMPILED_SEMANTIC_ARROW`** |
| 15 | (14) | `false_of_sameGrammaticalRelation_nullityPreserved` | *(prêt, en attente de (14))* | bloqué par 14 |
| 16 | (15) | `RiemannHypothesis` | *(actuellement via prémisses libres)* | bloqué par 14 |

```text
FIRST_UNCOMPILED_SEMANTIC_ARROW =
  localZeroPrimeIncidence  ⟶  InternalZeroGapEntry.isNull ↔ CanonicalPrimeGapEntry.isNull
  (l'entrée nulle de GZ produite par OFF et l'entrée première canonique correspondante
   ne sont pas encore démontrées être deux lectures de la MÊME relation grammaticale)
```

---

## 8. AUDIT DES OBJETS RÉVOQUÉS

Vérifié par scan de la **clôture d'import de la racine active** (13 modules) — le seul appariement
est un commentaire affirmant l'absence de `Classical.choose` :

```text
FIBER_ACTIVE                        = false
CARRIER_ACTIVE_AS_SEMANTIC_OBJECT   = false
RAW_ZERO_PRIME_RANK_EQUALITY        = false
RAW_REAL_NAT_GAP_EQUALITY           = false
RIGHT_CONTACT_ONLY_EVENT            = false
NEAREST_PRIME_SELECTOR              = false
SYNTHETIC_OFF_AS_TRUE_ZERO          = false
OFF_CHANGES_CANONICAL_PRIME_GRAMMAR = false
HIDDEN_RH_PREMISE                   = **true**   (L1 ∧ L2 — mesuré, voir §4/§6)
```

`HIDDEN_RH_PREMISE = true` est un **constat**, pas une régression : la prémisse est visible dans
la signature et sa force est désormais **prouvée** par `obligationPair_hasRiemannHypothesisStrength`.

Fichiers révoqués (présents pour provenance, **hors** clôture d'import de la racine — confirmé
mécaniquement : leurs constantes sont inconnues d'un fichier qui n'importe que la racine) :
`ContactReconstructedGrammarIndex.lean`, `OfflineContactDeformationContradiction.lean`.

---

## 9. AUDIT DES DEUX CONTRADICTIONS

### ROUTE 1 — collision de hauteur / relation nulle

| Statut | Valeur | Théorème |
|---|---|---|
| `TRUE_OFF_MIRROR_PAIR` | `PROVED_COMPILED` | `TrueZeroGrammarEvent.functionalMirror_ne_of_offline` |
| `NULL_RELATION_IN_REAL_GZ` | `PROVED_COMPILED` | `offlineMirror_nullGap_occursInInternalZeroGrammar` |
| `CONTACT_IDENTITY_PRESERVED` | `PROVED_COMPILED` | `trueZeroContactPair_injective` |
| `CONTACT_GRAMMATICAL_POSITION_PRESERVED` | **`MISSING`** | — (§13 non traduit) |
| `TRUE_CENTER_PRIME_EVENT_CONSTRUCTED` | **`MISSING`** | — (inhabitation du centre, §15) |
| `LOCAL_GZ_TO_ENCZ_EVENT_INCIDENCE` | **`PROVED_COMPILED` (partielle)** | `localZeroPrimeIncidence` — incidence *contacts ↔ événement premier* dérivée ; l'incidence *relation GZ ↔ relation première* manque |
| `EncZ_EQ_M` | `PROVED_COMPILED` | `zeroSource_reconstructsCanonicalPrimeGrammar` |
| `NULLITY_RELATION_PRESERVED` | **`MISSING`** | — (`FIRST_UNCOMPILED_SEMANTIC_ARROW`) |
| `CANONICAL_PRIME_RELATION_NON_NULL` | `PROVED_COMPILED` | `CanonicalPrimeGapEntry.not_isNull` |
| `OFF_CONTRADICTION` | `CONDITIONAL` | `false_of_sameGrammaticalRelation_nullityPreserved` |
| `BETA_EQ_HALF` | `CONDITIONAL` | `obligationPair_hasRiemannHypothesisStrength` |
| `RH_FROM_ROUTE_1` | `CONDITIONAL` | `riemannHypothesis_of_zeroPrimeGrammarCorrespondence` |

### ROUTE 2 — déformation / premier retour

| Statut | Valeur | Théorème |
|---|---|---|
| `OFF_CONTACT_SPLIT` | `PROVED_COMPILED` | `TrueZeroGrammarEvent.offlineMirror_contactPairs_distinct` |
| `TOWER_PRESERVES_MEMBER` | `PROVED_COMPILED` | `harmonicTower_radialDefectIsStageIndependent` |
| `FINITE_ARITHMETIC_VISIBILITY` | **`CONDITIONAL`** | `offlineMirrorContactDeformation_visibleAtFiniteStage_of_positive_gamma` sous `CanonicalPrimeSeparatesDilatedGrid` (et fichier révoqué) |
| `CANONICAL_FIRST_RETURN` | `PROVED_COMPILED` | `IsCanonicalPrimeFirstReturn.unique` |
| `M_RETURNS` | `PROVED_COMPILED` | `canonicalPrimeFirstReturn_returnsExactGrammarState` |
| `EncZ_RETURNS` | `PROVED_COMPILED` | `zeroSourceFirstReturn_returnsExactReconstructedPrimeGrammarState` |
| `MEMBER_SENSITIVE_SPLIT_PERSISTS` | `PROVED_COMPILED` | `offlineMirror_memberSensitiveContactSplitPersists` |
| `SAME_EVENT_RETURN_FIDELITY` | **`MISSING`** | — (même soudure que route 1) |
| `OFF_CONTRADICTION_ROUTE_2` | **`MISSING`** | — |
| `RH_FROM_ROUTE_2` | **`MISSING`** | — (route explicitement non conclusive) |

---

## 10. VISIBILITÉ ARITHMÉTIQUE FINIE — audit §10 de la mission

`CanonicalPrimeSeparatesDilatedGrid` **n'est pas démontré** et reste une **entrée classique nommée**.

Son contenu exact est **uniquement** : *présence d'un premier canonique dans un intervalle
multiplicatif de rapport fixe* situé sur une progression géométrique. **Ce n'est pas une
équidistribution de `log p` modulo un pas** : aucune densité, aucune répartition, aucun terme
d'erreur n'est demandé. La docstring du dépôt le qualifiait abusivement d'« équidistribution » ;
**cette docstring a été corrigée ce tour** (correction de commentaire Lean, aucun énoncé modifié).

Recherche de fondation (effectuée ce tour) :

* Mathlib v4.31.0 — `Mathlib/NumberTheory/` n'expose **ni** théorème des nombres premiers **ni**
  tauberien de Wiener–Ikehara (aucun énoncé asymptotique de `Nat.primeCounting`).
* `Nat.exists_prime_lt_and_le_two_mul` (Bertrand) couvre **uniquement** `exp δ ≥ 2`, donc pas les
  `δ` petits — précisément ceux produits par un défaut radial faible.
* Aucune fondation suffisante dans le dépôt.

Conséquences appliquées : théorème conservé **conditionnel**, signalé explicitement, **aucun
axiome ajouté**, **route non promue en route principale de RH**.

---

## 11. AUDIT DE FORCE — 17 questions de la mission §12, sur la chaîne active

| # | Question | Réponse | Ligne dégradée |
|---|---|---|---|
| 1 | même objet que le maître ? | oui sauf L1 | L1 → `IT` |
| 2 | quantificateurs identiques ou plus faibles ? | **non pour L1** (injection globale ⊃ localité du maître) | L1 → `IT` |
| 3 | hypothèses autorisées ? | non pour `hDistinct`/`hNullity` | terminal → `CC` |
| 4 | une hypothèse contient-elle la conclusion ? | **oui** : `L1 ∧ L2` ⊢ `∀ e, β = 1/2` (prouvé) | terminal → `CC` |
| 5 | champ terminal non dérivé dans une structure ? | **non** — `LocalZeroPrimeIncidence` n'a que des conclusions | — |
| 6 | même zéro conservé ? | oui | — |
| 7 | vrai miroir fonctionnel ? | oui (`functionalMirror`, jamais le conjugué) | — |
| 8 | vraie paire de contacts du même membre ? | oui | — |
| 9 | GZ = grammaire interne réelle ? | oui | — |
| 10 | EncZ = reconstruction première ? | oui | — |
| 11 | `EncZ=M` utilisé dans le bon sens ? | oui (et l'ancienne N2 `OFF → EncZ≠M` reste révoquée) | — |
| 12 | rang zéro identifié à un rang premier ? | non | — |
| 13 | grandeur réelle identifiée à une grandeur naturelle ? | non (`InternalZeroGapEntry.value : ℝ`, `CanonicalPrimeGapEntry.value : ℕ`, jamais comparées) | — |
| 14 | premier sélectionné artificiellement ? | non | — |
| 15 | compile réellement ? | oui, 0 erreur | — |
| 16 | axiomes limités aux autorisés ? | oui | — |
| 17 | connecté au théorème RH final ? | **non** pour les nouveaux théorèmes | §15b, §19(a) → `PCNW` |

---

## 12. VERDICT

```text
RIEMANN_HYPOTHESIS_PROVED = false
```

Critères de §18 non satisfaits : `hDistinct`/`hNullity` restent des arguments libres de force RH
(prouvé), la soudure locale GZ → événement → EncZ/M n'est pas dérivée,
`FIRST_UNCOMPILED_SEMANTIC_ARROW ≠ NONE`, et
`FINAL_SEMANTIC_PARAGRAPH_END_TO_END_CONNECTED = false`.

Satisfaits : `sorry=0`, `admit=0`, aucun nouvel axiome, `#print axioms` conforme, build complet.

---

## 13. LE PREMIER MAILLON MANQUANT — travail effectué ce tour et réduction obtenue

### 13.1 Le théorème/manquement qui empêche la prochaine flèche

**La construction, depuis la seule paire de contacts du membre, du vrai premier canonique qui
occupe le centre de sa cellule** (maître §15, acquis §35(9)).

### 13.2 Son type Lean exact

```lean
def ContactCellInhabitedByCanonicalPrime : Prop :=
  ∀ (e : TrueZeroGrammarEvent) (branch : ℤ), 0 < e.gamma →
    ∃ pEvent : CanonicalPrimeEvent,
      e.leftContact branch ≤ (pEvent.centerPrime : ℝ) ∧
        (pEvent.centerPrime : ℝ) < e.rightContact branch 1
```

### 13.3 Pourquoi il n'est pas déjà démontré

La cellule est l'intervalle **multiplicatif** `(L(branch), R(branch,1)]` de rapport **fixe**
`exp(pi / gamma)`. Affirmer qu'elle contient un premier canonique est une **présence de premier
dans un intervalle multiplicatif de rapport fixe**. Or :

* Mathlib v4.31.0 ne contient ni le théorème des nombres premiers ni Wiener–Ikehara (vérifié) ;
* Bertrand ne couvre que le rapport `≥ 2`, alors que `exp(pi/gamma) → 1` quand la hauteur croît ;
* aucune fondation suffisante n'existe dans le dépôt.

**Résultat d'unification obtenu ce tour** : ce fait est **exactement le même contenu
arithmétique** que `CanonicalPrimeSeparatesDilatedGrid`, l'entrée nommée de la seconde route.
**Les deux routes butent donc sur UN SEUL fait arithmétique**, et non sur deux obstacles
indépendants. C'est une réduction réelle de la surface du problème.

### 13.4 Théorèmes déjà compilés qui fournissent ses prémisses

| Prémisse disponible | Théorème |
|---|---|
| la cellule est bien définie et relit Γ et β du même membre | `trueZeroContacts_recoverGamma`, `trueZeroContacts_recoverBeta` |
| la paire de contacts identifie le membre | `trueZeroContactPair_injective` |
| **un premier donné tombe dans la cellule de sa branche canonique** | **`primeEvent_mem_canonicalContactCell`** *(NOUVEAU)* |
| **cette cellule est UNIQUE — « centre unique » de §15** | **`contactBranch_unique_of_mem_contactCell`** *(NOUVEAU)* |
| l'environnement premier est fixé par l'événement | `CanonicalPrimeEvent.*` |
| l'histoire première est rigide | `CanonicalPrimeGapEntry.not_isNull`, `RhGap.p_strictMono` |
| `EncZ = M` | `zeroSource_reconstructsCanonicalPrimeGrammar` |
| OFF produit une vraie entrée nulle de GZ | `offlineMirror_nullGap_occursInInternalZeroGrammar` |

### 13.5 Preuves réellement tentées ce tour, et résultats exacts

| Tentative | Résultat exact |
|---|---|
| Prouver `PrimeEventFallsInCanonicalContactCell` par encadrement du plancher + monotonie de `exp` | **RÉUSSIE** — `primeEvent_mem_canonicalContactCell`, inconditionnel, axiomes conformes |
| Prouver la réciproque (unicité de la branche contenant un premier donné) via `Int.floor_eq_iff` | **RÉUSSIE** — `contactBranch_unique_of_mem_contactCell` |
| Prouver que le décalage membre/miroir est constant en l'échelle lue | **RÉUSSIE** — `mirrorBranchCoordinate_sub_eq_offset` |
| Prouver que ce décalage est non nul sous OFF et nul au centre | **RÉUSSIE** — `mirrorBranchOffset_ne_zero_of_offline`, `mirrorBranchOffset_eq_zero_of_central` |
| Construire l'incidence locale GZ→événement **sans** champ supposé et **sans** `eventOf` global | **RÉUSSIE** — `LocalZeroPrimeIncidence` / `localZeroPrimeIncidence`, six champs tous démontrés |
| Dériver `z.isNull ↔ p.isNull` depuis l'incidence locale | **ÉCHOUÉE, et la cause est identifiée** : l'incidence locale relie les **contacts** à un événement premier **déjà donné**. Pour la relation nulle de GZ produite par OFF, aucun événement premier n'est encore attaché aux deux membres, faute du premier central de §15. |
| Dériver la séparation membre/miroir au niveau de l'événement premier | **RÉDUITE, non close** — `mirrorBranch_ne_iff_floor_ne` montre que la séparation équivaut EXACTEMENT au franchissement d'un entier par le décalage constant. Un décalage réel non nul ne franchit un entier que pour certaines coordonnées : il faut un **premier franchisseur**, qui relève du même fait arithmétique que §13.3. |
| Mesurer la force des prémisses terminales libres | **RÉUSSIE** — `obligationPair_hasRiemannHypothesisStrength` (force RH) et `exists_eventOf_satisfying_nullityObligation` (L2 seule est libre) |
| Trouver une fondation Mathlib/dépôt pour `CanonicalPrimeSeparatesDilatedGrid` | **ÉCHOUÉE** — aucune ; théorème maintenu **conditionnel**, aucun axiome ajouté |

### 13.6 La prochaine réduction mathématique concrète

Un seul énoncé arithmétique commande désormais les deux routes :

> **Pour tout `alpha > 0` et tout intervalle multiplicatif de rapport `exp(alpha)` situé
> suffisamment loin, il existe un premier canonique dans cet intervalle.**

Trois voies, par ordre de coût croissant :

1. **Restreindre le régime au cas où le rapport dépasse 2.** Bertrand
   (`Nat.exists_prime_lt_and_le_two_mul`) **est** disponible dans Mathlib et clôt le cas
   `pi / gamma ≥ log 2`, c'est-à-dire les hauteurs `gamma ≤ pi / log 2 ≈ 4.53`. Cela ne prouve
   rien d'universel, mais fournit un **régime réellement inconditionnel** et un test de fidélité
   de bout en bout de la chaîne, sur lequel la soudure §25 pourra être dérivée sans entrée
   nommée. **C'est le prochain pas concret recommandé.**
2. **Porter dans le dépôt une borne de Chebyshev effective** suffisante pour produire un premier
   dans `(x, x·exp(alpha)]` pour `x` grand, à `alpha` fixé.
3. **Porter le théorème des nombres premiers** (Wiener–Ikehara), absent de Mathlib v4.31.0.

Aucune de ces voies ne touche au maître sémantique ; toutes corrigent uniquement la traduction.
