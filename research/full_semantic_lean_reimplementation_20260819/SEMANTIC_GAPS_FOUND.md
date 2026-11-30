# SEMANTIC_GAPS_FOUND — écarts sémantique ↔ Lean trouvés et traités

Date : 2026-08-19.

## 1. Écarts CORRIGÉS par la réimplémentation

| # | Écart | Diagnostic | Correction | Théorème de clôture |
|---|---|---|---|---|
| A | le vrai couple n'appartenait pas au contexte local utilisé | `carrier_pair_localizes_captured_true_pair` ne prouvait que l'appartenance à `zeroHeightFinset source T` ; la fenêtre de rang `n=2,k=2` n'a aucun théorème d'appartenance pour un zéro arbitraire | le contexte local devient la FIBRE DE HAUTEUR du membre (§25) — cela corrige l'APPARTENANCE du couple, mais ne remplace PAS le trouble collectif ordonné, qui est un objet séparé (voir Round27G, `OrderedConstellationTrouble`) | `LocalZeroContext.zero_mem_members`, `LocalZeroContext.mirror_mem_members`, `…localizes_true_pair` |
| B | appariement de rang zéro↔premier interdit par le §38 | `ZeroPrimeGrammarCapture (n k)` : un seul couple d'indices pour les deux côtés | quatre indices indépendants | `decoupled_capture_indices_are_free` |
| C | reconstruction globale confondue avec sélection locale | `encodeZeroGrammar` consomme la source globale, pas la fenêtre `zeroSide` | énoncé comme THÉORÈME, et les niveaux séparés en trois types | `decoupled_primeSide_independent_of_zero_window`, `decoupled_zeroSide_independent_of_prime_window` |
| D | type générique `n,k`, théorèmes en `2,4` | aucune loi de sélection du bloc n'existe dans le dépôt | généralisation complète de la tour, du transport, de l'opérateur et de l'algèbre au bloc sélectionné, plus preuve que le choix du bloc est immatériel | `blockCrossOperator_orientedFidelity_iff_critical`, `blockFidelity_iff_terminalFidelity` |
| E | grammaire du carrier ↔ `primeSide` de la capture | coïncidences séparées avec un objet canonique global | projections explicites depuis `P.capture.primeSide` | `directCarrier_state_from_primeSide`, `orientedIndicator_from_primeSide`, `directCarrier_signedTransition_from_primeSide`, `block_entry_from_primeSide`, `block_exit_from_primeSide`, `block_grammatical_return` |
| F | trouble collectif ↔ défaut radial identifiés | deux chaînes séparées, aucun objet commun | `MirrorPairDefect` réunit les données du couple avec DEUX projections distinctes et interdiction explicite d'identification ; son champ `verticalGap = 0` n'est PAS l'entrée successive de `constellationGaps` — le trouble collectif ORDONNÉ reste un objet distinct (voir Round27G) | `MirrorPairDefect.projections_never_identified`, `defect_two_manifestations` |
| G | persistance non implémentée | chaîne documentaire a posteriori | chaîne typée complète + injectivité ; la persistance radiale est prouvée, et Round27G réactive en plus le témoin du trouble ordonné issu du MÊME cas hors ligne (`offLine_positive_member_yields_partnership_and_ordered_trouble`) — toutes les manifestations collectives ne sont pas pour autant numériquement identifiées | `radial_defect_recovered_from_operator` |
| H | TDD non dépendant du même objet | 33 champs universels ambiants | `FiberedPartnershipTDD P`, sujet = paramètre | `fiberedPartnershipTDDMinusFidelity_holds` |

## 2. Raffinements SÉMANTIQUES minimaux, explicites et documentés

### R1 — §15 « famille de patterns » : niveau descriptif non chargé

La sémantique §15 décrit un regroupement de plusieurs **patterns** de même rôle
organisationnel. Lean possède `family : Fin k → ℕ` et `familyOrder : List ℕ`, qui sont des
familles **primitives d'écarts** (§11), pas des classes de patterns.

Audit : aucune étape §44–§64 n'utilise le niveau §15. La loi terminale porte sur les deux
orientations d'un même bloc.

Raffinement retenu : **§15 est déclaré descriptif et non chargé** pour la fermeture actuelle.
Il n'est ni supprimé de la sémantique, ni faussement implémenté par un objet qui n'en a que le
nom. Si une future loi productrice l'exige, un type distinct devra être construit.

### R2 — §20 « densité globale » : force réelle nommée

Lean fournit `globalDensity i = piCount (p (n+i))` — un **rang exact** — et
`globalDensityTheta i = ∑_{m<n+i} log (p m)` — une **valeur de Chebyshev θ**. Ni l'un ni
l'autre n'est une densité asymptotique. Le §20 reste valide comme « occupation/comptage
global » ; toute lecture asymptotique est interdite dans les rapports.

## 3. Écarts NON corrigés (et pourquoi)

| # | Écart | Statut |
|---|---|---|
| §19 méta-pattern | présent dans le dépôt, hors porteur terminal | non chargé ; classé `RESOURCE_ONLY`. Le charger sans loi qui l'utilise serait de l'ornement. |
| §49 pivot | `Round26FH/FI` existent, audités `GENERIC_CONTROL` | conservé comme ressource ; aucune orientation discriminante ne s'en déduit (résultat 10EF/10EL, reconfirmé par `Q4_grammatical_assembly_is_member_blind`). |
| §55–§56 loi d'admissibilité | **MISSING** | c'est le verrou. Aucun candidat testé ne le franchit — voir `FIELD_33_PRODUCER_AUDIT.md`. |

## 4. Ce que l'audit a REVU et confirmé sans changement

* multiplicité (§26) : `S.mult`, `canonicalZeroMultiplicity`, champ `multiplicities` — présent et exact.
* ordre (§16) : partout des `List`, jamais des `Finset` non ordonnés — exact.
* symétries (§29) : `symmetries` du bloc de constellation, `reflectConjZero` involutif — exact.
* multiplicité/ordre/densité dans le porteur terminal : **absents du porteur**, et c'est correct — le §43 n'exige que membre, miroir, hauteur, différence propre, bloc, orientations, tour, constellation. Prétendre qu'ils sont utilisés serait faux.
* entrée/sortie (§17) : `entry`/`exitState`, désormais reliés aux ancrages de `P` (`block_entry_from_primeSide`, `block_exit_from_primeSide`).
* assemblage (§18) : `grammarCompositionSurface` sur les ancrages de `P`.
