# RHV4 — restauration du noyau Astra + tentative infructueuse de conversion de l'unique prémisse

Date : 2026-09-16
Portée : `formalization/rhv4_lean/**` uniquement. Les trois maîtres RHV4
(`docs/RHV4_STRATEGIE_SEMANTIQUE.md`, `docs/RHV4_STRATEGIE_MATHEMATIQUE.md`,
`docs/RHV4_STRATEGIE_LEAN.md`) et `CLAUDE.md` ne sont pas modifiés par ce commit.

## 1. Constat de départ

`main` (avant ce commit) contenait déjà les trois maîtres RHV4 gelés, déclarant
`ASTRA_KERNEL_SHA=66162218c486bef0f495aa49b22bd6ace16ff713` comme noyau Lean
normatif — compilé jusqu'à `RHV4Lean.riemannHypothesis_rhv4 : RiemannHypothesis`
avec exactement une prémisse scientifique, `PENDING_ExperimentalInterMemberPiOverT`.

Mais le code Lean réellement présent sur `main` avait été altéré par un commit
antérieur au gel des maîtres (`99ba2601`, *« Build member-sensitive PRE-OFF weld
and retire experimental closure »*, 2026-09-15 17:22), qui a :

- supprimé `RHV4Lean/Pending/ExperimentalInterMemberPiOverT.lean` ;
- supprimé `RHV4Lean/Bridge/InterMemberProgression.lean` et
  `RHV4Lean/Prime/ContactProgression.lean` ;
- réécrit `RHV4Lean/Terminal/ConditionalRH.lean` pour remplacer
  `riemannHypothesis_rhv4 : RiemannHypothesis` (inconditionnel modulo la seule
  prémisse) par un théorème strictement plus faible prenant `NoOff` en
  hypothèse au lieu de le démontrer.

Résultat : `RHV4Lean.riemannHypothesis_rhv4` n'existait plus dans l'arbre
source de `main` avant ce commit — seulement dans un `.lake` de compilation
périmé. Ceci contredisait directement les trois maîtres, désormais gelés
*après* cette suppression, qui déclarent ce théorème comme le noyau de
référence.

## 2. Restauration effectuée (ce commit)

Restauration, depuis le commit Astra `66162218c486bef0f495aa49b22bd6ace16ff713`,
des seuls fichiers Lean/configuration nécessaires à la reproduction exacte du
noyau gelé — sans toucher aux trois maîtres ni à `CLAUDE.md` :

- `formalization/rhv4_lean/RHV4Lean.lean`
- `formalization/rhv4_lean/RHV4Lean/Bridge/InterMemberProgression.lean`
- `formalization/rhv4_lean/RHV4Lean/Off/InterMemberSeparation.lean`
- `formalization/rhv4_lean/RHV4Lean/Pending/ExperimentalInterMemberPiOverT.lean`
- `formalization/rhv4_lean/RHV4Lean/Terminal/ConditionalRH.lean`
- `formalization/rhv4_lean/RHV4Lean/Prime/ContactProgression.lean`
- `formalization/rhv4_lean/RHV4Lean/Audit.lean`
- `formalization/rhv4_lean/Certification/{SinglePremiseAudit.lean,FROZEN_INPUTS.sha256,comparator.json,run_comparator.sh,scan_single_premise.py}`
- `formalization/rhv4_lean/RHV4Certification/{Challenge.lean,Solution.lean}`

Aucun autre fichier n'est touché. Les modules ajoutés par `99ba2601`
(`Bridge/MemberSensitivePreOffWeld.lean`, `Off/OffMirrorCountedEvent.lean`,
`Prime/DiscreteEvents.lean`, `Prime/CanonicalEventPaths.lean`,
`Prime/ReconstructedEventPaths.lean`) restent présents sur disque mais ne sont
plus importés par `RHV4Lean.lean` (import list Astra) : ils ne participent
plus au noyau, sans être supprimés du dépôt.

## 3. Preuves de reproduction exacte du noyau gelé

Voir fichiers joints dans ce répertoire :

- `build.txt` — `lake build RHV4Lean` : **succès**
  (« Build completed successfully (4007 jobs) », seulement des avertissements
  de style/linter, aucune erreur).
- `frozen-inputs-sha256check.txt` — `sha256sum --check
  Certification/FROZEN_INPUTS.sha256` : **4/4 OK**, confirmant que les
  fichiers restaurés sont bit-à-bit identiques au commit Astra.
- `single-premise-audit.txt` — `lake env lean
  Certification/SinglePremiseAudit.lean` : confirme
  `RHV4Lean.riemannHypothesis_rhv4` dépend exactement de
  `[propext, Classical.choice, Quot.sound,
  RHV4Lean.PENDING_ExperimentalInterMemberPiOverT]`,
  `SCIENTIFIC_PREMISE_COUNT=1`.
- `scan.json` — `scan_single_premise.py` : `sorry=0`, `admit=0`, l'unique
  `axiom` du périmètre RHV4 est bien
  `RHV4Lean/Pending/ExperimentalInterMemberPiOverT.lean`.

```text
ASTRA_KERNEL_SHA=66162218c486bef0f495aa49b22bd6ace16ff713
KERNEL_RESTORED_ON=main
LAKE_BUILD_RHV4=PASS (4007 jobs)
FROZEN_INPUTS_SHA256=PASS
SCIENTIFIC_PREMISE_COUNT=1
SORRY=0
ADMIT=0
RH_THEOREM=RHV4Lean.riemannHypothesis_rhv4
RH_COMPILES_WITH_SINGLE_PREMISE=true
LEAN_FINAL_RH_CERTIFIED=false
```

## 4. Tentative de conversion de l'unique prémisse — ÉCHOUÉE

Transformation tentée : `PENDING_ExperimentalInterMemberPiOverT : axiom` →
`theorem` de même contrat exact, en s'appuyant d'abord sur une preuve
autoportée du quantum tangentiel (`elementaryTowerWidth_from_tangent_period`,
qui compile et ferme sans dépendance scientifique), puis en cherchant à relier
ce quantum interne à la séparation entre les Tours de deux membres distincts.

**Résultat : le but exact n'a pas pu être démontré, et n'a pas été fermé par
une esquive interdite (pas de `sorry`, pas d'`admit`, pas de nouvel axiome, pas
de modification de la signature ou de l'aval).** `PENDING_ExperimentalInterMemberPiOverT`
reste donc un `axiom`, inchangé, dans ce commit.

### Pourquoi, précisément

Le but à démontrer est une égalité entre deux quantités de nature différente :

- `interMemberLogSeparation z w` est une quantité **analytique réelle**,
  construite à partir de la phase et de la hauteur propres de chacun des deux
  membres `z` et `w` (`logIncidence(x,0) = phase(x) / height(x)`).
- Les hypothèses disponibles (`hConsecutive : PZeroMembersConsecutive`,
  `hGrammar : TowerSatisfiesNext`) ne portent, elles, que sur un **ordre**
  (« `z` précède `w` sans membre interposé ») et sur un **rang arithmétique de
  comptage premier** (`memberGrammarRank x := nZeroSourceIndex x.1`, plus son
  successeur). Aucune de ces hypothèses ne contient — ni directement ni via un
  parent déjà compilé du noyau — la moindre information sur la valeur réelle
  de la phase ou de la hauteur de `w` par rapport à celles de `z`.

Le seul fait autoporté disponible sur `pi/T`
(`elementaryTowerWidth_from_tangent_period`, comme
`thm_trueTower_consecutive_width`/`thm_trueTower_logQuantum_to_angularQuantum`
déjà présents dans le noyau) est un fait **interne à une seule Tour** : il
relie deux occurrences tangentielles consécutives (`k`, `k+1`) d'un **même**
membre. Il ne dit rien sur la relation entre les Tours de deux membres
distincts.

Aucun théorème déjà compilé dans le noyau (recherche exhaustive dans
`Tower/`, `Prime/`, `Global/`, `Core/`, `Off/` restaurés) ne relie le rang de
comptage premier successeur à une égalité entre incidences réelles de deux
Tours différentes. Le pont manquant équivaudrait donc à *affirmer* — sans
preuve disponible dans le noyau — que deux vrais zéros consécutifs au sens
grammatical ont des coordonnées `(beta,T)` telles que leurs Tours coïncident à
un décalage entier de `pi/T` près. C'est exactement le contenu analytique non
prouvé que porte déjà la prémisse : le formaliser autrement n'aurait fait que
déplacer la même affirmation sous un autre nom, ce qui est explicitement
interdit par les trois maîtres.

Détail du but restant et des parents inspectés :

```text
THEOREM=PENDING_ExperimentalInterMemberPiOverT
EXACT_GOAL=interMemberLogSeparation z w = Real.pi / rZeroHeight z.1
  où interMemberLogSeparation z w = |logIncidence(w,0) - logIncidence(z,0)|
  et logIncidence(x,k) = (phase(x) + k*pi) / height(x)
AVAILABLE_HYPOTHESES=
  hConsecutive : PZeroMembersConsecutive z.1 w.1  (pur ordre, aucune donnée analytique)
  hGrammar : TowerSatisfiesNext z w  (succession de rang de comptage premier nZeroSourceIndex)
EXISTING_KERNEL_PARENTS=
  thm_trueTower_consecutive_width, thm_trueTower_logQuantum_to_angularQuantum (TAN-Q, interne à UNE Tour)
  thm_memberGrammarRank_succ_of_passage, thm_memberGrammar_sameEvent_of_passage (rang arithmétique uniquement)
  thm_M9_memberOccurrence_eq_canonicalAnchor, thm_stateWindow_pivot_eq_M9Occurrence (ancre premier, pas d'incidence réelle)
AUTONOMOUS_W_FACT=
  elementaryTowerWidth_from_tangent_period compile et ferme ; établit W=pi/T pour k,k+1 d'UNE SEULE Tour.
MISSING_DERIVATION=
  Aucun pont compilé entre le rang arithmétique successeur et une égalité d'incidences réelles entre
  deux Tours distinctes. Fermer le but exigerait d'affirmer ce pont sans preuve — soit reproduire le
  contenu non prouvé de la prémisse elle-même.
```

## 5. Ce qui n'a pas été fait (conformément aux maîtres)

- Aucune modification de `interMemberLogSeparation`, `TowerSatisfiesNext`, ou
  de la signature de `PENDING_ExperimentalInterMemberPiOverT`.
- Aucun consommateur (`thm_sameHeightPair_cannotSatisfyNext`,
  `thm_offMirror_grammaticalIncompatibility`, `thm_noOff`,
  `riemannHypothesis_rhv4`) modifié.
- Aucun `sorry`, `admit`, nouvel axiome ou nouvelle prémisse.
- Aucun retour à une route RHV2/RHV3 alternative, aucune nouvelle
  architecture F16/F19.
- Les trois maîtres RHV4 et `CLAUDE.md` ne sont pas modifiés.

## 6. Statut final de ce commit

```text
ASTRA_KERNEL_SHA=66162218c486bef0f495aa49b22bd6ace16ff713
KERNEL_REASONING_CHANGED=false
PENDING_AXIOM_REMOVED=false
PENDING_THEOREM_COMPILED=false
NEW_SCIENTIFIC_PREMISE_COUNT=0
SORRY=0
ADMIT=0
NEW_AXIOM=0
LAKE_BUILD_RHV4=PASS
FINAL_RH_THEOREM=RHV4Lean.riemannHypothesis_rhv4
FINAL_RH_AXIOMS=[propext, Classical.choice, Quot.sound, RHV4Lean.PENDING_ExperimentalInterMemberPiOverT]
RH_COMPILED_WITHOUT_SCIENTIFIC_PREMISE=false
LEAN_FINAL_RH_CERTIFIED=false
```

Ce commit restaure fidèlement, sur `main`, le noyau conditionnel Astra déclaré
gelé par les trois maîtres RHV4 (perdu sur `main` par un commit antérieur au
gel). La conversion de l'unique prémisse en théorème reste un but ouvert,
documenté ci-dessus, et n'a pas été forcée par une esquive interdite.
