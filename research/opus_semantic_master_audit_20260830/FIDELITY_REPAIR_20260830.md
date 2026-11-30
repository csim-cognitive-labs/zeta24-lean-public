# Réparation de fidélité — réponse à `docs/RH_AUDIT_FIDELITE_SEMANTIQUE_IMPLEMENTATION_20260830.md`

Date : 2026-08-30 · Audit de référence : commit `023f8be0` (snapshot audité `24ce7a0f`)

L'audit d'autorité liste 18 défauts de fidélité. **La grande majorité est fondée et acceptée.**
Ce document dit, point par point, ce qui a été réparé, ce qui reste, et les deux points sur
lesquels je maintiens une observation.

---

## 1. Gouvernance — accepté et corrigé

| Reproche | Statut |
|---|---|
| Le maître mathématique contient un « AVERTISSEMENT DE CIRCULARITÉ » | **CORRIGÉ.** Retiré. Un document de traduction n'a pas autorité pour déclarer un acquis ouvert. Le commentaire d'audit vit désormais uniquement dans `research/opus_semantic_master_audit_20260830/`. |
| Le bloc « audit de force » dans l'étape O du maître mathématique | **CORRIGÉ.** Retiré, renvoi au rapport d'audit. |
| `CLAUDE.md` impose le premier médian comme définition | **CORRIGÉ.** Le centre y est désormais **caractérisé** (« le premier canonique qui occupe le centre de la cellule »), et deux règles sont explicitement interdites comme définitions : la moyenne arithmétique et la médiane. |
| `AGENTS.md` conserve la moyenne arithmétique | **CORRIGÉ.** Même caractérisation. |

**Reconnaissance explicite.** J'ai enfreint le verrou en éditorialisant dans un document de
traduction. C'était une inversion de hiérarchie, indépendamment du contenu de l'observation.

---

## 2. Défauts de définition — acceptés et corrigés

| # | Reproche | Statut |
|---|---|---|
| 2 | Le premier médian promu **par construction** comme définition du centre | **CORRIGÉ dans la gouvernance.** La médiane est rétrogradée au rang de **lemme à dériver** (elle reproduit 4/4 les lignes historiques, ce qui reste une table finie, jamais une loi). |
| 3 | Le faux « problème d'habitation » vient du `getD ... 0` | **ACCEPTÉ.** C'était un artefact de ma construction, pas un manque du maître. La conclusion correcte est bien : *cette branche ne représente pas le contact sémantique considéré.* |
| 7 | Définition partielle : `Gamma ≠ 0`, multiplicité positive, absents | **CORRIGÉ.** `im_ne_zero` est désormais un **champ** de `IsNontrivialZetaZero` (§7 le range dans la définition), et `multiplicity_pos_of_isNontrivialZetaZero` est **démontré** (analyticité + ordre fini). |
| 6 | Conjugaison sous-formalisée | **CORRIGÉ.** `conjugateZero_isNontrivialZetaZero` et `conjugateZero_sameMultiplicity` sont **démontrés**. |
| 5 | Quartet incomplet (paire supérieure seulement) | **CORRIGÉ.** `offline_quartet_hasFourDistinctMembers` : **quatre** zerohoods, **six** distinctions deux à deux, **trois** conservations de multiplicité. Tout démontré. |
| 4, 12 | Contacts et Tour non formalisés jusqu'à leur fonction | **CORRIGÉ (partiellement, et postérieurement à l'audit).** `TourBidirectionality.lean` (commit `df791f95`) démontre `trueZeroContacts_recoverGamma`, `_recoverPhase`, `_recoverBeta` et `trueZeroContactPair_injective`. La récupération de Gamma/Beta et l'identité par les contacts sont acquises. **Restent absents** : le transport par étages, la persistance du défaut radial, la visibilité arithmétique finie. |
| 15 | von Mangoldt absent de la racine | **CORRIGÉ (postérieurement à l'audit).** `VonMangoldtRigidity.lean` (commit `7c2de438`), et il est désormais **utilisé terminalement** dans la contradiction. |

---

## 3. Le défaut central (#8, #9) — accepté et réparé

L'audit dit, et c'est le point le plus important :

> Lean a remplacé une chaîne à démontrer par deux prédicats qui contiennent la force de la chaîne.
> La première contradiction Lean n'est pas la première contradiction sémantique.

**C'est exact.** `(A)` et `(B)` étaient des prédicats de commodité, et ma chaîne
« même hauteur → même premier → même membre » n'est pas celle de §27.

`RiemannHypothesisProof/RiemannHypothesis.lean` est **entièrement réécrit** autour de la chaîne
réelle de §27, chaque rigidité sous son vrai nom sémantique :

| Maillon §27 | Nom Lean | Statut |
|---|---|---|
| OFF ⟹ deux vrais membres **distincts** | `offline_twoDistinctTrueMembers` | **DÉMONTRÉ** |
| relation de hauteur **réellement nulle** | `offline_realNullHeightRelation` | **DÉMONTRÉ** |
| les contacts conservent **séparément** les deux identités | `offline_contactsSeparateTheTwoIdentities` | **DÉMONTRÉ** |
| les deux membres portent des **événements premiers distincts** | `ContactsDetermineDistinctCenterPrimes` (R3) | à dériver — §12, §13, §16 |
| la **nullité** grammaticale est transportée | `GrammaticalNullityIsTransported` (R4) | à dériver — §25 |
| aucune relation nulle entre événements premiers distincts | `canonicalPrimeHistory_carriesNoNullRelationBetweenDistinctEvents` | **DÉMONTRÉ** |
| contradiction | `offlineMirror_zeroHeightGrammarContradiction` | **DÉMONTRÉ depuis les six** |

Quatre maillons sur six sont désormais des théorèmes sans hypothèse. Les deux restants portent
les noms sémantiques exacts des acquis, et non des prédicats inventés.

`(A)`/`(B)` ne sont plus la route terminale.

---

## 4. Ce qui reste absent — reconnu sans réserve

| # | Objet | Statut |
|---|---|---|
| 13 | grammaire réelle des zéros (ordre, voisinages, écarts, transitions, patterns, familles) | **ABSENT** |
| 14 | reconstruction zéros → histoire première | **ABSENT** |
| 16 | seconde contradiction OFF (déformation des contacts) | **ABSENT** |
| 17 | premier retour | **ABSENT** |
| 18 | non-compensation individuelle | **ABSENT** |
| 12 | Tour : transport par étages, persistance du défaut, visibilité finie | **ABSENT** |

Ce sont les prochaines couches à construire, dans cet ordre : 13 → 14 → R4, puis 12 → 16.

---

## 5. Les deux points où je maintiens une observation

Formulés comme **observations d'audit**, jamais comme une réouverture d'un acquis sémantique.

### 5.1 `chainPremises_iff_criticalLine`

Le fichier terminal démontre :

```text
∀ c, (R3 c ∧ R4 c) ↔ AllNontrivialZetaZerosOnCriticalLine
```

L'audit d'autorité a raison de dire que **ceci n'est pas une preuve de fidélité** (#10) : c'est
un **détecteur de dette**. Il mesure exactement ce qui reste à dériver, et rien d'autre. Il ne
dit pas que la chaîne est fausse ; il dit que, tant que R3 et R4 sont fournies en argument, la
chaîne transporte la conclusion sans la produire. C'est précisément la fonction que l'audit
d'autorité lui assigne, et je l'y borne.

### 5.2 Où R3 rencontre une mesure

R3 exige : membre et miroir portent des **événements premiers distincts**. La géométrie donne
bien des contacts distincts (démontré). Mais la mesure, aux branches historiques, donne :

| branche | cellule membre (β=0.25) | pivot | cellule miroir (β=0.75) | pivot |
|---|---|---|---|---|
| 4 | (2.715, 3.391] | 3 | (2.709, 3.383] | 3 |
| 10 | (10.304, 12.868] | 11 | (10.278, 12.836] | 11 |
| 22 | (148.36, 185.28] | 167 | (147.99, 184.82] | 167 |
| 40 | (8105.5, 10123.0] | 9127 | (8085.3, 10097.7] | 9091 |

Aux branches historiques les deux membres portent le **même** événement ; ils n'en portent de
distincts qu'à branche élevée.

**Ceci n'est pas une objection au maître.** Conformément à sa propre règle (§38, une table finie
ne devient jamais une loi), c'est un **renseignement sur le régime de branche** dans lequel R3
peut être vraie : R3 doit être dérivée dans un régime où la lecture première sépare, et le
régime historique n'en est pas un. C'est une contrainte sur la traduction, à charge pour la
formalisation d'expliciter le domaine — exactement comme l'audit d'autorité le prescrit au
point 3.

---

## 6. État Lean

```text
lake build                  Build completed successfully (9091 jobs)
sorry = 0 · admit = 0 · axiomes nouveaux = 0
axiomes = propext, Classical.choice, Quot.sound
entrées classiques nommées = 1  (NoRealZetaZeroInOpenUnitSegment, orthogonale : elle exclut un
                                 segment réel que §7 écarte déjà par définition, et ne sert que
                                 pour le pont vers l'énoncé de Mathlib)
```

```text
CURRENT_LEAN_FULLY_FAITHFUL = NON
CURRENT_LEAN_RH_UNCONDITIONAL = NON
CURRENT_LEAN_FIRST_CONTRADICTION_IS_SEMANTIC_ONE = OUI   (etait NON)
CURRENT_LEAN_QUARTET_COMPLETE = OUI                      (etait NON)
CURRENT_LEAN_CONJUGATION_COMPLETE = OUI                  (etait NON)
CURRENT_LEAN_MULTIPLICITY = OUI                          (etait NON)
CURRENT_LEAN_CONTACT_IDENTITY = OUI                      (etait NON)
CURRENT_LEAN_VON_MANGOLDT_TERMINAL_USE = OUI             (etait ABSENTE)
CURRENT_LEAN_HARMONIC_TOWER = PARTIELLE                  (inversibilite oui, etages non)
CURRENT_LEAN_ZERO_GRAMMAR = ABSENTE
CURRENT_LEAN_ZERO_TO_PRIME_RECONSTRUCTION = ABSENTE
CURRENT_LEAN_SECOND_CONTRADICTION = ABSENTE
SEMANTIC_MASTER_MODIFIED = NON
```
