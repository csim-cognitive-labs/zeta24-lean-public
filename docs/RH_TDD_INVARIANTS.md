# Invariants TDD RH — autorité active

```text
DATE = 2026-08-19
STATUS = ACTIVE_CANONICAL
TDD_NON_REGRESSION = MANDATORY
LEAN_END_TO_END_CHAIN = MUST_REMAIN_COMPILABLE
SEMANTIC_MATH_COHERENCE_MATRIX = MANDATORY_ACCEPTANCE_GATE
GLOBAL_BUILD = MUST_REMAIN_GREEN
OPEN_LOCK_COUNT = 1
```

Ce document fixe les invariants TDD non négociables de la formalisation RH. Ils s'appliquent à tout tour, toute expérience, toute généralisation, toute correction et toute tentative de fermeture.

## 1. Invariant de non-régression Lean

Le dépôt possède déjà une chaîne Lean compilable jusqu'au théorème terminal `RiemannHypothesis`, avec le verrou terminal explicitement isolé par `orientedFidelitySurface`.

Il est interdit de passer d'un état où cette chaîne compile à un état où elle ne compile plus.

Une tentative peut échouer à dériver le 33e champ. Elle ne peut jamais casser, supprimer, désynchroniser ou rendre non compilable le socle TDD déjà acquis.

Après toute modification Lean, les conditions suivantes sont simultanément obligatoires :

```text
GLOBAL_BUILD = green
SORRY = 0
ADMIT = 0
NEW_AXIOMS = NONE
EXISTING_RH_TERMINAL_CHAIN_COMPILES = true
ORIENTED_FIDELITY_TERMINAL_SOCKET_COMPILES = true
TDD_32_NONTERMINAL_SURFACES_COMPILE = true
```

Si une proposition nouvelle ne ferme pas le verrou, l'état acceptable est donc :

```text
NEW_PRODUCER = NONE
ORIENTED_FIDELITY_DERIVED = false
RIEMANN_HYPOTHESIS_PROVED = false
GLOBAL_BUILD = green
EXISTING_RH_TERMINAL_CHAIN_COMPILES = true
```

et jamais un état où la formalisation terminale est cassée.

## 2. Invariant de fermeture TDD

Toute solution candidate au 33e champ doit être intégrée dans la chaîne Lean complète et compiler jusqu'à `RiemannHypothesis`.

Une preuve locale, un lemme isolé, un résultat numérique, une équivalence textuelle ou un objet qui ne se compose pas dans la chaîne terminale ne constitue pas une solution TDD.

Une solution n'est acceptée comme fermeture que si la composition complète existe en Lean :

```text
NEW_NONTERMINAL_PRODUCER
-> orientedFidelitySurface
-> GrammarTowerZeroFidelityObject
-> RiemannHypothesis
```

avec chaque flèche matérialisée par un théorème Lean exact et sans hypothèse terminale déguisée.

## 3. Invariant de cohérence sémantique ↔ mathématique ↔ Lean

La compilation Lean est nécessaire mais non suffisante.

Toute solution, tout nouveau théorème et toute modification structurelle doivent rester alignés avec la matrice globale canonique de :

```text
docs/RH_STRATEGIE_MATHEMATIQUE.md — section 3
```

Pour être acceptée, une modification doit satisfaire simultanément :

```text
LEAN_TYPE_CORRECT = true
LEAN_GLOBAL_BUILD_GREEN = true
SEMANTIC_STEP_REPRESENTED = true
MATHEMATICAL_STATEMENT_MATCHES_SEMANTICS = true
LEAN_THEOREM_MATCHES_MATHEMATICAL_STATEMENT = true
NO_TERMINAL_ASSUMPTION_SMUGGLED = true
GLOBAL_TRACEABILITY_MATRIX_UPDATED = true
```

Si un théorème compile mais ne représente pas l'étape sémantique annoncée, il est rejeté comme solution.

Si une étape sémantique est correcte verbalement mais n'est pas exprimée par le type Lean, elle est rejetée comme solution.

Si une construction mathématique ferme uniquement parce qu'un paramètre, une normalisation, une continuation libre ou une propriété équivalente à RH a été injecté, elle est rejetée comme solution même si Lean compile.

## 4. Triple porte d'acceptation

Aucune modification ne peut être déclarée valide avant d'avoir franchi les trois portes :

```text
GATE_1_LEAN_NON_REGRESSION
  global build vert + chaîne terminale existante intacte

GATE_2_SEMANTIC_MATHEMATICAL_COHERENCE
  correspondance exacte avec la matrice sémantique -> mathématique -> Lean

GATE_3_NONCIRCULAR_TERMINAL_COMPOSITION
  si fermeture revendiquée, composition Lean complète jusqu'à RH sans prémisse terminale
```

L'échec d'une seule porte signifie que la solution est refusée.

## 5. Règle de travail pour toutes les expériences

Les expériences peuvent ajouter des modules temporaires ou explorer des candidats, mais l'état livré sur `main` doit toujours respecter les invariants ci-dessus.

Toute expérimentation qui casse le build doit être corrigée ou retirée avant livraison. Aucun commit final de tour ne doit laisser `main` dans un état inférieur au dernier état TDD compilant.

Le TDD est append-only au sens de la démonstration : les acquis compilés peuvent être généralisés, renforcés ou mieux reliés, mais jamais remplacés par une chaîne plus faible ou non compilable.

## 6. Sortie obligatoire de tout tour

Tout rapport de tour doit désormais contenir explicitement :

```text
TDD_NON_REGRESSION = true|false
GLOBAL_BUILD = green|red
EXISTING_RH_TERMINAL_CHAIN_COMPILES = true|false
TDD_32_NONTERMINAL_SURFACES_COMPILE = true|false
SEMANTIC_MATH_COHERENCE_MATRIX_CHECKED = true|false
GLOBAL_TRACEABILITY_MATRIX_UPDATED = true|false
ORIENTED_FIDELITY_DERIVED = true|false
RIEMANN_HYPOTHESIS_PROVED = true|false
```

Un tour ne peut être accepté avec `TDD_NON_REGRESSION = false`, `GLOBAL_BUILD = red` ou `EXISTING_RH_TERMINAL_CHAIN_COMPILES = false`.
