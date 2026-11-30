# Prompt Opus / Sonnet / Codex — Tour 10DF

Travaille sur `csim-cognitive-labs/neuro-symbolic-consensus`, branche `main` uniquement. Commence par `git pull --ff-only`, enregistre `STARTING_MAIN_SHA`, et lis intégralement :

- `docs/RH_TARGET_LOCK.md`
- `docs/RH_STRATEGIE_SEMANTIQUE.md`
- `docs/RH_STRATEGIE_MATHEMATIQUE.md`
- `docs/RH_Hypotheses.md`
- `formalization/rh_gap_criterion/RhGapCriterion/Round26DSIntrinsicTransportHolonomy.lean`
- `formalization/rh_gap_criterion/RhGapCriterion/Round26EATrueZeroGrammarHolonomyTarget.lean`
- `research/tour10df_true_zero_grammar_holonomy_audit_20260815/SEARCH_MEMBER.md`

## Mission unique

La cible est VERROUILLÉE :

```text
TRUE_ZERO_PRIME_POWER_INTERVAL_REALIZATION
```

Le seul membre à rechercher dans **tout l'historique du projet** est :

```text
TRUE_ZERO_TO_PRIME_HOLONOMY_REALIZATION
```

Il faut retrouver, réutiliser ou compléter la chaîne qui part de `riemannZeta ρ = 0`, construit un transport intrinsèque du vrai zéro sur le support arithmétique commun (intervalle / puissances premières `p^m`), puis prouve qu'il réalise l'holonomie finie de la grammaire première **à une phase unitaire près**. La bornitude doit ensuite être dérivée du côté premier et la soudure à la tour doit rester de module seulement.

AUCUNE autre cible n'est autorisée.

## Audit historique obligatoire AVANT tout nouveau Lean

Recherche dans tous les commits, branches, refs, archives, `formalization/`, `research/`, `docs/` et anciens fichiers supprimés. Utilise au minimum :

```bash
git status --short
git rev-parse HEAD
git branch -a
git log --all --oneline --decorate -- formalization/rh_gap_criterion/RhGapCriterion research docs
git log --all -S'IntrinsicZeroTransport' -- formalization/rh_gap_criterion/RhGapCriterion research docs
git log --all -S'RealizesTowerTransport' -- formalization/rh_gap_criterion/RhGapCriterion research docs
git log --all -S'twistedTowerCharacter' -- formalization/rh_gap_criterion/RhGapCriterion research docs
git log --all -G'(holonomy|Holonomy|towerCharacter|twistedTowerCharacter|chi3|chi_3|sigma|prime.?power|argument.?lift|integer.?lift)' -- formalization/rh_gap_criterion/RhGapCriterion research docs
bash research/tour10df_true_zero_grammar_holonomy_audit_20260815/audit_history.sh
```

Inspecte en priorité les Tours / objets historiquement reliés : `Round26DF`, `Round26DN`, `Round26DR`, `Round26DS`, les transitions `tau11/tau55`, les partial isometries, `sigma`, `chi_3`, `cross`, l'explicit formula, `logDeriv`, `zetaZeroMultiplicity`, l'argument/integer lift, `sourcePrime*`, les puissances premières et les RIG qui interdisent le rang-à-rang.

L'audit ne doit pas seulement faire un `grep` du HEAD : il doit inspecter les versions supprimées et les branches historiques.

## Gates absolus

REFUSER toute preuve qui :

- suppose `ρ.re = 1/2` ou `d = 0` ;
- suppose `‖twistedTowerCharacter n ρ‖ = 1` ;
- suppose `TowerTransportBounded` pour l'objet zéro ;
- utilise `PrimeChannelRegularityBudget`, Chebyshev ou une condition déjà terminale comme substitution de la cible ;
- impose l'égalité complexe exacte entre holonomie première et transport zéro ;
- synchronise `p_n` avec `γ_n` par rang ;
- conclut qu'une route est impossible seulement parce qu'elle est équivalente à RH ;
- remplace la cible parce qu'un sous-test numérique échoue.

## Ce que tu dois identifier dans l'historique

1. Le **véritable objet Lean** représentant l'holonomie grammaticale première finie sur l'intervalle / support canonique.
2. Le théorème existant qui en donne la bornitude / norme finie depuis la grammaire.
3. Le meilleur porteur vrai-zéro déjà existant : contribution explicite, argument/integer lift, transport, ligne de table, ou objet équivalent.
4. Le théorème qui place ce porteur sur le **même intervalle arithmétique / support `p^m`** — jamais par rang.
5. Le quotient de phase unitaire ou l'égalité de modules déjà disponible.
6. La première flèche réellement absente, s'il en manque une.

## Implémentation Lean

Compile d'abord le module EA tel quel :

```bash
cd formalization/rh_gap_criterion
lake build RhGapCriterion.Round26EATrueZeroGrammarHolonomyTarget
```

S'il échoue, corrige uniquement les erreurs de type/syntaxe en conservant strictement la sémantique du verrou.

Après l'audit, spécialise `PrimeGrammarHolonomyAsset` avec **l'objet historique concret** et prouve autant que possible `TrueZeroPrimePowerIntervalRealization` depuis les théorèmes retrouvés. Ne crée pas un nouvel actif abstrait pour contourner l'audit.

Si la chaîne se ferme, branche-la sur :

```lean
RhGap.trueZeroPrimePowerIntervalRealization_forces_rh
```

Si elle ne se ferme pas, n'ajoute pas une nouvelle hypothèse terminale : encode au maximum **un seul théorème ouvert**, correspondant à la première flèche absente.

## Compilation et certification obligatoires

```bash
cd formalization/rh_gap_criterion
lake build RhGapCriterion.Round26EATrueZeroGrammarHolonomyTarget
lake build
cd ../..
pytest -q
```

Aucun `sorry`, `admit`, nouvel axiome ou déclaration opaque de la cible n'est autorisé.

## Rapport final obligatoire

Donne les SHA de départ/fin, les chemins et numéros de lignes exacts de chaque actif retrouvé, et les dépendances de la preuve. Termine par exactement ces champs :

```text
CANONICAL_TARGET_ID = TRUE_ZERO_PRIME_POWER_INTERVAL_REALIZATION
CANONICAL_PRIME_HOLONOMY_OBJECT_IDENTIFIED = true|false
PRIME_GRAMMAR_BOUND_PROVENANCE_IDENTIFIED = true|false
TRUE_ZERO_CARRIER_IDENTIFIED = true|false
PRIME_POWER_SYNCHRONIZATION_IDENTIFIED = true|false
UNIT_PHASE_QUOTIENT_IDENTIFIED = true|false
FIRST_MISSING_ARROW = <theorem name or NONE>
BRIDGE_PROVED = true|false
EA_BUILD = success|failure
FULL_BUILD = success|failure
PYTEST = <result>
RIEMANN_HYPOTHESIS_PROVED = true|false
```

Si `BRIDGE_PROVED = false`, `FIRST_MISSING_ARROW` doit contenir **un seul** énoncé précis. Aucune nouvelle cible, aucune liste de pistes.
