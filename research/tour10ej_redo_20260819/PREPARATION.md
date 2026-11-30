# Tour 10EJ-REDO — préparation certifiée

```text
DATE = 2026-08-19
STATUS = READY_FOR_RUNTIME_EXECUTION
AUTHORITATIVE_BRANCH = main
WORK_BRANCHES_ALLOWED = false
OLD_10EJ_REPORT_STATUS = INVALIDATED_PROVENANCE
SCIENTIFIC_TDD_STATE = PRESERVED
```

## Provenance réparée

Le commit qui avait effectivement intégré les artefacts scientifiques du premier 10EJ est :

```text
6366d6703e21a62ab2c4bd90c3cdc00d43a1b4dd
```

avec parent direct :

```text
83503294096827a902b78e4b8e4e6a55e1b813ad
```

L'ancien `REPORT.md` qui annonçait `b5afb542...` comme `HEAD_INITIAL` et `HEAD_FINAL` est marqué
`INVALIDATED_PROVENANCE`. Ses résultats ne gouvernent pas le redo.

## Durcissement du protocole

`AGENTS.md` impose maintenant :

```text
main only
worktree clean au départ et à l'arrivée
HEAD = origin/main avant tout travail
HEAD_INITIAL = git rev-parse HEAD réellement mesuré
HEAD_FINAL = commit qui contient effectivement les artefacts revendiqués
merge-base(HEAD_INITIAL, HEAD_FINAL) = HEAD_INITIAL
aucun worktree-only HEAD_FINAL
TDD Lean non-régressif
matrice sémantique -> mathématique -> Lean obligatoire
```

`docs/RH_TOUR_EXECUTION_PROTOCOL.md` reste l'autorité détaillée de synchronisation du VPS.

## Branches historiques

Les trois refs distantes historiques suivantes ont été vérifiées puis neutralisées en les faisant
pointer exactement sur `main` pendant la préparation :

```text
agent/tour-10eh-audit-evidence
assistant/round26-ez-carrier-33-integration
assistant/round26-fc-global-laurent-provenance
```

Le connecteur utilisé pour la préparation ne dispose pas de DELETE de ref. Le prompt de redo
ordonne donc au runtime Git authentifié de les supprimer après avoir vérifié qu'elles sont encore
identiques à `main`. Aucune nouvelle branche ne doit être créée.

## État scientifique conservé

Les documents maîtres actuels restent cohérents avec le Lean intégré :

```text
TDD_FIELD_COUNT = 33
NONTERMINAL_SURFACES_PROVED = 32/32
REAL_CARRIER_TOTAL = 32/33
OPEN_LOCK_COUNT = 1
TERMINAL_LOCK = orientedFidelitySurface
ACTIVE_EXTRA_ASSUMPTION_COUNT = 0
ORIENTED_FIDELITY_DERIVED = false
RIEMANN_HYPOTHESIS_PROVED = false
```

Le redo doit les modifier uniquement si le nouvel audit/code change réellement ce contenu.

## Classes déjà fermées ou non productrices à ne pas rejouer

```text
fixed [5,7,11] tuning objection -> CLOSED by generic Round26FL
Corr continuation through current Abel criterion -> OPEN_EXTERNAL_STRENGTH without sqrt bound
Xi derivative/log-derivative reflection -> GENERIC_CONTROL / no finite-part producer
finite grammar return -> transport return/boundedness -> CLOSED BY 10DK NO-GO
```

## Front prioritaire du redo

Le premier objet vrai-zéro analytique encore crédible à auditer est
`primeGrammarChannelContinuation` :

```text
meromorphic order at a right-half true zero = -1
residue = -zetaZeroMultiplicity rho
residue is already welded to carrier source
```

Le résidu est insuffisant et déjà connu. Le redo doit rechercher le premier datum local canonique
au-delà du résidu (regular/finite part ou équivalent Mathlib), sa loi de réflexion fonctionnelle,
puis un éventuel raccord nonterminal aux normalisations de base du carrier.

Le candidat n'est acceptable comme producteur que s'il est simultanément vrai-zéro-spécifique,
radialement sensible, sans `Corr` libre, sans normalisation choisie, non équivalent à RH/fidélité,
et composable plus près de la surface 33.

## SHA de départ

Ce fichier NE contient volontairement pas le SHA de départ de son propre commit : un fichier ne
peut pas contenir sans auto-référence le SHA du commit qui le crée.

Le SHA autorisé sera le HEAD final de la phase de préparation, communiqué par l'opérateur avec
`CODEX_PROMPT.md`. Au runtime, il doit être comparé à `git rev-parse HEAD`, `origin/main` et
`ls-remote origin/main` avant toute modification.
