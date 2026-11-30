# Audit de `CLAUDE.md` et intégration de l’exposant critique

Date de l’audit : 2026-10-22. Commit TDD examiné :
`1818ed4a639aff31018f2c08dc7a9eab95ddbb34`. Branche de travail :
`codex/tdd-critical-remainder-audit`.

## Règle d’autorité appliquée

Les signatures, corps Lean, hypothèses et résultats de compilation locaux priment
sur `CLAUDE.md`, les journaux d’expériences et les mentions historiques `BUILD=PASS`.
Les nombres numériques et les documents stratégiques sont conservés comme contexte,
pas comme preuves.

## Contradictions documentaires constatées

* `CLAUDE.md` affirme une chaîne terminale sans hypothèse non déchargée, mais le
  build actuel échoue dans `Terminal/DemonstrationChain.lean:854` sur
  `authentic_engaged_cascade_forbids_insertion`, dont le corps laisse un but `False`
  non résolu.
* Le même fichier imprime pour `riemannHypothesis_terminal` et
  `mirror_domination_premise_iff_riemannHypothesis` une dépendance à `sorryAx`.
  Ces résultats ne peuvent donc pas être utilisés comme preuves sans réserve.
* La prémisse de domination miroir est explicitement documentée comme équivalente à
  RH par `mirror_domination_premise_iff_riemannHypothesis`; elle n’est pas une borne
  arithmétique indépendante.
* `PNoRegimeChange`, `PHeightProgression`, `PVerticalEnergyPush`, `PGrammarByHeight`
  et `PNoNullPassage` restent des objets à auditer au cas par cas. Leur nom ou leur
  compilation passée ne permet pas d’en déduire une prémisse indépendante.

## État vérifié des TDD

| TDD | Énoncé | Statut actuel |
|---|---|---|
| 1 | `remainderExponent ≤ 1/2 → RH` | compile, conditionnel |
| 2 | `O(√x) → RH` | compile, conditionnel |
| 3 | famille `O(x^(1/2+ε)) → RH` | compile, conditionnel |
| 4 | borne critique + paire miroir → `β = 1/2` | compile, conditionnel |
| 5 | `remainderExponent ≤ 1/2 ↔ RH` | compile ; équivalence, pas preuve indépendante |
| 6 | borne globale → borne individuelle miroir | compile dans `TDD_CriticalRemainderIntegration.lean` |
| 7 | paire OFF → `remainderExponent > 1/2` | compile, sous le théorème anti-compensation |
| 8 | borne critique → exclusion OFF | compile, conditionnel |
| 9 | `O(√x)` → transport radial plat | compile, conditionnel |
| 10 | chaîne terminale sous borne critique | compile comme implication explicite |
| 11 | borne critique équivalente à RH | compile ; reformulation exacte |
| 12 | candidate arithmétique `O(√x)` → RH | compile comme conséquence, candidate non démontrée |

Les TDD 1–5 sont dans `experiments/TDD_CriticalRemainderExponent.lean` et les
TDD 6–12 dans `experiments/TDD_CriticalRemainderIntegration.lean`. Le module
réutilisable est `Terminal/CriticalRemainderIntegration.lean`.

## Chaîne mathématique vérifiée

La chaîne actuelle est : `Λ` et Chebyshev →
`smoothedRemainder_linear_growth` → `remainderExponent ∈ [1/2,1]` →
`mirror_pair_exponent_le_remainderExponent` → borne critique ouverte → RH.

La seule borne arithmétique nouvelle effectivement démontrée ici est l’extrémité
linéaire `‖R(x)‖ ≤ C x`. Aucune preuve indépendante de
`remainderExponent ≤ 1/2` n’a été trouvée. Les modules OFF établissent des
certificats d’amplification et des contradictions sous domination au témoin, mais
ne fournissent pas cette domination collectivement.

## Non-circularité

La chaîne critique n’importe pas `DemonstrationChain` et ses prémisses historiques.
Elle utilise seulement les théorèmes de `RemainderExponent` et `ClosureRoutes`.
Les résultats `#print axioms` des nouveaux modules sont limités à
`propext`, `Classical.choice` et `Quot.sound`. Le build global reste bloqué par
le but non résolu de `DemonstrationChain`, qui est laissé intact plutôt que masqué.

## Résultat de fermeture

Issue B : fermeture conditionnelle. Le dernier verrou indépendant est précisément
la démonstration arithmétique globale `remainderExponent ≤ 1/2` (ou une propriété
strictement plus forte qui l’implique). Les expériences ne sont pas promues en
preuves et aucune prémisse RH déguisée n’est ajoutée.
