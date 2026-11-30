# RH — TDD E57 — FIDÉLITÉ DE L'OCCURRENCE DE TRANSITION

Date : 2026-09-01

Autorité : TDD d'implémentation du maître `RH_MAITRE_MATHEMATIQUE_E57_TRANSITIONS_TRIPLES.md`.

## 1. Règle

Le TDD ne doit pas inventer de nouvelle mathématique. Il doit généraliser la loi observée E55/E56 au niveau des occurrences de transition.

## 2. Objet cible

Une occurrence canonique est

`Theta_n = (n, transformOf(p n % 6, p (n+1) % 6))`.

Pour trois vrais zéros consécutifs, les deux passages doivent produire deux occurrences successives et uniques.

## 3. Tests à compiler d'abord

Le module Lean doit compiler les faits indépendants suivants :

1. occurrence reconstruite par le canal zéro/von-Mangoldt = occurrence canonique ;
2. deux occurrences adjacentes sont distinctes par leur indice ;
3. les deux gaps premiers canoniques associés sont strictement positifs ;
4. les deux largeurs logarithmiques premières sont strictement positives ;
5. les deux lois de span de Tour sur les deux arêtes successives ;
6. nullité de la différence de span iff égalité des hauteurs, séparément sur les deux passages ;
7. impossibilité pour un objet unique d'être égal simultanément aux deux occurrences adjacentes.

## 4. Théorème de généralisation à obtenir

Le nom recommandé est :

`SamePassageTransitionOccurrenceFidelity_proved`.

Son contenu mathématique doit être : un passage réel GZ, identifié depuis ses deux extrémités et leurs vrais transports/contacts, possède une unique occurrence de transition transformée ; cette occurrence est celle verrouillée dans EncZ/M par von Mangoldt.

Le théorème ne peut pas prendre comme hypothèse :

- RH ;
- `beta=1/2` ;
- tous les gaps zéro positifs ;
- injectivité globale des hauteurs ;
- `SamePassageGrammaticalRelationIsPreserved` ;
- `FiberedMZEqM` si celui-ci est déjà RH-équivalent ;
- une égalité de rang zéro/prime ;
- un sélecteur `height -> prime` ;
- la conclusion de fidélité stockée dans une structure.

## 5. Route de preuve imposée

```text
3 vrais zéros consécutifs
-> 2 passages GZ réels
-> loi k membres / k-1 transitions
-> 3 transports individuels
-> 2 intersections d'arêtes
-> occurrence transitionnelle de chaque intersection
-> encodeur zéro -> EncZ
-> vonMangoldt position lock
-> vonMangoldt transition lock
-> vonMangoldt transitionOrder lock
-> unicité de l'occurrence du même passage
```

## 6. Test OFF après seulement

Une fois la fidélité prouvée :

```text
OFF
-> quartet complet
-> triple supérieur (0,d)
-> triple inférieur (d,0)
-> E56-type double localisation du passage nul
-> deux occurrences adjacentes pour le même passage
-> contradiction avec l'unicité d'occurrence
-> beta=1/2
-> RH
```

La généralisation de la double localisation E56 doit elle aussi être dérivée des vrais contacts/Tour du miroir, pas d'un hard-code des 70 contrôles.

## 7. Critères TDD

```text
SORRY=0
ADMIT=0
NEW_AXIOMS=0
RAW_ZERO_GAP_EQ_PRIME_GAP=0
HEIGHT_TO_PRIME_SELECTOR=0
ZERO_PRIME_RANK_IDENTIFICATION=0
TRANSITION_OCCURRENCE_HAS_INDEX=true
VON_MANGOLDT_TRANSITION_LOCK_USED=true
VON_MANGOLDT_TRANSITION_ORDER_LOCK_USED=true
FULL_QUARTET_USED_IN_OFF_TERMINAL=true
THREE_ZERO_METHOD_USED=true
```
