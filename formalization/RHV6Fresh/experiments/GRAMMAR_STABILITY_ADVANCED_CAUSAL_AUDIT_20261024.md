# Audit causal avancé — preuves, portée et tâches préparées pour Luna

24 octobre 2026. Base vérifiée : `main`, `11d72ca8`, synchronisée par `git pull --ff-only origin main`. Livraison additive de direction mathématique. Les démonstrations nouvelles sont sur papier ; leur formalisation est confiée à Luna. Aucun processus Luna n'est lancé par cette publication.

## 1. Ce que « cause » signifie dans cette livraison

Une cause doit être une prémisse indépendante accompagnée d'une preuve qui rend une propriété nécessaire. Distinguer : cause arithmétique d'une stabilité sectorielle ; transport analytique de cette stabilité ; cause d'une restriction des zéros. Ne pas compter trois fois la même chaîne comme trois découvertes indépendantes. Le sens causal est une implication mathématique, pas une évolution temporelle dans laquelle chaque premier créerait son zéro.

Le registre ci-dessous couvre les progrès mobilisés dans cette livraison. Il ne constitue pas l'inventaire de toutes les déclarations du projet. L'audit exhaustif demandé reste un travail pour Luna : aucune déclaration non lue ou non recompilée ne doit être certifiée par ce document.

## 2. Registre causal des progrès

| ID | Source indépendante et mécanisme démontré | Propriété nécessaire / liberté éliminée | Liberté restante et conséquence ON | Preuve / statut |
|---|---|---|---|---|
| C0 | Primalité >3 exclut les diviseurs 2 et 3 ; classification des unités modulo 6 | Deux états ; aucune cinquième arête de couple d'états | Magnitudes, poids, densité ; aucun β exclu | Acquis grammaticals à réutiliser, pas recompilés tous individuellement ici |
| C1 | L'arrivée d'une arête est le départ de la suivante | Télescopage des orientations sur tout intervalle d'indices ; pas de dérive orientée | Les séjours peuvent être asymétriques | `TDD_GrammarPotentialStability`, revalidation ciblée |
| C2 | C1 + variation contrôlée des poids | G4 borne la différence croisée par un maximum | Le maximum croît avec X ; C et P non bornés par G4 | TDD G4 vérifié ; instanciation arithmétique à formaliser |
| C3 | C1 + décroissance/variation du poids complexe + pₙ→∞ | T1 : H holomorphe sur Re z>0 ; singularités de H exclues | Pas de zéro de ζ exclu par ce seul canal | Preuve avec queue uniforme dans le document analytique ; non Lean |
| C4 | Support des puissances k≥2 + sommation géométrique | T2 : Q holomorphe sur Re z>1/2 ; aucun pôle OFF ne peut venir de Q | Singularités du canal commun | Preuve normale locale dans le document analytique ; non Lean |
| C5 | Consécutivité et unicité du plus petit facteur | Partition exacte des candidats éliminés ; impossible de franchir un premier oublié ou doubler un composite | Aucun budget de déficit fourni | D1/Y1 sur papier |
| C6 | C5 + poids logarithmique + convergence absolue | C_D=U−B avec B donné par les produits de petits facteurs ; poids communs non arbitraires | Compensation du défaut centré à contrôler | Y1–Y3 ; queue absolue limitée à Re z>1 |
| C7 | Noyau triangulaire affine en la position | Le transport d'une excursion exige masse ET moment | Une compensation de masse laisse le moment libre | X1–X2 ; preuve et contre-modèle sur papier |
| C8 | Reconstruction complète + sommabilité + unicité spectrale | À point fixé, pas de coefficient complexe arbitraire ; pas de point actif non-zéro | Localisation radiale non sélectionnée par cette unicité | TDD_AstraPrimeWeights, revalidation ciblée |
| C9 | Orthogonalité moyenne de fréquences distinctes + borne du signal fini | Une croissance radiale positive active est impossible dans cette somme finie bornée | Borne arithmétique et complément infini non fournis | Z1 sur papier, outil conditionnel |
| C10 | Borne indépendante du reste SI prouvée + Mellin + résidu non nul | Exclusion des zéros à droite du seuil ; miroir exclut la gauche correspondante | La borne est précisément ouverte | Z3, outil de transport, pas cause arithmétique acquise |

**Bilan :** C3 et C4 donnent deux mécanismes analytiques distincts et prouvés sur papier. C5–C7 préparent un couplage arithmétique effectif mais sans gain d'exposant. Cette livraison n'ajoute aucune exclusion radiale de zéro authentique et ne décharge aucune prémisse terminale.

## 3. Sources Lean effectivement confrontées

`PrimeTransitionDecomposition.transitionSum` somme sur les premiers sources p<N, p>3 ; le successeur n'est pas tronqué. `primePart_four_transitions` ajoute le bord 2,3. `primeMass_split` ajoute les puissances.

`remainder_growth_of_blocks {θ C}` demande exactement une borne pour **tous** N≥2 sur `|primeMass N−N²/2|≤C N^(1+θ)` et conclut une borne réelle sur `smoothedRemainder` d'exposant `max θ 0`. Le théorème transporte hBlock ; il ne démontre pas hBlock.

`SpectralRepresentation` exige points injectifs, parties réelles ≤1, points différents de 0 et −1, finitude locale, sommabilité de `weight/(point*(point+1))`, et représentation exacte pour chaque x>1. L'unicité s'applique dans cette classe précise, pas à toute somme formelle.

Le texte de `authentic_engaged_cascade_forbids_insertion` a été relu : les faits de gel, contacts, reconstruction et miroir restent compatibles dans le contexte affiché ; le but final est False. Affirmer qu'un gel « ne peut arriver » sans nouvelle inégalité ne le ferme pas.

Les documents de grammaire, de consécutivité, E359, G4, canaux, plan global et extraits des matrices ont guidé cette livraison. Les références historiques complètes E102–E363 et tous leurs imports n'ont pas été réaudités ici. La tâche exhaustive est explicitement conservée pour Luna, sans transformer les rapports historiques en preuves nouvelles.

## 4. Audit limité des chiffres Gemini transmis en texte

Les deux pièces originales n'ont pas été retrouvées par recherche de noms dans le dépôt. Leur transfert reste nécessaire pour auditer les légendes, définitions et dénominateurs ; aucun audit visuel n'est revendiqué.

Les égalités 4^12=16 777 216 et 2^13=8 192 sont correctes pour les suites libres et chemins abstraits respectivement. Les catégories 3 586+3 586+158+862 totalisent bien 8 192 ; cela ne prouve pas leur exclusivité ni leur définition. Il faut obtenir le prédicat de chaque catégorie.

Un segment de 5 000 écarts consécutifs possède exactement 5 001 premiers d'extrémité distincts. Le nombre 9 590 doit désigner un autre corpus ou seuil ; il ne peut désigner ces mêmes extrémités.

Si 1 490 transitions de chaque orientation appartiennent aux mêmes 5 000 arêtes, les maintiens totalisent 2 020, soit 40,4 %. Des pourcentages 41,8 % et 44,5 % ne peuvent alors être les deux parts de maintien rapportées chacune à ces 5 000 arêtes. D'autres dénominateurs restent possibles et doivent être documentés.

Les ratios 1,0511 ; 0,9842 ; 0,8915 ; 0,8066 ; 0,9420 ; 0,8755 restent des valeurs sans provenance vérifiée dans cette livraison. Aucune convergence ou attraction vers un archétype ne s'en déduit.

La distinction huit chemins/sept couples de classes est déjà résolue dans l'audit E359 ; aucune nouvelle interdiction ne doit être inventée.

## 5. Schéma des implications, sans transformer les flèches ouvertes en preuves

```mermaid
flowchart TD
  A[Premiers consécutifs authentiques] --> B[Deux états et quatre transitions composables]
  B --> C[Primitives orientées bornées]
  C --> D[G4 : poids unimodaux]
  C --> H[T1 : canal orienté holomorphe]
  A --> F[Partition unique par plus petit facteur]
  F --> G[Commun = candidats moins composites]
  A --> X[Excursions : masses et moments]
  G -. estimation signée ouverte .-> E[Borne du défaut commun centré]
  X -. budget ouvert .-> E
  P[Support des puissances k ≥ 2] --> Q[T2 : correction holomorphe]
  E --> M[Transport Mellin et pôles exclus]
  Q --> M
  M --> ON[Symétrie puis ON pour tous les zéros]
```

Le nœud E est un objectif non prouvé. Les flèches depuis E décrivent un transport conditionnel ; elles ne donnent aucun raccourci de H vers ON.
