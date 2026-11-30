# Audit quartet-aware de `anthropics/zeta-23-lean`

Date: 2026-08-25

## Objectif

Auditer le dépôt externe uniquement pour identifier des contraintes structurelles ou des no-go susceptibles de réduire le verrou quartet × grammaire × assemblage du programme courant.

La méthode de preuve du dépôt externe n'est pas adoptée.

## Sources inspectées

```text
README.md
AUDIT.md
Zeta23/Statement.lean
Zeta23/ZetaReflect.lean
Zeta23/ZeroSide.lean
Zeta23/ZeroSide/Final.lean
Zeta23/ZeroSide/Mult.lean
Zeta23/ZeroSide/RankTraceMult.lean
Zeta23/ZeroSide/TightMult.lean
Zeta23/PairCeiling/Stability.lean
```

Deux transcripts fournis par l'utilisateur ont été utilisés pour retrouver la provenance et les intuitions, jamais comme source certifiée d'un theorem absent du Lean.

## 1. Fiabilité formelle du dépôt

`AUDIT.md` annonce : build complet, aucun `sorry` sous `Zeta23/`, aucun nouvel axiome, et audit des theorems principaux avec seulement `propext`, `Classical.choice`, `Quot.sound`.

Le dépôt contient aussi une infrastructure comparator/kernel/nanoda pour ses statements publics.

Verdict : les statements Lean inspectés peuvent être traités comme contraintes externes formelles, après traduction vers nos objets.

## 2. Quartet versus paire

Le dépôt externe définit ses fenêtres de zéros avec ordonnée positive.

Son objet `PairReps` représente donc les deux membres de même hauteur positive : un représentant et son réfléchi-conjugué.

C'est une projection naturelle d'un quartet global, pas l'identité globale d'un zéro hors ligne.

Notre dépôt est plus riche sur ce point : `ZetaConjugationOrbit.lean` possède déjà l'orbite complète de quatre membres, leur zerohood et l'égalité de leurs multiplicités.

Conclusion : la correction quartet-first est nécessaire ; l'objet externe confirme qu'une paire est un objet de fenêtre positive.

## 3. Contrainte de multiplicité

`Zeta23/ZetaReflect.lean` prouve que la multiplicité analytique est conservée sous la réflexion fonctionnelle.

Notre dépôt prouve déjà conservation sous conjugaison et réflexion, donc égalité des quatre multiplicités.

Verdict : confirmation indépendante, aucune nouvelle hypothèse.

## 4. Bloc hors ligne de faible dimension

`Zeta23/ZeroSide.lean` représente le demi-quartet hors ligne au moyen d'un vecteur d'évaluation complexe et de son conjugué.

Le theorem `pair_term` décompose exactement la somme des deux contributions en différence de deux parties positives construites à partir des parties réelle et imaginaire du vecteur.

Leur agrégation `rePart - imPart` possède :

```text
rank(rePart) <= number of off-line positive-height pairs
positiveIndex(Q) <= number of off-line positive-height pairs
```

Interprétation transférable : un demi-quartet possède un budget intrinsèque de faible dimension dans un espace d'évaluation commun.

Attention : de nombreuses coordonnées non nulles sur de nombreuses colonnes ne violent pas ce budget. Il faut une vraie indépendance linéaire.

## 5. No-go rank-trace

`Zeta23/ZeroSide/TightMult.lean` prouve que leur inequality multiplicity-aware est tight sur des configurations comprenant simultanément :

```text
simple on-line atoms
multiple on-line atoms
tight off-line pair blocks
```

À la valeur centrale utilisée dans leur certificat, les zéros doubles sur la ligne et les blocs hors ligne serrés sont simultanément extrémaux.

Conclusion : les quantités agrégées consommées par ce certificat ne peuvent pas, à elles seules, fournir une exclusion individuelle de tout bloc hors ligne.

Pour notre recherche, ceci barre comme loi terminale isolée :

```text
total trace
Frobenius/second aggregate moment
global rank
positive index alone
multiplicity counts without labels
```

## 6. Correction majeure de notre ancien `REST`

Notre propre `Round26AXPsiConjugationRigidity.lean` prouve déjà que le demi-quartet de même hauteur n'est pas fermé par conjugaison hors ligne.

Notre `ZetaConjugationOrbit.lean` prouve que le quartet complet est fermé sous les deux symétries.

Donc une décomposition terminale doit être :

```text
upper half-quartet
+ lower conjugate half-quartet
+ external rest
```

et non un demi-quartet plus un reste non typé.

Ceci est indépendant du dépôt externe, mais l'audit externe a rendu cette omission structurelle évidente.

## 7. Candidate nouvelle A — quartet-internal conjugation split

Construire une décomposition exacte de la formule explicite en quartet complet plus vrai reste extérieur.

Questions :

```text
is lower half exactly the conjugate transform of upper half?
is external rest separately conjugation-closed?
which old compensation no-gos disappear after this typing?
```

Statut : priorité 1.

## 8. Candidate nouvelle B — grammar independence versus block budget

Nous possédons des séparations arithmétiques à plusieurs étages et une queue cofinie de défauts sur les arêtes premières.

Le bloc externe suggère de tester non pas le nombre de défauts, mais leur indépendance.

Question : peut-on trouver des événements sur des rôles grammaticaux distincts qui produisent plus de directions indépendantes que le budget intrinsèque du même demi-quartet ?

Contrôles nécessaires :

```text
same transition repeated
opposite transition types
return versus non-return
different pattern families
shared pivot incidence
column permutations
```

Kill test : si le rang observé ne dépasse pas le budget ou si l'indépendance vient seulement du choix de coordonnées, route rejetée.

Statut : candidat, non prouvé.

## 9. Candidate nouvelle C — full-quartet two-height assembly

Le quartet possède deux fibres de hauteur conjuguées. Notre programme étudie déjà l'ordre, les fenêtres, les patterns, les transports et les arêtes premières.

Question : l'assemblage simultané des deux fibres impose-t-il une compatibilité plus forte que l'analyse d'un seul demi-quartet, sans devenir target-strength ?

Tester :

```text
upper rectangle row x columns
lower conjugate rectangle row x columns
joint quartet rectangle
entry/exit and return
multiplicity preservation
conjugate source/target incidence
```

Statut : candidat prioritaire après construction du wrapper quartet.

## 10. Ce que l'audit n'apporte pas

Le dépôt externe ne fournit pas une loi locale disant que deux lignes miroir doivent être égales sur chaque arête première.

Il ne fournit pas une contradiction individuelle avec notre séparation E44.

Son bloc de rang faible ne transforme pas automatiquement plusieurs colonnes non nulles en contradiction.

Ses résultats de proportion sur les zéros ne sont pas une preuve de RH et ne réduisent pas directement notre verrou à zéro.

## 11. Réduction actuelle du verrou

Avant audit :

```text
find some prime/grammar law forbidding an OFF same-height pair separation
```

Après audit :

```text
1. restore complete quartet identity
2. internalize conjugation compensation inside quartet
3. keep aggregate low-order no-go active
4. test whether grammar gives genuine independent directions in a fixed half-quartet block
5. otherwise exploit joint two-height quartet assembly
6. derive B only from incidence/return/pattern/provenance/multiplicity structure
```

C'est une réduction réelle de l'espace de recherche : la voie collective low-order est barrée et deux candidats quartet-aware sont maintenant précisément typés.
