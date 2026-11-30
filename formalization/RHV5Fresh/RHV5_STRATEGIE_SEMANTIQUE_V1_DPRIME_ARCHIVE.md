# RHV5Fresh — STRATÉGIE SÉMANTIQUE MAÎTRE

## Autorité et correction active — 17 septembre 2026

Ce document gouverne le maître mathématique, puis le maître Lean, puis le code RHV5Fresh. La correction présente remplace la tentative récente de faire de `π/T` une borne minimale du déplacement entre deux membres/Tours différents. `π/T` reste un théorème de largeur **interne à une Tour** ; il n'est plus utilisé comme minimum inter-membres.

La démonstration active repose sur les deux grammaires déjà connectées dans le noyau Astra : grammaire des vrais zéros et grammaire première authentique. La cible arithmétique est l'événement premier authentique (`AuthenticPrime` / événement de la grammaire première), et l'avancement est `NextEvent`.

## 1. Vrai zéro, Tour et projection

Le point de départ est toujours un vrai zéro non trivial de zêta, jamais un point synthétique. Son état zêta détermine sa Tour propre. Les contacts `C-` et `C+` sont des positions algébriques produites par la Tour ; ils ne sont pas des nombres premiers et ne doivent jamais être utilisés comme s'ils l'étaient.

La Tour et ses contacts assurent la projection du membre sur l'axe algébrique. La lecture arithmétique de cette projection est ensuite effectuée par la grammaire première authentique déjà construite. On conserve donc la chaîne causale :

> vrai zéro → Tour propre → contacts / projection algébrique → occurrence première authentique.

C3 peut rester comme objet d'identification/provenance lorsqu'il appartient à cette chaîne compilée. Il ne doit plus être transformé en mesure de déplacement inter-Tours, et aucun écart logarithmique entre C3 de deux membres ne doit être comparé à `π/T`.

## 2. Deux grammaires connectées

La grammaire zéro et la grammaire première sont distinctes mais connectées par la projection authentique et la conservation `M^Z = M`. Cette égalité/conservation doit être comprise avec sa provenance membre-sensible : l'événement premier obtenu n'est pas attribué arbitrairement au zéro.

Le prochain membre authentique de la grammaire zéro doit satisfaire le contrat compilé de progression vers l'événement premier suivant. Le concept terminal est donc `NextEvent`, et non une adresse artificielle de Tour.

Aucune nouvelle correspondance `memberGrammarRank ↔ adresse k de Tour` ne doit être créée. L'audit a établi que `memberGrammarRank`/`nZeroSourceIndex` est un ordinal de la grammaire et ne transporte pas par lui-même une adresse géométrique de Tour.

## 3. Rigidité pré-OFF

Le contrat pré-OFF à exploiter est :

> passage authentique + grammaires connectées → `NextEvent` dans la grammaire première authentique.

`NextEvent` signifie passage à l'événement premier suivant tel que défini et déjà prouvé dans le code. Il faut réutiliser ce théorème compilé, sans reconstruire une progression par les contacts, par `π/T`, par une adresse `k`, ou par une nouvelle prémisse.

Si l'événement est délimité par un premier courant `p` et son premier suivant `p_next`, alors les deux valeurs sont des entiers naturels distincts et ordonnés. Leur déplacement algébrique est

> `D_prime = p_next - p`.

Comme `p_next > p`, on a immédiatement

> `D_prime ≥ 1`.

Le seuil `1` vient uniquement de la discrétude de l'axe arithmétique des entiers et de la stricte progression vers un premier distinct. Il ne vient ni de `C-`, ni de `C+`, ni de `π/T`. L'exemple `3 - 2 = 1` montre que `1` est le minimum global possible pour deux nombres premiers distincts ; la preuve Lean doit cependant utiliser l'arithmétique générale (`Nat.succ_le_iff`, soustraction ordonnée, ou théorème déjà existant), pas un exemple numérique.

## 4. Statut de `π/T`

`π/T` demeure la largeur exacte d'une maille interne d'une Tour à hauteur `T`. Ce résultat est conservé comme géométrie de Tour et peut rester dans le code.

Il est désormais **interdit** de conclure :

> événement premier suivant ⇒ déplacement d'au moins `π/T`.

Cette implication a été auditée comme non produite et la tentative de la fabriquer via `memberGrammarRank`, C3 ou un écart logarithmique entre premiers est abandonnée.

Les constructions récentes dont l'unique fonction était `rank advance → Tower address advance → D ≥ π/T` doivent être retirées du chemin terminal. Elles peuvent être supprimées si elles n'ont aucune autre dépendance utile.

## 5. Piège OFF corrigé

La branche OFF doit être raccordée à **la même grandeur terminale** `D_prime` que la branche pré-OFF. Il ne suffit pas d'avoir une quantité géométrique différente inférieure à `1`.

Le contrat exact à vérifier/produire dans le code est donc :

> pour le même passage authentique OFF et le même événement premier transporté par les grammaires, la formule OFF implique `D_prime < 1`.

La contradiction terminale est alors exclusivement :

> pré-OFF / `NextEvent` : `D_prime ≥ 1` ;
>
> OFF, sur le même passage et la même grandeur : `D_prime < 1` ;
>
> contradiction.

Aucune occurrence de `π/T` n'est nécessaire dans cette contradiction.

## 6. Discipline de fidélité

La preuve ne doit jamais :

- confondre contact et premier ;
- définir une place première directement par une adresse de Tour non produite ;
- définir une adresse de Tour par `memberGrammarRank` ;
- comparer un gap logarithmique entre premiers à `π/T` ;
- introduire un nouveau `sorry`, `axiom`, prémisse scientifique ou objet synthétique pour fermer le terminal ;
- déclarer RH démontrée tant qu'un `sorry`, `admit`, `sorryAx`, axiome scientifique supplémentaire, ou raccord non démontré demeure sur le chemin terminal.

## 7. Statut courant

Le travail récent a utilement confirmé la progression grammaticale/`NextEvent`, mais la couche P10 fondée sur `π/T` a introduit une mauvaise grandeur et doit être retirée sélectivement. C3/provenance et les théorèmes de grammaire compilés sont conservés lorsqu'ils servent l'identification de l'événement authentique.

La seule cible scientifique terminale active est maintenant :

> **réutiliser `NextEvent` pour obtenir `D_prime ≥ 1`, puis vérifier que la formule OFF déjà disponible porte réellement sur ce même `D_prime` et donne `D_prime < 1`.**

Si le second raccord n'est pas déjà dans le code, il doit être identifié explicitement comme l'unique obligation restante ; il ne doit pas être remplacé par une autre mesure.
