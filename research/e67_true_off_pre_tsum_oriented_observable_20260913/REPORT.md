# E67 — vrai OFF uniquement : observable orientée pré-tsum et premier retour

Date : 2026-09-13

## Objet

Poursuivre en parallèle de E65/E66 la cible :

```text
événement premier canonique + provenance vraie zêta
 -> observable analytique spécifique du couple miroir avant tsum globale.
```

Aucun OFF synthétique.

## 1. L'observable pré-tsum existe déjà

`sourceRowDifference` est définie par

```text
zeroPrimeStepContribution(rho,n,k)
- zeroPrimeStepContribution(reflectConjZero(rho),n,k).
```

C'est une valeur complexe orientée et source-sensible, avant toute somme globale.

`RowContributionDefect` n'en conservait que la non-égalité ; `sourceRowDifference` conserve la valeur complexe et l'orientation des deux lignes.

## 2. Un vrai OFF force réellement un défaut de ligne

`reflected_offline_rows_have_contribution_defect` prouve pour un vrai zéro non trivial strictement dans la bande et OFF qu'il existe une transition première canonique `j` telle que les deux contributions individuelles diffèrent.

La preuve ne repose sur aucune expérience OFF :
- mêmes hauteurs par réflexion fonctionnelle ;
- parties réelles beta et 1-beta ;
- multiplicité conservée ;
- croissance exacte des normes des résidus Perron individuels ;
- domination d'une puissance réelle sur l'autre ;
- télescopage si toutes les arêtes étaient égales ;
- contradiction avec la différence non bornée.

Donc :

```text
TRUE_OFF -> exists prime edge with sourceRowDifference != 0
```

est déjà un théorème.

## 3. Lecture lossless sur la vraie paire ordonnée

`ActualOrderedMirrorPairContext.firstAssemblyEdge_prefixSteps_exact` et la version second edge relisent exactement les deux contributions individuelles depuis les préfixes ordonnés de la vraie liste de zéros.

Donc le défaut n'est pas perdu avant agrégation.

## 4. Premier retour : observable intégrée exacte

Dans `FullyAlignedIntegratedFirstReturnCurl.lean` :

```text
firstReturnTotalCurl
 = sourceRowDifference(first edge)
   - sourceRowDifference(last edge).
```

et la différence des deux `grammarVoiceRow` vaut le poids grammatical initial non nul multiplié par ce curl.

`FullyAlignedFirstReturnCurlFourPoint.lean` donne ensuite l'expression exacte :

```text
Curl_total
 = [D(p(start+1))-D(p(start))]
   - [D(p(finish))-D(p(last))]
```

avec

```text
D(x) = PerronTerm(x,rho) - PerronTerm(x,mirror(rho)).
```

Même vrai zéro, même vrai miroir, mêmes quatre premiers du même contexte de premier retour. Aucun `tsum`.

## 5. Ce qui manque encore

Le dépôt ne possède pas encore une seconde évaluation indépendante de cette même valeur complexe depuis la seule grammaire/histoire première.

Les audits historiques C9/C10 ont correctement distingué :

```text
Perron/carrier local = représentation exacte du datum analytique
```

mais aucune loi indépendante n'a encore été trouvée qui contraigne les deux holonomies terminales à une valeur incompatible avec OFF.

Interdictions maintenues :
- retour grammatical => holonomies locales égales ;
- orientation opposée => holonomies inverses ;
- poids grammaticaux intérieurs nuls => holonomie intérieure 1 ;
- imposer `returnEq` / field33 / P0, équivalents à RH.

## 6. Nouvelle articulation avec E65

E65 prouve sur les 15 vrais événements ON que la cellule de contacts isole exactement le pivot premier :

```text
p^- < C_- < p < C_+ < p^+.
```

Et `SameEventPivotVonMangoldtContactComposition.lean` prouve génériquement que le vrai contact, le pivot de Tour et la position reconstruite par Von Mangoldt appartiennent au même membre/événement.

La prochaine tentative légitime est donc de localiser `sourceRowDifference` non pas sur un bloc abstrait, mais sur l'arête/pivot événementiel déterminé par cette composition contact-pivot-VonMangoldt, puis de demander si la grammaire première fournit une seconde contrainte indépendante sur cette même valeur complexe.

## Statut

```text
PRE_TSUM_MEMBER_ORIENTED_OBSERVABLE = PRODUCED
TRUE_OFF_FORCES_NONZERO_ROW_DEFECT_SOMEWHERE = PRODUCED
LOSSLESS_ORDERED_PAIR_READOUT = PRODUCED
FIRST_RETURN_INTEGRATED_OBSERVABLE = PRODUCED
FOUR_POINT_PERRON_FORM = PRODUCED
INDEPENDENT_PRIME_SIDE_SECOND_EVALUATION = ABSENT
ROUTE_REFUTED = false
RH_CLOSED = false
```
