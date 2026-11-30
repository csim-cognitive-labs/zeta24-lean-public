# Authentic transport causality — résultats exécutés

Date d'exécution : 2026-10-25. Base : `41465585f119c2106b253fc13291255c94152195`, branche `main`.

## Verdict exécutif

Les tentatives exécutées produisent trois résultats certifiés :

1. une loi de transport homogène conserve exactement le défaut nul ;
2. un terme source additif est immédiatement visible au premier passage ;
3. le schéma miroir à sortie unique ne conclut que lorsque l'admissibilité de la sortie réfléchie est déjà établie.

Ces résultats isolent correctement le porteur logique d'une dérive radiale : il doit apparaître comme une source `b(Q)` dans la loi de transport, ou comme une non-équivariance de la relation arithmique authentique. Aucun des théorèmes actuellement compilés ne démontre `b(Q)=0` depuis les premiers.

La grammaire infinie apporte bien une conservation exacte du canal orienté et une régularité analytique de ce canal dans le cadre papier T1. Elle ne fournit pas encore, à elle seule, une loi sur la phase absolue, le canal commun ou l'opérateur de reconstruction. Il n'est donc pas licite de transformer l'absence d'un porteur identifié en impossibilité démontrée d'un OFF.

## Résultats et causalité

| Résultat | Cause indépendante | Quantité contrôlée | Liberté éliminée | Liberté restante | Statut |
|---|---|---|---|---|---|
| Orientation télescopique | Deux états modulo 6 et continuité des transitions | `Σ a_n` | Déséquilibre orienté cumulatif | `k_n`, séjours, masses communes | Compilé antérieurement |
| G4 | Sommation par parties + variation totale des poids | canal `15−51` | Accumulation arbitraire pour poids unimodaux | `C`, `P`, reste commun | Compilé |
| T1 | sommes partielles bornées + Abel | `H(z)=D15(z)-D51(z)` | Singularité du canal orienté dans `Re z>0` | canal commun | Démontré sur papier, Lean ouvert |
| T2 | `k≥2` et convergence normale | correction des puissances | singularités de `Q` dans `Re z>1/2` | série des premiers commune | Démontré sur papier, Lean ouvert |
| Z1 fini | moyenne quadratique + fréquences distinctes | exposants d'une somme finie sous borne | exposants positifs dans cette somme finie | borne du signal infini et projection | Compilé conditionnellement |
| Point fixe miroir | unicité + admissibilité réfléchie | membre de sortie | sortie non fixe si les deux sorties sont admissibles | preuve de l'admissibilité réfléchie | Compilé |
| Transport homogène | loi `J_L=A J_E` | défaut radial `J` | création locale depuis `J_E=0` | existence de cette loi authentique | Compilé comme interface |
| Transport affine | loi `J_L=A J_E+b` | source `b` | aucune liberté : `b` est la source exacte | preuve `b=0` | Compilé comme diagnostic |

## Ce qui a été effectivement vérifié

Le TDD nouveau `TDD_AuthenticTransportCore.lean` compile et imprime :

```text
homogeneous_transport_preserves_zero       : propext, Classical.choice, Quot.sound
affine_transport_source_is_visible        : propext, Classical.choice, Quot.sound
mirror_fixed_point_requires_reflected_admissibility : aucun axiome
```

Les validations ciblées exécutées dans cette passe sont :

```text
lake env lean experiments/authentic_transport_causality/TDD_AuthenticTransportCore.lean  EXIT=0
lake env lean experiments/TDD_GrammarWeightedG4.lean                    EXIT=0
lake env lean experiments/TDD_RootCauseMirrorTransport.lean             EXIT=0
lake env lean RHV6Fresh/Terminal/FiniteRadialRigidity.lean               EXIT=0
lake env lean RHV6Fresh/Terminal/GrammarWeightedG4.lean                  EXIT=0
```

Les avertissements de `FiniteRadialRigidity` sont des arguments `simp` inutilisés ; aucune erreur de preuve n'y est apparue.

## T1 : portée exacte

Pour `a_n=(s_n-s_{n+1})/2`, toute somme partielle vérifie `|Σ_{n=m}^N a_n|≤1`. Pour `f_z(t)=log(t)t^{-z}`, sur un compact `Re z≥δ>0`, `|z|≤R`, la formule d'Abel donne une queue contrôlée par une combinaison de

\[
p_m^{-\delta}\left(\frac1\delta+\frac{R\log p_m}{\delta}+\frac R{\delta^2}\right),
\]

qui tend vers zéro. La série originale est donc localement uniformément convergente dans `Re z>0`, et définit une fonction holomorphe. Cela utilise l'ordre croissant des positions et le bilan orienté borné ; cela ne rend pas holomorphe la somme commune des quatre secteurs.

T1 est une cause analytique réelle de stabilité orientée. Il ne supprime pas le degré de liberté commun.

## T2 : portée exacte

Pour `Q(z)=Σ_p Σ_{k≥2} log(p)p^{-kz}`, si `Re z≥1/2+δ`, une majoration uniforme par

\[
\frac{1}{1-2^{-\delta}}\sum_{n\ge2}\log(n)n^{-1-2\delta}
\]

est convergente. La convergence normale est donc acquise dans `Re z>1/2`. Les premiers 2 et 3 sont des termes entiers. T2 retire la correction des puissances du verrou critique ; il ne contrôle pas le canal premier commun.

## Obstruction causale principale

Une transformation abstraite compatible avec les quatre étiquettes peut encore agir sur `J` par

\[
J_{n+1}=A_nJ_n+b_n.
\]

La grammaire impose les états et leurs compositions, mais aucune preuve existante ne relie encore `b_n` à une quantité arithmétique nulle. Le bon objectif n'est donc pas de compter davantage les transitions ; c'est de construire la relation de transport authentique, puis de démontrer l'annulation de sa source. Si cette relation est impossible à définir sans utiliser le zéro d'arrivée, P0 identifie une obstruction de production et la route doit passer par le canal analytique global.

## Résultat terminal

`authentic_engaged_cascade_forbids_insertion` reste ouvert dans `Terminal/DemonstrationChain.lean`. Le build global doit donc être rapporté comme échec tant que sa ligne actuelle n'a pas été vérifiée. Rien dans cette livraison ne démontre RH ou `J_E=0 → J_L=0` pour les passages authentiques.

## Rectification additive après audit de 1081be1c

Voir `DELIVERY_REVIEW_AND_REDUCTION_PLAN.md` : la livraison ci-dessus est partielle. La phrase « porteur logique ... source b(Q) ou non-équivariance » ne constitue pas une dichotomie exhaustive démontrée des transports authentiques. Aucune loi affine arithmétique n'a été construite ; la source, sous ON entrant, est équivalente au défaut sortant. Les trois lemmes historiques sont des outils conditionnels, pas trois causes nouvelles de conservation ON. Les SVG sont des schémas préliminaires et ne satisfont pas encore le cahier graphique détaillé.

Un complément `TDD_TransportReductionAudit.lean` teste neuf réductions/obstructions, dont une sur les vrais successeurs. Compilation ciblée : EXIT=0, axiomes `propext`, `Classical.choice`, `Quot.sound`, aucun `sorryAx`. Build global relancé : EXIT=1, même but ouvert à `DemonstrationChain.lean:856:39`. Journaux : `logs/reduction_audit_lean.log` et `logs/reduction_audit_build.log`. Gain terminal démontré : zéro obligation arithmétique déchargée. Le plan additif distingue explicitement les six voies à instancier et les essais libres.
