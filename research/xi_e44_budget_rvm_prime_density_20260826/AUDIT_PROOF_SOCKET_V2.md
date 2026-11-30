# Audit de preuve V2 — socket concret XI/E44 après replay Codex

Date : 2026-08-26

## Verdict

Le replay Codex au commit `6e25fb260820eaf029f5c20cdc618453853af5b3` est accepté pour ce qu'il certifie réellement :

```text
XiAGBudgetAndDensityBridge.lean       PASS
XiAGAggregateBudgetNoGo.lean         PASS
XiAGRiemannVonMangoldtBudget.lean     PASS
XiAGPrimeDensityDecay.lean            PASS
lake build RhGapCriterion             PASS (9008 jobs)
SORRY=0 ADMIT=0 NEW_AXIOM=0
```

Cependant la phrase `boundaryDegree <= C * remainder` n'était pas encore un **dernier socket concret** : `boundaryDegree`, `degreeMass` et `pairMass` étaient des interfaces abstraites. Le dépôt possède déjà un objet beaucoup plus fort et directement zêta-défini. Il faut l'utiliser.

## 1. Compteur OFF concret déjà certifié

`Round26CMRightHalfDefectBridge.lean` définit

```text
rightHalfPositiveZeros(T)
rightHalfMultiplicityNat(T) : Nat
```

sur les vrais zéros de zêta vérifiant strictement

```text
1/2 < Re rho < 1
0 < Im rho < T.
```

Résultats déjà compilés :

```text
(rightHalfMultiplicityNat T : Real) = riemannZeta.N' (1/2) T
rightHalfMultiplicityNat est monotone en T
rightHalfMultiplicityNat T = 0
  iff tous les vrais zéros non triviaux de hauteur positive <T sont centraux
un vrai zéro OFF positif fournit un représentant dans ce demi-strip droit
```

Le compteur n'est donc ni synthétique, ni appris, ni créé pour fermer RH.

## 2. Argument-principe concret déjà certifié

`Round26CNRightHalfRectangleIdentity.lean` construit un rectangle interne contenant exactement le support droit sous T et prouve

```text
RectangleIntegral'(-zeta'/zeta) = -N'(1/2,T).
```

Ainsi le compteur entier ci-dessus est déjà un véritable winding / argument-principle count de zêta.

La même source possède une identité pondérée exacte par la distance radiale au centre, une positivité, puis l'équivalence

```text
weighted_defect = 0 iff support OFF droit vide.
```

`Round26COPrimeHarmonicBoundaryReduction.lean` marque correctement la vanishing correspondante comme TARGET-STRENGTH : on ne peut pas la supposer.

## 3. Correction du socket

Le socket scientifiquement correct n'est plus

```text
abstract boundaryDegree(T) <= C*remainder(T).
```

Il est

```text
(rightHalfMultiplicityNat(T) : Real) <= C*R(T)
R(T) -> 0,
```

ou, de façon exactement équivalente par l'argument-principe existant,

```text
- Re RectangleIntegral'(-zeta'/zeta) <= C*R(T)
```

pour une famille de contours admissibles couvrant le support droit.

Le point clé est que la borne doit porter sur le **compteur brut**. Une normalisation du compteur ne suffit pas.

## 4. Conséquence nouvelle de la monotonie

Comme `rightHalfMultiplicityNat(T)` est un entier naturel monotone croissant en T, une borne brute par une quantité tendant vers zéro ferait mieux qu'une simple fermeture de queue :

```text
la borne donne eventual count = 0;
la monotonie implique alors count = 0 à toute hauteur finie.
```

Il n'y aurait donc pas besoin d'un préfixe numérique séparé si cette borne analytique brute était réellement prouvée.

La source

```text
RhGapCriterion/XiAGConcreteRightHalfDegree.lean
```

a été ajoutée pour formaliser exactement cette réduction. Statut actuel :

```text
SOURCE_ADDED_REPLAY_PENDING
```

Elle ne doit pas être déclarée `LEAN_PROVED` avant le replay Codex.

## 5. Audit des candidats TDD A–F

### A — comptage RvM

Croît. Éliminé comme reste décroissant.

### B — densité première

Décroît, et cette décroissance est désormais Lean-prouvée. Mais aucun théorème ne la relie au compteur droit brut.

### C — logDeriv xi normalisé

Instable sur les splits et la borne théorique disponible croît avant normalisation. Non retenu.

### D — inverse du Jacobien E44

Décroît fortement, mais il ne peut pas réduire un degré topologique brut : un changement de coordonnées régulier préserve le winding/count. L'utiliser comme multiplicateur du compteur serait une erreur de type géométrique.

Statut :

```text
REFUTED_AS_RAW_DEGREE_SHRINKER
```

Il peut servir à transformer une densité locale, pas un nombre entier de zéros.

### E — budget Anthropic × densité première

Croît. Réfuté par les données.

### F — reste RvM après annulation du terme principal

Décroît sur train + deux holdouts. Mais cette décroissance vient d'une normalisation du modèle de comptage RvM. Aucun théorème ne l'identifie à une valeur de bord de zêta ou xi.

Statut :

```text
NOT_RETAINED
```

## 6. Nouveau TDD sur le vrai winding de zêta

Artefacts :

```text
run_concrete_right_half_winding_tdd.py
CONCRETE_RIGHT_HALF_WINDING_TDD.json
```

Deux rectangles quasi identiques ont été utilisés :

1. contrôle positif : bord gauche juste à gauche du centre, qui inclut les zéros centraux ;
2. cible : bord gauche juste à droite du centre, qui mesure le demi-strip strictement droit.

Pour les hauteurs testées :

```text
T                    20  30  40  60  80
control winding       1   3   6  13  21
strict-right winding  0   0   0   0   0
```

Le calcul de phase distingue donc correctement un contour avec des zéros réels d'un contour droit sans zéro détecté. Le pas est raffiné autour des ordonnées numériques réelles ; le maximum d'incrément de phase observé est environ `0.381`, très inférieur à pi. Cela reste un contrôle numérique, pas une certification par intervalles.

## 7. Problème d'identifiabilité TDD

Sur les vraies données connues, le label cible `strict-right winding` vaut toujours zéro. Par conséquent, un TDD qui cherche uniquement une fonction `R(T)` telle que

```text
0 <= C*R(T)
```

est dégénéré : n'importe quelle quantité positive conviendrait.

Le contrôle positif permet au moins de tuer les candidats prétendant être des bornes génériques de contour : pour chaque candidat décroissant B/D/F, la constante C nécessaire pour borner le winding de contrôle croît rapidement avec T.

Cela n'interdit pas une **annulation spécifique au demi-strip droit**, mais montre qu'elle doit utiliser une structure qui distingue réellement le centre du côté droit. Une simple échelle asymptotique ne suffit pas.

## 8. Prime channel : no-go déjà disponible

`Round26CPPrimeChannelPoleIsolation.lean` et `Round26CUPrimeChannelCompletion.lean` prouvent :

- le canal premier continué porte toujours un pôle simple à tout hypothétique zéro droit ;
- la correction prime-power, analytique pour Re>1/2, ne peut annuler ce pôle ;
- si l'on pouvait démontrer indépendamment l'analyticité de ce canal au point, cela exclurait immédiatement le zéro.

`Round26CVMoebiusTowerNoGo.lean` montre en plus qu'aucune combinaison finie des étages rescalés supérieurs ne peut annuler ce pôle.

Conséquence : la future borne de bord ne peut pas provenir d'une fausse « absorption locale » du pôle par les corrections premières déjà connues.

## 9. Vrai verrou après audit

Deux formulations concrètes équivalentes restent prioritaires :

### Socket contour brut

Dériver, depuis des données de bord indépendantes,

```text
rightHalfMultiplicityNat(T) <= C*R(T),  R(T)->0.
```

### Socket analyticité prime channel

Dériver l'analyticité du canal premier continué sur le demi-strip droit depuis une représentation indépendante valide au-delà de Re>1, sans supposer l'absence de zéros.

La première formulation est désormais mieux adaptée au TDD car elle a un compteur entier concret et un argument-principe exact.

## 10. Ce qui N'EST PAS encore prouvé

```text
la partie réelle admissible de tout zéro non trivial est centrale
rightHalfMultiplicityNat(T)=0 pour tout T
un reste prime-side décroissant borne le compteur droit brut
l'interlacement A/G est universel
RIEMANN_HYPOTHESIS_PROVED=false
```

La symétrie explique pourquoi le centre réduit le nombre de conditions d'annulation ; elle ne suffit pas à exclure une annulation simultanée hors centre. La preuve recherchée doit encore fournir la rigidité arithmétique spécifique qui élimine cette possibilité.
