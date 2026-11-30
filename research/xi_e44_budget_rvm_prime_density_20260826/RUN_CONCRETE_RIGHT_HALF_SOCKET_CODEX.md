# Mission Codex — replay du socket concret strict-right

Date : 2026-08-26

## Objectif

Corriger le round précédent : ne plus utiliser un `boundaryDegree` abstrait comme cible terminale. Le dépôt possède déjà le compteur entier concret

```text
rightHalfMultiplicityNat(T)
```

et son identité exacte d'argument-principe.

La mission est :

1. compiler le nouvel adapter concret ;
2. vérifier toutes ses dépendances/axiomes ;
3. remplacer partout le socket abstrait par le compteur concret ;
4. tenter de dériver une borne **sur le compteur brut**, ou sur l'intégrale brute exactement égale à ce compteur ;
5. si aucune borne indépendante n'existe, laisser ce seul maillon explicitement OPEN ;
6. ne jamais introduire une normalisation qui divise le compteur par une quantité croissante/décroissante puis prétendre avoir borné le compteur.

## Autorités à lire

```text
docs/RH_STRATEGIE_SEMANTIQUE.md
docs/RH_STRATEGIE_MATHEMATIQUE.md
docs/RH_Hypotheses.md
docs/RH_EXPERIMENTS.md
docs/RH_METHODOLOGIE_SCIENTIFIQUE.md
research/xi_e44_budget_rvm_prime_density_20260826/AUDIT_PROOF_SOCKET_V2.md
research/xi_e44_budget_rvm_prime_density_20260826/CONCRETE_RIGHT_HALF_WINDING_TDD.json
```

Pas de recherche web.

## Étape 1 — replay Lean obligatoire

Compiler :

```bash
cd formalization/rh_gap_criterion
lake env lean RhGapCriterion/XiAGConcreteRightHalfDegree.lean
```

Corriger uniquement les erreurs Lean mécaniques éventuelles sans renforcer les hypothèses.

Puis ajouter le module à `RhGapCriterion.lean`, exécuter :

```bash
lake build RhGapCriterion
```

Audit :

```text
SORRY=0
ADMIT=0
NEW_AXIOM=0
#print axioms: seulement propext, Classical.choice, Quot.sound si hérités
```

## Étape 2 — vérifier la chaîne concrète

Confirmer par `#check/#print axioms` :

```text
rightHalfMultiplicityNat_cast_eq_nprime_half
rightHalfMultiplicityNat_mono
nprime_half_eq_zero_iff_bounded_critical_line
rightHalf_rectangle_argument_principle_identity
rightHalf_weighted_rectangle_real_identity
rightHalf_weighted_defect_eq_zero_iff_isEmpty
```

Confirmer que le nouveau module obtient bien :

```text
concreteRightHalfDegree(T) = rightHalfMultiplicityNat(T)
(concreteRightHalfDegree(T):Real) = N'(1/2,T)
concreteRightHalfDegree(T) = -Re(argument-principle rectangle integral)
```

à la convention de signe exacte du fichier.

## Étape 3 — correction conceptuelle obligatoire

Tester et consigner :

```text
INVERSE_E44_JACOBIAN_CAN_SHRINK_RAW_INTEGER_DEGREE = false
```

Raison : le degré/winding est invariant par changement de coordonnées régulier. Le Jacobien E44 peut transformer une densité ou une intégrale locale, pas multiplier le nombre entier de zéros pour le faire tendre vers zéro.

Ne pas réutiliser le candidat D comme preuve.

De même :

```text
RVM_NORMALIZED_REMAINDER_IS_BOUNDARY_OBSERVABLE = false unless a theorem is found
```

## Étape 4 — audit du contour existant

Lire entièrement :

```text
Round26CMRightHalfDefectBridge.lean
Round26CNRightHalfRectangleIdentity.lean
Round26COPrimeHarmonicBoundaryReduction.lean
Round26CPPrimeChannelPoleIsolation.lean
Round26CTPrimeChannelCore.lean
Round26CUPrimeChannelCompletion.lean
Round26CVMoebiusTowerNoGo.lean
ZetaHorizontalLogDerivBoundP4_4c.lean
ZetaHorizontalLogDerivBoundP4_4cContract.lean
```

Décomposer `RectangleIntegral'` en quatre côtés si l'API le permet et classifier chaque côté :

```text
LEFT near 1/2
RIGHT below 1
TOP at good height
BOTTOM fixed below the first enclosed support
```

Chercher un **théorème réel** permettant une cancellation/bound sur la SOMME ORIENTÉE, pas seulement des bornes de normes séparées qui croissent.

## Étape 5 — deux sockets autorisés

### Socket A — brut compteur/contour

Chercher un objet `R(T)` réellement dérivé du contour tel que

```text
(rightHalfMultiplicityNat T : Real) <= C * R(T)
R(T) -> 0.
```

Si cela compile avec des prémisses déjà prouvées indépendamment, la monotonie du compteur permet de conclure zéro à toute hauteur.

### Socket B — analyticité du prime channel

Le dépôt prouve déjà qu'un zéro droit crée un pôle simple de `primeGrammarChannelContinuation` et que les corrections analytiques connues ne l'annulent pas.

Chercher si une représentation indépendante du prime channel, valide sur `Re>1/2`, permet de prouver son `AnalyticAt` sans supposer la non-annulation de zêta. Si oui, compiler la contradiction locale.

Kill-test : si l'extension analytique proposée est équivalente à l'absence du pôle/zéro, la classifier `TARGET_STRENGTH` et l'abandonner.

## Étape 6 — TDD concret

Rejouer :

```bash
python research/xi_e44_budget_rvm_prime_density_20260826/run_concrete_right_half_winding_tdd.py
```

Vérifier que le contrôle positif et la cible sont distincts.

Élargir avec un **nouveau holdout**, par exemple des hauteurs non utilisées dans le fichier actuel, sans ajuster les formules après lecture :

```text
TRAIN/control = T 20,30,40,60,80 déjà consommés
NEW_HOLDOUT = choisir >= 5 nouvelles hauteurs, enregistrées avant exécution
```

Le TDD ne peut retenir un candidat que si :

1. il correspond à une expression du vrai contour ou compteur, pas à une échelle extérieure ;
2. il possède un kill-test sur le contour contrôle qui contient réellement des zéros ;
3. il distingue structurellement strict-right du center-crossing ;
4. une route analytique vers une borne uniforme est identifiable.

Les labels strict-right étant tous zéro sur les données connues, signaler explicitement le problème d'identifiabilité. Ne pas apprendre une loi à partir de zéros constants.

## Étape 7 — test de la meilleure hypothèse actuelle

Hypothèse à examiner en priorité : la **cancellation orientée spécifique au demi-strip droit**.

La symétrie de xi donne un comportement spécial au bord central ; le prime channel fournit une représentation à droite ; les bons niveaux horizontaux contrôlent le bord haut. Tester si, après assemblage orienté des quatre côtés, les termes principaux se compensent exactement et s'il reste un terme réellement `o(1)`.

Important :

```text
BOUND_EACH_EDGE_SEPARATELY_AND_SUM = probablement trop faible
ORIENTED_CANCELLATION_OF_MAIN_TERMS = candidate TDD
```

Toute annulation utilisée doit être dérivée algébriquement avant d'être extrapolée.

## Succès A — fermeture réelle

Acceptable uniquement si le dépôt compile une chaîne sans hypothèse RH-strength :

```text
raw concrete count <= C*R(T)
R(T)->0
=> eventual raw count=0
+ monotonicity
=> raw count=0 for every T
=> every positive-height nontrivial zero central
```

Puis auditer séparément conjugaison/axe réel avant de déclarer Mathlib `RiemannHypothesis`.

## Succès B — réduction honnête

Si aucune borne brute n'est dérivable, produire :

```text
CONCRETE_COUNTER = LEAN_PROVED
ARGUMENT_PRINCIPLE_IDENTITY = LEAN_PROVED
MONOTONICITY_BACKPROP = LEAN_PROVED
DECAYING_RAW_BOUND = OPEN_EXACT_SOCKET
```

et indiquer le premier theorem précis manquant sur le contour.

## Mise à jour obligatoire

Mettre à jour les cinq maîtres et les JSON avec les vrais statuts. Ne pas écrire `RIEMANN_HYPOTHESIS_PROVED=true` sans la chaîne terminale complète et kernel-checkée.
