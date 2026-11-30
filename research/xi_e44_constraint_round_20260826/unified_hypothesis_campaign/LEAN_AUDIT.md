# Audit Lean — campagne unifiée XI/E44

Date : 2026-08-27

## Résultat de compilation

```text
NARROW_COMPILE = PASS
COMMAND = lake env lean RhGapCriterion/XiAGUnifiedExactInvariants.lean
ROOT_BUILD = PASS
COMMAND = lake build RhGapCriterion
ROOT_BUILD_JOBS = 9010
SORRY_COUNT = 0
ADMIT_COUNT = 0
NEW_AXIOMS = 0
AXIOMS = propext, Classical.choice, Quot.sound
```

Le fichier nouveau est importé par `RhGapCriterion.lean`. Ses `#print axioms` couvrent le collapse
du premier moment, le résidu radial, le polynôme/discriminant du quartet, les identités de
courbes implicites et les identités locales A/G. Toutes les sorties ne citent que les trois axiomes
Mathlib autorisés.

## Infrastructure concrète confirmée

Le replay de l'import racine conserve les résultats préexistants suivants :

```text
XiAGConcreteRightHalfDegree = LEAN_PROVED
rightHalfMultiplicityNat = concrete strict-right OFF multiplicity counter
argument-principle rectangle bridge = LEAN_PROVED
rightHalfMultiplicityNat_mono = LEAN_PROVED
mirror phase cancellation = LEAN_PROVED
reflectedDifferenceEventuallyStrictOnPrimes_proved = LEAN_PROVED
reflectedPairPsi_mirror_invariant = LEAN_PROVED
RIEMANN_HYPOTHESIS_PROVED = false
```

## Résultats nouveaux kernel-checkés

- H20 : moment centré du quartet nul et moment à même hauteur égal à `2*gamma*I`.
- H21 : résidu radial `4*x^2`, nul exactement pour `x=0`, positif exactement pour `x!=0`.
- facteur polynomial centré et discriminant carré `-16*x^2*gamma^2`.
- identités génériques de vitesse/courbure implicites utilisées pour le kill-test H31.
- annulation du phase-speed vertical à un zéro commun et formule du Jacobien sous les PDE A/G.

Aucun énoncé n'affirme l'interlacement global, la nullité du compteur droit, l'absence de zéro
commun OFF ou RH. Aucun résultat numérique n'est importé dans Lean.
