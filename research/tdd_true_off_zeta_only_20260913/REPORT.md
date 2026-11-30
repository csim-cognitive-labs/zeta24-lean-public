# TDD TRUE-OFF-ZETA-ONLY — aucune expérience OFF synthétique

Date : 2026-09-13

Base méthodologique : `docs/RH_SYNTHETIC_OFF_EXPERIMENTS_POLICY_20260913.md`.

## Question testée

On ne fabrique plus aucun point OFF numérique. On part uniquement de :

```lean
rho : {z : ℂ // IsNontrivialZetaZero z}
```

et, pour la contradiction :

```text
rho.re != 1/2.
```

Le TDD suit exactement la chaîne :

```text
vrai zéro
-> vrai miroir / quartet
-> contribution Perron/Von Mangoldt exacte
-> même événement premier / M^Z=M / fibre
-> reconstruction de l'état spectral
-> premier retour grammatical
-> test de compatibilité
```

Aucune valeur `beta=.10/.25/...`, aucune hauteur recyclée avec un beta injecté, aucune conclusion E44/E60/E62/E64 n'est consommée.

---

## T1 — le sujet est un vrai zéro de zêta

### Statut

`PRODUCED`.

Le corpus travaille directement avec :

```lean
{z : ℂ // IsNontrivialZetaZero z}
```

La zérohood, la non-trivialité et la bande critique sont donc portées par le type, pas simulées.

---

## T2 — miroir vrai et quartet entier

### Statut

`PRODUCED`.

Pour un vrai `rho`, `reflectConjZero rho` est un vrai zéro. Sous OFF :

```text
rho != reflectConjZero rho
same height
Re(reflectConjZero rho) = 1 - Re(rho)
```

La construction `TrueZeroQuartet` conserve en outre les quatre membres réels de la symétrie fonctionnelle/conjugaison. `FullyAlignedQuartetVonMangoldtWeld` soude le quartet au même `FullyAlignedSameEventContext` ; `trueQuartet_seed` et `trueQuartet_sameHeightMirror` garantissent l'identité du membre et de son miroir.

Aucune intervention numérique n'est nécessaire.

---

## T3 — contribution exacte du vrai couple avant agrégation globale

### Statut

`PRODUCED`.

`zeroPrimeStepContribution rho n k` est l'incrément exact du terme Perron individuel du vrai zéro entre deux échelles premières.

`orbitStepContribution rho n k` est la somme exacte sur l'orbite de réflexion. Sous OFF :

```text
orbitStepContribution rho n k
= zeroPrimeStepContribution rho n k
+ zeroPrimeStepContribution (reflectConjZero rho) n k.
```

`Round26B4ReflectionOrbit.lean` prouve que l'orbite a cardinal 2 exactement hors de la ligne et que cette somme est une fonction de l'orbite, donc insensible au choix du représentant. Il s'agit d'un réarrangement exact, pas d'un smoothing ni d'une approximation.

---

## T4 — même arête première Von Mangoldt / Perron

### Statut

`PRODUCED`.

`ScientificRebuild20260829/PreOffZeroPrimeEdgeRigidity.lean` donne :

```text
canonicalPrimeEdgeVoiceSignature rho n
```

formée des deux caractères d'échelle aux deux premiers distincts de l'arête canonique `p_n -> p_(n+1)`.

Théorèmes load-bearing :

```text
canonicalPrimeEdgeVoiceSignature_injective
vonMangoldtPrimeEdgeVoiceSignature_eq_canonical
distinct_trueZeros_separated_on_every_vonMangoldtPrimeEdge
individualPerronContribution_is_same_canonicalPrimeEdge
```

Conséquence exacte : deux vrais zéros distincts ont des signatures membre-sensibles différentes sur **toute** arête première canonique, tandis que Von Mangoldt reconstruit exactement les mêmes deux extrémités premières.

La fidélité des deux échelles est déjà prouvée par `voiceScaleCharacter_two_prime_scales_injective`, via factorisation unique des deux premiers distincts.

---

## T5 — M^Z=M, bloc commun, fibre et soudures Perron

### Statut

`PRODUCED_AT_PROVENANCE_LEVEL`.

`FullyAlignedSameEventContext` contient sur le même vrai objet :

```text
X.zero
X.mirror
X.block
X.partnership
X.partnership.capture.primeSide
```

et fournit :

```text
X.capture_primeSide_eq_M
X.capture_primeSide_eq_MZ
X.directPerronCarrierWeld
X.reflectedPerronCarrierWeld
X.grammaticalReturn
X.liftedMemberDoesNotReturn
```

Les deux soudures Perron portent sur **le même bloc** `[start,finish)` et sur les deux vrais membres distincts.

La fibre localisée conserve séparément :

```text
directCarrier = canonicalCarrier zero
reflectedCarrier = canonicalCarrier mirror
directFiber = PrimeHeightCrossPairFiber(T,beta)
reflectedFiber = PrimeHeightCrossPairFiber(T,1-beta)
```

`radialCrossOperator_injective` / `radialRecovery` montrent déjà que le défaut radial est reconstructible depuis l'opérateur fibré : le système ne confond pas `beta` et `1-beta`.

---

## T6 — reconstruire `(T,{beta,1-beta})` depuis la donnée zêta réelle

### T6-A — si les deux signatures individuelles sont conservées

`PRODUCED`.

Sur une seule arête canonique, les deux valeurs du caractère aux deux premiers distincts déterminent le complexe `rho` entier :

```text
canonicalPrimeEdgeVoiceSignature_injective.
```

Le miroir étant fonctionnellement déterminé par `rho`, conserver les deux signatures individuelles direct/mirror détermine donc automatiquement :

```text
T
beta
1-beta
```

et, modulo permutation des deux branches, l'ensemble non ordonné :

```text
{beta,1-beta}.
```

Cette reconstruction est symbolique et s'applique au vrai sous-type zêta ; aucune expérience OFF synthétique n'est nécessaire.

### T6-B — depuis la seule somme `orbitStepContribution` sur deux arêtes

`NOT_PROVED`.

Le précédent contrôle numérique E63 est désormais en quarantaine méthodologique et ne peut pas être utilisé pour valider cette injectivité.

Aucun théorème Lean actuellement identifié n'établit :

```text
(orbitStepContribution rho e1,
 orbitStepContribution rho e2)
  -> unique (T,{beta,1-beta}).
```

Cette variante peut encore être étudiée comme théorème analytique générique, mais elle n'est PAS nécessaire pour constater la rupture terminale ci-dessous, puisque la fibre conserve déjà les branches individuelles plus riches.

---

## T7 — le premier retour grammatical impose-t-il une seconde reconstruction identique ?

### Faits disponibles

`PRODUCED` :

```text
X.grammaticalReturn
```

sur le premier bloc de retour de l'histoire première.

`PRODUCED` sous le vrai contexte OFF :

```text
X.liftedMemberDoesNotReturn
```

c'est-à-dire que le même vrai membre n'effectue PAS le retour spectral de norme sur ce bloc.

Ces deux faits coexistent dans le même `FullyAlignedSameEventContext` sans contradiction parce qu'ils portent sur deux observables différentes.

### Première flèche absente

`MISSING` :

```text
primeSide / grammaticalReturn / M^Z=M
    -> conservation ou retour de l'observable analytique individuelle/orbitale
```

En particulier, le type `DecoupledZeroPrimeCapture.primeSide` ne contient que le `CompleteGrammarBlock` premier (positions, gaps, transitions, entrée/sortie). Le dépôt prouve même que ce `primeSide` est indépendant de la fenêtre zéro locale :

```text
decoupled_primeSide_independent_of_zero_window.
```

La soudure explicite `collectivePrimeBridge` est une `tsum` sur tous les vrais zéros. Elle ne donne pas l'égalité d'une contribution d'orbite sélectionnée avec une donnée du `primeSide`.

`SemanticMirrorPairPrimeWeld` va exactement jusqu'à la frontière : les deux lignes du vrai couple miroir peuvent porter les mêmes labels premiers sur la même colonne tout en conservant des entrées source-sensibles différentes (`samePrimeLabels_differentSourceEntries`).

Donc :

```text
SAME_PRIME_EVENT
!=
SAME_MEMBER_ANALYTIC_SIGNATURE
```

avec les objets actuellement prouvés.

---

## Contrôle anti-circularité

L'ancienne propriété qui imposait directement le retour du carrier est :

```text
FirstReturnMemberSensitiveFidelityP0
```

c'est-à-dire universellement :

```text
||trueZeroCarrier finish|| = ||trueZeroCarrier start||.
```

Le corpus prouve déjà :

```text
P0_iff_riemannHypothesis.
```

P1/P2/P3 sont également audités équivalents à P0/RH. Ils sont donc **interdits comme prémisses** pour fermer le nouveau TDD.

Le TDD TRUE-OFF-ZETA-ONLY ne les consomme pas.

---

## Verdict du TDD

```text
SYNTHETIC_OFF_DATA_USED = FALSE
TRUE_ZETA_ZERO_ONLY = TRUE
TRUE_MIRROR = PRODUCED
TRUE_QUARTET = PRODUCED
EXACT_ORBIT_CONTRIBUTION = PRODUCED
VON_MANGOLDT_SAME_EDGE = PRODUCED
INDIVIDUAL_EDGE_SIGNATURE_INJECTIVE = PRODUCED
MZ_EQ_M_SAME_BLOCK = PRODUCED
DIRECT_AND_REFLECTED_PERRON_WELDS = PRODUCED
RADIAL_DEFECT_RECOVERY = PRODUCED
ORBITSTEP_TWO_EDGE_INJECTIVITY = NOT_PROVED
GRAMMATICAL_FIRST_RETURN = PRODUCED
TRUE_OFF_SPECTRAL_NONRETURN = PRODUCED
PRIMESIDE_TO_PAIR_ANALYTIC_RETURN = ABSENT
TERMINAL_PREMISE_ADDED = NONE
RH_CLOSED_BY_THIS_TDD = FALSE
```

## Cible scientifique unique après TDD

Il ne faut pas poser une nouvelle propriété `returnEq` ou une égalité direct/mirror : elles seraient terminales par construction.

La seule question utile est désormais :

> La formule explicite / reconstruction prime-side contient-elle, **avant agrégation irréversible**, une observable arithmétique déjà déterminée par le même événement et égale à une fonction injective de la paire vraie `{rho,reflectConjZero rho}` ?

Autrement dit il faut chercher un producteur indépendant de type :

```text
same canonical prime event
+ true zeta-source provenance
-> pair-specific analytic observable
```

et non :

```text
same canonical prime event -> direct=mirror
same canonical prime event -> spectral return
```

La seconde famille est déjà RH-strength.

Le candidat naturel reste le canal source-sensible **avant `tsum`**, parce que `zeroPrimeStepContribution`, les deux Perron welds et l'injectivité à deux échelles y sont déjà produits. Le maillon à trouver est une règle arithmétique qui sélectionne/conserve cette ligne ou cette orbite depuis l'événement, sans utiliser RH et sans invoquer une expérience OFF synthétique.
