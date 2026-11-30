# Tour 10EG - audit de covariance pivot/reflexion

## Perimetre certifie

```text
HEAD_INITIAL = 63c0f91d4a02f375345557d57e686afda6aa8b8a
SOURCE_POLICY = repository-only
TERMINAL_LOCK_COUNT = 1
TERMINAL_LOCK = orientedFidelitySurface
RIEMANN_HYPOTHESIS_PROVED = false
```

Le module produit est
`RhGapCriterion/Round26FIPivotReflectionCovarianceAudit.lean`. Il ne conclut jamais
`RiemannHypothesis` et n'utilise ni `sorry`, ni `admit`, ni nouvel axiome.

## P0 - types recertifies

| THEOREM | EXACT TYPE | TRUE-ZERO DEPENDENCE | GENERIC-Z VALID? | MEMBER IDENTITY PRESERVED? | BEFORE TSUM? |
|---|---|---:|---:|---:|---:|
| `centralPivotMemberSensitiveFactorization` | `forall (rho : {z // IsNontrivialZetaZero z}) (n : Nat), source*rhoTower(p n)*edgeCocycle n = source*rhoTower(p (n+1)) /\\ source*rhoTower(p (n+2))/edgeCocycle (n+1) = source*rhoTower(p (n+1))` | oui | non | oui | oui |
| `twoIncidences_share_central_member_sensitive_factor` | `forall rho s n, exists rIn rOut, localEdgeChannelTerm (canonicalCarrier rho) s n = centralPivotCarrierFactor rho n*rIn /\\ localEdgeChannelTerm (canonicalCarrier rho) s (n+1) = centralPivotCarrierFactor rho n*rOut /\\ rIn = primeDirichletWeight (s-(rho-1/2)) n /\\ rOut = localEdgeDefect rho (n+1)*primeDirichletWeight s (n+1)` | oui | non | oui | oui |
| `incoming_incidence_not_pivot_indexed` | `forall rho n, not (exists c, forall s, localEdgeChannelTerm (canonicalCarrier rho) s n = c*primeDirichletWeight s (n+1))` | oui | non | oui | oui |
| `centeredChebyshevGrammarMark_eq_core` | `forall {n}, 2 <= n -> exists kL kR : Int, centeredChebyshevGrammarMark n kL kR = centeredChebyshevMarkCore n` | non | n/a | n/a | oui |
| `primeGapMidpointError_eq_left_right_rest` | `forall j {rho : {z // IsNontrivialZetaZero z}}, rho.re != 1/2 -> primeGapMidpointError j = (p j+p (j+1))/2-(primitiveThetaPart LEFT rho (p j)+primitiveThetaPart RIGHT rho (p j)+primitiveThetaPart REST rho (p j))` | oui | non | oui, LEFT/RIGHT/REST nommes | oui |
| `riemannHypothesis_of_grammarTowerZeroFidelityObject` | `GrammarTowerZeroFidelityObject -> RiemannHypothesis` | oui, via l'objet | non | oui | terminal |

Les types complets sont imprimes par la section `Certification` du module FI. Les six
theoremes existants et les trois theoremes principaux FI ont tous exactement les axiomes
`[propext, Classical.choice, Quot.sound]`.

Corrections 10EF confirmees par les types :

```text
GENERIC_SHARED_CENTRAL_FACTOR = PROVED
UNIVERSAL_TAU51_TAU15_THEOREM = false
DIRICHLET_INDEX_LOST = false
DIRICHLET_INDEX_REMAINS_EXPLICIT = true
CONSTANT_REINDEXING_NO_GO = true
CENTRAL_PIVOT_WEIGHT_TRANSPORT = TARGET_STRENGTH
FULL_CENTRAL_FACTOR_NORM_BEAT_BLIND = false
```

La derniere ligne est necessaire parce que
`centralPivotCarrierFactor_norm` contient encore `norm (canonicalCarrier rho).source`.

## P1 - residual-zero-blind

Theoreme compile :

```lean
centralPivotResidualZeroBlind_is_target_strength :
  CentralPivotResidualZeroBlind ->
  forall rho : Complex, IsNontrivialZetaZero rho -> rho.re = 1 / 2
```

La preuve utilise l'API reelle `reflectConjZero`, specialise
`centralPivotResidualZeroBlind_iff_defect_zero_blind` en `n=1`, `s=0`, annule
`primeDirichletWeight 0 2 != 0`, puis compare les modules de
`localEdgeDefect rho 2`. La base exacte est

```text
p 3 / (p 2)^2 = 7/25,
```

strictement positive et differente de `1`. La reflexion donne
`Re(reflectConjZero rho)=1-Re rho`, d'ou `Re rho=1/2`.

```text
CLASSIFICATION = TARGET_STRENGTH / NO_GO
NOT_A_PRODUCER = true
```

Ce theoreme n'est consomme par aucune autre preuve de provenance du module.

## P2 - pivot canonique

`canonical_tau51_tau15_central_pivot_specialization` compile sans hypothese nouvelle. Son
type conserve simultanement :

```text
bloc = [5,7,11]
sigma = [-1,+1,-1]
incoming = tau51, edge index 2
outgoing = tau15, edge index 3
pivot = p 3 = 7
shared factor = source(rho) * towerCharacter 7 rho
incoming weight index = 2
outgoing weight index = 3
```

La preuve compose `sigmaPattern_iff_transitionPair`, le calcul canonique et les deux
factorisations d'incidence. Le resultat est une `IDENTITY / NONTERMINAL`, et non un theoreme
universel disant que toute instance generique de la factorisation est `tau51/tau15`.

## P3 - Chebyshev centre, deux bords

Definitions nouvelles, toutes a valeurs reelles :

```text
deltaLEFT rho n  = primitiveThetaPart LEFT rho (p(n+1)) - primitiveThetaPart LEFT rho (p n)
deltaRIGHT rho n = primitiveThetaPart RIGHT rho (p(n+1)) - primitiveThetaPart RIGHT rho (p n)
deltaREST rho n  = primitiveThetaPart REST rho (p(n+1)) - primitiveThetaPart REST rho (p n)
```

Theoreme compile :

```lean
centeredChebyshevGrammarMark_eq_labelled_zero_interval
  {n} (hn : 2 <= n) {rho : {z // IsNontrivialZetaZero z}}
  (hoff : rho.re != 1/2) :
  exists kL kR : Int,
    centeredChebyshevGrammarMark n kL kR = centeredChebyshevMarkCore n /\
    centeredChebyshevGrammarMark n kL kR =
      -deltaLEFT rho n - deltaRIGHT rho n - deltaREST rho n
      + (p(n+2)-p n)/2 + log(p(n+1)) - 3*(kL+kR)
```

La preuve emploie exactement les bords `n` et `n+1`, leur soustraction, le recentrage
`log(p(n+1))`, les deux lifts entiers reels, puis
`centeredChebyshevGrammarMark_eq_core`. Aucun `tsum` nouveau et aucune fusion LEFT+RIGHT.
Classification : `IDENTITY / NONTERMINAL`.

## P4 - audit du pont LEFT/RIGHT vers carrier

| CANDIDAT | EXACT SAME ZERO MEMBER? | EXACT SAME PRIME INDEX? | EXACT SAME HEIGHT? | BEFORE TSUM? | THEOREM OR ANALOGY? | SCOPE |
|---|---:|---:|---:|---:|---|---|
| `primitiveThetaPart` | LEFT/RIGHT sont etiquetes | non, argument reel seulement | oui dans la paire | oui | definition/theoremes Abel-Mobius, aucun pont carrier | true-zero-specific apres choix des primitives |
| `reflectedPairLeftPrimitive` / `Right` | oui, `rho` / `reflectConjZero rho` | non | oui | oui | theoreme de decomposition theta seulement | true-zero-specific |
| `reflectedRowCoeff` | oui | non | oui | oui | definition exacte de l'amplitude | true-zero-specific |
| `(canonicalCarrier rho).source` | oui | non | oui | oui | egal a `reflectedRowCoeff rho` par construction | true-zero-specific |
| `trueZeroCarrier rho n` | oui | oui | oui | oui | quotient de tour exact, sans primitive theta | true-zero-specific |
| `zeroPrimeStepContribution rho n k` | oui | oui, transition `p(n+k)->p(n+k+1)` | oui | oui | entree Perron exacte, aucun pont `primitiveThetaPart` membre par membre | true-zero-specific |
| `localEdgeChannelTerm (canonicalCarrier rho) s n` | oui | oui | oui | oui | carrier exact, aucun pont LEFT/RIGHT | true-zero-specific |
| `tableEntry` | oui via `zeroRows.get r` | oui via la colonne | oui via la ligne | oui | egalite exacte vers `zeroPrimeStepContribution` | true-zero-specific |
| preformat E032 | oui sur l'experience | oui | ordre par hauteur conserve | oui avant total | identite elementaire numerique, pas de theoreme prime-history vers chaque prefixe | experimental |
| `totalColumnBridge` | non, `tsum` sur tous les membres | oui | non | non | theoreme exact collectif | true-zero `tsum` |

La recherche `rg` sur tout le depot et `git log -S` sur l'historique ne trouve aucune
cooccurrence prouvee reliant un `primitiveThetaPart` membre par membre a
`localEdgeChannelTerm`, `canonicalCarrier`, `trueZeroCarrier` ou une `tableEntry`. E032 prouve
seulement numeriquement que la famille de prefixes permettrait de recuperer une ligne si ces
prefixes etaient fournis par l'histoire premiere.

Le premier type d'egalite requis pour construire la cellule commune est exactement :

```lean
forall (rho : {z : Complex // IsNontrivialZetaZero z}) (n : Nat),
  (((deltaLEFT rho n : Real) : Complex),
    ((deltaRIGHT rho n : Real) : Complex))
  =
  (localEdgeChannelTerm (canonicalCarrier rho) 0 n,
    localEdgeChannelTerm (canonicalCarrier (reflectConjZero rho)) 0 n)
```

Arguments : un membre vrai-zero `rho` et un indice d'arete `n`. Codomaine :
`Complex x Complex`. L'indice est identique des deux cotes, les deux membres reflechis sont
explicites, `s=0` est explicite, et l'egalite est avant `tsum`. Ce type est seulement rapporte
comme absent : il n'est ni defini comme champ de structure, ni suppose, ni utilise.

## P5-P6 - action des involutions

P4 etant absent, aucune vraie cellule commune P3/carrier n'a ete construite. Les quatre etats
complets demandes ne sont donc pas fabriques artificiellement et `PATH A/PATH B` ne sont pas
declares egaux.

La projection radiale terminale connue verifie generiquement

```text
R(d) = ((11/5)^(-d), (11/5)^(+d))
R(-d) = swap(R(d))
swap(swap(R(d))) = R(d)
```

mais cette covariance involutive est une infrastructure valable pour tout `rho`, pas une
provenance vrai-zero. Pour la relation complete du pivot :

| TEST | RESULTAT |
|---|---|
| additivity | non enoncable sans le pont P4 |
| homogeneity | non enoncable sans le pont P4 |
| multiplicativity under edge composition | non prouvee |
| affine offset | non prouve |
| double reversal | oui seulement pour la reflexion et le swap radial generiques |
| reflection covariance | oui seulement pour la projection radiale generique |
| edge-index dependence | explicite : indices `2` et `3` distincts |
| gamma dependence | presente dans les phases du carrier |
| radial-defect dependence | exacte dans les normes des facteurs de tour |

```text
PIVOT_RELATION_FORM = UNKNOWN
```

Le mot `LINEAR` n'est pas utilise comme classification.

## P7 - contre-modeles

`run_experiment.py` utilise uniquement les donnees du depot. Les cas
`0.6+14i`, `0.4+14i`, `0.7+21i`, `0.3+21i` donnent :

```text
terminal path covariance max error = 0
terminal product max error = 1.1102230246251565e-16
oriented fidelity holds = 0/4
residual zero blindness holds = 0/4
```

Donc la covariance radiale est une `GENERIC IDENTITY`; l'egalite orientee et
`CentralPivotResidualZeroBlind` sont `TARGET_STRENGTH`. Les 100 hauteurs connues, utilisees
uniquement a `beta=1/2` comme controle d'implementation, donnent erreur de covariance et gap
oriente nuls.

Les valeurs `deltaLEFT`, `deltaRIGHT`, `deltaREST` restent `null` dans les resultats : les
inventer numeriquement aurait masque precisement le pont P4 absent.

## P8 - plan dynamique

Le battement n'est pas reactive. Le pivot local echoue d'abord au raccord statique P4 ; une
propagation entre hauteurs ne repare pas ce type manquant. `DYNAMIC_PLAN_B_USED = false`.

## Conclusion

```text
P1_RESIDUAL_ZERO_BLIND_CLASSIFICATION = TARGET_STRENGTH / NO_GO
P2_CANONICAL_TAU_PIVOT_SPECIALIZATION = PROVED IDENTITY / NONTERMINAL
P3_CHEBYSHEV_LABELLED_ZERO_INTERVAL_IDENTITY = PROVED IDENTITY / NONTERMINAL
P4_LEFT_RIGHT_TO_CARRIER_BRIDGE = NOT_FOUND
P5_PIVOT_REFLECTION_ACTION = NOT_CONSTRUCTED (P4 missing)
P6_PIVOT_RELATION_FORM = UNKNOWN
P7_COUNTERMODELS = GENERIC radial covariance; target-strength equalities rejected off-line
P8_DYNAMIC_PLAN_B_USED_OR_NOT = NOT_USED
TERMINAL_LOCK_COUNT = 1
NEW_TERMINAL_SOCKET_CREATED = false
ORIENTED_FIDELITY_DERIVED = false
RIEMANN_HYPOTHESIS_PROVED = false
```
