# CERTIFICATION — RÉPARATION CIBLÉE DE `52aa6326`

État à la fin de cette passe. **Réparation partielle : items 1, 2, 3, 7 traités ; 4, 5, 6, 8–14 non traités.**

```text
SEMANTIC_MASTER_SHA_INITIAL = SEMANTIC_MASTER_SHA_FINAL = b3c3bdb9cf1faeca729c80dfd4c9775ed60f7a2f
SEMANTIC_MASTER_CHANGED=false
MATH_MASTER_CHANGED=false   (version amont conservée telle quelle à chaque fusion)

SORRY_COUNT=0
ADMIT_COUNT=0
NEW_AXIOMS=0
AXIOMS=[propext, Classical.choice, Quot.sound]   (42 déclarations auditées)
FULL_BUILD=GREEN (RhGapCriterion + RiemannHypothesisProof)
RIEMANN_HYPOTHESIS_STATUS=NOT_PROVED
```

## Deux affirmations antérieures RÉTRACTÉES

### R1 — « `PrimeHistoryFromZeros` non définissable sous Mathlib » — FAUX

Le canal existe, prouvé et inconditionnel, dans le corpus :

```text
RhGap.smoothedZeroFormula        : ∑' ρ : {ρ // IsNontrivialZetaZero ρ}, nontrivialZeroResidueTerm x ρ
RhGap.smoothed_riemann_explicit_formula
RhGap.psiRecoveredFromZeros / _eq_psi
RhGap.PiMangoldtFromZeros / _eq_PiMangoldt
RhGap.zerosPrimeCount     + zeros_prime_count_eq_prime_count      : = piCount
RhGap.zerosPrimePosition  + zeros_prime_positions_eq_prime_positions : = p
RhGap.zerosPrimeGap       + zeros_prime_gaps_eq_prime_gaps        : = gnat
```

toutes sur `[propext, Classical.choice, Quot.sound]`. Réexposé dans
`RiemannHypothesisProof/PrimeHistoryFromZeros.lean` sous les noms du maître, sans façade.

```text
ENCZ_EXISTING_ZERO_CHANNEL_REUSED=true
ENCZ_EQ_M_REEXPOSED=true
SECTION_17_STATUS=PROVED
```

### R2 — les contacts forcés à `k = 0` — NUMÉRIQUEMENT FAUX

`52aa6326` posait `LeftContactForZero rho _stage = exp(arctan(Γ/Β)/Γ)`, soit l'occurrence `k=0`.
Contrôle contre `docs/RH_EXPERIMENTS.md` §7 :

```text
        k=0 (52aa)     référence
Z1       1.114748      2.711958785357
Z2       1.076366      4.797132274455
Z3       1.063968      6.175152195952
Z4       1.052416     10.203703046819
```

Les contacts sont désormais `RhGap.tangentContact` / `RhGap.tangentStageRight`, avec l'indice
d'occurrence conservé. Aux occurrences conservées `k = 4, 10, 14, 22`, `stage = 1` :

```text
CONTACT_REGRESSION_Z1_Z4=PASS   (erreur relative max 1.3e-13 sur L et R)
PRINCIPAL_BRANCH_CONTACT_REWRITE_PRESENT=false
```

L'inversion réutilise `RhGap.e44RecoveredGamma_tangentStage`,
`RhGap.tangentStage_satisfies_E44TangentEliminatedLaw` et `RhGap.e44TangentRecoveredBeta_eq`.

```text
NO_INVERSION_BY_CONSTRUCTION=true
```

## Items traités

```text
1  CriticalObligations : C0_consumed, la qualification C0–C4 et l'analyse du sélecteur
   artificiel sont retirées ; le raccourci ZeroGrammar dé-dupliqué.        FAIT (partiel)
2  Objets zêta canoniques : ZeroTrivial := RhGap.IsTrivialZetaZero,
   ZeroNonTrivial := RhGap.IsNontrivialZetaZero,
   MultiplicityForZero := RhGap.zetaZeroMultiplicity, équivalences par rfl.
   Confinement dans la bande et hauteur non nulle sont des THÉORÈMES.       FAIT
     ZERO_NONTRIVIAL_PARALLEL_DEFINITION=false
     ZERO_TRIVIAL_PARALLEL_DEFINITION=false
     MULTIPLICITY_PARALLEL_DEFINITION=false
3  Contacts canoniques + régression Z1–Z4.                                  FAIT
7  EncZ = M réexposé.                                                       FAIT
   PrimeAtIndex := RhGap.p, PrimeCount := RhGap.piCount.                    FAIT
```

## Items NON traités — état exact

```text
4  CenterForZero est encore `TowerContactWithAlgebraicAxis + 1`, avec
   TowerContactWithAlgebraicAxis = PrimeCount ⌊L⌋.
     CENTER_IS_GEOMETRIC_AXIS_POSITION=false
     CENTER_IS_NAT_PRIME_INDEX=true
     LEFT_CONTACT_PRIMECOUNT_SELECTOR_PRESENT=true
5  GZ : ZeroGrammar.lean reste le modèle simplifié ; `RhGap.zeroConstellationGrammarBlockOf`
   n'est pas réutilisé.        GZ_CANONICAL_OBJECT_REUSED=false
                               TOY_ZERO_GRAMMAR_PRESENT=true
                               ZERO_FAMILY_EQUALS_QUARTET=true
6  M : `RhGap.completeGrammarBlockOf` n'est pas réutilisé.
                               M_CANONICAL_COMPLETE_GRAMMAR_REUSED=false
                               TOY_PRIME_GRAMMAR_PRESENT=true
8  VonMangoldtRelationDetermines* restent des `rfl`.
9  HARMONIC_TOWER_NOT_ALIAS_ONLY=false ; towerCharacter non réutilisé.
10 NON_COMPENSATION_FULL_SCOPE=false (portée contacts + ZeroGrammar seulement).
11 ZeroPrimeGrammarCorrespondenceExact non composé ;
   NonCentralFunctionalMirrorContradictsPrimeGrammar NON PRODUIT.
12 NonCentralContactDeformationContradictsPrimeHistory NON PRODUIT.
13 BorderRelationForZeroTrivial et les quatre théorèmes §3.1 absents.
14 FIRST_RETURN_EXISTENCE_PROVED=false (hypothèse `∃ m` laissée au caller) ;
   FIRST_RETURN_STAGES_BOUND=false.
```

## IMPLEMENTATION_FIDELITY_FAILURE — fixation de l'occurrence canonique

L'API du maître est `ContactPairForZero rho stage`. L'implémentation fidèle est
`ContactPairForZero rho contactIndex stage`, car forcer `k = 0` est réfuté par la régression.

Type canonique disponible :

```lean
RhGap.trueZeroTangentContact :
  {z : ℂ // RhGap.IsNontrivialZetaZero z} → ℤ → ℝ
```

Type attendu par le maître :

```lean
ContactPairForZero : ℂ → ℕ → ℝ × ℝ
```

Aucun théorème du corpus ne fournit l'application `zéro ↦ occurrence canonique` : les indices
`4, 10, 14, 22` figurent dans `docs/RH_EXPERIMENTS.md` §17 comme **données conservées**
(« indices de branche/stage »), pas comme loi dérivée. L'occurrence est donc portée
explicitement, et la fixer reste ouvert. Ce n'est pas converti en verrou mathématique.
