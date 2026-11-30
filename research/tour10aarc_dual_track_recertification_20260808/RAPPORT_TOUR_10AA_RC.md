# RAPPORT — TOUR 10AA-RC
## RECERTIFICATION CORRECTIVE + PROGRESSION SCIENTIFIQUE DOUBLE PISTE

Date : 2026-08-08
Autorités lues intégralement et dans l'ordre : `docs/RH_STRATEGIE_SEMANTIQUE.md` (dont §12),
`docs/RH_STRATEGIE_MATHEMATIQUE.md` (dont §24), `CLAUDE.md` (dont §13), puis les modules Lean.

---

# 0. ÉTAT GIT

```text
STARTING_MAIN_SHA = beffbe0333d05cb1dd972d236b2e6e5c8d92c5b7
REMOTE_MAIN_SHA   = beffbe0333d05cb1dd972d236b2e6e5c8d92c5b7   (au départ)
LOCAL_REMOTE_MATCH = true
BRANCH = main (unique, aucune branche parallèle créée)
```

Le HEAD distant était en avance de trois commits sur le local au démarrage
(`b7aae7ee`, `df6440e4`, `beffbe03`). Ils ont été audités : ils ne modifient que les trois
documents d'autorité et instituent précisément la présente mission. Aucune contradiction.
`git pull --ff-only` appliqué, aucun rebase, aucun force.

```text
FROZEN_ACQUIS_REOPENED = false
ZERO_GRAMMAR_STATUS = CLOSED
PRIME_GRAMMAR_STATUS = CLOSED
EXACT_BRIDGE_STATUS = CLOSED
CRITICAL_LINE_INFORMATION_IN_EXACT_PARTNERSHIP = CLOSED
BOUNDED_TO_GLOBAL_STATUS = CLOSED
```

Aucun des cinq blocs n'a été réaudité, rejoué, diminué ni transformé en verrou.

---

# 1. VALIDATION FORMELLE GLOBALE

```text
SORRY      = 0     (grep sur tout RhGapCriterion/, hors backticks de documentation)
ADMIT      = 0     (idem ; les occurrences trouvées sont du texte de commentaire)
NEW_AXIOMS = 0     (aucune déclaration `axiom` dans le dépôt)
```

Compilations exécutées ce tour :

| cible | jobs | résultat |
|---|---|---|
| `RhGapCriterion.Round26B4PrimeGapExactMellinCancellation` | 8706 | succès |
| `Round26B4ConstellationReflectionInvolution` + `PrimeDeterminedZeroCompleteGrammar` + `ZeroPrimeIntruderExclusion` + `Round26B4ReflectedPairLabelledTransport` + `RhGapCriterion` | 8833 | succès |

`#print axioms` sur les onze théorèmes terminaux des deux pistes : **tous**
`[propext, Classical.choice, Quot.sound]`, aucun autre axiome.

Aucune modification Lean n'a été effectuée ce tour. Les seuls fichiers ajoutés sont
le protocole numérique, son script et ses résultats, sous
`research/tour10aarc_dual_track_recertification_20260808/`.

---

# 2. TRACK-A — RECONSTRUCTION ET RECERTIFICATION ÉNERGÉTIQUE

## 2.1 Résultat principal de TRACK-A

**La chaîne énergétique n'est pas une route fermée. Elle est, dans le dépôt d'aujourd'hui,
une implication ENTIÈREMENT COMPILÉE, inconditionnelle, dont la seule entrée non démontrée
est un énoncé purement élémentaire du côté des nombres premiers.**

```text
PrimeGapExactMellinSubexponential                     [NON PROUVÉ — le verrou]
  --(subexponential_thetaMellin_of_primeGapExact)-->
Subexponential thetaMellinLocalEnergy
  --(subexponential_scale_four_iff_subexponential_thetaMellin, ↔)-->
Subexponential thetaScaleFourMellinEnergy
  --(riemann_hypothesis_from_scale_four_subexponential)-->
RiemannHypothesis
```

Toutes les flèches sont compilées, sans hypothèse résiduelle, axiomes propres.

## 2.2 Audit des affirmations négatives historiques

Chaque affirmation a été reprise à partir de sa SIGNATURE Lean, pas de son commentaire.

### A. « annulation impossible » / « aucune annulation entre écarts » (Tour 10Y, verdict D)

```text
ORIGINAL_THEOREM = primeGapExactMellinTerm_nonneg
ORIGINAL_FILE    = RhGapCriterion/Round26B4PrimeGapExactMellinCancellation.lean:192
EXACT_SIGNATURE  = (m : ℕ) : 0 ≤ primeGapExactMellinTerm m
EXACT_ASSUMPTIONS = aucune
EXACT_CONCLUSION  = chaque terme d'écart premier est ≥ 0

SEMANTIC_STEP_IT_WAS_SUPPOSED_TO_IMPLEMENT = contrôle collectif de la taille de
  l'énergie de Mellin depuis l'histoire première

ZERO_GRAMMAR_ACTUALLY_PRESENT        = false
PRIME_GRAMMAR_ACTUALLY_PRESENT       = true  (p, gnat, chebyshevθ)
EXACT_BRIDGE_ACTUALLY_PRESENT        = false
WHOLE_CONSTELLATION_ACTUALLY_PRESENT = false

INFORMATION_PRESERVED = tous les signes de l'histoire première ; aucune valeur absolue
INFORMATION_LOST      = aucune (c'est une identité, `thetaLocalEnergy_prime_gap_exact`)

OLD_INTERPRETATION = « aucune annulation inter-écart n'existe ⇒ la route est fermée
                      négativement » (verdict D)
WHAT_THE_THEOREM_ACTUALLY_PROVES = la somme du verrou est une somme de termes positifs.

REVALIDATION_REQUIRED = OUI, ET EFFECTUÉE.
```

**Rectification.** La positivité de chaque terme ne ferme rien. Elle DÉPLACE la question :
la sous-exponentialité ne peut pas venir d'une annulation, elle doit venir d'un contrôle de
TAILLE. C'est une réorientation, pas une impossibilité. La positivité est de surcroît une
propriété favorable : elle rend `primeGapExactMellinEnergy 1 M` monotone en `M` et fournit
`primeGapExactMellinTerm_lower_bound`, qui isole exactement la quantité arithmétique à
contrôler — la déviation de `θ(p m)` par rapport au milieu de l'écart, pondérée par
`g_m / p(m+1)²`.

```text
STATUT AVANT = ROUTE_CLOSED / verdict D
STATUT APRÈS = PROVED_POSITIVE_STRUCTURAL_RESULT
               (le théorème reste intégralement valide ; sa lecture stratégique
                négative est RETIRÉE — aucun théorème Lean ne la porte)
```

### B. « scale-four sans gain d'exposant »

```text
ORIGINAL_THEOREM = subexponential_scale_four_iff_subexponential_thetaMellin
ORIGINAL_FILE    = RhGapCriterion/Round26M58ScaleFourEquivalence.lean:236
EXACT_SIGNATURE  = Subexponential thetaScaleFourMellinEnergy
                     ↔ Subexponential thetaMellinLocalEnergy
EXACT_ASSUMPTIONS = aucune
```

`WHAT_THE_THEOREM_ACTUALLY_PROVES` : les deux sous-exponentialités sont équivalentes.
Il interdit exactement une chose : espérer que la formulation scale-four soit une hypothèse
STRICTEMENT PLUS FAIBLE. Il n'interdit pas d'utiliser l'identité bilinéaire scale-four comme
lieu de la démonstration.
`STATUT = NEGATIVE_GUARD, portée exacte, correctement scopé.`

### C. « cobord sans effet »

```text
ORIGINAL_THEOREM = grammar_coboundary_does_not_break_subexponentiality
ORIGINAL_FILE    = RhGapCriterion/TransformDecomposition.lean:215
EXACT_CONCLUSION = ∀ N, |Σ (innovation n + (φ(n+1) − φ n))| ≤ G N + 1
```

**Rectification de lecture.** Malgré son nom, ce théorème est un résultat **POSITIF** de
préservation : ajouter un cobord borné coûte au plus `+1` et ne détruit pas la
sous-exponentialité. Il autorise le passage au cobord ; il ne l'interdit pas.
`STATUT = AUXILIARY POSITIF. La lecture « inerte » est RETIRÉE.`

### D. « l'énergie ne sépare pas » (voix / modes zéro)

```text
ORIGINAL_THEOREM = grammarZeroModeEnergy_cannot_separate_conjugate_zeros
ORIGINAL_FILE    = RhGapCriterion/Round26B4VoiceIdentityAnchor.lean:173
EXACT_CONCLUSION = ... ∧ ∀ v U, grammarZeroModeEnergy (conj ρ) v U
                                  = grammarZeroModeEnergy ρ v U
```

**Rectification importante.** L'involution en jeu est la CONJUGAISON `ρ ↦ conj ρ`, et
`Re (conj ρ) = Re ρ`. Une cécité à la conjugaison ne dit donc **rien** sur une cécité à la
ligne critique : les deux zéros comparés ont la même partie réelle. L'involution pertinente
pour la ligne critique est la RÉFLEXION `ρ ↦ 1 − conj ρ`, qui n'apparaît pas dans la
conclusion de ce théorème.
`STATUT = IMPLEMENTATION_LIMIT sur la conjugaison seule. Toute lecture de ce théorème
comme cécité de l'énergie à la ligne critique est RETIRÉE : sa conclusion ne la porte pas.`

### E. « la coordonnée globale ne borne pas l'énergie »

```text
ORIGINAL_THEOREM = globalCoord_does_not_bound_sectorEnergy
ORIGINAL_FILE    = RhGapCriterion/Round26M58GrammarSectorVacuity.lean:160
EXACT_CONCLUSION = ∀ c M, ∃ v, sectorGlobalCoord v = c ∧ M ≤ grammarResidueEnergy v
```
`STATUT = IMPLEMENTATION_LIMIT de cette coordonnée précise. Aucune portée au-delà.`

### F. « REST restaure » — `not_reflectedPairRestNonRestoration`

```text
ORIGINAL_FILE   = RhGapCriterion/Round26B4ReflectedPairLabelledTransport.lean:979
EXACT_SIGNATURE = {ρ} (hoff : Re ρ ≠ 1/2) : ¬ ReflectedPairRestNonRestoration ρ
```
Portée exacte : la décomposition `LEFT + RIGHT + REST` de `chebyshevθ` se recompose
toujours. `STATUT = LOCAL_NEGATIVE_GUARD dans sa portée exacte (confirmé, inchangé).`
Il ne ferme aucune énergie, aucun ordre, aucune grammaire absents de sa conclusion.

### G. « Complex.re bloque »

```text
ORIGINAL_THEOREM = complex_re_not_injective
EXACT_SIGNATURE  = ¬ Function.Injective Complex.re
```
Énoncé **général** sur `Complex.re`, sans aucun objet de la chaîne dans sa signature.
Conformément à la mission §13.B, il ne peut pas établir que la séparation pertinente de NOS
objets disparaît. `STATUT = LOCAL_NEGATIVE_GUARD ; toute promotion en obstruction de la
chaîne est RETIRÉE.`

Constat corrélatif, en faveur de la chaîne : `reflectedPair_psi_separated`
(`:834`) prouve, **en consommant réellement `hoff`**, l'existence d'un entier `n ≥ 2` où les
deux composantes réfléchies diffèrent. La sensibilité au membre hors ligne existe donc bien
dans le dépôt, au niveau `psi` complexe. L'obligation restante exacte est
`ReflectedPairRealPsiSeparation` (`:893`) — **non prouvée, et utilisée comme hypothèse par
aucun théorème.**

## 2.3 Ce que TRACK-A n'a PAS pu établir

Aucune identité énergétique nouvelle issue des grammaires + pont n'a été construite ce tour.
La chaîne énergétique compilée **n'utilise ni la grammaire des constellations, ni le pont
exact** : elle est purement côté premiers. C'est un fait de signature, rapporté tel quel.

```text
ENERGY_CHAIN_FROM_STABILIZED_GRAMMARS   = NON (chaîne purement côté premiers)
ENERGY_CHAIN_USES_EXACT_BRIDGE          = NON
ENERGY_CHAIN_WHOLE_CONSTELLATION_CARRIER = OUI pour la CONCLUSION
   (`RiemannHypothesis`, ∀ρ, prouvée sans isoler aucun zéro)
```

Ce n'est pas une violation de la primauté sémantique : la stratégie sémantique pose
précisément que l'histoire première détermine la constellation entière. Une entrée côté
premiers ayant pour sortie une propriété de toute la constellation est exactement la forme
attendue.

---

# 3. CONTRÔLE DÉTERMINISTE CHIFFRÉ SUR DONNÉES RÉELLES

Protocole **pré-enregistré avant exécution** :
`research/tour10aarc_dual_track_recertification_20260808/NUMERIC_PROTOCOL_PREREGISTERED.md`
(un amendement, écrit également avant exécution, fixe les plages de quadrature ; il fixe des
bornes, il n'en sélectionne aucune au vu d'un résultat).

```text
REAL_WORLD_DATA_USED = true   (vrais nombres premiers, crible déterministe)
FIXED_INPUT_RANGE    = p m, m ∈ [1, 20000],  p 20000 = 224743
PRECISION            = mpmath dps = 50
TOLERANCE            = 1e-12 relatif (C1, C4) ; exact (C2, C3)
RANDOMNESS_USED             = false
STATISTICAL_INFERENCE_USED  = false
REPRODUCED_RUNS      = 2, sorties identiques octet à octet
SHA256(résultats)    = 1c84a76a1d6aae10a9dfa958373c62fd192efbe4b378c2cc0553fe323059f64f
REPRODUCTION_COMMAND =
  ./venv/bin/python research/tour10aarc_dual_track_recertification_20260808/numeric_control.py
```

## 3.1 Valeurs exactes obtenues

| id | théorème Lean | mesure | attendu | résultat |
|----|---------------|--------|---------|----------|
| C1 | `thetaLocalEnergy_prime_gap_exact` | erreur relative max = **6.4259329e-47** (argmax m = 1779) | ≤ 1e-12 | **PASS** |
| C2 | `primeGapExactMellinTerm_nonneg` | termes négatifs = **0** sur 19999 | 0 | **PASS** |
| C3 | `primeGapExactMellinTerm_lower_bound` | violations = **0** ; marge minimale = **6.0842288e-11** (m = 18967) | 0 | **PASS** |
| C4 | `theta_mellin_prime_bracket_exact` | erreurs relatives **1.26e-49**, **8.81e-48**, **3.23e-46** sur (1,50), (100,400), (1000,1500) | ≤ 1e-12 | **PASS** |

Valeurs brutes de C4 (identité de Chasles, somme finie contre quadrature indépendante) :

```text
(1,50)      Σ termes = 6.8606837289689497802   ∫ = 6.8606837289689497802
(100,400)   Σ termes = 2.820221460348030272    ∫ = 2.820221460348030272
(1000,1500) Σ termes = 0.76462454421650869083  ∫ = 0.76462454421650869083
```

```text
LEAN_AND_NUMERIC_RESULTS_AGREE = true
FINAL_STATUS = l'implémentation réelle du chaînon TRACK-A est certifiée conforme
               à ses preuves Lean. AUCUNE conclusion sur RH n'en est tirée.
```

## 3.2 Mesure M1 — la quantité du verrou (mesure pure, aucune conclusion)

`primeGapExactMellinEnergy 1 M`, avec `U = log(p M)` :

| M | p M | U | E(1,M) | E / U | E / p M |
|---|-----|---|--------|-------|---------|
| 10 | 31 | 3.4340 | 3.16695240227462 | 0.9222 | 1.02e-1 |
| 100 | 547 | 6.3044 | 8.41911457165918 | 1.3354 | 1.54e-2 |
| 1000 | 7927 | 8.9780 | 12.9452021817729 | 1.4419 | 1.63e-3 |
| 5000 | 48619 | 10.7918 | 15.7093391433229 | 1.4557 | 3.23e-4 |
| 10000 | 104743 | 11.5593 | 16.7585069945972 | 1.4498 | 1.60e-4 |
| 20000 | 224743 | 12.3227 | 17.8192458656596 | 1.4460 | 7.93e-5 |

**Lecture, strictement bornée.** Sur la plage figée, `E(1,M)/U` est stable autour de
`1.45` à partir de `M = 1000`. Sur ce domaine, la quantité du verrou croît donc environ
**linéairement en `U`**, alors que `PrimeGapExactMellinSubexponential` demande seulement
`E ≤ C_ε e^{εU}`.

**Ce que cela n'est pas.** Ce n'est ni une preuve, ni une réfutation, ni un argument de
tendance, ni une extrapolation. `PrimeGapExactMellinSubexponential` est universelle en `ε`
et en `U` ; aucun domaine fini ne peut la décider. La mesure établit un seul fait :
**sur les données réelles testées, rien ne contredit le verrou**, et sa forme observée est
celle que la théorie classique associe à la ligne critique. C'est une information de
plausibilité au sens de `RH_STRATEGIE_SEMANTIQUE.md` §8.7, jamais une prémisse.

---

# 4. TRACK-B — PROGRESSION DIRECTE DEPUIS GRAMMAIRES + PONT

```text
GRAPH_STARTED_FROM_PRIME_GRAMMAR = true
GRAPH_STARTED_FROM_ZERO_GRAMMAR  = true
GRAPH_STARTED_FROM_EXACT_BRIDGE  = true
LOCK_A_USED_AS_PREMISE = false
LOCK_B_USED_AS_PREMISE = false
```

Ni `LOCK-A` ni `LOCK-B` de 10AA-R n'ont servi de point de départ ; aucune de leurs
formulations narratives n'est reprise.

## 4.1 Le graphe réel, reconstruit depuis les blocs fermés

Composition effective des deux directions figées, telle qu'elle est compilée :

```text
(piCount, p, gnat)                                    grammaire première canonique
   │  IsPrimeDeterminedZetaContinuation F
   │  primes_determine_zeta_meromorphic_continuation :  F = ζ sur ℂ∖{1}
   ▼
primeDeterminedZeroSource F
   │  primeDeterminedZeroSource_eq_canonical
   ▼
canonicalZetaZeroSource                               source complète des zéros
   │  zeroConstellationGrammarBlockOf   (15 champs, toute la constellation)
   ▼
grammaire complète des constellations
   │  encodeZeroGrammar  (via sourcePrimeCount / sourcePrimePosition / sourcePrimeGap)
   ▼
completeGrammarBlockOf piCount p gnat n k             = LE POINT DE DÉPART
```

Théorème terminal de cette composition, déjà compilé :
`capture_compatible_with_prime_determined_zero_grammar (F) (hF) (n k) :
 encodeZeroGrammar (primeDeterminedZeroSource F) n k = completeGrammarBlockOf piCount p gnat n k`.

**Fait structurel vérifié (ce n'est pas un nouveau théorème, c'est une lecture de
signatures).** Le tour complet du partenariat revient exactement à son objet de départ.
Chaque flèche est une égalité entre deux DESCRIPTIONS d'un seul et même objet, transportée
par `congrArg` depuis `primeDeterminedZeroSource_eq_canonical` et
`zero_reconstructed_any_count_position_gap_object_eq`.

Conséquence, énoncée sans sur-portée : **toute proposition obtenue en composant uniquement
les flèches du partenariat figé est une proposition sur `completeGrammarBlockOf piCount p gnat`,
c'est-à-dire sur le seul côté premier.** Pour atteindre la sortie ligne critique, il faut
faire entrer une proposition qui n'est pas invariante le long de cette boucle.

Ce constat **ne diminue en rien** les blocs figés et ne rouvre aucune question fermée :
l'information de ligne critique est bien dans `ZeroSource` — `zeroMemberState_eq_five_iff_off_critical_line`
la lit explicitement — et REGISTRE F reste `CLOSED`. Le point est différent et purement
factuel : le COMPOSITE ci-dessus passe par `encodeZeroGrammar`, qui se factorise à travers
le triplet `(sourcePrimeCount, sourcePrimePosition, sourcePrimeGap)`. La garde de précision
déjà écrite au REGISTRE F §8 dit exactement cela.

## 4.2 Énumération exhaustive des entrées compilées vers `RiemannHypothesis`

Méthode : recherche de tous les théorèmes du corpus dont la conclusion est
`RiemannHypothesis`, puis remontée de chaque hypothèse.

| # | théorème | hypothèse d'entrée | statut de l'entrée |
|---|----------|--------------------|--------------------|
| 1 | `riemann_hypothesis_from_left_half_bound` | `∀ρ, Re ρ ≤ 1/2` | moitié de RH — **EXIT_EQUIVALENT** |
| 2 | `riemann_hypothesis_of_annular_accumulation` | `∀ρ, ProjectedAnnularScaleFourAccumulation ρ 0` | `projected_annular_accumulation_iff_re_le_half` est un **↔ compilé** avec `Re ρ ≤ 1/2` — **EXIT_EQUIVALENT**, porteur individuel |
| 3 | `riemann_hypothesis_from_scale_four_subexponential` | `Subexponential thetaScaleFourMellinEnergy` | **↔ compilé** avec #4 |
| 4 | `riemann_hypothesis_from_thetaMellin_subexponential` | `Subexponential thetaMellinLocalEnergy` | **↔ compilé** avec #3 |
| 5 | `riemann_hypothesis_from_prime_gap_exact_mellin_subexponential` | `PrimeGapExactMellinSubexponential` | implication **→** seule vers #4 ; aucun ↔ compilé — **OPEN** |

**Résultat TRACK-B.** Après élimination des entrées équivalentes à la sortie (1, 2) et
regroupement des entrées reliées par un `↔` compilé (3 ≡ 4, et 5 → 4), il subsiste
**exactement une** entrée ouverte dans tout le corpus compilé.

## 4.3 Candidats de verrou REFUSÉS

**CANDIDAT REFUSÉ — « égalité de comptage de hauteurs sur `heightConstellation` ».**
`card_image_zeroHeight_eq_iff_critical_line (T)` est un `↔` compilé avec la ligne critique
bornée, et `all_height_card_equal_iff_global_critical_line` un `↔` compilé avec RH globale.
Ce candidat est donc la SORTIE renommée. `RH_STRATEGIE_MATHEMATIQUE.md` §20 l'interdit
explicitement comme verrou intermédiaire.
`STATUT = EXIT_EQUIVALENT, pas un verrou.` (Ceci corrige le verdict C du Tour 10W-R, qui
avait nommé cette égalité « énoncé manquant ».)

**CANDIDAT REFUSÉ — `ReflectedPairRealPsiSeparation`.** Porteur = une paire réfléchie, pas
la constellation entière. `CLAUDE.md` §13.4 : un objet individuel ou une paire peut fournir
un lemme, jamais le porteur terminal.
`STATUT = obligation ouverte d'une implémentation, pas un verrou collectif certifié.`

**CANDIDAT REFUSÉ — `LOCK-A` de 10AA-R (« le pont détermine mais ne contraint pas »).**
Aucun théorème Lean ne porte cet énoncé. Le fait que
`prime_determined_any_zero_source_object_eq` soit `congrArg G (...)` est un fait de preuve,
non un théorème d'absence de contrainte. `STATUT = NON CERTIFIÉ, non réintroduit.`
Le fait structurel du §4.1 ci-dessus le REMPLACE par un énoncé vérifiable et borné, qui ne
prétend rien sur « déterminer versus contraindre ».

**CANDIDAT REFUSÉ — `LOCK-B` de 10AA-R (« il faut une fonctionnelle membre-sensible »).**
Aucun théorème Lean ne porte cette nécessité. De plus `reflectedPair_psi_separated` fournit
déjà une sensibilité au membre. `STATUT = NON CERTIFIÉ, non réintroduit.`

## 4.4 VERROU CERTIFIÉ — dossier complet §15

```text
LOCK_ID = LOCK-10AARC-E1

SEMANTIC_STEP = « la contrainte collective portée par l'histoire première contrôle la
  taille de l'écart de la constellation entière à la ligne critique »
  (SEMANTIQUE §2 objet unique, §4.3 détermination, §4.8 clôture globale)

EXACT_MATHEMATICAL_STATEMENT =
  PrimeGapExactMellinSubexponential :=
    ∀ ε > 0, ∃ C > 0, ∀ U ≥ 0,
      primeGapExactMellinEnergy 1 ⌈2·exp U⌉₊ ≤ C · exp (ε·U)
  fichier : RhGapCriterion/Round26B4PrimeGapExactMellinCancellation.lean:355

WHOLE_CONSTELLATION_CARRIER = true
  La conclusion aval est `RiemannHypothesis` (∀ ρ), obtenue sans isoler aucun zéro et
  sans preuve zéro-par-zéro. L'énoncé du verrou est côté premiers, ce qui est exactement
  la forme prescrite par la stratégie sémantique : l'histoire première détermine la
  constellation entière.

IMMEDIATE_UPSTREAM (tout compilé, axiomes propres) :
  thetaLocalEnergy_prime_gap_exact          identité exacte, sans perte de signe
  primeGapExactMellinTerm_nonneg            positivité de chaque terme
  primeGapExactMellinTerm_lower_bound       minoration par l'erreur au point milieu
  theta_mellin_prime_bracket_exact          recomposition exacte de Chasles
  thetaMellinLocalEnergy_le_primeGapExactMellinEnergy   domination de la fenêtre dyadique

IMMEDIATE_DOWNSTREAM (tout compilé, axiomes propres) :
  subexponential_thetaMellin_of_primeGapExact
  subexponential_scale_four_iff_subexponential_thetaMellin
  riemann_hypothesis_from_scale_four_subexponential
  riemann_hypothesis_from_prime_gap_exact_mellin_subexponential
  puis bounded_critical_line_gives_global pour la clôture globale (déjà fermée)

WHY_UPSTREAM_DOES_NOT_ALREADY_CLOSE =
  L'amont fournit une IDENTITÉ (`= primeGapExactMellinTerm m`) et une MINORATION
  (`lower_bound`). Aucun des deux n'est une MAJORATION uniforme en `M`. Le seul
  majorant présent dans le dépôt, `thetaMellinLocalEnergy_le_exp_bound`, est
  exponentiel et donc trop faible pour `Subexponential`. La distinction identité /
  borne inférieure / borne supérieure a été vérifiée sur signatures (§24.3 point 5).

WHY_DOWNSTREAM_DOES_NOT_ALREADY_SUPPLY =
  L'aval consomme le verrou, il ne le produit pas. Aucun théorème du dépôt ne conclut
  `PrimeGapExactMellinSubexponential` — vérifié par recherche sur le nom dans tout le
  corpus : la constante n'apparaît qu'en position d'hypothèse.

CURRENT_CORPUS_SEARCH   = 10283 fichiers .lean sous formalization/rh_gap_criterion
HISTORICAL_INDEX_SEARCH = index de complétude du Tour 10W-R (MATHEMATIQUE §16), réutilisé
                          et non refait, conformément à §16 règle 1
TARGETED_HISTORY_SEARCH = recherche par conclusion `: RiemannHypothesis` sur tout le
                          corpus (5 résultats, tous instruits au §4.2)
EXISTING_OBJECTS_CHECKED = primeGapExactMellinEnergy, thetaMellinLocalEnergy,
                           thetaScaleFourMellinEnergy, ProjectedAnnularScaleFourAccumulation,
                           WindowRemainderNonCancellation, ReflectedPairRealPsiSeparation

WHY_NOT_ALREADY_PROVED =
  Une majoration sous-exponentielle de `∫₃^X (θ(t)−t)²/t² dt` exige un contrôle de
  `θ(x) − x` plus fort que tout ce qui est disponible sans RH. Le dépôt ne contient
  aucune borne inconditionnelle sur `θ(x) − x` de force suffisante, et Mathlib n'expose
  pas de PNT quantitatif (constat déjà enregistré au Tour 10R).

WHY_NOT_MERE_IMPLEMENTATION_LIMIT =
  Ce n'est pas la limite d'un encodeur, d'une projection ou d'une représentation.
  L'énoncé est une inégalité analytique sur des objets élémentaires (`p`, `chebyshevθ`)
  dont l'identité amont est EXACTE et vérifiée numériquement à 1e-47. Rien n'est perdu
  entre l'objet et l'énoncé.

WHY_NOT_JUST_A_RENAMED_OUTPUT =
  Aucun `↔` avec RH n'est compilé pour cet énoncé — seulement `→` (contrairement aux
  candidats 1 et 2 du §4.2, écartés pour cette raison précise). Son vocabulaire
  (`p`, `chebyshevθ`, somme finie) est disjoint de celui de la sortie (`IsNontrivialZetaZero`,
  `Re ρ`). Il reste vrai, conformément à MATHEMATIQUE §24.1 point F et à la doctrine du
  dépôt, qu'une équivalence éventuelle avec RH n'interdirait pas de le démontrer
  indépendamment : elle interdirait seulement de le SUPPOSER.
```

```text
CERTIFIED_OPEN_LOCK_COUNT = 1
CERTIFIED_OPEN_LOCKS      = [ LOCK-10AARC-E1 ]
```

---

# 5. RELATION TRACK-A ↔ TRACK-B (mission §17)

Les deux pistes convergent sur le même objet, et c'est le résultat scientifique central du
tour :

- TRACK-B montre, par énumération exhaustive des entrées compilées vers `RiemannHypothesis`,
  qu'il ne subsiste **qu'une** entrée ouverte, et que le tour du partenariat figé, à lui
  seul, ne peut produire que des propositions du côté premier ;
- TRACK-A montre que cette entrée unique **est** l'entrée énergétique, sous sa forme la plus
  élémentaire, et que rien dans le dépôt ne la ferme.

Il n'y a donc **pas deux routes**. La voie énergie est la réalisation mathématique
actuellement disponible de l'unique chaîne sémantique, et son hypothèse résiduelle est le
seul apport quantitatif du corpus.

---

# 6. RÉFUTATIONS

```text
CERTIFIED_REFUTATION_COUNT = 0
CERTIFIED_REFUTATIONS      = aucune
```

Aucun dossier §24.4 n'a été ouvert : ce tour ne propose aucune réfutation. Le mot `REFUTED`
n'est employé nulle part dans ce rapport comme verdict.

```text
RETRACTED_HISTORICAL_REFUTATIONS =
  10Y verdict D « annulation impossible ⇒ route fermée »            → RETIRÉE (§2.2 A)
  « cobord inerte »                                                  → RETIRÉE (§2.2 C)
  « l'énergie est aveugle à la ligne critique » (via conjugaison)     → RETIRÉE (§2.2 D)
  « Complex.re ferme la chaîne »                                      → RETIRÉE (§2.2 G)
  10W-R verdict C « l'égalité de comptage de hauteurs est l'énoncé manquant »
                                                                      → RECLASSÉE
                                                                        EXIT_EQUIVALENT (§4.3)

LOCAL_LIMITS_ONLY =
  subexponential_scale_four_iff_subexponential_thetaMellin   NEGATIVE_GUARD (portée exacte)
  globalCoord_does_not_bound_sectorEnergy                    IMPLEMENTATION_LIMIT
  grammarZeroModeEnergy_cannot_separate_conjugate_zeros      IMPLEMENTATION_LIMIT (conjugaison)
  not_reflectedPairRestNonRestoration                        LOCAL_NEGATIVE_GUARD (confirmé)
  offline_grammatical_defect_is_exactly_rh                   NEGATIVE_GUARD sur le triplet
                                                             reconstruit uniquement
  famille offline_*_unchanged                                IMPLEMENTATION_LIMIT (portée exacte)
  row-swap invariances                                       IMPLEMENTATION_LIMIT de ces projections
```

Aucun théorème Lean n'a été supprimé, désactivé ou modifié. Toutes les rétractations
portent sur des LECTURES STRATÉGIQUES, jamais sur des énoncés.

---

# 7. COMPARAISON EXPLICITE AVEC LE RAPPORT 10AA-R

| élément 10AA-R | verdict 10AA-RC | justification |
|---|---|---|
| `LOCK-A` (« détermine sans contraindre ») | **NON CONFIRMÉ, non réintroduit** | aucun théorème ne le porte ; remplacé par le fait structurel §4.1, borné et vérifiable |
| `LOCK-B` (« fonctionnelle membre-sensible nécessaire ») | **NON CONFIRMÉ, non réintroduit** | aucun théorème ne le porte ; `reflectedPair_psi_separated` fournit déjà une sensibilité au membre |
| `EXACT_OPEN_LOCK_COUNT = 2` | **CORRIGÉ → 1** | par énumération exhaustive des entrées compilées vers `RiemannHypothesis` (§4.2), méthode non narrative |
| `ENERGY_ROUTE_IMPOSSIBLE` | **RETIRÉ** | aucun théorème du dépôt ne conclut à l'impossibilité de la voie énergie ; les trois candidats examinés (§2.2 C, D, E) ne portent pas cette conclusion |
| recherches factuelles et vérifications de signatures | **RETENUES** | conformes à §24.1 |
| rétractation de `PrimeSideLabelledEntryUniqueness ≡ RH` | **RETENUE, non réintroduite** | conforme à §24.1 point F |

---

# 8. RAPPORT GLOBAL FINAL

```text
STARTING_MAIN_SHA = beffbe0333d05cb1dd972d236b2e6e5c8d92c5b7
GIT_STATUS_SHORT  = ajouts sous research/tour10aarc_dual_track_recertification_20260808/
                    uniquement ; aucun fichier Lean modifié

FROZEN_ACQUIS_REOPENED = false
ZERO_GRAMMAR_STATUS = CLOSED
PRIME_GRAMMAR_STATUS = CLOSED
EXACT_BRIDGE_STATUS = CLOSED
CRITICAL_LINE_INFORMATION_IN_EXACT_PARTNERSHIP = CLOSED
BOUNDED_TO_GLOBAL_STATUS = CLOSED

TRACK_A_COMPLETED = true
TRACK_B_COMPLETED = true

TRACK_A_HISTORICAL_CLAIMS_AUDITED = 7   (A..G du §2.2)
TRACK_A_LEAN_REDERIVATIONS = 0 nouveau théorème ; 11 signatures revérifiées et recompilées
TRACK_A_NUMERIC_PROTOCOLS_PRE_REGISTERED = 1
TRACK_A_REAL_WORLD_CONTROLS_RUN = 4 tests (C1..C4) + 1 mesure (M1)
TRACK_A_CERTIFIED_REFUTATIONS = 0
TRACK_A_RETRACTED_REFUTATIONS = 4
TRACK_A_UNRESOLVED = PrimeGapExactMellinSubexponential

TRACK_B_GRAPH_REBUILT_FROM_FROZEN_BLOCKS = true
TRACK_B_10AA_R_LOCK_A_USED_AS_PREMISE = false
TRACK_B_10AA_R_LOCK_B_USED_AS_PREMISE = false
TRACK_B_CERTIFIED_OPEN_LOCK_COUNT = 1
TRACK_B_CERTIFIED_OPEN_LOCKS = [ LOCK-10AARC-E1 = PrimeGapExactMellinSubexponential ]

ENERGY_ROUTE_SUCCESS    = NOT_CLAIMED
ENERGY_ROUTE_FAILURE    = NOT_CLAIMED
ENERGY_ROUTE_UNRESOLVED = true   (chaîne aval entièrement compilée ; entrée unique ouverte)

CERTIFIED_REFUTATION_COUNT = 0

RANDOMNESS_USED = false
STATISTICAL_INFERENCE_USED = false
SORRY = 0
ADMIT = 0
NEW_AXIOMS = 0

RIEMANN_HYPOTHESIS_COMPILED = false
NEXT_TOUR_AUTHORIZED = false
```

## EXPECTED_VS_ACTUAL

```text
EXPECTED (mission) : recertifier les verdicts de 10AA-R, refaire la voie énergie sur
                     l'architecture stabilisée, reconstruire le graphe TRACK-B, certifier
                     les verrous réels, contrôler numériquement sur données réelles.
ACTUAL             : les quatre conclusions non certifiées de 10AA-R sont traitées ;
                     4 lectures négatives historiques retirées ; 1 verdict de 10W-R
                     reclassé ; le nombre de verrous ouverts passe de « 2 non certifiés »
                     à « 1 certifié » par énumération exhaustive ; contrôle déterministe
                     4/4 PASS à 1e-47, reproductible octet à octet.
```

## SCIENTIFIC_DELTA_ANALYSIS

1. **Le delta principal est méthodologique et il est mesurable.** 10AA et 10AA-R ont nommé
   des verrous à partir de lectures de preuves (`congrArg`, non-injectivité générale). Ce
   tour les obtient par une opération fermée et reproductible : énumérer les théorèmes dont
   la conclusion est `RiemannHypothesis`, remonter chaque hypothèse, éliminer celles reliées
   à la sortie par un `↔` compilé. Cette procédure ne dépend d'aucune interprétation.

2. **Le compte de verrous baisse parce que deux candidats étaient la sortie renommée**,
   pas parce qu'un obstacle a été franchi. C'est une clarification de portée, pas une
   avancée vers RH.

3. **Quatre verdicts négatifs historiques ne survivaient pas à la lecture de leur propre
   signature.** Le cas le plus net est `grammarZeroModeEnergy_cannot_separate_conjugate_zeros` :
   la conjugaison préserve la partie réelle, donc la cécité prouvée ne dit rien sur la ligne
   critique. Une lecture stratégique négative avait été construite sur une involution qui
   n'est pas celle du problème.

4. **La voie énergie ressort non pas « rouverte » mais jamais formellement fermée.** Aucun
   théorème du dépôt n'a jamais porté sa fermeture. `ENERGY_ROUTE_IMPOSSIBLE` était une
   inférence de rapport, non un résultat.

5. **Le contrôle chiffré apporte une information réelle et nouvelle**, dans les limites
   strictes de son domaine : la quantité du verrou croît linéairement en `U` avec un
   coefficient stable à `≈ 1.45` sur `[p 1000, p 20000]`, très loin sous le seuil
   sous-exponentiel demandé. Cela ne démontre rien d'universel et n'est pas utilisé comme
   prémisse ; cela établit que l'objet réel se comporte comme la chaîne Lean le décrit et
   que le verrou n'est contredit par aucune donnée du programme.

6. **Ce qui n'a pas avancé.** Aucune identité énergétique nouvelle issue des grammaires et du
   pont n'a été construite ; TRACK-A §6 de la mission demandait cette recomposition et elle
   n'aboutit pas ce tour. La chaîne énergétique compilée reste purement côté premiers, et
   aucun théorème ne relie encore `ZeroConstellationGrammarBlock` à
   `primeGapExactMellinEnergy`. C'est la principale tâche non accomplie du tour.
```

**STOP.** Aucune hypothèse de résolution n'est proposée ici. `NEXT_TOUR_AUTHORIZED = false`.
