# Audit H10 — recherche d'une loi prime-only sur le rectangle réel

Date : 2026-08-20 (tour correctif I/J/K)

But : trouver `Q` telle que `Q` est prime-only AVANT instanciation, dérivée de
`p`/`gnat`/grammaire/transitions/patterns/familles/méta-pattern/entrée-sortie/assembly, agit
APRÈS instanciation sur `sourceRowDifference`, `mixedRowColumnCurl` ou
`constellationOrderedRowPrefixStep`, sur le même `primeIndex`/`assemblyBlock` réel déjà
certifié, sans supposer `Re ρ = 1/2`, sans être une reformulation de `MirrorBranchCoincidence`
ni une égalité two-scale déjà terminale.

## 1. Fait algébrique fixant la difficulté

`zeroPrimeStepContribution ρ n k` (`Round26B4ConstellationRefinementTable.lean:54`) est défini
comme :

```text
zeroPrimeStepContribution ρ n k
  = nontrivialZeroResidueTerm (p (n+k+1)) ρ - nontrivialZeroResidueTerm (p (n+k)) ρ
```

et `nontrivialZeroResidueTerm x ρ = -(zetaZeroMultiplicity ρ) * Perron.f x ρ`
(`ZetaNontrivialZeroResidueSeriesP4_5.lean:20`), où `Perron.f x ρ` est le noyau de Perron
classique en `ρ` (essentiellement `x^ρ`, une fonction complexe-analytique DE `ρ`).

Conséquence structurelle : `sourceRowDifference`, `mixedRowColumnCurl` et
`constellationOrderedRowPrefixStep` sont, par construction, des combinaisons linéaires de
`Perron.f (·) ρ` et `Perron.f (·) σ` pour deux zéros réels distincts `ρ, σ`. Aucune fonction qui
ne dépend QUE de `p`/`gnat`/`grammarWeight`/pattern/famille ne peut, en général, forcer une
égalité entre deux valeurs de `Perron.f` prises en deux points complexes distincts sans
connaître ces points : `Perron.f (·) ρ = Perron.f (·) σ` sur une colonne fixée n'est PAS une
conséquence de la seule combinatoire première pour `ρ ≠ σ` génériques (deux fonctions
holomorphes distinctes de `ρ` ne coïncident pas en un point sans raison analytique
supplémentaire). C'est la raison mathématique pour laquelle chaque candidat testé ci-dessous
échoue au test `Q_PRIME_ONLY_BEFORE_INSTANTIATION` ou au test
`Q_TRUE_FOR_GENERIC_COMPLEX_ROWS`.

## 2. Précédent explicite déjà dans le dépôt (à ne pas ignorer)

`CompleteStateCirculation.lean` contient déjà l'obstruction générale citée dans le prompt
correctif :

```text
circulation_obstruction_quantized_complete_state
  : aucun couple (potentiel, reste) déterminé par un PROFIL QUANTISÉ FINI
    (états mod 6, gap, gap précédent, cellule de densité) ne peut reproduire
    la circulation Tmode sur les witnesses (10,17),(11,18),(12,19).

tautological_potential_exists
  : un potentiel à circulation nulle existe TOUJOURS trivialement (Φ = Tmode) ;
    seule une borne NON TAUTOLOGIQUE aurait un contenu.
```

Ce précédent dit exactement : une loi de circulation nulle bâtie sur un état fini et quantisé
(mod 6, familles, etc.) échoue en général sur des witnesses concrets, et l'existence nue d'un
potentiel à circulation nulle est vide de contenu. `mixedRowColumnCurl` est structurellement le
même type d'objet (une circulation 2×2). Toute tentative de loi `curl = 0` construite
uniquement à partir d'un état quantisé fini (grammarWeight, famille, pattern) doit être
confrontée à cette obstruction avant d'être crue.

`Round26FHCentralPrimePivotCarrier.lean` contient un second précédent, sur un objet voisin
(`localEdgeChannelTerm`, pas `zeroPrimeStepContribution`) :

```text
CentralPivotResidualZeroBlind : Prop :=
  ∃ R : ℕ → ℂ → ℂ, ∀ ρ n s,
    localEdgeChannelTerm (canonicalCarrier ρ) s (n+1) = centralPivotCarrierFactor ρ n * R n s

STATUS (déjà documenté, Tour 10EF) = NOT_PROVED / NOT_REFUTED / NOT_FOUND_IN_HEAD
```

C'est la question « le résidu de l'incidence sortante est-il aveugle au zéro ? » déjà posée et
laissée ouverte pour le canal `localEdgeChannelTerm`. Elle concerne le canal TRANSFORMÉ de H1
(objet distinct de `zeroPrimeStepContribution`, lien encore non établi — c'est précisément la
question ouverte de H1 : « transform exact LEFT/RIGHT → observable local »). Elle n'est donc
pas directement réutilisable pour K, mais elle est le précédent le plus proche : même s'il
existait, il ne fermerait H10 qu'après avoir d'abord fermé le transform de H1.

De plus `centralPivotWeightTransport_two_is_target_strength` montre qu'un objet de cette forme
(`CentralPivotWeightTransport`) qui RÉPARERAIT l'indice de Dirichlet entre les deux arêtes du
bloc canonique est déjà démontré **de force cible** : `CentralPivotWeightTransport 2 → ∀ ρ, Re ρ
= 1/2`. Un tel objet, s'il était utilisé comme prémisse, serait un `TERMINAL_SOCKET`, pas un
producteur — exactement l'interdiction `NO_TERMINAL_SOCKET_AS_PRODUCER`.

## 3. Candidats testés (par TYPE)

### 3.1 `centralPivotIncidenceFactorization` / `centralPivotMemberSensitiveFactorization`

```text
Q_NAME = RhGap.centralPivotMemberSensitiveFactorization
Q_EXACT_TYPE =
  ∀ (ρ : {z // IsNontrivialZetaZero z}) (n : ℕ),
    (canonicalCarrier ρ).source * towerCharacter (p n) ρ * (canonicalCarrier ρ).edgeCocycle n
      = (canonicalCarrier ρ).source * towerCharacter (p (n+1)) ρ
    ∧ (canonicalCarrier ρ).source * towerCharacter (p (n+2)) ρ / (canonicalCarrier ρ).edgeCocycle (n+1)
      = (canonicalCarrier ρ).source * towerCharacter (p (n+1)) ρ
Q_FILE = Round26FHCentralPrimePivotCarrier.lean:292
Q_PRIME_ONLY_BEFORE_INSTANTIATION = no  (porte `(canonicalCarrier ρ).source`, `towerCharacter · ρ` : dépend de ρ dès l'énoncé)
Q_ROW_SENSITIVE_AFTER_INSTANTIATION = yes
Q_TRUE_FOR_GENERIC_COMPLEX_ROWS = yes (vrai pour tout ρ complexe, pas seulement un vrai zéro — algébrique pur)
Q_IMPLIES_CRITICALITY_ALONE = no
CRITICALITY_IMPLIES_Q = n/a
Q_TERMINAL = no
Q_COMBINES_WITH_ROUND27K = NONE — objet distinct (`localEdgeChannelTerm`/`towerCharacter`), pas `zeroPrimeStepContribution` ; aucun pont établi entre les deux canaux.
```

### 3.2 `CentralPivotWeightTransport` / `centralPivotWeightTransport_two_is_target_strength`

```text
Q_NAME = RhGap.centralPivotWeightTransport_two_is_target_strength
Q_EXACT_TYPE =
  CentralPivotWeightTransport 2 → ∀ (ρ : {z // IsNontrivialZetaZero z}), (ρ : ℂ).re = 1/2
Q_FILE = Round26FHCentralPrimePivotCarrier.lean:723
Q_PRIME_ONLY_BEFORE_INSTANTIATION = no — la prémisse `CentralPivotWeightTransport 2` quantifie
  déjà sur TOUS les `ρ` via `localEdgeChannelTerm (canonicalCarrier ρ)`, ce n'est pas un fait
  premier pur, c'est une transformation analytique universelle.
Q_TERMINAL = yes — la conclusion EST la criticité universelle.
CLASSIFICATION = TERMINAL_SOCKET. Rejeté par NO_TERMINAL_SOCKET_AS_PRODUCER.
```

### 3.3 `dynamic_propagation_does_not_force_zero`

```text
Q_NAME = RhGap.dynamic_propagation_does_not_force_zero
Q_EXACT_TYPE = ∃ d : ℕ → ℝ, (∀ j, d (j+1) = d j) ∧ d 0 ≠ 0
Q_FILE = Round26FHCentralPrimePivotCarrier.lean:800
CLASSIFICATION = GENERIC_CONTROL (contre-modèle). Ne produit rien ; réfute seulement l'espoir
  qu'une périodicité grammaticale à elle seule (mod 6 : `tau51`/`tau15` alternant) impose une
  annulation dynamique. S'applique directement à toute tentative de dériver
  `pairAssemblyMixedCurl = 0` de la seule alternance de `sigma`/`grammarTransformIndicator`.
```

### 3.4 `SemanticGrammarHierarchy` (`PatternFamily`, `MetaPatternView`, occupation profiles)

```text
Q_NAME = RhGap.zero_prime_patternFamilyAt_eq / zero_prime_metaPatternView_eq /
         zero_prime_patternOccupationProfile_eq / zero_prime_primitiveFamilyOccupationProfile_eq
Q_EXACT_TYPE (exemple) =
  patternFamilyAt zerosPrimePosition zerosPrimeGap n k = patternFamilyAt p gnat n k
Q_FILE = SemanticGrammarHierarchy.lean:75,103,127,136
Q_PRIME_ONLY_BEFORE_INSTANTIATION = yes (l'énoncé lui-même est déjà une égalité histoire-zéro
  ↔ histoire-première pour les POSITIONS/GAPS ENTIERS `zerosPrimePosition`, `zerosPrimeGap` —
  PAS pour `zeroPrimeStepContribution`, qui est une valeur ℂ analytique, pas une position ℕ).
Q_ROW_SENSITIVE_AFTER_INSTANTIATION = no — ces égalités portent sur des NATURELS (positions,
  gaps, cardinalités), jamais sur la valeur complexe `zeroPrimeStepContribution ρ n k`. Elles ne
  peuvent donc pas s'appliquer à `sourceRowDifference` ou `mixedRowColumnCurl`, qui sont des
  quantités ℂ intrinsèquement analytiques en `ρ`.
CLASSIFICATION = hors du type recherché (mismatch de type : ℕ/positions vs ℂ/résidu). Ne
  combine pas avec Round27K.
```

### 3.5 `Round26AWMultiLevelDisturbanceLadder` (`change_family_weighted_step_defect_proved`, etc.)

```text
Q_NAME = RhGap.canonical_family_occurs_in_both_histories /
         RhGap.canonical_pattern_occurs_in_both_histories
Q_EXACT_TYPE (exemple) =
  ∃ hn, patternFamilyOf (canonicalSingletonFamily n) = patternFamilyOf (canonicalSingletonFamily n)
  (existence structurelle d'occurrence, entière, côté zéro ET côté premier)
Q_FILE = Round26AWMultiLevelDisturbanceLadder.lean:97,135
Q_PRIME_ONLY_BEFORE_INSTANTIATION = yes (côté famille/pattern, entier)
Q_ROW_SENSITIVE_AFTER_INSTANTIATION = no — même mismatch de type qu'en 3.4 ; ces théorèmes ne
  portent aucune information sur la valeur COMPLEXE de `zeroPrimeStepContribution`.
CLASSIFICATION = hors du type recherché.

Déjà utilisé dans K/J (`change_family_weighted_step_defect_proved` alimente
`positive_offline_true_pair_changeFamily_realPrefixDefect`) : c'est un producteur de COLONNE
(quel `n` porte un défaut certifié), pas un producteur de VALEUR EXACTE du curl.
```

### 3.6 `SemanticPairAssemblyWindow` (`assemblyPivot_unique`, `alternatingAssembly_edges_iff_pivotSignWord`)

```text
Q_NAME = RhGap.LocalizedMirrorPairPrimeWeldCase.alternatingAssembly_edges_iff_pivotSignWord
Q_EXACT_TYPE =
  grammarTransformIndicator tau51 W.assemblyBlock.pStart = 1 ∧
  grammarTransformIndicator tau15 (W.assemblyBlock.pStart + 1) = 1
  ↔ sigma W.assemblyBlock.pStart = -1 ∧ sigma (pStart+1) = 1 ∧ sigma (pStart+2) = -1
Q_FILE = SemanticPairAssemblyWindow.lean:102
Q_PRIME_ONLY_BEFORE_INSTANTIATION = yes (pur `sigma`/`grammarTransformIndicator`, entiers/signes)
Q_ROW_SENSITIVE_AFTER_INSTANTIATION = no — ne mentionne aucune valeur complexe de ligne.
CLASSIFICATION = décrit la GRAMMAIRE de l'assembly (quand l'alternance a lieu), mais reste
  totalement muet sur la VALEUR de `zeroPrimeStepContribution`/`sourceRowDifference` à ce bloc.
  C'est un candidat naturel de PRÉMISSE conditionnelle pour un futur `Q`, mais aucun théorème du
  dépôt ne relie encore cette condition grammaticale à une contrainte de valeur sur le
  rectangle. C'est exactement le premier type manquant (§4).
```

### 3.7 `Round26FALocalEdgeChannel` (`localTwistedCoboundary_abel`, `twistedEdgeWeight_increment_explicit`)

```text
Q_NAME = RhGap.twistedEdgeWeight_increment_explicit
Q_EXACT_TYPE =
  twistedEdgeWeight rho s (n+1) - twistedEdgeWeight rho s n =
    towerCharacter (p(n+2)/p(n+1)^2) rho * primeDirichletWeight (s+(rho-1/2)) (n+1)
    - towerCharacter (p(n+1)/p(n)^2) rho * primeDirichletWeight (s+(rho-1/2)) n
Q_FILE = Round26FALocalEdgeChannel.lean:374
Q_PRIME_ONLY_BEFORE_INSTANTIATION = no — `towerCharacter (·) rho` dépend de `rho` dès l'énoncé.
Q_TRUE_FOR_GENERIC_COMPLEX_ROWS = yes (identité algébrique pure en `rho` complexe quelconque)
CLASSIFICATION = GENERIC_CONTROL, objet `twistedEdgeWeight` distinct de
  `zeroPrimeStepContribution`. H9 (déjà classée `DIRECT_ABEL_FORM_REFUTED`) a déjà exploré cette
  direction (Abel sur `localTwistedCoboundary_abel`) sans succès numérique (0/10 032). Ne pas
  rouvrir.
```

### 3.8 `ChebyshevThetaAbelBridge`

```text
Q_NAME = RhGap.chebyshevθ_eq_zerosPrimeCountReal_abel_raw
Q_EXACT_TYPE = (identité Abel entre θ de Chebyshev et zerosPrimeCountReal, réelle, pas complexe)
Q_FILE = ChebyshevThetaAbelBridge.lean:141
Q_PRIME_ONLY_BEFORE_INSTANTIATION = yes (côté premier : θ, comptage)
Q_ROW_SENSITIVE_AFTER_INSTANTIATION = no — objet RÉEL (`ℝ`), pas de ligne complexe individuelle
  `ρ`. Ne peut pas agir sur `sourceRowDifference`/`mixedRowColumnCurl` (objets `ℂ`
  intrinsèquement row-sensitive).
CLASSIFICATION = hors du type recherché (mismatch réel/complexe individuel).
```

### 3.9 `ZeroPrimeGrammarCapture` (`sourceZeroChannel`, `encodeZeroGrammar`)

```text
Q_NAME = RhGap.encodeZeroGrammar_canonical_eq_prime_grammar / capture_compatible_with_MZ_eq_M
Q_FILE = ZeroPrimeGrammarCapture.lean:351,360
Q_PRIME_ONLY_BEFORE_INSTANTIATION = yes (côté grammaire ENTIÈRE : positions, gaps, comptages)
Q_ROW_SENSITIVE_AFTER_INSTANTIATION = no — `CompleteGrammarBlock` porte des naturels (position,
  gap, comptage), jamais la valeur complexe individuelle `zeroPrimeStepContribution`. C'est
  précisément la distinction déjà documentée dans `CLAUDE.md` : « Les labels premiers seuls sont
  row-blind. »
CLASSIFICATION = hors du type recherché ; confirme le précédent row-blindness déjà classé dans
  le registre de recherche (10Z, 10AZ, 10AJ).
```

### 3.10 `Round26B4ConstellationRefinementTable` (`double_refinement_commutes`, `row_telescoping`)

```text
Q_NAME = RhGap.double_refinement_commutes
Q_FILE = Round26B4ConstellationRefinementTable.lean:190
CLASSIFICATION = INTERDIT comme producteur par le prompt correctif lui-même. Confirmé par
  lecture directe : l'énoncé porte sur `constellationRefinementDomain` (un `Finset` de PAIRES
  ligne×colonne, un DOMAINE), pas sur une valeur de `zeroPrimeStepContribution`. Ne fournit donc
  structurellement aucune contrainte de valeur, exactement comme annoncé.
```

## 4. Verdict de l'audit

```text
PRIME_BOUNDARY_AUDIT_PERFORMED = yes
PRIME_BOUNDARY_LAW_FOUND = no
```

Aucun théorème du dépôt ne satisfait simultanément :
`Q_PRIME_ONLY_BEFORE_INSTANTIATION = yes` ET `Q_ROW_SENSITIVE_AFTER_INSTANTIATION = yes` (au
sens de porter une contrainte sur la VALEUR complexe de `sourceRowDifference` /
`mixedRowColumnCurl` / `constellationOrderedRowPrefixStep`, pas seulement sur les positions,
gaps, familles ou patterns entiers qui les entourent).

Le candidat le plus proche structurellement (3.6,
`alternatingAssembly_edges_iff_pivotSignWord`) fixe la CONDITION GRAMMATICALE exacte sous
laquelle le bloc d'assemblage est en configuration alternante `tau51 → tau15`, mais aucun
théorème du dépôt ne relie encore cette condition à une valeur ou une contrainte sur
`W.pairAssemblyMixedCurl`, `sourceRowDifference` ou `constellationOrderedRowPrefixStep`.

## 5. Premier type Lean exact manquant

```lean
/-- Type manquant : sous la condition grammaticale alternante déjà certifiée
    (`alternatingAssembly_edges_iff_pivotSignWord`), et en utilisant SEULEMENT la structure de
    la grammaire reconstruite (`assemblyGrammar`) au pivot premier unique
    (`assemblyPivot_unique`), obtenir une contrainte de VALEUR sur les deux arêtes réelles du
    bloc d'assemblage — sans utiliser `Re rho = 1/2`, sans utiliser `MirrorBranchCoincidence`
    en prémisse, sans utiliser deux échelles déjà terminales. -/
theorem MISSING_alternatingAssembly_forces_second_edge_row_equality
    {T : ℝ} (W : LocalizedMirrorPairPrimeWeldCase T)
    (halt :
      grammarTransformIndicator Transform6.tau51 W.assemblyBlock.pStart = 1 ∧
      grammarTransformIndicator Transform6.tau15 (W.assemblyBlock.pStart + 1) = 1) :
    zeroPrimeStepContribution W.zero W.assemblyBlock.pStart 1
      = zeroPrimeStepContribution (reflectConjZero W.zero) W.assemblyBlock.pStart 1
```

- **Prémisse prime-only précise qui manque** : une loi reliant la condition grammaticale
  alternante (`sigma`, `grammarTransformIndicator`, pure combinatoire premier/grammaire) à une
  contrainte sur la valeur COMPLEXE analytique `zeroPrimeStepContribution`. Actuellement le
  dépôt sait décrire QUAND l'alternance a lieu (`alternatingAssembly_edges_iff_pivotSignWord`,
  `assemblyPivot_unique`) mais ne possède aucun pont de ce fait combinatoire vers une valeur de
  résidu `Perron.f`.
- **Objet du dépôt qui devrait la produire** : rien d'actuellement compilé. Le candidat le plus
  proche serait un raffinement de `SemanticGrammarHierarchy` (niveau `PatternFamily`/
  `MetaPatternView`) qui saurait porter, en plus des positions/gaps entiers déjà transportés,
  une contrainte sur la valeur `Perron.f (p (pStart+2)) ρ` — ce qui n'existe pas : le niveau
  grammaire actuel est prouvé `row-blind` par construction (labels premiers seuls, §3.9).
- **Pourquoi cette prémisse n'est pas déjà terminale** : elle ne fait référence ni à `Re ρ =
  1/2`, ni à `MirrorBranchCoincidence`, ni à une égalité two-scale déjà classée H5-terminale ;
  elle est formulée pour une SEULE arête (la seconde), pas pour tout `ρ` universellement, et
  n'implique pas per se la criticité de `ρ` seule sans passer par `pairAssembly_curl_ne_zero_of_second_edge_rows_equal`
  puis par le verrou complet.
- **Quel théorème I/J/K elle consommerait ensuite** :
  `RhGap.LocalizedMirrorPairPrimeWeldCase.pairAssembly_curl_ne_zero_of_second_edge_rows_equal`
  (Round27K) — qui conclurait immédiatement `W.pairAssemblyMixedCurl ≠ 0`, donc, par
  `pairAssembly_curl_eq_zero_iff_adjacent_rowDifference_eq` (contraposée),
  `sourceRowDifference` diffère strictement entre les deux arêtes. Combiné au défaut déjà
  certifié de la première arête (`pairCouplingDefect_on_first_assembly_edge`), cela donnerait un
  second défaut certifié à la SECONDE arête sous l'hypothèse grammaticale alternante — un pas
  réel vers `LOCALIZED_ORDERED_TROUBLE_TO_PRIME_CONSTRAINT`, mais PAS la fermeture : il
  resterait encore à exclure la coexistence de ce double défaut avec la séparation intrinsèque
  non nulle, ce qui est une étape scientifique distincte, non entamée ici.

Ce type n'est PAS construit comme une structure dont un champ serait la conclusion recherchée :
c'est un énoncé conditionnel sur des objets déjà tous certifiés
(`zeroPrimeStepContribution`, `grammarTransformIndicator`, `assemblyBlock`), dont ni l'existence
ni la négation n'est actuellement prouvée dans le dépôt.
