# Sonnet — attaque du verrou RH par fibre ordonnée, préfixes et circulation mixte

Date: 2026-08-20

Repository: `csim-cognitive-labs/neuro-symbolic-consensus`

Branche autoritative: `main`

## 0. État scientifique à NE PAS rouvrir

Baseline Lean certifiée:
`48a986649e58a5e0f81b7cc177f0208fbcc94226`

```text
FULL_NONTERMINAL_SEMANTIC_ALIGNMENT = CERTIFIED
SCIENTIFIC_LOCK = LOCALIZED_ORDERED_TROUBLE_TO_PRIME_CONSTRAINT
OPEN_SCIENTIFIC_LOCK_COUNT = 1
RIEMANN_HYPOTHESIS_PROVED = false
ACTIVE_EXTRA_ASSUMPTIONS = none
```

Lire avant tout travail:

```text
CLAUDE.md
docs/RH_STRATEGIE_SEMANTIQUE.md
docs/RH_STRATEGIE_SEMANTIQUE_ADDENDUM_20260820.md
docs/RH_STRATEGIE_MATHEMATIQUE.md
docs/RH_STRATEGIE_MATHEMATIQUE_ALIGNEMENT_20260820.md
docs/RH_CERTIFIED_SINGLE_LOCK_STATUS_20260820.md
docs/RH_SCIENTIFIC_BOUNDARY.md
docs/RH_Hypotheses.md
docs/RH_EXPERIMENTS.md
```

Contraintes absolues:

- 0 `sorry`, 0 `admit`, aucun nouvel axiome;
- axiomes autorisés seulement: `propext`, `Classical.choice`, `Quot.sound`;
- aucune correspondance de rang zéro↔premier inventée;
- aucune normalisation libre ni fonction de corrélation libre;
- aucune conjecture dans les prémisses Lean;
- aucune égalité déjà équivalente à `Re rho = 1/2` comme producteur;
- `MirrorBranchCoincidence`, `orientedFidelitySurface`, `field33`, H5 et toute reformulation terminale restent des sorties/contrôles;
- H1–H11 sont seulement des IDs de recherche. Les objets Lean doivent avoir des noms mathématiques descriptifs.

## 1. Résultats à consommer avant de coder

Source canonique: `docs/RH_EXPERIMENTS.md`.

Échantillon documenté:

```text
primes <= 2,000,000         = 148,933
alternating return windows  = 47,933
sampled alternating windows = 20,000
sampled 5->1->5 windows     = 10,032
```

### H1 — égalité directe réfutée, transform exact ouvert

Ne pas prouver:

```text
deltaLEFT rho n = localEdgeChannelTerm (canonicalCarrier rho) 0 n
```

La forme brute est numériquement réfutée. Chercher uniquement un transform exact à travers:

```text
primitivePsiPart
primitiveWeightedPart
primitivePrimeCountPart
primitiveThetaPart
```

vers un observable local source-sensitive.

### H2 — égalité terminale, architecture d'incidence ouverte

Conserver seulement:
- facteur central membre-sensitive partagé;
- indices de Dirichlet distincts;
- plusieurs arêtes;
- `localEdgeDefect` visible;
- aucune égalité directe membre↔miroir.

### H3 — mécanisme nonterminal validé

Sur 5,000 vraies colonnes:

```text
collective row-swap total residual = 0 exactement
ordered prefix detects pair defect = 5000/5000
```

Le préfixe ordonné conserve l'information que le total symétrique détruit.

### H4 — faible priorité

Les données jusqu'à `10^6` sont compatibles avec une taille proche de `N/log N`; aucune évidence positive de power saving fixe.

### H5 — socket terminal

Le dépôt prouve déjà:

```text
reflectedPairRatio_eq_at_distinct_positive_scales_iff_critical_line
```

Ne pas l'utiliser comme producteur.

### H6 — forme naïve réfutée

Le projecteur `[0,1,0]` détruit une dimension et force artificiellement `rank<=1` même hors ligne.

### H7 — renforcement nonterminal validé

Pour `h=2..6`, 25,000/25,000 tests donnent une fibre contiguë dans l'ordre `(height,re)` et exactement `h-1` gaps internes nuls. À formaliser en Lean.

### H8 — forme mono-pivot réfutée

Une seule observation scalaire est sous-déterminée. Ne pas supposer une unicité LEFT/RIGHT.

### H9 — Abel/spike direct réfuté

Le support impair `[0,1,0]` n'annule pas le bord de `localTwistedCoboundary_abel`; 0/10,032 annulations observées.

## 2. Route principale H10

Nom mathématique:

```text
ORDERED_HEIGHT_FIBER_PREFIX_BOUNDARY_NONCOMPENSATION
```

Chaîne de recherche:

```text
off-line true mirror pair
→ exact same-height fiber with >=2 distinct rows
→ contiguous zero-height block                         [H7]
→ ordered row-prefix representation                    [H3]
→ pair-specific row defect on genuine change-family column
→ lossless rectangle: fiber-prefix × prime assembly window
→ [INDEPENDENT PRIME-SIDE BOUNDARY LAW : TO FIND]
→ internal row difference cannot be compensated
→ contradiction with simultaneous exact reconstruction M^Z=M
```

H10 reste la route principale. Ce n'est PAS une hypothèse à supposer.

## 3. H11 — hypothèse libre, essai Lean direct

Nom mathématique de recherche:

```text
MIXED_HEIGHT_FIBER_PRIME_RECTANGLE_CIRCULATION
```

Statut initial obligatoire:

```text
H11_STATUS = UNCONFIRMED_FREE_PROBE
PROOF_PREMISE = false
NUMERIC_VALIDATION_REQUIRED_BEFORE_PROMOTION = true
LEAN_DIRECT_TEST = required
```

### 3.1 Idée

Au lieu de chercher d'abord une loi de bord globale, prendre le plus petit rectangle qui conserve simultanément:

```text
2 lignes ordonnées du couple miroir
×
2 colonnes premières adjacentes d'une vraie fenêtre d'assemblage.
```

Pour une entrée source-sensitive `A(row,col)`, étudier la circulation/courbure mixte:

```text
curl(A; rho,sigma;k,k+1)
  = A(rho,k) + A(sigma,k+1)
    - A(rho,k+1) - A(sigma,k).
```

Équivalent algébriquement à:

```text
(rowDifference at k) - (rowDifference at k+1).
```

Cette quantité est intéressante parce qu'elle:
- conserve l'identité des deux lignes;
- conserve deux colonnes, contrairement à H6;
- est antisymétrique sous échange des deux lignes;
- disparaît si et seulement si le défaut de ligne est identique sur les deux colonnes;
- peut être reliée à des carrés de commutation, incidences source/target, entry/exit ou lois de bord.

### 3.2 Point de départ Lean à ne PAS surinterpréter

Le dépôt prouve:

```text
double_refinement_commutes
```

mais ce théorème concerne explicitement **le domaine d'indices seulement**. Son commentaire dit qu'il ne fournit aucune identité arithmétique sur les entrées.

Donc il est INTERDIT de conclure automatiquement `curl = 0` depuis ce théorème.

La question H11 est précisément:

> existe-t-il ailleurs dans le dépôt une loi de reconstruction, incidence ou assemblage qui relève cette commutation du domaine en une contrainte de valeur sur le vrai rectangle 2×2 ?

### 3.3 Mission Lean H11-A — définir sans supposer

Dans un module expérimental à nom descriptif, définir au minimum:

```lean
mixedRowColumnCurl
```

sur `zeroPrimeStepContribution` ou `crosswalkRefinementEntry`, avec deux lignes réelles et deux colonnes adjacentes.

Prouver uniquement par algèbre:

```text
curl = rowDifference(k) - rowDifference(k+1)
swap rows -> curl changes sign
identical rows -> curl = 0
identical row-difference on adjacent columns -> curl = 0
```

Ces résultats doivent être génériques et nonterminaux.

### 3.4 Mission Lean H11-B — instancier le vrai couple et le vrai bloc

Instancier sur:

```text
rho
reflectConjZero rho
pair-specific defect column
next assembly column
```

via les APIs existantes:

```text
SemanticMirrorPairPrimeWeld
SemanticPairAssemblyWindow
Round26AWMultiLevelDisturbanceLadder
Round26FHCentralPrimePivotCarrier
Round26B4ConstellationRefinementTable
Round26B4ConstellationPrimePatternCrosswalk
```

Ne jamais identifier le rang du couple avec l'indice premier.

### 3.5 Mission Lean H11-C — chercher un producteur de circulation

Chercher un théorème EXISTANT ou dérivable prime-only imposant sur le même 2×2 l'un des faits suivants:

```text
curl = 0
curl = known prime-only boundary term
curl at incoming edge = curl at outgoing edge
one boundary row-difference = 0
mixed circulation determined solely by M = M^Z
```

Sources prioritaires:

```text
source/target incidence
central pivot shared factor
entry/exit of PatternFamily / MetaPatternView
finite prefix identities
Chebyshev finite differences
local edge channel
prime reconstruction commutation
```

### 3.6 Audit de force H11 obligatoire

Pour toute relation `Q` trouvée:

```text
Q_EXACT_TYPE =
Q_DERIVED_FROM_PRIME_HISTORY_ONLY =
Q_TRUE_FOR_GENERIC_COMPLEX_ROWS =
Q_USES_TRUE_ZERO_ESSENTIALLY =
Q_SPECIALIZED_TO_REAL_ASSEMBLY =
Q_IMPLIES_CRITICALITY =
CRITICALITY_IMPLIES_Q =
Q_EQUIVALENT_TO_TWO_SCALE_RATIO =
Q_IS_TERMINAL =
```

Si `curl=0` sur ce bloc force déjà `Re rho=1/2` sans utiliser de donnée première spécifique, classer H11 comme **TERMINAL_SOCKET**, pas comme producteur.

Si `curl=0` est faux, compiler si possible un contre-théorème ou un witness exact et classer H11 **FALSE**.

Si le dépôt ne permet ni preuve ni réfutation, retourner le PREMIER TYPE EXACT manquant.

### 3.7 Expérience directe avant promotion

Même si Lean construit l'objet, effectuer aussi un test numérique sur:

```text
beta=.5
beta=.49,.4,.25,.6,.75
>= 5,000 vrais blocs de deux colonnes
conditionnement séparé sur familles 0 et 2/4
```

Mesurer:

```text
|curl|
|rowDifference(k)|
|rowDifference(k+1)|
ratio |curl| / max(|rowDiff_k|,|rowDiff_k1|)
```

Le numérique ne prouve rien; il doit seulement détecter immédiatement une fausse loi universelle.

## 4. Mission Lean A — formaliser H7

Créer un module expérimental à nom mathématique descriptif. Prouver la forme la plus forte disponible de:

```text
same-height rows are contiguous
all internal height gaps are zero
zero-gap count inside a fiber block = card-1
```

Utiliser `constellationHeightFiber` et l'ordre réel `orderedPositiveRepresentatives`.

## 5. Mission Lean B — instancier H3

Construire le rectangle ordonné minimal:

```text
height-fiber row prefixes × genuine prime columns
```

Prouver:
1. différence de préfixes successifs = entrée de ligne;
2. seconde différence = passage entre lignes adjacentes;
3. `RowContributionDefect` survit dans un préfixe interne;
4. le total peut rester invariant sous row-swap alors qu'un préfixe change.

Connecter si possible au témoin réel de famille `2/4` de `EarlyMultiLevelDisturbance`.

## 6. Mission Lean C — trouver la loi première de bord H10

Auditer par TYPE les objets:

```text
CompleteStateCirculation
SemanticGrammarHierarchy
SemanticPairAssemblyWindow
Round26AWMultiLevelDisturbanceLadder
Round26B4GrammarVoiceRow
Round26B4ConstellationRefinementTable
Round26B4ConstellationPrimePatternCrosswalk
Round26FALocalEdgeChannel
Round26FHCentralPrimePivotCarrier
ChebyshevThetaAbelBridge
sourceZeroChannel
encodeZeroGrammar
MetaPatternView
PatternFamily
occupation profiles
```

Attention:
- `CompleteStateCirculation` contient un ancien no-go sur certaines circulations quantisées et montre qu'une circulation continue tautologique n'est pas un producteur. H11 doit être auditée contre ce précédent;
- `double_refinement_commutes` ne commute que les domaines.

Pour chaque candidat `Q`, remplir:

```text
Q_EXACT_TYPE =
Q_PRIME_ONLY_DERIVATION =
Q_PAIR_SPECIFIC_AFTER_INSTANTIATION =
Q_PRESERVES_ROW_ORDER =
Q_USES_TOTAL_TSUM =
Q_TRUE_FOR_GENERIC_ROWS =
Q_IMPLIES_CRITICALITY =
CRITICALITY_IMPLIES_Q =
Q_IS_TERMINAL =
```

## 7. H1/H2 comme outils secondaires

H1: seulement transform exact LEFT/RIGHT → observable local.

H2: seulement incidence multi-arêtes dérivée de l'histoire première. Toute égalité radiale simple est terminale.

## 8. Routes fermées

Ne PAS:

```text
H6: [0,1,0] -> rank1 -> criticality
H8: single pivot -> unique decomposition
H9: odd support kills Abel boundary
H5: two-scale equality as independent producer
zero gap -> positive prime gap
labels alone determine row entry
sum all rows before rigidity
assume mixed curl = 0 merely from double_refinement_commutes
```

## 9. Ordre d'exécution

```text
P0 recertify main
P1 formalize H7
P2 instantiate H3 real prefixes
P3 run H11 direct Lean + numeric falsification probe
P4 audit H10 prime-side boundary law
P5 use H1/H2 only if they produce an independent prime-side relation
P6 force-accounting and full build
```

H11 est volontairement un probe parallèle. Une réfutation rapide est un résultat utile et ne doit pas ralentir H10.

## 10. Sortie obligatoire

```text
H1 = DIRECT_REFUTED / TRANSFORM_OPEN
H2 = EQUALITY_TERMINAL / INCIDENCE_OPEN
H3 = VALIDATED_NONTERMINAL
H4 = NEGATIVE_NUMERIC / EXTERNAL
H5 = TERMINAL_SOCKET
H6 = NAIVE_FORM_REFUTED
H7 = VALIDATED_NONTERMINAL / LEAN_STATUS
H8 = SINGLE_PIVOT_REFUTED
H9 = DIRECT_ABEL_FORM_REFUTED
H10 = BEST_COMPOSITE_ROUTE / STATUS
H11 = UNCONFIRMED_FREE_PROBE / LEAN_AND_NUMERIC_VERDICT
```

Puis:

```text
H7_CONTIGUITY_THEOREM =
H3_REAL_PREFIX_RECTANGLE =
H11_MIXED_CURL_DEFINITION =
H11_GENERIC_IDENTITIES =
H11_REAL_PAIR_INSTANTIATION =
H11_PRIME_SIDE_CIRCULATION_LAW_FOUND =
H11_PRIME_SIDE_CIRCULATION_THEOREM =
H11_FORCE_CLASSIFICATION =
PRIME_BOUNDARY_LAW_FOUND =
PRIME_BOUNDARY_LAW_THEOREM =
FIRST_EXACT_MISSING_ARROW =
NEW_PRODUCER =
OPEN_SCIENTIFIC_LOCK_COUNT = 1 unless closure genuinely certified
RIEMANN_HYPOTHESIS_PROVED = false unless full chain genuinely certified
```

Certification:

```bash
cd formalization/rh_gap_criterion
lake env lean <new experimental modules>
lake build
grep -R "sorry\|admit" <new/modified Lean files>
```

`#print axioms` sur chaque nouveau théorème.

Ne modifier `RH_STRATEGIE_SEMANTIQUE.md` ou `RH_STRATEGIE_MATHEMATIQUE.md` que si un nouveau théorème compilé change réellement la chaîne normative.