# RAPPORT TOUR 10AF — COMPOSITION POSITIVE TERMINALE DE L'UNIQUE GRAMMAIRE CANONIQUE

Date : 2026-08-08

---

## 0. GIT

```text
STARTING_MAIN_SHA          = be4c27d81b924407c974b0531be440e0dcd2449e
EXPECTED_STARTING_MAIN_SHA = be4c27d81b924407c974b0531be440e0dcd2449e
STARTING_SHA_MATCH         = true
THREE_MASTER_FILES_READ    = true
```

`FINAL_MAIN_SHA`, `REMOTE_MAIN_SHA`, `LOCAL_REMOTE_MATCH`, `GIT_STATUS_SHORT` : voir §12.

---

## 1. DOCTRINE — AUCUNE RÉOUVERTURE

```text
ONE_CANONICAL_GRAMMAR_CONFIRMED = true
MZ_EQ_M_REOPENED                = false
SECOND_GRAMMAR_CREATED          = false
NEW_GRAMMAR_BRIDGE_CREATED      = false

ZERO_MEMBER_STATE_USED_AS_INDEPENDENT_LAW = false
INTRUDER_USED                             = false
OFF_CRITICAL_ASSUMPTION_USED              = false
```

Aucun objet `zeroMemberState`, `zeroMemberTransition`, `zeroTransitionSuccession`,
`zeroPatternShapeOf`, `zeroFamilyOf`, `hoff`, `offline_*`, `reflectedPair_*` n'entre dans
un énoncé ou une preuve de ce tour.

---

## 2. LE FAIT STRUCTUREL DÉCISIF DE CE TOUR (audit de signatures, P1)

Les deux prémisses de la route terminale
`R_and_aT_window_subexponential_implies_theta_mellin` portent sur des objets qui, une fois
leurs définitions dépliées, **partagent exactement la même pondération, le même domaine
d'indices et la même normalisation** :

```text
rawRWindowEnergy_eq_sum_weighted_R_sq   (Round25G2CNormalizedWindowEnergy.lean:207)
  rawRWindowEnergy r U
    = ∑ j ∈ range (canonicalTHorizon U), gramWindowWeight r U j * (R (j+1))^2

normalizedRWindowEnergy r U  = exp(-2U) * rawRWindowEnergy r U     (ibid.:229)

normalizedATWindowEnergy r U = exp(-2U) *                          (Round26ACorrectedBridge:97)
    ∑ j ∈ range (canonicalTHorizon U), gramWindowWeight r U j * (aT (j+1))^2
```

Avec `R_succ_sub_R_eq_aT : R (n+1) - R n = aT n`, les deux prémisses ne diffèrent donc QUE
par le remplacement de `R(j+1)²` par `(R(j+2) − R(j+1))²`, à pondération identique :

```text
PRÉMISSE 1  :  ∑ w_j · R(j+1)²                      (primitive)
PRÉMISSE 2  :  ∑ w_j · (R(j+2) − R(j+1))²           (incrément exact)
```

Ce fait n'avait jamais été énoncé. Il est la clé de tout le reste du tour.

---

## 3. AUDIT DES STATUTS LOGIQUES DES PRÉMISSES (réponse à §5 du prompt)

### 3.1 `Subexponential normalizedRWindowEnergy` — TERMINALE

```text
THEOREM      = theoremA (Basic.lean:42) : R m = p m - p 0 - θm m
             + enumeration_bookkeeping (Basic.lean:111, THÉORÈME) : θm (m+1) = chebyshevθ (p m)
WHAT_IT_SAYS = R EST l'écart de Chebyshev aux points premiers, au signe et à log p près
```

Donc `normalizedRWindowEnergy` est le carré moyen dyadique pondéré de l'écart de Chebyshev.
Sa sous-exponentialité est le critère classique du carré moyen.

```text
IMPLIES_RH_ALREADY      = true, modulo la prémisse 2
                          (R_and_aT_window_subexponential_implies_theta_mellin
                           → riemann_hypothesis_from_thetaMellin_subexponential)
RH_IMPLIES_CANDIDATE    = true (dictionnaire d'exposants
                          Round25G2CNormalizedWindowEnergy.lean:236-241 : |R| ≤ M·e^{βU}
                          ⟹ énergie ≪ e^{(2β-1)U} ; β = 1/2+ε donne la sous-exponentialité)
CLASSIFICATION          = EXIT_EQUIVALENT
```

### 3.2 `Subexponential normalizedATWindowEnergy` — NON TERMINALE

```text
CANDIDATE_STATEMENT     = ∀ε>0 ∃C>0 ∀U≥0,
                          exp(-2U)·∑ w_j·aT(j+1)² ≤ C·exp(εU)
IMPLIES_RH_ALREADY      = false
RH_IMPLIES_CANDIDATE    = true (non compilé ; sous RH, g ≪ √p·log p et ∑g = x donnent
                          ∑ w·aT² ≪ x²·log²x, donc normalisée ≪ log²x)
USES_ZERO_MEMBER_STATE          = false
USES_OFF_CRITICAL_ASSUMPTION    = false
USES_TERMINAL_LINE_INFORMATION  = false
CLASSIFICATION          = NONTERMINAL
```

**Pourquoi elle ne peut pas impliquer RH.** L'énergie est quadratique en `aT`, donc AVEUGLE
AU SIGNE de `aT`. Or la petitesse de `R = ∑ aT` est exactement un phénomène de compensation
de signes. Une borne sur `∑ w·aT²` autorise `|aT_j| ~ x^{1/2}` de signe constant, ce qui
donne `R ~ x` et donc AUCUNE conclusion sur la ligne critique. C'est la dichotomie déjà
gravée (objet grammatical contraint mais insensible / entrée individuelle sensible mais non
contrainte), ici sous sa forme quantitative : primitive contre incrément.

Au niveau du corpus, le fait est vérifiable et non conjectural : aucun théorème compilé ne
conclut `RiemannHypothesis`, `ρ.re ≤ 1/2` ou `Subexponential thetaMellinLocalEnergy` à
partir de la seule prémisse `aT`. `R_and_aT_window_subexponential_implies_theta_mellin`
exige les DEUX.

### 3.3 Correction de la sémantique du compteur

```text
OPEN_ROUTE_COUNT_SEMANTICS_AUDITED = true

COMPILED_RH_TERMINAL_ROUTE_OPEN_PREMISE_COUNT = 1
  → correct, et UNIQUEMENT au sens : nombre de prémisses ouvertes de la route
    PrimeGapExactMellin choisie.

Ce nombre ne compte PAS les prémisses de toutes les routes terminales compilées.
La route R/aT possède DEUX prémisses ouvertes, dont une EXIT_EQUIVALENT et une NONTERMINAL.
Les deux routes ne sont donc pas de force différente : la route R/aT n'est pas plus faible,
car elle contient déjà une prémisse EXIT_EQUIVALENT.

OPEN_ROUTE_COUNT_DOCUMENTATION_CHANGED = true
WHY = le champ était ambigu ; le maître mathématique porte désormais la portée exacte du
      compteur et l'inventaire par route.
```

---

## 4. FRONT A — quantitatif

```text
A_STATUS = ACTIVE, AUDITÉ, AUCUNE REDÉMONSTRATION

A_EXISTING_THEOREMS_REUSED =
  primeGapExactMellinSubexponential_iff_midpoint_majorant
  primeGapMidpointError_eq_residual
  primeGapMidpointError_eq_Tmode_affine
  primeGapMidpointError_eq_gap_family_sum
  R_eq_Tmode_add_aT_zero
  theoremA, enumeration_bookkeeping
  R_succ_sub_R_eq_aT, R_difference_eq_aT_block, cumulative_aT_eq_R
  sum_Ico_aT_eq_prime_gap_sub_log_block
  rawRWindowEnergy_eq_sum_weighted_R_sq
  VTkernel_aT_eq_sum_weighted_R_sq

A_EXACT_COMPOSITION_REACHED = identification exacte du couple (primitive, incrément) sous
  pondération de Gram commune (§2), et classification logique des deux prémisses (§3).

A_NONTERMINAL_CONTROL_FOUND = true, mais il porte sur l'INCRÉMENT (prémisse 2), jamais sur
  la primitive. Le verrou de taille de FRONT A (LOCK-10AC-SIZE) porte, lui, sur la
  PRIMITIVE `E_k = R k + …`, donc reste EXIT_EQUIVALENT. Aucun contrôle non terminal
  n'existe sur la primitive.
```

---

## 5. FRONT B — composition de l'unique grammaire

```text
B_STATUS = ACTIVE, RÉALISÉ CE TOUR
B_CANONICAL_GRAMMAR_USED = true
B_MZ_EQ_M_USED = true
```

Le Tour 10AC déclarait honnêtement `B2_ZERO_GRAMMAR_ACTUALLY_USED = false` : aucune route
atteignant `RiemannHypothesis` n'utilisait effectivement l'égalité des deux réalisations.
**C'est corrigé ce tour.**

```text
CANONICAL_GRAMMAR_PRIME_REALIZATION_USED =
  innovationJ / normalizedInnovationWindowEnergy, via innovationJFrom p gnat
  (innovationJFrom_p_gnat_eq)

CANONICAL_GRAMMAR_ZERO_RECONSTRUCTED_REALIZATION_USED =
  normalizedInnovationWindowEnergyFrom zerosPrimePosition zerosPrimeGap

MZ_EQ_M_USED = true, via
  zero_reconstructed_normalized_innovation_window_energy_eq
  (Round26M56ZeroMetaPatternScaleRigidity.lean:147), elle-même issue de
  zero_reconstructed_any_derived_object_eq

WHOLE_CONSTELLATION_CARRIER_PRESERVED = true
  (l'égalité est exacte : termes diagonaux, TOUS les termes croisés, pondération de Gram
   entière, sur `range (canonicalTHorizon U)` complet ; rien n'est sommé ni supposé
   se compenser)
```

### Classification des résultats B audités

```text
canonicalTEnergy_eq_sum_grammar_pair_classes                  EXACT_REPRESENTATION
normalizedRWindowEnergy_eq_sum_grammar_pair_classes           EXACT_REPRESENTATION
normalizedATWindowEnergy_eq_sum_grammar_classes               EXACT_REPRESENTATION
zero_reconstructed_canonical_T_energy_eq_canonicalTEnergy     EXACT_RECOMPOSITION
zero_reconstructed_canonical_T_energy_grammar_partition_eq    EXACT_RECOMPOSITION
zero_reconstructed_normalized_innovation_window_energy_eq     EXACT_RECOMPOSITION
transformation_conditioned_increment_decomposition            EXACT_REPRESENTATION
zero_reconstructed_transformation_conditioned_increment_...   EXACT_RECOMPOSITION
normalizedATWindowEnergy_le_innovation_energy                 ONE_SIDED_BOUND
normalizedInnovationWindowEnergy_le_AT                        ONE_SIDED_BOUND (réciproque)
normalizedCoboundaryWindowEnergy_subexponential               SUBEXPONENTIAL (inconditionnel)
riemann_hypothesis_from_R_and_innovation_window_subexponential TERMINAL_IMPLICATION (nouveau)

B_RESULT_CLASSIFICATION = EXACT_RECOMPOSITION + SUBEXPONENTIAL_TRANSFER + TERMINAL_IMPLICATION
```

Aucune identité exacte n'a été transformée en borne. Les seules bornes utilisées
(`..._le_innovation_energy`, `..._le_AT`) étaient déjà compilées.

---

## 6. FRONT C — transport

```text
C_STATUS = ACTIVE_SUPPORTING_WORKSTREAM, AUDITÉ SANS REFAIRE
```

Chaîne auditée, inconditionnelle, sans hypothèse nouvelle :

```text
ZeroSource → sourceZeroChannel → sourceSmoothedZeroFormula → sourceSmoothedZeroPrimitive
  smoothedZeroPrimitive_eq_arithmetic  (ZetaSmoothedUnsmoothingP5.lean:98,  x > 1)
  smoothedZeroPrimitive_nat_difference (ibid.:106)
→ psi
  psiRecoveredFromZeros_eq_psi (ibid.:129, x ≥ 2) : psiRecoveredFromZeros x = Chebyshev.psi x
→ theta
  thetaPsiPrimePowerCorrection_le_sqrt_mul_log (Round25M50:234) : psi − theta ≤ 2√x·log x
  thetaPsiPrimePowerCorrection_local_energy_polynomial
  thetaPsiCorrectionMellinLocalEnergy_polynomialGrowth
→ R / aT
  enumeration_bookkeeping (THÉORÈME) : θm (m+1) = chebyshevθ (p m)
  theoremA : R m = p m − p 0 − θm m
  R_succ_sub_R_eq_aT : aT n = R (n+1) − R n
→ encodeZeroGrammar → M^Z = M
  encodeZeroGrammar_canonical_eq_prime_grammar (ZeroPrimeGrammarCapture.lean:351)
```

```text
C_ZERO_SOURCE_TO_PRIME_HISTORY = CLOSED
C_PSI_REACHED   = true  (égalité EXACTE, inconditionnelle)
C_THETA_REACHED = true  (correction explicite bornée, énergie polynomiale)
C_R_REACHED     = true  (theoremA + enumeration_bookkeeping, identités exactes)
C_AT_REACHED    = true  (R_succ_sub_R_eq_aT)

C_EXACT_MISSING_EDGE = NONE
```

**Précision sur le maillon nommé au Tour 10AC.** 10AC localisait un maillon absent entre
l'incrément de `smoothedVonMangoldtSum` aux points premiers et `aT`. Ce constat reste exact
et n'est PAS rétracté : il concerne la route C1 par table/télescopage par zéro
(`zeroPrimeStepContribution`). Il ne concerne pas la chaîne ci-dessus, qui passe par
`psiRecoveredFromZeros_eq_psi` — une égalité globale, non un télescopage par zéro. Les deux
constats coexistent : le transport GLOBAL est fermé, le transport PAR ZÉRO ne l'est pas.

Ce que C ne fournit pas, et ne peut pas fournir par transport seul : une LOI DE TAILLE. Le
transport est une suite d'égalités et de corrections bornées ; il préserve l'information
sans la contraindre.

---

## 7. HYPOTHÈSES H1 / H2 / H3

### H1 — recomposition quadratique par familles

```text
H1_STATUS         = NOT_PRE_REGISTERED, NOT_EXECUTED
H1_PRE_REGISTERED = false
H1_EXECUTED       = false
```

**Motif, conforme au prompt §12 et §15-V1.** La condition d'ouverture était : « seulement si
l'audit symbolique montre que H1 peut fournir un maillon réellement utile ». L'audit montre
le contraire. Les sommes partielles par famille `S_d(k) = ∑_{n<k, gnat n = d} aT n` et leur
recomposition `R(k) = ∑_d S_d(k)` portent sur la PRIMITIVE `R`. Or §3.1 établit que toute
contrainte quantitative sur la primitive est EXIT_EQUIVALENT. Une compensation entre
familles, même certifiée numériquement à toute échelle testée, produirait donc au mieux un
candidat de force RH — jamais le mécanisme intermédiaire non terminal cherché.

La mesure Q7 du Tour 10AC (compensation massive et structurée, familles `d ≤ 10` négatives
et `d ≥ 12` positives) reste un acquis expérimental valide et n'est pas rétractée ; elle
documente la primitive, non un mécanisme non terminal.

```text
H1_RESULT = écarté par l'audit, sans expérience. Aucune expérience inutile n'a été lancée.
H1_PRODUCES_NONTERMINAL_BOUND = false (par construction : cible = primitive)
```

### H2 — contrôle via l'innovation existante

```text
H2_STATUS = EXÉCUTÉE ET RÉUSSIE (formellement, compilé)
```

L'obstacle identifié par 10AC (« le théorème de transport borne `|∑ innovation|`, LINÉAIRE,
alors que le verrou est QUADRATIQUE en `E_k` ; le transport devra être appliqué à
l'intérieur du carré ») est **contourné, non surmonté** : il n'est pas nécessaire
d'appliquer le transport à l'intérieur du carré, parce que le transport quadratique existe
DÉJÀ au niveau de l'énergie, et n'avait simplement jamais été composé :

```text
normalizedATWindowEnergy_le_innovation_energy     (déjà compilé, quadratique)
normalizedInnovationWindowEnergy_le_AT            (déjà compilé, réciproque)
normalizedCoboundaryWindowEnergy_subexponential   (déjà compilé, INCONDITIONNEL)
```

```text
H2_COMPOSITION_RESULT =
  normalizedATWindowEnergy_subexponential_of_innovation
  normalizedInnovationWindowEnergy_subexponential_of_AT
  → les deux prémisses sont ÉQUIVALENTES en sous-exponentialité, sans perte

  riemann_hypothesis_from_R_and_innovation_window_subexponential
  riemann_hypothesis_from_R_and_zero_reconstructed_innovation_window_subexponential

H2_PRODUCES_NONTERMINAL_BOUND = false — ATTENTION, LECTURE EXACTE :
  H2 produit une PRÉMISSE non terminale portée par l'innovation grammaticale et par la
  réalisation reconstruite depuis les zéros. Elle ne produit AUCUNE BORNE PROUVÉE.
  La prémisse reste ouverte.

IS_NEW_PREMISE_EXIT_EQUIVALENT = false
IS_NEW_PREMISE_RH_EQUIVALENT   = false
STATUS_DE_LA_NOUVELLE_PRÉMISSE = OPEN, NONTERMINAL
```

La route entière reste néanmoins de force RH, car sa PREMIÈRE prémisse
(`normalizedRWindowEnergy`) est EXIT_EQUIVALENT. H2 n'affaiblit pas la route.

### H3 — relation structurelle entre R et aT

```text
H3_STATUS = AUDITÉE ; MÉCANISMES DÉJÀ PRÉSENTS ; COMPOSITION TENTÉE ; OBSTRUCTION LOCALISÉE
```

Conformément au prompt §14, la recherche a porté d'abord sur le corpus et Mathlib. Les
inégalités classiques demandées y sont **déjà instanciées** — aucune théorie nouvelle à
importer :

```text
centered_R_sq_le_card_mul_sum_aT_sq          Poincaré discret centré  (Promoted:150)
R_sq_le_card_mul_sum_aT_sq                   corollaire sans bord     (Promoted:158)
R_sq_le_param_young_aT_energy_add_boundary    Young paramétré          (AdjacentBlock:1318)
R_eq_centered_add_boundary                    décomposition bord/centre (Promoted:168)
VTkernel_aT_eq_sum_weighted_R_sq              représentation de Gram   (VTkernelGram:295)
rawRWindowEnergy_eq_sum_weighted_R_sq         idem, fenêtrée           (NormalizedWindow:207)
gramWeight_R_sq_le_VTkernel_aT                terme unique ≤ total     (ForwardRec:262)
gramWeight_eq_windowKernel_deriv              poids = dérivée du noyau (AdjacentBlock:205)
```

`H3_COMPOSITION_RESULT` — le fait structurel §2, puis la tentative de collapse :

```text
aT(j+1)² = (R(j+2) − R(j+1))² ≤ 2·R(j+2)² + 2·R(j+1)²

⟹ ∑ w_j·aT(j+1)² ≤ 2·∑ w_j·R(j+2)²  +  2·rawRWindowEnergy r U
                     ^^^^^^^^^^^^^^^
                     SOMME DÉCALÉE
```

Pour conclure `PRÉMISSE 1 ⟹ PRÉMISSE 2` — ce qui ramènerait la route R/aT à UNE seule
prémisse — il faut majorer `∑_j w_j·R(j+2)²` par `C·∑_i w_i·R(i+1)²`, donc disposer d'une
comparabilité des poids de Gram ADJACENTS :

```text
w_j ≤ C · w_{j+1}     avec w_j = gramWindowWeight r U j
```

`gramWeight_eq_windowKernel_deriv` montre que `w_j` est exactement une longueur d'écart
premier tronquée à la fenêtre. La comparabilité demandée est donc une borne sur les
RAPPORTS D'ÉCARTS PREMIERS CONSÉCUTIFS — quantité non bornée et objet d'un problème ouvert
en théorie analytique des nombres. La composition échoue exactement là, et nulle part
ailleurs.

```text
H3_PRODUCES_NONTERMINAL_BOUND = false
H3_OBSTRUCTION = incomparabilité des poids de Gram adjacents (rapports d'écarts consécutifs)
```

Ce n'est ni une impossibilité, ni une réfutation. C'est la localisation exacte de l'arête.

---

## 8. RÉPONSE À LA QUESTION CENTRALE (§9 et §24 du prompt)

> Existe-t-il, dans le corpus actuel ou par composition immédiate, une loi NON TERMINALE,
> NON RH-ÉQUIVALENTE et NON CIRCULAIRE contrôlant quantitativement l'accumulation de `aT`,
> `R` ou de leurs énergies ?

```text
EXISTING_NONTERMINAL_CONTROL_FOUND = true
NEW_NONTERMINAL_CANDIDATE_SURVIVES = true (le même, sous forme d'innovation)
```

**Réponse précise, en trois parties.**

1. **Sur l'INCRÉMENT `aT` : OUI.** `Subexponential normalizedATWindowEnergy` — et, de façon
   désormais prouvée équivalente, `Subexponential normalizedInnovationWindowEnergy` — est un
   contrôle quantitatif non terminal, non RH-équivalent, non circulaire, déjà présent dans
   le corpus comme prémisse d'une route terminale compilée. Ce tour l'a rendu utilisable sur
   l'innovation grammaticale et sur la réalisation reconstruite depuis les zéros.

2. **Sur la PRIMITIVE `R` : NON.** Par `theoremA` + `enumeration_bookkeeping`, `R` EST
   l'écart de Chebyshev. Tout contrôle quantitatif de son énergie fenêtrée est le critère
   classique du carré moyen, donc EXIT_EQUIVALENT. Aucun mécanisme intermédiaire n'existe
   sur la primitive, et l'audit explique pourquoi il n'en existera pas par ces objets : la
   petitesse de `R` est une compensation de signes, qu'aucune énergie quadratique
   (aveugle au signe) ne peut produire.

3. **Conséquence stratégique.** Le contrôle non terminal existe, mais il est COUPLÉ à une
   prémisse EXIT_EQUIVALENT dans la seule route qui l'emploie. Il ne suffit donc pas. Le
   progrès réel de ce tour n'est pas d'affaiblir la cible, mais de séparer proprement les
   deux natures — incrément contrôlable non terminalement, primitive terminale — et de
   porter la partie non terminale sur les objets grammaticaux et reconstruits.

---

## 9. LA PLUS PETITE ARÊTE RÉELLEMENT ABSENTE

```text
SMALLEST_GENUINELY_NEW_NONTERMINAL_STATEMENT =

  STABILITÉ PAR DÉCALAGE DE L'ÉNERGIE R PONDÉRÉE PAR GRAM

  ∃ C > 0, ∀ r ≥ 1, ∀ U ≥ 0,
    ∑_{j < canonicalTHorizon U} gramWindowWeight r U j · (R (j+2))²
      ≤ C · ∑_{j < canonicalTHorizon U} gramWindowWeight r U j · (R (j+1))²
        + (terme sous-exponentiel)
```

```text
IS_IT_EXIT_EQUIVALENT = false
  N'implique pas RH : c'est une COMPARAISON entre deux énergies, pas une borne sur l'une
  d'elles. Les deux membres peuvent croître arbitrairement en restant comparables.
IS_IT_RH_EQUIVALENT  = false
  Impliquée par RH (sous RH les deux membres sont bornés) ; ne l'implique pas.
CIRCULARITY_CHECK    = PASSED
  L'énoncé ne mentionne ni zéro, ni ζ, ni ligne critique. Construit depuis `p`, `R`,
  `gramWindowWeight` seuls. N'utilise ni zeroMemberState, ni hypothèse hors ligne critique,
  ni information terminale.
CLASSIFICATION §18   = NONTERMINAL
```

**Ce qu'elle apporterait, exactement.** Elle collapserait les DEUX prémisses de la route
R/aT en UNE (`PRÉMISSE 1 ⟹ PRÉMISSE 2`), supprimant une prémisse ouverte du dépôt.

**Ce qu'elle n'apporterait pas, et il faut le dire.** Elle ne rapprocherait pas de RH : la
prémisse survivante serait la prémisse EXIT_EQUIVALENT. Sa valeur est de nettoyage
structurel, non de progrès terminal. Elle est publiée comme telle.

### Deux routes distinctes sur cette arête (§P7)

```text
ROUTE_1 = comparabilité des poids
  Établir w_j ≤ C·w_{j+1} sur les indices de poids non nul, via
  gramWeight_eq_windowKernel_deriv (le poids EST une longueur d'écart tronquée) plus une
  borne sur les rapports d'écarts premiers consécutifs.
  OBSTACLE CONNU : les rapports d'écarts consécutifs ne sont pas bornés. Route probablement
  fermée sous cette forme brute ; à tenter seulement sous moyennisation.

ROUTE_2 = réindexation d'Abel de la somme décalée
  Écrire ∑_j w_j·R(j+2)² comme ∑_i w_{i-1}·R(i+1)² et absorber le décalage d'indice par
  sommation par parties sur le noyau `min (p (i+1)) X`, dont la monotonie est déjà prouvée
  (min_sub_min_eq_min_sub_max_zero_sub, gramWindowWeight_nonneg,
  gramWindowWeight_sum_le_exp). Ne demande AUCUNE borne sur les écarts : le décalage porte
  sur le noyau, pas sur les rapports.
  ROUTE PRIVILÉGIÉE.
```

Les deux routes sont réellement distinctes : ROUTE_1 est arithmétique (écarts premiers),
ROUTE_2 est structurelle (monotonie du noyau de fenêtre). Aucune expérience numérique ne les
discrimine — leur différence est purement démonstrative — donc, conformément à §P8, **aucune
expérience n'a été pré-enregistrée pour cette arête.**

---

## 10. FORMEL

```text
NEW_OBJECTS_CREATED = 0
  Aucun `def`, aucune `structure`, aucun `abbrev`. Toutes les prémisses et conclusions sont
  écrites avec les objets existants.

NEW_LEMMAS_CREATED = 5
  Fichier : formalization/rh_gap_criterion/RhGapCriterion/Round26B4InnovationTerminalPremise.lean

  1. normalizedCoboundaryWindowEnergy_subexponential_shift
       {r s : ℝ} (hr : 1 ≤ r) (hs : 0 ≤ s) :
         Subexponential (fun U => normalizedCoboundaryWindowEnergy r (U + s))

  2. normalizedATWindowEnergy_subexponential_of_innovation
       {r s : ℝ} (hr : 1 ≤ r) (hs : 0 ≤ s)
       (hJ : Subexponential (fun U => normalizedInnovationWindowEnergy r (U + s))) :
         Subexponential (fun U => normalizedATWindowEnergy r (U + s))

  3. normalizedInnovationWindowEnergy_subexponential_of_AT
       (réciproque exacte de 2)

  4. riemann_hypothesis_from_R_and_innovation_window_subexponential
       (hR : Subexponential (fun U => normalizedRWindowEnergy 2 (U + Real.log 2)))
       (hJ : Subexponential (fun U => normalizedInnovationWindowEnergy 2 (U + Real.log 2))) :
         RiemannHypothesis

  5. riemann_hypothesis_from_R_and_zero_reconstructed_innovation_window_subexponential
       (hR : …)
       (hJZ : Subexponential (fun U =>
              normalizedInnovationWindowEnergyFrom zerosPrimePosition zerosPrimeGap 2
                (U + Real.log 2))) :
         RiemannHypothesis
```

Un nouveau FICHIER a été créé (aucun module existant ne voit simultanément
`Round26ACorrectedBridge`, `Round26M58ScaleFourEquivalence` et
`Round26M56ZeroMetaPatternScaleRigidity`). Ce n'est pas un nouvel OBJET mathématique.

```text
SORRY = 0
ADMIT = 0
NEW_AXIOMS = 0
AXIOMS = [propext, Classical.choice, Quot.sound]   (les 5, vérifié par #print axioms in-file)
LEAN_BUILD = lake build RhGapCriterion → succès, 8835 jobs (8834 avant ce tour)
LINT = propre (aucun warning sur le nouveau fichier)
```

### Dossier anti-redémonstration (§16)

```text
TARGET_CLAIM = transfert de sous-exponentialité innovation ↔ aT, puis substitution dans la
               route terminale, puis énoncé sur la réalisation reconstruite.

EXACT_SEARCH_QUERIES =
  "Subexponential (fun U => normalizedATWindowEnergy"
  "Subexponential (fun U => normalizedInnovationWindowEnergy"
  "Subexponential (fun U => normalizedRWindowEnergy"
  grep Subexponential dans Round26B4InnovationEnergy.lean
  git log --all -S "Subexponential (fun U => normalizedATWindowEnergy" -- '*.lean'
  git log --all -S "Subexponential (fun U => normalizedInnovationWindowEnergy" -- '*.lean'

CURRENT_FILES_SEARCHED    = RhGapCriterion/ intégralement (3488 déclarations extraites et
                            filtrées ; inventaire aT / R / window / energy)
HISTORICAL_FILES_SEARCHED = archive/, before_v8_clean/, forensics/, ip_deposit/, doc/, docs/,
                            research/ + historique git complet (--all) par contenu (-S)

CLOSEST_EXISTING_THEOREMS = normalizedATWindowEnergy_le_innovation_energy,
                            normalizedInnovationWindowEnergy_le_AT,
                            normalizedCoboundaryWindowEnergy_subexponential,
                            R_and_aT_window_subexponential_implies_theta_mellin

WHY_NONE_ALREADY_PROVES_TARGET = les trois premiers sont des énoncés PONCTUELS en `U`
  (inégalités entre valeurs) ou une sous-exponentialité NON DÉCALÉE ; aucun ne conclut une
  sous-exponentialité de `normalizedATWindowEnergy`. Le seul occurrence de cette formule dans
  tout l'historique du dépôt est en position d'HYPOTHÈSE (Round26ACorrectedBridge:438,
  introduite en b81c9a99). Aucun transfert AT↔innovation n'a jamais existé.

WHY_COMPOSITION_ALONE_DOES_NOT_PROVE_TARGET = la composition EST la preuve ; c'est
  précisément pourquoi le tour ne crée aucun contenu mathématique. Le pas non trivial est le
  décalage `U ↦ U + log 2` exigé par la route terminale, absent du corpus (aucun lemme
  générique de décalage de `Subexponential` n'existe) et fourni ici en 1er lemme.

WHY_TARGET_IS_NOT_EXIT_EQUIVALENT = §9 ci-dessus, et §3.2 pour la prémisse.
WHY_TARGET_IS_NOT_RH_EQUIVALENT   = §3.2 (aveuglement au signe).
NEW_LEMMA_MINIMALITY = 5 lemmes, dont 1 décalage technique, 2 transferts réciproques,
  2 substitutions terminales. Aucun ne peut être retiré sans perdre l'énoncé final.
```

### Cartographie sémantique (§19)

```text
MATHEMATICAL_STEP_ID = 10AF-B1
SEMANTIC_PARENT_STATEMENT = composer les conséquences déjà démontrées de M^Z = M et des
  objets collectifs existants (sémantique §8, front B), sans créer de seconde grammaire
MATHEMATICAL_STATEMENT =
  riemann_hypothesis_from_R_and_zero_reconstructed_innovation_window_subexponential

CANONICAL_GRAMMAR_USED = CompleteGrammarBlock (via innovationJFrom / le couple position-écart)
PRIME_REALIZATION_USED = innovationJFrom p gnat = innovationJ
ZERO_RECONSTRUCTED_REALIZATION_USED =
  normalizedInnovationWindowEnergyFrom zerosPrimePosition zerosPrimeGap
MZ_EQ_M_USED = true

WHAT_INFORMATION_IS_PRESERVED = la totalité de l'énergie fenêtrée : chaque terme diagonal,
  chaque terme croisé, la pondération de Gram entière, l'horizon complet. L'égalité
  reconstruite/canonique est exacte.
WHAT_INFORMATION_IS_DISCARDED = le cobord grammatical `phiOf (n+1) − phiOf n`, et des
  facteurs multiplicatifs universels 2.
WHY_DISCARDED_INFORMATION_IS_IRRELEVANT = `phiOf` est à valeurs dans `[0,1]`
  (`phiOf_mem_zero_one`), donc son énergie normalisée décroît comme `exp(−U)` : elle est
  INCONDITIONNELLEMENT sous-exponentielle et ne peut ni créer ni détruire la
  sous-exponentialité. Les facteurs 2 sont universels, absorbés par la constante `C` de
  `Subexponential`.
WHOLE_CONSTELLATION_CARRIER_PRESERVED = true

UPSTREAM_PROVED_ACQUIS = normalizedATWindowEnergy_le_innovation_energy,
  normalizedInnovationWindowEnergy_le_AT, normalizedCoboundaryWindowEnergy_subexponential,
  zero_reconstructed_normalized_innovation_window_energy_eq,
  R_and_aT_window_subexponential_implies_theta_mellin,
  riemann_hypothesis_from_thetaMellin_subexponential
DOWNSTREAM_TARGET = RiemannHypothesis
EXACT_NEW_INFORMATION = la prémisse non terminale de la route terminale peut être portée par
  l'innovation grammaticale, et donc par la réalisation reconstruite depuis la source
  complète des zéros, sans hypothèse supplémentaire et sans perte.

STATUS = SEMANTICALLY_MAPPED
```

---

## 11. VERROUS ET ÉTAT TERMINAL

```text
CERTIFIED_NEW_LOCKS = 0
```

Aucun verrou nouveau n'est déclaré. `LOCK-10AC-SIZE` reste le verrou de taille, inchangé et
non renommé. Les prémisses discutées ici ne sont pas des verrous : ce sont des prémisses
ouvertes d'une route compilée, classées exactement.

```text
SEMANTIC_OPEN_LOCK_COUNT = NOT_CERTIFIED

COMPILED_RH_TERMINAL_ROUTE_OPEN_PREMISE = PrimeGapExactMellinSubexponential
  (route PrimeGapExactMellin : 1 prémisse, EXIT_EQUIVALENT)

ROUTE R/aT : 2 prémisses ouvertes
  Subexponential normalizedRWindowEnergy            EXIT_EQUIVALENT
  Subexponential normalizedInnovationWindowEnergy   NONTERMINAL, OPEN
  (équivalente à la prémisse aT, prouvé ce tour dans les deux sens)

RIEMANN_HYPOTHESIS_COMPILED = false
```

---

## 12. VERDICT

```text
FINAL_VERDICT = V1_EXISTING_NONTERMINAL_CONTROL_FOUND
```

Justification, et limite exacte :

* Un mécanisme quantitatif intermédiaire NON terminal existe bien déjà dans le corpus :
  le contrôle de l'énergie fenêtrée de l'INCRÉMENT (`aT`, équivalemment l'innovation).
* Conformément à §15-V1, seule la composition minimale a été formalisée (5 lemmes, 0 objet),
  et aucune expérience n'a été lancée.
* **Limite à ne pas sur-lire :** ce mécanisme ne suffit pas. Dans la seule route qui
  l'emploie, il est couplé à une prémisse EXIT_EQUIVALENT. Le tour ne réduit pas la force de
  la cible terminale et ne prouve aucune borne. `RIEMANN_HYPOTHESIS_COMPILED = false`.

```text
NEXT_EXACT_ATTACK =
  1. ROUTE_2 de §9 : stabilité par décalage de l'énergie R pondérée par Gram, par sommation
     par parties sur le noyau `min (p (i+1)) X`. Objectif : collapser la route R/aT à une
     seule prémisse. Gain = nettoyage structurel, PAS un progrès terminal.
  2. Attaquer la prémisse NON terminale elle-même :
     Subexponential normalizedInnovationWindowEnergy, désormais énonçable sur la réalisation
     reconstruite. C'est le seul objectif ouvert du dépôt qui ne soit pas de force RH.
     Contenu arithmétique exact : ∑_{p_j ≤ x} (longueur d'écart) · innovationJ(j)² ≪ x^{2+ε}.
  3. Ne PAS attaquer la primitive `R` par recomposition de familles : §3.1 et §7-H1
     montrent que toute cible de cette forme est EXIT_EQUIVALENT.
```

```text
NEXT_TOUR_AUTHORIZED = false
```

---

## 13. GIT FINAL

```text
STARTING_MAIN_SHA  = be4c27d81b924407c974b0531be440e0dcd2449e
FINAL_MAIN_SHA     = dbb34265372df950effbf7255aa42382c6195d5e
REMOTE_MAIN_SHA    = dbb34265372df950effbf7255aa42382c6195d5e
LOCAL_REMOTE_MATCH = true
GIT_STATUS_SHORT   = clean
```
