# TOUR 10AK — RÉSULTATS

```text
STARTING_MAIN_SHA = f2b2cc395d6f04b9c31f425a880adbfa749b18bd
PREREGISTRATION_SHA = 04edcc7f  (gelée AVANT tout calcul)
NEW_MODULE = RhGapCriterion/Round26AKPrimeForcedRatioRecurrence.lean
EXPERIMENTS_ARE_PROOF_PREMISES = false
```

## 1. Le fait structurel qui organise tout le tour

`reflectedPairRatio_scale` (Tour 10AJ) transporte l'exposant sous forme complexe
`(reflectConjZero ρ : ℂ) - (ρ : ℂ)`. Cet exposant est en réalité un RÉEL :

```text
(1 - conj ρ) - ρ = 1 - (ρ + conj ρ) = 1 - 2·Re ρ
```

`CLAIM_ID = AK-1`
`CLAIM_TYPE = THEOREM`
`EXACT_STATEMENT` — `reflectedPairRatio_exponent_eq_ofReal`
`FORMAL_EVIDENCE` — module ci-dessus, aucune hypothèse, axiomes `[propext, Classical.choice, Quot.sound]`
`INFORMATION_LOST` = aucune : c'est une identité, pas une projection. Aucun `Complex.re` n'est
appliqué à un porteur ; c'est l'exposant lui-même qui EST réel.

Conséquence (`reflectedPairRatio_eq_rpow_mul_one`) :

```text
reflectedPairRatio ρ x = x^(1-2·Re ρ) · reflectedPairRatio ρ 1
```

Le porteur terminal choisi au Tour 10AJ est une famille à UN paramètre réel.

## 2. Ce qui a été compilé

```text
§1  reflectedPairRatio_exponent_eq_ofReal
    reflectedPairRatio_scale_rpow
    reflectedPairRatio_eq_rpow_mul_one

§2  rpow_eq_rpow_of_ne_forces_exponent_zero                     (contrôle générique)
    reflectedPairRatio_eq_at_distinct_positive_scales_forces_critical_line   ← mission §5
    reflectedPairRatio_eq_one_of_critical_line
    reflectedPairRatio_eq_at_distinct_positive_scales_iff_critical_line
    reflectedPairRatio_eq_at_distinct_primes_forces_critical_line            ← mission §5

§3  two_scale_ratio_relation_depends_only_on_re
    two_scale_ratio_relation_height_and_multiplicity_blind
    two_scale_ratio_relation_scale_arithmetic_blind

§4  PrimeForcedTwoScaleRatioRecurrence   /  PrimeScaleForcedRatioRecurrence

§5  critical_line_of_primeForcedTwoScaleRatioRecurrence
    riemann_hypothesis_of_primeForcedTwoScaleRatioRecurrence
    riemann_hypothesis_of_primeScaleForcedRatioRecurrence
    primeForcedTwoScaleRatioRecurrence_iff_riemannHypothesis
    primeScaleForcedRatioRecurrence_iff_riemannHypothesis
    primeScaleForcedRatioRecurrence_iff_primeForcedTwoScaleRatioRecurrence

§6  two_scale_ratio_relation_reflection_blind
    primeForcedTwoScaleRatioRecurrence_of_scale_four_subexponential
    primeScaleForcedRatioRecurrence_of_scale_four_subexponential
```

```text
SORRY_COUNT = 0
ADMIT_COUNT = 0
NEW_AXIOMS = 0
AXIOMS = propext, Classical.choice, Quot.sound   (17/17 théorèmes)
lake build = 8839 jobs, succès
```

MATH-F12 (`two-scale recurrence → critical line`) et MATH-F13 (globalisation) passent de
`TO COMPILE` à `CLOSED`.

## 3. Résultats expérimentaux (préenregistrés)

Précision `mp.dps = 40`, seuil `1e-10`.

```text
P0  exposant réel = 1-2β        4500 triplets   max|E1| = 2.2e-39   max|E2| = 2.3e-41   PASS
C1  ON-line  max E3 = 0.0                                                                PASS
C2  OFF-line min E3 = 7.97e-3                                                            PASS
C3  ρ générique sans relation zêta : comportement IDENTIQUE  → PRIME_CONTENT_IS_DECORATIVE
C4  hauteurs 1 … 9999 à β fixé : valeur de vérité INCHANGÉE  → HEIGHT_BLIND
C5  multiplicités {1,2,3,7}     : valeur de vérité INCHANGÉE  → MULTIPLICITY_BLIND
C6  grille première vs grille non première : INCHANGÉE        → PRIME_LABEL_BLIND
```

### EXP-H1 — répétitions de contexte grammatical sur les vrais premiers

Contexte gelé avant calcul : `(gap(m), gap(m+1), gap(m-1), gap(m)%6, (gap(m)+gap(m+1))%6)`.

```text
PILOT    10 000 premiers   contextes distincts    1 731   répétés    1 011   paires        104 890
RANKING 100 000 premiers   contextes distincts    6 812   répétés    4 406   paires      5 220 975
HOLDOUT  10^6  premiers    contextes distincts   21 512   répétés   15 276   paires    296 857 968
```

Test PASS-H1 sur le holdout (lu une seule fois, critères gelés) :

```text
répétitions de contexte à échelles distinctes testées = 3000
violations (ratio NON égal)                            = 3000
première violation : contexte (4,2,2,4,0) aux premiers 7 et 13, défaut 0.0789475
EXP-H1 = FAIL-H1  (H1 réfutée expérimentalement)
```

Lecture : les répétitions de contexte grammatical sont massivement abondantes (2.97·10⁸ paires
au holdout) et n'imposent AUCUNE égalité du rapport. L'abondance n'était pas une évidence pour
H1 ; le préenregistrement l'avait explicitement noté.

### EXP-H6 — échelle quatre

```text
ON  β=0.5     défaut 0.0           4^(1-2β) = 1.0
OFF β=0.6     défaut 0.16416       4^(1-2β) = 0.75785828
OFF β=0.51    défaut 0.0263026     4^(1-2β) = 0.97265495
GENERIC 1.7+3i défaut 0.0101122    4^(1-2β) = 0.035896824
```

Le comportement est identique sur un `ρ` générique sans relation zêta → `GRAMMAR_IS_NOT_CAUSAL`.

## 4. Fiches d'hypothèses

### H1 — PRIME-GRAMMAR EQUIVARIANCE

```text
MECHANISM          transformation première canonique transportant la ligne complexe
FORMAL_SUPPORT     LOW
THEORETICAL_SUPPORT LOW
EXPERIMENTAL_SUPPORT REFUTED (3000/3000 violations, holdout)
PRIME_CONTENT      décoratif (C3, C6 compilés en §3.c)
GRAMMAR_CONTENT    décoratif (§3.a, §3.b compilés)
CIRCULARITY_RISK   LOW
RESTATEMENT_RISK   n/a
VERDICT            REJECT — le mécanisme consomme des données (hauteur, multiplicité,
                   étiquettes, ligne) auxquelles la conclusion visée est PROUVABLEMENT aveugle
FALSIFIER_MET      oui : PASS-H1 non réalisé, FAIL-H1 réalisé
```

### H2 — LABELLED REFINEMENT COCYCLE

```text
MECHANISM          deux chemins de raffinement, fermeture VALUE-LEVEL
FORMAL_SUPPORT     LOW
OBSTRUCTION        `scaleBlockIndex_four_mul_disjoint` (Round26B4ForwardRecurrenceAttempt)
                   les blocs d'échelle sont index-DISJOINTS : aucun terme commun à télescoper
VERDICT            REJECT (même argument de cécité que H1 : la cible ne voit pas les étiquettes)
```

### H3 — PRIME-GRID CHARACTER RECURRENCE

```text
H3a  two distinct scales + ratio equality → Re=1/2     COMPILED (§2.b, §2.e)
H3b  prime/grammar law → that ratio equality           = MATH-F11, reste OUVERT
VERDICT  H3a PROMOTE→CLOSED ; H3b est le verrou lui-même, non un mécanisme
```

H3a n'est jamais présenté comme solution de H3b.

### H4 — ANALYTIC UNIQUENESS + PRIME GRAMMAR

```text
WHAT_DOES_P_ADD_BEYOND_PRIME_DETERMINATION = (vide)
```

Aucune propriété `P` candidate n'a été identifiée qui ajoute quoi que ce soit à
`primeDeterminedZeroSource_eq_canonical` et qui ne soit pas déjà aveugle par §3.

```text
VERDICT  RESTATEMENT
```

### H5 — ZERO-ORDER / PRIME-ORDER RIGIDITY

```text
Recherche d'un pont positionnel exact entre `zeroOrderKey` et l'ordre premier : aucun theorem
du dépôt ne relie les deux ordres.
VERDICT  NO_BRIDGE_FOUND  (aucune correspondance fabriquée par analogie)
```

### H6 — SCALE-FOUR PHASE-CARRYING INTERTWINING

```text
CIBLE  reflectedPairRatio ρ (4x) = reflectedPairRatio ρ x
STATUT Cette égalité est, par §2.d, EXACTEMENT Re ρ = 1/2 (cas x≠4x).
       Elle est donc terminale, pas un mécanisme.
CONTRÔLE Le même effet survit sur ρ générique → GRAMMAR_IS_NOT_CAUSAL
VERDICT  TERMINAL_RESTATEMENT
```

```text
TOP_ROUTE = aucune des six ne fournit un mécanisme pour MATH-F11
WHY = les six proposent de faire porter la charge par des données (grammaire, étiquettes,
      hauteur, multiplicité, primalité des échelles, défaut de paire réfléchie) dont
      l'indifférence de la cible est maintenant COMPILÉE (§3, §6.a).
```

## 5. Test de suppression load-bearing (mission §19)

```text
REMOVE_PRIMES   `rpow_eq_rpow_of_ne_forces_exponent_zero` porte TOUT le pont terminal §2.b.
                Il ne mentionne ni zêta, ni premier, ni grammaire.
                → PRIME_CONTENT_IS_DECORATIVE = true  (pour ce verrou)

REMOVE_GRAMMAR  §3.a/§3.b : la valeur de vérité est inchangée quand hauteur, multiplicité,
                clé d'ordre et ligne étiquetée varient arbitrairement à `Re ρ` fixé.
                → GRAMMAR_CONTENT_IS_DECORATIVE = true  (pour ce verrou)
```

## 6. Test sur ρ générique (mission §20)

```text
DOES_IT_HOLD_FOR_ARBITRARY_COMPLEX_RHO = oui pour tout le §1–§2
WHERE_DOES IsNontrivialZetaZero INTERVENE = uniquement pour la bonne définition de
  `reflectConjZero` (bande ouverte) et la non-annulation du terme de résidu.
  Aucune propriété arithmétique des premiers n'est consommée.
```

C'est cohérent avec C3 : l'expérience et la preuve donnent le même diagnostic.

## 7. Audit de circularité

Pour les théorèmes §1–§3 :

```text
USES_RE_EQ_HALF = false                          (c'est la CONCLUSION, jamais une prémisse)
USES_REFLECT_FIXED_AS_HYPOTHESIS = false
USES_ReflectedPairRatioScaleInvariant_AS_HYPOTHESIS = false
USES_RH_EQUIVALENT_BOUND = false
USES_zeroMemberState = false
USES_CapturePreservesIntruderDefect = false
```

Pour §5.d/§5.e (`↔ RiemannHypothesis`) le sens `←` utilise RH par construction : c'est
précisément l'objet de l'énoncé, qui SERT d'audit de circularité, pas de progrès.

## 8. Contrat de conservation (§14 CLAUDE.md)

Pour `reflectedPairRatio_eq_at_distinct_positive_scales_iff_critical_line` :

```text
MEMBER_IDENTITY_PRESERVED = true (l'énoncé porte sur ρ comme membre du sous-type)
COMPLEX_PHASE_PRESERVED   = true dans la valeur ; MAIS le facteur d'échelle est sans phase
REAL_PART_INFORMATION_PRESERVED = true
IMAGINARY_PART_INFORMATION_PRESERVED = false dans le facteur d'échelle — PROUVÉ (§1.b)
MULTIPLICITY_STATUS = CANCELLED_WITH_PROVED_IRRELEVANCE
                      (reflectConjZero_multiplicity ; contrôle C5)
ZERO_ORDER_STATUS   = NOT_EXPLICIT
PRIME_ORDER_STATUS  = NOT_EXPLICIT
PRIME_GRAMMAR_STATUS = NOT_EXPLICIT
INDIVIDUAL_ZERO_PRIME_PAIRING_STATUS = NOT_EXPLICIT
NONINJECTIVE_OPERATOR_USED = false
```

Les quatre `NOT_EXPLICIT` ne sont pas une perte introduite par ce module : ils sont une
propriété du porteur terminal du Tour 10AJ, ici rendue explicite et prouvée.

## 9. Protocole de contradiction

```text
CONTRADICTION_ID = AK-C1
CLAIM_A = lossless_offline_rigidity_spine : hors ligne, la paire réfléchie est séparée par
          l'ordre, le caractère d'échelle, l'entrée de ligne et le transport psi
CLAIM_B = two_scale_ratio_relation_reflection_blind : le verrou terminal ne distingue pas
          ρ de reflectConjZero ρ

THEOREM_A = RhGap.lossless_offline_rigidity_spine
THEOREM_B = RhGap.two_scale_ratio_relation_reflection_blind

A_ASSUMPTIONS = Re ρ ≠ 1/2
B_ASSUMPTIONS = 0<x, 0<y, x≠y
A_CARRIER = identité complexe, ligne étiquetée, transport psi
B_CARRIER = rapport des deux contributions individuelles
A_QUANTIFIERS = ∃ colonne, ∃ n
B_QUANTIFIERS = ∀ x,y distincts positifs

SAME_OBJECT = false
SAME_ASSUMPTIONS = false
SAME_CARRIER = false
FORMAL_CONTRADICTION = false

CLASSIFICATION = DIFFERENT_OBJECT + LOSSY_PROJECTION
  Le rapport est un QUOTIENT des deux membres : il annule exactement ce que la colonne
  vertébrale sépare. La séparation de la spine est réelle ; elle ne survit simplement pas
  au passage au quotient.

RESOLUTION = les deux théorèmes sont vrais et compatibles. Le quotient est le point de perte,
  et cette perte est maintenant compilée plutôt que supposée absente.
MASTER_DOC_CORRECTION_REQUIRED = oui — voir §5 de CLAUDE.md, qui avertissait déjà
  (`ZERO_ORDER_NOT_EXPLICIT_IN_RATIO`, `PRIME_GRAMMAR_LABELS_NOT_EXPLICIT_IN_RATIO`).
  L'avertissement est désormais un THÉORÈME, et il faut y ajouter la cécité à la hauteur,
  à la multiplicité, à la primalité des échelles et à la réflexion elle-même.
```

```text
CONTRADICTIONS_FOUND = 1
TRUE_FORMAL_CONTRADICTIONS = 0
LOSSY_PROJECTION_MISMATCHES = 1
RESOLVED = 1
UNRESOLVED = 0
```

## 10. Audit des assertions nouvelles

```text
TOTAL_NEW_CLAIMS = 20
THEOREM_BACKED   = 17
EXPERIMENT_ONLY  = 3   (P0 corroboration, EXP-H1 FAIL, EXP-H6 contrôle générique)
INFERENCE_ONLY   = 0
REJECTED         = H1, H2 (mécanismes) ; H4 (restatement) ; H6 (terminal restatement)
CORRECTED        = 0
UNRESOLVED       = 0
```

## 11. Position finale exacte

```text
PROOF_PATH_TRAVERSED
  audit historique (aucune arête équivalente antérieure ; précurseurs réutilisés)
→ observation structurelle : l'exposant d'échelle est réel
→ Lean §1 : exposant réel, loi d'échelle rpow, forme fermée
→ Lean §2 : pont terminal à deux échelles + version premières  (mission §5 SATISFAITE)
→ NE PAS S'ARRÊTER : composition immédiate
→ Lean §5 : ligne critique, puis globalisation, puis RiemannHypothesis
→ NE PAS S'ARRÊTER : l'étape suivante est l'équivalence
→ Lean §5.d/§5.e : verrou ↔ RH, exactement — donc le verrou n'est PAS une réduction
→ NE PAS S'ARRÊTER : audit de charge du verrou
→ Lean §3, §6.a : cécité à la hauteur, la multiplicité, les étiquettes, la primalité
                   des échelles, et la réflexion elle-même
→ expériences préenregistrées : H1 réfutée sur holdout, contrôles génériques concordants
→ Lean §6.b/§6.c : le verrou est atteint par la route quantitative déjà certifiée
→ POSITION FINALE
```

```text
FIRST_EXACT_UNPROVED_EDGE =
  Subexponential thetaScaleFourMellinEnergy      (équivalemment : θ(x) − x = O(x^{1/2+ε}))
  — c'est-à-dire le verrou quantitatif certifié du dépôt, inchangé.
```

MATH-F11, tel que formulé (une loi première/grammaticale forçant la récurrence à deux
échelles), est prouvé ÉQUIVALENT à RH et prouvé aveugle à toute donnée première ou
grammaticale. Il ne constitue donc pas une arête plus petite que RH.

Formulation autorisée : **NOT PROVED / DIRECT COMPOSITION NOT FOUND**, avec en plus une
raison compilée pour laquelle les mécanismes H1/H2/H6 ne peuvent pas la fournir.

```text
RIEMANN_HYPOTHESIS_COMPILED = false
```
