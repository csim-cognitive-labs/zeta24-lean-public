# Rapport d'exécution — excellence formelle et tentative C9

**Date :** 2026-08-23  
**START_HEAD synchronisé :** `e508b08188eba0f1697654685f76199558753085`  
**HEAD du build certifiant :** `3676be2cc6209806f308b345b5ac00deb85edb9c`

> Note historique : les mentions `nanoda` indisponible ci-dessous décrivent cette exécution
> initiale. La recertification ultérieure au HEAD `bfdf1556` a passé R12/C8 dans `nanoda`; voir
> `REPORT_FORMAL_RECERTIFICATION_NANODA_20260823.md`.

## 1. Verdict

Les deux axes ont été exécutés. La couche native Mathlib-only, ses bridges exacts R12/C8 et ses
deux wrappers passent Lean et `leanprover/comparator`. C9 est maintenant dérivé jusqu'à la forme
complexe Perron aux quatre sommets et à la factorisation exacte des deux bords. Aucun calcul
indépendant incompatible du **même** datum complexe n'a été trouvé dans le corpus existant.

Le verdict scientifique est donc `DERIVED_UNCONSUMED`, jamais `NONCLOSURE_CERTIFIED`.

## 2. Carte du candidat C9

```text
CANDIDATE_ID = C9_FIRST_RETURN_FOUR_POINT_PERRON
SEMANTIC_SENTENCE = Le curl intégré du premier retour est la différence orientée des
  deux incréments du même défaut Perron réfléchi, porté par le même vrai zéro et son miroir,
  sur le premier et le dernier bord du même bloc premier.
EXACT_MATHEMATICAL_STATEMENT =
  C9(X) = [D_X(p(start+1)) - D_X(p(start))]
          - [D_X(p(finish)) - D_X(p(last))],
  D_X(x) = c(rho) x^rho - c(mirror(rho)) x^mirror(rho),
  last+1 = finish.
WHY_IT_COULD_CLOSE = Une seconde loi réellement indépendante Q(X)=Y sur ce même nombre
  complexe pourrait être comparée à la valeur Perron explicite; une incompatibilité sous hoff
  donnerait hoff -> False.
TARGET_CONTRADICTION = Deux évaluations prouvées du même C9(X), incompatibles sous hoff.
INPUT_RIGIDITIES = R1 vrai zéro; R2 vrai miroir/même hauteur/multiplicité; R3 ordre exact;
  R4 défaut Perron; R5 poids; R6 premier retour et même bloc; R7 curl H11; R8
  Perron/carrier; R9 facteur radial; R10 reconstruction du même bloc; R11 membre identifié;
  R12-R14 données globales et rectangles.
COMMON_OBJECT = X.zero, X.mirror et D_X évalué aux quatre points premiers réels
  p(start), p(start+1), p(last), p(finish) du même FullyAlignedSameEventContext.
KNOWN_COUNTERCONTROLS = Croissance stricte des normes != inégalité des incréments complexes;
  orientations grammaticales opposées != ratios premiers réciproques; premier retour
  grammatical != retour spectral; même datum singulier carrier != même holonomie;
  M^Z=M != égalité row-sensitive.
```

## 3. Avancée Lean C9

Le nouveau module
`FullyAlignedFirstReturnCurlPerronClosedForm.lean` prouve :

1. la formule exacte `D(x)=c(rho)x^rho-c(mirror)x^mirror`, sans passage aux normes ;
2. pour `0<a<b`, l'identité de branche
   `term(b,rho)-term(a,rho)=term(a,rho)*(((b/a):C)^rho-1)` ;
3. l'analogue miroir et la factorisation du défaut réfléchi ;
4. la substitution complexe aux quatre sommets de C9 ;
5. la factorisation séparée du premier et du dernier bord avec leurs ratios premiers réels.

Aucune égalité entre les deux ratios, aucune suppression de phase et aucune hypothèse
supplémentaire n'ont été introduites.

## 4. Matrice des welds vers une seconde évaluation

| LEFT_OBJECT | RIGHT_OBJECT | EXACT_PROVENANCE | SAME_OBJECT | NEW_INFORMATION | RESULT |
|---|---|---|---:|---:|---|
| `firstReturnTotalCurl` C7/H11 | C9 four-point | `FullyAlignedIntegratedFirstReturnCurl` → `FullyAlignedFirstReturnCurlFourPoint` | true | false | SAME_INFORMATION |
| C9 four-point | forme fermée AV/Perron | `nontrivialZeroResidueTerm_eq_coeff_mul_cpow` et nouvelle substitution exacte | true | true, représentation seulement | DERIVED |
| C9 forme fermée | factorisation par ratios de bord | nouvelle identité `nontrivialZeroResidueTerm_edge_factorization` | true | true, factorisation seulement | DERIVED |
| `endpointReflectedFloorBounds` BG | incréments complexes C9 | `FullyAlignedRigidityClosure` | false : norme carrée vs différence complexe | true, métrique seulement | TYPE_MISMATCH |
| signatures Perron centrées / holonomies carrier | C9 quatre points | `Round26FDPerronCarrierHolonomy`, `directPerronCarrierWeld`, `reflectedPerronCarrierWeld` | false : ratio des endpoints du bloc vs différence de deux bords adjacents | true | TYPE_MISMATCH |
| `blockOperator_radial` / facteurs Tower | C9 complexe | `DefectAnchoredReturnContext`, couches Tower | false : opérateur radial de bloc vs datum additif à quatre points | true | TYPE_MISMATCH |
| `commonOrientedSingularDatum` | C9 complexe | `FullyAlignedRigidityClosure` | false : coefficient/résidu orienté vs valeur aux quatre échelles | true | TYPE_MISMATCH |
| `MZ_eq_M_same_prime_block` | C9 complexe | `FullyAlignedRigidityClosure` | false : reconstruction grammaticale du bloc vs valeur analytique row-sensitive | false pour C9 | TYPE_MISMATCH |
| lift / rectangles du principe de l'argument | C9 local | `FullyAlignedIntegerLiftWeld`, `FullyAlignedLiftRectangleBridge` | false : sommes globales/cutoff vs quatre points locaux | true, autre observable | TYPE_MISMATCH |
| `grammarVoiceRow_reflected_difference` | C9/C7 | `Round26AVReflectedDifferenceClosedForm` et support C7 | true après le télescopage déjà prouvé | false | SAME_INFORMATION |

Ainsi `C9_INDEPENDENT_SECOND_EVALUATION_STATUS = NOT_FOUND`. Il n'existe pas deux calculs
indépendants incompatibles à comparer sous `hoff`; la branche `hoff -> False` et le protocole
terminal n'ont donc pas été déclenchés.

## 5. Trusted native layer et comparator

La couche trusted conserve ses définitions Mathlib-only. Seuls ses imports ont été resserrés vers
les modules Mathlib effectivement nécessaires. Aucun type de statement n'a été modifié.

Les bridges établissent :

- l'iff exact des prédicats de zéro non trivial dans la bande ouverte ;
- l'égalité de multiplicité et du miroir ;
- l'égalité des trois supports au cutoff strict `0 < Im rho < T` ;
- la finitude et les égalités `Ncount`, `Nline`, `Wright`, `Dright` ;
- les wrappers exacts `R12PartitionStatement T` et `C8BarycentricStatement T`.

Audit isolé hors du graphe Lake du projet :

```text
UPSTREAM_COMPARATOR_HEAD = 19e111e2141cf333c7daff0f64c5f24acc91dd2e (Lean 4.34.0-rc2)
COMPARATOR_COMMIT = fd2e25de155523dbce1f35d410511f9f63998461
COMPARATOR_TAG = v4.31.0
LEAN4EXPORT_COMPATIBLE_COMMIT_OR_TAG = 8554815c2dc6b7abe99ec1f08849c9759ba77947
LANDRUN_AVAILABLE = true
LANDRUN_COMMIT = 811cfff51ceaf3d9843708aa6d22e9b84ccac8b4
LANDRUN_VERSION = 0.1.18
NANODA_AVAILABLE = false
CAN_RUN_COMPARATOR_WITH_LEAN_4_31 = true
```

Le tag v4.31 du comparator précède le terminateur d'arguments exigé par le `landrun` courant.
L'outil isolé a reçu le backport mécanique d'une ligne du commit comparator `9badaf4`; ni le
projet ni ses dépendances n'ont été modifiés. Les déclarations challenge avec `sorry` sont restées
dans `/tmp`, jamais dans le dépôt.

Pour les deux wrappers, comparator a séparément validé : égalité exacte du statement, axiomes
permis, export de la solution et replay par son checker Lean (`Lean default kernel accepts the
solution`, puis `Your solution is okay!`). Nanoda n'a pas été exécuté : ni `cargo` ni
`nanoda_bin` n'étaient disponibles.

## 6. Replay source AV

`Audit/AVSourceReplay.lean` importe la source pré-AV
`Round26AUReflectedDefectEventuality` et n'importe ni AV ni un descendant. Il redéfinit un
coefficient frais et rejoue :

```text
Perron.f + nontrivialZeroResidueTerm
  -> replay_nontrivialZeroResidueTerm_eq_coeff_mul_cpow
  -> replay_reflectedResidueDifference_complex_closedForm
```

DAG restant, classifié mais non déclaré replay-complet :

```text
closed form [rejouée]
  -> conj_cpow_ofReal_pos + cpow_mul_conj_cpow_reflect + positivité des coefficients
  -> norm_reflectedResidueDifference_sq [à rejouer]
  -> exists_strictMonoOn_rpow_pair_add_linear + bornes de bande + offLine
  -> exists_strictMonoOn_reflectedNormSqProfile [à rejouer]
  -> positivité/monotonie stricte des premiers
  -> reflectedDifferenceEventuallyStrictOnPrimes_proved [à rejouer]
  -> CompleteDiscoverySemanticSpine.reflectedDifferenceEventuallyStrict
  -> FullyAlignedSameEventContext.defectTailStrict [consommateur]
```

`AV_SOURCE_REPLAY_STATUS = PARTIAL_CLOSED_FORM_REPLAYED`.

## 7. Certification G0–G12

| Gate | Statut de cette exécution | Preuve / limite exacte |
|---|---|---|
| G0 | PASS | Lean `v4.31.0`, Mathlib `fabf563a7c95a166b8d7b6efca11c8b4dc9d911f`, HEAD enregistré. |
| G1 | PASS | scan lexical actif : `sorry=0`, `admit=0`, `new axiom=0`. |
| G2 | PASS | 37 théorèmes audités, axiomes uniquement `propext`, `Classical.choice`, `Quot.sound`. |
| G3 | PASS R12/C8; PARTIAL global | couche native indépendante complète pour R12/C8; specs trusted custom R1–R14 encore incomplètes. |
| G4 | PASS R12/C8; PARTIAL global | comparator exact et checker replay pour les deux wrappers; pas encore chaque Ri custom. |
| G5 | PARTIAL | matrice R1–R15 et manifest à jour, mais les champs `EXACT_TYPE`/trusted statement complets de chaque Ri restent à normaliser. |
| G6 | PASS C9 | même zéro, miroir, hauteur, bloc, cutoff et quatre échelles conservés dans `X`. |
| G7 | PARTIAL | premier étage AV rejoué; norm-square et monotonie éventuelle restent ouverts. |
| G8 | PASS C9 | factorisation symbolique exacte et contre-contrôles interdits explicitement testés. |
| G9 | PASS candidat C9 | DAG C9 et DAG AV documentés; aucun DAG terminal car aucune contradiction. |
| G10 | NOT_TRIGGERED | aucun `hoff -> False`; aucun `closure_core` légitime à factoriser. |
| G11 | NOT_TRIGGERED | ablation/hostile audit terminal réservés à une dérivation terminale. |
| G12 | PASS R12/C8; NOT_SATISFIED terminal | checker comparator passé; nanoda absent et aucune preuve terminale à rejouer. |

Cette table est une certification indépendante **au standard** G0–G12, pas une affirmation que
tous les gates terminaux sont satisfaits. En particulier G3–G5/G7/G12 restent partiels à
l'échelle de toute la spine.

## 8. Résultats machine

```text
ROOT_FULL_BUILD = PASS — 9004 jobs
SORRY = 0
ADMIT = 0
NEW_AXIOM = 0
AXIOMS = [propext, Classical.choice, Quot.sound]
AXIOM_LINES = 37

TRUSTED_NATIVE_LAYER_COMPILED = true
TRUSTED_PRIMITIVE_BRIDGES = PASS
TRUSTED_SUPPORT_BRIDGES = PASS_STRICT_LT
TRUSTED_COUNT_BRIDGES = PASS
TRUSTED_R12_WRAPPER = PASS_COMPARATOR
TRUSTED_C8_WRAPPER = PASS_COMPARATOR

COMPARATOR_STATUS = PASS_R12_C8
NANODA_STATUS = NOT_RUN_UNAVAILABLE
INDEPENDENT_KERNEL_REPLAY_STATUS = PASS_COMPARATOR_LEAN_CHECKER_R12_C8

C9_MODULE_COMPILED = true
C9_FOUR_POINT_VALID = true
C9_COMPLEX_CLOSED_FORM_STATUS = PROVED
C9_EDGE_FACTORIZATION_STATUS = PROVED_FIRST_AND_LAST_INDEPENDENT_RATIOS
C9_INDEPENDENT_SECOND_EVALUATION_STATUS = NOT_FOUND
C9_RESULT = DERIVED_UNCONSUMED

AV_SOURCE_REPLAY_STATUS = PARTIAL_CLOSED_FORM_REPLAYED

LEAN_TERMINAL_DERIVATION_FOUND = false
CLOSURE_CERTIFIED = false
NONCLOSURE_CERTIFIED = false
RIEMANN_HYPOTHESIS_PROVED = false
```
