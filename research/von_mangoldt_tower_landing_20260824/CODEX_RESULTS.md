# Résultats Codex — Von Mangoldt × Tour × zerohood

## Verdict scientifique

Le canal global possède une extraction locale finie, canonique dans le domaine certifié : position,
ordre, résidu/principal coefficient, partie régulière et premier jet. Elle distingue deux pôles simples
OFF d'un zéro double ON lorsque les positions sont conservées. Elle ne reconstitue ni les membres
ordonnés ni les indices premiers/étages, et aucune loi première indépendante ne l'interdit. Aucun
verdict terminal n'est revendiqué.

## Flags obligatoires

```text
HEAD_INITIAL=94dd1099c9f2b6e82a1dfeacf8d025eeb85e8fa7
HEAD_FINAL=POST_PUSH_HEAD_EQUALS_ORIGIN_MAIN (authoritative SHA reported in the delivery)
WORKTREE_CLEAN=true
FULL_BUILD_IF_RUN=PASS (lake build RhGapCriterion; 9004 jobs)
LOCAL_PRIME_POWER_ATOM_IDENTITY=EXACT_DERIVATION_AND_NUMERIC_REPLAY_PASS
ZEROHOOD_FIRST_ENTRY=nontrivialZeroResidueTerm : (x : ℝ) -> {rho : ℂ // IsNontrivialZetaZero rho} -> ℂ
ZEROHOOD_FIRST_LOSS=trueZeroReturnTransport_eq (source coefficient cancels in the quotient)
FINITE_ZEROHOOD_EXTRACTION_FOUND=true
FINITE_EXTRACTION_NAMES=[meromorphicOrderAt_primeGrammarChannelContinuation_zero,tendsto_mul_primeGrammarChannelContinuation_zero,residue_primeGrammarChannelContinuation_zero,primeGrammarChannelRegularDatum,primeGrammarChannelFirstRegularJet]
PAIR_OFF_VS_DOUBLE_ON_SEPARATED_BY_EXTRACTION=true (with exact pole locations retained; separation is not exclusion)
CENTERED_RELATIVE_AMPLIFICATION=EXACT_p^(2*m*d)
FULL_ATOM_ABSOLUTE_DAMPING=EXACT_log(p)*p^(-m*Re(rho)); exponential for 0<Re(rho)<1
TIGHT_SCALING_SURVIVES_RELATIVELY=true
AGGREGATION_FIRST_MEMBER_IDENTITY_LOSS=D1_SUM_OVER_BRANCH
AGGREGATION_FIRST_SIGNED_D_LOSS=D1_SUM_OVER_BRANCH
GLOBAL_POLE_CARRIAGE=CERTIFIED_RE_GT_HALF_ORDER_MINUS_ONE_RESIDUE_MINUS_MULTIPLICITY
ORIENTED_SECTOR_CONTINUATION_STATUS=PARAMETERIZED_BY_CORR_NOT_CANONICAL
CANONICAL_CORR_FOUND=false
ZETA23_CLASSIFICATION=METHOD_ONLY_NO_DIRECT_CLOSURE
ZETA23_NEW_REUSABLE_OBJECTS=[] (architectural patterns only: gammaOf/evalVec, pair block, Az localization, tightness/PairCeiling audit)
INFINITY_STATUS=FINITE_ZEROHOOD_EXTRACTION_FOUND
CONTRADICTION_FOUND=false
CONTRADICTION_COUNT=0
CONTRADICTION_NAMES=[]
SMALLEST_MISSING_LAWS=[inhabitant of IsConnectedAdjacentCorrelationContinuation Corr,termwise prime-power recovery from local Laurent data,independent prime-side exclusion on the extracted ordered pair]
TARGET_STRENGTH_REJECTIONS=[TwoBaseReflectedLaurentEqualityAt,direct tau15=tau51,T01=T10,zeroGap=primeGap,exact enriched return or boundedness forcing d=0]
SMOOTHING_REJECTIONS=[branch sum as signed detector,q_direct*q_reflected,BlockCrossOperator powers or trace/determinant/spectrum,zeta23 rank/trace/Frobenius/positive-index observables,raw tsum relabeled as continuation]
RH_PROVED=false
```

## Replay et contrôles

- `python3 research/von_mangoldt_tower_landing_20260824/run_campaign.py`: PASS, 6 840 atomes,
  1 512 lignes de régimes serrés, 18 lignes du tenseur d'agrégation.
- Erreur relative maximale de l'identité locale :
  `5.99407447964187049184484477217957747845829e-95`.
- `lake build RhGapCriterion`: PASS, 9 004 tâches.
- Aucun fichier Lean, axiome, `sorry`, `admit` ou objet terminal ajouté.

Le SHA final ne peut pas être auto-inscrit dans le commit qui le détermine; la livraison donne donc
sa valeur exacte après le push et la comparaison effective avec `origin/main`.
