# Résultats — campagne de rupture causale

Date : 2026-08-24.

## Verdict scientifique borné

La campagne n'a trouvé aucune contradiction G20. Elle ferme toutefois un mécanisme : les
étages prime-power `m>=2` sont exactement la correction `psi-theta`, analytique dans
`Re(s)>1/2`; ils ne peuvent donc ni créer ni annuler le pôle d'un zéro droit. Le canal
singulier restant est le canal global des premiers simples `m=1`, sans localisation à un
coefficient fini.

CR-1 échoue au même-objet : les résidus tau15/tau51 égaux sont deux secteurs au même `rho`,
pas les membres `rho/rho*`. CR-2 fournit l'excès positif exact mais aucun budget prime-side
indépendant. CR-3 est un couplage global par série de Dirichlet, Mellin et résidus de Perron,
pas le produit pointwise réciproque en `q`.

## Reproductibilité

Commande numérique :

```text
python3 research/causal_rupture_20260824/results/run_causal_controls.py
```

Le replay ciblé des onze modules Lean porteurs du split, des résidus, de la réflexion, du
regular part et du TDD deux bases est vert (`Build completed successfully (8830 jobs)`), sans
modification Lean. Les warnings observés sont des linters historiques des dépendances Perron.

## Plus petites lois causales manquantes

1. une incidence analytique `tau15/tau51 <-> rho/rho*` conservant même objet, domaine et
   orientation, dérivée sans oriented fidelity;
2. une continuation connectée canonique de la corrélation adjacente avec contrôle de réflexion
   et accès au membre gauche;
3. un budget fini prime-side sur `E_VM` ou une forme quadratique exactement reliée, avec REST
   non compensant et borne non RH-forte;
4. un fonctionnel fini issu du canal Perron qui conserve simultanément zerohood, branche,
   signed `d` et assez de l'index `(p,m)` pour rencontrer une loi première.

## Questions nouvellement fermées

- `m>=2` ne porte pas le pôle dans le demi-plan droit;
- l'amplification million-floor de ces étages ne peut agir sur la partie principale;
- l'égalité des résidus tau au même `rho` n'est pas une égalité des membres miroir;
- le commutateur actuel n'admet pas un résidu complexe ordinaire en `s`;
- l'excès VM est générique et pair-symétrique, donc ne récupère ni zerohood ni signe de `d`;
- l'atome VM complet ne réactive pas le bridge linéaire T10CZ;
- la formule explicite ne multiplie jamais `q^-m` par `q^m` terme à terme.

## Flags de mission

```text
HEAD_BEFORE_FAST_FORWARD=9f26a69aa1193cb0405bc7320cc2d4cc56ee42b9
HEAD_INITIAL=27ef26345cf8bb448cc27ac38b393e0b495ae6e5
FULL_BUILD_IF_RUN=NOT_RUN_NO_LEAN_CHANGES
TARGETED_LEAN_REPLAY=PASS_8830_JOBS
HIGH_LEVELS_ANALYTICALLY_REGULAR_AT_RIGHT_HALF_ZERO=true
M1_SINGULAR_CHANNEL_STATUS=ONLY_GLOBAL_SIMPLE_PRIME_CHANNEL_POLE_CERTIFIED
TAU_ORIENTATION_EQUALS_MIRROR_BRANCH_STATUS=NOT_FOUND
REFLECTION_COMMUTATOR_RESIDUE_STATUS=NOT_WELL_TYPED_AS_COMPLEX_RESIDUE_AND_CORR_LEFT_ROUTE_UNCONTROLLED
CANONICAL_CORR_STATUS=NOT_FOUND_TRIVIAL_EXPONENT_ONE_ONLY
CR1_CONTRADICTION=false
VM_PAIR_EXCESS_EXACT=true
INDEPENDENT_POSITIVE_PRIME_BUDGET_FOUND=false
CR2_CONTRADICTION=false
GENUINE_Q_COUPLING_OPERATION=GLOBAL_DIRICHLET_MELLIN_THEN_PERRON_CONTOUR_RESIDUE
Q_COUPLING_PRESERVES_SIGNED_D=ZERO_RESIDUE_TERM_ONLY_NOT_END_TO_END
Q_COUPLING_PRESERVES_BRANCH_IDENTITY=ZERO_SIDE_BEFORE_TSUM_ONLY_NOT_PRIME_POWER_PAIRING
T10CY_STATUS=T10CY_STILL_BLOCKED_SAME_REASON
CAUSAL_CANDIDATE_COUNT=0
CONTRADICTION_FOUND=false
CONTRADICTION_COUNT=0
CONTRADICTION_NAMES=NONE
SMALLEST_MISSING_CAUSAL_LAWS=ORIENTED_MIRROR_MEMBER_INCIDENCE;CANONICAL_CORR_WITH_LEFT_REFLECTION_CONTROL;INDEPENDENT_FINITE_VM_PRIME_BUDGET;FINITE_PERRON_EXTRACTION_PRESERVING_BRANCH_D_AND_PM
NEW_CLOSED_QUESTIONS=M_GE_2_REGULAR_AT_RIGHT_ZERO;MILLION_FLOOR_CANNOT_CHANGE_PRINCIPAL_PART;EQUAL_TAU_RESIDUES_ARE_SAME_RHO_NOT_MIRROR_MEMBERS;VM_EXCESS_IS_GENERIC_SIGN_SMOOTHED_DETECTOR;NO_POINTWISE_Q_PRODUCT_IN_EXPLICIT_FORMULA
TARGET_STRENGTH_REJECTIONS=PRIME_CHANNEL_ENERGY_BOUNDED;TWO_BASE_REFLECTED_LAURENT_EQUALITY;FIBERED_ORIENTED_COHERENCE;ROUND25_SUBEXPONENTIAL_NONCANCELLATION;SQRT_X_POLYLOG_ISOLATED_CHANNEL_BOUND
SMOOTHING_REJECTIONS=BRANCH_SUM;ABS_OR_SQUARE_OF_LINEAR_EXPLICIT_FORMULA;ZETA23_RANK_TRACE_FROBENIUS_INDEX_COMPRESSION;RAW_TSUM_AS_CONTINUATION;INVENTED_Q_MINUS_M_TIMES_Q_PLUS_M
RH_PROVED=false
```
