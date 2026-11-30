# EP1 / EP2 / EP4 / EP7 — rapport Codex

Statut : artefact expérimental non normatif. Calculs numériques/symboliques seulement ; aucune observation n'est une prémisse de preuve.

## Provenance et protocole

- `HEAD_INITIAL = 26081f54a57767d9428872d2338c66d756771a7c`
- source des 100 hauteurs : `research/tour10q_li_coefficient_audit_20260806/zeta_zeros_100_dps40.json` (`0e6c4a1f5577bc64a5a27efd1ca942f8eca94cef935b7a4e636939cc34a43767`)
- premiers : 100000 premiers générés par crible déterministe, de 2 à 1299709
- partition : `bucket=((index*2654435761+1013904223)&3); 0/1 discovery, 2 validation, 3 holdout`
- discovery/validation/holdout : {'discovery': 29091, 'validation': 14526, 'holdout': 14438}
- runtime du runner : `91.876348` secondes
- aucun fichier Lean ou document maître modifié

La paire réfléchie complète est utilisée comme système : `u_rho=x+iy`, `u_mirror=x-iy`, et le replay donne

```text
K_pair = u_rho u_rho^T + u_mirror u_mirror^T
       = 2(xx^T - yy^T).
```

Résidu absolu maximal de cette identité : `2.220446049250313e-16`. Résidu de conjugaison du miroir : `0.0`.

Le probe pivot EP4-C est figé comme `abs(t_incoming-t_outgoing)`. Pour un retour adjacent il vaut `abs(log(pivot^2/(left*right)))`; son interprétation comme pivot unique pour un retour long n'est pas affirmée.

## Résultats et contrôles

EP1 mesure séparément la branche directe, la branche réfléchie et le bloc complet sur 100 paires de transitions tardives pour chacune des 100 hauteurs et chacun des 9 défauts. La paire annule exactement la partie imaginaire du bloc complexe-symétrique et fournit l'observable réel complet. La direction négative de la partie réelle n'est toutefois pas exclusive à la paire : le contrôle sans miroir la conserve à demi-amplitude mais perd la complétude réfléchie.

EP2 couvre `99998` triples de premiers successifs. `q_n=1` exactement dans `0` cas. La formule directe/réfléchie a un résidu maximal `4.921045430145935e-16`. Pour `5,7,11`, `q=49/55` et `log(q)=-0.11551288712184435`. La formule survit aux triples permutés et faux pivots : elle est algébrique en `log(q)`, non prime-specific à elle seule.

EP4-A réussit dans `800/800` cas `(gamma,d!=0)` sur deux transitions tardives explicitement choisies par valeurs distinctes de `r(t)`.

EP4-B donne `46444000/46444000 = 1` sur les blocs de premier retour à deux arêtes, agrégés sur les hauteurs et défauts non nuls. Les JSON conservent les taux par `(gamma,d,orientation,split)`.

EP4-C, ajout du pivot : `{'amplifies': 46444000, 'preserves': 0, 'reduces': 0, 'cancels_numerically': 0, 'count': 46444000}`. EP7, ajout de `next` : `{'amplifies': 46444000, 'preserves': 0, 'reduces': 0, 'cancels_numerically': 0, 'count': 46444000}`. Ces effets sont également des conséquences de l'extension principale de la matrice et survivent aux destructions ; aucune mémoire arithmétique n'est donc revendiquée.

Contrôles destructifs sur le sous-échantillon fixé avant lecture :

- `d_equals_zero`: negative rate `0.0`, change from baseline `-1.0`
- `gamma_shift_plus_0_123456789`: negative rate `1.0`, change from baseline `0.0`
- `prime_values_permuted_same_values`: negative rate `1.0`, change from baseline `0.0`
- `mod6_state_order_permuted`: negative rate `1.0`, change from baseline `0.0`
- `transition_lengths_permuted`: negative rate `1.0`, change from baseline `0.0`
- `positive_pseudo_transitions_matched_log_distribution`: negative rate `1.0`, change from baseline `0.0`
- `mirror_removed_real_part`: negative rate `1.0`, change from baseline `0.0`
- `return_orientation_reversed`: negative rate `1.0`, change from baseline `0.0`

Le contrôle `d=0` donne zéro direction transverse négative. Les contrôles détruisant l'arithmétique gardent la signature pour cette métrique, ce qui interdit de la qualifier de prime-specific.

Le replay multi-précision couvre `100` cas à 80/160/320 chiffres : `100` stables et `0` classés `NUMERICALLY_ILL_CONDITIONED`.

## Verdicts obligatoires

```text
EP1_PAIR_ADVANTAGE = REFLECTION_COMPLETION_AND_REAL_BLOCK_REPRODUCED; NEGATIVE_REAL_DIRECTION_NOT_EXCLUSIVE_TO_PAIR_ABLATION
EP2_PIVOT_CURVATURE_FORMULA_REPRODUCED = true
EP4_ARBITRARY_TRANSITION_NEGATIVE_DIRECTION_REPRODUCED = true
EP4_FIRST_RETURN_TWO_EDGE_SUCCESS_RATE = 46444000/46444000 = 1
EP4_PIVOT_ENRICHMENT_EFFECT = {"amplifies": 46444000, "cancels_numerically": 0, "count": 46444000, "preserves": 0, "reduces": 0}
EP7_NEXT_TRANSITION_EFFECT = {"amplifies": 46444000, "cancels_numerically": 0, "count": 46444000, "preserves": 0, "reduces": 0}
D0_CONTROL = PASS
DESTRUCTIVE_CONTROLS = NEGATIVE_SIGNATURE_SURVIVES_ALL_AUDITED_NON_D0_DESTRUCTIONS; NOT_PRIME_SPECIFIC_FOR_THIS_METRIC
MULTIPRECISION_STABILITY = PASS; 100/100 CASES STABLE
NEW_EXACT_IDENTITY_CANDIDATES = []
EXACTLY_FALSIFIED_FORMS = ["EP4-C negative-eigenvalue survival is specific to the true gamma: falsified on the fixed +0.123456789 control in the audited finite sample.", "EP4-C negative-eigenvalue survival is specific to ordered real primes/states/lengths: falsified for the exact audited metric and fixed destructive samples.", "The EP7 smallest-eigenvalue effect is orientation-sensitive: falsified by exact coordinate-permutation invariance; the float replay residual is 1.3010426069826053e-18.", "Deleting the mirror necessarily deletes the negative direction of Re(u u^T): falsified; it halves the pair real form while destroying reflection-complete realness."]
UNDECIDED = ["Universal success of the structured first-return subspace beyond the finite audited prime range.", "A unique geometric pivot semantics for abs(t_in-t_out) on non-adjacent/long first returns.", "Any prime-side positive matrix K_prime on the same observable (Theorem B).", "Any exact prime/zero bridge K_prime = K_pair (Bridge C).", "Any RH closure, non-closure certification, or theorem promotion."]
```

Ces verdicts ne disent ni `CLOSURE_CERTIFIED`, ni `NONCLOSURE_CERTIFIED`, ni `RH_PROVED`. Aucune observation numérique n'est promue en théorème.

## SHA256

- `research/pair_transition_contradiction_20260823/results/destructive_controls.json`: `e914d82f7c59faee64d490f6f8538ef095d9a050b1535cf1f78e2fc8a5e48623`
- `research/pair_transition_contradiction_20260823/results/ep1_summary.json`: `5680e8654c089b5cff4d1af3a21123a38f57638eba986e131f61dabbd2712b87`
- `research/pair_transition_contradiction_20260823/results/ep2_summary.json`: `244c9f27ba35e113a80c3315894f6ab7d3468a7755954bae14132011387f1ef9`
- `research/pair_transition_contradiction_20260823/results/ep4_summary.json`: `2091531d6295036d985aa25566abc69e81a29704c8aa3a349fe9ed4f42b54d55`
- `research/pair_transition_contradiction_20260823/results/ep7_summary.json`: `c8c209fed5a2c1bee2f403912fa9742e1ae7a56371c5c818ca97e4e456803cf5`
- `research/pair_transition_contradiction_20260823/results/input_manifest.json`: `61b313d7e1e9cf934f6d6cd7ceb7221fef12c7985c46c30c9659b065e2fba0ab`
- `research/pair_transition_contradiction_20260823/results/multiprecision_checks.json`: `67ca61f8ba32afc4356a5d4d0525cb8bc532c1169fe561b3ec4e9e69d9b4f4ef`
- `research/pair_transition_contradiction_20260823/results/primes_100000.json`: `6d5bfa625d303150e6a3ab0e50a12cbfefad66381026c171c6aeef246ff6d6b7`
- `research/pair_transition_contradiction_20260823/scripts/run_ep1_ep2_ep4_ep7.py`: `87a49533bb1c4c06844b61c7a859ffb10d201caecf349b4b321134728ef099ef`
- `research/tour10q_li_coefficient_audit_20260806/zeta_zeros_100_dps40.json`: `0e6c4a1f5577bc64a5a27efd1ca942f8eca94cef935b7a4e636939cc34a43767`
