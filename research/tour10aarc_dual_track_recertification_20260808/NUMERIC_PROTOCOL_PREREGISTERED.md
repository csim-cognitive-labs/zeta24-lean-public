# TOUR 10AA-RC — PROTOCOLE NUMÉRIQUE DÉTERMINISTE PRÉ-ENREGISTRÉ

**Écrit AVANT toute exécution.** Conforme à la mission §9–§12, `RH_STRATEGIE_MATHEMATIQUE.md` §24.4,
`CLAUDE.md` §13.5.

```text
NUMERIC_PROTOCOL_PRE_REGISTERED = true
RANDOMNESS_USED                 = false
STATISTICAL_INFERENCE_USED      = false
```

## 0. Statut de ce contrôle

Ce contrôle **ne certifie aucune réfutation**. Aucun drapeau `REFUTED` n'est demandé par ce tour.

Son rôle est celui autorisé par `RH_STRATEGIE_MATHEMATIQUE.md` §15 : *certifier que l'objet
mathématique réellement invoqué par TRACK-A se comporte, sur les données réelles du programme,
exactement comme le théorème Lean le dit*, et **mesurer** la quantité du verrou. Une mesure finie
ne devient jamais une prémisse Lean universelle.

## 1. Objets testés (TRACK-A)

Fichier Lean : `formalization/rh_gap_criterion/RhGapCriterion/Round26B4PrimeGapExactMellinCancellation.lean`

| id | théorème Lean | ligne |
|----|---------------|-------|
| C1 | `thetaLocalEnergy_prime_gap_exact` | 127 |
| C2 | `primeGapExactMellinTerm_nonneg` | 192 |
| C3 | `primeGapExactMellinTerm_lower_bound` | 219 |
| C4 | `theta_mellin_prime_bracket_exact` | 279 |
| M1 | mesure de `primeGapExactMellinEnergy 1 M` (aucun théorème : mesure pure) | 267 |

## 2. Source de données réelles

```text
REAL_WORLD_DATA_SOURCE = vrais nombres premiers, crible déterministe (sympy.sieve)
DATA_FILE_OR_SOURCE    = généré déterministiquement dans le script, aucun tirage
FIXED_INPUT_RANGE      = p m pour m ∈ [1, 20000]   (p 1 = 3, indexation du dépôt)
SECONDARY_DATA         = research/tour10q_li_coefficient_audit_20260806/zeta_zeros_100_dps40.json
DATA_SHA256(secondary) = 0e6c4a1f5577bc64a5a27efd1ca942f8eca94cef935b7a4e636939cc34a43767
```

La donnée secondaire (100 zéros certifiés, 40 décimales) n'est PAS utilisée par C1–C4/M1 :
`primeGapExactMellinTerm` est par construction purement côté premiers. Elle est listée parce que
la §10 de la mission demande de rapporter les sources réelles disponibles et de ne pas les inventer.

Convention d'indexation vérifiée contre `Basic.lean` : `p 0 = 2`, `p 1 = 3` (`p_zero`, `p_one`).

## 3. Formules exactes testées

```text
chebyshevθ(p m)            = Σ_{q premier ≤ p m} log q
primeGapExactMellinTerm(m) = (p(m+1) − p m)
                             − 2·θ(p m)·log(p(m+1)/p m)
                             + θ(p m)²·(1/p m − 1/p(m+1))

INTEGRAL(m)                = ∫_{p m}^{p(m+1)} (t − θ(p m))² / t² dt
                             (quadrature de haute précision mpmath, dps = 50)

primeGapMidpointError(m)   = (p m + p(m+1))/2 − θ(p m)
LOWER(m)                   = (p(m+1) − p m)·primeGapMidpointError(m)² / p(m+1)²

primeGapExactMellinEnergy(1,M) = Σ_{k=1}^{M−1} primeGapExactMellinTerm(k)
```

## 4. Quantités mesurées

```text
C1 : max_m |INTEGRAL(m) − primeGapExactMellinTerm(m)| / max(1, |INTEGRAL(m)|)
C2 : #{ m : primeGapExactMellinTerm(m) < 0 }
C3 : #{ m : LOWER(m) > primeGapExactMellinTerm(m) }
C4 : |Σ_{k=m0}^{m1−1} term(k) − INTEGRAL_TOTAL(p m0, p m1)| / |INTEGRAL_TOTAL|
M1 : primeGapExactMellinEnergy(1,M) pour M ∈ {10,10²,10³,5·10³,10⁴,2·10⁴}
     et E(M)/log(p M)  ainsi que  E(M)/p M
```

### 4bis. AMENDEMENT (écrit avant exécution, aucune donnée observée)

Les plages exactes des tests faisant appel à une **quadrature** sont figées ici, l'énoncé
initial de la §4 ne les précisant pas. Aucun résultat n'a été calculé au moment de cet
amendement ; il fixe des bornes, il n'en sélectionne aucune au vu d'un résultat.

```text
C1 : quadrature sur m ∈ [1, 2000]        (coût de la quadrature à dps=50)
C2 : plage complète m ∈ [1, 19999]       (pas de quadrature)
C3 : plage complète m ∈ [1, 19999]       (pas de quadrature)
C4 : trois plages fixées : (1,50), (100,400), (1000,1500)
M1 : plage complète, points de contrôle inchangés
```

## 5. Attendus pré-enregistrés

```text
EXPECTED_IF_CLAIM_TRUE (C1)  : erreur relative ≤ 1e-12
EXPECTED_IF_CLAIM_FALSE (C1) : erreur relative > 1e-12 sur au moins un m
EXPECTED_IF_CLAIM_TRUE (C2)  : compte = 0
EXPECTED_IF_CLAIM_FALSE (C2) : compte ≥ 1
EXPECTED_IF_CLAIM_TRUE (C3)  : compte = 0
EXPECTED_IF_CLAIM_FALSE (C3) : compte ≥ 1
EXPECTED_IF_CLAIM_TRUE (C4)  : erreur relative ≤ 1e-12
EXPECTED_IF_CLAIM_FALSE (C4) : erreur relative > 1e-12

M1 : AUCUN attendu binaire. M1 est une MESURE, pas un test.
     Elle ne peut ni prouver ni réfuter `PrimeGapExactMellinSubexponential`
     (énoncé ∀ε ∀U, portée infinie). Elle est rapportée en valeurs brutes.
```

## 6. Précision et tolérance

```text
NUMERICAL_PRECISION  = mpmath mp.dps = 50 (θ et quadrature)
NUMERICAL_TOLERANCE  = 1e-12 en erreur RELATIVE pour C1 et C4
                       0 (exact) pour les comptages C2 et C3
JUSTIFICATION        = θ(p m) atteint ~2e4 sur la plage ; à 50 chiffres significatifs
                       la perte par annulation catastrophique dans le terme croisé
                       −2θ log(p(m+1)/p m) reste bornée par ~1e-40 en absolu.
                       Le seuil 1e-12 laisse 28 ordres de grandeur de marge et rend
                       le test insensible au choix exact du nombre de nœuds de quadrature.
                       C2/C3 sont des comparaisons de signe : aucune tolérance n'est
                       nécessaire ni autorisée.
```

## 7. Reproduction

```text
REPRODUCTION_COMMAND =
  ./venv/bin/python research/tour10aarc_dual_track_recertification_20260808/numeric_control.py

REPRODUCED_RUNS = 2 exécutions indépendantes, sorties comparées octet à octet
OUTPUT          = research/tour10aarc_dual_track_recertification_20260808/numeric_control_results.json
```

## 8. Règle de décision pré-enregistrée

```text
si C1..C4 tous PASS  -> LEAN_AND_NUMERIC_RESULTS_AGREE = true
                        statut : l'implémentation réelle du chaînon TRACK-A est certifiée
                        conforme à sa preuve Lean. AUCUNE conclusion sur RH.

si un seul FAIL      -> FINAL_STATUS = INVESTIGATION_REQUIRED
                        aucune conclusion négative autorisée.

M1 ne participe à aucune règle de décision.
```
