# Tour 10EF — CENTRAL PRIME PIVOT CARRIER + DYNAMIC INCIDENCE

Date : 2026-08-18
HEAD initial : `32d917f2b900bee2c4dcbb7c08a790994784e3ca`
Module Lean : `RhGapCriterion/Round26FHCentralPrimePivotCarrier.lean` (importé au root)
Reproduction : `python3 run_experiment.py` (numpy ; mpmath pour le bloc B)

Ce tour ne modifie pas la stratégie 10ED/10EE et ne crée aucun socket terminal.
`RIEMANN_HYPOTHESIS_PROVED` reste `false`.

---

## Bloc A — grammaire du bloc à deux transitions, lu par son CENTRE

20 050 premiers (dernier : 225 347), 20 046 blocs `[p_n, p_{n+1}, p_{n+2}]` avec `p_n ≥ 5`.

| quantité | attendu | mesuré |
|---|---|---|
| `RETURN_TRIPLES` | 9836 | **9836** |
| motif `(-,+,-)` | 3406 | **3406** |
| motif `(+,-,+)` | 3374 | **3374** |
| motif `(-,-,-)` | 1531 | **1531** |
| motif `(+,+,+)` | 1525 | **1525** |
| retours alternants | 6780 | **6780** |
| retours à état constant | 3056 | **3056** |
| marque de Chebyshev centrée correcte | 9836/9836 | **9836/9836** |
| gaps gauche/droit égaux parmi les alternants | 0 | **0** |
| gaps égaux parmi les retours constants | 844 | **844** |
| `gapSkew ≡ +1 (mod 3)` sur `(-,+,-)` | 3406/3406 | **3406/3406** |
| `gapSkew ≡ -1 (mod 3)` sur `(+,-,+)` | 3374/3374 | **3374/3374** |
| `gapSkew ≡ 0 (mod 3)` sur les retours constants | 3056/3056 | **3056/3056** |
| `p_centre² = p_gauche · p_droit` | 0/9836 | **0/9836** |

Deux contrôles supplémentaires, non demandés mais gratuits :

* `centered_chebyshev_full_mark_correct = 9836/9836` — la marque calculée depuis l'incrément
  RÉEL de `primeGapMidpointError` et les DEUX relevés entiers de `Round26DF`, et pas seulement
  depuis son cœur grammatical, donne bien `0` (retour constant) / `3` (retour alternant) ;
* `round26df_lifts_integral = 9836/9836` — les deux relevés `k_L`, `k_R` de
  `gap_eq_six_mul_add_cross_add_coboundary` sont effectivement entiers sur tout l'échantillon.

Le contrôle `center_is_arithmetic_mean = 844/9836` porte exactement sur le même sous-ensemble
que `equal_gaps_among_same_state = 844` : le pivot est le milieu arithmétique du bloc si et
seulement si les deux gaps sont égaux, ce qui n'arrive JAMAIS sur un retour alternant. C'est la
lecture expérimentale du no-go `alternating_return_gaps_ne`.

Statut : **EXPERIMENT** — confirme les théorèmes compilés du §5 et du §6 du module Lean, sur un
échantillon fini. Ne prouve rien de plus qu'eux.

---

## Bloc B — holdout dynamique : récurrence brute du profil de pivot

348 513 premiers (jusqu'à 5·10⁶), 100 premiers zéros de `ζ` (mpmath), 99 pas de battement
`B = 2π/(γ' − γ)`.

Protocole : pour chaque pas `B`, découper l'axe `log p` en fenêtres de longueur `B` ; dans
chaque fenêtre, calculer le profil normalisé des quatre motifs de retour ; mesurer la distance
`L1` entre fenêtres SUCCESSIVES. Contrôle : mêmes mesures avec `B` perturbé de ±1 % et ±2 %.

| quantité | valeur |
|---|---|
| paires de fenêtres, pas exact | 236 |
| paires de fenêtres, contrôle | 942 |
| médiane `L1` exacte | 0.054881 |
| médiane `L1` contrôle | 0.056152 |
| exacte − contrôle | −0.001272 |
| moyenne `L1` exacte / contrôle | 0.064519 / 0.064459 |

**Verdict : `NULL_NO_RAW_RECURRENCE`.**

Le pas de battement exact ne sépare pas des pas perturbés : l'écart médian est de l'ordre de
`10⁻³` sur une distance `L1` de l'ordre de `5·10⁻²`, et il change de signe entre médiane et
moyenne. Ce résultat est du même ordre et de même signe que le pilote annoncé dans le cahier
des charges (médiane exacte ≈ 0.0918488 contre contrôle ≈ 0.0921633 sur 1632 paires) ; les
valeurs absolues diffèrent parce que le découpage en fenêtres et le nombre de paires retenues
ne sont pas les mêmes, la conclusion est identique.

Aucun réglage n'a été tenté pour améliorer ce chiffre.

**`RAW_CENTER_PROFILE_RECURRENCE = CLOSED / NULL`.**

Statut : **REJECTED** (comme hypothèse promouvable). Cela ne réfute pas la covariance dynamique
du §8 du module Lean, qui est une propriété du facteur central et non du profil grammatical
brut ; cela ferme seulement la lecture BRUTE du profil de pivot.

---

## Ce que le tour a établi côté Lean (résumé, détail dans `docs/RH_Hypotheses.md`)

Le point central : les deux incidences `τ51` (arête entrante) et `τ15` (arête sortante) du
sommet `p_{n+1}` portent EXACTEMENT le même facteur membre-sensitive central
`source · towerCharacter(p_{n+1}) ρ`, et cette factorisation est établie au niveau du TERME du
canal Chebyshev/Perron du carrier, donc AVANT tout `totalColumnBridge` / `tsum`
(`twoIncidences_share_central_member_sensitive_factor`, inconditionnel).

Ce qui est perdu n'est pas le facteur, c'est l'INDICE de Dirichlet
(`incoming_incidence_not_pivot_indexed`, no-go PROUVÉ), et le seul transport de poids qui le
réparerait est PROUVÉ de force RH (`centralPivotWeightTransport_two_is_target_strength`), donc
interdit comme étape intermédiaire.
