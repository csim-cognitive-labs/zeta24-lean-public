# Audit C_lecture — rang du premier compté au dernier rayon, zéros publiés (2026-09-22)

Source : zéros publiés d'Odlyzko (table `zeros1`, 15 premiers zéros, β = 1/2, ordonnées à 9 décimales, fichier `data/odlyzko_zeros1_first300.txt`) ; paires historiques (C⁻, C⁺), k_hist et pivots E071 recopiés tels quels du script existant `proper_state_fidelity_published.py` (origine : `research/e071_authentic_contact_formula_audit_20260920/run.py`, `docs/experiments/E071_AUTHENTIC_CONTACT_FORMULA_AUDIT_20260920.md`).

Date : 2026-09-22. Script : `c_lecture_rank_audit_published.py` (Python 3, stdlib seule, crible exact).

Statut : VERIFICATION, jamais DEFINITION ; ne réfute jamais un énoncé de maître, seulement l'implémentation testée. Aucun zéro synthétique.

Conventions transcrites (RHV3Lean) : `nEdgePrimeRank x = Nat.count Nat.Prime (⌊x⌋₊ + 1)` = π(x) ; `fnPrimeAtRank r = Nat.nth Nat.Prime r` (p_0 = 2) ; `countedPrime = fnPrimeAtRank (nEdgePrimeRank C⁺ − 1)` ; `nZeroSourceIndex z` = nombre de zéros supérieurs strictement antérieurs dans l'ordre (T, β) — sur la liste publiée (β = 1/2, T strictement croissant) c'est j − 1 pour Z_j, lecture de la définition ; `occurrence = p_n`, `expectedMinimumPrime = p_{n+1}`.

---

source : zéros publiés d'Odlyzko (`zeros1`, 15 premiers, β = 1/2), fichier `odlyzko_zeros1_first300.txt` ; paires (C⁻, C⁺) historiques E071 recopiées de `proper_state_fidelity_published.py`
convention : p_0 = 2 ; π(x) = #{p ≤ ⌊x⌋} ; countedPrime = p_{π(C⁺) − 1} ; n(z) = j − 1 (lecture de nZeroSourceIndex sur la liste publiée, β = 1/2, T croissant)

## Table 1 — lecture C_lecture au dernier rayon historique C⁺_hist

| j | T | C⁻_hist | C⁺_hist | k_hist | m | n(z) | occurrence=p_n | expectedMin=p_{n+1} | π(C⁺) | countedPrime=p_{π(C⁺)−1} | pivot_hist | relation |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| 1 | 14.134725142 | 2.711958785357 | 3.386956682246 | 4 | 1 | 0 | 2 | 3 | 2 | 3 | 3 | EXPECTED_MIN |
| 2 | 21.022039639 | 4.797132274455 | 5.570367919385 | 10 | 1 | 1 | 3 | 5 | 3 | 5 | 5 | EXPECTED_MIN |
| 3 | 25.010857580 | 6.175152195952 | 7.001627926974 | 14 | 1 | 2 | 5 | 7 | 4 | 7 | 7 | EXPECTED_MIN |
| 4 | 30.424876126 | 10.203703046818 | 11.313628568043 | 22 | 1 | 3 | 7 | 11 | 5 | 11 | 11 | EXPECTED_MIN |
| 5 | 32.935061588 | 12.519750118410 | 13.772789780756 | 26 | 1 | 4 | 11 | 13 | 6 | 13 | 13 | EXPECTED_MIN |
| 6 | 37.586178159 | 16.439726768932 | 17.872880198571 | 33 | 1 | 5 | 13 | 17 | 7 | 17 | 17 | EXPECTED_MIN |
| 7 | 40.918719012 | 17.793212164201 | 19.213121613095 | 37 | 1 | 6 | 17 | 19 | 8 | 19 | 19 | EXPECTED_MIN |
| 8 | 43.327073281 | 21.787932306575 | 23.426433450072 | 42 | 1 | 7 | 19 | 23 | 9 | 23 | 23 | EXPECTED_MIN |
| 9 | 48.005150881 | 27.238888230768 | 29.081100356062 | 50 | 1 | 8 | 23 | 29 | 10 | 29 | 29 | EXPECTED_MIN |
| 10 | 49.773832478 | 29.270397379051 | 31.177417414409 | 53 | 1 | 9 | 29 | 31 | 11 | 31 | 31 | EXPECTED_MIN |
| 11 | 52.970321478 | 36.161272714734 | 38.370820037842 | 60 | 1 | 10 | 31 | 37 | 12 | 37 | 37 | EXPECTED_MIN |
| 12 | 56.446247697 | 40.487406789284 | 42.804675692522 | 66 | 1 | 11 | 37 | 41 | 13 | 41 | 41 | EXPECTED_MIN |
| 13 | 59.347044003 | 41.755998180273 | 44.025942761549 | 70 | 1 | 12 | 41 | 43 | 14 | 43 | 43 | EXPECTED_MIN |
| 14 | 60.831778525 | 46.868149741354 | 49.352196508088 | 74 | 1 | 13 | 43 | 47 | 15 | 47 | 47 | EXPECTED_MIN |
| 15 | 65.112544048 | 51.016414041189 | 53.538235430116 | 81 | 1 | 14 | 47 | 53 | 16 | 53 | 53 | EXPECTED_MIN |

## Table 2 — cellule historique (C⁻, C⁺] : largeur, premiers contenus, pivot, lectures k et m

| j | largeur C⁺−C⁻ | #premiers dans (C⁻,C⁺] | premiers dans (C⁻,C⁺] | pivot_hist ∈ (C⁻,C⁺] | k lu | m lu |
|---|---:|---:|---|---|---:|---:|
| 1 | 0.674997897 | 1 | [3] | True | 4.000000000 | 1.000000000 |
| 2 | 0.773235645 | 1 | [5] | True | 10.000000000 | 1.000000000 |
| 3 | 0.826475731 | 1 | [7] | True | 14.000000000 | 1.000000000 |
| 4 | 1.109925521 | 1 | [11] | True | 22.000000000 | 1.000000000 |
| 5 | 1.253039662 | 1 | [13] | True | 26.000000000 | 1.000000000 |
| 6 | 1.433153430 | 1 | [17] | True | 33.000000000 | 1.000000000 |
| 7 | 1.419909449 | 1 | [19] | True | 37.000000000 | 1.000000000 |
| 8 | 1.638501143 | 1 | [23] | True | 42.000000000 | 1.000000000 |
| 9 | 1.842212125 | 1 | [29] | True | 50.000000000 | 1.000000000 |
| 10 | 1.907020035 | 1 | [31] | True | 53.000000000 | 1.000000000 |
| 11 | 2.209547323 | 1 | [37] | True | 60.000000000 | 1.000000000 |
| 12 | 2.317268903 | 1 | [41] | True | 66.000000000 | 1.000000000 |
| 13 | 2.269944581 | 1 | [43] | True | 70.000000000 | 1.000000000 |
| 14 | 2.484046767 | 1 | [47] | True | 74.000000000 | 1.000000000 |
| 15 | 2.521821389 | 1 | [53] | True | 81.000000000 | 1.000000000 |

## Table 3 — paires de contrôle `analyticPairAt z k` (k = k_hist−1, k_hist, k_hist+1) : la relation dépend de k

| j | k | k−k_hist | C⁻(k) | C⁺(k) | π(C⁺(k)) | countedPrime(k) | relation(k) | #premiers dans (C⁻(k),C⁺(k)] |
|---|---:|---:|---:|---:|---:|---:|---|---:|
| 1 | 3 | -1 | 2.171483471 | 2.711958785 | 1 | 2 | OCCURRENCE | 0 |
| 1 | 4 | +0 | 2.711958785 | 3.386956682 | 2 | 3 | EXPECTED_MIN | 1 |
| 1 | 5 | +1 | 3.386956682 | 4.229959404 | 2 | 3 | EXPECTED_MIN | 0 |
| 2 | 9 | -1 | 4.131231256 | 4.797132274 | 2 | 3 | OCCURRENCE | 0 |
| 2 | 10 | +0 | 4.797132274 | 5.570367919 | 3 | 5 | EXPECTED_MIN | 1 |
| 2 | 11 | +1 | 5.570367919 | 6.468239144 | 3 | 5 | EXPECTED_MIN | 0 |
| 3 | 13 | -1 | 5.446234082 | 6.175152196 | 3 | 5 | OCCURRENCE | 0 |
| 3 | 14 | +0 | 6.175152196 | 7.001627927 | 4 | 7 | EXPECTED_MIN | 1 |
| 3 | 15 | +1 | 7.001627927 | 7.938718281 | 4 | 7 | EXPECTED_MIN | 0 |
| 4 | 21 | -1 | 9.202666964 | 10.203703047 | 4 | 7 | OCCURRENCE | 0 |
| 4 | 22 | +0 | 10.203703047 | 11.313628568 | 5 | 11 | EXPECTED_MIN | 1 |
| 4 | 23 | +1 | 11.313628568 | 12.544288165 | 5 | 11 | EXPECTED_MIN | 0 |
| 5 | 25 | -1 | 11.380711208 | 12.519750118 | 5 | 11 | OCCURRENCE | 0 |
| 5 | 26 | +0 | 12.519750118 | 13.772789780 | 6 | 13 | EXPECTED_MIN | 1 |
| 5 | 27 | +1 | 13.772789780 | 15.151239965 | 6 | 13 | EXPECTED_MIN | 0 |
| 6 | 32 | -1 | 15.121492072 | 16.439726769 | 6 | 13 | OCCURRENCE | 0 |
| 6 | 33 | +0 | 16.439726769 | 17.872880198 | 7 | 17 | EXPECTED_MIN | 1 |
| 6 | 34 | +1 | 17.872880198 | 19.430970543 | 8 | 19 | AUTRE(p_7=19, r=7) | 1 |
| 7 | 36 | -1 | 16.478238440 | 17.793212164 | 7 | 17 | OCCURRENCE | 1 |
| 7 | 37 | +0 | 17.793212164 | 19.213121613 | 8 | 19 | EXPECTED_MIN | 1 |
| 7 | 38 | +1 | 19.213121613 | 20.746340723 | 8 | 19 | EXPECTED_MIN | 0 |
| 8 | 41 | -1 | 20.264031877 | 21.787932306 | 8 | 19 | OCCURRENCE | 0 |
| 8 | 42 | +0 | 21.787932306 | 23.426433450 | 9 | 23 | EXPECTED_MIN | 1 |
| 8 | 43 | +1 | 23.426433450 | 25.188153537 | 9 | 23 | EXPECTED_MIN | 0 |
| 9 | 49 | -1 | 25.513375456 | 27.238888231 | 9 | 23 | OCCURRENCE | 0 |
| 9 | 50 | +0 | 27.238888231 | 29.081100356 | 10 | 29 | EXPECTED_MIN | 1 |
| 9 | 51 | +1 | 29.081100356 | 31.047904407 | 11 | 31 | AUTRE(p_10=31, r=10) | 1 |
| 10 | 52 | -1 | 27.480023484 | 29.270397378 | 10 | 29 | OCCURRENCE | 1 |
| 10 | 53 | +0 | 29.270397378 | 31.177417414 | 11 | 31 | EXPECTED_MIN | 1 |
| 10 | 54 | +1 | 31.177417414 | 33.208683299 | 11 | 31 | EXPECTED_MIN | 0 |
| 11 | 59 | -1 | 34.078960080 | 36.161272714 | 11 | 31 | OCCURRENCE | 0 |
| 11 | 60 | +0 | 36.161272714 | 38.370820037 | 12 | 37 | EXPECTED_MIN | 1 |
| 11 | 61 | +1 | 38.370820037 | 40.715376418 | 12 | 37 | EXPECTED_MIN | 0 |
| 12 | 65 | -1 | 38.295585284 | 40.487406789 | 12 | 37 | OCCURRENCE | 0 |
| 12 | 66 | +0 | 40.487406789 | 42.804675693 | 13 | 41 | EXPECTED_MIN | 1 |
| 12 | 67 | +1 | 42.804675693 | 45.254571889 | 14 | 43 | AUTRE(p_13=43, r=13) | 1 |
| 13 | 69 | -1 | 39.603090238 | 41.755998179 | 13 | 41 | OCCURRENCE | 1 |
| 13 | 70 | +0 | 41.755998179 | 44.025942760 | 14 | 43 | EXPECTED_MIN | 1 |
| 13 | 71 | +1 | 44.025942760 | 46.419286341 | 14 | 43 | EXPECTED_MIN | 0 |
| 14 | 73 | -1 | 44.509132633 | 46.868149740 | 14 | 43 | OCCURRENCE | 0 |
| 14 | 74 | +0 | 46.868149740 | 49.352196507 | 15 | 47 | EXPECTED_MIN | 1 |
| 14 | 75 | +1 | 49.352196507 | 51.967899598 | 15 | 47 | EXPECTED_MIN | 0 |
| 15 | 80 | -1 | 48.613378471 | 51.016414041 | 15 | 47 | OCCURRENCE | 0 |
| 15 | 81 | +0 | 51.016414041 | 53.538235430 | 16 | 53 | EXPECTED_MIN | 1 |
| 15 | 82 | +1 | 53.538235430 | 56.184714407 | 16 | 53 | EXPECTED_MIN | 0 |

## Résumé

- countedPrime(C⁺_hist) = occurrence p_n        : 0 / 15
- countedPrime(C⁺_hist) = expectedMin p_{n+1}  : 15 / 15
- countedPrime(C⁺_hist) = autre                 : 0 / 15
- pivot_hist ∈ (C⁻_hist, C⁺_hist]              : 15 / 15
- exactement un premier dans (C⁻_hist, C⁺_hist] : 15 / 15
- m lu = 1 sur les 15 paires                    : True
- contrôle k = k_hist-1 : OCCURRENCE 15, EXPECTED_MIN 0, AUTRE 0 (sur 15)
- contrôle k = k_hist+0 : OCCURRENCE 0, EXPECTED_MIN 15, AUTRE 0 (sur 15)
- contrôle k = k_hist+1 : OCCURRENCE 0, EXPECTED_MIN 12, AUTRE 3 (sur 15)

Relation observée (constat, sans interprétation) : sur les 15 zéros publiés, countedPrime(C⁺_hist) = p_{π(C⁺_hist) − 1} = p_{n(z) + 1} = expectedMinimumPrime z, soit π(C⁺_hist) = n(z) + 2 : le rang compté au dernier rayon historique est décalé de +1 par rapport au rang d'occurrence n(z).

STATUT : VERIFICATION, jamais DEFINITION ; ne réfute jamais un énoncé de maître, seulement l'implémentation testée.
