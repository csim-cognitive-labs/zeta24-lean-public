# E45 — Tour harmonique corrigée × 15 vrais zéros × triplets de premiers

Date : 2026-09-01

## Objet

Faire voyager les quinze vrais zéros positifs gelés dans `RH_EXPERIMENTS`/E44 avec la géométrie tangentielle corrigée, puis identifier le premier étage dont l'intervalle de contacts contient exactement trois nombres premiers. Comparer les deux écarts internes ainsi obtenus avec l'environnement premier canonique du même événement et, séparément, avec l'ordre des écarts de hauteur précédent/suivant du zéro.

## Sources et correction de protocole

- hauteurs : `research/e44_independent_inverse_20260825/results.json` ;
- pivots expérimentaux E41 : `research/prime_zero_inverse_certification_20260825/results.json` ;
- géométrie normative : `TrueZeroTangentContactGeometry.lean` et `HarmonicTower.lean` ;
- convention : `(L,R]` ;
- `k` n'est enregistré que comme paramètre interne de reproduction, jamais comme objet sémantique.

Le transport utilisé est exactement :

```text
L = tangentContact(beta,gamma,k)
R_m = tangentContact(beta,gamma,k+m)
log(R_m/L) = m*pi/gamma
```

L'ancienne campagne multi-étages où `L` était elle-même multipliée par `m` n'est pas réutilisée.

## Résultats

| Z | gamma | pivot | k interne | L | étage 3P | R | 3 premiers dans (L,R] | gaps contacts | gap canon. entrant/sortant | Delta-gamma précédent | Delta-gamma suivant |
|---:|---:|---:|---:|---:|---:|---:|---|---|---|---:|---:|
| 1 | 14.134725141735 | 3 | 4 | 2.711958785 | 5 | 8.239784827 | 3,5,7 | 2,2 | 1,2 | — | 6.887314 |
| 2 | 21.022039638772 | 5 | 10 | 4.797132274 | 6 | 11.759661409 | 5,7,11 | 2,4 | 2,2 | 6.887314 | 3.988818 |
| 3 | 25.010857580146 | 7 | 14 | 6.175152196 | 6 | 13.120664780 | 7,11,13 | 4,2 | 2,4 | 3.988818 | 5.414019 |
| 4 | 30.424876125860 | 11 | 22 | 10.203703047 | 5 | 17.099300257 | 11,13,17 | 2,4 | 4,2 | 5.414019 | 2.510185 |
| 5 | 32.935061587739 | 13 | 26 | 12.519750118 | 5 | 20.170977742 | 13,17,19 | 4,2 | 2,4 | 2.510185 | 4.651117 |
| 6 | 37.586178158826 | 17 | 33 | 16.439726769 | 5 | 24.968608551 | 17,19,23 | 2,4 | 4,2 | 4.651117 | 3.332541 |
| 7 | 40.918719012147 | 19 | 37 | 17.793212164 | 7 | 30.455054318 | 19,23,29 | 4,6 | 2,4 | 3.332541 | 2.408354 |
| 8 | 43.327073280915 | 23 | 42 | 21.787932307 | 5 | 31.308827505 | 23,29,31 | 6,2 | 4,6 | 2.408354 | 4.678078 |
| 9 | 48.005150881167 | 29 | 50 | 27.238888231 | 5 | 37.783019722 | 29,31,37 | 2,6 | 6,2 | 4.678078 | 1.768682 |
| 10 | 49.773832477672 | 31 | 53 | 29.270397379 | 6 | 42.746221558 | 31,37,41 | 6,4 | 2,6 | 1.768682 | 3.196489 |
| 11 | 52.970321477714 | 37 | 60 | 36.161272715 | 3 | 43.203191261 | 37,41,43 | 4,2 | 6,4 | 3.196489 | 3.475926 |
| 12 | 56.446247697063 | 41 | 66 | 40.487406789 | 3 | 47.844686210 | 41,43,47 | 2,4 | 4,2 | 3.475926 | 2.900796 |
| 13 | 59.347044002602 | 43 | 70 | 41.755998180 | 5 | 54.408636587 | 43,47,53 | 4,6 | 2,4 | 2.900796 | 1.484735 |
| 14 | 60.831778524610 | 47 | 74 | 46.868149741 | 5 | 60.676594419 | 47,53,59 | 6,6 | 4,6 | 1.484735 | 4.280766 |
| 15 | 65.112544048082 | 53 | 81 | 51.016414041 | 4 | 61.876597803 | 53,59,61 | 6,2 | 6,6 | 4.280766 | — |

## Vérifications exactes sur les quinze lignes

```text
FIRST_THREE_PRIME_STAGE_FOUND = 15/15
THREE_PRIME_INTERVAL_STARTS_AT_E41_PIVOT = 15/15
CONTACT_GAP_1 = CANONICAL_OUTGOING_GAP = 15/15
CONTACT_GAP_2 = SUCCESSOR_OUTGOING_GAP = 15/15
CONTACT_GAP_PAIR = (PIVOT_INCOMING, PIVOT_OUTGOING) = 0/15
E44_GAMMA_ROUNDTRIP = 15/15
E44_BETA_ROUNDTRIP = 15/15
```

Donc la règle observée est :

```text
(L,R_m] = {P_Z, P_Z^+, P_Z^{++}} au premier étage contenant trois premiers
gaps_contacts = (P_Z^+ - P_Z, P_Z^{++} - P_Z^+)
               = (gap sortant du pivot, gap sortant de son successeur).
```

Elle ne fournit pas le couple `(gap entrant du pivot, gap sortant du pivot)`. La raison géométrique est déterministe : le contact gauche reste fixé entre le prédécesseur et le pivot ; augmenter l'étage ne peut donc jamais réintroduire le prédécesseur dans `(L,R_m]`.

## Comparaison avec les écarts de hauteur autour du zéro

Le maître interdit de transformer cette comparaison en identité numérique `DeltaGamma = Deltap`. On compare uniquement la direction locale des deux paires lorsque les deux écarts de hauteur existent.

Sur Z2..Z14, 13 lignes ont deux écarts de hauteur. Z14 donne une égalité des deux gaps premiers `(6,6)` et ne porte donc pas de direction stricte. Sur les 12 autres lignes :

```text
SIGN(contact_gap_2 - contact_gap_1) = - SIGN(DeltaGamma_next - DeltaGamma_previous)
12/12
```

Ce motif est un résultat expérimental fini, pas un théorème. Il ne doit pas être promu à une rigidité universelle sans extension et falsification.

## Verdict

```text
CORRECTED_TOWER_GEOMETRY_USED = true
OLD_MULTISTAGE_LEFT_RESCALING_USED = false
THREE_PRIME_CONTACT_INTERVAL_FOUND = 15_OF_15
CONTACT_INTERVAL_READS_PIVOT_PLUS_TWO_SUCCESSORS = 15_OF_15
CONTACT_GAPS_EQUAL_PIVOT_INCOMING_OUTGOING = false
CONTACT_GAPS_EQUAL_OUTGOING_AND_NEXT_OUTGOING = 15_OF_15
STRICT_ZERO_GAP_VS_CONTACT_GAP_DIRECTION_REVERSAL = 12_OF_12_COMPARABLE_NON_TIES
RAW_ZERO_GAP_EQUALS_PRIME_GAP = NOT_CLAIMED
RH_IMPLICATION = NONE_EXPERIMENTAL_CONTROL_ONLY
```
