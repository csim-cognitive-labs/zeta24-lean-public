# E089 -- identite de rang Von Mangoldt/Chebyshev sur les contacts de la Tour (300 zeros publies)

Statut : VERIFICATION NUMERIQUE d'un theoreme deja compile et inconditionnel (countedRank_eq_vonMangoldt, Direct/StateCount.lean ; producedPrime_eq_vonMangoldt, Voyage/TowerReading.lean). Deux implementations independantes de pi(x) (crible local, sympy.primepi).

- accord des deux implementations independantes de pi(x) sur les 300 rangs (haut et bas) : 300/300
- rang compte au contact superieur pi(C+) = n+1 (identite countedRank_eq_vonMangoldt) : 205/300
- premier constate p(pi(C+)) = p_min (identite countedPrime_eq_vonMangoldt) : 205/300
- rang compte au contact inferieur pi(C-) = n (cote entree, meme identite) : 212/300
- les quatre controles simultanement (rang haut, premier constate, rang bas, accord des deux implementations) : 132/300

## Table (15 premiers zeros + 3 rangs de controle)
| n | T | k | C- | C+ | pi(C-) crible | pi(C-) sympy | pi(C+) crible | pi(C+) sympy | p_min |
|---|---|---|---|---|---|---|---|---|---|
| 1 | 14.1347 | 4 | 2.7120 | 3.3870 | 1 | 1 | 2 | 2 | 3 |
| 2 | 21.0220 | 10 | 4.7971 | 5.5704 | 2 | 2 | 3 | 3 | 5 |
| 3 | 25.0109 | 14 | 6.1752 | 7.0016 | 3 | 3 | 4 | 4 | 7 |
| 4 | 30.4249 | 22 | 10.2037 | 11.3136 | 4 | 4 | 5 | 5 | 11 |
| 5 | 32.9351 | 26 | 12.5198 | 13.7728 | 5 | 5 | 6 | 6 | 13 |
| 6 | 37.5862 | 33 | 16.4397 | 17.8729 | 6 | 6 | 7 | 7 | 17 |
| 7 | 40.9187 | 37 | 17.7932 | 19.2131 | 7 | 7 | 8 | 8 | 19 |
| 8 | 43.3271 | 42 | 21.7879 | 23.4264 | 8 | 8 | 9 | 9 | 23 |
| 9 | 48.0052 | 50 | 27.2389 | 29.0811 | 9 | 9 | 10 | 10 | 29 |
| 10 | 49.7738 | 53 | 29.2704 | 31.1774 | 10 | 10 | 11 | 11 | 31 |
| 11 | 52.9703 | 60 | 36.1613 | 38.3708 | 11 | 11 | 12 | 12 | 37 |
| 12 | 56.4462 | 66 | 40.4874 | 42.8047 | 12 | 12 | 13 | 13 | 41 |
| 13 | 59.3470 | 70 | 41.7560 | 44.0259 | 13 | 13 | 14 | 14 | 43 |
| 14 | 60.8318 | 74 | 46.8681 | 49.3522 | 14 | 14 | 15 | 15 | 47 |
| 15 | 65.1125 | 81 | 51.0164 | 53.5382 | 15 | 15 | 16 | 16 | 53 |
| 100 | 236.5242 | 474 | 545.9111 | 553.2105 | 100 | 100 | 101 | 101 | 547 |
| 200 | 396.3819 | 897 | 1228.1787 | 1237.9515 | 200 | 200 | 203 | 203 | 1229 |
| 300 | 541.8474 | 1309 | 1983.0385 | 1994.5694 | 299 | 299 | 301 | 301 | 1993 |

- RECTIFICATION (auteur, 2026-09-27) : aucune loi ne dit que la cellule ne contient qu'un seul premier -- retire de la lecture precedente. Ce qui est effectivement obligatoire et verifie 300/300 et 300/300 (sans exception) : le SIGNE de l'ecart au contact superieur est toujours >= 0, le signe de l'ecart au contact inferieur est toujours <= 0 -- consequence directe et forcee du containment (C- <= p_min <= C+, 300/300). L'exces au-dela de zero mesure seulement si un premier SUPPLEMENTAIRE tombe aussi dans la marge geometrique autour de p_min ; ce n'est ni interdit ni requis par aucun theoreme, c'est un fait de repartition des premiers, jamais une contradiction.

## Constat -- distinction stricte entre ce qui est theoreme et ce qui est mesure
- Les deux implementations independantes de pi(x) (crible local, sympy.primepi) s'accordent PARTOUT (300/300) : aucun bug d'implementation, le calcul est fiable.
- `countedRank_eq_vonMangoldt` / `countedPrime_eq_vonMangoldt` sont des identites DEFINITIONNELLES deja compilees, vraies pour TOUT reel sans hypothese : countedRank n'est RIEN d'autre que pi(floor(C+)) ecrit deux facons ; ce fait ne peut pas echouer, il n'est pas mesure ici, il est deja demontre.
- Ce que ce script mesure EN PLUS, et qui n'est PAS un theoreme : est-ce que pi(C+) vaut exactement n+1 (autrement dit, la cellule du pivot contient EXACTEMENT un seul premier, celui attendu, ni zero ni deux) -- reponse : NON partout, seulement 205/300 au contact haut et 212/300 au contact bas. Aucune contradiction avec un theoreme : le containment (C- < p_min <= C+, 300/300, E075) ne garantit jamais l'unicite du premier dans la cellule ; ce deficit est EXACTEMENT le phenomene de saut de cellule deja documente (`own_cell_contact_check_published.py`, commit 0f7ca9d4 : 79/300, 88/300, 95/300 echecs pour d dans {-1,0,1}), mesure ici sous une forme independante (pi(x) externe plutot que d)  et retrouvant le meme ordre de grandeur.
- Verdict honnete : le noyau rigidifie (unicite Tour/contacts + chaine arithmetique + identite de comptage Von Mangoldt/Chebyshev) est un theoreme et reste indestructible EN TANT QUE THEOREME. Mais 'indestructible' ne veut pas dire que toute consequence naive qu'on pourrait lui attribuer (ici : un seul premier exact par cellule, rang = n+1 partout) est elle-meme un theoreme ou tient numeriquement a 300/300 -- ce n'est PAS le cas, et pretendre le contraire serait fabriquer un resultat. Ceci NE touche PAS C_lecture (`secondTower_reads_occurrence_iff_coordinate_lt`) : aucun theoreme ne relie ce noyau a la lecture C_lecture. RH_FOUND reste FALSE.

IMPLEMENTATIONS_AGREE = 300/300
RANK_PLUS_EQ_N_PLUS_1 (NON theoreme, mesure) = 205/300
RANK_MINUS_EQ_N (NON theoreme, mesure) = 212/300
FULL_FOUR_CHECKS = 132/300
STATUS = VERIFICATION -- resultat NEGATIF sur la conjecture 'un seul premier par cellule, rang exact'
