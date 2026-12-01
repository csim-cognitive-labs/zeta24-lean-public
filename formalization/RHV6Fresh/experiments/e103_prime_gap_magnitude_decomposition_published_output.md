# E103 -- decomposition g_n = 6*a_n + r_n : la magnitude a_n derriere la grammaire rigide r_n (premiers p>3 jusqu'a 2,000,000, calcul direct, aucun zero, aucun beta)

## A. Recherche du dataset historique "2 millions de premiers" (demande explicite de l'auteur)
Grep exhaustif de `research/`, `validation/p4_autoresearch_prime/`, `src/p4_prime_emergence/`, `formalization/rh_gap_criterion/`, `docs/`, `scripts/` pour toute mention (FR/EN, chiffree ou textuelle) d'un sieve/dataset de 2 000 000 de premiers : **aucun artefact trouve**. Les echelles reellement presentes dans l'historique : E44/E49/E50 (15 vrais zeros ON, echantillon minuscule, aucun sieve de premiers a grande echelle) ; campagnes P4 "massive_prime_gap_pattern_factory" (recensements de PATTERNS jusqu'a N=50000 lignes, pas un sieve de premiers jusqu'a 2 000 000) ; la verification directe la plus large deja documentee, CLAUDE.md §4 (2026-09-27), premiers jusqu'a 200 000 (17 981 transitions, 10 671 non nulles). Rapporte honnetement : rien n'est fabrique a la place d'un artefact introuvable. Ce script produit une verification FRAICHE, dix fois plus large (2 000 000), jamais une reconstruction d'un historique inexistant.

## B. Rigidite r_n, extension x10 de CLAUDE.md §4 (200 000 -> 2 000 000)
- premiers <= 2,000,000 : 148,933 au total, 148,931 avec p>3 (precondition `prime_goodMod6`)
- `GoodMod6` (p%6 in {1,5}) sans exception : OUI
- classe d'ecart r_n toujours dans {0,2,4} : OUI
- recomposition g_n = 6*a_n + r_n exacte sur tous les ecarts : OUI
- transitions non nulles (86,007 au total) : alternance stricte 2,4,2,4,... OUI -- occurrences 2->2 : 0, occurrences 4->4 : 0 (attendu : 0 dans les deux cas, `gapClass6_alternates`)

## C. NOUVEAU -- le signal de magnitude a_n que le strip mod 6 elimine
- a_n moyen : 1.9494 ; a_n max observe : 22 (ecart g_n = 132 entre p_n=1357201 et p_{n+1}=1357333)

Croissance du maximum courant de a_n avec le rang (observation numerique seulement -- direction compatible avec la conjecture de Cramer g_n = O((log p_n)^2), JAMAIS supposee ni utilisee comme premisse) :

| rang n (ecarts examines) | p_n a ce rang | max_{k<=n} a_k | log(p_n) |
|---:|---:|---:|---:|
| 1,000 | 7,937 | 5 | 8.979 |
| 10,000 | 104,761 | 12 | 11.559 |
| 100,000 | 1,299,763 | 19 | 14.078 |
| 148,930 | 1,999,993 | 22 | 14.509 |

## D. Patterns nommes classiques = tranches (r_n, a_n) a petite magnitude, pas une notion nouvelle
| pattern nomme | (r_n, a_n) | ecart g_n correspondant | occurrences <= 2 000 000 |
|---|---|---:|---:|
| jumeaux (g=2) | (2,0) | 2 | 14,870 |
| cousins (g=4) | (4,0) | 4 | 14,741 |
| sexy (g=6) | (0,1) | 6 | 24,531 |
| g=8 (r=2,a=1) | (2,1) | 8 | 10,280 |
| g=10 (r=4,a=1) | (4,1) | 10 | 12,967 |
| g=12 (r=0,a=2) | (0,2) | 12 | 15,141 |

## E. Association a_n <-> type de transition r_prev -> r_next
Les transitions 2->2 et 4->4 sont IMPOSSIBLES (`gapClass6_alternates`, verifie section B) : seuls 7 types existent reellement, verifie ci-dessous (comptage nul sur les deux exclus, pas suppose).

| transition r_prev -> r_next | occurrences | a_n moyen sur cette transition |
|---|---:|---:|
| 0 -> 0 | 24,850 | 2.5156 |
| 0 -> 2 | 19,038 | 1.5504 |
| 0 -> 4 | 19,035 | 1.4466 |
| 2 -> 0 | 19,035 | 2.4827 |
| 2 -> 4 | 23,968 | 1.6003 |
| 4 -> 0 | 19,038 | 2.4423 |
| 4 -> 2 | 23,965 | 1.6129 |
| 2 -> 2 | 0 | — |
| 4 -> 4 | 0 | — |

Observation numerique (asymetrie reelle, jamais un theoreme) : les transitions ARRIVANT sur r_next=0 (0->0, 2->0, 4->0) portent un a_n moyen (2.4802) sensiblement plus grand que les transitions arrivant sur r_next in {2,4} (1.5525) -- un ecart multiple de 6 "maintenu" (r=0) est en moyenne plus grand qu'un ecart qui change effectivement d'etat mod 6. Ceci reste une observation statistique sur cette plage (2 000 000), pas une loi demontree, et ne fait entrer aucun beta (§G).

## F. Familles (runs de r_n constant) : la longueur du run est-elle liee a la magnitude a_n ?
- 124,080 runs au total ; longueur moyenne : 1.2003 ; longueur max : 11
- correlation (Pearson) entre longueur du run et a_n moyen SUR ce run : 0.1204
- interpretation honnete : aucune association forte detectee (|r|<0.2) -- ceci reste une observation statistique sur les 2 000 000 premiers, PAS un theoreme, PAS une nouvelle route de contradiction OFF (aucun beta n'entre dans a_n non plus, voir §G).

## G. Portee et limite (aucune contradiction, ceci ne pretend rien de plus)
`a_n` est, exactement comme `r_n` (E102 §D), une fonction du RANG SEUL -- donc de la suite fixe des premiers -- aucun `beta` n'entre dans son calcul. Ajouter ce signal ne cree donc PAS un nouveau canal beta-visible : le seul canal ou beta entre reellement reste l'amplitude du terme explicite (R5, `zeroTerm_norm`, illustre par E101). Ce que ce script etablit : la rigidite mod 6 (r_n, E102) est une PROJECTION tres contrainte (3 valeurs possibles, alternance forcee) d'un signal sous-jacent (a_n) qui fluctue fortement et croit sans borne connue -- c'est PRECISEMENT pourquoi r_n seul ne peut jamais detecter un rang OFF (R1 MORTE, E102) : la grammaire rigide ne voit qu'une projection quasi-constante d'un signal riche mais lui-meme aveugle a beta.

STATUS = VERIFICATION -- rigidite r_n confirmee jusqu'a 2 000 000 (extension x10 de CLAUDE.md §4) : TOUTES CONFORMES ; signal de magnitude a_n caracterise (distribution, croissance, patterns nommes, association aux transitions, familles) pour la premiere fois dans ce depot ; aucun artefact historique "2 millions de premiers" retrouve (rapporte, pas fabrique) ; aucune contradiction, aucun beta observe, RH_FOUND=FALSE
