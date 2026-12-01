# E102 -- rigidite mod 6 (GoodMod6/state6/gapClass6/alternation) sur 300 zeros ON reels, sous insertion de K paires miroir synthetiques etiquetees (jamais a la place des zeros reels)

## A. Verifications par sequence (300 ON reels + K paires OFF etiquetees, K=0/1/3/10)
Precondition du theoreme (`prime_goodMod6 : p > 3`) : le tout premier `p_min` de la sequence (rang 1, `p_min=3`) est exclu de cette couche pour chaque sequence -- 3 n'est pas `> 3` -- jamais retire de `merged`, seulement ignore par `state6`/`gap_class6`. Colonne "exclus" = nombre de `p_min ≤ 3` par sequence (attendu : 1, toujours le meme rang 1).

| sequence | membres totaux | exclus (p≤3) | tous p_min>3 GoodMod6 | classe d'ecart toujours dans {0,2,4} | alternance stricte des transitions non nulles | histogramme classes (0/2/4) | classes portees par un rang OFF |
|---|---|---|---|---|---|---|---|
| K=0 (ON pur, baseline) | 300 | 1 | OUI | OUI | OUI | 0:105 / 2:97 / 4:96 | — |
| K=1 paires inserees | 302 | 1 | OUI | OUI | OUI | 0:105 / 2:98 / 4:97 | [2, 4] |
| K=3 paires inserees | 306 | 1 | OUI | OUI | OUI | 0:106 / 2:99 / 4:99 | [0, 2, 4] |
| K=10 paires inserees | 320 | 1 | OUI | OUI | OUI | 0:109 / 2:105 / 4:104 | [0, 2, 4] |

## B. Ce que la colonne "classes portees par un rang OFF" etablit
Les transitions dont une extremite est un rang OFF-PAIR portent EXACTEMENT les memes classes {0,2,4} que les transitions purement ON, jamais une classe distincte, jamais une 5e valeur : le rang OFF est grammaticalement INDISTINGUABLE dans cette couche -- verification numerique, a l'echelle (300 zeros reels + jusqu'a 20 membres OFF), de `offline_member_leaves_complete_grammar_unchanged` (corpus historique cite CLAUDE.md §4).

## C. Ce que l'insertion change (rappel, deja etabli E094/E095, confirme ici a plus grande echelle)
- decalage de rang du DERNIER zero ON reel sous K=10 paires inserees : +20 (= 2 x 10, chaque paire consomme deux rangs -- E095).
- la sequence des `p_min` LUE PAR RANG (ON et OFF confondus) est un prefixe plus long de la suite alternee des vrais premiers : aucune valeur de premier n'est sautee ni dupliquee sous aucun des 4 K testes (verifie par l'injectivite/la progression stricte, deja NON re-verifiees ici -- E094/E095 les etablissent, ce script ne les rejoue pas).

## D. Portee et limite (aucune contradiction, ceci ne pretend rien de plus)
Cette couche (mod 6, classes d'ecart, alternance) est une FONCTION DU RANG SEUL (`p_min` -- donc de la suite fixe des premiers) : aucun `beta` n'entre dans `state6`/`gap_class6`. C'est exactement le statut de la route R1 (`PLAN_E096_E100_verrou_hauteur_20260927.md` §1) : **MORTE, aveugle a beta, theoreme, pas une case vide**. Le seul canal ou beta entre reellement est l'amplitude du terme explicite (R5, `zeroTerm_norm`) -- illustre separement par E101 (meme hauteur T, beta different, phase et contact deplaces) -- jamais cette couche de grammaire.

STATUS = VERIFICATION -- rigidite mod 6 confirmee sur les 4 sequences (K=0,1,3,10), au-dela du seul rang 1 exclu par la precondition p>3 (`prime_goodMod6`) : TOUTES CONFORMES, aucune 5e classe, alternance stricte 100% y compris a travers les rangs OFF, aucun rang OFF distinguable par cette couche, aucune contradiction, rien de nouveau prouve, RH_FOUND=FALSE
