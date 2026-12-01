# E104 -- invariance du canal magnitude a_n (et du canal rigide r_n) sous insertion de paires OFF etiquetees, sequence des 300 zeros ON reels + K paires synthetiques (E101/E102)

Complement de E103 (2 000 000 premiers PURS, sans zero) : ici la meme decomposition g=6a+r est verifiee sur la sequence des p_min des ZEROS eux-memes (ON+OFF confondus, meme construction que E101/E102), question que ni E102 (r_n seul) ni E103 (aucun zero) ne posent.

| variante | membres | exclus (p<=3) | prefixe r_n identique a K=0 | prefixe a_n identique a K=0 | premier ecart (rang, si rupture) |
|---|---|---|---|---|---|
| K=0 (reference) | 300 | 1 | -- | -- | -- |
| K=1 | 302 | 1 | OUI | OUI | aucun |
| K=3 | 306 | 1 | OUI | OUI | aucun |
| K=10 | 320 | 1 | OUI | OUI | aucun |

## Interpretation
L'insertion de paires OFF etiquetees (jamais a la place des zeros reels) ne modifie NI la classe rigide r_n (deja etabli, E102) NI la magnitude a_n (nouveau, ce script) d'aucune transition prealablement existante -- elle ne fait qu'AJOUTER des transitions supplementaires au bout de la meme suite fixe des premiers, jamais en modifier, sauter ou dupliquer aucune. C'est la meme raison structurelle deja identifiee pour le rang seul (`expectedMinimumPrime_succ_of_passage`/`expectedMinimumPrime_injective`), etendue ici sans hypothese nouvelle au couple (a_n, r_n) complet.

## Portee et limite (aucune contradiction, ceci ne pretend rien de plus)
Cette couche reste une fonction du RANG SEUL (suite fixe des premiers) : aucun beta n'y entre, sur la sequence des zeros comme sur les premiers bruts (E103). C'est le statut de R1 (MORTE, aveugle a beta). Le seul canal ou beta entre reellement demeure l'amplitude du terme explicite (R5, `zeroTerm_norm`, E101).

STATUS = VERIFICATION -- invariance de prefixe du couple (a_n, r_n) confirmee sous insertion OFF sur la sequence des 300 zeros ON reels + K paires synthetiques (K=1,3,10) : TOUTES CONFORMES ; aucune contradiction, RH_FOUND=FALSE
