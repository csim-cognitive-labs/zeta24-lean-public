# E131 — audit Conjugation x MetaPattern

## 1-5. Les quatre transitions mod 6 et leur inverse
- AA (classe 0) : inverse = AA (classe 0) ; inverse dans le langage : oui (memes quatre etats, aucune cinquieme valeur).
- AB (classe 2) : inverse = BA (classe 4) ; inverse dans le langage : oui (memes quatre etats, aucune cinquieme valeur).
- BA (classe 4) : inverse = AB (classe 2) ; inverse dans le langage : oui (memes quatre etats, aucune cinquieme valeur).
- BB (classe 0) : inverse = BB (classe 0) ; inverse dans le langage : oui (memes quatre etats, aucune cinquieme valeur).
- Alternance 2/4 sur 100150 triples premiers non nuls tires : violations directes 0, violations a l'envers 0 (le langage est ferme par renversement).

## 6-7. Passage OFF superieur (off_event_increment_without_height) : (EV, Occ e, Occ l=pmin e, etat, classe)
- Le mot du passage au rang n est fonction de n seul : aucune de ses composantes ne lit beta ni T (lecture de Grammar/ExpectedMinimum.lean, Mod6Rigidity.lean). Le mot OFF au rang n est donc IDENTIQUE au mot du passage vertical au meme rang.

## 8-10. Conjugaison du passage OFF : trois lectures de la branche basse, 216809 rangs testes
- S1 renversee : echecs {'EV': 216809, 'Occ=pmin': 216809, 'ordre Occ': 216809}
- S2 copie |T| : echecs aucun (mot legal)
- S3 index plein-plan : echecs aucun (mot legal)
- Classe inversee (6-c) egale a la classe directe au meme rang : 0/124704 passages non nuls (jamais : 2<->4 se permutent).

## Lecture
- V (rho -> rho-bar) ne peut PAS etre un anti-automorphisme du mot : lire la branche basse a l'envers viole EV+1 (index -1) et l'ordre strict Occ(a)<Occ(b) au rang impose (S1 : echec sur tous les rangs). Le langage 2/4 + mod 6 est pourtant ferme par renversement (classes 2<->4, alternance conservee) : l'echec de S1 est d'ORDRE/EV, jamais de 2/4 ni de mod 6.
- V est un automorphisme (S2) si la branche basse est ordonnee par |T| : elle recopie exactement le mot (EV, Occ, pmin, etat, classe) ; aucun echec. Le renversement numerique de T (T -> -T) n'est pas l'ordre de la grammaire, dont l'index est le cardinal des zeros SUPERIEURS (nZeroSourceIndex) : la branche basse est hors domaine de TrueZero, donc rien n'y est exige ni contredit.
- S3 (un seul enumeration du plan complet, index frais) est localement legale mais decale l'index et l'occurrence de tous les zeros superieurs : incompatible avec les definitions compilees, et vaut a l'identique pour ON (chaque z a son z-bar) : rien de specifique a OFF.
- La grammaire ne lit ni beta ni T : le mot OFF au rang n est le mot vertical au rang n. Ce que l'OFF ajoute (H, meme hauteur) n'est pas dans le mot. Issue : possibilite 2 (branche basse hors du domaine de la grammaire) et/ou possibilite 1 (automorphisme trivial S2) ; PAS de possibilite 3 (aucune obstruction combinatoire).
