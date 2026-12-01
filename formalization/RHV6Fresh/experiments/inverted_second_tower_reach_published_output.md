# E092 -- contacts inverses de la seconde Tour : identite numerique, containment, et impossibilite
# de 'atteindre' p_min(z*) avec le critere inverse, sur 300 zeros publies

Trois betas synthetiques testes pour z (aucun zero OFF reel connu ; T reel publie, beta synthetique) :

## beta(z) = 0.4 (beta(z*) = 0.6)
- (i)   identite numerique des contacts inverses = contacts propres echanges : 300/300
- (ii)  containment inverse (lastray_second < p_min(z*) <= entry_second) : 300/300
- (iii) 'atteint' au sens inverse (p_min(z*) <= lastray_second) : 0/300  <-- doit etre 0
- controle : 'atteint' au sens propre/upright (p_min(z*) <= lastray_first) : 300/300  <-- doit etre 300
- controle : progression p_min(z) < p_min(z*) (sens de progression, independant de l'orientation) : 300/300

### exemple chiffre (beta(z)=0.4, n=1, 100, 300)
| n | T | k | entry_first (C_k, bas) | lastray_first (C_k+1, haut) | entry_second=lastray_first | lastray_second=entry_first | p_min(z*) |
|---|---|---|---|---|---|---|---|
| 1 | 14.1347 | 6 | 4.227846 | 5.280143 | 5.280143 | 4.227846 | 5 |
| 100 | 236.5242 | 475 | 553.209489 | 560.606415 | 560.606415 | 553.209489 | 557 |
| 300 | 541.8474 | 1310 | 1994.568764 | 2006.166720 | 2006.166720 | 1994.568764 | 1997 |

## beta(z) = 0.6 (beta(z*) = 0.4)
- (i)   identite numerique des contacts inverses = contacts propres echanges : 300/300
- (ii)  containment inverse (lastray_second < p_min(z*) <= entry_second) : 300/300
- (iii) 'atteint' au sens inverse (p_min(z*) <= lastray_second) : 0/300  <-- doit etre 0
- controle : 'atteint' au sens propre/upright (p_min(z*) <= lastray_first) : 300/300  <-- doit etre 300
- controle : progression p_min(z) < p_min(z*) (sens de progression, independant de l'orientation) : 300/300

## beta(z) = 0.8 (beta(z*) = 0.19999999999999996)
- (i)   identite numerique des contacts inverses = contacts propres echanges : 300/300
- (ii)  containment inverse (lastray_second < p_min(z*) <= entry_second) : 300/300
- (iii) 'atteint' au sens inverse (p_min(z*) <= lastray_second) : 0/300  <-- doit etre 0
- controle : 'atteint' au sens propre/upright (p_min(z*) <= lastray_first) : 300/300  <-- doit etre 300
- controle : progression p_min(z) < p_min(z*) (sens de progression, independant de l'orientation) : 300/300

## Constat
- (i) et (ii) donnent 300/300 sur les trois betas testes : ce sont des theoremes deja compiles (`invertedPivotPair_entryContact`, `invertedPivotPair_lastRayContact`, deux `rfl` ; `invertedPivotPair_cell_contains`), leur verification numerique ne peut pas echouer sans bug d'implementation Python -- ce n'est pas une decouverte, c'est l'illustration chiffree d'une identite.
- (iii) donne 0/300 sur les trois betas testes, CONFIRMANT LITTERALEMENT l'enonce de l'auteur (« p_min ne peut etre atteint si on renverse les contacts ») avec des chiffres precis : le critere 'atteint' de la seconde orientation (p <= dernier rayon = rayon du bas) ne peut JAMAIS voir p_min(z*), puisque ce rayon du bas EST le contact d'entree propre, toujours strictement sous le pivot par construction (`entry_lt_pivot`, meme theoreme que le containment). Le controle confirme la Tour propre correspondante ATTEINT p_min(z*) 300/300 sur le meme critere applique dans le bon sens -- la difference est donc entierement imputable au CHOIX DU CRITERE (quel rayon compte comme 'dernier'), jamais a une contradiction entre deux enonces sur les memes nombres.
- CE QUE CECI NE MONTRE PAS : aucune contradiction avec le sens de progression (`expectedMinimumPrime_succ_of_passage`, `p_min(z) < p_min(z*)`, confirme 300/300 ci-dessus, sur les trois betas) -- la progression porte sur la SEQUENCE des zeros (p_min croit avec le rang), l'inversion des contacts porte sur l'ORDRE DE LECTURE d'un seul anneau d'UN SEUL zero. Aucun theoreme ne relie ces deux notions ; en deduire une contradiction serait fabriquer un resultat.

STATUS = VERIFICATION -- (i)/(ii) theoremes illustres 300/300 ; (iii) fait definitionnel confirme 0/300, sans contradiction avec le sens de progression
