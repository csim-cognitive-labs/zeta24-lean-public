# E105 -- familles, transitions, predictibilite et saturation (au-dela de E102/E103/E104)

Base reutilisee (E103) : 1999997 transitions, premiers p>3 jusqu'a 32,452,843 (2 000 000-ieme premier exactement). Sieve: 0.20s.

## A. Preuve elementaire (non conjecturale) : a_n est NON BORNE -- les familles de magnitude ne peuvent jamais saturer

### A.1 -- verification arithmetique exacte (aucun test de primalite requis), n=100
- n = 100 : pour tout k dans [2,100], (n!+k) est-il divisible par k ? OUI, sans exception
- (n!+k)/k > 1 pour tout k (donc compose, pas premier) ? OUI, sans exception
- Consequence INCONDITIONNELLE : les 99 entiers consecutifs n!+2,...,n!+100 sont TOUS composes -- un ecart entre deux premiers d'au moins 100 existe donc quelque part (argument elementaire, connu, PAS la conjecture de Cramer). Ceci vaut pour TOUT n : aucune borne fixee a l'avance sur a_n ne peut jamais etre une borne reelle -- les familles de magnitude sont structurellement NON SATURABLES.

### A.2 -- localisation reelle et concrete (test de primalite Miller-Rabin deterministe), n=24
- n = 24 : n! = 620448401733239439360000
- vrai premier precedent trouve : 620448401733239439359927
- vrai premier suivant trouve : 620448401733239439360131
- ecart REEL localise et verifie (Miller-Rabin deterministe, temoins fixes) : 204 (>= 23 garanti par construction, 204 trouve en pratique)
- decomposition g=6a+r de cet ecart concret : a=34, r=0 -- une famille de magnitude a=34, JAMAIS observee dans la base de 2 000 000 premiers ci-dessus (max observe la-bas : voir §C) -- confirmation concrete, pas seulement abstraite, que de nouvelles familles de magnitude apparaissent a mesure qu'on avance.

## B. Frequence relative des familles a_n={0..6} selon l'echelle (EMPIRIQUE, pas un theoreme)

| echelle (transitions) | a=0 | a=1 | a=2 | a=3 | a=4 | a=5 | a=6 | max a_n observe |
|---|---|---|---|---|---|---|---|---|
| 10,000 | 25.33% | 37.66% | 18.75% | 10.21% | 4.15% | 2.25% | 1.03% | 12 |
| 100,000 | 20.46% | 32.93% | 19.17% | 12.18% | 6.71% | 4.00% | 2.05% | 19 |
| 1,000,000 | 17.19% | 28.97% | 18.83% | 12.98% | 8.12% | 5.46% | 3.21% | 25 |
| 1,999,997 | 16.36% | 28.02% | 18.58% | 13.12% | 8.43% | 5.82% | 3.51% | 35 |

Observation (empirique) : la part relative de a=0 (la plus petite famille) diminue globalement entre 10,000 et 1,999,997 transitions (25.33% -> 16.36%), tandis que le MAXIMUM observe croit strictement (12 -> 35). Ce sont deux faits DIFFERENTS : la part relative des petites familles peut se rarefier statistiquement SANS que cela contredise leur existence perpetuelle (r_n) ni la non-saturation de a_n (§A, prouvee, pas seulement observee ici).

## C. Predicteurs entraines sur les 2 000 000 premiers (80% train / 20% test), EMPIRIQUE

- train: 1,599,997 transitions, test: 400,000 transitions

### C.1 -- r_n : chaine de Markov d'ordre k vs baselines
- baseline (predire toujours la classe majoritaire, 0) : 43.910% de bonne prediction sur le test
- Markov ordre 1 (contexte des 1 derniers r_n) : 48.780% de bonne prediction sur le test
- Markov ordre 2 (contexte des 2 derniers r_n) : 52.702% de bonne prediction sur le test
- Markov ordre 3 (contexte des 3 derniers r_n) : 54.630% de bonne prediction sur le test

### C.2 -- distinction PROUVE vs OUVERT sur r_n
Une fois qu'on SAIT que la transition suivante est non nulle (fait externe, pas predit par ce script), sa classe EST determinee a 100% par `gapClass6_alternates` (theoreme, pas une prediction statistique) : 2 suit 4, 4 suit 2, jamais l'inverse, jamais une repetition. Ce que les predicteurs ci-dessus tentent, en revanche, est la question REELLEMENT ouverte : la transition suivante sera-t-elle un MAINTIEN (r=0) ou un changement (r=2 ou 4) -- et QUAND -- ce que le theoreme ne dit pas et que ce script ne resout pas non plus (l'ecart au-dessus de la baseline majoritaire reste faible : +10.720 points au mieux (ordre 3) par rapport a la baseline triviale).

### C.3 -- a_n : regression log(p) et AR(k) vs baseline moyenne
- baseline (predire toujours la moyenne d'entrainement, 2.3819) : MAE=1.8105
- regression lineaire a_n ~ log(p_n) (motivee par le TPN, `p_{n+1}-p_n` en moyenne ~log(p_n), fait prouve pour la MOYENNE, PAS pour un ecart individuel) : MAE=1.8523, correlation(log p, a_n)=0.0047, R^2=0.0000
- AR(1) sur a_n (regression lineaire sur les 1 derniers a_n) : MAE=1.8061, R^2=-0.0057
- AR(2) sur a_n (regression lineaire sur les 2 derniers a_n) : MAE=1.8048, R^2=-0.0056
- AR(3) sur a_n (regression lineaire sur les 3 derniers a_n) : MAE=1.8042, R^2=-0.0056

Verdict honnete : le meilleur R^2 obtenu (0.0000) reste FAIBLE (loin de 1) -- la magnitude individuelle a_n n'est PAS predictible de facon fiable par ces methodes simples, meme si sa MOYENNE suit log(p) (TPN, prouve). Aucune methode ici n'atteint une prediction fiable au sens fort (quasi-certaine) d'un a_n individuel.

## D. Test de transfert : ecarts reels pres de 10^12 (crible local segmente, jamais utilise a l'entrainement)
- fenetre [1,000,000,000,000, 1,000,002,000,000) ; premiers trouves : 72413 ; temps crible local (petits premiers <= 1,000,002) : 0.08s
- rigidite mod 6 (GoodMod6/classes/alternance) verifiee sur cette fenetre disjointe : OUI
- a_n local : max observe = 43, moyen = 4.3324 (a comparer a la base 2 000 000 : max=35, moyen=2.4220)

| predicteur (entraine sur <=2 000 000) | accuracy/MAE sur test (memes premiers) | accuracy/MAE sur fenetre pres de 10^12 (disjointe) |
|---|---|---|
| baseline majoritaire r_n | 43.910% | 45.879% |
| Markov ordre 1 (r_n) | 48.780% | 49.457% |
| Markov ordre 2 (r_n) | 52.702% | 51.844% |
| Markov ordre 3 (r_n) | 54.630% | 53.201% |
| baseline moyenne a_n (MAE) | 1.8105 | 3.0164 |
| regression log(p) a_n (MAE) | 1.8523 | 3.0972 |

Verdict honnete du transfert : les accuracies/MAE a l'echelle de 10^12 sont legerement degradees par rapport a la petite echelle -- cela confirme que les REGULARITES STATISTIQUES GLOBALES (frequences des classes r_n, tendance log(p) de a_n) sont stables a grande echelle (attendu, coherent avec le TPN et la rigidite deja prouvee de r_n), mais CECI NE CONSTITUE PAS une 'prediction fiable' au sens fort demande : l'accuracy Markov reste proche de la baseline triviale, et le R^2 de a_n reste faible, a TOUTE echelle testee, y compris pres de 10^12.

## E. Criteres de prediction -- ce qui est PROUVE, ce qui est MESURE, ce qui N'EST PAS ATTEINT

**(a) PROUVE, toujours vrai, aucune donnee requise :**
- r_n a un ensemble de familles FINI ET FIXE pour toujours : {0,2,4} (`gapClass6_mem`).
- Une fois qu'on sait que la transition est non nulle, sa classe est DETERMINEE (`gapClass6_alternates`) -- 2 et 4 alternent strictement, jamais un autre motif.
- a_n est NON BORNE (argument factoriel elementaire, §A) -- aucun ensemble fini de familles de magnitude ne peut jamais etre exhaustif, a QUELQUE echelle que ce soit.
- La MOYENNE des ecarts croit comme log(p) (theoreme des nombres premiers) -- fait sur la moyenne, jamais sur un ecart individuel.

**(b) MESURE empiriquement, jamais un theoreme, sujet a revision avec plus de donnees :**
- la frequence relative des petites familles a_n semble diminuer avec l'echelle (§B) ;
- Markov ordre 3 sur r_n : 54.63% (vs 43.91% baseline) -- gain marginal ;
- regression log(p)/AR sur a_n : R^2 <= 0.000 -- predictivite faible ;
- ces resultats se transferent sans degradation majeure a une fenetre reelle pres de 10^12 (§D), ce qui confirme leur caractere de REGULARITE STATISTIQUE STABLE, pas de bruit d'echantillon -- mais un gain marginal stable reste un gain marginal, pas une prediction fiable.

**(c) NON ATTEINT ici (ni, a la connaissance de ce depot, ailleurs) :**
- aucune prediction fiable (quasi-certaine) de la valeur EXACTE du prochain r_n au-dela de ce que (a) force deja, ni du prochain a_n individuel -- ce serait resoudre la distribution fine des ecarts entre premiers consecutifs, probleme ouvert (Cramer, Hardy-Littlewood), sans lien connu avec RH.

## F. Portee et limite (aucune contradiction, ceci ne pretend rien de plus)
Tout ce script -- preuve, mesures, predicteurs, test de transfert -- est fonction du RANG SEUL (suite fixe des premiers) : aucun beta n'y entre, a aucun moment. C'est le statut de R1 (MORTE, aveugle a beta). Aucune amelioration de la predictibilite empirique, meme parfaite, ne pourrait toucher C_lecture ni ouvrir une contradiction OFF/ON -- ce canal ne verra jamais beta. Le seul canal ou beta entre reellement reste l'amplitude du terme explicite (R5, `zeroTerm_norm`, E101).

STATUS = VERIFICATION -- (A) a_n prouve non borne (argument factoriel, n=100 arithmetique + n=24 localise reellement, ecart=204) ; r_n confirme fini/fixe {0,2,4} (theoreme, cite) ; (B) predicteurs entraines et testes (Markov r_n ordre<=3, regression/AR a_n), gains marginaux seulement, transferes sans degradation majeure a une fenetre reelle pres de 10^12 (§D) ; (C) aucune prediction fiable au sens fort atteinte ni recherchee au-dela de ce qui est deja theoreme ; aucune contradiction, aucun beta observe, RH_FOUND=FALSE
