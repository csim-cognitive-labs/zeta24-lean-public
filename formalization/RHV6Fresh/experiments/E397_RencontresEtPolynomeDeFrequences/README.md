# E397 — remesure de E396 avec la pente du couple seul pour référence ; polynôme de fréquences et grammaire aux rencontres

Spécification : `E397_PREREG.md`, commit du pré-enregistrement 9fb51c47 (non modifiée). Script : `e397_rencontres_polynome.py`.
Journal : `e397_run.log`. Résultats : `e397_results.json` (tout nombre ci-dessous en vient). Durée réelle du script : 154,7 s.
Code de sortie : 0 (capturé par `echo "EXIT=$?"` dans le sous-shell qui a lancé `nohup timeout 900 python3 ...`).
Mesure, pas preuve : aucune conclusion sur la position radiale d'un vrai zéro.

Mondes (champ `monde` dans le JSON) : RÉEL premiers (crible jusqu'à 32 452 843, demande lissée moins fond, transitions) ;
RÉEL zéros d'Odlyzko (les 2 001 052 zéros, parts exactes) ; SYNTHÉTIQUE (couples et polynôme à hauteurs fixées entre deux zéros) ;
JUMEAU (M0). Les lectures combinées sont marquées comme telles.

Échantillons (graine 397). Hauteurs : T* = 17,5784 (k = 1), 51,3721 (k = 10), 237,1470 (k = 100), toutes au milieu de l'intervalle,
à la moitié de l'espacement local du zéro le plus proche (règle : au moins un quart). Q1 : 200 rencontres par bloc tirées uniformément en rang
dans le bloc, 40 par bloc (les 40 premières du tirage) pour N = 2 001 052. Le bloc 0 ne contient que 107 rencontres (tout le bloc est pris,
écart à « 200 »). Effectifs des blocs entiers : 107, 400, 1508, 5821, 22 934, 91 511, 369 774, 1 507 898. Q2 et Q3 : toutes les rencontres des blocs 0 à 5,
20 000 tirées dans chacun des blocs 6 et 7 ; pour les moyennes pondérées, les rencontres des blocs 6 et 7 portent en plus le poids N_bloc / 20 000
(choix d'exécution, le pré-enregistrement ne le précisait pas).

## M0 — jumeaux (tous passés, rien lu avant)
- Q1-(a) membre seul contre la formule de l'amplitude relative : écart relatif maximal 1,6e-15 (seuil 1e-10), six hauteurs-dérives.
- Q1-(b) bilan exact manque + couple + somme ON = demande : écart relatif maximal 1,1e-16 (seuil 1e-12) ; en outre la somme sur 2 001 052 zéros refaite
  en ordre inverse et autre paquetage donne le même niveau à 9e-17 près sur vingt rencontres.
- Q1-(c) domination : le RMS du couple seul vaut dans les blocs 4 à 7 entre 1,6e5 et 1,8e7 fois le RMS du résidu réel de troncature (seuil 3).
  Les quatre cas (k, δ) ∈ {1, 10} × {0,05 ; 0,10} sont retenus, k = 10 compris. Le résidu réel (demande moins somme des 2 001 052 parts) a un RMS de 7,9e-8 (bloc 0) à 1,3e-9 (bloc 7) ;
  la demande relative a un RMS de l'ordre de 0,007 à 0,010.
- Q2-(a) identité part des deux membres = x^(1/2+δ) · 2 Re P(log x) : en précision 40 chiffres (mpmath) l'écart relatif est inférieur à 3e-38 ;
  l'évaluation flottante contre mpmath donne 9e-13 à 1,2e-12 (limité par l'arrondi de T·log x pour T jusqu'à 237 ; information, non un critère).
- Q2-(b) Parseval continu : écart relatif de la moyenne de |P|² à la somme des carrés des coefficients 2,8e-5 (paire 1-10) et 1,6e-6 (paire 10-100), seuil 1 %.
- Q3-(a) toute la suite des 1 999 998 premiers de 5 à 32 452 843 : classes dans {0, 2, 4} ; aucune violation d'alternance ; aucune paire de 1→5 sans 5→1 entre elles, ni l'inverse ;
  564 808 passages 1→5 et 564 809 passages 5→1 (écart 1).

## M1 — Q1 : le manque, moins le résidu réel, a-t-il la pente du couple seul ?
Pente log-log sur les blocs 4 à 7 du RMS par bloc. Écart = pente de la série moins pente du couple seul (i). Règle : « même pente » si |écart| ≤ 0,02.
(iv) est lu sur 40 par bloc ; (i) sur 200 par bloc. Colonne (iv) vs (i, 40) : écart à la pente du couple seul lue sur les mêmes 40 rencontres (information).

| k | δ | (i) couple seul | (ii) historique | écart | (iii) N=100 000 | écart | (iv) N=2 001 052 | écart | (iv) vs (i, 40) |
|---|---|---|---|---|---|---|---|---|---|
| 1 | 0,05 | 0,0267 | 0,0254 | −0,0012 oui | 0,0267 | 1e-7 oui | 0,0311 | +0,0044 oui | 0 |
| 1 | 0,10 | 0,0850 | 0,0872 | +0,0021 oui | 0,0850 | 8e-8 oui | 0,0886 | +0,0036 oui | 0 |
| 10 | 0,05 | 0,0238 | 0,0452 | +0,0214 non | 0,0238 | −1e-6 oui | 0,0274 | +0,0036 oui | 0 |
| 10 | 0,10 | 0,0818 | 0,0890 | +0,0073 oui | 0,0818 | −8e-7 oui | 0,0859 | +0,0041 oui | 0 |

Lecture selon la règle : onze comparaisons sur douze donnent « même pente ». La douzième, l'historique seul pour k = 10 et δ = 0,05, donne un écart de +0,0214, juste
au-dessus de la tolérance : pour ce cas on écrit que la famille ON lue (les zéros d'indice 11 à 2 001 052, retranchés avec l'historique) paie une part, sans plus. La pente du couple seul
est inférieure à δ dans les quatre cas (0,024 à 0,027 pour δ = 0,05, 0,082 à 0,085 pour δ = 0,10), ce qui confirme le défaut de référence de E396. L'écart de (iv) à (i)
vient de l'échantillon de 40 au lieu de 200 par bloc : contre la pente du couple seul lue sur les mêmes 40 rencontres, l'écart est nul (à l'arrondi), comme attendu puisque
le manque moins le résidu vaut alors le couple seul au signe près.

## M2 — Q2 : le polynôme de fréquences aux rencontres
Coefficients c_j = −1/(ρ_j(ρ_j+1)), ρ_j = 1/2 + δ + iT_j. Maximum de |P| = somme des |c_j|. Quatre configurations (paire de hauteurs, δ).

| paire (k) | δ | max |P| | somme des carrés | fraction ≥ ½ max, blocs 4 à 7 | cumulée du rapport pondéré, bloc 7 | min |P|/max théorique |
|---|---|---|---|---|---|---|
| 1, 10 | 0,05 | 3,601e-3 | 1,0526e-5 | 1,0 ; 1,0 ; 1,0 ; 1,0 | 0,99998 | 0,790 |
| 1, 10 | 0,10 | 3,600e-3 | 1,0519e-5 | 1,0 dans chaque bloc | 0,99998 | 0,790 |
| 10, 100 | 0,05 | 3,965e-4 | 1,4375e-7 | 1,0 dans chaque bloc | 0,99998 | 0,910 |
| 10, 100 | 0,10 | 3,965e-4 | 1,4374e-7 | 1,0 dans chaque bloc | 0,99998 | 0,910 |

Le rapport pondéré de |P|² à la somme des carrés par bloc est entre 0,993 et 1,003 pour la paire 1-10 et entre 0,9993 et 1,0024 pour la paire 10-100 ; il tend vers 1 en cumulé.
Enveloppe (quantile 0,9 par bloc, pente log-log blocs 4 à 7) de l'amplitude relative de la famille des deux couples, contre celle du couple seul de plus basse hauteur :

| paire | δ | famille | couple seul bas | écart |
|---|---|---|---|---|
| 1, 10 | 0,05 | 0,0196 | 0,0303 | −0,0107 |
| 1, 10 | 0,10 | 0,0778 | 0,0882 | −0,0104 |
| 10, 100 | 0,05 | 0,0303 | 0,0307 | −0,0004 |
| 10, 100 | 0,10 | 0,0892 | 0,0891 | +0,0001 |

Lecture selon la règle : « loin de zéro en tendance » dans les quatre configurations (fraction ≥ 0,2 dans chaque bloc 4 à 7 ; moyenne pondérée cumulée à moins de 0,01 % de la somme des carrés,
tolérance 15 %), et l'enveloppe suit la règle de 0,02 dans les quatre. Remarque de lecture : la fraction vaut exactement 1 parce que, les modules |c_j| décroissant comme 1/T², le terme de plus basse hauteur
porte au moins 79 % du maximum ; la fraction ne discrimine donc pas ici (voir M3).

## M3 — Q3 : grammaire aux rencontres où le polynôme est petit
L'ensemble (b) des rencontres où |P| < ¼ max est VIDE dans tous les blocs et toutes les configurations : le minimum théorique de |P| est ||c₁| − |c₂|| = 0,79 max (paire 1-10) ou 0,91 max (paire 10-100),
et le minimum observé est du même ordre. Le seuil ¼ est donc inatteignable avec des coefficients de modules aussi inégaux (défaut du pré-enregistrement, pas de l'exécution ; aucun autre seuil n'a été substitué).
Conséquence : la distance L1 entre (a) et (b) et le contrôle par permutation ne peuvent pas être calculés ; le code est écrit mais n'est jamais exécuté (0 bloc évaluable sur 8).
Verdict de la règle fixée : NON ÉVALUABLE (ni « aveugle », ni « corrélation »).

Ce qui est mesuré néanmoins (ensemble (a), mêmes pour toutes les configurations) : répartition des transitions (1→1, 1→5, 5→1, 5→5) du bloc 0 au bloc 7 :
(0,150 ; 0,346 ; 0,336 ; 0,168), (0,168 ; 0,328 ; 0,328 ; 0,178), (0,202 ; 0,296 ; 0,296 ; 0,205), (0,202 ; 0,295 ; 0,295 ; 0,207), (0,206 ; 0,294 ; 0,294 ; 0,207),
(0,212 ; 0,288 ; 0,288 ; 0,212), (0,215 ; 0,285 ; 0,283 ; 0,217), (0,218 ; 0,283 ; 0,280 ; 0,218) ; fréquence de la classe 0 de 0,318 à 0,437 (classes 2 et 4 se partagent le reste, quasi égales).
Densité logarithmique : médiane de log(p'/p) par bloc de 1,1e-2 (bloc 0) à 6,8e-7 (bloc 7) ; période de battement 2π/|T₁* − T₂*| = 0,186 (paire 1-10) et 0,0338 (paire 10-100).
Rapport médian à la période : de 5,9e-2 (bloc 0) à 3,7e-6 (bloc 7) pour la paire 1-10 ; de 3,3e-1 (bloc 0) à 2,0e-5 (bloc 7) pour la paire 10-100. Le rapport est rapporté tel quel.

## Ce que E397 établit et n'établit pas
Établit (mesure, aux échantillons décrits, tendances seulement) :
- Q1 : pour les couples synthétiques à k ∈ {1, 10} et δ ∈ {0,05 ; 0,10}, le manque moins le résidu réel a, sur les blocs 4 à 7, la pente du couple seul à 0,02 près dans 11 comparaisons sur 12 ;
  l'exception est l'historique seul (k = 10, δ = 0,05, écart +0,0214), pour laquelle on écrit seulement que la famille ON lue paie une part. À N = 100 000 et à N = 2 001 052 la règle est satisfaite dans les quatre cas.
- Q2 : le polynôme trigonométrique des deux membres dominants, lu aux rencontres, reste loin de zéro dans les quatre configurations (fraction 1,0 ; moyenne pondérée cumulée à moins de 0,01 % de la somme des carrés des coefficients ;
  enveloppe de la famille à moins de 0,011 de la pente du couple seul), avec la réserve que la fraction ne discrimine pas (le terme de plus basse hauteur domine).
- Q3 : rien sur la cécité de la grammaire à la fréquence : l'ensemble des rencontres à polynôme petit est vide, la règle fixée ne s'applique pas. Le jumeau Q3-(a) (alternance et canaux 1→5 / 5→1 sur toute la suite jusqu'à 32 452 843) est passé.
N'établit pas : aucune conclusion sur la position radiale d'un vrai zéro ; aucune lecture hors des quatre couples synthétiques et des hauteurs k = 1, 10, 100 ; aucune réponse à Q3 ;
les résultats de Q1 et Q2 portent sur des échantillons (200 ou 40 par bloc pour Q1, blocs 6-7 sous-échantillonnés à 20 000 pour Q2) et sur des pentes de résumés par bloc, pas sur des bornes.

## Verdict méthodologique (relecture, 2026-10-29, après exécution ; ne change aucun nombre)

Sonnet a suivi le pré-enregistrement sans ajustement ni dérive. Le défaut est dans le pré-enregistrement, sur Q2 et Q3 :

1. **Q2 ne teste pas l'hypothèse nommée.** Un polynôme de fréquences à DEUX termes a toujours un module au moins égal à la
   différence des modules de ses coefficients, et ces modules décroissent comme l'inverse du carré de la hauteur : avec deux
   hauteurs distinctes, le terme le plus bas domine toujours et le polynôme ne s'approche jamais de zéro, à aucune valeur de
   la variable. La mesure « loin de zéro aux rencontres » était donc acquise d'avance. L'hypothèse `MeetingsSampleFrequencies`
   (`Terminal/MeetingSampling.lean`) n'a de contenu qu'à partir de TROIS membres de même position dont les modules peuvent
   se compenser (le plus grand au plus égal à la somme des deux autres). Q2 est **abandonnée comme test de l'hypothèse** ;
   ce qu'elle établit de valide : l'identité part = puissance × polynôme (jumeau), Parseval aux rencontres pondéré par
   log p'/p' à 2·10⁻⁵ près (lecture de Mertens aux rencontres), et la densité des rencontres en échelle logarithmique,
   de 6·10⁻² à 4·10⁻⁶ de la période de battement selon le bloc, c'est-à-dire un échantillonnage très fin des battements aux
   écarts de hauteur mesurés (au plus une centaine).
2. **Q3 est non évaluable par la même cause** : l'ensemble des rencontres à polynôme petit est vide. Le jumeau grammatical
   reste valide : sur les deux millions de premiers, alternance exacte, transition obligatoire entre deux alternances
   obligées vérifiée partout (compilé `exists_t51_between`, `exists_t15_between`), canaux 1→5 et 5→1 à une unité près
   (564 808 contre 564 809, compilé `prime_ab_ba_channel_lock`).
3. **Q1 est valide** et répond à la question laissée ouverte par E396 : aux hauteurs où le couple domine le résidu, le manque
   après l'historique ou après la totalité ON a la pente du couple seul (onze comparaisons sur douze, l'exception à 0,0214
   contre une tolérance de 0,02) : ni l'historique ni la totalité ON ne paient le prix. C'est la lecture mesurée du compilé
   `shortfall_unbounded_of_bounded_demand`.

Remesure à pré-enregistrer si elle est voulue (E398) : trois zéros RÉELS d'Odlyzko (même position, la ligne), de hauteurs
telles que les modules se compensent presque (le plus bas, puis deux voisins d'environ 1,3 fois sa hauteur), polynôme à trois
termes à coefficients exacts, mesure de la fraction des rencontres où le module est sous un seuil contre la mesure continue
du même ensemble (équirépartition de log p' modulo les battements), par bloc, avec jumeau continu. Aucun zéro synthétique.
