# E397 — les rencontres échantillonnent-elles le polynôme de fréquences ? Remesure de E396 avec la bonne référence, et grammaire des transitions aux rencontres (2026-10-29, rédigé AVANT exécution)

## Ce qui motive E397 (compilé et mesuré)
- `DominantExponent.lean` (commit aceb4aed) : une famille finie d'indices à membre STRICTEMENT dominant (strictement à droite
  de tous les autres et de un demi) a une amplitude relative non bornée aux rencontres ; sous demande bornée aux rencontres,
  elle laisse hors d'elle un zéro strictement à droite de un demi. La frontière nommée : le cas d'ÉGALITÉ, plusieurs membres
  à la même position radiale maximale et à des fréquences distinctes. Leur somme vaut la puissance dominante multipliée par
  un polynôme trigonométrique à fréquences distinctes (`trigPoly`, `FiniteRadialRigidity.lean`), lu aux seules rencontres.
  Le compilé `trig_poly_not_tendsto_zero` dit qu'un tel polynôme ne tend pas vers zéro quand la variable continue tend vers
  l'infini ; ce qui manque est la même chose LE LONG DES RENCONTRES (variable = logarithme du premier suivant).
- Grammaire compilée des écarts : classes 0, 2, 4 (`gapClass6_mem`), alternance forcée (`gapClass6_alternates`), transition
  obligatoire entre deux alternances obligées (`exists_t51_between`, `exists_t15_between` : entre deux passages 1→5 d'un mot
  valide il y a un passage 5→1, et inversement ; le mot des premiers est valide, `event_word_valid`), avance exacte de deux
  changements (`alternating_two_step_gap`). Ces faits sont des fonctions du rang seul, aveugles à la position radiale (maître
  §7). Bertrand (Mathlib) : rapport de deux premiers consécutifs au plus deux. Mertens aux premiers, compilé
  (`logGapResidual_cumulative_bounded`) : le résidu cumulé des écarts logarithmiques moins log p / p est borné.
- E396 (commit 0e723d91, verdict dans son README) : abandonnée comme mesure, référence fausse (δ au lieu de la pente du
  couple seul) et couples hauts sous le résidu de troncature.

## Trois questions fixées (pas une de plus)
Q1 (remesure E396, bonne référence). Pour un couple synthétique hors ligne à hauteur T* et dérive δ, le manque après
l'historique ON (zéros d'Odlyzko de hauteur < T*) et après la totalité ON disponible croît-il, en tendance par bloc, avec la
MÊME pente que le couple seul, une fois le résidu réel de troncature retranché par son jumeau ? Réponse attendue si le
compilé `shortfall_unbounded_of_bounded_demand` est juste : oui, pour les hauteurs où le couple domine le résidu.
Q2 (le cas d'égalité, le long des rencontres). Pour deux couples synthétiques de MÊME dérive δ à deux hauteurs distinctes
T₁*, T₂*, le polynôme trigonométrique des deux membres dominants (coefficients et fréquences exacts, formule du terme
conjoint), lu aux rencontres u = log p', reste-t-il loin de zéro en tendance : fraction des rencontres par bloc où son
module dépasse la moitié de son maximum, et moyenne pondérée par log p'/p' de son module carré, comparée à la somme des
carrés des coefficients (version aux rencontres de `trig_poly_mean_square`) ? Et l'amplitude relative de la famille des deux
couples a-t-elle, en enveloppe par bloc, la pente du couple seul ? Réponse attendue : oui pour les trois lectures, avec la
moyenne pondérée qui tend vers la somme des carrés.
Q3 (grammaire aux rencontres). Les rencontres où le polynôme de Q2 est petit (module < un quart du maximum) ont-elles la
même répartition de transitions (1→1, 1→5, 5→1, 5→5) et de classes (0, 2, 4) que l'ensemble des rencontres du bloc ?
Réponse attendue si la grammaire est aveugle à la fréquence : oui, écart de répartition inférieur à ce que donne un tirage
au sort de même effectif (contrôle par permutation, cent tirages, graine 397). Et la densité des rencontres en échelle
logarithmique (médiane de log(p'/p) par bloc) est-elle petite devant la période de battement 2π/|T₁* − T₂*| ?

## Ce que l'expérience n'a PAS le droit de faire (abandon immédiat sinon)
- Aucun ajustement de part, aucune régression sur les parts, aucune phase ou amplitude libre : chaque zéro contribue
  exactement −2·Re(x^ρ/(ρ(ρ+1))). La seule régression est la pente log-log sur des résumés par bloc.
- Hauteurs synthétiques strictement entre deux zéros consécutifs d'Odlyzko, à ≥ 1/4 de l'espacement local ; jamais la hauteur
  d'un zéro connu.
- Aucune conclusion sur la position radiale d'un vrai zéro ; aucune phrase « RH », « impossible », « prouvé ». Mesure, pas
  preuve. Les tendances comptent ; les arrondis et valeurs absolues ne comptent pas.
- Mondes séparés : RÉEL premiers seuls / RÉEL zéros d'Odlyzko / SYNTHÉTIQUE / JUMEAU, champ `monde` sur chaque mesure.
- Hauteurs de Q1 limitées à celles où le couple domine le résidu de troncature : k ∈ {1, 10} (le jumeau Q1-(c) le vérifie ;
  si k = 10 ne domine pas, il est écarté et on l'écrit).

## Données
- RÉEL premiers : crible jusqu'à 32 452 843 ; rencontres = premiers suivants ; huit blocs logarithmiques égaux entre log(200)
  et log(32 452 843). Échantillon : 200 rencontres par bloc tirées uniformément en rang À L'INTÉRIEUR DE CHAQUE BLOC (graine
  397), soit 1 600 ; pour N = 2 001 052 zéros, 40 par bloc, soit 320. Pour Q2 et Q3, TOUTES les rencontres des blocs 0 à 5
  (≈ 120 000) et 20 000 tirées par bloc pour 6 et 7 (le polynôme ne coûte que deux termes).
- RÉEL zéros : `../data/odlyzko_zeros6_2001052.txt` ; T* : `../data/odlyzko_zeros1_first5000.txt`.
- SYNTHÉTIQUE : Q1 : T* = (γ_k + γ_{k+1})/2, k ∈ {1, 10}, δ ∈ {0,05 ; 0,10}. Q2–Q3 : (T₁*, T₂*) = milieux des intervalles
  k = 1 et k = 10, puis k = 10 et k = 100 ; δ ∈ {0,05 ; 0,10}.
- Demande R(x) = somme lissée moins fond (code E395). Niveau relatif : |f(x)| / racine(x).
- Transition d'une rencontre p → p' : états p mod 6 et p' mod 6 (1 ou 5), donc 1→1, 1→5, 5→1, 5→5 ; classe = (p' − p) mod 6.

## Jumeaux déterministes (M0 ; rien n'est lu tant qu'ils ne passent pas)
Q1-(a) membre miroir seul contre la formule compilée `relativeAmplitude_eq` : écart relatif < 10⁻¹⁰ sur vingt rencontres.
Q1-(b) bilan exact : manque + couple + somme ON = demande, à 10⁻¹² de l'échelle.
Q1-(c) domination : pour chaque (k, δ), RMS par bloc du niveau relatif du couple seul ≥ 3 × RMS par bloc du résidu réel
(demande moins somme ON à N = 2 001 052) sur les blocs 4 à 7 ; sinon la hauteur k est écartée de Q1 (écrit, pas corrigé).
Q2-(a) identité : la part des deux membres dominants vaut exactement x^(1/2+δ) fois le polynôme trigonométrique évalué en
log x, à 10⁻¹² relatif, vingt rencontres.
Q2-(b) Parseval continu : moyenne de |P|² sur une grille fine de u (pas 10⁻⁴, longueur 200) contre la somme des carrés des
coefficients, à 1 % près (jumeau de `trig_poly_mean_square`).
Q3-(a) alternance : sur toute la suite des premiers > 3 jusqu'à 32 452 843, aucune violation de `gapClass6_alternates`
(deux classes non nulles consécutives différentes) et aucune paire de 1→5 sans 5→1 entre elles, ni l'inverse (jumeau exact de
`exists_t51_between`, `exists_t15_between`) ; le nombre de 1→5 et de 5→1 diffère d'au plus un (`prime_ab_ba_channel_lock`).

## Mesures (fixées d'avance)
- **M1 (Q1)** : pour (k, δ) retenus : pente log-log blocs 4–7 du RMS par bloc de (i) couple seul ; (ii) manque après
  l'historique (k zéros) moins résidu réel ; (iii) manque après N = 100 000 moins résidu réel ; (iv) manque après
  N = 2 001 052 moins résidu réel (40 par bloc). Rapportées avec l'écart (ii)−(i), (iii)−(i), (iv)−(i).
- **M2 (Q2)** : par bloc, fraction des rencontres où |P(log p')| ≥ ½ max|P| (max = somme des modules des coefficients) ;
  moyenne pondérée par log p'/p' de |P|² rapportée à Σ|c_j|², par bloc et cumulée ; pente log-log blocs 4–7 de
  l'enveloppe (quantile 0,9 par bloc) de l'amplitude relative de la famille des deux couples, comparée à la pente du couple
  seul (k = 1 ou 10, même δ).
- **M3 (Q3)** : par bloc, répartition des quatre transitions et des trois classes sur (a) toutes les rencontres, (b) les
  rencontres où |P| < ¼ max ; distance L1 entre (a) et (b) ; quantile 0,95 de la même distance sur cent sous-ensembles
  aléatoires de même effectif que (b). Médiane de log(p'/p) par bloc et rapport à 2π/|T₁* − T₂*|.

## Règle de décision fixée d'avance
Q1 : « même pente » si |écart| ≤ 0,02 sur les blocs 4–7 ; sinon on écrit que la famille ON lue paie une part, sans plus.
Q2 : « loin de zéro en tendance » si la fraction ≥ 0,2 dans chaque bloc 4–7 et si la moyenne pondérée cumulée est à
± 15 % de Σ|c_j|² dans le dernier bloc ; enveloppe : même règle 0,02 que Q1.
Q3 : « aveugle » si la distance L1 observée est sous le quantile 0,95 des tirages dans au moins 6 blocs sur 8 ; sinon on
écrit qu'une corrélation apparaît, sans l'interpréter. Densité : rapport médian rapporté tel quel.
Aucune conclusion « β ≠ 1/2 impossible ». Aucune ligne Lean modifiée. Aucune prémisse nouvelle.

## Bornes d'exécution
Un seul script `e397_rencontres_polynome.py`, durée visée ≤ 240 s, `nohup timeout 900`, sortie `e397_run.log`, résultats
`e397_results.json`. Pas de sondage. Pas de sortie fabriquée. Si M0 échoue : EXIT 2, rien lu, amendement écrit ici avant toute
relance (une seule relance autorisée ; si le défaut est méthodologique, abandon et rapport).
