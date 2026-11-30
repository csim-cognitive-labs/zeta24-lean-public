# E395 — la demande à l'intérieur des écarts contre la rencontre, et l'exactitude comme demande (2026-10-29, rédigé AVANT exécution)

## Demande de l'auteur (2026-10-29, mot pour mot)
« explore la voie 1 mais avec 2 millions de premiers. la constance tient aux points de rencontres ET au fait que tous les zeros
jusqu'à l'infini doivent accomplir le reste exact. cette exactitude est aussi une demande. »

## Deux objets, pas un de plus
1. **Intérieur contre rencontre.** La demande des premiers (reste lissé divisé par x, fond retiré, aucun zéro dans la définition,
   code E391/E393/E394) est une fonction de tout réel x, continue, affine par morceaux entre deux événements premiers. On la lit
   depuis le début de l'écart (la rencontre précédente p) jusqu'à un point x de l'écart : à un quart, à la moitié, aux trois
   quarts de l'écart, et à la rencontre elle-même (le premier suivant p'). Amplitude relative au point x : |demande(p → x)| ×
   racine(x) / (x − p), la normalisation de E394 (celle sous laquelle un membre de la ligne est de niveau constant, fait
   compilé §9). Question fixée : le niveau constant mesuré en E394 à la rencontre est-il aussi le niveau à l'intérieur de
   l'écart, ou la rencontre est-elle le seul lieu où ce niveau est fixé ?
2. **L'exactitude comme demande.** Le théorème compilé de synchronisation dit que la demande d'un écart est la somme, sur TOUS
   les vrais zéros, de leurs parts, et que le résidu d'une troncature finie est la queue infinie (`localResidual_eq_tail`).
   On mesure le résidu de reconstruction avec N zéros d'Odlyzko, N ∈ {100 ; 1 000 ; 10 000 ; 100 000 ; 2 001 052}, lu au même
   écart en trois points : la rencontre précédente p, le milieu de l'écart, la rencontre p'. Amplitude relative du résidu au
   point x : |résidu(x)| / racine(x) (échelle de la ligne du reste lui-même). Question fixée : la part non encore accomplie par
   N zéros est-elle plus grande à la rencontre qu'au milieu de l'écart, et décroît-elle avec N à la rencontre ?

## Données
- RÉEL, premiers seuls : crible jusqu'à 32 452 843 (le deux-millionième premier) ; premiers de 211 à 32 452 843 ; 1 999 954
  écarts ; huit blocs logarithmiques égaux entre log(200) et log(32 452 843).
- RÉEL, zéros : `../data/odlyzko_zeros6_2001052.txt` (2 001 052 premiers zéros, provenance et empreinte dans le fichier
  PROVENANCE). Pour l'objet 2, écarts échantillonnés : 1 500 écarts tirés au sort uniformément en rang (graine 395) pour
  N ≤ 100 000 ; sous-échantillon des 300 premiers de ces écarts pour N = 2 001 052 (coût).
- Aucun zéro synthétique dans E395. Mondes : RÉEL premiers seuls / RÉEL zéros d'Odlyzko / JUMEAU déterministe.

## Jumeaux déterministes (M0 ; rien n'est lu tant qu'ils ne passent pas)
(a) la somme lissée en un point intérieur non entier, par la formule du plancher, contre une boucle directe, vingt points
tirés au sort, écart relatif < 10⁻⁹ ; (b) pour tout écart sans puissance de premier à l'intérieur, l'incrément de la demande
du début de l'écart à un point intérieur est exactement fixé par l'état au début de l'écart (sommes cumulées en p) et par le
point x, à 10⁻⁹ relatif : c'est le jumeau de « rien n'arrive à l'intérieur d'un écart » ; le nombre d'écarts contenant une
puissance de premier est compté et rapporté ; (c) télescopage des demandes d'un bloc (jumeau de `localArithmeticTarget_window`).

## Mesures (fixées d'avance)
- **M1, RÉEL premiers seuls, rencontre** : E394 prolongé à deux millions d'écarts : RMS et max par bloc, pente, rapport.
- **M2, RÉEL premiers seuls, intérieur** : pour f ∈ {1/4, 1/2, 3/4, 1}, RMS par bloc de l'amplitude relative lue de p à p + f·g ;
  rapport RMS(f) / RMS(1) par bloc ; pente par f. Rapporté tel quel.
- **M3, RÉEL zéros d'Odlyzko, exactitude** : pour chaque N, RMS par bloc du résidu relatif en p, au milieu, en p' ; rapport
  RMS(rencontre) / RMS(milieu) ; décroissance de RMS(rencontre) avec N (rapport entre N consécutifs). Rapporté tel quel.
- **M4, RÉEL zéros d'Odlyzko, demande par écart** : avec N = 100 000 sur les 1 500 écarts, rapport RMS(résidu de l'incrément
  p → p', normalisation E394) / RMS(demande) par bloc ; même chose avec N = 2 001 052 sur les 300 écarts.

## Règle de décision fixée d'avance
Mesures, pas preuves. Aucune conclusion « β ≠ 1/2 impossible ». Si la rencontre et l'intérieur ont le même niveau en M2, on le
dit ; si le résidu n'est pas plus grand à la rencontre en M3, on le dit. Les nombres sont dans le JSON, les mots dans le README.
Aucune ligne Lean modifiée. Aucune prémisse nouvelle.

## Bornes d'exécution
Un seul script `e395_interieur_exactitude.py`, durée visée ≤ 240 s, `nohup timeout 900`, sortie `e395_run.log`, résultats
`e395_results.json`. Pas de sondage. Pas de sortie fabriquée.

## Amendement avant toute lecture (2026-10-29, première exécution arrêtée par M0, EXIT 2, rien lu)
Le jumeau (b) écrit « 10⁻⁹ relatif à l'incrément » est mal posé en flottant : l'incrément intérieur est une différence de deux
nombres de l'ordre de dix millions, l'annulation laisse une erreur absolue de l'ordre de 10⁻⁸, et l'incrément lui-même peut être
proche de zéro. Critère remplacé par : (i) l'état au début de l'écart et au point intérieur est IDENTIQUE (sommes cumulées
égales, test exact), (ii) l'écart entre l'incrément calculé depuis l'état et l'incrément direct, rapporté à l'échelle des termes,
est < 10⁻¹². L'erreur absolue maximale est rapportée. Tous les autres éléments sont inchangés ; M1 à M4 n'ont pas été exécutés.
