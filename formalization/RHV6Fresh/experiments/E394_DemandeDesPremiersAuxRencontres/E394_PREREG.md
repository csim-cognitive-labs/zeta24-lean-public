# E394 — amplitude relative de la demande des premiers aux points de rencontre (2026-10-29, rédigé AVANT exécution)

## Pourquoi cette expérience, et pas un pont en Lean
`MeetingPoint.lean` §9 (commit 82fc10a1) compile : la part d'un membre a une amplitude relative constante entre rencontres
si et seulement si sa position radiale est un demi ; une arrivée basse décroît, son miroir croît, le couple est non borné aux
rencontres. Le pont restant, « la demande des premiers exige une amplitude relative constante », est déjà écrit sous sa forme
générale dans `ConstantAmplitudeNeed.lean` (2026-10-15) : la loi « tout signal a un besoin constant » y est compilée comme
ÉQUIVALENTE à RH (`constantNeed_law_iff_riemannHypothesis`). Le dériver des faits compilés serait dériver RH ; le poser serait
une seconde prémisse, interdite. Il reste donc à MESURER si la demande des premiers, définie sans aucun zéro, porte elle-même la
constance aux rencontres. C'est l'unique objet de E394.

## Objet mesuré (un seul)
La demande d'un écart premier est l'incrément du reste lissé des premiers entre ses deux bornes (forme compilée
`localArithmeticTarget I = smoothedRemainder I.upper − smoothedRemainder I.lower`, aucun zéro dans la définition). Elle est lue
au point de rencontre, c'est-à-dire à la fin de l'écart (le premier suivant). Son amplitude relative est la demande rapportée à
ce qu'un membre de la ligne de dénominateur unité apporterait à cet écart : la part d'un membre sur un écart est, au premier
ordre, la longueur de l'écart fois la pente de son terme, et la pente d'un terme de la ligne vaut la racine inverse du point
(dans le canal lissé divisé par x utilisé depuis E391). Définition fixée :

    amplitude relative de la demande à la rencontre I = |demande(I)| × racine(p_suivant) / (p_suivant − p)

Cette normalisation est celle sous laquelle la part d'un membre de la ligne est de niveau constant d'une rencontre à l'autre,
celle d'une arrivée basse décroît comme p^(β − 1/2) et celle de son miroir croît comme p^(1/2 − β) (fait compilé §9, transposé
à l'incrément par écart). Rien d'autre n'est mesuré.

## Cadre (auteur, inchangé)
- Point de rencontre obligatoire, unique par écart, à la FIN de l'écart, pour tous les signaux.
- La contrainte vient des premiers, les zéros la remplissent. Ici on lit la contrainte seule.
- Interdit : relier les écarts à la hauteur directement ; aucune hauteur n'entre dans la demande.
- La synchronisation est une vérité compilée ; un désaccord numérique est un défaut de lecture.
- Aucune ligne Lean n'est modifiée par E394.

## Données
- RÉEL, premiers seuls : crible jusqu'à 10 000 000 ; premiers de 211 au dernier premier avant 10 000 000 ; demande par écart
  calculée par le code de E391/E393 (somme lissée de von Mangoldt divisée par x, fond retiré). Rien d'autre.
- RÉEL, zéros : les 5 000 premiers zéros d'Odlyzko (`../data/odlyzko_zeros1_first5000.txt`), utilisés SEULEMENT pour M4, sur
  les premiers jusqu'à 300 000 (comme E393), afin que la queue tronquée reste petite.
- SYNTHÉTIQUE : hauteurs T* = milieu de deux zéros consécutifs d'Odlyzko, k ∈ {1, 10, 100, 1000} (1-basé), distance au zéro le
  plus proche vérifiée ≥ 0,25 fois l'espacement local, sinon arrêt. Règle de l'auteur (2026-10-28) : une hauteur synthétique n'est
  jamais celle d'un ON existant. δ ∈ {0,01 ; 0,05 ; 0,10}. Les signaux synthétiques sont AJOUTÉS, jamais substitués.

## Blocs
Huit blocs logarithmiques égaux entre log(200) et log(10 000 000). Dans chaque bloc on relève la moyenne quadratique (RMS) et le
maximum de l'amplitude relative sur les rencontres du bloc, et le premier médian du bloc. La pente est l'ajustement par moindres
carrés de log(RMS) contre log(premier médian) sur les huit blocs.

## Mesures (fixées d'avance)
- **M0, jumeaux déterministes du pipeline (sans lecture tant qu'ils ne passent pas)** :
  (a) la somme lissée recalculée par une boucle directe en vingt premiers tirés au sort doit coïncider avec la somme cumulée à
  10⁻⁹ relatif ; (b) la somme des demandes d'un bloc doit télescoper exactement en la différence du reste aux deux bornes
  (jumeau numérique du théorème compilé `localArithmeticTarget_window`), à 10⁻⁹ relatif ; (c) la part d'un membre par écart,
  calculée par la formule fermée, doit avoir une pente de log(RMS) par bloc égale à β − 1/2 à 0,02 près pour β ∈ {0,40 ; 0,45 ;
  0,50 ; 0,55 ; 0,60} à la hauteur γ₁ (c'est le fait compilé §9 sous la normalisation de E394 ; s'il ne sort pas, la
  normalisation est fausse et rien n'est lu).
- **M1, RÉEL, premiers seuls** : RMS et max de l'amplitude relative de la demande par bloc ; rapport RMS dernier bloc / premier
  bloc ; pente. Lecture attendue sous le cadre : pente proche de zéro (la demande garde un niveau constant aux rencontres). Si la
  pente est nettement positive ou négative, c'est rapporté tel quel.
- **M2, JUMEAU, formule fermée** : pour un membre de la ligne aux hauteurs réelles γ₁, γ₁₀, γ₁₀₀, γ₁₀₀₀ (JUMEAU ON, aucune
  donnée réelle autre que la hauteur) et pour le couple synthétique (arrivée basse + miroir) à chaque T* et δ : RMS par bloc,
  pente. Attendu : pente 0 pour la ligne, pente +δ pour le couple (le miroir domine).
- **M3, RÉEL contre SYNTHÉTIQUE, aux mêmes rencontres** : bloc par bloc, rapport RMS(couple synthétique) / RMS(demande réelle).
  On relève le premier bloc, s'il existe sous 10⁷, où le couple seul dépasse la totalité de la demande réelle, et, à partir des
  pentes ajustées, le premier EXTRAPOLÉ où ce dépassement aurait lieu (étiqueté extrapolation, jamais mesure).
- **M4, RÉEL, zéros d'Odlyzko (≤ 300 000)** : amplitude relative, par bloc (quatre blocs comme E393), de la demande réelle, de
  la somme des 5 000 parts ON, et du reste après retrait ; rapport reste / demande. Lecture : les parts des zéros ON connus
  rendent-elles la demande à ses rencontres avec le même niveau ? Le reste est de la queue, sans interprétation.

## Règle de décision fixée d'avance
- M0 doit passer intégralement ; sinon bug, correction, relance, aucun résultat lu.
- M1 à M4 sont des MESURES. Aucune conclusion du type « β ≠ 1/2 est impossible » n'est tirée d'un nombre. Une pente nulle en
  M1 est une propriété observée de la demande sur l'intervalle mesuré ; elle n'est pas une preuve, et ce que RH affirme est déjà
  vérifié numériquement bien au-delà de 10⁷ par d'autres. L'apport de E394 est de lire, dans la normalisation même du §9, si la
  constance que la ligne possède et qu'une arrivée basse ne peut pas tenir est portée par la demande seule.
- Mondes toujours séparés dans les sorties : RÉEL / JUMEAU / SYNTHÉTIQUE.

## Bornes d'exécution
Un seul script `e394_demande_rencontres.py`, durée visée ≤ 120 s, lancé sous `nohup timeout 600`, sortie `e394_run.log`,
résultats `e394_results.json`. Pas de sondage en boucle. Pas de sortie fabriquée : si le script ne va pas au bout, le README le dit.
