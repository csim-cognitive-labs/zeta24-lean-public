# E394 — amplitude relative de la demande des premiers aux points de rencontre

Script `e394_demande_rencontres.py` (9,9 s, EXIT 0), `e394_results.json`, `e394_run.log`, pré-enregistrement `E394_PREREG.md`
(commit 0a09be38, avant exécution). Crible jusqu'à 10 000 000 ; 664 540 premiers de 211 au dernier premier avant 10⁷ ; huit
blocs logarithmiques. La demande d'un écart est l'incrément du reste lissé des premiers (aucun zéro dans sa définition), lue à la
rencontre (fin de l'écart) ; son amplitude relative est la demande fois la racine du premier suivant, divisée par la longueur de
l'écart. Sous cette normalisation, un membre de la ligne a un niveau constant d'une rencontre à l'autre, une arrivée basse décroît,
son miroir croît (fait compilé `MeetingPoint.lean` §9).

## M0, jumeaux déterministes (tous passés, rien n'a été lu avant)
- boucle directe contre somme cumulée, vingt premiers tirés au sort : écart relatif maximal 5,5e-14 (seuil 1e-9) ;
- télescopage des demandes d'un bloc en la différence du reste aux bornes (jumeau du théorème compilé
  `localArithmeticTarget_window`) : écart 0,0 ;
- pente de log(RMS) par bloc de la part d'un membre, formule fermée, hauteur γ₁ : β = 0,40 → −0,0999 ; 0,45 → −0,0499 ;
  0,50 → 0,0002 ; 0,55 → 0,0503 ; 0,60 → 0,1004 (attendu β − 1/2, tolérance 0,02). La normalisation de E394 est bien celle du §9.

## M1, RÉEL, premiers seuls : la demande garde un niveau constant aux rencontres

| bloc | premier médian | rencontres | RMS | max |
|---|---|---|---|---|
| 0 | 483 | 90 | 0,171 | 0,417 |
| 1 | 1 854 | 292 | 0,220 | 0,608 |
| 2 | 7 109 | 963 | 0,193 | 0,517 |
| 3 | 27 694 | 3 256 | 0,217 | 0,675 |
| 4 | 107 007 | 11 100 | 0,205 | 0,688 |
| 5 | 414 769 | 38 467 | 0,223 | 0,684 |
| 6 | 1 605 975 | 134 716 | 0,211 | 0,620 |
| 7 | 6 217 653 | 475 648 | 0,208 | 0,657 |

Pente 0,013 ; rapport RMS dernier bloc / premier bloc 1,21. Sur plus de quatre décades de premiers, la demande lue aux rencontres
reste au même niveau, avec un maximum qui ne grandit pas. C'est une mesure, sur l'intervalle mesuré ; ce n'est pas une preuve.

## M2, JUMEAU (formule fermée) : la ligne est plate, le couple synthétique monte

Membre de la ligne aux hauteurs réelles (JUMEAU ON) : RMS par bloc constante à partir du bloc où l'écart devient court devant la
période du signal : γ₁ : 0,101 → 0,100 (pente 0,0002) ; γ₁₀ : 0,028 constant (pente 0,001) ; γ₁₀₀ : 0,006 constant dès le bloc 1
(pente 0,024, due au seul bloc 0) ; γ₁₀₀₀ : 0,001 constant dès le bloc 3 (pente 0,164, due aux blocs 0 à 2 où un écart contient
plusieurs périodes ; ce n'est pas une dérive d'échelle, les blocs 3 à 7 sont plats à 0,001).

Couple synthétique (arrivée basse + miroir, hauteur T* jamais celle d'un ON, distance au zéro connu le plus proche égale à la
moitié de l'espacement local, vérifiée) : pente par δ, à comparer à la pente ON de même rang.

| T* (k) | δ = 0,01 | δ = 0,05 | δ = 0,10 | pente ON de même rang |
|---|---|---|---|---|
| 17,58 (1) | 0,0003 | 0,024 | 0,077 | 0,0002 |
| 51,37 (10) | 0,003 | 0,026 | 0,080 | 0,001 |
| 237,1 (100) | 0,029 | 0,052 | 0,105 | 0,024 |
| 1 419,9 (1000) | 0,167 | 0,190 | 0,242 | 0,164 |

À chaque rang, la pente du couple dépasse la pente ON d'à peu près δ (le miroir domine) ; la RMS du couple grandit de bloc en
bloc (k = 1, δ = 0,10 : 0,189 → 0,388 ; k = 1000, δ = 0,10 : 0,003 → 0,0049 sur les blocs plats).

## M3, RÉEL contre SYNTHÉTIQUE, aux mêmes rencontres
Rapport RMS(couple) / RMS(demande réelle), bloc 0 → bloc 7 :
- k = 1 : δ = 0,01 : 0,93 → 0,76 (stable) ; δ = 0,05 : 0,97 → 1,00 ; δ = 0,10 : 1,10 → 1,87, **le couple seul dépasse la
  totalité de la demande réelle dès le bloc 0** et l'écart grandit ;
- k = 10 : δ = 0,10 : 0,37 → 0,66 ; k = 100 : 0,06 → 0,14 ; k = 1000 : 0,002 → 0,024.
Premiers extrapolés de dépassement (étiquetés extrapolation, jamais mesure) dans le JSON (`premier_extrapole_depassement`).
Lecture : la demande réelle a un niveau constant ; tout couple à fréquence partagée a un niveau qui monte comme p^δ ; le rapport
entre les deux croît sans borne, et pour un couple bas de petite hauteur il dépasse déjà la demande entière sur tout l'intervalle.
Ce que cela ne dit pas : qu'un tel couple est impossible. Le fait compilé de synchronisation le laisse possible à condition que
d'autres zéros annulent plus que la demande entière à chaque rencontre, pour toujours. Aucune conclusion n'est tirée d'un nombre.

## M4, RÉEL, 5 000 zéros d'Odlyzko, premiers ≤ 300 000 (quatre blocs)
RMS de la demande : 0,169 ; 0,204 ; 0,215 ; 0,201. RMS de la somme des 5 000 parts ON : 0,169 ; 0,204 ; 0,216 ; 0,201 (rapport
1,00002 ; 1,00005 ; 1,0005 ; 0,997). Reste après retrait : 0,0001 ; 0,0017 ; 0,0082 ; 0,0164 (rapport au niveau de la demande
0,0006 ; 0,009 ; 0,038 ; 0,082, croissant avec la troncature, c'est la queue au-delà du zéro 5 000). Les parts des zéros ON connus
rendent la demande à ses rencontres au même niveau, à la queue près.

## Ce que E394 établit et n'établit pas
Établi (mesure) : la constance d'amplitude relative aux rencontres, que le §9 compile pour un membre de la ligne et refuse à une
arrivée basse, est portée par la demande des premiers elle-même, définie sans aucun zéro, sur quatre décades. Les zéros ON
connus la remplissent au même niveau.
Non établi : que cette constance tient pour toutes les rencontres à l'infini ; que la demande exige cette constance à chaque
membre (loi déjà compilée comme équivalente à RH dans `ConstantAmplitudeNeed.lean`). Aucune ligne Lean modifiée. Aucune prémisse
nouvelle.
