# E393 — part d'une arrivée basse et de son miroir aux points de rencontre, face à la demande des premiers (2026-10-28, rédigé AVANT exécution)

## Objet mesuré (un seul)
Le compilateur a dérivé la prémisse unique (la fréquence monte à chaque passage) sur tout passage dont le membre antérieur est ON à historique ON, et sur le premier passage (`MeetingPoint.lean`, commits 06d5879f et 60b2b977). Le seul objet non couvert est l'arrivée basse (position radiale strictement sous un demi) et son miroir (même hauteur, donc même fréquence, position un moins l'autre). Aucune expérience n'a encore mesuré la part de ce couple aux points de rencontre. C'est l'unique objet de E393.

## Cadre (auteur, inchangé)
- Point de rencontre obligatoire, unique par écart, à la FIN de l'écart (le premier suivant), pour tous les signaux.
- Chaque zéro apporte la part EXACTE à chaque écart ; pas d'ajustement après coup.
- Trois paramètres seulement : amplitude, fréquence, calage.
- Interdit : relier les écarts à la hauteur DIRECTEMENT. La hauteur n'entre ici que comme paramètre de fréquence de la part (fait compilé : `memberJoint_frequency`).
- Le théorème de synchronisation est une vérité compilée, non réfutable : un désaccord numérique est un défaut de lecture, jamais une réfutation.
- Aucune ligne Lean n'est modifiée par E393.

## Contrainte imposée sur les zéros synthétiques (auteur, 2026-10-28)
Un zéro synthétique est inconnu : sa hauteur, donc sa fréquence, NE PEUT PAS être celle d'un ON existant. Règle fixée :
- la hauteur synthétique T* est prise STRICTEMENT ENTRE deux zéros consécutifs d'Odlyzko (liste complète des 5 000 premiers, fichier `../data/odlyzko_zeros1_first5000.txt`) : T* = (γ_k + γ_{k+1})/2, pour k ∈ {1, 10, 100, 1000} (indices 1-basés) ;
- le script VÉRIFIE et IMPRIME, pour chaque T*, la distance au zéro connu le plus proche ; elle doit être ≥ 0,25 fois l'espacement local, sinon l'exécution s'arrête ;
- aucun zéro réel n'est remplacé ni déplacé : le couple synthétique est AJOUTÉ, et il est toujours étiqueté SYNTHÉTIQUE.

## Construction du couple synthétique
Pour δ ∈ {0,01 ; 0,05 ; 0,10} et chaque T* : arrivée basse ρ⁻ = (1/2 − δ) + i T*, miroir ρ⁺ = (1/2 + δ) + i T*. Part de chaque membre à l'écart ]p, p'] : la même formule que E391 (`zpart`), exposant réel 1/2 ∓ δ au lieu de 1/2, multiplicité 1, dénominateur ρ(ρ+1) (c'est la forme compilée `jointTerm` : amplitude x^β/N, fréquence T*, calage = phase de lissage). Les hauteurs négatives conjuguées sont incluses comme en E391 (facteur 2·Re).

## Données
Premiers de 211 à 299 993 (comme E391) ; 5 000 zéros d'Odlyzko ; demande réelle R par écart = différence de la somme lissée des premiers après retrait du fond (code E391 repris à l'identique).

## Mondes, toujours séparés dans les sorties
- **RÉEL** : demande R des premiers, parts exactes des 5 000 zéros ON connus retirées ; reste = queue au-delà de 5 000.
- **JUMEAU DÉTERMINISTE** : somme construite par la formule sur les 5 000 zéros ON (queue nulle) PLUS le couple synthétique. Rien de réel dedans.
- **SYNTHÉTIQUE SUR RÉEL** : demande réelle R PLUS le couple synthétique ajouté. Sert uniquement à mesurer ce que la demande réelle « refuse », comparé au jumeau.

## Mesures (fixées d'avance)
- **M1, jumeau, lecture exacte** : après retrait des 5 000 parts ON, le reste aux rencontres est ajusté par le modèle à DEUX exposants (1/2−δ et 1/2+δ) à la fréquence T*. Attendu : amplitudes 1 et 1, calages 0 et 0 à 10⁻⁹. Si ce n'est pas le cas, le script est faux et rien d'autre n'est lu.
- **M2, jumeau, lecture « comme un ON »** : le même reste est ajusté par le modèle ON (un seul exposant 1/2, fréquence lue par balayage autour de T*, amplitude, calage), PAR BLOC logarithmique (quatre blocs comme E391). On rapporte, bloc par bloc : la fréquence lue, le rapport d'amplitude à l'amplitude ON de référence, le décalage de calage, la fraction non expliquée. C'est la répartition du refus entre amplitude, fréquence et calage : ce qui dérive avec la position de la rencontre est ce qu'un ON ne peut pas fournir.
- **M3, réel, présence de la fréquence T*** : dans le reste réel (R moins 5 000 parts ON), amplitude lue à la fréquence T* avec le modèle ON et avec le modèle à deux exposants, rapportée à l'amplitude que le couple synthétique aurait. Attendu sous le cadre : proche de zéro (la demande des premiers ne contient rien à cette fréquence), à comparer au niveau de la queue mesuré à des fréquences voisines (T* ± 0,5 et T* ± 1,0), ce qui donne le bruit de référence.
- **M4, synthétique sur réel** : R plus couple, mêmes lectures que M2. Doit reproduire M2 au niveau du bruit de M3 près. Toute différence est de la queue, non de la structure.

## Règle de décision fixée d'avance
- Le jumeau doit reproduire la formule exactement (M1). Sinon : bug, on corrige, on relance ; aucun résultat lu.
- Les dérives de M2 (amplitude en x^δ, calage lié à la différence de phase de lissage entre les deux membres, fait compilé `shared_frequency_members_phase`) sont des MESURES du mécanisme de refus, pas des preuves. Elles sont rapportées par bloc, en mots dans le README, avec les nombres dans le JSON.
- M3 ne conclut rien sur la structure des zéros : une amplitude non nulle à T* est de la queue ; une amplitude nulle est l'absence attendue. Dans les deux cas on rapporte le rapport au bruit, sans interprétation.
- Aucune conclusion du type « β ≠ 1/2 est impossible » n'est tirée d'un nombre. Le seul but est de lire COMMENT le refus se répartit entre les trois paramètres, pour l'écrire ensuite en Lean sur la part de l'arrivée basse.

## Bornes d'exécution
Un seul script `e393_part_arrivee_basse.py`, durée visée ≤ 120 s, lancé sous `nohup timeout 600`, sortie dans `e393_run.log`, résultats dans `e393_results.json`. Pas de sondage en boucle. Pas de sortie fabriquée : si le script ne va pas au bout, le README le dit.
