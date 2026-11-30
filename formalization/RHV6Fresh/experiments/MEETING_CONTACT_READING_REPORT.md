# Rapport E429 — les points de rencontre gérés par les contacts (2026-11-04)

Résumé en mots, sans formule. Détails chiffrés : `E429_MeetingContactReading/RESULTS.md`.

**Point de départ corrigé.** Les contacts lisent la position radiale exactement : deux contacts consécutifs d'une
Tour rendent sa fréquence puis sa position radiale, sans limite. Le module `MeetingContactReading.lean` (isolé,
vingt-cinq énoncés, aucune hypothèse) relie cette lecture aux points de rencontre : la valeur d'une Tour à un point
de rencontre est entièrement fixée par son dernier contact avant ce point (position et valeur, qui lisent la position
radiale), par la fraction de cellule parcourue depuis ce contact (qui lit la fréquence) et par la croissance radiale
sur cette fraction (qui lit encore la position radiale). En ligne, la Tour et son miroir lisent la même position ;
hors ligne, leurs deux lectures se somment à un et ne coïncident jamais.

**Ce que la mesure confirme.** Toutes les identités tiennent sur vingt-quatre Tours et deux mille points de
rencontre, sans violation ; aux grandes hauteurs, les écarts en double précision ont été localisés et recalculés à
trente chiffres : l'identité y tient, c'est l'arithmétique flottante qui se dégrade. La lecture radiale aux deux
contacts qui encadrent une rencontre rend la position radiale à mieux qu'un milliardième, à toute fréquence.

**Ce que la mesure refuse.** Le coût pour la famille authentique d'absorber une paire hors ligne croît bien plus
vite le long de la série que pour une paire en ligne ; mais ce coût est du même ordre que celui d'absorber le
premier zéro authentique lui-même, retiré de la famille. Le coût mesure la rareté des basses fréquences, pas la
position radiale ; la croissance du rapport n'est que l'exposant déjà compilé. Ce n'est pas un levier. Deux paires
hors ligne de fréquences distinctes s'annulent par séquences de plusieurs dizaines de rencontres, exactement là où
les réseaux lent et rapide compilés le prescrivent ; aucun paiement mutuel global.

**Ce qui reste.** La confrontation entre la lecture radiale, locale et exacte, portée par les contacts, et
l'exactitude collective de la cassure aux rencontres n'est pas décidable par une famille finie tronquée. Précision
(correction du 2026-11-04, après lecture critique) : la phrase « toute famille finie absorbe exactement une série plus
courte qu'elle » n'est pas un théorème et je la retire ; c'est une mesure, et une mesure partielle : la famille de
six cent quarante-neuf Tours a absorbé numériquement douze et cent vingt écarts, mais sur six cents écarts son rang
numérique n'était que cinq cent soixante-quatre, donc le seul excès du nombre d'inconnues ne garantit rien. Aucun
énoncé de solvabilité n'est compilé. La question demeure celle d'un argument sur la famille infinie à fréquences
distinctes, non compilé.
