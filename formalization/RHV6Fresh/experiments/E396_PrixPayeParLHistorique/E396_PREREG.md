# E396 — le prix d'un couple hors ligne est-il payable par l'historique seul ? (2026-10-29, rédigé AVANT exécution)

## Question fixée (une seule)
`TotalityPays.lean` (commit 7e5390e5) compile : demande = couple + reste ; sous demande de niveau relatif borné aux rencontres,
le reste doit fournir une annulation relative sans borne. Le mur nommé au complément 9 : ce prix est-il payable par les zéros
déjà connus ON (ceux de hauteur inférieure à l'arrivée, « l'historique »), chacun avec sa part EXACTE, sans aucun ajustement ?
Question mesurée : aux rencontres (premiers suivants), quand on ajoute à la totalité réelle un couple synthétique hors ligne
(arrivée basse 1/2 − δ et miroir 1/2 + δ, même hauteur T*), le manque relatif qui reste à payer après la part exacte des zéros
ON disponibles croît-il, en tendance par bloc, comme la puissance δ du point, que l'on prenne les zéros ON de hauteur
inférieure à T* seulement ou tous les zéros ON disponibles ? Réponse attendue si la lecture compilée est juste : oui, dans les
deux cas, avec la même pente ; l'historique ne paie rien du prix, et la totalité ON non plus.

## Ce que l'expérience n'a PAS le droit de faire (abandon immédiat sinon)
- Aucun ajustement de part : aucune régression, aucun moindre carré, aucune phase libre, aucune amplitude libre. Chaque zéro
  (réel d'Odlyzko ou synthétique) contribue EXACTEMENT −2·Re(x^ρ / (ρ(ρ+1))), rien d'autre. Un zéro connaît sa part ; il ne
  s'adapte pas après coup. Si la mesure ne peut se faire sans ajustement, l'expérience est abandonnée et on l'écrit.
- Aucune hauteur synthétique égale à celle d'un zéro connu : T* strictement entre deux zéros consécutifs d'Odlyzko, à distance
  d'au moins un quart de l'espacement local (règle E393), sinon arrêt.
- Aucune conclusion sur la position radiale d'un vrai zéro. Mesure, pas preuve. Les tendances comptent, pas les arrondis.
- Mondes toujours séparés : RÉEL premiers seuls (demande), RÉEL zéros d'Odlyzko (parts ON), SYNTHÉTIQUE (couple), JUMEAU.

## Données
- RÉEL premiers : crible jusqu'à 32 452 843 ; rencontres = premiers suivants de chaque écart ; huit blocs logarithmiques égaux
  entre log(200) et log(32 452 843). Échantillon de rencontres : 1 500 tirées uniformément en rang (graine 396) pour N ≤ 100 000
  zéros ; les 300 premières de ces 1 500 pour N = 2 001 052.
- RÉEL zéros : `../data/odlyzko_zeros6_2001052.txt` (2 001 052 zéros, PROVENANCE dans le dossier data) ; pour T*,
  `../data/odlyzko_zeros1_first5000.txt`.
- SYNTHÉTIQUE : T* = (γ_k + γ_{k+1})/2 pour k ∈ {1, 10, 100, 1000} (1-basé) ; δ ∈ {0,01 ; 0,05 ; 0,10} ; couple = part exacte
  de 1/2 − δ + i T* plus part exacte de 1/2 + δ + i T* (multiplicité un).
- Demande des premiers : R(x) = somme lissée (A[x] − B[x]/x, code E395) moins le fond (bg, code E395), aucun zéro dans sa
  définition. Niveau relatif d'un signal f au point x : |f(x)| / racine(x) (échelle de la ligne, normalisation de
  `demandRelativeLevel` et `restRelativeAmplitude`).

## Jumeaux déterministes (M0 ; rien n'est lu tant qu'ils ne passent pas)
(a) le membre miroir seul : son niveau relatif calculé numériquement vaut exactement 1/(|ρ|·|ρ+1|) · x^δ (fait compilé
`relativeAmplitude_eq`), écart relatif < 10⁻¹⁰ en vingt rencontres tirées au sort ; (b) inégalité triangulaire : le niveau
relatif de la somme des N parts ON est ≤ Σ_{j≤N} 1/(|ρ_j|·|ρ_j+1|) en toute rencontre lue (fait à compiler dans
`RemainderRegime.lean`) ; (c) bilan exact : manque + couple + somme ON = demande, identité flottante à 10⁻¹² de l'échelle des
termes ; (d) le couple seul a une pente log-log par bloc de son enveloppe (max par bloc du niveau relatif) égale à δ à 0,02 près
sur les quatre derniers blocs (c'est la tendance, pas l'arrondi).

## Mesures (fixées d'avance)
- **M1, RÉEL zéros d'Odlyzko, totalité ON disponible** : pour N ∈ {5 000 ; 100 000 ; 2 001 052}, niveau relatif de la somme des
  N parts exactes aux rencontres, RMS et max par bloc, pente log-log. Rapporté tel quel (attendu borné ; si non borné, on l'écrit).
- **M2, SYNTHÉTIQUE + RÉEL, manque après l'historique** : pour chaque (k, δ), zéros ON de hauteur < T* seulement (0, 10, 100,
  1 000 zéros), manque = R − couple − somme ON(hist.) ; niveau relatif, RMS par bloc, pente log-log sur les quatre derniers
  blocs. Comparée à δ.
- **M3, SYNTHÉTIQUE + RÉEL, manque après la totalité ON disponible** : même chose avec N = 100 000 (1 500 rencontres) et
  N = 2 001 052 (300 rencontres). Pente comparée à δ et à celle de M2.
- **M4, SYNTHÉTIQUE, un autre couple à la même dérive ne paie pas** : on ajoute un second couple synthétique (même δ, hauteur
  T'* = milieu d'un autre intervalle de zéros, k' ≠ k) avec sa part exacte ; manque = R − couple − couple' − somme ON(2 001 052,
  300 rencontres) ; pente log-log comparée à δ. Attendu : la pente reste δ (deux fréquences distinctes ne s'annulent pas en
  tendance). Rapporté tel quel.

## Règle de décision fixée d'avance
Lecture par tendance : pente log-log par bloc contre δ, tolérance 0,02 sur les quatre derniers blocs ; la valeur RMS absolue
ne compte pas, l'arrondi ne compte pas. Si la pente du manque est inférieure à δ − 0,02 dans un cas, on écrit que l'historique
(ou la totalité ON) paie une part du prix et on ne conclut rien de plus. Si M1 n'est pas borné en tendance (pente > 0,02), on
l'écrit et M2–M4 sont rapportées avec cette réserve. Aucune conclusion « β ≠ 1/2 impossible ». Aucune ligne Lean modifiée.
Aucune prémisse nouvelle. Les nombres sont dans le JSON, les mots dans le README.

## Bornes d'exécution
Un seul script `e396_prix_historique.py`, durée visée ≤ 240 s, `nohup timeout 900`, sortie `e396_run.log`, résultats
`e396_results.json`. Pas de sondage. Pas de sortie fabriquée. Première exécution arrêtée par M0 (EXIT 2) : rien n'est lu,
l'amendement est noté dans ce fichier avant toute relance.
