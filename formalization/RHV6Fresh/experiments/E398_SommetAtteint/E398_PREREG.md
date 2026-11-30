# E398 — le sommet atteint : mesure du mécanisme de `SummitAttained.lean` (2026-10-29, rédigé AVANT exécution)

## Ce qui motive E398 (compilé)
- `SummitAttained.lean` (commit c7316967) : sous trois hypothèses nommées — demande bornée aux rencontres, échantillonnage
  (`MeetingsSampleFrequencies`), sommet atteint (`SummitAttained` : la position radiale maximale est atteinte par une famille
  finie `A`, tout autre indice strictement en dessous) — aucun indice n'est strictement à droite de un demi, donc tout zéro est
  sur la ligne. Mécanisme compilé : le reste de `A`, rapporté à `x^(b − 1/2)`, est le rapport `r(x) = Σ_{ρ ∉ A} w_ρ · x^(re ρ − b)`
  (`restRatio`), qui tend vers zéro par convergence dominée SANS marge d'isolement (`restRatio_tendsto_zero`) ; la famille vaut
  `x^(b − 1/2) · |P(log x)|` avec `P` le polynôme de fréquences du sommet (`familyRelative_ge_top`) ; la demande vaut au moins
  la famille moins le reste (`restFamilyRelative_ge`).
- Ce qu'E398 ne peut PAS mesurer, dit avant : les données réelles (`odlyzko_zeros6_2001052.txt`) sont des hauteurs seules ;
  la position radiale d'un vrai zéro n'y est pas une mesure. Sur les zéros réels l'hypothèse « sommet atteint » est vraie par
  vacuité si tous sont sur la ligne, et elle n'est pas testable depuis ce fichier. E398 mesure donc le MÉCANISME du théorème en
  monde synthétique, et rapporte en monde réel ce qui est mesurable : la somme des poids ON disponibles et le niveau réel de la
  demande par bloc.

## Trois questions fixées (pas une de plus)
Q1 (SYNTHÉTIQUE, convergence dominée sans marge). Famille du sommet `A` : deux membres supérieurs à la position `b = 1/2 + δ`,
hauteurs T₁*, T₂* (milieux des intervalles k = 1 et k = 10 des zéros d'Odlyzko), δ ∈ {0,05 ; 0,10}. Suite sous le sommet :
six zéros synthétiques aux positions `β_j = b − δ · 2^(−j)`, j = 1…6 (marges δ/2 … δ/64, la dernière inférieure à 0,002),
hauteurs = milieux des intervalles k = 200, 300, 400, 500, 600, 700 ; chacun avec son miroir (position 1 − β_j), comme les
miroirs des deux membres du sommet (position 1 − b). Le rapport du reste `r(x)` (somme, hors de `A`, des poids affaiblis :
ON réels à 1/2, miroirs, suite sous le sommet) a-t-il, par bloc (médiane sur les rencontres tirées), une tendance strictement
décroissante sur les huit blocs, bien que la plus petite marge soit inférieure à 0,002 ? Réponse attendue si le compilé est
juste : oui, décroissante bloc après bloc, pour les deux δ.
Q2 (SYNTHÉTIQUE, la famille domine le reste). La fraction, par bloc, des rencontres où le niveau de la famille `|fam|` dépasse
deux fois le niveau du reste réel (somme ON des 2 001 052 zéros + miroirs + suite sous le sommet + résidu réel de troncature)
est-elle, en tendance, croissante sur les blocs 4 à 7 et supérieure au bloc 0 dans le bloc 7 ? Et l'enveloppe de la famille
(maximum par bloc du niveau) a-t-elle, sur les blocs 4 à 7, une pente log-log à moins de 0,02 de δ ? Réponse attendue : oui.
Q3 (RÉEL, ce qui est mesurable). Somme des poids ON des 2 001 052 zéros (`Σ 2/|ρ(ρ+1)|`, position 1/2) et niveau relatif
réel de la demande par bloc (RMS) : le second est-il, en tendance sur les huit blocs, sans croissance (pente log-log sur
les blocs 4 à 7 inférieure à 0,02 en valeur absolue) ? Réponse attendue : oui (c'est la mesure de l'hypothèse de clôture,
déjà vue en E397, refaite ici avec la graine 398 pour la cohérence des mondes). Aucune lecture de position.

## Ce que l'expérience n'a PAS le droit de faire (abandon immédiat sinon)
- Aucun ajustement de part, aucune régression sur les parts, aucune phase ou amplitude libre : chaque zéro contribue
  exactement −2·Re(x^ρ/(ρ(ρ+1))). Seules régressions : pentes log-log sur des résumés par bloc.
- Hauteurs synthétiques strictement entre deux zéros consécutifs d'Odlyzko, à ≥ 1/4 de l'espacement local ; jamais la hauteur
  d'un zéro connu.
- Aucune conclusion sur la position radiale d'un vrai zéro ; aucune phrase « RH », « impossible », « prouvé ». Mesure, pas preuve.
- Mondes séparés : RÉEL premiers / RÉEL zéros / SYNTHÉTIQUE / JUMEAU, champ `monde` sur chaque mesure.

## Données
- RÉEL premiers : crible jusqu'à 32 452 843 ; rencontres = premiers suivants ; huit blocs logarithmiques égaux entre log(200) et
  log(32 452 843) ; 200 rencontres par bloc tirées uniformément en rang dans le bloc (graine 398), bloc 0 entier (107).
- RÉEL zéros : `../data/odlyzko_zeros6_2001052.txt` ; hauteurs synthétiques depuis `../data/odlyzko_zeros1_first5000.txt`.
- Demande R(x) = somme lissée moins fond (code E395/E397). Niveau relatif : |f(x)| / racine(x).

## Jumeaux déterministes (M0 ; rien n'est lu tant qu'ils ne passent pas)
- (a) Identité du sommet : la part des deux membres de `A` vaut `x^(1/2+δ) · 2 Re P(log x)` ; en mpmath 40 chiffres, écart relatif
  < 1e-12 sur 20 rencontres tirées (graine 3980).
- (b) Inégalité compilée, à chaque rencontre tirée : `|reste| ≤ x^(b−1/2) · r(x) + |résidu réel|` et `|demande synthétique| ≥
  |fam| − |reste|` (où demande synthétique = demande réelle + toutes les parts synthétiques, identité exacte de construction) ;
  violation tolérée : 1e-9 relatif.
- (c) `r(x)` est strictement décroissante en `x` (chaque terme l'est) : vérifiée sur les médianes de `x` par bloc.
- (d) Domination : le RMS par bloc de la famille vaut au moins trois fois celui du résidu réel de troncature sur les blocs 4 à 7
  (sinon le cas δ est écarté et on l'écrit).

## Règles de lecture (fixées)
- « Décroissante bloc après bloc » : les huit médianes de `r` forment une suite strictement décroissante.
- « Même pente que δ » : |pente − δ| ≤ 0,02, pente sur les blocs 4 à 7 de l'enveloppe (maximum par bloc).
- Tout nombre rapporté vient de `e398_results.json`.

## Budget
Un seul script, `nohup timeout 600`, pas de sondage ; durée attendue ≈ 3 minutes (une somme ON sur 2 001 052 zéros en 1 600 points).
