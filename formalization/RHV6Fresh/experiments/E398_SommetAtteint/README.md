# E398 — le sommet atteint : mécanisme de `SummitAttained.lean` en monde synthétique, mesurable en monde réel

Spécification : `E398_PREREG.md`, commit du pré-enregistrement dbb89f2f (non modifiée). Script : `e398_sommet_atteint.py`.
Journal : `e398_run.log`. Résultats : `e398_results.json` (tout nombre ci-dessous en vient). Durée réelle : 139,5 s. Code de sortie : 0
(`EXIT=0` capturé dans le sous-shell qui a lancé `nohup timeout 600 python3 ...`). Mesure, pas preuve : aucune conclusion sur la
position radiale d'un vrai zéro.

Mondes (champ `monde`) : RÉEL premiers (crible jusqu'à 32 452 843, demande lissée moins fond) ; RÉEL zéros d'Odlyzko (2 001 052 zéros,
parts exactes) ; SYNTHÉTIQUE (sommet et suite sous le sommet à hauteurs fixées entre deux zéros) ; JUMEAU (M0). Graine 398, 200 rencontres
par bloc (bloc 0 : 107, tout le bloc). Hauteurs synthétiques toutes au milieu de leur intervalle (rapport 0,5 à l'espacement local, règle ≥ 1/4).

## M0 — jumeaux (tous passés, rien lu avant)
- (a) identité du sommet en mpmath 40 chiffres : écart relatif 4e-37 et 1e-37 (seuil 1e-12).
- (b) inégalités compilées à chaque rencontre : `|reste| ≤ x^(b−1/2)·r(x) + |résidu réel|` satisfaite avec marge (la violation maximale
  est négative : −0,93 et −1,00 en relatif, c'est-à-dire que la borne est au moins deux fois le reste partout) ; `|demande| ≥ |fam| − |reste|`
  violée au plus à 1,5e-16 et 1,9e-16 (seuil 1e-9).
- (c) `r(x)` strictement décroissante aux médianes des huit blocs : oui pour les deux δ.
- (d) domination : le RMS de la famille vaut entre 1,1e6 et 1,8e7 fois celui du résidu réel de troncature (seuil 3) ; les deux δ sont retenus.

## M1 — Q1 : convergence dominée sans marge (SYNTHÉTIQUE)
Marges de la suite sous le sommet : δ/2 … δ/64, soit pour δ = 0,05 : 0,025 ; 0,0125 ; 0,0062 ; 0,0031 ; 0,0016 ; 0,0008.
Médiane par bloc du rapport du reste `r(x)` (ON réels à 1/2 + miroirs + suite sous le sommet et ses miroirs) :

| δ | bloc 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | strictement décroissante |
|---|---|---|---|---|---|---|---|---|---|
| 0,05 | 3,75e-2 | 3,46e-2 | 3,19e-2 | 2,93e-2 | 2,71e-2 | 2,50e-2 | 2,31e-2 | 2,14e-2 | oui |
| 0,10 | 2,66e-2 | 2,27e-2 | 1,95e-2 | 1,65e-2 | 1,41e-2 | 1,21e-2 | 1,04e-2 | 8,93e-3 | oui |

La seule suite sous le sommet (six zéros, marges jusqu'à 0,0008) : médianes 2,82e-5 → 2,46e-5 (δ = 0,05) et 2,59e-5 → 2,01e-5 (δ = 0,10),
strictement décroissantes sur les huit blocs. Réponse attendue obtenue : la décroissance est lente (la plus petite marge est 0,0008)
mais monotone, comme le dit la convergence dominée ; aucune marge n'est nécessaire.

## M2 — Q2 : la famille domine-t-elle le reste ? (SYNTHÉTIQUE)
Fraction par bloc des rencontres où `|fam| ≥ 2·|reste|` (reste = ON 2 001 052 + miroirs + suite + résidu réel) :

| δ | bloc 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | croissante 4–7 et bloc 7 > bloc 0 |
|---|---|---|---|---|---|---|---|---|---|
| 0,05 | 0,299 | 0,085 | 0,180 | 0,140 | 0,300 | 0,265 | 0,265 | 0,330 | **non** (0,300 → 0,265 entre les blocs 4 et 5) |
| 0,10 | 0,318 | 0,215 | 0,290 | 0,345 | 0,590 | 0,595 | 0,745 | 0,750 | oui |

Pente log-log (blocs 4 à 7) de l'enveloppe de la famille (maximum par bloc) : 0,0418 pour δ = 0,05 (écart 0,008 à δ, règle ≤ 0,02 : oui) ;
0,0883 pour δ = 0,10 (écart 0,012 : oui). RMS par bloc de la famille : 6,2e-3 → 1,07e-2 (δ = 0,05), 8,5e-3 → 2,46e-2 (δ = 0,10),
croissants sur les huit blocs ; RMS du reste : 7,3e-3 à 1,06e-2 sans tendance (il est dominé par la somme ON réelle, bornée).
Lecture : pour δ = 0,05 le critère pré-enregistré de la fraction est manqué tel qu'écrit ; la famille ne dépasse le reste réel que d'un
facteur 1,4 sur toute la plage (x^0,05 entre 200 et 3·10^7), ce qui ne suffit pas à atteindre « deux fois le reste » de façon monotone
par bloc ; la tendance (RMS de la famille croissant bloc après bloc, reste plat) va dans le sens du compilé, mais le critère fixé
n'est pas satisfait et il est rapporté comme tel. Pour δ = 0,10 les deux lectures de Q2 sont satisfaites.

## M3 — Q3 : ce qui est mesurable en monde RÉEL
- Positions radiales : non mesurables (fichier de hauteurs seules) ; aucune lecture de position, aucune lecture de l'hypothèse
  « sommet atteint » sur les vrais zéros.
- Somme des poids ON des 2 001 052 zéros (`Σ 2/|ρ(ρ+1)|`, position 1/2) : 0,04611.
- Niveau relatif réel de la demande, RMS par bloc : 0,0082 ; 0,0094 ; 0,0079 ; 0,0092 ; 0,0087 ; 0,0085 ; 0,0086 ; 0,0076.
  Pente log-log sur les blocs 4 à 7 : −0,027. Le critère pré-enregistré « |pente| < 0,02 » est **manqué tel qu'écrit** ; la pente est
  négative (le niveau baisse en tendance sur ces blocs, il ne croît pas). Le critère était symétrique, la mesure est du côté « sans
  croissance » ; il est rapporté manqué.
- Résidu réel de troncature (demande moins 2 001 052 parts), RMS par bloc : 7,9e-8 → 1,3e-9, décroissant.

## Verdict (dans les termes du pré-enregistrement)
- Q1 : oui pour les deux δ (convergence dominée sans marge, observée bloc après bloc).
- Q2 : oui pour δ = 0,10 (fraction et pente) ; pour δ = 0,05, pente oui, fraction non (critère manqué tel qu'écrit).
- Q3 : critère « |pente| < 0,02 » manqué (pente −0,027, négative) ; positions non mesurables.
- M0 : tous passés. Rien ici ne parle de la position radiale d'un vrai zéro.
