# E084-bis — les bonds et la deuxième Tour à rebours (Odlyzko zeros1, 300 zéros publiés ; substitut sur la droite, indicatif)

Première Tour Z_j : p_min = p_j, cible q(Z_j) ≥ p_j (bond avant J). Deuxième Tour Z_{j+d} (d = 1 : aucun bond entre les Tours ; d = 2, 3 : bond de d−1 rangs). V = rayon terminal de la deuxième Tour < p_min(Z_j), forme C⁺ ou C⁻.

| d | bond entre Tours | référence de la deuxième Tour | V (C⁺) | V (C⁻) | V (C⁺) si J(Z_j)=0 | V (C⁺) si J(Z_j)≥1 |
|---|---|---|---|---|---|---|
| 1 | 0 rang(s) | (i) précédent Occ(z*) | 220/299 | 299/299 | 153/204 | 67/95 |
| 1 | 0 rang(s) | (ii) précédent p_min(z) | 220/299 | 299/299 | 153/204 | 67/95 |
| 1 | 0 rang(s) | (iii) précédent q(z) | 153/299 | 297/299 | 153/204 | 0/95 |
| 1 | 0 rang(s) | (iv) q(z) | 0/299 | 254/299 | 0/204 | 0/95 |
| 2 | 1 rang(s) | (i) précédent Occ(z*) | 0/298 | 298/298 | 0/204 | 0/94 |
| 2 | 1 rang(s) | (ii) précédent p_min(z) | 217/298 | 298/298 | 153/204 | 64/94 |
| 2 | 1 rang(s) | (iii) précédent q(z) | 153/298 | 292/298 | 153/204 | 0/94 |
| 2 | 1 rang(s) | (iv) q(z) | 0/298 | 254/298 | 0/204 | 0/94 |
| 3 | 2 rang(s) | (i) précédent Occ(z*) | 0/297 | 81/297 | 0/203 | 0/94 |
| 3 | 2 rang(s) | (ii) précédent p_min(z) | 225/297 | 297/297 | 153/203 | 72/94 |
| 3 | 2 rang(s) | (iii) précédent q(z) | 153/297 | 295/297 | 153/203 | 0/94 |
| 3 | 2 rang(s) | (iv) q(z) | 0/297 | 253/297 | 0/203 | 0/94 |

Lecture : la forme C⁻ est automatique dès que la référence est sous p_min(z) (rayon inférieur < référence) ; elle n'est un constat que pour (iii)/(iv) avec bond. La forme C⁺ échoue quand le bloc de la deuxième Tour, autour de sa référence, s'étend jusqu'à p_min(z).

## Échecs de (ii) forme C⁺ (d = 1) selon le bond de la première Tour et la taille du bloc de la deuxième

| bond première Tour | V (C⁺) | taille du bloc à rebours | paires |
|---|---|---|---|
| J=0 | non | 2 | 43 |
| J=0 | non | 3 | 8 |
| J=0 | oui | 1 | 107 |
| J=0 | oui | 2 | 38 |
| J=0 | oui | 3 | 8 |
| J≥1 | non | 2 | 17 |
| J≥1 | non | 3 | 9 |
| J≥1 | non | 4 | 2 |
| J≥1 | oui | 1 | 42 |
| J≥1 | oui | 2 | 22 |
| J≥1 | oui | 3 | 3 |
