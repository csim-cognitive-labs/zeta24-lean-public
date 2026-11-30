# E086 — les quatre zéros et toutes les situations de la seconde Tour (Odlyzko zeros1, 300 hauteurs publiées ; β = 0,4 / 0,6 / 0,8)

Quatre zéros par hauteur : (β, T), (β, −T), (1−β, T), (1−β, −T). Deux membres de l'énumération (T > 0) : z = côté inférieur, z* = côté supérieur, Occ(z*) = p_min(z) = p_j (substitut consécutif), p_min(z*) = p_{j+1}. Formules exactes évaluées aux β ordonnés ; jamais des zéros ; aucun zéro hors ligne calculé.

## A. Les deux mouvements descendants (T < 0) : aucun événement d'arrêt depuis leur origine

| β (paire) | zéro descendant | max C₀ sur les 300 T | C₁ < 1 | anneau depuis l'origine atteignant un premier au rayon suivant | C_k(β, −T) = C_{−k}(β, T) (k = −40..40, tolérance 1e−9) |
|---|---|---|---|---|---|
| 0.4 ↔ 0.6 | (0.4, −T) | 1.1153 | 300/300 | 0/300 | 300/300 |
| 0.4 ↔ 0.6 | (0.6, −T) | 1.1142 | 300/300 | 0/300 | 300/300 |
| 0.6 ↔ 0.4 | (0.4, −T) | 1.1153 | 300/300 | 0/300 | 300/300 |
| 0.6 ↔ 0.4 | (0.6, −T) | 1.1142 | 300/300 | 0/300 | 300/300 |
| 0.8 ↔ 0.2 | (0.2, −T) | 1.1164 | 300/300 | 0/300 | 300/300 |
| 0.8 ↔ 0.2 | (0.8, −T) | 1.1131 | 300/300 | 0/300 | 300/300 |

Le rayon d'origine d'un mouvement descendant vaut exp(φ/T) < exp(π/(2T)) < 2 dès T₁ = 14,13 ; tous ses rayons suivants sont sous 1 : la règle du pivot n'y a aucun événement d'arrêt (théorème `reflected_no_stop_event`). Ses rayons sont ceux du mouvement montant de même couple, parcourus à rebours (théorème `reflectedIncidence_eq`).

## B. β = 0.4 : première Tour côté 0.4, seconde Tour côté 0.6 (même hauteur)

Première Tour (côté 0.4, pivot p_min(z) = p_j) : R₁ = p_min(z) ≤ C⁺ : 300/300.

### B.1 Toutes les situations de la seconde Tour (300 hauteurs)

| référence de l'anneau | contact terminal | V : terminal < p_min(z) | L : Occ(z*) ≤ terminal | R₁* : p_min(z*) ≤ terminal | V ∧ L | V ∧ L ∧ R₁* |
|---|---|---|---|---|---|---|
| Occ(z) = p_{j−1} (précédent, 3ac8def5) | rayon du haut C_{k+1} | 212/300 | 88/300 | 15/300 | 0/300 | 0/300 |
| Occ(z) = p_{j−1} (précédent, 3ac8def5) | rayon du bas C_k | 300/300 | 0/300 | 0/300 | 0/300 | 0/300 |
| p_min(z) = Occ(z*) = p_j (pivot commun, maîtres) | rayon du haut C_{k+1} | 0/300 | 300/300 | 95/300 | 0/300 | 0/300 |
| p_min(z) = Occ(z*) = p_j (pivot commun, maîtres) | rayon du bas C_k | 300/300 | 0/300 | 0/300 | 0/300 | 0/300 |
| p_min(z*) = p_{j+1} (événement propre EV+1) | rayon du haut C_{k+1} | 0/300 | 300/300 | 300/300 | 0/300 | 0/300 |
| p_min(z*) = p_{j+1} (événement propre EV+1) | rayon du bas C_k | 95/300 | 205/300 | 0/300 | 0/300 | 0/300 |

### B.2 Position des trois premiers dans les anneaux de la seconde Tour

| fait (300 hauteurs) | nombre |
|---|---|
| p_{j−1} et p_j dans le même anneau | 88/300 |
| p_j et p_{j+1} dans le même anneau | 95/300 |
| V (rayon du haut, référence p_{j−1}) faux ⇔ p_{j−1} et p_j dans le même anneau | 300/300 |
| V (rayon du bas, référence p_{j+1}) vrai ⇔ p_j et p_{j+1} dans le même anneau | 300/300 |
| L (rayon du bas, référence p_{j+1}) vrai ⇔ p_j et p_{j+1} dans des anneaux différents | 300/300 |
| anneau de la seconde Tour (référence p_j) = anneau de la première Tour (référence p_j) | 300/300 |

Exemples (référence p_j, rayons du bas et du haut de la seconde Tour ; référence p_{j+1}, rayon du bas) :

| j | T | p_{j−1} | p_j | p_{j+1} | C_k(p_j) | C_{k+1}(p_j) | C_k(p_{j+1}) | même anneau p_j, p_{j+1} |
|---|---|---|---|---|---|---|---|---|
| 1 | 14.135 | 2 | 3 | 5 | 2.711 | 3.385 | 4.228 | non |
| 2 | 21.022 | 3 | 5 | 7 | 4.796 | 5.569 | 6.467 | non |
| 3 | 25.011 | 5 | 7 | 11 | 6.174 | 7.001 | 10.204 | non |
| 15 | 65.113 | 47 | 53 | 59 | 51.015 | 53.537 | 58.961 | non |
| 19 | 75.705 | 67 | 71 | 73 | 70.347 | 73.328 | 70.347 | oui |
| 20 | 77.145 | 71 | 73 | 79 | 70.491 | 73.421 | 76.472 | non |
| 26 | 92.492 | 101 | 103 | 107 | 99.718 | 103.163 | 106.727 | non |
| 50 | 143.112 | 229 | 233 | 239 | 228.856 | 233.935 | 233.935 | non |
| 100 | 236.524 | 541 | 547 | 557 | 545.910 | 553.209 | 553.209 | non |
| 200 | 396.382 | 1223 | 1229 | 1231 | 1228.178 | 1237.951 | 1228.178 | oui |
| 300 | 541.847 | 1987 | 1993 | 1997 | 1983.038 | 1994.569 | 1994.569 | non |

## B. β = 0.6 : première Tour côté 0.4, seconde Tour côté 0.6 (même hauteur)

Première Tour (côté 0.4, pivot p_min(z) = p_j) : R₁ = p_min(z) ≤ C⁺ : 300/300.

### B.1 Toutes les situations de la seconde Tour (300 hauteurs)

| référence de l'anneau | contact terminal | V : terminal < p_min(z) | L : Occ(z*) ≤ terminal | R₁* : p_min(z*) ≤ terminal | V ∧ L | V ∧ L ∧ R₁* |
|---|---|---|---|---|---|---|
| Occ(z) = p_{j−1} (précédent, 3ac8def5) | rayon du haut C_{k+1} | 212/300 | 88/300 | 15/300 | 0/300 | 0/300 |
| Occ(z) = p_{j−1} (précédent, 3ac8def5) | rayon du bas C_k | 300/300 | 0/300 | 0/300 | 0/300 | 0/300 |
| p_min(z) = Occ(z*) = p_j (pivot commun, maîtres) | rayon du haut C_{k+1} | 0/300 | 300/300 | 95/300 | 0/300 | 0/300 |
| p_min(z) = Occ(z*) = p_j (pivot commun, maîtres) | rayon du bas C_k | 300/300 | 0/300 | 0/300 | 0/300 | 0/300 |
| p_min(z*) = p_{j+1} (événement propre EV+1) | rayon du haut C_{k+1} | 0/300 | 300/300 | 300/300 | 0/300 | 0/300 |
| p_min(z*) = p_{j+1} (événement propre EV+1) | rayon du bas C_k | 95/300 | 205/300 | 0/300 | 0/300 | 0/300 |

### B.2 Position des trois premiers dans les anneaux de la seconde Tour

| fait (300 hauteurs) | nombre |
|---|---|
| p_{j−1} et p_j dans le même anneau | 88/300 |
| p_j et p_{j+1} dans le même anneau | 95/300 |
| V (rayon du haut, référence p_{j−1}) faux ⇔ p_{j−1} et p_j dans le même anneau | 300/300 |
| V (rayon du bas, référence p_{j+1}) vrai ⇔ p_j et p_{j+1} dans le même anneau | 300/300 |
| L (rayon du bas, référence p_{j+1}) vrai ⇔ p_j et p_{j+1} dans des anneaux différents | 300/300 |
| anneau de la seconde Tour (référence p_j) = anneau de la première Tour (référence p_j) | 300/300 |

Exemples (référence p_j, rayons du bas et du haut de la seconde Tour ; référence p_{j+1}, rayon du bas) :

| j | T | p_{j−1} | p_j | p_{j+1} | C_k(p_j) | C_{k+1}(p_j) | C_k(p_{j+1}) | même anneau p_j, p_{j+1} |
|---|---|---|---|---|---|---|---|---|
| 1 | 14.135 | 2 | 3 | 5 | 2.711 | 3.385 | 4.228 | non |
| 2 | 21.022 | 3 | 5 | 7 | 4.796 | 5.569 | 6.467 | non |
| 3 | 25.011 | 5 | 7 | 11 | 6.174 | 7.001 | 10.204 | non |
| 15 | 65.113 | 47 | 53 | 59 | 51.015 | 53.537 | 58.961 | non |
| 19 | 75.705 | 67 | 71 | 73 | 70.347 | 73.328 | 70.347 | oui |
| 20 | 77.145 | 71 | 73 | 79 | 70.491 | 73.421 | 76.472 | non |
| 26 | 92.492 | 101 | 103 | 107 | 99.718 | 103.163 | 106.727 | non |
| 50 | 143.112 | 229 | 233 | 239 | 228.856 | 233.935 | 233.935 | non |
| 100 | 236.524 | 541 | 547 | 557 | 545.910 | 553.209 | 553.209 | non |
| 200 | 396.382 | 1223 | 1229 | 1231 | 1228.178 | 1237.951 | 1228.178 | oui |
| 300 | 541.847 | 1987 | 1993 | 1997 | 1983.038 | 1994.569 | 1994.569 | non |

## B. β = 0.8 : première Tour côté 0.2, seconde Tour côté 0.8 (même hauteur)

Première Tour (côté 0.2, pivot p_min(z) = p_j) : R₁ = p_min(z) ≤ C⁺ : 300/300.

### B.1 Toutes les situations de la seconde Tour (300 hauteurs)

| référence de l'anneau | contact terminal | V : terminal < p_min(z) | L : Occ(z*) ≤ terminal | R₁* : p_min(z*) ≤ terminal | V ∧ L | V ∧ L ∧ R₁* |
|---|---|---|---|---|---|---|
| Occ(z) = p_{j−1} (précédent, 3ac8def5) | rayon du haut C_{k+1} | 212/300 | 88/300 | 15/300 | 0/300 | 0/300 |
| Occ(z) = p_{j−1} (précédent, 3ac8def5) | rayon du bas C_k | 300/300 | 0/300 | 0/300 | 0/300 | 0/300 |
| p_min(z) = Occ(z*) = p_j (pivot commun, maîtres) | rayon du haut C_{k+1} | 0/300 | 300/300 | 95/300 | 0/300 | 0/300 |
| p_min(z) = Occ(z*) = p_j (pivot commun, maîtres) | rayon du bas C_k | 300/300 | 0/300 | 0/300 | 0/300 | 0/300 |
| p_min(z*) = p_{j+1} (événement propre EV+1) | rayon du haut C_{k+1} | 0/300 | 300/300 | 300/300 | 0/300 | 0/300 |
| p_min(z*) = p_{j+1} (événement propre EV+1) | rayon du bas C_k | 95/300 | 205/300 | 0/300 | 0/300 | 0/300 |

### B.2 Position des trois premiers dans les anneaux de la seconde Tour

| fait (300 hauteurs) | nombre |
|---|---|
| p_{j−1} et p_j dans le même anneau | 88/300 |
| p_j et p_{j+1} dans le même anneau | 95/300 |
| V (rayon du haut, référence p_{j−1}) faux ⇔ p_{j−1} et p_j dans le même anneau | 300/300 |
| V (rayon du bas, référence p_{j+1}) vrai ⇔ p_j et p_{j+1} dans le même anneau | 300/300 |
| L (rayon du bas, référence p_{j+1}) vrai ⇔ p_j et p_{j+1} dans des anneaux différents | 300/300 |
| anneau de la seconde Tour (référence p_j) = anneau de la première Tour (référence p_j) | 299/300 |

Exemples (référence p_j, rayons du bas et du haut de la seconde Tour ; référence p_{j+1}, rayon du bas) :

| j | T | p_{j−1} | p_j | p_{j+1} | C_k(p_j) | C_{k+1}(p_j) | C_k(p_{j+1}) | même anneau p_j, p_{j+1} |
|---|---|---|---|---|---|---|---|---|
| 1 | 14.135 | 2 | 3 | 5 | 2.708 | 3.382 | 4.224 | non |
| 2 | 21.022 | 3 | 5 | 7 | 4.794 | 5.567 | 6.464 | non |
| 3 | 25.011 | 5 | 7 | 11 | 6.998 | 7.935 | 10.201 | non |
| 15 | 65.113 | 47 | 53 | 59 | 51.013 | 53.534 | 58.958 | non |
| 19 | 75.705 | 67 | 71 | 73 | 70.345 | 73.325 | 70.345 | oui |
| 20 | 77.145 | 71 | 73 | 79 | 70.489 | 73.418 | 76.470 | non |
| 26 | 92.492 | 101 | 103 | 107 | 99.715 | 103.160 | 106.724 | non |
| 50 | 143.112 | 229 | 233 | 239 | 228.854 | 233.933 | 233.933 | non |
| 100 | 236.524 | 541 | 547 | 557 | 545.908 | 553.208 | 553.208 | non |
| 200 | 396.382 | 1223 | 1229 | 1231 | 1228.176 | 1237.949 | 1228.176 | oui |
| 300 | 541.847 | 1987 | 1993 | 1997 | 1983.037 | 1994.567 | 1994.567 | non |

## C. Lecture

- Les deux zéros descendants (β, −T) et (1−β, −T) n'ont aucun événement d'arrêt depuis leur origine : leurs rayons sont ceux des zéros montants parcourus à rebours. Le seul événement d'arrêt disponible à la seconde Tour est celui de la règle montante sur une référence ; le sens de parcours ne décide que du rôle des deux rayons de l'anneau atteint.
- Pour chaque référence, V (terminal sous p_min(z)) et L (Occ(z*) = p_min(z) atteint) sont exclusifs : V ∧ L = 0/300 dans les six situations, quel que soit β. C'est l'arithmétique Occ(z*) ≤ terminal < p_min(z) ≤ Occ(z*), pas un résultat sur les Tours.
- Référence p_j (pivot commun) : rayon du haut → L vrai partout, V faux partout (même anneau que la première Tour) ; rayon du bas → V vrai partout, L faux partout (automatique).
- Référence p_{j+1} (événement propre EV+1) : rayon du haut → L et R₁* vrais partout, V faux partout ; rayon du bas → V vrai exactement quand p_j et p_{j+1} sont dans le même anneau (le rayon du bas est alors sous les deux), L vrai exactement quand ils sont dans des anneaux différents.
- Référence p_{j−1} (précédent) : rayon du haut → V vrai exactement quand p_{j−1} et p_j sont dans des anneaux différents (E084-bis 220/299, E085 212/300) ; rayon du bas → V automatique.
- Aucune des situations ne produit les deux constats de la collision sur le même contact ; le choix de la référence et du rayon ne déplace que la frontière entre V et L, jamais leur conjonction.

Rien n'est installé ; aucun maître n'est modifié ; RH_FOUND = FALSE.
