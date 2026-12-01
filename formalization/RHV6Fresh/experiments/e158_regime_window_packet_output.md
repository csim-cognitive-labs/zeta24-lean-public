# E158 — fenêtre minimale de changement de régime : paquet complet ON contre V-H-V synthétique

Zéros d'Odlyzko 1..5000 (tous en ligne) ; premiers <= 1e7 ; reste exact lu sur psi, sans troncature spectrale.

## A. Longueurs structurelles (dérivées, pas choisies)

| fenêtre | membres | passages | premiers partagés (un par passage, consécutifs) | écarts entre eux |
|---|---|---|---|---|
| cellule a → e → l → b (a, b engagés ou non) | 4 | 3 | 3 | 2 |
| + premier de a (événement d'entrée) | 4 | 3 | 4 (occurrence de a incluse) | 3 |
| pré-ON vertical engagé + cellule + post-ON vertical engagé | 6 | 5 | 5 | 4 |

Le schéma « pré-ON | entrée | horizontal | sortie | post-ON » a cinq passages, six membres. Six passages ne sortent
d'aucune contrainte compilée ; deux changements d'état mod 6 tiennent dans deux écarts, donc dans la cellule seule.

## B. La charge sur les mots premiers réels (triples consécutifs, p <= 1e7)

- triples : 664576 ; base > 1 (charge amplifiante pour d > 0) : 0.5159 ; égalité : 0 (compilé)
- base > 1 ⟺ g' M₁ < g M₂ : vérifié sur 1.000000 des triples
- g' <= g ⟹ base > 1 : 1.000000 ; g' > g et base > 1 : 0 triples
- |log base| / (somme des écarts relatifs) : max 0.9733 (borne compilée <= 1)
- M₂ ∈ [1e+02, 1e+03[ : médiane |log base| = 7.09e-03, soit |log charge| ≈ 7.09e-04 à d = 0,1
- M₂ ∈ [1e+04, 1e+05[ : médiane |log base| = 1.37e-04, soit |log charge| ≈ 1.37e-05 à d = 0,1
- M₂ ∈ [1e+06, 1e+07[ : médiane |log base| = 1.97e-06, soit |log charge| ≈ 1.97e-07 à d = 0,1

Signe par couple de classes (canaux) :

| classes (g, g') | effectif | fraction base > 1 |
|---|---|---|
| (0, 0) | 116160 | 0.5926 |
| (0, 2) | 84933 | 0.5684 |
| (0, 4) | 84915 | 0.6134 |
| (2, 0) | 84916 | 0.4258 |
| (2, 2) | 1 | 1.0000 |
| (2, 4) | 104368 | 0.4078 |
| (4, 0) | 84933 | 0.3877 |
| (4, 2) | 104350 | 0.5940 |
| (4, 4) | 0 | nan |

## C. Lecture côté premier d'une cellule synthétique

Fenêtre au rang n : six membres n−1..n+4 ; e, l = n+1, n+2 remplacés par la paire 1/2 ∓ d à la hauteur moyenne T_c.
Défaut de la formule explicite (côté premier inchangé) : Δ = Δ_fusion (double en ligne à T_c moins les deux membres
réels) + Δ_prof (paire à profondeur d moins double en ligne). Rapporté au reste exact des autres Tours,
R_hors = R_exact + termes des deux membres réels.

| n | T_c | x = mot (5 premiers) : RMS Δ_fusion / RMS R_hors | RMS Δ_prof(d=0,1) / RMS R_hors | Δ_prof(0,02)/Δ_prof(0,01) | horizon d=0,1 (x où |Δ_prof| > RMS R_hors local) |
|---|---|---|---|---|---|
| 20 | 81.12 | 0.080 | 8.00e-03 | 4.002 | > 1e7 |
| 100 | 238.66 | 0.009 | 9.11e-03 | 4.004 | > 1e7 |
| 500 | 813.41 | 0.016 | 1.11e-02 | 4.007 | > 1e7 |
| 1000 | 1421.13 | 0.000 | 7.22e-03 | 4.008 | > 1e7 |
| 2000 | 2516.86 | 0.046 | 1.23e-02 | 4.010 | > 1e7 |
| 4000 | 4507.98 | 0.006 | 2.12e-03 | 4.011 | > 1e7 |

Δ_prof(0,02)/Δ_prof(0,01) ≈ 4 : la profondeur n'entre qu'à l'ordre deux (parité compilée).

Horizon à n = 20 (T_c ≈ 81) pour des profondeurs plus grandes (premier x <= 1e7 où |Δ_prof| dépasse le RMS local du reste) :

- d = 0.2 : x ≈ 8.31e+04 ; premiers du mot ≈ 71..89
- d = 0.3 : x ≈ 3.10e+03 ; premiers du mot ≈ 71..89
- d = 0.4 : x ≈ 3.66e+02 ; premiers du mot ≈ 71..89

## D. Fonctionnelles orientées par le mot : exposant en d

Pour chaque fenêtre, orientation ε_i = signe de la différence seconde du mot (celle de la charge) ; fonctionnelle
côté premier F(d) = Σ_i ε_i Δ(x_i) sur les 5 premiers du mot ; lecture individuelle C(d) = log de la charge.

| n | pente log|F(d) − F(0)| / log d | pente log|C(d)| / log d |
|---|---|---|
| 100 | 2.001 | 1.000 |
| 1000 | 2.002 | 1.000 |
| 4000 | 2.002 | 1.000 |

## E. Relations vraies dans toutes les fenêtres ON, violées dans V-H-V

| relation | ON (5000 membres) | V-H-V | ordre en d | statut |
|---|---|---|---|---|
| un membre par hauteur (écarts de hauteur > 0) | min écart 0.0433 | écart nul au centre | 0 | certificat (comptage) |
| charge des trois transports = 1 | exacte (d = 0) | ≠ 1, signe fixé par le mot | 1 | certificat, d·écart relatif |
| lectures d'amplitude plates | exactes | (q/p)^{±d} | 1 | certificat |
| formule explicite (côté premier = somme des Tours) | exacte | violée : fusion 0.01, profondeur 8.6e-03 × reste | 2 | identité globale (unicité spectrale) |

Lecture : toutes les relations violées à l'ordre 1 en d sont des lectures individuelles des Tours (certificats) ; le
côté premier, sur les premiers du mot comme sur toute la plage, ne voit la profondeur qu'à l'ordre 2, très en dessous
du reste des autres Tours ; il voit la fusion de hauteur, qui est le comptage. Aucune relation de fenêtre lisible
depuis les seuls premiers n'est violée à l'ordre 1.

Durée : 1.4 s
