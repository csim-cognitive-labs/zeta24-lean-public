# Pré-enregistrement E485 : plafond du reste brut aux rencontres, par différence du reste lissé (2026-12-01)

Écrit avant compilation. Suite d'E484, qui laissait un écart : la collision se jouait sur le reste lissé en un
`x > 1`, le dépassement à la rencontre portait sur le reste brut. But : plafond et dépassement sur la **même**
quantité (le reste brut `psiRemainder`) au **même** point (une rencontre brute).

Lieu : `formalization/RHClosure/Bridge/StepG.lean` (Lean v4.35.0), importe `Bridge.StepF`.

Le plafond brut d'exposant `1/2 + ε` demande une formule explicite tronquée que la bibliothèque n'a pas (elle n'a
que la formule lissée). Ce qui est visé ici est le transfert élémentaire par différence, qui perd la moitié de
l'écart à `1` : un plafond lissé d'exposant `θ` donne un plafond brut d'exposant `(1 + θ)/2`.

| # | Énoncé visé | Source | Réussite |
|---|---|---|---|
| G1 transfert | si `‖smoothedRemainder x‖ ≤ C x^θ` pour tout `x > 1`, avec `0 ≤ θ ≤ 1`, alors il existe `C'` : `|psiRemainder N| ≤ C' N^{(1+θ)/2}` pour tout entier `N ≥ 1` | nous ; monotonie (`Λ ≥ 0`), `sum_psiRemainder`, `norm_background_sub_half_le` | compilé, sans le théorème externe |
| G2 plafond brut | pour `0 < ε ≤ 1/4`, il existe `C'` : `|psiRemainder N| ≤ C' N^{3/4+ε}` pour tout `N ≥ 1` | G1 et F1 (théorème externe) | compilé |
| G3 plafond brut aux rencontres | même borne des deux côtés de toute rencontre brute `E` : en `E` et en `E − 1`, mesurée par `E^{3/4+ε}` | G2 | compilé |
| G4 collision brute à la rencontre | tout porteur OFF de décalage radial `> 1/4` donne une rencontre brute `E` où le reste brut, du même côté, est à la fois sous le plafond et au-dessus ; donc aucun tel porteur | G3 et F4 | compilé, trois axiomes standard |
| G5 indépendance | G1 ne dépend ni de `New.grh` ni de `riemannHypothesis` | contrôle sur la fermeture des constantes | passé |

Règles de lecture, écrites d'avance :

* G4 ne couvre que les porteurs dont le miroir est à droite de `3/4`. Pour un miroir entre `1/2` et `3/4`, plafond
  brut et dépassement brut ne se heurtent pas avec ce transfert. Ce n'est pas une exclusion de tous les porteurs.
* G2 à G4 appellent le théorème final externe par F1. Aucune preuve nouvelle de RH.
* Si le module ne compile pas en deux essais, l'échec est consigné avec ses erreurs exactes et rien n'est publié.
