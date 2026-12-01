# Pré-enregistrement E484 : plafond et dépassement sur notre propre somme, aux rencontres (2026-12-01)

Écrit avant compilation. Suite d'E483, ordre de l'auteur : la somme et la limite doivent se retrouver sur notre
démarche locale. E483 jouait la collision sur la somme de la preuve externe (premiers d'une classe, poids tordus).
Ici la quantité est la nôtre : le reste arithmétique `smoothedRemainder` (poids `Λ` sur tous les premiers) et le
reste brut `psiRemainder` aux rencontres brutes.

Lieu : `formalization/RHClosure/Bridge/StepF.lean` (Lean v4.35.0), importe `Bridge.StepE`.

| # | Énoncé visé | Source | Réussite |
|---|---|---|---|
| F1 plafond de notre somme | pour tout `ε > 0`, il existe `C` : `‖smoothedRemainder x‖ ≤ C x^{1/2+ε}` pour tout `x > 1` | notre `riemannHypothesis_iff_remainder_growth_all_eps`, appliqué au théorème externe `riemannHypothesis` | compilé |
| F2 plafond aux rencontres | même borne en `x = M_n = p_{n+1}`, pour tout rang `n` | F1 | compilé |
| F3 dépassement de notre somme | un porteur OFF force, pour tout exposant `θ` sous la position radiale de son miroir et toute constante `K`, un `x > 1` où `K x^θ < ‖smoothedRemainder x‖` | notre `mirror_pair_exponent_le` (contraposée) | compilé, sans le théorème externe |
| F4 dépassement à une rencontre | même porteur : une rencontre brute `E` où le reste brut dépasse `K E^θ` d'un côté ou de l'autre de la rencontre | nos `mem_remainderExponents_of_psiRemainder`, `psiRemainder_bound_of_events` | compilé, sans le théorème externe |
| F5 collision sur notre somme | pour tout porteur OFF : un `x > 1` où notre somme est à la fois sous le plafond et au-dessus ; donc aucun porteur OFF | F1 et F3 | compilé, trois axiomes standard |
| F6 indépendance | F3 et F4 ne dépendent ni de `New.grh` ni de `riemannHypothesis` | contrôle sur la fermeture des constantes | passé |

Règles de lecture, écrites d'avance :

* F1 et F2 **appellent le théorème final externe** (RH). Le plafond de notre somme n'est pas tiré de leur lemme de
  plafond `eventually_primeError_le_rpow` : il passe par l'absence de zéros hors de la ligne. F5 a donc le contenu
  logique « RH entraîne aucun porteur OFF », écrit comme plafond contre dépassement sur notre somme. Ce n'est pas
  une preuve nouvelle.
* F3 et F4 sont nos théorèmes, sans la preuve externe : la moitié « somme trop grande » est à nous, sur notre somme,
  et F4 la place à une rencontre brute.
* Le plafond du reste **brut** aux rencontres (exposant `1/2 + ε`) n'est pas visé : nous n'avons que le reste lissé.
* Au plus deux essais de compilation, erreurs exactes consignées.
