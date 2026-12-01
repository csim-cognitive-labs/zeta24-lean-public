# Pré-enregistrement E486 : plafond du reste brut aux rencontres à l'exposant `1/2 + ε` (2026-12-01)

Écrit avant toute compilation. Suite d'E485, dont la collision brute à la rencontre ne couvrait que les miroirs à
droite de `3/4`. But : le plafond `|ψ(E) − E| ≤ C E^{1/2+ε}` des deux côtés de toute rencontre brute, pour que
plafond et dépassement se heurtent sur la même quantité, au même point, pour **tout** porteur OFF.

Chemin : pas de formule explicite tronquée. On part de la formule explicite **lissée** déjà compilée
(`channel_eq_arithmetic`), on la différencie terme à terme sur les zéros, et on majore chaque terme par le minimum
de deux bornes, interpolé : `min(a/|ρ|, b/|ρ|²) ≤ a^{1−s} b^s / |ρ|^{1+s}`. La somme sur les zéros demande la
sommabilité de `m(ρ)/|ρ|^{1+s}`, absente de la bibliothèque à ce jour (seul l'exposant 2 y est).

Inventaire préalable (lecture seule, 2026-12-01) : formule lissée sur `ExplicitIndex` présente ; sommabilité réelle
d'exposant `τ > 1` présente pour les zéros **distincts** de `ξ` (bibliothèque de Hadamard portée) ; comptage local
avec multiplicité présent (`zeta_local_zero_count`, port Zeta23) ; aucun pont de multiplicité entre `ξ` et `ζ` ;
aucune décroissance en `x` du terme des zéros triviaux.

Lieu : paquet `formalization/RHClosure` (Lean v4.35.0). Quatre modules, compilés l'un après l'autre.

| Module | Énoncé visé | Dépend du théorème externe |
|---|---|---|
| H1 `Bridge/StepH.lean` | pour tout `s > 0` : `Σ_ρ m(ρ) ‖ρ‖^{−(1+s)}` sommable sur `ExplicitIndex`. Par : sommabilité des zéros distincts de `ξ` à l'exposant `1 + s/2`, injection des zéros de `ζ`, et `m(ρ) ≤ A₀ log(‖ρ‖ + 4)` tiré du comptage local | non |
| H2 `Bridge/StepI.lean` | si tous les zéros non triviaux ont partie réelle `1/2` : pour `1 < x`, `0 < h`, `0 < s ≤ 1`, `‖(x+h)·R(x+h) − x·R(x)‖ ≤ K_s · h^{1−s} · (x+h)^{1/2+s}`, où `R` est `smoothedRemainder` ; et la décroissance `‖Σ_n` terme trivial`‖ ≤ K/x` | non (hypothèse explicite sur les zéros) |
| H3 `Bridge/StepJ.lean` | sous la même hypothèse : pour `0 < ε ≤ 1/2`, il existe `C` : `|psiRemainder N| ≤ C N^{1/2+ε}` pour tout `N ≥ 1` (pas de différence `h = ⌈√N⌉`, monotonie d'E485) | non (hypothèse explicite) |
| H4 `Bridge/StepK.lean` | avec `riemannHypothesis` : plafond brut `E^{1/2+ε}` des deux côtés de toute rencontre brute ; pour **tout** porteur OFF, une rencontre brute où le reste brut, du même côté, est sous le plafond et au-dessus ; donc aucun porteur OFF | oui |

Réussite : chaque module compile en au plus deux essais, sans `sorry` ni axiome nouveau, trois axiomes standard ;
H1 à H3 passent le contrôle d'indépendance vis-à-vis de `New.grh` et `riemannHypothesis`.

Règles de lecture, écrites d'avance :

* H3 est le théorème classique « RH entraîne `ψ(x) − x = O(x^{1/2+ε})` », ici aux entiers. Ce n'est pas un résultat
  nouveau en mathématiques ; ce qui est nouveau est sa présence dans ce dépôt et son usage à la rencontre.
* H4 appelle le théorème final externe. Son contenu logique reste « RH entraîne aucun porteur OFF ». La moitié
  dépassement (E484, F4) est à nous ; la moitié plafond vient de leur théorème.
* Si un module échoue en deux essais, l'échec est consigné avec ses erreurs exactes, les modules suivants ne sont
  pas lancés, et rien de ce module n'est publié.
* Aucune quantité de Tour (contacts, amplitude, cassure, grammaire) n'est visée ici.
