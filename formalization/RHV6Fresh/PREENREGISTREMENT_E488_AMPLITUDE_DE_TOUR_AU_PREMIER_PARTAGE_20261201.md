# Pré-enregistrement E488 : l'amplitude de la Tour miroir contre le plafond, au premier partagé et dans la fenêtre d'Alpöge (2026-12-01)

Écrit avant compilation. Direction confirmée par l'auteur (2026-12-01) : faire entrer une quantité de Tour du
porteur dans la comparaison, au premier partagé `M_n = p_{n+1}`. Consigne du même jour : mêmes tailles de fenêtres
que la preuve externe (`[t, t²]` en échelle logarithmique, `t = 10⁶ log x`, voir E487).

Inventaire préalable (lecture seule) : l'amplitude exacte du terme d'une Tour dans notre somme lissée est compilée
(`norm_residueTerm_eq` : `‖terme‖ = poids · x^{β}`, poids `= m/(‖ρ‖‖ρ+1‖)`) ; l'identité « somme = terme d'un membre
+ les autres » est compilée (`imposed_contribution_eq`) ; aucune borne ne relie à ce jour la somme à une quantité
de Tour au premier partagé (Q475 ouverte).

Lieu : `formalization/RHClosure/Bridge/StepN.lean` (Lean v4.35.0), importe `Bridge.StepL` et `Bridge.StepK`.
Notations : `ρ'` le zéro miroir du porteur, `δ = C.radialShift`, `w` son poids, `A(x)` notre reste lissé
(`smoothedRemainder`), `autres(x) = A(x) − terme de ρ'` (`othersSum`).

| # | Énoncé visé | Source | Réussite |
|---|---|---|---|
| N1 amplitude exacte au premier partagé | `‖terme de ρ' en M_n‖ = w · M_n^{1/2+δ}`, avec `w > 0` | nous (`norm_residueTerm_eq`, `mirror_radial_eq`) | compilé, sans le théorème externe |
| N2 amplitude contre plafond | si `‖A(x)‖ ≤ K x^{θ}` en un `x > 1`, alors `w x^{1/2+δ} − K x^{θ} ≤ ‖autres(x)‖` ; en particulier en `x = M_n` | nous (`imposed_contribution_eq`, inégalité triangulaire) | compilé, sans le théorème externe |
| N3 au premier partagé, avec le plafond | avec F1 (`θ = 1/2 + δ/2`, constante `K`) : `w M_n^{1/2+δ} − K M_n^{1/2+δ/2} ≤ ‖autres(M_n)‖`, et de même à toute rencontre `M_k` | N2 et F1 (théorème externe) | compilé |
| N4 seuil explicite | pour tout `x > 1` avec `2K ≤ w x^{δ/2}` : `(w/2) x^{1/2+δ} ≤ ‖autres(x)‖` | N3, algèbre | compilé |
| N5 phase dans la fenêtre d'Alpöge | pour `T > 0`, `φ` réel et `t` avec `2π ≤ T (t² − t)` : il existe `u ∈ [t, t²]` avec `cos(T u − φ) = 1` ; donc, pour tout rang `n` assez grand, un tel `u` dans `[t_n, t_n²]`, `t_n = 10⁶ log M_n`, pour la hauteur `T` du miroir du porteur | nous ; taille de fenêtre : la leur | compilé |
| N6 indépendance | N1, N2, N5 ne dépendent ni de `New.grh` ni de `riemannHypothesis` | contrôle sur la fermeture des constantes | passé |

Règles de lecture, écrites d'avance :

* N1 à N4 sont des inégalités au premier partagé entre trois objets : l'amplitude de la Tour miroir (exacte),
  le plafond de la somme, et le reste de la somme. **Aucune contradiction n'y est tirée au premier partagé** :
  la contradiction reste celle d'E486 (non localisée au premier partagé). Aucune borne supérieure indépendante sur
  `autres` n'est visée ; l'énoncé ne dit pas que quelque chose « manque ».
* N3 et N4 appellent le théorème final externe par F1 ; sous ce théorème il n'existe aucun porteur, donc N3 et N4
  sont vrais par vacuité pour un porteur réel. Leur contenu utile est N2, qui ne l'appelle pas.
* N5 ne porte que sur la phase d'une Tour ; il ne dit rien de la somme. La fenêtre de dépassement n'est pas dans
  le code externe : c'est notre lecture de la phase dans leur taille de fenêtre.
* Deux essais de compilation au plus.
