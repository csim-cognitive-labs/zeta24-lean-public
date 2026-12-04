# Pré-enregistrement E498 : l'étape 4 au raccord sortant, sans le code d'Alpöge, avec sa méthode (2026-12-03)

Écrit avant compilation. Suite d'E497, dépôt privé, `main` `33cd75cd`.
Paquet `formalization/RHClosure`, Lean `v4.35.0`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
Dépendance GRH : `lsernau/grh-lean`, révision `72fead102f663d5c7a407964a13dc0cf9d977207` (Levent Alpöge avec
Claude, Apache 2.0).

## Ordre de l'auteur

1. Le résultat d'Alpöge avec Claude n'est pas contesté. Le plafond existe. E497 (AF4, AF5) le place à chaque
   rencontre et au raccord sortant du porteur OFF.
2. Viser l'étape 4 seule : ce qu'un porteur OFF impose à la somme totale au premier partagé de son raccord
   sortant, mêmes poids, même centrage que la borne.
3. Démontrer sans le code d'Alpöge, avec sa méthode.

## Lecture, avant compilation

La somme, écrite sur sa définition : `R(x) = Σ_{ν≤x} λ(ν)·(1/ν − 1/x) − log x/φ(M) − κ`.
Le poids `(1/ν − 1/x)` s'annule en `ν = x`. `R` est continue. Sa pente change à chaque point `ν` où `λ(ν) ≠ 0`.

**Quantité qui porte la contradiction.** Soit `p ≤ x` sans poids de la classe dans `]p, x]`. Alors, exactement,

`R(x) = R(p) + (1 − p/x)·S₁(p) − log(x/p)/φ(M)`, avec `S₁(p) = (Σ_{ν≤p} λ(ν))/p = lambdaSum 1 p`.

Avec `log(x/p) ≥ 1 − p/x` :

`R(x) ≤ R(p) + (1 − p/x)·(S₁(p) − 1/φ(M))`.

Le second membre ne contient que deux nombres lus au raccord `p` : la valeur `R(p)` et la pente sortante
`S₁(p) − 1/φ(M)`. Tout dépassement à une échelle `x` de la cellule est donc porté par ces deux nombres.
C'est ici que le fait que `p` soit le dernier point de poids avant `x` est indispensable : sans lui, la formule
reçoit un terme `Σ_{p<ν≤x} λ(ν)(1/ν − 1/x)` de plus.

**Deux inégalités à comparer au raccord.**

* plafond (E497) : `R(p) ≤ C·p^θ` et `R(x) ≤ C·x^θ` ;
* dépassement (étape 4) : `R(p) + (1 − p/x)·(S₁(p) − 1/φ(M)) > C·x^θ`.

Elles se contredisent à l'échelle `x`. Elles ne se contredisent pas sur la seule valeur `R(p)` : la pente
sortante n'a pas de plafond dans la chaîne. Attendu : la contradiction se lit au raccord sur le couple
(valeur, pente sortante), pas sur la valeur seule.

**Sans le code d'Alpöge.** L'étape 4 de sa méthode est le critère de Landau : une transformée de Laplace d'une
fonction positive a une singularité réelle à son abscisse de convergence. Mathlib ne le contient pas. E498 tente
de le démontrer dans un module qui n'importe que Mathlib (`StepAH`).

Ce qui reste hors de portée de ce pré-enregistrement : l'inégalité (⋆) (étape 3) sans leur code. Leur paquet
compte 112 827 lignes de Lean. E498 ne la redémontre pas.

## Énoncés visés

`StepAG.lean` (import `Bridge.StepAF`).

| # | Déclaration | Énoncé | Réussite |
|---|---|---|---|
| AG1 | `primeError_exact_from_junction` | `0 < p ≤ x`, `λ(ν) = 0` pour tout entier `ν` avec `p < ν ≤ x` ⟹ `primeError d M x = primeError d M p + (1 − p/x)·lambdaSum d M 1 p − log(x/p)/φ(M)` | compilé |
| AG2 | `primeError_le_junction_value_and_slope` | mêmes hypothèses ⟹ `primeError d M x ≤ primeError d M p + (1 − p/x)·(lambdaSum d M 1 p − 1/φ(M))` | compilé |
| AG3 | `excess_carried_by_junction` | mêmes hypothèses, `B < primeError d M x` ⟹ `B < primeError d M p + (1 − p/x)·(lambdaSum d M 1 p − 1/φ(M))` | compilé |
| AG4 | `offCarrier_forces_excess_beyond_junction` | pour tout porteur OFF `K`, il existe `θ < 0` et un premier `d` de la classe (`q = 1`) tels que pour tous `C > 0` et `X` réels il existe `x ≥ X` avec `C·x^θ < primeError d 18480 x` | compilé |

AG1 à AG3 : définitions externes dépliées, aucun théorème externe sauf, au besoin, `primeError_eq_sum`.
AG4 : dépend du critère de Landau externe (`not_classCeiling_of_zero`). Il ne doit utiliser ni
`no_off_carrier_by_own_assembly`, ni `riemannHypothesis_by_own_assembly`, ni `New.grh` (`assert_avoids`).

`StepAH.lean` (import `Mathlib` seul, aucun import du paquet externe ni de `Bridge`).

| # | Déclaration | Énoncé | Réussite |
|---|---|---|---|
| AH1 | `landau_one_sided` | `g : ℝ → ℝ` mesurable, `g ≥ 0`, `a ≤ c`, `v ↦ g(v)·e^{−σv}` intégrable sur `]0,∞[` pour tout réel `σ > c`, `G : ℂ → ℂ` analytique en tout réel `σ > a`, `G(σ) = ∫ g(v)·e^{−σv}` pour tout réel `σ > c` ⟹ `v ↦ g(v)·e^{−σv}` intégrable sur `]0,∞[` pour tout réel `σ > a` | compilé |

Contrôles : `#print axioms` sur tous ; `assert_avoids` AG1–AG3 contre
`New.grh riemannHypothesis eventually_primeError_le_rpow IsPolar.landau` ; AG4 contre
`New.grh riemannHypothesis eventually_primeError_le_rpow RHClosure.no_off_carrier_by_own_assembly RHClosure.riemannHypothesis_by_own_assembly`.
`StepAH` n'importe pas le paquet externe : aucun contrôle de dépendance n'y est nécessaire.

Au plus deux essais de compilation par module. Un énoncé qui bloque au second essai est retiré et consigné non
compilé avec ses erreurs.

## Règles de lecture, écrites d'avance

* AG1 à AG3 donnent la forme de l'étape 4 au raccord. Ils ne contiennent aucun zéro.
* AG4 localise le dépassement au-delà de toute échelle, donc au-delà du raccord sortant du porteur. Il passe par
  le Landau externe. Ce n'est pas l'étape 4 sans leur code.
* AH1, s'il compile, est le critère de Landau par notre propre preuve. Il ne suffit pas à lui seul : il faut
  encore la structure polaire de la somme (le résidu au zéro), aujourd'hui `isPolar_primeError`, externe.
* Si AH1 ne compile pas en deux essais : consigné non compilé, erreurs jointes, découpage proposé pour E499.
* Le plafond (étapes 1 à 3) reste celui d'E494–E497 et dépend de (⋆), externe. Fermeture indépendante : non
  obtenue par E498, quel que soit le résultat.
* L'hypothèse de Riemann n'est pas démontrée par ce travail. La preuve est de Levent Alpöge avec Claude.
