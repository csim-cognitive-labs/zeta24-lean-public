# Pré-enregistrement E489 : l'argument d'Alpöge et Claude rejoué sur leurs sommes et leurs fenêtres, à l'échelle de nos rencontres (2026-12-01)

Écrit avant compilation. Question à trancher : peut-on reproduire l'argument d'Alpöge avec Claude, sur leur somme
pondérée et leurs fenêtres, en prenant nos rencontres `M_n = p_{n+1}` comme échelles de départ ?

Lieu : paquet `formalization/RHClosure` (Lean v4.35.0), fichier `Bridge/StepO.lean`, importe `Bridge.StepN`.
La preuve externe (`lsernau/grh-lean`, Apache 2.0) reste une dépendance. Le théorème terminal `New.grh`,
`riemannHypothesis` et `RiemannHypothesis` ne sont pas appelés (contrôle `assert_avoids` sur chaque énoncé).

## Lecture de la chaîne, avant compilation

Quantité : `R_M(x) = primeError d M x = Σ_{ν ≤ x} λ(ν)(1/ν − 1/x) − log x/φ(M) − Re logDerivMean(1)`, poids
`λ(ν) = Λ(ν)(1 − (ν/d))` pour `ν ≡ 1 mod M`, `0` sinon ; `d` premier de la classe `9240q − 1 mod 18480q`.

| Maillon | Déclaration | Quantificateurs | Sens |
|---|---|---|---|
| données | `exists_data` | pour tout `x` assez grand, il existe `D` avec `D.x = x`, `log x₁ = x^{ε/6} ≥ (10⁶ log x)²` | existence |
| fenêtre | `IsPolar.exists_window_sub_mul_le` | pour tout `t` assez grand, pour tout `X ∈ [0, e^t]`, il existe `u ∈ [t, t²]` | `R_{N₀}(e^u) − X·R₁(e^u) ≤ e^{−t}` |
| inégalité (⋆) | `star_inequality` | pour toutes données | `m·reste ≤ (log b)²·budget` |
| identité | `remainder_eq` | pour toutes données | `R_{N₀}(x) = m·reste/(m·a·#épais) + (R_{N₀}(x₁) − X·R₁(x₁))` |
| plafond | `eventually_primeError_le_rpow` | pour tout `x` assez grand | `R_{N₀}(x) ≤ x^{8ε−1/2}` |
| critère | `IsPolar.landau`, `entireL_ne_zero_of_primeError_le` | hypothèse : pour tout `v` assez grand, `E(v) ≤ e^{(β−1)v}` | aucun zéro à droite de `β` |

La fenêtre du lemme importé est `[t, t²]` en échelle logarithmique, `t = 10⁶ log x`. Elle porte sur la **seconde
échelle** `x₁ = e^u` ; la conclusion du plafond porte sur l'échelle de **base** `x`. Le critère en prose
(« fenêtre `[Y, Y^{3/2}]` », E480/E481) n'est pas dans leur code.

## Énoncés visés

| # | Énoncé | Source | Réussite |
|---|---|---|---|
| O1 plafond avec témoin de fenêtre | pour tout `x` assez grand : il existe `X ∈ [0, e^t]` et `u ∈ [t, t²]`, `t = 10⁶ log x`, avec `W := R_{N₀}(e^u) − X·R₁(e^u) ≤ e^{−t}` **et** `R_{N₀}(x) − W + e^{−t} ≤ x^{8ε−1/2}` | leur preuve du plafond, rejouée en gardant le témoin | compilé |
| O2 aux rencontres, valeur au premier partagé | O1 en `x = M_n`, `t = t_n` : même `u` pour la fenêtre et pour le plafond en `M_n` | O1 et `meetings_tendsto` | compilé |
| O3 transfert | pour `0 < x ≤ y` : `R_M(x) ≤ R_M(y) + log(y/x)/φ(M)` | nous, sur `primeError_eq_sum` et `λ ≥ 0` | compilé |
| O4 terme propre | le terme `ν = M_n` de la somme en `x = M_n` est nul (noyau `M_n/ν − 1`) | nous | compilé |
| O5 des rencontres à toute échelle | si, pour chaque `d` de la classe, `R(M_n) ≤ M_n^{β−1}` pour tout `n` assez grand, **et si** `log(M_{n+1}/M_n) ≤ M_{n+1}^{β−1}` pour tout `n` assez grand, alors pour tout `β' > β` : `R(x) ≤ x^{β'−1}` pour tout `x` assez grand | O3 ; l'hypothèse sur les écarts est un argument du théorème, non admise | compilé |
| O6 critère depuis les rencontres | sous les deux hypothèses d'O5 et `1/2 < β'` : aucun zéro de `entireL χ` à droite de `β'` | O5 et leur critère | compilé |
| O7 indépendance | O1 à O6 ne dépendent ni de `New.grh`, ni de `riemannHypothesis`, ni de `RiemannHypothesis` | fermeture des constantes | passé |

## Règles de lecture, écrites d'avance

* Prévision : le plafond se rejoue en entier aux rencontres (les maillons « données » à « plafond » valent à toute
  échelle assez grande). Le témoin `u` de la fenêtre n'a pas à être une rencontre et rien ne permet de le choisir
  parmi elles.
* Prévision : le premier maillon qui échoue à la spécialisation est l'hypothèse `hw` de `IsPolar.landau`
  (« pour tout `v` assez grand »), reprise dans `h` de `entireL_ne_zero_of_primeError_le`. Un plafond aux seules
  rencontres ne la fournit pas.
* O5 nomme le lemme manquant : une borne sur l'écart logarithmique entre rencontres consécutives, d'exposant `β − 1`.
  Je ne prétends pas qu'il soit minimal ; je dis qu'il suffit. Pour `β` proche de `1/2` il n'est pas connu sans
  hypothèse (meilleur exposant connu : `0,525`, Baker–Harman–Pintz, non formalisé ici).
* O6 est un énoncé conditionnel ; il ne prouve rien de plus que leur théorème, qui a le plafond à toute échelle.
* La somme reste la leur (poids `λ`). Aucun passage à notre somme : le terme de torsion `Σ Λ(ν)(ν/d)(x/ν − 1)` n'est
  pas contrôlé. La Tour (E488) n'entre dans aucun maillon de leur chaîne.
* Au plus deux essais de compilation. Tout échec est consigné avec ses erreurs exactes.
