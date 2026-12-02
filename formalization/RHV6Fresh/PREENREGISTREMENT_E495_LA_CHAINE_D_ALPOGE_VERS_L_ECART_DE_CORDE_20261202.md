# Pré-enregistrement E495 : la chaîne d'Alpöge avec Claude dirigée vers l'écart de corde au raccord (2026-12-02)

Écrit avant compilation. Suite d'E494 (`StepY`, `StepZ`), dépôt privé, `main` `584bd3fa`.
Paquet `formalization/RHClosure`, Lean `v4.35.0`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
Dépendance GRH : `lsernau/grh-lean`, révision `72fead102f663d5c7a407964a13dc0cf9d977207` (Levent Alpöge avec
Claude, Apache 2.0).

## Question

E494 donne le plafond de `R(M_n)`. La quantité exacte au raccord sortant est l'écart de corde (E492, T1), pour
trois rencontres consécutives `a = M_n < p = M_{n+1} < b = M_{n+2}` :

`D = [(b−p)·a·R(a) + (p−a)·b·R(b)]/(b−a) − p·R(p) = Σ_{a<ν<b} λ(ν)·K(ν)/ν − J/φ(M)`,

`J = [(b−p)·∫_a^p (t−a)/t dt + (p−a)·∫_p^b (b−t)/t dt]/(b−a)`.

La chaîne d'Alpöge avec Claude, fenêtre lointaine ancrée en chaque point, atteint-elle `D` ?

## Tracé de la chaîne vers le raccord (lecture, avant compilation)

Pour chaque échelle `x` (E494, Z1) : des données `D_x`, une seconde échelle `x₁ = e^u`, `u ∈ [t, t²]`,
`t = 10⁶·log x`, et

* (1) reste exact : `R(x) = rem_x/(a_x·T_x) + W_x`, avec `W_x = R_{N₀}(x₁) − X_x·R₁(x₁)` (égalité) ;
* (2) (⋆) : `m_x·rem_x ≤ (log b_x)²·budget_x` (inégalité, **un seul sens**) ;
* (3) fenêtre : `W_x ≤ e^{−t}` (inégalité, **un seul sens**) ;
* (4) assemblage : `R(x) ≤ x^{8ε−1/2}`.

Retour vers le raccord. `D` porte `R(a)` et `R(b)` avec un signe `+`, et `R(p)` avec un signe `−`.

* Le maillon (1) se transporte en entier : c'est une égalité, valable aux trois points. `D` s'écrit exactement
  avec les trois restes et les trois valeurs de fenêtre lointaine.
* Les maillons (2) et (3) se transportent aux deux points extérieurs `a` et `b` (signe `+`).
* Ils **ne se transportent pas** au point médian `p` (signe `−`) : il y faudrait `rem_p` et `W_p` minorés.
  La chaîne ne donne aucune minoration : (⋆) vient d'un covolume borné des deux côtés, ce qui majore `rem` ;
  la fenêtre majore `W`.

Attendu : la chaîne donne un plafond de `R` en chaque point, donc une majoration de `p·R(p) + (somme en tente)`
(c'est E491, Q2). Elle ne majore pas `D`. **Chaînon manquant attendu : un plancher de `R` au point médian**,
c'est-à-dire une inégalité (⋆) en sens inverse. Le seul plancher disponible sans hypothèse est le plancher
trivial `R(x) ≥ −log x/φ(M) − c`, qui vient de `λ ≥ 0`.

Où la Tour (le terme d'un zéro) peut entrer. Dans leur chaîne, les zéros ne figurent que dans `isPolar_primeError`
(résidu de la transformée de Laplace de `R(e^v)` en `ρ` : `m(ρ)/(φ(M)·ρ(1−ρ))`). Cet énoncé sert à deux endroits :
la fenêtre (3), qui n'en utilise que l'absence de pôle près de `Re s ≥ 1`, et Landau, qui lit le résidu. Les
maillons (1), (2), (4) ne voient aucun zéro. Le premier maillon où la structure de la Tour figure dans une
égalité est donc l'hypothèse `IsPolar` de la fenêtre ; la fenêtre elle-même ne lit pas ce résidu. L'information
de la fenêtre lointaine (`W_x ≤ e^{−t}` en un point `u` non précisé) est une information de valeur, sans contenu
de Tour ; elle revient au raccord par (1), avec le même contrôle, aux points de signe `+` seulement.

Dépendance à `M_n`. Les maillons (1) à (4) valent pour toute échelle `x` assez grande. La rencontre n'entre que
par le coin de la somme : le terme `ν = p` de la somme en tente, `λ(p)/p·(p−a)(b−p)/(b−a)` (E491).

Déplacement de contour (E493, L1') : non engagé. La chaîne ne passe par aucune somme sur les zéros.

## Énoncés visés

`StepAA.lean` (imports `Bridge.StepT`, `Bridge.StepZ`).

| # | Déclaration | Énoncé | Réussite |
|---|---|---|---|
| AA1 | `primeError_floor` | pour `x > 0` : `−log x/φ(M) − c ≤ R_M(x)`, `c = Re logDerivMean(1)` | compilé |
| AA2 | `chord_gap_le_of_ceilings_and_floor` | réels, `0 < a < p < b`, `R_a ≤ B_a`, `R_b ≤ B_b`, `−C ≤ R_p` ⟹ `[(b−p)·a·R_a + (p−a)·b·R_b]/(b−a) − p·R_p ≤ [(b−p)·a·B_a + (p−a)·b·B_b]/(b−a) + p·C` | compilé |
| AA3 | `two_scale_split` | pour tout `x` assez grand, il existe des données `D`, `D.x = x`, `log x₁ ∈ [t, t²]`, avec `R_{N₀}(x) = rem/(a·#épaisses) + W` (égalité), `W ≤ e^{−t}`, et (⋆) | compilé |
| AA4 | `junction_two_scale_exact` | il existe `x₀ > 0` tel que pour tous `x₀ ≤ a < x < b` : il existe trois jeux de données en `a`, `x`, `b` avec `Σ_{a<ν<b} λ(ν)·K(ν)/ν − J/φ(N₀) = [(b−x)·a·(ρ_a + W_a) + (x−a)·b·(ρ_b + W_b)]/(b−a) − x·(ρ_x + W_x)` (égalité, `ρ = rem/(a·#épaisses)`), et, aux deux points extérieurs seulement, la fenêtre et (⋆) | compilé |

`StepAB.lean` (import `Bridge.StepAA`).

| # | Déclaration | Énoncé | Réussite |
|---|---|---|---|
| AB1 | `chord_gap_bracket_at_meetings` | pour tout `n` assez grand, `a = M_n`, `p = M_{n+1}`, `b = M_{n+2}`, `θ = 8ε − 1/2` : `λ(p)/p·(p−a)(b−p)/(b−a) − J/φ(N₀) ≤ D ≤ [(b−p)·a·a^θ + (p−a)·b·b^θ]/(b−a) + p·(log p/φ(N₀) + c)` | compilé |
| AB2 | tous | aucun énoncé ne dépend de `New.grh`, `riemannHypothesis`, `RiemannHypothesis` | `assert_avoids` passé |

Au plus deux essais de compilation par fichier. Un énoncé qui bloque au second essai est retiré et consigné non
compilé avec ses erreurs.

## Règles de lecture, écrites d'avance

* AA4 est le résultat qui prolonge E494 : l'écart de corde exact d'E492 écrit avec les trois restes et les trois
  valeurs de fenêtre lointaine. C'est une égalité. Les inégalités de la chaîne n'y figurent qu'en `a` et en `b`.
* AB1 encadre `D`. La borne inférieure vient des premiers seuls (convexité, E491, E492). La borne supérieure
  utilise le plafond aux deux points extérieurs et le plancher **trivial** au point médian. Elle est de l'ordre
  de `p·log p/φ`, très au-dessus de la borne inférieure : l'écart entre les deux mesure exactement ce que la
  chaîne ne donne pas.
* Le chaînon manquant, s'il se confirme, est un plancher de `R` au point médian. E495 ne le démontre pas et ne
  le suppose pas.
* Aucun énoncé ne parle des zéros. Aucune contradiction n'est visée. Landau n'est pas invoqué.
* Le plafond aux points extérieurs est obtenu par E494 (Z3), donc par les maillons externes (1), (2), (3).
* L'hypothèse de Riemann n'est pas démontrée par ce travail.
