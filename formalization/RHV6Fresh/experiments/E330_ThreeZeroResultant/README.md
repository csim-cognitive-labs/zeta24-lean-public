# E330 — Trois zéros : la résultante construit la correction de comptage

Date : 2026-10-17. Mission de l'auteur « E330 / E331 : reconstruire géométriquement la courbe des premiers par
addition exacte des oscillations des zéros ».

Références réutilisées : E163b corrigée (signaux ON), E204 et E205 (canal J, inversion de Möbius), E322 (demi-saut),
E328 (trois zéros autour de li), E329 (conventions, Odlyzko). Les scripts d'origine ne sont pas modifiés.

Exécution (8 s) :

```bash
python3 formalization/RHV6Fresh/experiments/E330_ThreeZeroResultant/e330_three_zero_resultant.py
```

Fichiers :
- `resultant_common.py` : objets et deux méthodes indépendantes ;
- `run_resultant.py` : protocole commun avec E331 ;
- sorties `E330_resultats.json`, `E330_parametres_initiaux.csv`, `E330_ecarts.csv`, `E330_journal.txt`, `E330_six_vues.png/.svg`.

## A. Les trois oscillations et leur résultante

On pose `u = log x`, `q_j(u) = e^{iT_j u}` et `Q_3(u) = Σ_j q_j(u)`.

Les hauteurs viennent de `mpmath.zetazero` à 30 chiffres :

```
T = 14.1347251417347, 21.0220396387716, 25.0108575801457
```

Elles sont indépendantes du fichier d'Odlyzko et concordent avec les valeurs de la mission.

On définit `A_3 = |Q_3|` et `Φ_3 = unwrap(arg Q_3)`. L'identité `Re Q_3 = A_3 cos Φ_3` est vérifiée à `1,1·10⁻¹³` près sur la grille.

La moyenne de `A_3²` sur `[2, 1000]` vaut `3,013`, ce qui correspond à Parseval (`= N`).

L'amplitude descend jusqu'à `0,071` en `x = 8,32`. La phase y tourne vite. La phase et la fréquence instantanée sont indéfinies aux annulations exactes de `Q`. Aucune n'est atteinte sur la grille.

**Coefficients — deux représentations légitimes, à ne pas confondre :**

| Canal | Résultante | Coefficient par zéro |
|---|---|---|
| E163b, canal ψ | `Σ e^{iT_j u}/ρ_j` | `1/ρ_j` (module 0,0707 / 0,0476 / 0,0400 ; argument ≈ −π/2) |
| E330, canal J | `Q_3 = Σ e^{iT_j u}` | 1 |

Le passage de l'une à l'autre est exact : `d/dx(−2 Re x^ρ/ρ) = log x · b'(x)`. Il est vérifié à `1,7·10⁻⁸` près, l'erreur venant des différences finies. La dérivée du comptage retire le facteur `1/ρ`.

### Paramètres initiaux en `x₀ = 2`

| j | T_j | phase `T_j u₀` (mod 2π) | fréquence en x (cycles/unité) | b_j(x₀) (mpmath) | b_j'(x₀) |
|---|---|---|---|---|---|
| 1 | 14.134725 | −2.7689 | 1.1248 | +0.0867978 | +1.9002 |
| 2 | 21.022040 | +2.0050 | 1.6729 | −0.1785307 | +0.8583 |
| 3 | 25.010858 | −1.5134 | 1.9903 | +0.1624829 | −0.1171 |

- Constante initiale : `S_3(2) = 0,070749978041621`, calculée par les Ei seulement, jamais ajustée.
- Résultante initiale : `A_3(log 2) = 1,3723`.

## B. Égalité centrale (démontrée, puis contrôlée)

Pour `x > 1`, `ρ log x` a une partie imaginaire strictement positive. La branche principale de `Ei` est donc holomorphe le long du chemin, avec `Ei'(w) = e^w/w`.

Soit `b(x) = −2 Re Ei(ρ log x)`. On a :

```
d/dx Ei(ρ log x) = e^{ρ log x}/(ρ log x) · ρ/x = x^{ρ−1}/log x
b'(x) = −2 x^{β−1} cos(T log x)/log x
```

Pour `β = 1/2`, on somme sur `j` :

```
dS_3/dx = −2/(√x log x) · Σ_j cos(T_j log x) = −2/(√x log x) · Re Q_3(log x)
S_3(x)  = S_3(x₀) − 2 ∫_{x₀}^{x} A_3(log t) cos Φ_3(log t)/(√t log t) dt
        = S_3(x₀) − 2 ∫_{log x₀}^{log x} e^{v/2} Re Q_3(v)/v dv
```

Le théorème est compilé, axiomes standard, dans `RHV6Fresh/Terminal/OscillationResultant.lean` :
- `countingSum_eq_resultant_integral` : toute position radiale, avec la résultante pondérée ;
- `countingSum_eq_unit_resultant_integral` : sur la ligne.

### Contrôle numérique

- **Méthode 1** : somme directe des Ei (scipy en complexe ; mpmath à 30 chiffres aux points de contrôle).
- **Méthode 2** : `Q_3`, puis `A cos Φ`, puis quadrature de Gauss–Legendre composite.

| Variante (méthode 2) | max \|méthode 2 − méthode 1\| sur 3000 points de [2, 1000] |
|---|---|
| GL ordre 8, panneau h = π/(6 T_max) | 1,1·10⁻¹⁴ |
| GL 8, h/2 | 1,3·10⁻¹⁴ |
| GL 16, h/4 | 1,0·10⁻¹⁴ |
| GL 4, h | 1,6·10⁻¹² |
| GL 4, 4h (sous-résolu) | 9,3·10⁻⁸ |
| mpmath.quad contre mpmath.ei, 30 chiffres, 10 points | 5,6·10⁻¹⁷ |

Contrôle de la dérivée par différences centrées de la méthode 1 : écart `1,5·10⁻⁸`, l'erreur de différence finie.

## C. Fréquence instantanée

On définit `ω_3 = Im(Q'/Q)` et `f_3(x) = ω_3/(2πx)`.

- Les fréquences propres `T_j` sont constantes.
- La fréquence instantanée de la résultante :
  - parcourt `[−112, 90]` là où `A > 10⁻³` ;
  - sort de `[T_1, T_3]` sur **26,6 %** de la grille ;
  - a pour moyenne, pondérée par `A²`, `20,063` contre `20,056` pour la moyenne des `T_j`.
- **La résultante n'a pas de fréquence propre unique.** Ses excursions accompagnent les creux d'amplitude.
- La fréquence spatiale `f_3(x)` décroît en `1/x`. C'est un effet de coordonnée : les `T_j` ne changent pas.

## D. Comptage, complément, écarts, canal π (sur [2, 1000])

| Mesure | Valeur |
|---|---|
| Correction `J0 − F` (RMS, grille) | 0,689 |
| Complément `E_3^J = J0 − F − S_3^J` (RMS, grille) | 0,525 (max 2,03) |
| Complément aux milieux d'écarts (RMS) | 0,354 |
| Corrélation par écart ΔS_3 contre Δ(J0 − F), 166 écarts | 0,422 ; signes concordants 0,645 |
| Canal π (Möbius) : RMS de `π0 − B − A_3`, contre correction 0,717 | 0,533 ; corrélation par écart 0,446 |

Le complément **n'est pas** la résultante. Il est tracé à part, vue 9.

## E. Les extrema et les contacts déterminent-ils les premiers ? (testé, non supposé)

Les témoins ont la densité du fond `1/log x` (règle d'E302) ; 4000 tirages de 168 points.

| Statistique | Premiers | Témoin | z |
|---|---|---|---|
| moyenne de `Re Q_3(log p)` | −0,245 | 0,007 ± 0,094 | −2,69 |
| distance relative aux extrema de `S_3` (zéros de `Re Q_3`) | 0,249 | 0,252 ± 0,011 | −0,21 |

- Les premiers tombent **préférentiellement là où `S_3` croît** (`Re Q_3 < 0`). La valeur pour chaque zéro est `⟨cos T_j log p⟩ = −0,104, −0,068, −0,074`. C'est la corrélation de la formule explicite elle-même : chaque saut premier pèse dans le coefficient de chaque mode.
- En revanche, aucune attraction vers les extrema de `S_3` n'apparaît.
- **Les extrema ou contacts des sinusoïdes ne déterminent pas les premiers.**

## Verdict E330

- La résultante `Q_3` construit `S_3^J` exactement. L'égalité est démontrée, compilée et vérifiée à 10⁻¹⁴.
- Elle n'ajoute aucune contrainte : l'identité vaut pour toute famille finie de zéros et toute position radiale. La résultante pondérée y porte le poids `e^{(β−1/2)u}`.
- La seule donnée arithmétique est `J0`, avec le complément.
- Voir E331 pour la comparaison 3 → 10, les lois candidates et les obligations Lean.
