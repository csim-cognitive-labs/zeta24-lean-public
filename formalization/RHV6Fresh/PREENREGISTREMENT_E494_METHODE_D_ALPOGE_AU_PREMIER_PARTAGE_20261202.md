# Pré-enregistrement E494 : la méthode d'Alpöge avec Claude rejouée au premier partagé, maillon par maillon (2026-12-02)

Écrit avant compilation. Dépôt privé, `main` `2d35848e`. Paquet `formalization/RHClosure`, Lean `v4.35.0`,
Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Dépendance GRH : `lsernau/grh-lean`, révision
`72fead102f663d5c7a407964a13dc0cf9d977207` (Levent Alpöge avec Claude, Apache 2.0).

## Cadrage

Ordre de l'auteur (2026-12-02) : appliquer au point de rencontre la même méthode que la preuve externe, sans
changer les règles ni la méthode. E492 et E493 (formule explicite, somme sur les zéros) ne sont pas sur cette
route : leur preuve ne somme jamais sur les zéros, ceux-ci n'entrent que par le lemme de Landau.

Leur chaîne, relue dans `New/Main.lean`, `New/Endgame/ShortAndEnough.lean`, `New/Endgame/OneSidedCriterion.lean` :

1. **Reste exact à deux échelles** (`Data.remainder_eq`) :
   `rem = a·[#épaisses·(R_{N₀}(x) − R_{N₀}(x₁)) + #sommets·R₁(x₁)]`.
2. **Inégalité (⋆)** (`star_inequality`) : `m·rem ≤ (log b)²·budget`, `budget = f·a·(log b)³`. Elle vient d'un
   covolume borné des deux côtés (théorèmes A, B, C). Le gain `x^{−1/2}` est `1/m`, `m ∈ [√x, 2√x]`.
3. **Fenêtre** (`IsPolar.exists_window_sub_mul_le`) : `t = 10⁶·log x` ; pour tout `X ∈ [0, e^t]` il existe
   `u ∈ [t, t²]` avec `R_{N₀}(e^u) − X·R₁(e^u) ≤ e^{−t}`. La seconde échelle `log x₁` est déplacée sur `u`.
4. **Assemblage** (`eventually_primeError_le_rpow`) :
   `R_{N₀}(x) = rem/(a·#épaisses) + [R_{N₀}(x₁) − X·R₁(x₁)] ≤ φ(N₀)·log⁶ b/√x + x^{−10⁶} ≤ x^{8ε−1/2}`,
   avec `X = #sommets/#épaisses`, `log b = x^ε`.
5. **Landau** (`entireL_ne_zero_of_primeError_le`) : exige le plafond à **toute** échelle assez grande.

E489 (`ceiling_with_window_witness_at_meetings`) a déjà spécialisé le plafond et le témoin de fenêtre à `x = M_n`.
E494 ajoute : (a) les maillons 1, 2, 3 exposés un par un en `x = M_n`, sur les mêmes données ; (b) l'assemblage
(maillon 4) redémontré par nous, pour séparer ce que Zeta24 redémontre de ce qui vient de la preuve externe.

## Énoncés visés

`StepY.lean` : notre part, sur des réels, sans aucun objet du paquet externe (imports Mathlib seulement).

| # | Énoncé | Réussite |
|---|---|---|
| Y1 | `two_scale_remainder_solve` : `a > 0`, `T > 0`, `rem = a·(T·(R₀ − R₁) + S·Q)` ⟹ `R₀ = rem/(a·T) + (R₁ − (S/T)·Q)` | compilé |
| Y2 | `two_scale_assembly` : Y1, `m > 0`, `m·rem ≤ B`, `R₁ − (S/T)·Q ≤ δ` ⟹ `R₀ ≤ B/(m·a·T) + δ` | compilé |
| Y3 | `budget_term_le` : `B = L²·((φ·S)·a·L³)`, `L > 0`, `S > 0`, `φ ≥ 0`, `a > 0`, `S/L ≤ T`, `0 < r ≤ m` ⟹ `B/(m·a·T) ≤ φ·L⁶/r` | compilé |
| Y4 | `exponent_closing` : `φ ≥ 0`, `ε > 0` ⟹ pour tout `x` assez grand, `φ·(x^ε)⁶/√x + x^{−10⁶} ≤ x^{8ε + 1/2 − 1}` | compilé |
| Y5 | `two_scale_ceiling` : Y2 et Y3 réunis : `R₀ ≤ φ·L⁶/r + δ` | compilé |

`StepZ.lean` : le rejeu, avec les objets du paquet externe (`Data`, `primeError`).

| # | Énoncé | Réussite |
|---|---|---|
| Z1 | `two_scale_chain_witness` : pour tout `x` assez grand, il existe des données `D` avec `D.x = x`, `log x₁ ∈ [t, t²]` (`t = 10⁶·log x`), et, sur ces mêmes données : la fenêtre (maillon 3), le reste exact (maillon 1), l'inégalité (⋆) (maillon 2), les échelles `log log b = ε·log x` et `#sommets/log b ≤ #épaisses`, et le plafond `R_{N₀}(x) ≤ x^{8ε−1/2}` | compilé |
| Z2 | `two_scale_chain_witness_at_meetings` : Z1 en `x = M_n` (`meetingScale n`), `t = t_n` (`alpogeT n`), pour chaque premier `d` de la classe et tout `n` assez grand | compilé |
| Z3 | `ceiling_at_meetings_by_own_assembly` : le plafond en `M_n` obtenu à partir des maillons 1, 2, 3 de Z2 par **notre** assemblage (Y5, Y4), sans leur étape finale `le_of_hasLogBound` | compilé (cible la plus risquée) |
| Z4 | aucun énoncé ne dépend de `New.grh`, `riemannHypothesis`, `RiemannHypothesis` | `assert_avoids` passé |

Au plus deux essais de compilation par fichier. Si Z3 échoue en deux essais, il est consigné non compilé avec ses
erreurs ; Z1 et Z2 restent le livrable.

## Règles de lecture, écrites d'avance

* **Redémontré par Zeta24** : l'assemblage (Y1 à Y5) et, si Z3 compile, la fermeture de l'exposant.
  C'est de l'algèbre et de l'analyse réelle élémentaire.
* **Pris dans la preuve externe, crédités** : l'existence des données (`exists_data`), le reste exact
  (`remainder_eq`, qui repose sur leur `primeError_eq_sum`), l'inégalité (⋆) (`star_inequality`, géométrie
  arithmétique : l'essentiel du paquet), la fenêtre (`exists_window_sub_mul_le`, `isPolar_primeError`).
* Z1 à Z3 donnent le **plafond au raccord**. Ils ne disent rien sur les zéros.
* L'exclusion des zéros par Landau demande le plafond à toute échelle assez grande. Si elle est invoquée, c'est le
  plafond global de la preuve externe qui la porte, pas le plafond aux rencontres. E494 ne l'invoque pas.
* Le passage des rencontres à toutes les échelles reste celui d'E489 et d'E490, sous hypothèse explicite sur les
  écarts. La piste d'une condition en moyenne est consignée à part
  (`NOTE_PISTE_MOYENNE_SUR_LES_ECARTS_20261202.md`) ; elle n'entre pas dans E494.
* Z3 ne prouve rien de plus que leur théorème. Son intérêt : montrer exactement quels énoncés externes restent
  nécessaires au plafond en `M_n`.
* L'hypothèse de Riemann n'est pas démontrée par ce travail.
