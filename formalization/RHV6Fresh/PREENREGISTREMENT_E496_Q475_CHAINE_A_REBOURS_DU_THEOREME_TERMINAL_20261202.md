# Pré-enregistrement E496 : Q475, la chaîne à rebours du théorème terminal jusqu'au raccord sortant (2026-12-02)

Écrit avant compilation. Suite d'E492 à E495, dépôt privé, `main` `d6f02d5c`.
Paquet `formalization/RHClosure`, Lean `v4.35.0`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
Dépendance GRH : `lsernau/grh-lean`, révision `72fead102f663d5c7a407964a13dc0cf9d977207` (Levent Alpöge avec
Claude, Apache 2.0).

L'hypothèse de Riemann n'est pas démontrée par ce travail. Toute fermeture compilée ici qui utilise un maillon
de la preuve externe est dépendante de cette preuve et le dit.

## Le théorème terminal et sa prémisse (lecture)

`RHV6Fresh.riemannHypothesis_terminal (hDemand : ExpectedFrequencyRises) : RiemannHypothesis`
(`Terminal/DemonstrationChain.lean`, non modifié), avec

`ExpectedFrequencyRises := ∀ p : TZeroPassage, rZeroHeight p.zEarlierMember < rZeroHeight p.zLaterMember`.

Compilé : `expectedFrequencyRises_iff_riemannHypothesis`. Première Tour OFF : `OffCarrier` (rang `n`, membre bas,
tout l'historique ON), `exists_offCarrier_of_not_riemannHypothesis`, miroir de partie réelle `1/2 + δ`
(`OffCarrier_mirror_zero`, StepD), raccord sortant au premier `fnPrimeAtRank (C.n + 1)`.

## Chaîne à rebours

1. `riemannHypothesis_terminal` ⟸ `ExpectedFrequencyRises`.
2. `ExpectedFrequencyRises` ⟸ aucun `OffCarrier` (par `exists_offCarrier_of_not_riemannHypothesis` et
   l'équivalence compilée).
3. aucun `OffCarrier` ⟸ le miroir `ρ` (zéro de `ζ`, `Re ρ > 1/2`) est exclu.
4. `ρ` exclu ⟸ pour un premier `d` de la classe qui **détecte** `ρ` (aucune `L̃(s, ξ·χ_d)` ne s'annule en `ρ`),
   un plafond `R_d(x) ≤ x^{β−1}` pour **tout** `x` assez grand, `β < Re ρ` (Landau, lit le résidu).
5. plafond à toute échelle ⟸ soit (G) la chaîne à deux échelles en chaque `x` (le premier partagé n'y joue aucun
   rôle), soit (M) le plafond aux rencontres et un transfert vers toutes les échelles.
6. transfert (M) ⟸ l'identité exacte en tente entre trois rencontres (E492) et un contrôle de la valeur médiane.
7. plafond aux rencontres ⟸ reste exact, fenêtre, (⋆) en `x = M_n` (E494). (⋆) est le contenu externe.

Obligations qui manquent pour une fermeture indépendante : (a) un contrôle décisif (un plafond en puissance)
obtenu sans (⋆) ; (b) pour que le premier partagé joue un rôle démontré, un transfert (6) sans hypothèse sur les
écarts.

## Attaques de cette campagne et attendus (écrits avant compilation)

* **A1, contrôle direct de la combinaison des trois valeurs.** Entre trois premiers consécutifs `a < p < b`, les
  seuls entiers de poids non nul sont `p` et des puissances propres de premiers ; les carrés d'entiers premiers à
  `d` ont un poids nul (`χ_d(m²) = 1`). L'écart de corde `D` est donc donné exactement par l'arithmétique :
  `D = λ(p)·K(p)/p + Σ_{puissances propres} λ(ν)·K(ν)/ν − J/φ`. Attendu : égalité compilée, donc contrôle des
  deux côtés sans plancher de `R` ; cas du poids nul (`p ≢ 1 mod M`) : `D = Σ_{puissances propres} − J/φ`.
* **A2, plancher par convexité et plafond.** Attendu : **négatif**. La fonction `f(x) = −δ·x·log x` vérifie
  `f + x·log x` convexe, `f ≤ 0` sur `[1, ∞)`, et `f(x)/x` non minoré. Les deux propriétés seules ne donnent
  aucun plancher. Le témoin n'est pas une somme sur les premiers.
* **A3, ce que la Tour OFF et son miroir imposent à la même quantité.** Par E492 (S2, S3) : la part de corde de
  `x^ρ`, divisée par `‖ρ‖·‖ρ − 1‖`, est de norme au plus `a^{Re ρ − 1}·J`. Pour la paire `(ρ, 1 − ρ̄)` : au plus
  `(a^{β−1} + a^{−β})·J`. Attendu : une majoration compilée, pas de contradiction, la valeur de `D` étant fixée
  par A1 pour toute famille de zéros.
* **A4, détection.** Pour un zéro `ρ` de `ζ` avec `Re ρ > 1/2` : il existe un premier `d` de la classe tel
  qu'aucune `L̃(s, ξ·χ_d)` ne s'annule en `ρ`, alors que `L̃` du caractère principal s'annule en `ρ`
  (`exists_entireL_quadTwist_ne_zero`, externe). Pour un `d` fixé d'avance la détection n'est pas garantie.
* **A5, fermeture dépendante par notre assemblage.** Aucun `OffCarrier`, avec le plafond de Z3
  (`ceiling_by_own_assembly`) à la place de `eventually_primeError_le_rpow`, puis Landau externe ; puis
  `ExpectedFrequencyRises` et le théorème terminal appliqué. Dépend de (⋆), du reste exact, de la fenêtre et de
  Landau (externes). Le premier partagé n'y joue aucun rôle. Ce n'est pas la fermeture indépendante.

## Énoncés visés

`Bridge/StepAC.lean` (import `Bridge.StepAB`).

| # | Déclaration | Énoncé | Réussite |
|---|---|---|---|
| AC1 | `lambdaClass_eq_zero_of_not_isPrimePow` | `¬ IsPrimePow ν ⟹ λ(ν) = 0` | compilé |
| AC2 | `lambdaClass_sq_eq_zero` | `¬ d ∣ m ⟹ λ(m²) = 0` | compilé |
| AC3 | `prime_between_meetings` | `ν` premier, `M_n < ν < M_{n+2}` ⟹ `ν = fnPrimeAtRank (n + 2)` | compilé |
| AC4 | `chord_gap_at_meetings_exact` | pour tout `n` et `A ≥ M_{n+2}` : `[(b−p)·a·R(a) + (p−a)·b·R(b)]/(b−a) − p·R(p) = λ(p)/p·(p−a)(b−p)/(b−a) + Σ_{a<ν<b, ν≠p, IsPrimePow ν, ¬ν.Prime} λ(ν)·K(ν)/ν − J/φ(M)` | compilé |
| AC5 | `chord_gap_at_meetings_of_null_weight` | si de plus `(p : ZMod M) ≠ 1` : le terme en `λ(p)` disparaît | compilé |
| AC6 | `chord_gap_at_meetings_of_no_proper_power` | s'il n'y a aucune puissance propre de premier dans `(a, b)` : `D = λ(p)/p·(p−a)(b−p)/(b−a) − J/φ(M)` | compilé |
| AC7 | `semiconvex_ceiling_without_floor` | pour `0 < δ ≤ 1`, `f(x) = −δ·x·log x` : `ConvexOn (Ioi 0) (f + x·log x)`, `f x ≤ 0` pour `x ≥ 1`, et `∀ C, ∃ x ≥ 1, f x < −C·x` | compilé |

`Bridge/StepAD.lean` (imports `Bridge.StepAB`, `RHV6Fresh.Terminal.DemonstrationChain` si nécessaire).

| # | Déclaration | Énoncé | Réussite |
|---|---|---|---|
| AD1 | `tower_chord_share_norm_le` | `Re ρ ≤ 1`, `0 < a < p < b` : `‖[(b−p)·a^ρ + (p−a)·b^ρ]/(b−a) − p^ρ‖ ≤ ‖ρ‖·‖ρ−1‖·a^{Re ρ−1}·J` | compilé |
| AD2 | `tower_pair_chord_share_norm_le` | `0 ≤ Re ρ ≤ 1` : la somme des deux normes, pour `ρ` et `1 − ρ̄`, est `≤ ‖ρ‖·‖ρ−1‖·(a^{Re ρ−1} + a^{−Re ρ})·J` | compilé |
| AD3 | `zeta_zero_detected_by_class` | `ζ(ρ) = 0`, `1/2 < Re ρ` ⟹ `∃ d` premier, `InClass q d`, `∀ ξ, L̃(ξ·χ_d)(ρ) ≠ 0`, et `L̃(principal, niveau 18480q)(ρ) = 0` | compilé |
| AD4 | `no_off_carrier_by_own_assembly` | `∀ C : OffCarrier, False`, par Z3 et Landau externe | compilé, `assert_avoids New.grh riemannHypothesis eventually_primeError_le_rpow` passé |
| AD5 | `expectedFrequencyRises_by_own_assembly`, `terminal_closed_by_own_assembly` | `ExpectedFrequencyRises`, puis `RiemannHypothesis` par `riemannHypothesis_terminal` | compilé, même contrôle |

Au plus deux essais de compilation par fichier. Un énoncé qui bloque au second essai est retiré et consigné non
compilé avec ses erreurs.

## Règles de lecture, écrites d'avance

* AC4 à AC6 donnent la valeur exacte de l'écart de corde aux rencontres. C'est un contrôle des deux côtés de la
  combinaison des trois valeurs. Il ne contient aucune information sur les zéros : il vaut pour toute famille.
* AC7 est un témoin contre un argument, pas un énoncé sur les premiers.
* AD1 et AD2 majorent une part. Aucune contradiction n'est visée.
* AD4 et AD5 ferment le théorème terminal **en dépendant de la preuve externe** ((⋆), reste exact, fenêtre,
  Landau). Ils ne dépendent ni de `New.grh`, ni de `riemannHypothesis` (externe), ni de
  `eventually_primeError_le_rpow`. Le premier partagé n'y joue aucun rôle démontré. La fermeture indépendante
  demandée par Q475 n'est pas atteinte par ces énoncés.
* Si la fermeture indépendante n'est pas obtenue, le bilan donne le but Lean exact qui reste et, pour chaque
  argument essayé, la raison du blocage.

## Addendum (écrit avant compilation de `StepAE`, pendant la compilation de `StepAC` et `StepAD`)

Attaque **A6, ce qu'un contrôle inférieur aux rencontres donnerait.** Sur un intervalle `(a, b)` sans entier de
poids non nul (en particulier autour d'un premier partagé de poids nul, hors puissances propres), l'identité en
tente est `x·R(x) − corde = J_x/φ(M)` : la valeur médiane dépasse la corde d'une quantité fixée par la seule
géométrie de l'intervalle, et `J_x ≥ (b−x)(x−a)/(2b)`. Attendu : un plancher aux deux extrémités et un plafond au
point médian bornent le produit `(b−x)(x−a)`, donc les écarts. Le chaînon manquant d'E495 (un plancher) a pour
conséquence une borne des écarts ; il n'est pas démontré ici.

`Bridge/StepAE.lean` (import `Bridge.StepAB`).

| # | Déclaration | Énoncé | Réussite |
|---|---|---|---|
| AE1 | `chord_gap_of_weight_free` | `0 < a < x < b ≤ A`, `λ(ν) = 0` pour tout entier `a < ν < b` ⟹ `[(b−x)·a·R(a) + (x−a)·b·R(b)]/(b−a) − x·R(x) = −J_x/φ(M)` | compilé |
| AE2 | `tent_log_integral_ge` | `0 < a < x < b` ⟹ `(b−x)(x−a)/(2b) ≤ J_x` | compilé |
| AE3 | `middle_value_above_chord_of_weight_free` | hypothèses d'AE1 ⟹ `(b−x)(x−a)/(2b·φ(M)) ≤ x·R(x) − [(b−x)·a·R(a) + (x−a)·b·R(b)]/(b−a)` | compilé |
| AE4 | `gap_product_le_of_floors_and_ceiling` | de plus `−F_a ≤ R(a)`, `−F_b ≤ R(b)`, `R(x) ≤ U_x` ⟹ `(b−x)(x−a)/(2b·φ(M)) ≤ x·U_x + [(b−x)·a·F_a + (x−a)·b·F_b]/(b−a)` | compilé |

Règle de lecture : AE4 est conditionnel à deux planchers qui ne sont pas démontrés. Il dit ce que le plancher
manquant donnerait, pas qu'il est obtenu.
