# Pré-enregistrement E500 : le critère d'exclusion par notre chaîne, puis le dernier point de poids (2026-12-03)

Écrit avant compilation. Suite d'E498 et E499, dépôt privé, `main` `18ede9bf`.
Paquet `formalization/RHClosure`, Lean `v4.35.0`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
Dépendance GRH : `lsernau/grh-lean`, révision `72fead102f663d5c7a407964a13dc0cf9d977207` (Levent Alpöge avec
Claude, Apache 2.0).

## Ordre de l'auteur

1. Garder les définitions `primeError` et `entireL` (Alpöge et Claude) : plafond et dépassement portent sur la
   même somme.
2. Remplacer la preuve externe du critère d'exclusion par une chaîne compilée ici : transformée de `primeError`
   avec sa normalisation exacte, prolongement, résidu au zéro, signe, multiplicités, annulation possible du
   résidu, hypothèses de `StepAI` ; brancher le Landau d'E499 ; redémontrer le dépassement d'E498 sans
   `isPolar_primeError`, sans le Landau externe, sans le théorème final externe.
3. Auditer les dépendances transitives. Dire à part ce qui reste nécessaire pour le plafond.
4. Avec `StepAG` : pour un témoin `x` de dépassement, le dernier point de poids `p` avant `x`, l'inégalité signée
   sur la pente sortante quand `R(p)` respecte le plafond, et le niveau démontré du lien entre `p` et la Tour.

## Lecture, avant compilation

**Normalisation.** `E(v) = primeError d M (e^v)`. Pour `Re s > 2` :

`∫₀^∞ E(v)·e^{(1−s)v} dv = (logDerivMean d M s / s − κ)/(s − 1)`, `κ = Re logDerivMean d M 1`.

Dans la variable de `StepAI`, `w = s − 1`, noyau `e^{−wv}`, convergence acquise pour `Re w > 1`.

**Prolongement.** Le second membre est méromorphe. Ses pôles possibles : `s = 0`, `s = 1`, les zéros des
`entireL ξ` et des `entireL (quadTwist ξ d)`, `ξ` modulo `M`.

* En `s = 1` : pas de pôle si et seulement si `Im logDerivMean d M 1 = 0`. À démontrer par nous (la valeur est
  réelle sur les réels `> 2`, donc en `1` par prolongement analytique).
* En un zéro `ρ`, `Re ρ > 0`, `ρ ≠ 1` : pôle au plus simple, de résidu
  `r(ρ) = Σ_ξ (ord_ρ entireL ξ − ord_ρ entireL (quadTwist ξ d)) / φ(M) / (ρ(1 − ρ))`.

**Multiplicités et signe.** Chaque zéro entre avec son ordre d'annulation. Les zéros des `entireL ξ` entrent avec
le signe `+`, ceux des tordues avec le signe `−`. Sur l'axe réel, `1/2 < x < 1` : `x(1 − x) > 0`.

**Annulation possible du résidu.** Le résidu en `ρ` peut s'annuler si une tordue s'annule en `ρ` avec le même
ordre total. Leur preuve choisit le premier `d` de la classe pour qu'aucune tordue ne s'annule dans
`Re s ≥ β`, `|Im s| ≤ |Im ρ|` (`exists_entireL_quadTwist_ne_zero`, densité de zéros des tordues quadratiques).
E500 ne redémontre pas ce lemme. Il reste externe et sera nommé comme tel par l'audit. Avec lui :
`r(x) ≥ 0` pour `x` réel dans `]β, 1[`, et `r(ρ) ≠ 0` au zéro détecté.

**Pôles réels.** Un zéro réel d'un `entireL ξ` dans `]β, 1[` donne un pôle réel. `StepAI` demande l'analyticité
sur tout l'axe réel à droite de `a`. Il faut donc traiter d'abord le plus grand pôle réel : la transformée d'une
fonction positive est positive à sa droite, le résidu y a le signe opposé, contradiction. Ensuite seulement le
zéro complexe. C'est la méthode de Landau, écrite sur `StepAI`.

**Fonction positive.** Sous l'hypothèse `E(v) ≤ e^{(β−1)v}` pour `v` grand : `g(v) = K·e^{(β−1)v} − E(v) ≥ 0`
sur `]0, ∞[` pour `K` assez grand, avec `|E(v)| ≤ C·e^v`. Sa transformée : `K/(w − (β−1)) − Φ(w + 1)`.

**Dernier point de poids.** Pour un témoin `x`, `p` = plus grand entier `ν ≤ x` avec `lambdaClass ν ≠ 0`.
C'est une puissance de premier, `≡ 1 mod M`. Avec `R(p) ≤ C₀·p^θ` (plafond) et `C·x^θ < R(x)` (dépassement),
l'inégalité d'E498 donne `(1 − p/x)·(S₁(p) − 1/φ(M)) > C·x^θ − C₀·p^θ`.
Attendu, écrit d'avance : le second membre n'a pas de signe fixe (`θ < 0`, `p ≤ x`). L'inégalité est une borne
inférieure signée sur la pente sortante, pas une positivité. Attendu aussi : `p` est un point de poids de la somme
filtrée, en aval ; aucun lemme du corpus ne le relie au premier partagé du porteur. Si c'est confirmé, E500 énonce
ce niveau et donne le premier lemme de transport manquant.

## Modules et énoncés visés

Au plus deux essais de compilation par module. Un énoncé qui bloque au second essai est retiré et consigné non
compilé avec ses erreurs.

`StepAJ.lean` (imports : `Mathlib`, `Bridge.StepAI` ; aucun import du paquet externe).

| # | Déclaration | Énoncé | Réussite |
|---|---|---|---|
| AJ1 | `landau_no_pole_own` | `g` mesurable, `g ≥ 0` ; `v ↦ g(v)e^{−σv}` intégrable sur `]0,∞[` pour tout réel `σ > c` ; `G : ℂ → ℂ` méromorphe en tout `w`, `Re w > a` ; `G w = ∫ g(v)·e^{−wv}` pour `Re w > c` ; `(z − w)·G z → r w` en tout `w`, `Re w > a` ; `G` analytique en `w` dès que `r w = 0` ; `Re r(σ) ≤ 0` pour tout réel `σ > a`. Conclusion : `r w = 0` pour tout `w`, `Re w > a` | compilé |

`StepAK.lean` (import `Bridge.StepAG` ; définitions externes, théorèmes externes interdits sauf Mathlib).

| # | Déclaration | Énoncé | Réussite |
|---|---|---|---|
| AK1 | `own_analyticAt_entireL` | `entireL χ` analytique en tout point | compilé |
| AK2 | `own_entireL_ne_zero_of_one_le_re` | `1 ≤ Re s ⟹ entireL χ s ≠ 0` | compilé |
| AK3 | `own_LSeriesHasSum_twist_vonMangoldt` | `1 < Re s ⟹ LSeriesHasSum (χ·Λ) s (ite (χ = 1) 1 0/(s − 1) − logDeriv (entireL χ) s)` | compilé |
| AK4 | `own_tendsto_sub_mul_logDeriv_entireL` | `(z − s)·logDeriv (entireL χ) z → analyticOrderNatAt (entireL χ) s` quand `z → s`, `z ≠ s` ; et ordre nul si et seulement si `entireL χ s ≠ 0` | compilé |

`StepAL.lean` (import `Bridge.StepAK`).

| # | Déclaration | Énoncé | Réussite |
|---|---|---|---|
| AL1 | `own_abs_primeError_exp_le` | il existe `C` avec `|primeError d M (e^v)| ≤ C·e^v` pour tout `v ≥ 0` | compilé |
| AL2 | `own_laplace_primeError` | `d % 8 = 7`, `M` premier à `d`, `2 < Re s` ⟹ `∫ v in Ioi 0, (primeError d M (e^v) : ℂ)·exp((1 − s)·v) = (logDerivMean d M s / s − κ)/(s − 1)` | compilé |
| AL3 | `own_im_logDerivMean_one` | `d % 8 = 7`, `M` premier à `d` ⟹ `(logDerivMean d M 1).im = 0` | compilé |
| AL4 | `own_residue_primeError` | mêmes hypothèses, `0 < Re ρ`, `ρ ≠ 1` ⟹ `(z − ρ)·Φ(z) → Σ_ξ (ord_ρ entireL ξ − ord_ρ entireL (quadTwist ξ d))/φ(M)/(ρ(1 − ρ))`, `Φ` le second membre d'AL2 | compilé |

`StepAM.lean` (imports `Bridge.StepAJ`, `Bridge.StepAL`).

| # | Déclaration | Énoncé | Réussite |
|---|---|---|---|
| AM1 | `own_no_zero_of_primeError_le` | `1/2 < β < 1`, `d % 8 = 7`, `M` premier à `d`, aucune tordue `entireL (quadTwist ξ d)` nulle dans `Re s ≥ β`, `|Im s| ≤ |Im ρ|` ; `primeError d M x ≤ x^{β−1}` pour `x` grand ; `β < Re ρ` ⟹ `entireL χ ρ ≠ 0` pour tout `χ` modulo `M` | compilé |
| AM2 | `offCarrier_forces_excess_own` | même énoncé qu'AG4 d'E498 : pour tout porteur OFF `K`, il existe `θ < 0` et un premier `d` de la classe tels que pour tous `C > 0`, `X` il existe `x ≥ X` avec `C·x^θ < primeError d 18480 x` | compilé |

`StepAN.lean` (import `Bridge.StepAG`).

| # | Déclaration | Énoncé | Réussite |
|---|---|---|---|
| AN1 | `exists_last_weight_point` | s'il existe un entier `ν`, `1 ≤ ν ≤ x`, `lambdaClass d M ν ≠ 0`, alors il existe un entier `p ≥ 1`, `p ≤ x`, `lambdaClass d M p ≠ 0`, et `lambdaClass d M ν = 0` pour tout entier `ν` avec `p < ν ≤ x` | compilé |
| AN2 | `weight_point_shape` | `lambdaClass d M p ≠ 0 ⟹ IsPrimePow p ∧ p ≡ 1 [MOD M]` | compilé |
| AN3 | `outgoing_slope_signed_inequality` | `p` dernier point de poids avant `x`, `R(p) ≤ C₀·p^θ`, `C·x^θ < R(x)` ⟹ `C·x^θ − C₀·p^θ < (1 − p/x)·(lambdaSum d M 1 p − 1/φ(M))` | compilé |
| AN4 | `excess_witness_has_last_weight_point` | sans poids avant `x` : `primeError d M x = −log x/φ(M) − κ` ; donc tout témoin `x ≥ max(1, e^{|κ|φ(M)})` de dépassement positif a un dernier point de poids | compilé |

## Contrôles

* `#print axioms` sur tous.
* `assert_avoids` AM1, AM2 et tout AK, AL contre
  `isPolar_primeError IsPolar.landau entireL_ne_zero_of_primeError_le New.grh riemannHypothesis eventually_primeError_le_rpow RHClosure.not_classCeiling_of_zero RHClosure.no_off_carrier_by_own_assembly RHClosure.riemannHypothesis_by_own_assembly`.
* Audit transitif : une commande liste, pour AM2, toutes les constantes de sa fermeture qui viennent du paquet
  externe, définitions et théorèmes séparés. Le résultat est recopié tel quel dans les résultats.
* Repli déclaré d'avance : si un énoncé d'AK ne compile pas, `StepAL` et `StepAM` peuvent appeler le lemme externe
  correspondant (`analyticAt_entireL`, `entireL_ne_zero`, `LSeriesHasSum_mul_vonMangoldt`,
  `tendsto_sub_mul_logDeriv_entireL`). L'audit le montrera et le compte rendu le dira.
* Lemmes externes élémentaires admis dans la chaîne, nommés par l'audit s'ils sont utilisés :
  `lambdaClass_nonneg_and_abs_le`, `abs_lambdaSum_exp_le`, `quadTwist_apply`, `quadTwist_ne_one`,
  `chiK_eq_legendreSym`, `primeError_eq_sum`. Préférence : les redémontrer.
* Externe assumé : `exists_entireL_quadTwist_ne_zero`.

## Règles de lecture, écrites d'avance

* AM2 compilé, audit sans `isPolar_primeError` ni `IsPolar.landau` ni `entireL_ne_zero_of_primeError_le` : le
  critère d'exclusion est redémontré ici pour la somme du plafond, à l'exception du choix de `d`
  (non-annulation des tordues), externe. Ne pas écrire « sans aucun théorème externe » si l'audit en liste.
* AM2 non compilé : dire quel maillon manque (AJ, AK, AL ou AM), erreurs jointes.
* Le plafond reste celui d'E494–E497 : il dépend de l'inégalité (⋆), externe. Fermeture indépendante : non
  obtenue par E500, quel que soit le résultat.
* AN : n'énoncer que le niveau démontré. Si `p` n'est relié à la Tour par aucun lemme, l'écrire, et donner
  l'énoncé du premier lemme de transport manquant, sans le poser comme hypothèse.
* L'hypothèse de Riemann n'est pas démontrée par ce travail. La preuve est de Levent Alpöge avec Claude.

## Addendum avant compilation de `StepAM` (2026-12-03, après AJ, AK, AL, AN compilés)

Constat à la lecture, avant tout essai de `StepAM` : l'hypothèse `han` d'AJ1 (« `G` analytique en `w` dès que
`r w = 0` », pour tout `w` complexe du demi-plan) n'est pas vérifiable sur la somme. La non-annulation des
tordues n'est connue que pour `|Im s| ≤ |Im ρ|` ; plus haut, le résidu peut s'annuler par compensation entre un
zéro d'un `entireL ξ` et un zéro d'une tordue, sans que la fonction écrite soit analytique en ce point.
La preuve d'AJ1 n'utilise `han` qu'en des points réels.

Module ajouté : `StepAO.lean` (imports `Mathlib`, `Bridge.StepAI`), copie de `StepAJ` avec `han` restreinte aux réels.

| # | Déclaration | Énoncé | Réussite |
|---|---|---|---|
| AO1 | `landau_no_pole_own_real` | énoncé d'AJ1 avec `han : ∀ σ : ℝ, a < σ → r σ = 0 → AnalyticAt ℂ G σ` | compilé |

Deux essais au plus, comme pour les autres modules. `StepAM` importe `StepAO` à la place de `StepAJ`.
AJ1 reste compilé et consigné ; il n'est pas utilisé par AM.

## Second addendum, avant compilation de `StepAP` (2026-12-03, après AM compilé)

Module ajouté pour réunir AM2 et AN en un seul énoncé : `StepAP.lean` (imports `Bridge.StepAM`, `Bridge.StepAN`).

| # | Déclaration | Énoncé | Réussite |
|---|---|---|---|
| AP1 | `offCarrier_excess_carried_by_last_weight_point` | pour tout porteur OFF `K`, il existe `θ < 0` et un premier `d` de la classe tels que, pour tous `C > 0` et `X`, il existe `x ≥ X` et un entier `p ≥ 1`, `p ≤ x`, puissance de premier, `p ≡ 1 mod 18480`, de poids non nul, sans poids de la classe dans `]p, x]`, avec `C·x^θ < R(x)` et `C·x^θ < R(p) + (1 − p/x)·(S₁(p) − 1/φ(18480))` | compilé |

Règle de lecture : AP1 ne contient aucun plafond. Il dit où lire le dépassement : au dernier point de poids avant
le témoin. Il ne dit pas que ce point est le premier partagé du porteur.
Mêmes contrôles que pour AM2 (`assert_avoids`, `#print axioms`, `audit_external`).
