# Pré-enregistrement E487 : les fenêtres d'Alpöge et Claude, aux mêmes tailles, ancrées à nos rencontres (2026-12-01)

Écrit avant compilation. Ordre de l'auteur (2026-12-01) : « tu dois utiliser les mêmes tailles de fenêtres que
Alpöge ». Rectificatif : E480 et E481 utilisaient la fenêtre `[Y, Y^{3/2}]` d'une rédaction en prose. Le code Lean
de la preuve externe n'utilise pas cette fenêtre. Sa fenêtre, lue dans `New/Endgame/OneSidedCriterion.lean`
(`IsPolar.exists_window_sub_mul_le`) et dans `New/Main.lean` (`eventually_primeError_le_rpow`), est :

* en échelle logarithmique, `u = log x₁ ∈ [t, t²]`, avec `t = 10⁶ · log x`, où `x` est l'échelle de base ;
* dans toute fenêtre de cette taille, pour tout `X ∈ [0, e^t]`, un point `u` où `R_{N₀}(e^u) − X · R₁(e^u) ≤ e^{−t}`
  (`R_M` = `primeError d M`), sans hypothèse sur les zéros.

Ici l'échelle de base est notre rencontre : `x = M_n = p_{n+1}`, donc `t_n = 10⁶ · log M_n` et la fenêtre
`[t_n, t_n²]`, soit `x₁ ∈ [M_n^{10⁶}, exp(10¹² log² M_n)]`.

Lieu : `formalization/RHClosure/Bridge/` (Lean v4.35.0), deux modules.

| # | Énoncé visé | Source | Réussite |
|---|---|---|---|
| L1 `StepL.lean` | pour chaque premier `d` de la classe : pour tout rang `n` assez grand et tout `X ∈ [0, e^{t_n}]`, il existe `u ∈ [t_n, t_n²]` avec `primeError d N₀ (e^u) − X · primeError d 1 (e^u) ≤ e^{−t_n}` | leur lemme de fenêtre, spécialisé à `x = M_n` | compilé, sans RH |
| L2 `StepL.lean` | au niveau 1 (tous les premiers, sans classe), `d = 7` : pour tout rang assez grand, il existe `u ∈ [t_n, t_n²]` avec `primeError 7 1 (e^u) ≤ e^{−t_n}` | même lemme, `X = 0` | compilé, sans RH |
| L3 `StepM.lean` | au niveau 1 les poids sont les nôtres, tordus : `lambdaClass d 1 ν = Λ(ν) · (1 − (ν/d))` (symbole de Legendre) ; et L2 écrit sur la somme de noyau `x/ν − 1` : `Σ_{ν ≤ x} Λ(ν)(1 − (ν/7))(x/ν − 1) ≤ x (log x + c) + x e^{−t_n}` en `x = e^u` | nous, sur leurs définitions ; E483 `classSum_eq` | compilé |
| L4 | L1, L2, L3 ne dépendent ni de `New.grh`, ni de `riemannHypothesis`, ni de `RiemannHypothesis` | contrôle sur la fermeture des constantes | passé |

Règles de lecture, écrites d'avance :

* La fenêtre et le lemme sont **les leurs**. Notre part : l'ancrage à la rencontre `M_n` et la lecture des poids
  au niveau 1.
* L2 et L3 donnent un plafond en **un point** de chaque fenêtre, non sur toute la fenêtre, et à la hauteur
  `e^{−t_n}`, non `x^{−1/2}`. C'est ce que leur lemme donne ; le plafond en `x^{8ε−1/2}` pour tout `x` assez grand
  est leur théorème suivant (déjà spécialisé aux rencontres en E483).
* Au niveau 1 la somme porte sur tous les premiers, avec le poids `Λ(ν)(1 − (ν/7))` : notre somme moins sa tordue
  par le symbole de Legendre. Ce n'est pas notre somme seule.
* Le dépassement (critère de Landau) n'est pas localisé dans une fenêtre par leur code : il est « pour des `x`
  arbitrairement grands ». Aucune fenêtre de dépassement n'est visée ici.
* Deux essais de compilation au plus par module ; si L3 échoue, L1 et L2 restent acquis et l'échec est consigné.
