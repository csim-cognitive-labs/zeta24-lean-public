# Pré-enregistrement E499 : le critère de Landau par notre propre preuve, reprise (2026-12-03)

Écrit avant compilation. Suite d'E498, dépôt privé, `main` `267a9e21`.
Paquet `formalization/RHClosure`, Lean `v4.35.0`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.

## Objet

E498 a retiré AH1 `landau_one_sided` après deux essais (`RHClosure/logs/E498AH_retires.txt`). Les erreurs du
second essai sont locales (un `∀ᶠ` passé à la place d'un `∃ᶠ` ; deux `ring` sur une puissance à exposant
variable). L'auteur ordonne d'itérer. E499 reprend **le même énoncé** dans un nouveau module, avec ces
corrections. La reprise est dite ici : ce n'est pas un troisième essai caché du module `StepAH`, qui reste
consigné non compilé.

Le critère de Landau est l'étape 4 de la méthode de Levent Alpöge avec Claude. Le module n'importe que Mathlib et
n'emploie aucun fichier de leur paquet.

## Énoncé visé

`StepAI.lean` (import `Mathlib` seul).

| # | Déclaration | Énoncé | Réussite |
|---|---|---|---|
| AI1 | `landau_one_sided` | `g : ℝ → ℝ` mesurable, `g ≥ 0`, `a ≤ c`, `v ↦ g(v)·e^{−σv}` intégrable sur `]0,∞[` pour tout réel `σ > c`, `G : ℂ → ℂ` analytique en tout réel `σ > a`, `G(σ) = ∫ g(v)·e^{−σv}` pour tout réel `σ > c` ⟹ `v ↦ g(v)·e^{−σv}` intégrable sur `]0,∞[` pour tout réel `σ > a` | compilé |

Contrôle : `#print axioms`. Au plus deux essais de compilation. Échec au second essai : retiré, consigné avec
ses erreurs.

## Règles de lecture, écrites d'avance

* AI1 compilé = le lemme d'analyse de l'étape 4, par notre preuve. Il ne contient ni somme sur les premiers ni
  zéro.
* Il ne donne pas à lui seul l'étape 4 : il faut encore la structure polaire de la somme (résidu au zéro),
  aujourd'hui `isPolar_primeError`, externe. Ce serait l'objet d'une campagne suivante.
* Le plafond (étapes 1 à 3) dépend toujours de (⋆), externe. Fermeture indépendante : non obtenue par E499.
* L'hypothèse de Riemann n'est pas démontrée par ce travail. La preuve est de Levent Alpöge avec Claude.
