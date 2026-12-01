# Pré-enregistrement E482 : la méthode d'Alpöge et Claude réutilisée sur le porteur OFF (ordre de l'auteur, 2026-11-30)

Écrit avant compilation. Ordre : « prendre exemple et les mêmes fenêtres qu'Alpöge ; réutiliser sa méthode ».
Lieu : paquet `formalization/RHClosure` (Lean v4.35.0), fichier `Bridge/StepD.lean`. La preuve externe
(`lsernau/grh-lean`, commit `72fead10`, Apache 2.0) y est une dépendance ; rien n'en est copié dans nos sources.

Au lieu d'appeler leur théorème final `riemannHypothesis`, on réutilise séparément les deux moitiés de leur méthode,
sur **leur** quantité (`primeError` : somme pondérée et centrée sur les premiers `≡ 1 mod N₀` inertes), avec leurs
poids, leur normalisation et leurs fenêtres :

| # | Énoncé visé | Source | Réussite |
|---|---|---|---|
| D1 plafond | pour chaque premier `d` de la classe, `primeError d N₀ x ≤ x^{8ε−1/2}` pour tout `x` assez grand | leur `eventually_primeError_le_rpow` (démontré avant GRH ; sa preuve utilise la fenêtre `log x₁ ∈ [t, t²]`) | compilé comme lemme nommé |
| D2 dépassement | un zéro de `ζ` à droite de `β > 1/2` interdit ce plafond pour toute la classe : il existe un `d` de la classe où `primeError` dépasse `x^{β−1}` à des `x` arbitrairement grands | contraposée de leur `entireL_ne_zero_of_primeError_le` (critère de Landau) | compilé |
| D3 porteur | un porteur OFF fournit ce zéro : son miroir, au raccord sortant | nos `OffCarrier`, `mirrorMember` | compilé |
| D4 contradiction | D1, D2, D3 : aucun porteur OFF, sans appeler `riemannHypothesis` ni `New.grh` | | compilé, trois axiomes standard |
| D5 indépendance | D1 ne dépend ni de `New.grh`, ni de `riemannHypothesis`, ni de Mathlib `RiemannHypothesis` | contrôle exécuté sur la fermeture des constantes | passé |

Règles de lecture (écrites d'avance) : D1 et D2 sont **leurs** théorèmes ; notre part est D3 et l'assemblage. Si D4
compile, la contradiction sous OFF est jouée par plafond et dépassement sur une même quantité, comme le demande
l'auteur, mais cette quantité est la leur et non une quantité de Tour. Le plafond local sur une quantité de Tour à la
rencontre (Q475) reste ouvert quoi qu'il arrive. Exécution après la fin de H4c (même espace de travail Lake).
