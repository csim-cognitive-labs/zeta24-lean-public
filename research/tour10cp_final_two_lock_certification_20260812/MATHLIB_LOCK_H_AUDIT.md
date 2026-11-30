# Audit Mathlib — briques formelles pour LOCK-H

Date : 2026-08-12

## Question

Existe-t-il déjà dans Mathlib une formalisation directement réutilisable de :

```text
principe de l'argument ;
comptage Turing/Rosser ;
Hardy Z ;
points/cellules de Gram ;
Riemann-von Mangoldt sous forme prête à compter les zéros ?
```

## Résultat de l'audit public

Aucun module prêt à l'emploi portant ces objets spécifiques n'a été identifié dans la documentation publique Mathlib inspectée.

Briques réellement présentes et pertinentes :

```text
Mathlib.Analysis.Meromorphic.Basic
  MeromorphicAt / MeromorphicOn

Mathlib.Analysis.Meromorphic.Order
  meromorphicOrderAt
  ordre local aux zéros/pôles

Mathlib.Analysis.Meromorphic.IsolatedZeros
  principes de zéros isolés / identité

Mathlib.Analysis.Meromorphic.NormalForm
  forme normale méromorphe / diviseurs

Mathlib.Analysis.Complex.CanonicalDecomposition
  extraction de zéros/pôles, décomposition canonique sur compacts/disques

Mathlib.MeasureTheory.Integral.CurveIntegral.Basic
Mathlib.MeasureTheory.Integral.CircleIntegral
  intégrales le long de chemins/cercles et infrastructure Cauchy
```

## Conséquence

`Round26CHTwoLockAlgebra.lean` peut formaliser le lift discret abstrait sans difficulté conceptuelle supplémentaire, mais la chaîne :

```text
zeta meromorphic
→ principe de l'argument sur un contour
→ comptage total N
→ points de Gram / phase theta
→ lift S_n=N(g_n)-n-1
```

n'est pas actuellement une simple instanciation d'un théorème Mathlib identifié par cet audit.

De même, aucune brique Hardy-Z/Turing/Rosser spécifique n'est certifiée disponible.

## Discipline

Codex compilation mission : ne pas inventer cette couche pendant le correctif CH/CI.

Mission mathématique ultérieure, si décidée :

1. auditer d'abord les objets zêta déjà propres au repo ;
2. réutiliser `meromorphicOrderAt`, diviseurs et intégrales de courbes ;
3. construire le principe de l'argument minimal requis ou trouver un théorème Mathlib plus récent non repéré ;
4. seulement ensuite adapter le lift discret aux points de Gram ;
5. ne jamais introduire `N=N0`, `W=0` ou une borne Turing terminale comme prémisse.

Statut :

```text
READY_MADE_ARGUMENT_PRINCIPLE_FOUND = false
READY_MADE_TURING_ROSSER_FOUND      = false
READY_MADE_HARDY_Z_GRAM_FOUND       = false
MEROMORPHIC_ZERO_ORDER_BRICKS        = true
CURVE_INTEGRAL_BRICKS                = true
```
