# Audit E352 — stabilité de la grammaire et horizon de 5000 écarts

## Statut

Cette itération distingue strictement mesure, identité et fermeture mathématique.
Elle ne démontre pas une borne uniforme du reste et ne démontre pas RH à partir de
l'observation Fourier.

## Résultat expérimental

`e352_window_grammar_stability.py` compare les écarts des 5000 premiers écarts à
huit permutations aléatoires de la même suite. Les permutations conservent la
distribution des écarts et détruisent leur ordre.

À l'horizon 5000, l'énergie basse fréquence mesurée est pratiquement identique à
celle des contrôles permutés. En revanche, la concentration du pic spectral est
plus élevée dans la suite authentique. Cette différence est une mesure de
dépendance à l'ordre, pas une preuve de compensation uniforme.

Les transitions modulo 6 ont une entropie proche de deux bits et les quatre types
de transitions sont présents. Leur existence seule ne sélectionne donc pas un
ordre global ni une loi de raccord entre fenêtres.

## Raffinement Lean

`TDD_WindowGrammarStability.lean` établit :

1. le raccord additif exact des sommes de fenêtres ;
2. le fait que le contrôle local se propage seulement par l'inégalité triangulaire,
   et ne fournit pas à lui seul une compensation inter-fenêtres ;
3. qu'un contrôle uniforme des préfixes, avec correction arithmétique visible,
   implique RH par le théorème déjà compilé ;
4. qu'un contrôle critique signé des quatre transitions implique une borne de blocs,
   puis une famille de bornes epsilon du reste, et donc RH.

Le dernier point reste conditionnel : le module ne démontre pas le contrôle critique
des transitions depuis les premiers. La borne effectivement démontrée dans la base
reste l'exposant linéaire.

## Obligation restante

La piste 5000 doit maintenant produire une règle supplémentaire : ordre, exclusion,
compensation ou raccord entre fenêtres, suffisamment forte pour donner une borne
uniforme des sommes signées. Les données E352 ne justifient pas encore cette règle.
