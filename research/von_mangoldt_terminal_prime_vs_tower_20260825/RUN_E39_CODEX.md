# RUN E39 — dernier premier de la sommation et pivot de la tour

## Autorité

Lire les cinq documents maîtres, CLAUDE.md et AGENTS.md avant toute conclusion.

Entrée unique :

- `research/five_zero_rank_aligned_tower_20260825/results.json`

Sources formelles courantes à contrôler :

- `ZetaLogDerivVonMangoldt.lean`
- `ExplicitFormulaBridge.lean`
- `ZeroPrimeGrammarCapture.lean`
- `ZeroPrimeExperimentRecovery.lean`

## Question

Pour chacun des cinq zéros de E38, comparer le pivot rang-aligné avec :

1. le dernier premier inférieur ou égal au contact gauche du premier étage ;
2. le dernier premier inférieur ou égal au contact droit du premier étage ;
3. les nouveaux premiers franchis entre les deux contacts ;
4. les contributions de von Mangoldt franchies entre les deux contacts ;
5. l’écart premier terminé par le pivot.

## Protocole causal

- ne fournir aucun premier ni pivot supplémentaire ;
- reprendre sans modification les cinq traces et leurs contacts de E38 ;
- reconstruire les nombres premiers par arithmétique entière ;
- déterminer les derniers premiers uniquement à partir des deux bornes ;
- comparer ensuite ces résultats au pivot déjà enregistré par E38 ;
- auditer séparément les étages supérieurs ;
- distinguer la somme de von Mangoldt, qui contient les puissances de premiers, du canal des seuls premiers obtenu après séparation arithmétique.

## Interdictions

- ne pas renommer la fonction de von Mangoldt en tour ou en pivot ;
- ne pas prétendre que la sommation choisit sa borne ;
- ne pas prétendre que les contacts sélectionnent indépendamment le pivot ;
- ne pas transformer cinq concordances en loi universelle ;
- ne pas conclure RH ;
- ne pas utiliser E35 ou E36.

## Verdicts obligatoires

- FIRST_FLOOR_LEFT_TERMINAL_PRIME_EQUALS_WINDOW_LEFT
- FIRST_FLOOR_RIGHT_TERMINAL_PRIME_EQUALS_PIVOT
- FIRST_FLOOR_NEW_PRIME_EQUALS_PIVOT
- FIRST_FLOOR_VON_MANGOLDT_INCREMENT_IS_PIVOT_ONLY
- FIRST_FLOOR_PRIME_GAP_SEQUENCE
- HIGHER_FLOOR_TERMINAL_PRIME_EQUALS_PIVOT_COUNT
- FINITE_ONE_TO_ONE_ZERO_PIVOT_RELATION
- INDEPENDENT_HEIGHT_TO_PRIME_FUNCTION_PROVED
- VON_MANGOLDT_SELECTS_BOUND
- RIEMANN_HYPOTHESIS_PROVED
