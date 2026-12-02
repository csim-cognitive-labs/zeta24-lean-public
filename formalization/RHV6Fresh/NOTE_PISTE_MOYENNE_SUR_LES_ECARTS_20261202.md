# Note : piste d'un critère de Landau avec correctif, sous une condition en moyenne sur les écarts (2026-12-02)

Statut : **piste, non compilée, non démontrée**. Tenue à l'écart de Q475 et d'E494 sur décision de l'auteur.
Rien de ce qui suit n'est affirmé comme résultat.

## Origine

E490 (`primeError_le_max_add_sq`, compilé) : pour `0 < a < b` et `x ∈ [a, b]`,
`R(x) ≤ max(R(a), R(b)) + (b − a)²/(8·φ(M)·a²)`.

Entre deux rencontres consécutives `M_n < M_{n+1}`, écart `g_n = M_{n+1} − M_n`, le correctif est
`h(x) = g_n²/(8·φ(M)·M_n²)`.

E490 (`no_zero_of_meeting_power_gaps`) borne ce correctif point par point : il faut `g_n ≤ M_n^θ`, `θ ≤ 3/4`.

## La piste

Appliquer le critère de Landau à `R − h` au lieu de `R`. Si le plafond aux rencontres est d'exposant `β − 1`,
alors `R(x) − h(x) ≤ max(M_n^{β−1}, M_{n+1}^{β−1})` sur `[M_n, M_{n+1}]`.

La transformée de `h` sur l'intervalle `[M_n, M_{n+1}]` est de taille `(g_n²/M_n²)·(g_n/M_n)·M_n^{1−s}`.
Condition suffisante attendue pour qu'elle soit holomorphe sur `Re s > β` :

**`Σ_n g_n³ / M_n^{2+β} < ∞`.**

Elle est plus faible que la borne ponctuelle d'E490, mais reste une information sur les écarts : la borne de
Bertrand (`g_n ≤ M_n`) ne la donne pas.

## Ce qui reste à démontrer avant tout usage

1. L'holomorphie de la transformée de `h` sur `Re s > β` sous la condition.
2. Que les résidus de la transformée de `R` aux zéros ne sont pas modifiés par `h`.
3. Que le critère de Landau du paquet externe (`IsPolar.landau`) s'applique à `R − h` : sa classe `IsPolar` doit
   contenir cette fonction, ou le critère doit être redémontré pour elle.
4. Le passage du maximum `max(M_n^{β−1}, M_{n+1}^{β−1})` à un plafond en `x^{β'−1}`.
5. La condition elle-même pour les rencontres de Zeta24. Elle n'est pas formalisée dans nos dépendances.

## Lecture

Même démontrée, cette piste répond à la question du transfert des rencontres vers toutes les échelles. Elle ne
dit rien du rôle mathématique du raccord lui-même, qui reste l'objet de Q475.
