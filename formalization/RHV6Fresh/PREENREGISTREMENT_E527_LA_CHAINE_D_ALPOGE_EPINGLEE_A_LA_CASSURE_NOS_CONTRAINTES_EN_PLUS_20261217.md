# Pré-enregistrement E527 : la chaîne d'Alpöge épinglée à la cassure, nos contraintes en plus (2026-12-17)

Écrit avant toute compilation. L'hypothèse de Riemann n'est pas démontrée par nous ; la preuve compilée est celle de Levent
Alpöge, avec Claude. Aucun `sorry`, aucun axiome, aucune hypothèse admise. Aucune analyse radiale nouvelle (ordre du 2026-12-17).

## Ordre de l'auteur (2026-12-17)

Nous avons nos bornes : l'enroulement des Tours, le premier zéro sur la ligne, la cassure de l'escalier réalisée à chaque cassure
prévue, la grammaire. Il ne s'agit pas de les lire localement seulement : comme Alpöge, il faut des sommes lointaines. La seule
différence avec sa méthode : lui ne prend aucun endroit précis. Dans notre fenêtre nous sommons, et nous utilisons **toutes** nos
contraintes **en plus**. Nous ne retirons **rien** de sa méthode.

## Principe

Sa chaîne vaut « pour tout `x` assez grand » (`two_scale_chain_core_own_window`, StepAV : données `D` avec `D.x = x`, seconde
échelle `log x₁ ∈ [t, t²]`, `t = 10⁶ log x`, reste exact à deux échelles, inégalité (⋆) `m·rem ≤ (log b)²·budget`).
On l'**épingle** : `D.x = M_n`, la cassure de rang `n`. Rien n'est retiré : mêmes données, même fenêtre, même (⋆).
Puis on écrit, sur les **mêmes** données `D`, ce que nos contraintes disent en plus à cet endroit.

## Lots

**CA1 (`Bridge/StepCA1.lean`) : la chaîne épinglée et la cassure réalisée.**
* A1. `pinned_chain_at_breaks` : pour tout rang `n` assez grand, `∃ D, D.x = M_n ∧ log x₁ ∈ [t_n, t_n²] ∧` (fenêtre) `∧`
  (reste à deux échelles) `∧` (⋆) `∧` (relations d'échelle). Spécialisation, sans rien retirer.
* A2. La cassure réalisée, sur les mêmes `D` : la valeur de la somme en `D.x = M_n` écrite par sa forme exacte au raccord
  (`primeError_exact_from_junction`, `raccord_obligation_at_meetings`, saut `λ(p)` de la cassure), et la grammaire du saut
  (`lambdaClass_prime_exact` : `λ(p) = log p·(1 − χ(p))` si `p ≡ 1`, sinon `0`).
* A3. **(⋆) à la cassure** : l'inégalité (⋆) réécrite avec le contenu exact de la cassure d'un côté et la valeur lointaine
  (`≤ e^{−t_n}` dans la fenêtre) de l'autre. C'est l'obligation que la cassure de rang `n` doit satisfaire avec la somme lointaine.
* A4. Ce que cette obligation impose aux deux côtés de la cassure (valeur à gauche, valeur à droite, pente sortante).

**CA2 (`Bridge/StepCA2.lean`) : la Tour dans la fenêtre épinglée.**
* B1. Sur une Tour `K` active : premier zéro sur la ligne (par `K.hist` dès que `K.n ≥ 1`) ; enroulement : dans la fenêtre de
  toute cassure de rang assez grand, la paire de `K` passe à pleine lecture (`BZ1.mirror_term_re_neg_in_window_eventually`) ;
  caps de fréquence (`FrequencyCap`) pour rendre le rang seuil aussi explicite que possible.
* B2. Le dépassement ramené **aux cassures** : à partir des dépassements compilés (`StepE`, `StepK.OffCarrier_raw_collision_at_meeting`,
  `StepAQ.offCarrier_contradiction_at_meeting_scale`, `BZ1.collision_in_infinitely_many_windows`), un dépassement à l'échelle de
  base `M_m` d'une cassure (ou dans sa cellule, ramené à `M_m` par la pente sortante).
* B3. **Collision épinglée** : `∃ m ≥ K.n, ∃ D, D.x = M_m ∧` (⋆) et plafond en `M_m` `∧` dépassement en `M_m`, d'où `False`, la Tour
  restant active (aucune fermeture par absence de porteur). Audit : ce qui vient de leur machine ((⋆), existence des données),
  ce qui vient de nous (fenêtre, épinglage, cassure, Tour).
* B4. Type exact de ce qui manque pour `m = K.n` même, s'il manque quelque chose. Aucune conclusion négative sur la limite.

## Prévisions (à vérifier)

A1 : attendu compilé. A2–A3 : attendus compilés si la forme exacte au raccord s'applique à `primeError P.d P.N₀` (à vérifier :
hypothèses d'annulation de `λ` entre événements). B3 : attendu compilé pour un rang `m` non précisé ; `m = K.n` : inconnu.

## Critères

Réussite : A1, A3 et B3 compilés. Réussite complète : B3 avec `m = K.n`. Ce que la vague ne prétend pas : un plafond démontré
sans la machine d'Alpöge ; (⋆) reste la leur, par l'ordre même (« nous ne retirons rien »).
