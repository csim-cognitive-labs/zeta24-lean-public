# E67 — récupération de la cellule géométrique historique (E44 / E45 / E60 / E64)

Date : 2026-09-19. Lean : `formalization/RHV5Fresh/RHV5Fresh/Off/HistoricalCellRecovery.lean`.

Question : les expériences historiques produisaient-elles la cellule effective `(C⁻, C⁺)` par
un voyage géométrique sans premier, objet que la formalisation aurait remplacé par un
sélecteur d'adresse ? Réponse par les équations des scripts, reproduites avec les formules Lean.

Formules historiques (lues dans les scripts) :

- E44 `forward_contacts(beta, gamma, stage, branch)` :
  `A = exp(stage(atan2(γ,β)+branch·π)/γ)`, `B = exp(stage(atan2(γ,β)+(branch+1)π)/γ)` ;
  toutes les répliques sans premier : `stage=1`, `branch=0` (« principal-branch control »).
- E44 conjugaison : `γ ↦ −γ`, `branch ↦ −branch−1` ⇒ `(A,B) ↦ (B,A)` (sur `ρ̄`).
- E45 `private_branch_containing_pivot(gamma, pivot) = ⌊(γ·log p − φ)/π⌋`, gelé dans E60 `ROWS`.
- E60 : même `reference_prime` lu dans les cellules du membre et du miroir, étage de capture
  `m` choisi jusqu'à ce que le pivot soit dans les deux cellules.

Résultats (`RESULTS.txt`, 15 zéros, mpmath 80 décimales) :

```
E44_CONTACTS_VS_LEAN_INCIDENCE_MAX_ERR = 4.99e-12   (= précision de stockage 12 chiffres)
CONJUGATION_SWAP_MAX_ERR               = 0
E45_BRANCH floor == ceil-1 == E60 k    = 15/15      (= countingAddress / canonicalAddress)
CANONICAL_CELL_CONTAINS_PIVOT          = 15/15, singleton 15/15
ORIGIN_BRANCH0_PRIME_FREE              = 15/15
MIRROR_IS_LOG_TRANSLATION (Δ)          = exact, |Δ| < 1/T² 45/45 — jamais une permutation
ORIENTED_READING_LATER_LE_EARLIER      = 90/90
DISTINCT_MZ_OCC_CELLS_READ_DIFFERENT   = 45/45      (pivots p_n, p_{n+1} distincts)
```

Conclusion : la seule cellule historique sans premier est la branche 0 (`baseContacts`, vide
de premier) ; la seule cellule historique portant le premier est sélectionnée par le pivot
(`canonicalAddress`). L'inversion `C⁻/C⁺` est la conjugaison `ρ̄`, non le miroir `1−ρ̄`,
qui translate de `Δ`. Le « même premier 100 % » de E60 provient d'un pivot commun aux deux
membres : il présuppose `Occ_MZ z = Occ_MZ z*` (S7). Aucune formule historique ne produit
une branche `k ≠ 0` à partir de `(β, T)` seuls : la donnée manquante est l'objet S7.
