# E223 — Lean : identités exactes et quatre sondes de la propriété globale manquante

- **Module permanent, FERMÉ** : `RHV6Fresh/Terminal/GlobalGapSignature.lean`, importé par `RHV6Fresh.lean`. Il contient 16
  théorèmes et 2 objets (`signatureGap`, `gapVariation`), sur les axiomes standard, sans `sorry` ni `admit`. La chaîne terminale
  `DemonstrationChain.lean` n'est pas modifiée.
- **Sondes EXPÉRIMENTALES** : `GlobalGapProbes.lean`. Elles sont hors du graphe de build : le fichier n'est pas importé et pas
  couvert par le glob du lakefile. Il se compile seul par `lake env lean experiments/e223_global_gap_invariant/GlobalGapProbes.lean`.
  Il contient quatre `unsolved goals` volontaires et aucun `sorry`, `admit` ni axiome. Sortie brute : `probe_raw.log`.
- Journal : `e223_journal_compilateur.md`.

## Identités exactes A–G

| | Identité | Théorème | Statut |
|---|---|---|---|
| A | variation sur un écart `= (b^ρ − a^ρ)/ρ = ∫_a^b t^{ρ−1}`, `≠ 0`, enveloppe `(b^β − a^β)/β`, télescopage | `gapVariation_eq_integral`, `signatureGap_ne_zero`, `signatureGap_norm_le`, `gapVariation_telescope` | nouveau |
| B | rapport d'amplitude de deux Tours `x^{β_l−β_e}‖ρ_e‖/‖ρ_l‖` | `successive_tower_ratio` | existant |
| C | hiérarchie ON (rapport constant `< 1`, partout) | `onLine_amplitude_hierarchy` | nouveau (composé de `onLine_tower_hierarchy`) |
| D | seuil de croisement, membre haut et membre bas | `upper_member_exact_horizon`, `lower_member_below_iff`, `mirror_pair_crossing_profile` | 2 nouveaux |
| E | reste = membre + autres membres + queue (canal lissé, `x > 1`, convergence absolue) | `remainder_eq_member_add_others`, `smoothedRemainder_eq_tsum_residueTerm` | existant |
| F | paire miroir paire en `d` | `mirrorPairTerm_even`, `pairOverDouble_even` | existant |
| G | contacts ↔ `(β, T)` : `T = π/log(C_{k+1}/C_k)`, `β = T/tan(T log C_k)` | `inversion_from_consecutive_contacts` | existant |
| — | décalage radial : intégrande `× t^d`, enveloppe `× b^d` | `radial_shift_integrand`, `signatureGap_shift_norm_le` | nouveau |
| — | compatibilité avec tous les écarts vraie pour tout `s` | `gap_signature_constraint_vacuous` | nouveau |
| — | relation amplitude–fréquence pour toute `β` | `amplitude_frequency_relation_all_beta` | composé |

## Les quatre sondes

| Sonde | Énoncé | Composé | But résiduel (`probe_raw.log`) | Hypothèse minimale qui fermerait | Contre-modèle |
|---|---|---|---|---|---|
| 1 domination globale | `InsideField (canonicalZero 1) w` pour tout `w` | croisement exact, `lower_member_prisoner` | `β_w ≤ 1/2` et `‖ρ₁‖ ≤ ‖ρ_w‖` | aucun membre haut, soit la captivité universelle (⟺ RH sous l'ancre, `captivity_iff_insideField`, `no_upper_canonical_iff_riemannHypothesis`) | membre haut `1/2 + d` : dépasse en `x_cross` (E218) |
| 2 compatibilité des écarts | `β = 1/2` | `gap_signature_constraint_vacuous` pour `ρ` ET pour `ρ + 1/4`, télescopage | `β = 1/2` | aucune : les obligations des écarts tiennent pour tout `s` | profil `ρ + 1/4` en contexte (E219) |
| 3 non-compensation | `False` sous `1/2 < β_w` | `smoothedCanonical_hasSum`, horizon exact | `False` | une borne du complément d'exposant `< β_w` (bande sans zéro, `prime_blocks_iff_zero_free`) | E221 : compensation libre sur fenêtre (résidu < 1 dedans) |
| 4 rigidité amplitude–fréquence | `β = 1/2` | `amplitude_frequency_relation_all_beta` | `β = 1/2` | aucune relation `F(β, T) = 0` de ζ n'est connue hors de `β = 1/2` | la relation vaut pour toute `β` |

Fidélité à ζ : les quatre énoncés portent sur les vrais zéros (`TrueZero`), sur le canal lissé démontré et sur les premiers
(`Nat.nth Nat.Prime`) ; rien n'est remplacé par une somme incorrecte. L'ancre `h₁` est un théorème du dépôt (`anchor_canonical_one`) ;
elle est reçue en hypothèse parce que le module de la chaîne porte le but ouvert et ne peut pas être importé.

## Conclusion

Toutes les identités globales formalisées (A–G) sont vraies pour toute partie réelle. Aucune sonde ne se ferme. Les buts
résiduels sont `β = 1/2`, ou `False` sous un membre haut, et chaque hypothèse qui les fermerait est ⟺ RH ou ⟺ une bande sans zéro.
`E223_LEAN_INVARIANT` : identités démontrées, aucun invariant contraignant.
