# E220 — canal de comptage d'E204, contributions des zéros écart par écart

Script : `../e220_counting_channel_gap_contributions.py` (8 min ; 5000 zéros publiés, 9592 premiers ≤ 10⁵). Sorties :
`e220_output.md` (10 PASS, 0 FAIL), `e220_contributions_par_ecart.csv` (toutes les valeurs signées, 9591 écarts : `ΔJ0`, `ΔF`,
`ΔR_J`, `Δb_1..3`, `ΔS_3`, `ΔS_300`, `ΔS_5000`, `ΔC_3`, `ΔC_300`, `ΔC_5000`, `ΔR_π`, `ΔC^π_300`), `e220_statistiques.csv`,
`e220_metrics.json`.

## Conventions

- Le canal n'est **jamais** remplacé par les termes bruts `x^ρ/ρ`.
- `J0(x) = Σ_{q^k ≤ x} 1/k`, prise au milieu des sauts.
- Fond : `F(x) = li(x) − log 2 + ∫_x^∞ dt/(t(t²−1) log t)`.
- Contribution d'un zéro : `b_ρ(x) = −2 Re Ei(ρ log x)`, branche principale, la paire `ρ, ρ̄` étant regroupée.
- Reste : `R_J = J0 − F`.
- Complément **défini par différence** : `C_m = R_J − Σ_{j≤m} b_j`. Son existence n'est pas une borne.
- La formule explicite de Riemann `R_J = Σ_ρ b_ρ` est la référence. Elle n'est formalisée ni dans Lean ni dans Mathlib.
- Canal `π` : `π0 = Σ_{k ≤ log₂ x} μ(k)/k · J0(x^{1/k})`. Les termes `k > log₂ x` ont `J0 = 0` et une part nulle de la formule.
- Par écart : `ΔJ0 = 1 + Σ` (puissances `q^k`, `k ≥ 2`, strictement intérieures, poids `1/k`). 103 écarts sur 9591 en contiennent.

## Identité écart par écart

`ΔR_n = Σ_{j≤m} Δb_{j,n} + ΔC_{m,n}`, vérifiée pour `m = 1, 3, 300, 5000` à `1,8·10⁻¹⁵` près. C'est une vérification
arithmétique, puisque `C_m` est défini par différence.

## Figures

![contributions par écart](e220_fig_ecarts_canal_comptage.png)

![attribution](e220_fig_attribution.png)

## Résultats

| contribution | RMS par écart | signe commun avec `ΔR` | corrélation avec `ΔR` |
|---|---|---|---|
| zéro 1 | 0,0196 | 0,508 | 0,018 |
| zéro 2 | 0,0189 | 0,507 | 0,028 |
| zéro 3 | 0,0187 | 0,510 | 0,011 |
| trois zéros | 0,0335 | 0,510 | 0,032 |
| 300 zéros | 0,228 | 0,576 | 0,316 |
| 5000 zéros | 0,574 | 0,768 | 0,739 |

- Troncature, RMS aux premiers : `R_J` 4,16 ; `C_3` 3,20 ; `C_300` 1,04 ; `C_5000` 0,357 (maximum 1,94).
- Par écart, `|ΔC_5000|/|ΔR|` a pour médiane 0,74 et pour quantile 90 % 2,58. Le complément n'est pas petit écart par écart.
- Canal `π` : RMS de `R_π` 4,13, de `C^π_300` 1,05.

## Conclusions

- **Reconstruction : identité vérifiée, attribution COLLECTIVE.**
  - L'incrément du reste sur un écart n'est porté par aucun des trois premiers zéros : corrélation `< 0,03`, signe au hasard.
  - Seule la somme de milliers de zéros le reproduit.
- Comme dans E206, le reste d'un écart n'est pas attribuable à un zéro particulier.

Limites :
- `x ≤ 10⁵` ;
- la convergence de la formule explicite est conditionnelle et non démontrée dans le dépôt ;
- le complément n'est jamais une borne.
