# E204 — Les trois premières Tours dans le champ de comptage autour de li(x)

Script : `../e204_three_towers_li_field.py` (158 s ; 5000 zéros d'Odlyzko ; zéros 1–3 démontrés ON dans Lean).
Résultats et inventaire Lean : `e204_output.md`. Tables : `e204_contacts.csv` (tous les étages), `e204_restes_propages.csv`.

- Abscisse : `x` positif (échelle logarithmique). Ordonnée : valeur de comptage.
- Fond : `F = li − log 2 + ∫_x^∞`.
- Contributions du canal de comptage : `b_n = −2 Re li(x^{ρ_n})`, ajoutées successivement au fond.
- Comptage exact : `J₀` ; `π` est tracé seul.

![champ des trois Tours](e204_champ_trois_tours.png)

## Panneaux
- **A1, A2 — champ absolu.** Fond, `F + b₁`, `F + b₁ + b₂`, `F + b₁ + b₂ + b₃`, `J₀` exact, `π`. Les cercles marquent les contacts
  `X_k` de chaque zéro avec l'axe `li`.
- **B — même champ rapporté au fond.** L'axe horizontal est `li`.
- **C — contributions séparées.** Enveloppes `±2√x/(|ρ_n| log x)` ; contacts `X_k` (traits) ; extrema `D_k` (points). Le premier zéro
  domine, `b₂` et `b₃` restent sous son enveloppe.
- **D — complément et troncature.** Complément `R_J − (b₁ + b₂ + b₃)` et erreur de troncature `R_J − S_5000`.
- **E — reste propagé contre contribution propre.** Reste propagé `r_{n−1}(D_k)` (premiers − fond − zéros précédents) contre la
  contribution propre `b_n(D_k)`.
- **F — par étage.** Amplitude `|b_n(D_k)|` et rapport `|Δb_k|/L_k`.
