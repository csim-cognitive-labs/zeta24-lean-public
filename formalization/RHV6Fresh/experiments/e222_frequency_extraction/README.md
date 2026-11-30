# E222 — extraction des signatures `(β, T)` depuis les premiers

Script : `../e222_frequency_extraction.py` (32 s ; `Λ` exacte jusqu'à `10⁷`). Sorties : `e222_output.md` (5 PASS, 0 FAIL),
`e222_spectre.csv`, `e222_pentes.csv`, `e222_metrics.json`.

## Méthodes : signal, convergence, ce qui est isolé

| Méthode | Signal d'entrée | Ce qui est extrait | Ce qui reste | Exclut `β > 1/2` ? |
|---|---|---|---|---|
| M1 Fourier en `log x` (Hann, `u ∈ [log 10, log 10⁷]`) | `s(u) = (ψ(e^u) − e^u)/e^{u/2}`, premiers seuls | pics aux `T_n` (15/15, écart `≤ 0,0094`), hauteur × `|ρ|` = 1,000 ± 0,003 | les autres zéros dans la largeur `4π/(u₁ − u₀) ≈ 0,91`, la queue | non : il identifie `T` et l'amplitude |
| M2 amplitude glissante (fenêtres de longueur 6) | même signal ; `+` profil hyp pour le contrôle | pente `= β − 1/2` : zéros 1–5 `0,0000 ± 0,0001` … `−0,0002 ± 0,0027` ; hyp `d = 0,1` → `0,113 ± 0,011`, `d = 0,05` → `0,068 ± 0,017` | bruit des voisins ; `d = 0,002` n'est pas séparé (`0,027 ± 0,027`) | non : il identifie `β` sur un horizon fini |
| M3 exposant dominant | `max |ψ − x|` par fenêtre | `0,499` sur `[10², 10⁷]` | tout l'au-delà | non : c'est une observation ; `θ* = 1/2 ⟺ RH` |
| Transformée de Mellin, lecture du pôle (Lean) | série `Σ c_s x^s` | coefficients et exposants (`cpow_series_fibre_sum_zero`) | — | seulement sous une borne de croissance `C x^θ` (`radial_le_of_remainder_growth`), elle-même ⟺ bande sans zéro |

![extraction](e222_fig_extraction.png)

## Conclusion

L'extraction **identifie** `(β, T)` composante par composante ; c'est l'unicité spectrale, compilée. Elle ne **borne** pas `β`.
Une transformée qui retrouve `β = 1/2` sur `x ≤ 10⁷` n'est pas une preuve : un membre `β = 1/2 + d` n'est séparé qu'au-delà d'un
horizon où `d·(u₁ − u₀)` dépasse le bruit des autres zéros, donc jamais uniformément. La seule voie de borne connue, l'exposant de
croissance du reste, est équivalente à une bande sans zéro. Aucune borne indépendante n'est trouvée.

Limites : `x ≤ 10⁷` ; les fenêtres sont des instruments d'identité, non des preuves ; le profil hypothétique est placé entre
`T_10` et `T_11`, d'où un biais des voisins sur les petits `d`.
