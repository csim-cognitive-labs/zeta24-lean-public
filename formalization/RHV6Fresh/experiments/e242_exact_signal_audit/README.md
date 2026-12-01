# E242 — audit radial total : signal exact `x^ρ/ρ` contre représentations normalisées (2026-10-13)

Script : `e242_exact_signal_audit.py`, 10 s, 16 PASS, 0 FAIL (`e242_output.md`, `e242_metrics.json`).
Lean : `Terminal/ExactSignalArchitecture.lean` (41 théorèmes, 18 objets, importé).
Sonde hors build : `ProbeE242_ExactCurrent.lean`. Elle laisse exactement le but `:399`, réécrit en égalité des courants
EXACTS aux deux premiers contacts du départ (`ProbeE242_ExactCurrent.out.txt`).

Les configurations hors ligne sont HYPOTHÉTIQUES : ce ne sont jamais des zéros de ζ.

## Résultats

| Partie | Résultat | Statut |
|---|---|---|
| A — inventaire Lean | 614 occurrences ; mode unitaire dans 3 fichiers (`HarmonicRestoringLaw`, `HarmonicCurrentTransport`, `HarmonicCrossCurrent`), aucun importé par la chaîne | `e242_lean_inventory.csv` |
| B — inventaire des scripts | 172 scripts : EXACT 79, EXACT+UNIT 2, UNIT 3, ZERO_SANS_TERME 73, SANS_ZERO 15 | `e242_script_inventory.csv`, `e242_experiment_status.csv` |
| C1–C2 | forme polaire, `|F| = x^β/|ρ|`, Re, Im, conversions `E = (e^{t/2}/ρ)U` | démontré (Lean) et vérifié (1e−13) |
| C3 | inversion exacte des trois premiers zéros depuis leurs contacts absolus : `(1/2, T)` à 1e−9 ; annulations de `Im U` en `kπ/T` pour toute `β` | phase `θ` perdue par le mode unitaire |
| C4, C4′ | `J = T e^{2βt}/|ρ|²` ; E240 recalculé : variation entre contacts identique, constante `(T_l|ρ_e|²)/(T_e|ρ_l|²)` ∈ [0,673 ; 0,995] | E240 CORRECTED, conclusions inchangées |
| C5, C5′ | `W₁₂ = A[T₂cos ΔΦ + β₂ sin ΔΦ]` ; annulations ON→ON en `(kπ − θ₁)/ΔT`, décalées de `arctan(β₁/T₁)/ΔT = 5,1·10⁻³` | rotation `1/ρ̄₁` |
| C6 | paire miroir : partie croisée unitaire `2T` pour toute `d` ; exacte `< ` double ON (écart −5,0·10⁻⁵ à `d = 0,1`, −7,95·10⁻⁴ à `d = 0,4`, `T₁`) | E241 CORRECTED ; détecteur `d²` |
| C7 | interférence exacte avec déphasage `θ₁ − θ₂` | vérifié |
| C8 | part de `1/ρ` dans `∂log|F|/∂β` ≤ 3,6·10⁻³ de celle de l'exposant | mesuré |
| D | ON→ON, ON→OFF bas, ON→OFF haut (miroir bas), fibre mixte : contrats tenus partout ; seul le test deux points (⟺ but) sépare | aucune exclusion |
| 4.4 | contacts absolus + `M` + `1/ρ` + deux écarts : 1 075 cas, 0 violation | INDEPENDENT_CLOSURE_CONSTRAINT = NOT_PROVED |
| E2 | canal J : RMS au comptage exact 0,391 → 0,334 → 0,315 → 0,298 (fond, + zéros 1, 2, 3) | mesuré |

## Figures

**Figure 1 — géométrie exacte des trois premières Tours.** Partie réelle de `x^ρ/ρ` et enveloppe `±x^β/|ρ|`. Les contacts
`C_k` sont produits par `(β, T)` seuls ; les premiers sont marqués sur l'axe.

![géométrie](e242_fig1_geometrie_exacte.png)

**Figure 2 — champ de comptage autour de `li`.**
- Canal J : `J(x) = Σ_{p^k ≤ x} 1/k`, fond `li(x) − log 2`, puis contributions `−2 Re Ei(ρ log x)` des zéros 1, 2, 3.
- `π(x)` est tracé comme canal distinct.
- En bas : le complément (zéros omis plus troncature).
- `x^ρ/ρ` n'est jamais ajouté à `li`. L'intégrale `∫_x^∞ dt/(t(t²−1)log t)` (< 0,15) est omise ; l'omission est signalée.

![champ](e242_fig2_champ_li.png)

**Figure 3 — interférences des Tours 1 et 2, exact contre unitaire.**
- Amplitude : le mode unitaire s'annule à chaque battement, le signal exact ne s'annule pas.
- Phase, partie réelle, partie imaginaire.
- Courant croisé (annulations décalées) et courants individuels (multiple réel, aucune perte).

![interférences](e242_fig3_interferences.png)

**Figure 4 — ON contre paire miroir hypothétique à la hauteur `T₁`.**
- Contributions de Chebyshev avec conjugués.
- Amplitudes `cosh`.
- Déphasage initial `θ₊ − θ₋` porté par `1/ρ`.
- Partie croisée exacte relative au double ON, nulle en unitaire.

![miroir](e242_fig4_on_off_miroir.png)

## Verdict

- Le signal exact restaure `1/ρ`. Cela corrige deux interprétations (E240 : constante ; E241 : aveuglement miroir) et ajoute
  des détecteurs (contacts absolus, annulations, écart `d²`).
- Aucune contrainte indépendante n'est obtenue : toutes les quantités sont des fonctions de `(β, T)` qui existent pour toute
  `β`.
- Le but `:399` reste ouvert.
