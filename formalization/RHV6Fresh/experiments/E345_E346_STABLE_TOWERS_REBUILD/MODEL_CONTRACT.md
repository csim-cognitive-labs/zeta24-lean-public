# MODEL_CONTRACT — trois objets par zéro, conversions démontrées (reconstruction E345/E346, 2026-10-20)

Zéro non trivial `ρ = β + iT`, paramètres intrinsèques CONSTANTS ; coordonnée `u = log x`.

| Objet | Définition | Invariants | Lean |
|---|---|---|---|
| A. Mode harmonique intrinsèque | `H(u) = A cos(T u + φ_H)`, `A = 2/|ρ|`, `φ_H = π − arg ρ` | `A`, `T`, `φ_H` constants | partie réelle de `−2·NormalizedZeroMode.eval` |
| B. Tour complexe normalisée | `Q(u) = exp(i(T u − θ))`, `θ = arctan(T/β)` | `|Q| = 1` (`normalizedMode_norm`), `d(phase)/du = T` (`normalizedMode_phase_hasDerivAt`), `Q(u + π/T) = −Q(u)` (`normalizedMode_half_turn`) | `NormalizedZeroMode` (`Terminal/StableTowerSignals.lean`) |
| B'. Tour de contacts | `C_k = exp((θ + kπ)/T)`, `log C_{k+1} − log C_k = π/T` | pas constant par Tour (`contactTower_pitch`) ; `Q(log C_k) = (−1)^k` (`normalizedMode_re_at_contact`, `_im_at_contact`) | `ContactTower` |
| C. Contribution exacte au comptage | `S(x) = −2 Re Ei(ρ log x)`, `d_j = S(p_{j+1}) − S(p_j)` | enveloppe VARIABLE `≈ 2x^β/(|ρ| log x)` ; densité `dS/du = −2 e^{βu} cos(Tu)/u` (phase NULLE) | aucun objet (`Ei` absent de Mathlib) ; densité = `counting_modulation_eq_raw_derivative` ; `d_j = ∫` : `zeroLocalContribution_eq_real_integral` |
| Terme exact de la formule explicite | `E(u) = e^{ρu}/ρ = x^ρ/ρ` | enveloppe `e^{βu}/|ρ|` | `ExactZeroSignal`, `zeroTerm` |

Conversions démontrées :
1. `E(u) = (e^{βu}/|ρ|) · Q(u)` — `exact_eq_envelope_mul_normalized`, `zeroTerm_eq_envelope_mul_normalized` (forme polaire `exactSignal_polar`).
2. `−2 Re E(u)/√x = e^{(β−1/2)u} · H(u)` ; sur la ligne `= H(u)` (contrôle numérique à 1e−15 ; conséquence de 1).
3. Contacts = abscisses où `Q` est réel : `Im Q(log C_k) = 0`, `Re Q(log C_k) = (−1)^k`.
4. Déplacement radial `β → β'` : `Q_β = e^{i(θ' − θ)} Q_{β'}` — phase constante seulement, fréquence et module invariants (`normalizedMode_radial_shift_is_constant_phase`) ; paire miroir : même fréquence (`mirror_modes_same_frequency`).
5. Densité de comptage : `Re(e^{ρu}) = e^{βu} cos(Tu)` — phase nulle, distincte de la phase `Tu − θ` du mode (`density_phase_ne_mode_phase`) ; décalage des extrema de `S` aux contacts `−arctan(β/T)/T` (`contact_vs_densitySignChange`).

Règle absolue : aucun théorème sur C n'est transféré à A ou B sans l'une des conversions 1–5 ; la variation d'enveloppe de C n'est jamais attribuée à une variation de `A`, `T` ou `β`.

Objet qui n'existe pas : « la Tour » tracée contre `x` avec une période variable. La période apparente en `x` vaut `x(e^{2π/T} − 1) ≈ 2πx/T` ; c'est le changement de coordonnée `u → x`, pas une modification de `T` (figure 0, `figure0_dilation_is_coordinate_effect`).
