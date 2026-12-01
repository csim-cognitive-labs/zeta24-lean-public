# E241 — courant croisé et couplage par l'enroulement

![E241 — courants collectifs, paire miroir, fenêtre a → e → l → b](e241_fig.png)

Script : `e241_tower_coupling.py` (1,5 s) ; sorties : `e241_output.md`, `e241_metrics.json`, `e241_readings.csv`,
`e241_inventory.csv`, `e241_inventory.md` (23 théorèmes de couplage, signatures exactes lues dans les sources). Sonde Lean hors
build : `ProbeE241_Coupling.lean`.

**Démontré (Lean, `Terminal/HarmonicCrossCurrent.lean`, 15 théorèmes).**
`W₁₂ = e^{(d₁+d₂)t}[T₂ cos((T₂−T₁)t) + d₂ sin((T₂−T₁)t)]` ; partie symétrique
`e^{(d₁+d₂)t}[(T₁+T₂)cos + (d₂−d₁)sin]` ; courant collectif `= Σ_nΣ_m W_{nm}` ; deux ON : battement pur ; ON → OFF : enveloppe
`e^{dt}` ; paire miroir de même hauteur : partie croisée `2T` pour toute `d`, courant total `4T cosh²(dt)`, égal au double ON
⟺ `d = 0` ; même partie croisée que le double ON (`cross_current_mirror_eq_double`) ;
`Q(log x) = (‖Z_l‖/‖Z_e‖ · ‖ρ_l‖/‖ρ_e‖)²` et transport à deux abscisses ⟺ égalité des rapports de normes d'E216.

**Mesuré (9 PASS).** Identités à 6·10⁻¹⁴ et 1·10⁻¹³ ; partie croisée de la paire = `2T₂` exactement ; la différence des
fenêtres ON–OFF–OFF–ON et ON–double ON–ON est paire en `d` (aucun terme d'ordre 1) ; lectures aux contacts, au raccord et sur
les deux écarts : détecteurs (`≠` référence ⟺ `d ≠ 0`), aucune ne fixe `d` ; contre-modèle de flux : double ON et paire +
complément réel ont la même partie réelle (le canal arithmétique) et des courants différents (écart 38).

**Inventaire D et F.** Aucun des 23 théorèmes ne fixe la profondeur de l'arrivée sans la supposer. F1 (phase) : seul
`horizontal_term_phase_lock` relie deux phases, à même hauteur, et la paire miroir le satisfait : REFUTED. F2 (amplitude) :
identités pour toute `β`, égalité en deux raccords ⟺ même `β` : CIRCULAR. F3 (confinement) : F1 ∧ F2 ∧ grammaire laissent le
contre-modèle de grille admissible à courant libre : REFUTED.

Verdict : `CROSS_CURRENT_IDENTITY = PROVED ; CONTACT_PHASE_LOCK = REFUTED ; CONTACT_AMPLITUDE_LOCK = CIRCULAR ;
AUTHENTIC_TOWER_COUPLING = aucun`.


## Correction (audit radial total, E242, 2026-10-13)

« Paire miroir de même hauteur : partie croisée `2T` pour toute `d` » est vrai pour les modes UNITAIRES
(`mirror_cross_current_blind`). Pour le signal exact `x^ρ/ρ`, la partie croisée vaut `T e^{t}(1/‖ρ₊‖² + 1/‖ρ₋‖²)`, strictement
inférieure au double ON dès `d ≠ 0` (`exact_mirror_cross_lt_double`) : écart d'ordre `d²`, pair en `d`.

Le courant croisé exact `W₁₂ = A[T₂cos ΔΦ + β₂ sin ΔΦ]` porte le déphasage `θ₁ − θ₂`. Ses annulations sont décalées de
`arctan(β₁/T₁)/ΔT` (`exactCross_eq`, `exactCross_eq_rotated_unit`).

Ce sont des détecteurs. AUTHENTIC_TOWER_COUPLING reste « aucun ». Statut : CORRECTED. Résultats historiques conservés
ci-dessus.
