# E308 — Rigidité radiale depuis les seuls premiers (2026-10-15)

Fichiers : `e308_prime_only_inversion.py` (protocole P1–P6), `e308b_weighting_windows.py` (amendement déclaré), sorties
`e308_output.txt`, `e308b_output.txt`, `e308_results.json`, `e308b_results.json`, CSV `e308_fits.csv`, `e308b_fits.csv`,
`e308_prime_events.csv`, figures `e308_fig1_prime_spectrum.png`, `e308_fig2_ABC_horizons.png`, `e308_fig3_beta_by_mode_weighting.png`.
Reproduction : `python3 e308_prime_only_inversion.py .` (≈ 13 min) puis `python3 e308b_weighting_windows.py` (≈ 45 min).

Résultats :
1. Lean (`Terminal/PrimeOnlyRadialRigidity.lean`, 8 théorèmes) : la séparation stricte d'E304 était fausse (retirée de la chaîne) ;
   rigidité E305 ≠ égalité des parties réelles ; exposant commun ⟺ profils proportionnels ; sous l'ancre, loi de conservation ⟺ RH.
2. Inversion (`E308_PRIME_ONLY_INVERSION.md`) : 13 fréquences = 13 premières hauteurs ; `β₁` ∈ [0,488 ; 0,528] ; `β = 1/2` imposé
   ne dégrade pas la prédiction. Observations.
3. Chaîne (`E308_RH_CLOSURE.md`) : première implication non démontrée = conservation au premier changement de régime.
4. Build (`E308_BUILD_AUDIT.md`) : EXIT=1, une erreur, `DemonstrationChain.lean:401`, `⊢ False`.

`RH_FOUND=FALSE`.
