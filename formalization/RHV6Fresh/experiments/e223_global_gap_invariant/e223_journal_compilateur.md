# E223 — journal du compilateur

1. `lake build RHV6Fresh.Terminal.GlobalGapSignature` : compilation réussie au premier essai (16 théorèmes ; seuls avertissements :
   longueur de ligne, comme dans les autres modules).
2. `lake env lean experiments/e223_global_gap_invariant/GlobalGapProbes.lean` : quatre erreurs `unsolved goals`, aucune autre.
   - `probe1_global_domination` (l. 31) : deux buts, `rZeroRadialPosition ↑w ≤ 1 / 2` et `‖zeroPoint (canonicalZero 1)‖ ≤ ‖zeroPoint w‖`,
     avec `hCross` (horizon exact du membre haut) en contexte.
   - `probe2_gap_compatibility` (l. 41) : `rZeroRadialPosition ↑z = 1 / 2`. En contexte : `hz` et `hOff` (les trois obligations des
     écarts pour `ρ` et pour `ρ + 1/4`, identiques) et `hTel`.
   - `probe3_noncompensation` (l. 52) : `False`, avec `hRec` (reconstruction lissée exacte) et `hEsc` (horizon) en contexte.
   - `probe4_amplitude_frequency` (l. 59) : `rZeroRadialPosition ↑z = 1 / 2`, avec `hRel` (relation amplitude–fréquence) en contexte.
3. Correction : `Nat.infinite_setOf_prime` (déprécié) remplacé par `Nat.infinite_setOfPred_prime`.
4. Lecture : dans les sondes 2 et 4, le contexte contient la même obligation pour un profil décalé et pour le vrai zéro. Le
   compilateur montre ainsi que ces obligations ne séparent pas les deux.
