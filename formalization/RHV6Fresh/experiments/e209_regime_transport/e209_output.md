# E209 — invariants du passage entre zéros ON consécutifs

[PASS] Hauteurs publiées strictement croissantes : un point par hauteur sur 4999 passages (fibre numérique = 1) — écart min 0.0433
[PASS] R1 : ΔN = ΔN₀(signes) = 1 sur 299/299 passages (observation) — 299/299
[PASS] R2 : 0 < Δθ/π < 2 sur les 299 passages (observation) — min 0.291, max 1.993
R2 bis : |Δθ/π − 1| > 1/2 sur 48/299 passages (irrégularités de Gram ; aucune loi)
[PASS] R3 : |ΔS| < 1 sur les 299 passages (observation) — max |ΔS| 0.993
[PASS] R4 : pas π/T contracté et contacts C_k emboîtés (k = 1..3) sur 299/299 (théorème, toute position radiale)
[PASS] R5 : rang + 1 et premier partagé p_min(e) = Occ(l) par construction (théorème M^Z = M, EV + 1)
[PASS] R6 : |corr(classe mod 6, Δθ/π)| < 0,15 et |corr(classe, ΔS)| < 0,15 (la grammaire n'ordonne pas le passage) — 0.116, -0.116
[PASS] Sur 999 passages, Δθ/π sort de ]0, 2[ au moins une fois : R2 n'est pas une loi (observation étendue) — min 0.138, max 2.202
Δθ/π : moyenne 0.9985 (≈ 1 par Riemann–von Mangoldt), écart-type 0.367
Décalage extremum–contact log(D₁/C₁) = (π/2 − arctan 2T)/T : 0.00250 à T₁, 0.000002 à T₃₀₀ ;
  il vaut arctan(1/(2T))/T pour un membre ON (`extremum_contact_offset`) ; sa valeur pour β ≠ 1/2 est arctan(β/T)/T : lire β exige
  une précision ε < (1/2 − β)/(2(T² + 1/4)) (`offset_reading_separates`, E207) ; aucune lecture indépendante des zéros ne l'atteint.

Ce qui serait candidat à une loi de conservation : une relation définie sans la conclusion ON et globalement démontrable.
- R4, R5 sont démontrées mais AVEUGLES à la position radiale (vraies pour toute β).
- R1, R2, R3 sont définies sans β mais ne sont pas des lois : R1 ⟺ (ON ∧ simple) sur l'intervalle ; R2 est violée (Gram) ;
  R3 est fausse à l'infini (S non bornée, Selberg). Aucune n'a de possibilité de preuve globale indépendante de RH.

RÉSULTAT : 8 PASS, 0 FAIL ; durée 147 s
