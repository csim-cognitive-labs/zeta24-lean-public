# E372 — tentatives de fermeture (sondes hors build)

Contexte reconstruit mot pour mot depuis `authentic_engaged_cascade_forbids_insertion` (première rupture `n`, profil, gel, contacts,
reconstruction imposée, bande, profil OFF). Ancre `probe_anchor` redémontrée dans chaque fichier depuis les certificats de rectangles
(copie de `h15` de `low_member_above_28`). Chaque sonde : 1 seule erreur du compilateur (`unsolved goals`), aucun `sorry`.
Messages complets : `out_P1.txt` … `out_P6.txt`. Compilation : `lake env lean experiments/E372_ClosureAttempts_ZeroFreeBand/ProbeP<k>.lean`.
Aucune sonde n'est importée (RHV6Fresh.lean non modifié).

## P1 bande + gel + fibre — ÉCHEC avec but
Faits consommés : `hBand`, `hFrozen`/`hFreeze`, `interlacingOffset_eq`, `second_zero_radial_le_mirror`, `thm_zeroMemberPrecedes_iff_height_radial_lex`.
Calcul compilé : `δ_0 = (arctan(T/β_s) − arctan(T/β_n))/T` (`hδ0`), puis `δ_0 < 0` (`hδneg`, car β_n < β_s à même hauteur) et
`δ_0 > −(π/2)/T` (`hδlow`). La bande ne borne δ_0 que par ces deux côtés ; `hFrozen` (δ_1 = δ_0) est compatible : aucun fait contraire.
But résiduel (copie) : `⊢ False`, avec en contexte `hδ0, hδneg, hδlow, hb1..hb4`.
Classement : échec avec but (rien dans les faits ne contredit δ_0 ∈ ]−π/(2T), 0[).

## P2 comptage — RÉDUITE
Faits : `passage_count_step_eq_fiber`, `two_le_fiberCount_of_low`, `low_member_deficit_ge_two`, `upperCount_mod_two`, historique ⟹ `W(T_e)=0`.
Compilé : `hCost : N(T_e) + 2 ≤ N(T_l)`. Sous-but obtenu par `suffices … by omega` :
`⊢ fiberCountWithMultiplicity (rZeroHeight ↑(canonicalMember n)) < 2`
Classement : réduite à « la fibre à T_l est un point simple » (⟺ pas de comptage < 2 : `passage_count_step_lt_two_iff`), plus fort que RH
(exige la simplicité) ; aucun théorème compilé ne borne la fibre.

## P3 rigidité finie — RÉDUITE (but équivalent à False dans ce contexte)
Construction Fin 2 = {rupture, miroir}, coefficients `pairCoeff = −m/(ρ(ρ+1))` (non nuls), α = β−1/2 et 1/2−β_n, même T ; lemme
`residueTerm_exp` : terme lissé en `x = e^u` normalisé par `x^{1/2}` = `expSum`. Compilé : `hPairUnbounded : ¬ ∃ B, ∀ u ≥ 0, ‖expSum c α T u‖ ≤ B`
(par `finite_exponential_sum_bounded_imp_nonpos` : α_miroir > 0). Réduction de l'objectif par `suffices` à :
`⊢ ∃ B, ∀ (x : ℝ), 1 ≤ x → ‖nontrivialZeroResidueTerm x (memberIndex ↑(canonicalMember n)) + nontrivialZeroResidueTerm x (memberIndex ↑(mirrorMember (canonicalMember n)))‖ ≤ B * √x`
Disponible : exposant 1 seulement (`smoothedRemainder_linear_growth`), donc après normalisation `x^{1/2}` croissance `√x`, pas bornée.
Attention : ce but est réfuté par `hPairUnbounded` dans le même contexte, donc équivalent à `False` : la rigidité finie n'ajoute pas de route,
elle réécrit le problème (borne du complément `followingSum`/reste d'exposant < 1 − β_n, ou borne √x).
Classement : échec avec but ; réduite à une borne du reste (⟺ RH / bande sans zéro).

## P4 G4 + blocs — RÉDUITE à l'exposant < 1
Acquis compilé : `|primePart N − N²/2| ≤ (log 4 + 5 + 2 log 3)·N^{1+1}` (transitions acquises) ; `g4_on_primes` (instance de
`weighted_orientation_log_mul_sub_bound` sur `Nat.nth Nat.Prime (i+2)`, signes ±1 arbitraires : `|Σ …| ≤ N log N`, exposant 1+ε) ;
mais G4 borne seulement l'orientation G15 − G51 (partie antisymétrique) ; le total G11+G55+G15+G51 (partie symétrique) et le canal de caractère
`W1 − W5` (L(χ₃)) ne sont pas bornés. Fermeture par `mirror_closes_of_prime_blocks`. But résiduel (copie) :
`⊢ ∃ θ C, θ < 1 - rZeroRadialPosition ↑(canonicalMember n) ∧ ∀ (N : ℕ), 2 ≤ N → |primePart N - ↑N ^ 2 / 2| ≤ C * ↑N ^ (1 + θ)`
Classement : réduite à un énoncé qui est une bande sans zéro (`prime_blocks_iff_zero_free`), ⟺ RH quantifiée.

## P5 synchronisation + bande — RÉDUITE
Faits : `imposed_contribution_eq` (rupture, suivant, miroir), `residueTerm_norm`, `zeroTerm_norm`, `mirror_zeroTerm_norm`, `hBand`.
Compilé : modules exacts `m·x^{β}/(‖ρ‖‖ρ+1‖)` (rupture) et `m·x^{1−β}/(‖ρ*‖‖ρ*+1‖)` (miroir). Fermeture par `radial_le_of_remainder_growth` sur le miroir.
But résiduel (copie) :
`⊢ ∃ θ C, θ < 1 - rZeroRadialPosition ↑(canonicalMember n) ∧ ∀ (x : ℝ), 1 < x → ‖smoothedRemainder x‖ ≤ C * x ^ θ`
Acquis : θ = 1 seulement. Classement : réduite à une croissance du reste d'exposant < 1 − β_n (⟺ bande sans zéro, nature RH).

## P6 mots de régime / fibre — ÉCHEC avec but (caractérisation ⟺ RH)
Faits : `regime_entry_diagonal`, `junction_vertical_vertical`, `cascade_resumes_after_fiber`, `riemannHypothesis_iff_no_regimeEntry`.
Compilé : la rupture n'est suivie d'aucun pas vertical (`hNoVV`) ; tout pas vertical depuis la hauteur T_l part de β > 1/2 et arrive à β ≤ 1/2.
Aucun théorème compilé n'interdit un départ vertical depuis β > 1/2 : `passage_exit_radial_ge_half` n'impose que 1/2 ≤ β_e et
`junction_horizontal_vertical` IMPOSE β > 1/2 à la jonction H·V. L'instance V·H est exactement la clause de `riemannHypothesis_iff_no_regimeEntry` (⟺ RH).
But résiduel (copie) : `⊢ False`.
Classement : échec avec but ; les règles de jonction sont des caractérisations ⟺ RH.
