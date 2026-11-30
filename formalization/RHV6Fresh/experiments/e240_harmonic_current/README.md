# E240 — courant harmonique individuel

![E240 — rapport des courants réduits Q(t) et variation entre deux contacts](e240_fig.png)

Script : `e240_harmonic_current.py` (1 s) ; sorties : `e240_output.md`, `e240_metrics.json`, `e240_tests.csv`. Sonde Lean hors
build : `ProbeE240_TwoContactCurrent.lean` (journal `.out.txt`). Arrivées hors ligne : HYPOTHÉTIQUES.

**Démontré (Lean, `Terminal/HarmonicCurrentTransport.lean`, 18 théorèmes).** `u' = (d + iT)u` ; `J = Im(ū u') = T e^{2dt}` ;
`K = e^{2dt} = ‖u‖²` ; `Q = K₂/K₁ = e^{2(d₂ − d₁)t}` ; B `Q(t) = 1` en `t ≠ 0` ⟺ `d₁ = d₂` ; C `Q(t₁) = Q(t₂)`, `t₁ ≠ t₂` ⟺
`d₁ = d₂` ; D `Q` constant ⟺ `d₁ = d₂` ; `Q` strictement monotone si `d₁ ≠ d₂`. A : contre-modèle
`winding_admissible_current_free` (grille admissible pour toute `β ∈ ]0, 1/2[`, `Q ≠ 1` au contact). E : départ ON,
`Q(C_k) = Q(C_k')` ⟺ `radialFactor l = 1` (`contact_current_transport_iff`).

**Mesuré (7 PASS).** Identité du courant à 7·10⁻⁹ ; 20 arrivées hypothétiques (4 passages × 5 profondeurs) : grille admissible
dans tous les cas, `Q(C_0) ≠ 1`, variation entre deux contacts exactement `1 − e^{−2dπ/T_e}` (4,3·10⁻² à `T₁`, 1,2·10⁻³ à `T₃₀₀`,
`d = 0,1`) ; 299 passages authentiques : `Q ≡ 1` (données ON).

**Lecture.** B, C, D sont des implications vraies pour tout `(d₁, d₂)` : elles DÉTECTENT l'égalité, aucune obligation
indépendante ne l'impose. Le test C est en outre la réécriture exacte de l'égalité des rapports de normes d'E216
(`two_point_current_iff_norm_ratio`). La sonde réécrit le but `:399` en `Q(log C_0) = Q(log C_1)`.

Verdict : `HARMONIC_CURRENT_IDENTITY = PROVED ; A = REFUTED (contre-modèle) ; B, C, D = caractérisations ;
TWO_CONTACT_CURRENT_TRANSPORT = CIRCULAR (⟺ but, ⟺ E216)`.


## Correction (audit radial total, E242, 2026-10-13)

Le courant a été recalculé au signal exact `x^ρ/ρ` (`exactCurrent_eq`, `exactCurrentRatio_eq`) :
`J₂/J₁ = (T₂‖ρ₁‖²)/(T₁‖ρ₂‖²)·Q`. La variation relative entre deux contacts est IDENTIQUE au cas unitaire. Les tests B, C, D
restent des caractérisations ⟺ même `β` (`exactCurrentRatio_two_points_iff`). Le test E reste ⟺ but
(`exact_current_transport_iff_radialFactor`). Statut : CORRECTED, conclusions inchangées. Résultats historiques conservés
ci-dessus.
