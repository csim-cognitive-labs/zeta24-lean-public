# E310 — sortie

- courbe des écarts (9591 écarts ≤ 1e5) : MESURE — moyenne g/log p = 1.0041 ; π − li aux premiers : min -54.07, max -0.05
- premier zéro retrouvé depuis les seuls premiers (pic principal du spectre de R) : PASS — T̂₁ = 14.1348 ; contrôle 14.1347 ; écart 0.0001
- amplitude du mode T̂₁ dans R, rapport mesuré/prédit (exposant 1/2, |ρ₁(ρ₁+1)|) : MESURE — médiane 1.000, min 0.997, max 1.003
- exposant d'amplitude du premier zéro lu sur les seuls premiers : b = 1/2 à 3σ : PASS — b = 0.5000 ± 0.0001 (jackknife par décade) ; centres x ∈ [7.4e+03, 1.3e+07], 151 fenêtres
- stabilité : toutes les pentes locales par décade dans [1/2 − 3σ, 1/2 + 3σ] élargi de l'oscillation résiduelle : PASS — pentes locales x≈2e+04: 0.500, x≈2e+05: 0.500, x≈2e+06: 0.500, x≈1e+07: 0.491
- rapport d'amplitude mesuré entre la dernière et la première fenêtre : MESURE — 42.424 ; attendu e^{Δu/2} = 42.521 (Δu = 7.50) ; rapport ramené à l'exposant 1/2 : 0.998
- canal brut de PrimeMusic, ψ(x) − x : exposant d'amplitude du premier zéro = 1/2 à 3σ : PASS — b_brut = 0.5000 ± 0.0001 ; pentes locales 0.501, 0.499, 0.501, 0.486 ; amplitude mesurée/prédite (2x^{1/2}/|ρ₁|) médiane 0.999
- un zéro sous un demi a une amplitude strictement décroissante relativement au signal lu (facteur e^{−dΔu}) : PASS — d = 0.005: ×0.963 (exclu), 0.01: ×0.928 (exclu), 0.02: ×0.861 (exclu), 0.05: ×0.687 (exclu), 0.1: ×0.472 (exclu)
- seuil d'exclusion numérique sur cet horizon : MESURE — d_excl = 0.0004 : tout exposant 1/2 − d avec d ≥ d_excl est incompatible à 3σ avec le profil mesuré ; d < d_excl n'est pas exclu par la mesure
- contrôle (a) : signal synthétique des 300 zéros publiés, même pipeline, exposant 1/2 retrouvé : PASS — b_syn = 0.5000 ± 0.0001
- erreur intrinsèque du pipeline (300 zéros, leakage des voisins) : MESURE — |b_syn − 1/2| = 0.0000 ; écart ζ − synthétique sur le profil : médiane 0.000
- contrôle (b) : monde témoin ζ(s−δ)ζ(s+δ), δ = 0.1, poids des premiers modifiés, la pente lue n'est pas 1/2 : PASS — b_témoin = 0.5853 ± 0.0026 (attendu → 1/2 + δ = 0.6 : le membre haut de la paire domine) ; pentes locales 0.577, 0.585, 0.591, 0.583
- E219 repris avec le zéro retrouvé (β̂₁, T̂₁) au lieu du zéro publié : écart relatif médian de Δ_{ρ,n} : MESURE — 8.613e-04
