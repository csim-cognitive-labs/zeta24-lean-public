# E348 — candidats d'inégalité arithmétique (2026-10-20)

- **MESURE** (a) exposant d'amplitude par mode, premiers seuls (E311) — zêta (T̂, b, σ) [(14.135, 0.5, 0.0001), (21.022, 0.5006, 0.002), (25.012, 0.5001, 0.0005), (30.414, 0.4892, 0.0112), (32.935, 0.4996, 0.0013), (37.59, 0.502, 0.0037)] ; témoin (T̂, b) [(14.135, 0.5853), (21.023, 0.5861), (25.012, 0.5853), (30.41, 0.5738), (32.936, 0.5852), (37.593, 0.5877)] ; séparation min témoin − max(zêta + 3σ) = +0.0510
  - force : quantifié sur tous les zéros ⟺ RH (compilé : individualAmplitudeRigidity_all_iff ; par zéro : individualAmplitudeRigidity_iff ⟺ β = 1/2) ; c'est le but lui-même écrit sur l'amplitude ; critère (v) NON satisfait
- **CLASSÉ** (a) verdict — séparant zêta/témoin (critère iii OK), lu sur les premiers (i OK), mais équivalent à RH
  - force : ⟺ RH
- **MESURE** (c) pente d'amplitude de la contribution imposée par fenêtres (E324) — zêta : max |pente du besoin| 0.00327 (compatible avec 0) ; témoin : β_fenêtre − 1/2 ≥ 0.0768 (δ = 0.1)
  - force : besoin constant aux rencontres ⟺ zéro sur la ligne (compilé : need_constant_iff_not_shifted, ConstantNeed ⟺ ligne) ; loi quantifiée ⟺ RH (meeting_need_law_iff_riemannHypothesis) ; critère (v) NON satisfait
- **CLASSÉ** (c) verdict — séparant zêta/témoin, lu sur les premiers, mais c'est le but (besoin constant = partie réelle un demi)
  - force : ⟺ RH
- **MESURE** (b) résidu d'écart pondéré p^{−α}, poids exacts, 10^8 — exposant d'oscillation : zêta suit 1/2 − α (écart max 0.026, α < 0,9) ; témoin suit 1/2 + δ − α (écart max 0.515) ; α où zêta est borné et le témoin non (lecture à seuil −0,02) : [0.55, 0.6, 0.7, 0.75, 0.9, 1.0] — ATTENTION : l'exposant du témoin (≈ +0,6 à α = 1/2) n'est pas une oscillation mais la DÉRIVE DU POIDS MOYEN (g_n − Λ_W(p_n) a une moyenne ≈ −log p·p^δ) : le monde témoin n'a pas de grammaire d'écarts propre, le critère (iii) n'est pas bien posé pour un résidu d'écart ; la seule lecture valide du témoin pour (b) est par le théorème compilé lui-même (la conclusion « tout zéro ≤ α » est fausse dans le témoin pour α < 1/2 + δ)
  - force : borné à α ⟹ tout zéro de partie réelle ≤ α (compilé : zero_free_of_weighted_residual, premiers seuls) ; α = 1/2 ⟺ RH ; pour contredire le gel il faut α < 1 − β_l (le miroir de la rupture), donc une bande sans zéro à l'intérieur de la bande critique
- **CLASSÉ** (b) verdict — critères (i) poids exacts OK, (ii) sans soustraction OK, (iii) non testable par la mesure (dérive du poids moyen), satisfait seulement par la conclusion du théorème compilé, (iv) ce n'est pas une borne du reste ni un comptage ; (v) : pas ⟺ RH pour α fixé > 1/2, MAIS la force nécessaire au but (α < 1 − β_l pour toute rupture) est une bande sans zéro de largeur positive, hors de tout résultat inconditionnel connu (région sans zéro classique : largeur nulle sur la ligne Re = 1) ; aucun candidat de démonstration
  - force : demi-plan sans zéro (E329 : plus petite proposition ouverte) ; non démontré
- **VERDICT** étape 4 : candidats survivants aux critères (i)–(v) — aucun : (a) et (c) sont le but ; (b) est un demi-plan sans zéro, de force intermédiaire mais sans voie de démonstration dans le dépôt ni dans Mathlib
  - force : le chaînon « reconstruction exacte ⟶ contacts du pas sortant figé » reste ouvert ; aucune implication ajoutée au contexte du but :854

2 s.
