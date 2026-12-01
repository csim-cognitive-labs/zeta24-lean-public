# E305 — Raccords fixés par les deux bornes de chaque écart premier (2026-10-15)

Énoncé de l'auteur : la contribution d'un même zéro à chaque intervalle `[p_n, p_{n+1}]` est fixée par les deux bornes ; tous les
intervalles sont soumis simultanément aux mêmes lois spectrales ; « zéros authentiques et contributions fixes + grammaire exacte des
écarts ⟹ raccords obligatoires non déplaçables ».

Lean (build principal, `Terminal/FixedGapRaccords.lean`, 16 théorèmes, 5 objets, axiomes standard) : contribution = une primitive aux
deux bornes ; télescopage sur toute chaîne ; **un point de parties réelle et imaginaire positives est déterminé par ses contributions
sur les seuls écarts premiers au-delà de tout rang** (`prime_gap_contributions_determine_point`, `trueZero_determined_by_prime_gaps` ;
lacune E301 fermée, seule `log p_n → ∞` est utilisée) ; un déplacement radial change les contributions au-delà de tout rang ; la
propriété vaut pour toute partie réelle `> 0` (`exists_offline_point_with_fixed_raccords`) ; lecture de ligne ⟺ ON
(`prime_gaps_line_reading_iff`, caractérisation) ; hypothèse de l'auteur `NoMixedHeight` écrite, impliquée par RH, non dérivée ;
profil d'une arrivée basse sous elle, sans contradiction (`low_arrival_fixed_raccords_profile`).

Protocole sans biais (déclaré dans `e305_fixed_gap_raccords.py`) : aucune insertion ni remplacement dans la famille de ζ ; aucune
normalisation ; seuls zéros hors ligne = zéros AUTHENTIQUES de la fonction de Davenport–Heilbronn, à leur propre hauteur (calculés et
vérifiés, `|f| < 1e-15`) ; reconstruction aveugle (grille de départ sans la valeur vraie) ; rien conclu sur un OFF de ζ.

| Test | Résultat |
|---|---|
| T1 forme fermée contre quadrature (12 points × 200 écarts) | PASS, err rel max 7,4e−11 |
| T2 télescopage, chaînes 12/24/36/entière, 304 points | PASS, 3,4e−14 |
| T3 reconstruction aveugle depuis 600 écarts premiers (rang ≥ 24) | FAIL déclaré : grille `T ∈ [1,200]` ne couvrait pas ζ n°100 (236,52) |
| T3b amendement déclaré, grille `[1,400]` | PASS : 12/12 points (ζ n°1,2,3,10,100 ; 4 OFF et 3 ON de Davenport–Heilbronn), `|Δβ|, |ΔT| ≤ 2e−13` ; ζ n°300 hors couverture : échec attendu (contrôle négatif) |
| T4 `β' ∈ {0,25 ; 0,4 ; 0,49 ; 0,499 ; 0,51 ; 0,75}` à `T₁` | PASS : écarts différents au-delà des rangs 100, 1000, 5000, 9000 ; écart relatif min de queue 0,011 (β' = 0,499) à 16,5 |
| T5 premier ON, canal lissé brut, 5000 zéros, 480 écarts | enveloppe maximale sur 100 % des écarts (identité) ; contribution réelle la plus grande sur 65,6 % ; part médiane 2,3 % de la somme des modules (observation) |
| T6 Davenport–Heilbronn, hauteurs OFF contre ON (65 ON sur [80,180]) | distances 1,95 / 1,79 / 1,84 / 1,47 ; aucune hauteur partagée (observation propre à f, non transférée à ζ) |

Portée : les raccords sont non déplaçables pour tout zéro, hors ligne compris : l'énoncé encadré est vrai et compilé ; il identifie,
il ne contraint pas `β`. Le but `:400` est inchangé.
