# E243 — synchronisation par écart des zéros et des puissances de premiers

Script unique et déterministe : `e243_gap_synchronization.py` (≈ 45 s). Sorties : `e243_output.md` (tout ce qui est affiché),
`e243_metrics.json`, tableaux CSV (`t2_*`, `t3_*`, `t4_*`, `t5d_*`, `t6_*`, `t7_*`). Zéros : Odlyzko publiés, 5000 premiers
(T ≤ 5447), `experiments/data/odlyzko_zeros1_first5000.txt`. **Aucune normalisation** : on travaille avec les densités brutes
`x^{ρ−1}` et les intégrales brutes d'écart `Δ_{ρ,n} = ∫_{p_n}^{p_{n+1}} x^{ρ−1}dx = (e^{ρb} − e^{ρa})/ρ = 2h e^{ρm} sinh(ρh)/(ρh)`.
Pour des zéros en ligne, `|x^{ρ−1}| = x^{−1/2}` est la même amplitude pour tous (aucune division nécessaire) ; seules les fréquences
`T_j` et donc les phases `T_j log x` diffèrent. Aucun fichier Lean n'est touché ; ce document ne dit rien sur la vérité ou la
fausseté de l'hypothèse de Riemann.

Loi par écart testée : `Σ_ρ Δ_{ρ,n} = C_n := g_n − [ψ₀(p_{n+1}) − ψ₀(p_n)] − ½[log(1 − p_{n+1}^{−2}) − log(1 − p_n^{−2})]`, avec
`ψ₀(p_{n+1}) − ψ₀(p_n) = ½Λ(p_n) + ½Λ(p_{n+1}) + Σ Λ(q)` (puissances de premiers strictement dans l'écart). Les sommes sur les zéros
sont symétrisées (ρ et ρ̄) : `2 Re Δ`.

Statuts : **PASS** = critère numérique fixé avant lecture atteint ; **MESURE** = mesure rapportée sans critère ; **DIAGNOSTIC** = test
hypothétique, aucune conclusion de vérité. Décompte final : 8 PASS, 0 FAIL, 1 MESURE, 1 DIAGNOSTIC (T1, T2, T3, T4, T5a, T5c, T5d, T6 ;
T5b ; T7). Deux premiers essais avaient produit des FAIL qui venaient du test et non du phénomène (voir « Corrections de test »).

## T1 — formes closes : PASS
Pour 300 tirages aléatoires `(ρ, a<b)` : forme différence, forme sinh et quadrature de Gauss–Legendre coïncident (erreur relative max
`2,4·10⁻¹²`, `1,1·10⁻¹¹` ; relative à `∫|e^{ρt}|dt` : `8,6·10⁻¹⁴`) ; version oscillateur unité `2h sinc(Th) e^{i(Tm−θ)}` : `6,3·10⁻¹¹`.
Portée : identités exactes.

## T2 — loi par écart, canal ψ : PASS
`S_N(n) = Σ_{j≤N} 2 Re Δ_{ρ_j,n}` contre `C_n`, tous les écarts `p < 2000` (303) et `p < 10⁴` (1229), sommes brutes et Cesàro `(1 − T_j/T_N)`.
Médiane de `|S_N − C_n|` (p < 2000, Cesàro) pour N = 10, 100, 1000, 5000 : `2,51 ; 1,75 ; 0,26 ; 0,059` ; erreur relative médiane à
N = 5000 : `3,1 %` (brut `4,1 %`) ; `|C_n|` médian `2,63`. Pour `p < 10⁴`, N = 5000 : erreur médiane `0,52`, relative `14 %` : la
convergence est plus lente quand `p` croît, car la coupure du filtre `π/h ≈ 2πp/g` dépasse la plage des 5000 zéros (voir T4).
Portée : la loi est vérifiée numériquement à la troncature près (T ≤ 5447), elle ne dépend d'aucune hypothèse sur les zéros.

![loi par écart](fig2_loi_par_ecart.png)

## T3 — loi par écart, canal J (comptage / li) : PASS
Quadrature de Gauss–Legendre en `t` (nœuds adaptés à `T·h`), 95 écarts `p < 500`. Médiane `|S^J_N − C^J_n|` (Cesàro) : `0,276 ; 0,086 ;
0,014 ; 0,0032` ; relatif médian à N = 5000 : `1,3 %`. Cible `C^J_n = Δli − ΔJ₀ − ∫ dt/(t(t²−1)log t)`.

![canal J](fig7_canal_J.png)

## T4 — filtre sinh/sinc : PASS (formule), MESURE (parts)
`|Δ| = e^{m/2}·2h·|sinh(ρh)/(ρh)|` vérifiée contre mpmath (40 chiffres, mêmes abscisses) : erreur relative à l'échelle du filtre
`6,6·10⁻¹⁶`. (La différence directe `e^{ρb} − e^{ρa}` en double a un bruit d'annulation de `5·10⁻⁹` : c'est la forme fermée qui est la plus précise.)
Coupure `T ≈ π/h ≈ 2πp/g` : médiane 3727. Part de `Σ_j|Δ_j|` portée par `T_j < π/h` : médiane `0,86`, par tranche de `p` :
`0,12` (p < 100), `0,41` (100–1000), `0,95` (1000–10⁴). Sous `T < 0,1/h` le poids est plat : `|Δ| / (g p^{−1/2})` médian `0,999`
(5–95 % : `0,998–1,000`).

![filtre sinc](fig1_filtre_sinc.png)

## T5a — battements contre superposition linéaire : PASS
N = 300, p < 2000. `C_n` est linéaire en `S_N` : Pearson `+0,92`, `R² = 0,85`, pente `0,94`. Le terme croisé `|S|² − Σ|Δ_j|²`
(les battements, qui n'existent que dans l'intensité) : Pearson `+0,31`, Spearman `−0,40`, `R² = 0,10` ; diagonale : `+0,90` ; intensité `|S|²` : `+0,64`.
Portée : corrélations sur 303 écarts à N = 300 (troncature non négligeable) ; elles caractérisent la dépendance linéaire, ne démontrent rien d'autre.

## T5b — contacts : MESURE
Contacts de la Tour brute `x^ρ/ρ` (`C_k(j) = exp((θ_j + kπ)/T_j)`, `θ_j = arctan 2T_j`), N = 1000, p < 2000. Part des couples (écart, zéro) avec un
contact dans l'écart : `0,84` ; part de `Σ|2Re Δ|` portée par ces zéros : `0,66` (inférieure à la part en nombre : ces zéros sont de haute
fréquence, donc filtrés). `corr(C_n, S_contact) = +0,67`, `corr(C_n, S_sans) = +0,82`, `corr(C_n, S_total) = +0,985` ; accord de signe `0,62 / 0,80 / 0,987`.
Sous-ensembles aléatoires de même taille que l'ensemble des zéros à contact : corr `+0,915 ± 0,008`, signe `0,89`. Mesure : la somme restreinte
aux zéros à contact reproduit **moins bien** `C_n` qu'un sous-ensemble aléatoire de même taille ; la somme complète est nécessaire. Les contacts ne portent pas la correction
spécifiquement.

![mécanisme](fig5_mecanisme.png)

## T5c — synchronisation distributionnelle : PASS
`F_X(t) = e^{t/2} Σ_j 2cos(T_j t) e^{−T_j²/(2X²)}` (somme brute `Σ e^{ρt}` lissée), X = 300, 800, 1500, `t ∈ [0,5 ; log 200]`, comparée au côté premiers
`e^{t/2}·[G_X * (e^{t/2} − e^{−t/2}/(e^{2t}−1)) − Σ Λ(n) n^{−1/2} G_X(t − log n)]`, `G_X` gaussienne d'écart-type `1/X` (le lissage en `T` est une convolution en `t` avant la
multiplication par `e^{t/2}`). Pointes négatives en `log p^k` : décalage médian du minimum `0,03–0,04/X` ; hauteur mesurée/prédite (côté premiers complet)
médiane `1,000` pour les trois X ; hauteur des pointes isolées sur `Λ(n)X/√(2π)` : `0,999` ; biais positif hors pointes `⟨F/e^t⟩ ≈ 0,97–0,98`
(fond `e^t` auquel s'ajoute la contribution des pointes voisines et la queue gaussienne) ; résidu RMS relatif hors pointes `< 10⁻⁴` (X = 300, 800), `1,5·10⁻³` (X = 1500, troncature à 5000 zéros).

![synchronisation distributionnelle](fig3_synchronisation_distributionnelle.png)

## T5d — biais de Landau : PASS
`L_X(x) = Σ_{T_j≤X} cos(T_j log x)` pour X de 500 à 5447, pente ajustée contre `−Λ(x)/(2π√x)` : sur 60 puissances de premiers (≤ 200), rapport médian `0,9996`
(min `0,995`, max `1,013`) ; erreur absolue médiane sur `Λ` estimé `0,003`. Milieux d'écart (163, `Λ = 0`) : sur les 35 « résolus » (distance logarithmique
à une puissance de premier ≥ `2π/500`), `|Λ̂|` max `0,040` (aucun biais linéaire) ; sur les 128 non résolus, `|Λ̂|` atteint `5,15` : ce n'est pas un biais, c'est la queue
`~Λ/(2π√x·u)·sin(Xu)` du noyau d'une puissance de premier voisine (distance logarithmique `u`) sur une plage finie en `X` (par ex. x = 882, voisin 883).

![biais de Landau](fig4_biais_landau.png)

## T6 — monde témoin W_δ = ζ(s−δ)ζ(s+δ) : PASS
Zéros `ρ_j ± δ` (tous hors ligne), poids `Λ(n)(n^δ + n^{−δ})`, fond `x^{1+δ}/(1+δ) + x^{1−δ}/(1−δ)`, zéros triviaux `δ−2k`, `−δ−2k` (k ≤ 40). Loi par écart contre sa
cible propre `C^δ_n` (p < 2000) : erreur relative médiane à N = 5000 (Cesàro) `3,08 %` pour δ = 0,1 et δ = 0,25, comme pour ζ. Explication
mesurée : `C^δ_n / (C_n (m^δ + m^{−δ}))` s'écarte de 1 de `5·10⁻⁷` (δ = 0,1) et `2·10⁻⁶` (δ = 0,25) en médiane, `m` milieu géométrique : à l'ordre un le poids est constant sur un écart (symétrie autour de `m`), donc l'erreur relative est la même que pour ζ.
Les amplitudes ne sont plus communes (`x^{δ−1/2}`, `x^{−δ−1/2}`). Portée : la loi par écart est une identité de formule explicite, vraie dans un monde hors ligne avec ses propres poids.

## T7 — DIAGNOSTIC (zéros hypothétiques, aucun vrai zéro)
Le zéro 1 est remplacé par la paire `½ ± d + iT₁`. Défaut d'insertion (poids 1+1 remplace 1) : `|D|` médian `0,30 ; 0,38 ; 0,78` pour `d = 0,05 ; 0,1 ; 0,2`. Défaut de déformation à compte
conservé (poids ½+½) : médian `0,0129 ; 0,0531 ; 0,2415`, soit `≈ 5,2–6,0 · d²` (paire en `d`). Avec `K` coefficients réels libres sur les zéros `2…K+1` et
`G` écarts consécutifs ajustés (p ≈ 100) : pour `K ≥ G` résidu dans les écarts ajustés `≤ 10⁻¹²` (ajustement exact, coefficients parfois très grands, jusqu'à `349` pour K = G = 20) ; pour `K < G` résidu relatif médian `0,83` ; **hors des
écarts ajustés** résidu relatif médian `2,07`, minimum `1,09` : l'ajustement ne se transporte pas. Les équations par écart étant linéaires, un nombre fini d'écarts n'impose pas la position radiale par lui-même.
Portée : diagnostic sur famille finie ; aucune conclusion sur la famille authentique.

![monde témoin et paire](fig6_monde_temoin_et_paire.png)

## Corrections de test
(i) T4 avait d'abord échoué car le critère comparait la forme fermée à la différence directe en double (bruit d'annulation) ; comparée à mpmath, la forme est exacte. (ii) T5d avait échoué sur les milieux d'écart `x` proches d'une
puissance de premier (queue du noyau de Landau) ; le critère porte désormais sur les milieux résolus, les non résolus sont rapportés avec leur explication.

## Conclusion
- La loi par écart est la formule explicite intégrée sur l'écart : filtre en boîte `[p_n, p_{n+1}]`, d'où les poids `2 sinh(ρh)/ρ` (sinc pour un oscillateur unité), plats `≈ g p^{−1/2}` pour `T ≪ 1/h` et coupés vers `T ≈ π/h` (T2, T3, T4).
- La correction `C_n` est produite par superposition **linéaire** des contributions (`R² = 0,85` à N = 300, `corr = 0,985` pour la somme complète à N = 1000) ; les battements deux à deux n'existent que dans l'intensité et ne prédisent pas `C_n` (`R² = 0,10`) (T5a).
- Les contacts ne portent pas la correction spécifiquement : la somme restreinte aux zéros à contact reproduit moins bien `C_n` que des sous-ensembles aléatoires de même taille (`+0,67` contre `+0,915`) (T5b).
- Le mécanisme collectif est une synchronisation distributionnelle : biais positif `e^t` entre les puissances de premiers, pointes négatives de Dirac `Λ(n)` en `log n` (hauteurs `Λ(n)X/√(2π)` retrouvées à `10⁻³` près), biais de Landau `−XΛ(x)/(2π√x)` aux puissances de premiers et absent aux milieux résolus (T5c, T5d).
- La même loi tient dans le monde témoin hors ligne avec ses propres poids (T6).
- Des équations par écart sur un nombre fini d'écarts ne fixent pas la position radiale : un ajustement linéaire exact existe pour `K ≥ G` et échoue hors des écarts ajustés (T7, diagnostic).

## Lean (2026-10-13) : module fermé, sonde de fermeture du but `:399`, contrôle TDD
- `Terminal/GapSynchronization.lean` (13 théorèmes, 3 objets, axiomes standard, importé ; `DemonstrationChain.lean` non modifié) :
  `gapTerm_sinh` (`∫_a^b e^{ρt} = 2h e^{ρm} sinh(ρh)/(ρh)`, toute partie réelle), `unitGapTerm_sinc`, `gapTerm_onLine`, `gapTerm_eq_cpow`,
  `density_norm` (`‖x^{ρ−1}‖ = x^{β−1}`), `common_amplitude_iff` (amplitude commune en `x ≠ 1` ⟺ même partie réelle),
  `common_amplitude_mirror_iff` (membre et miroir ⟺ `β = 1/2`), `smoothed_gap_synchronization` / `prime_gap_synchronization`
  (loi par écart démontrée : `R(p_{n+1}) − R(p_n) = Σ_ρ (−m/(ρ+1))·∫_{p_n}^{p_{n+1}} x^{ρ−1} dx`, tous les vrais zéros), `gap_sum_linear`,
  `gapTerm_shift` (déplacement radial = repondération `e^{δt}`).
- Sonde hors build `ProbeE243_GapSync.lean` (`lake env lean experiments/e243_gap_synchronization/ProbeE243_GapSync.lean`, sortie
  `ProbeE243_GapSync.out.txt`) : hypothèses exactement celles de `radial_conservation_anchored` ; loi par écart, amplitude commune,
  règle de verticalité au membre atteint (`engaged_regime_kept`, antécédent = le but) et `no_sameHeight_iff_riemannHypothesis` en
  contexte : une erreur `unsolved goals`, but `radialFactor ⟨p.zLaterMember, hL⟩ = 1` inchangé.
- Contrôle TDD `probe_ProbeE243_control` : avec l'hypothèse AJOUTÉE `hSync` (amplitude commune de la densité du membre atteint
  et de celle du départ en `x = 2`), le corps se ferme par `common_amplitude_iff` : la synchronisation à amplitude commune EST le
  but (caractérisation) ; aucun théorème ne la fournit, la loi par écart ne la contient pas.
- Build principal `lake build RHV6Fresh` : EXIT=1, une erreur (`DemonstrationChain.lean:399`), signature 643740d74406 inchangée.

Portée : la loi de synchronisation par écart est démontrée et vérifiée numériquement ; elle est linéaire et vaut pour toute
partie réelle avec les poids correspondants (T6) ; l'amplitude commune des densités exactes est la caractérisation de la
ligne, pas une conséquence de la loi ; le but `:399` reste ouvert.

## Audit externe et reclassement des verdicts (2026-10-13, après E243)

Un audit collé par l'auteur a reclassé les verdicts d'E243 ; les mesures sont conservées, leur portée est corrigée.

| Test | Verdict initial | Verdict reclassé | Raison |
|---|---|---|---|
| T5a battements | BEATS_CARRY_CORRECTION = REFUTED | QUADRATIC_INTENSITY_AS_DIRECT_CORRECTION = REFUTED | la correction est linéaire par construction ; comparer une somme linéaire et son carré à une cible linéaire ne réfute que cet observable quadratique, pas les interférences de phases en général |
| T5b contacts | CONTACTS_CARRY_CORRECTION = REFUTED | CONTACTS_SELECTED_SUBSET = NOT_A_PREDICTOR | la sélection « au moins un contact dans l'écart » favorise les hautes fréquences ; la comparaison à des sous-ensembles aléatoires non stratifiés n'est pas neutre (E244 T5 la refait stratifiée par hauteur) |
| T5c distributionnel | PASS | PASS (diagnostic) | fenêtre gaussienne en fréquence : lissage ; la concordance des deux côtés d'une même formule lissée n'est pas une loi indépendante, et ne doit pas devenir une hypothèse de fermeture |
| T6 monde témoin | « la loi ne fixe pas β » | la loi par écart subsiste avec des zéros OFF lorsque l'arithmétique est elle-même modifiée | `W_δ` change à la fois les zéros, les coefficients et le fond ; il ne montre pas qu'une configuration OFF reproduit la synchronisation des premiers authentiques à poids inchangés ; ce dernier point est traité par la reconstruction exacte (E244, Lean `replacement_not_reconstruct`) |
| T7 ajustement | DIAGNOSTIC | DIAGNOSTIC | les coefficients de la formule explicite de ζ ne sont pas libres ; un système linéaire fini s'interpole avec assez de paramètres ; l'échec hors fenêtre n'est pas un théorème de rigidité |

Défaut central relevé par l'audit : `prime_gap_synchronization` (identité de sommation sur l'écart) et `common_amplitude_iff`
(l'égalité des amplitudes des densités caractérise l'égalité des parties réelles) ne sont reliés par aucun théorème ; le mot
« synchronisation » avait été attribué à une identité qui ne conserve aucune amplitude. Suite : E244
(`experiments/e244_amplitude_stable_sync/`, module `Terminal/AmplitudeStableSynchronization.lean`) écrit le contrat d'amplitude
stable et établit ce qu'il vaut.
