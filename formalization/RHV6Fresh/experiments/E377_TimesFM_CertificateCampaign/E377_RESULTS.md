# E377 — Campagne TimesFM unique orientée certificat (cinq vues, sept témoins)

Date : 2026-10-27. Exécution réelle, CPU, `/opt/internal-app/.venv` (timesfm 3.0.2, torch 2.13.0+cpu, poids locaux `google/timesfm-3.0-pytorch`, `local_files_only=True`). Fichiers : `e377_build_series.py` (séries, 11 s), `e377_run_timesfm.py` (255 prévisions, 789 s, `nohup`, journal `e377_run.log`), `e377_report.py` → `e377_tables.md`, résultats bruts `e377_timesfm_results.json`, séries `series/*.npz` + `series/metadata.json`. Rien n'est simulé : chaque nombre ci-dessous provient de ces fichiers.

Patron internal-app repris (`app/services/timesfm_forecasting.py`) : API réelle `TimesFM3Forecaster.predict_batch(contexts, horizon, past_future_covariates=…)` (covariables = lignes, longueur contexte+horizon) ; chaque prévision TimesFM est confrontée à deux bases déterministes indépendantes (dernier point ; tendance linéaire) ; verdict AGREE si |MAE_TF − MAE_lin| ≤ 10 %, sinon DIVERGE ; aucun repli muet ; `make_positive`/`max(0,·)` d'internal-app retirés (séries signées). Données d'internal-app non utilisées.

## 1. Données (état réel)
- Premiers ≤ 10⁷ (664 579), crible Λ exact ; 5 000 zéros d'Odlyzko (`experiments/data/odlyzko_zeros1_first5000.txt`, T ≤ 5 447,9). **Rectificatif (même jour)** : le catalogue de 2 001 052 zéros est la table publique `zeros6` d'Odlyzko, retrouvée et versionnée (`data/odlyzko_zeros6_2001052.txt`, SHA-256 identique à l'empreinte E2M) ; il est exploité dans E378. Aucun zéro n'a été fabriqué.
- Horloge 1 : `u = log x`, 9 211 points, `du = 10⁻³` sur `[10³, 10⁷]` (Nyquist `T = π/du = 3 142` : les zéros de rang > ~3 100 sont repliés par l'échantillonnage, ce qui est une propriété de la grille, identique pour toutes les séries comparées).
- Horloge 2 : rang du zéro `n = 1..5000` (T_n, écarts, Occ = p_n, p_min = p_{n+1}, Δ_n, cellule du pivot et contact C⁺ pour β ∈ {0,5 ; 0,45 ; 0,4 ; 0,3 ; 0,1}).
- Séries de type reste normalisées `R(x)/√x`, `R` = reste lissé de la formule explicite compilée (`smoothedRemainder`), fond trivial inclus. **Contrôle formule explicite** : `max|R_arith − R_spec(5000)|/√x = 1,2·10⁻⁵` ; **bruit de troncature** `max|R_spec(5000) − R_spec(2000)|/√x = 2,7·10⁻⁵`.
- Quartets OFF **synthétiques, contrefactuels** : le zéro authentique de rang n₀ ∈ {1, 10, 1000} (T = 14,13 ; 49,77 ; 1 419,4) est remplacé par `{β+iT, 1−β+iT}` + conjugués, β ∈ {0,45 ; 0,4 ; 0,3 ; 0,1}, dans la série **arithmétique** (`R_arith_OFF`) et dans la série spectrale.
- Témoins obligatoires (§8.4) : (1) authentique `R_arith` ; (2) sans information `G_noise` ; (3) grammaire permutée `G_diff_perm`, `G_sojourn_perm` (graine 377) ; (4) fréquences déplacées `R_spec_shift` (γ_n + 0,37) ; (5) quartets OFF ; (6) mêmes événements à β variable (séries de rang par β) ; (7) troncature K ∈ {500, 1000, 2000, 5000}.

Protocole : contexte 768 points, horizon 96, 5 origines chronologiques dans les 30 % finaux (aucune fuite), MAE moyenne sur les origines. Tableaux complets : `e377_tables.md`.

## 2. Résultats par vue (grille §8.5 du prompt maître)

### X1 — Vue D : signature spectrale OFF dans le reste authentique des premiers
- **Théorème candidat** : « un quartet OFF à (β, T) rend le reste des premiers anormal (moins prévisible) sur une fenêtre finie ».
- **Observables** : MAE TimesFM sur `R_arith_OFF(n₀,β)` / MAE sur `R_arith` (ratio OFF/ON) ; test croisé contexte ON → vérité OFF.
- **Résultat** (ratio OFF/ON ; décalage max |ΔR|/√x ; σ du reste ON = 3,9·10⁻³) :

| n₀ (T) | β=0,45 | β=0,40 | β=0,30 | β=0,10 |
|---|---|---|---|---|
| 1 (14,1) | 1,39 (1,7·10⁻²) | **0,85** (4,1·10⁻²) | **0,72** (2,3·10⁻¹) | 8,2 (5,9) |
| 10 (49,8) | 0,93 (1,4·10⁻³) | 0,88 (3,4·10⁻³) | 0,97 (1,9·10⁻²) | 1,21 (5,0·10⁻¹) |
| 1000 (1419) | 1,000 (1,7·10⁻⁶) | 1,005 (4,2·10⁻⁶) | 1,000 (2,4·10⁻⁵) | 0,96 (6,2·10⁻⁴) |

- **Lecture.** (a) À T = 1 419, aucun β n'est visible : le décalage (≤ 6·10⁻⁴) est sous σ et, pour β ≥ 0,3, sous le bruit de troncature (2,7·10⁻⁵) ; conforme au seuil analytique `x₀ = 10^{25…102}` du plan §G.4. (b) À T = 49,8, β = 0,45 et 0,40 sont invisibles (décalage < σ) ; seul β ≤ 0,3 modifie la série. (c) À T = 14,1 le terme du premier zéro est à lui seul ≈ la moitié de `R` (coefficient 2/|ρ(ρ+1)| ≈ 10⁻²), donc tout remplacement est visible immédiatement ; ce cas est déjà exclu par le certificat `N(15) = 1` (premier zéro ON, compilé). (d) **Fait qualitatif nouveau** : quand l'OFF est visible, la série devient **plus prévisible**, pas anormale (ratio < 1, gain contre la tendance linéaire 3× à 28× contre 1,2× pour l'authentique) : l'enveloppe `e^{(1/2−β)u}cos(Tu)` d'un seul mode croissant domine un fond de milliers de fréquences. Un détecteur d'anomalie est donc le mauvais instrument ; le bon est l'estimation du taux de croissance du mode dominant, c'est-à-dire l'exposant de `R` — précisément la quantité du no-go de Landau (§D.3).
- **Résultat invalidant** cherché : détection à T ≥ 50, β ≥ 0,45 sur x ≤ 10⁷ → non observé (cohérent, pas d'erreur de calcul). **Résultat justifiant une preuve** : aucun, la propriété détectée (« absence de mode croissant ») est l'exposant de croissance de `R`, équivalent à une région sans zéro (`mirror_pair_exponent_le`), donc RH une fois universel.
- **Lean** : aucune traduction nouvelle ; renvoie au verrou §J.2 du plan.

### X2 — Témoins 7 (troncature) et 4 (fréquences déplacées)
- Gain TimesFM contre la tendance linéaire : K=500 : 1,46× ; 1000 : 1,35× ; 2000 : 1,29× ; 5000 : 1,23× ; `R_arith` : 1,22× ; `E/x^{3/2}` : 1,23×. Plus le spectre est complet, moins la série est prévisible ; la série authentique et la reconstruction à 5 000 zéros ont des scores identiques (formule explicite exacte).
- **Fréquences déplacées (γ+0,37)** : gain 2,80×, meilleure prévisibilité que l'authentique. **La prévisibilité ne certifie donc rien d'arithmétique** : un spectre non arithmétique est « plus régulier » pour le modèle. Toute campagne qui conclurait d'un bon score à une propriété des premiers est réfutée par ce témoin.

### X3 — Vue C : grammaire mod 6 comme covariable du reste
- **Candidat** : « le canal différentiel (Σχ₃(p), séjours N11+N55−N15−N51) porte une information sur le reste `R` au-delà du canal commun ».
- MAE : covariables authentiques 4,97·10⁻³ ; **permutées 4,80·10⁻³** ; bruit 5,56·10⁻³ ; sans covariable 5,30·10⁻³. La grammaire permutée fait aussi bien (mieux) que l'authentique : écart 3,5 %, inférieur à la variance entre origines.
- **Verdict** : candidat réfuté empiriquement à ces échelles, en accord avec la cécité au rang près démontrée par `rfl` (plan §F.C1) et avec le monde témoin (§C). Lean : rien.

### X4 — Vue B : défauts demi-échelle
- **Candidat signé** : « `E(x) − ½E(x/2) ≤ 0` (ou `D₄ ≤ 0`) pour tout x grand ».
- Sur la grille : `E−½E(x/2)` négatif à 70,3 % des points, **max +1,97·10⁻² > 0** ; `D₄` négatif à 33,0 %, max +8,5·10⁻². Les deux changent de signe : tout candidat signé à ces échelles est **réfuté** (et, asymptotiquement, serait de toute façon un énoncé de région sans zéro, §D.2–D.3).
- Prévisibilité : `D₄` 1,30×, `E−½E(x/2)` 1,12× ; leurs contrefactuels OFF à β = 0,3 : 13–15× (même phénomène de mode dominant qu'en X1 ; les multiplicateurs `1−2^{1−ρ}`, `1−2^{−ρ−2}` ne suppriment rien).

### X5 — Vues A/E : temps-indice du zéro, marge, lecture du contact, raccord
- Taux de lecture `C⁺ < p_min` : **0,4460 pour β = 0,5 ; 0,45 ; 0,4 ; 0,3** et 0,4462 pour β = 0,1 (1 rang sur 5 000 change) ; taux `Δ_n ≥ 0` : 0,0932 (466/5 000). Les séries `log C⁺ − log p_min` pour β = 0,5 et β = 0,1 ont des MAE identiques à 4 chiffres : **l'insensibilité radiale de la cellule est confirmée sur toute la série**, pas seulement rang par rang.
- Prévision de la marge, de `Δ_n`, des écarts de zéros `gapT` et des écarts log des premiers : TimesFM = tendance linéaire (1,01–1,05×, AGREE 5/5) : aucune structure au-delà de la dérive déterministe.
- Covariables premiers pour prévoir `gapT_n` : authentiques 0,2857, **permutées 0,2831**. Les premiers de même rang n'apportent rien aux écarts de zéros : le couple (zéro n, premier n) est une coïncidence d'indice, pas une loi.
- **Vue E (raccord)** : aucune sortie des vues A–D ne produit une inégalité sur le signal entraînant `C⁺ < p_min` ; la seule flèche reste `mirror_pair_exponent_le` (exposant → β), et son hypothèse est le verrou.

## 3. Conclusion scientifique de la campagne
1. **Résultat négatif net, à sept témoins** : sur x ≤ 10⁷ et 5 000 zéros, ni la grammaire, ni les défauts demi-échelle, ni la géométrie de la cellule, ni les écarts de premiers ne portent d'information sur β ; un quartet OFF n'est visible que si `2x^{1/2−β}/|ρ*(ρ*+1)| ≳ σ(R/√x) ≈ 4·10⁻³`, ce qui, pour β ≥ 0,45, n'arrive qu'à T ≤ 15 (zéro déjà certifié ON) ; cohérent avec `x₀(β,T)` du plan.
2. **Conjecture explicite réfutable produite** (exigence de la directive) : 𝒞_TF : « `R(x)/√x` n'admet aucun mode de croissance `e^{(1/2−β)u}`, β < 1/2 ». Test de non-circularité : **échoue** — 𝒞_TF ⟺ aucun zéro de partie réelle > 1/2 (symétrie) ⟺ RH. Elle identifie le verrou (comme §H du plan), elle ne le démontre pas.
3. **Instrument** : la signature OFF est un excès de régularité (mode dominant), non une anomalie ; le bon estimateur est l'exposant de croissance, objet du théorème de Landau, pas un modèle de prévision. Un bon score de prévision ne certifie rien (témoin 4).
4. **Décision** : aucune nouvelle expérience TimesFM n'alimente de lemme terminal (§8.5) ; une campagne à 2 M de zéros ne changerait que `x_max` (3·10⁷), sans effet sur les seuils `10^{25+}`. La chaîne terminale reste inchangée ; la décision L du plan est maintenue.


## 4. Vérification déterministe (ajout)
`e377_verify.py` : moteur internal-app (`_linear` + bande 95 %, EWMA, direction, AGREE/REVIEW/DIVERGE) sur les 255 prévisions (run 2, trajectoires sauvegardées ; run 1 identique à 0 près), six recalculs indépendants (V1–V6), 11/11 PASS, `test_e377_verification.py` 2/2. Rapport : `E377_VERIFICATION.md`. Point notable : l'explication « un seul mode croissant » est confirmée en rang (ajustement déterministe 2,4× / 9,7× contre 3,4× / 16,1× pour TimesFM à T = 14), TimesFM exploitant en plus la structure résiduelle.
