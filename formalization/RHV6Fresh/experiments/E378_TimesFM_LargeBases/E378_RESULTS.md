# E378 — TimesFM sur les grandes bases : premiers ≤ 10⁹ et 2 001 052 zéros, avec vérification déterministe (patron internal-app)

Date : 2026-10-27. Exécution réelle (CPU, `/opt/internal-app/.venv`, TimesFM 3.0, poids locaux). Fichiers : `e378_build_series.py` (314 s), `e378_run_timesfm.py` (116 prévisions, 423 s, `nohup`, journal `e378_run.log`), `e378_verify.py` → `E378_VERIFICATION.md` + `e378_verification.json`, `test_e378_verification.py` (pytest 2/2). Les séries `series/primes_rank.npz` (1,6 Go) et `series/zeros_rank.npz` (90 Mo) ne sont pas versionnées (règle 50 Mo) ; elles se régénèrent à l'identique par le script (graine 378).

## 1. Bases réellement utilisées (vérifiées)
- **Zéros** : `experiments/data/odlyzko_zeros6_2001052.txt` = table publique `zeros6` d'Odlyzko, 2 001 052 ordonnées, SHA-256 `2ef7b752…` **identique** à l'empreinte enregistrée par E2M pour le fichier fourni par l'auteur (donc le même catalogue), désormais versionné (36 Mo) avec `PROVENANCE.md`. Les plans précédents disaient à tort « absent » : il n'était pas dans le dépôt ni sur la machine, mais son origine est publique et son identité est certifiée par le checksum.
- **Premiers** : crible segmenté d'E327 jusqu'à 10⁹ : 50 847 534 premiers, p_max = 999 999 937 (même base que E327, la plus grande du corpus ; E308–E348 utilisaient 10⁸).
- **Chemins E2M** reproduits sur ce catalogue : 88 055 arêtes, 11/15/51/55 = 18 415 / 25 572 / 25 571 / 18 497, exactement les comptes rapportés par ChatGPT le 24 octobre ; identité d'extrémité |Σ(N15−N51)| ≤ 1 vérifiée sur les 2 001 051 intervalles.
- **Formule explicite à 10⁹** : `max|R_arith − R_spec(100 000 zéros)|/√x = 1,8·10⁻⁷` sur [10⁷, 10⁹] ; raccord avec E377 à x = 10⁷ exact à 10⁻⁹ par recalcul indépendant.

## 2. Résultats (MAE moyennes ; détails et toutes les références dans `E378_VERIFICATION.md`)

| canal (horloge) | TimesFM | meilleure référence déterministe | lecture |
|---|---|---|---|
| spacing normalisé des zéros (rang, 6 fenêtres 10⁴…2·10⁶) | 0,326 | 0,330 (constante 1 = moyenne théorique) | aucune structure prédictive ; témoin GUE : 0,337 vs 0,336 ; Poisson 0,684 vs 0,732 ; permuté 0,343 |
| fluctuation S = n − N_lisse(T_n) | 0,197 | 0,263 (AR(8) et linéaire) ; 0,520 (constante 0) | **seul canal où le modèle bat le déterministe** (−25 %) : S est à mémoire longue, l'AR(8) ne la capture pas ; max\|S\| = 1,80 sur 2 M |
| écarts de premiers g_n (rang, 10⁴…5·10⁷) | 10,16 | 10,17 (médiane du contexte) ; 10,67 (log p) | le gain apparent sur log p (5 %) est l'effet médiane ; même gain sur le témoin de Cramér (7 %) ⇒ **aucune structure propre aux premiers** (réponse à la limite (v) d'E327 : un prédicteur non linéaire n'apporte rien) |
| canal χ₃ cumulé /√p (biais de Chebyshev) | 0,0023 | 0,0021 (linéaire) | comme une marche aléatoire (TF 0,0036 vs persistance 0,0036) ; Σχ < 0 sur 100 % des premiers ≤ 10⁹ (Σχ(10⁹) = −2 106) |
| arêtes E2M par bloc de 1000 zéros | 3,90 | 3,99 (persistance) | bruit de comptage ; `signed_15_51` : 0,507 vs 0,506 |
| R_arith/√x sur [10⁷, 10⁹] | 4,87·10⁻³ | 6,78·10⁻³ (persistance) | OFF : à T = 1 419 et T = 74 921 aucun β visible (ratio 1,000–1,052) ; à T = 49,8 seul β = 0,3 modifie la série (décalage 5·10⁻² > σ = 8,6·10⁻³) et TimesFM ne le signale pas comme anomalie (ratio 1,047) |

Comparaison internal-app sur les 116 prévisions : 40 AGREE, 22 REVIEW, 54 DIVERGE (règle à 10 %/25 % sur la valeur finale) ; vérité dans la bande déterministe 95 % : 84,5 % ; MAE TimesFM < MAE linéaire : 85,3 %.

## 3. Conclusions (grille §8.5)
- **Candidat « les écarts de premiers (ou de zéros) portent une loi prédictive au-delà de leur moyenne locale »** : réfuté sur les plus grandes bases du corpus (10⁹, 2 M) par un prédicteur non linéaire de fondation, avec témoins Cramér/GUE/Poisson/permutés ; résultat invalidant observé (gain nul au-delà de la médiane). Lean : rien.
- **Candidat « la fluctuation S(T) est prévisible »** : partiellement vrai (mémoire longue, −25 % contre AR(8)) mais c'est une propriété de S(T) sur la ligne (zéros connus ON) ; aucun lien avec β ; pas de lemme terminal.
- **Vue D étendue à 10⁹** : les seuils de visibilité déterministes `2x^{1/2−β}/|ρ*(ρ*+1)| ≳ σ` restent vérifiés ; deux décades de plus ne changent pas la conclusion d'E377 : un OFF à β ≥ 0,45 est invisible dans les premiers calculables pour tout T ≥ 50.
- **Décision** : aucune expérience sur ces bases n'alimente un lemme terminal ; les bases « énormes » sont maintenant versionnées (zéros) ou régénérables en 12 s (premiers), avec scripts de vérification et pytest.
