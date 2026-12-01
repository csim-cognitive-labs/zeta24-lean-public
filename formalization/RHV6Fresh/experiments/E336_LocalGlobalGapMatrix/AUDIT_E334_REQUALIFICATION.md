# Audit de requalification d'E334 (réalisé dans E336, 2026-10-18)

Les fichiers d'E334 ne sont pas modifiés. Les données citées viennent de
`E334_InversePrimeSpectralReconstruction/results/` (`checks_reconstruction.json`, `C_v1_modes.csv`,
`C_v2_modes.csv`, `C_v2_window_consistency.csv`, `J_convergence.csv`, `reconstruction_summary.json`,
`validation_summary.json`). La classification a priori des sous-fenêtres vient d'E336 P3
(`results/P3_E334_C_subwindow_classification.csv`).

## 1. Statut de la prédéclaration dans E334

- E334 n'a pas de fichier de critères prédéclarés. Ses critères sont écrits dans le code (`reconstruct.py`, fonction `check`).
- L'historique git d'E334 tient en **un seul commit** (`26232c48`) : le code, les critères et les résultats y sont entrés ensemble.
- L'antériorité de « v1, déclarée avant exécution » repose donc sur la déclaration du README et du code. **Elle n'est pas vérifiable depuis le dépôt.**
- E336 écrit `results/criteres_predeclares.json` avant toute exécution. Son empreinte SHA-256 est contrôlée par `validate.py`.

## 2. Résultats avant et après choix des paramètres

| Contrôle | Méthode | Statut du critère | Résultat publié | Requalification |
|---|---|---|---|---|
| J1 | A, convergence en X | annoncé avant exécution | ÉCHEC | ÉCHEC conservé. Le critère est mal posé (§3). |
| J2 | A, convergence en X | **a posteriori** (marqué) | PASS | Constat a posteriori du plancher. Ce n'est pas un critère. |
| C1, C2, C3 | C v1 | annoncés avant exécution | ÉCHEC | ÉCHEC conservé. |
| C4, C5, C6 | C v2 | **a posteriori** : la méthode v2 a été conçue après l'échec de v1 | C4 ÉCHEC, C5 PASS, C6 ÉCHEC | Les trois sont a posteriori ; C5 est reclassé (§4). |

Pour la méthode C, v2 modifie trois choix après avoir vu les résultats de v1 :
- p ≥ 1000 au lieu de p ≥ 11 ;
- τ ≤ 60 au lieu de τ ≤ 120 ;
- amplitude rapportée au centre de la fenêtre au lieu de u = 0.

Tout résultat de v2 est donc postérieur au choix des paramètres.

## 3. Les six échecs : cause et modifications testées

| id | Énoncé (résumé) | Valeur | Cause identifiée | Modification testée |
|---|---|---|---|---|
| J1 | La précision de τ_1..τ_10 s'améliore strictement de X = 1e6 à 1e7 (`e7 ≤ e6`) | e6 = 1,58·10⁻⁸, e7 = 2,21·10⁻⁸ | Les deux valeurs sont au plancher numérique (~10⁻⁸ : arrondi de la transformée et de l'ajustement). Le critère demandait une amélioration stricte sous le plancher. | J2, a posteriori : constat du plancher (1e4 : 6,6·10⁻⁵ → 1e5 : 1,1·10⁻⁷ → plancher). Le critère n'a pas été réécrit. |
| C1 | v1 : ≥ 8 des 10 premières fréquences de A parmi les 10 modes, à 0,05 | 4/10 ; premier mode à 111,53 | **Repliement des données par écart.** Le mode est intégré sur l'écart [p_n, p_{n+1}], donc échantillonné aux positions u_n, d'espacement Δu = log(p_{n+1}/p_n). Pour p ≥ 11, Δu atteint 0,167 (11 → 13) : les fréquences au-dessus de π/Δu ≈ 19 se replient. E336 P3 (`P3_aliasing_gap_data.csv`) quantifie la borne π/Δu par plage de p. | v2 : p ≥ 1000 et τ ≤ 60. |
| C2 | v1 : \|γ − ½\| médian < 0,05 | 0,064 | Même cause : des modes repliés (111,5 ; 103,8) absorbent la variance avec un γ libre (0,27 ; 0,39). | v2 (idem). |
| C3 | v1 : étendue médiane de τ entre trois fenêtres < 0,1 | 0,591 | Même cause, aggravée dans les sous-fenêtres. | v2 (idem). |
| C4 | v2 : les 10 modes tombent tous sur des fréquences de A à 0,05 | 9/10 | Le mode 1 (48,362, γ = 0,593) **fusionne** la paire 48,005 / 49,774 (séparation 1,77). Sur la fenêtre pleine de Hann [log 1e3, log 1e6] (L = 6,9), la largeur à mi-hauteur vaut ≈ 1,3, mais la poursuite gloutonne de 10 modes extrait d'abord le mode le plus énergétique, au milieu de la paire. | Aucune. |
| C6 | v2 : étendue médiane de τ entre trois sous-fenêtres < 0,1 | 0,117 | **Résolution.** Les sous-fenêtres de Hann ont L = 2,30, soit une largeur à mi-hauteur de 5,46 (calcul E336). **9 des 10 modes** ont un voisin publié à moins de 5,46 et sont fusionnés a priori (`P3_E334_C_subwindow_classification.csv`). Seul τ ≈ 14,13 est identifiable. Les γ des sous-fenêtres touchent les bornes 0 et 1 (modes 1, 3, 6, 10 dans `C_v2_window_consistency.csv`) : c'est la signature d'un ajustement mal identifié, pas une mesure de position radiale. | Aucune. |

E336 P3 reproduit ce phénomène sur les atomes exacts, sans échantillonnage par écart : dans les fenêtres de 2 décades (largeur à mi-hauteur 5,11), les d̂ ajustés des pics fusionnés atteignent la borne ±0,5 (`P3_summary.json`, `n_dhat_at_bound`). Dans la fenêtre longue [2, 1e7], ils valent ≤ 4·10⁻⁵.

## 4. Requalification de C5

- Critère : \|γ − ½\| **médian** < 0,05 sur les 10 modes de v2. Publié PASS : « médian 0,000, max 0,093 ».
- Valeurs : γ = 0,593 (mode 1, fusion), 0,4999, 0,4916, 0,4998, 0,5001, 0,4877, 0,4999, 0,5001, 0,4999, 0,4946.
- Le maximum 0,093 est atteint par le mode fusionné de C4. Trois autres modes s'écartent de ½ d'environ 10⁻² : 56,44 ; 52,97 ; 40,88, tous fusionnés a priori dans les sous-fenêtres.
- **Requalification : PASS PARTIEL (médiane seulement), a posteriori, dépendant de C4.**
  - Sur le maximum, avec le même seuil 0,05, le critère ÉCHOUE.
  - La médiane ne mesure que les 6 modes bien séparés. Elle ne dit rien de la méthode C en général.
- Le README d'E334 présente C5 comme « γ̂ − ½ médian 2·10⁻⁴ ». Cette phrase doit être lue avec le maximum et avec le statut a posteriori.

## 5. Autres points relevés

- **106 composantes pour 105 hauteurs publiées « dans la plage »** (`validation_summary.json`).
  - L'appariement d'E336 (`validate.py`, contrôle V1, `results/V_E334_vs_reference.csv`) montre 106 hauteurs publiées **distinctes** pour les 106 modes, chacune à moins de 10⁻³. Aucune hauteur ne porte deux composantes.
  - L'écart 106/105 est une question de bornes : le 106ᵉ mode (247,13699) est la 106ᵉ hauteur publiée (247,13699), juste au-delà de la borne de plage de la validation d'E334 (105 hauteurs ≤ 247).
  - E336 utilise les 106 modes tels quels (P1d, P2g) : écart 4,3·10⁻⁶ sur S_n contre la référence N = 106.
- **H (réinjection)** : RMS 0,753 → 0,736. La raison est quantitative. Sur [2, 13], E336 P2 mesure \|R_{n,N}\| ≈ 0,06 à N = 10 et ≈ 1,4·10⁻³ à N = 5000 (référence). Le complément par écart décroît lentement en N, et 106 modes restent loin de la résolution d'un écart (§7 d'E334, T_req).
- **V0, V1, V3** sont des vérifications de l'identité de la formule explicite contre une fenêtre gaussienne. E334 le dit lui-même. Elles ne sont pas une performance de la méthode.

## 6. Conclusion de l'audit

- Sur six échecs, **cinq** (C1, C2, C3, C4, C6) ont une cause quantitative identifiée et prévisible a priori :
  - repliement des données par écart pour v1 ;
  - résolution des sous-fenêtres pour v2.
- **J1** est un critère mal posé sous le plancher numérique.
- **C5** est reclassé PASS PARTIEL, a posteriori.
- Aucune de ces causes ne porte sur la position radiale des modes : elles portent sur l'identifiabilité de la méthode.
