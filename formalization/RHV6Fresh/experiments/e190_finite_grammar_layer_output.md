# E190 — Couche grammaticale finie : transitions, magnitudes, ordre, lus par des filtres linéaires sur fenêtres de 12/24/36 événements

Observations sur les zéros publiés d'Odlyzko (≤ 5000), tous ON dans les données ; la méthode ne suppose pas ON l'ensemble étudié. Canal lissé non normalisé (E189 `R_smooth`). Déterministe, aucun modèle statistique. Durée 36.9 s. Aucun fichier Lean. Contrôles : 14 PASS, 0 FAIL.

## Cadre

Historique : rangs j ≤ n−1 (ON, acquis). Y = R − H = F + Q (identité démontrée). Complément Q (membres au-dessus du sommet de la bande) : |Q(x)| ≤ τ(x) = S_up(T_haut)·x (borne linéaire Lean + Rosser externe) ; borne conjointe démontrée |Σλ_r Q(x_r)| ≤ S_up(T_haut)·M_triv(λ), M_triv = Σ|λ_r| x_r. Fenêtres ancrées en p₀ = plus grand premier ≤ C⁻_{n−1} (p₀ = 2 si C⁻ < 2 : 11 rangs), m = 12, 24, 36 événements, 37 points d'échantillon. Grille de candidats : 19 valeurs de β (miroir inclus pour β < 1/2) × 1000 hauteurs T ∈ ]T_{n−1}, T_{n−1}+10], pas 0,01. Construction : candidat seul (g = 1), rangs au-dessus dans le complément, borne S_up(T_candidat)·x. Validation : bande vraie de g = 3, 4 membres dans F, T_haut = hauteur du membre de tête (rang n+g−1). Le fait mathématique attendu et vérifié (contrôle) : sous M_triv, toute contrainte de filtre est conséquence de la contrainte ponctuelle (inégalité triangulaire) ; les lectures 2–5 n'excluent donc rien au-delà de la lecture 1 sur les mêmes points.

## Contrôles

- PASS : S_up(T) interpole (trapeze 0,005 + queue quad) contre quad direct — err rel max 1.9e-08 ; S_up(14,13)=7.0547e-02, S_up(100)=1.8394e-02, S_up(400)=6.6629e-03
- PASS : grammaire pure par fenetre (299 rangs x 3 fenetres) : comptages AA/BB/AB/BA, |#AB-#BA|<=1, alternance des changements, g=6M+a, classe<->transition, Sum L_r = log(p_fin/p0), Sum dli = li(p_fin)-li(p0) (mpmath, 1e-9), sur les evenements p>3 — 897 fenetres, 0 echecs ; ancres p0<2 (p0=2) : 11 rangs
- PASS : Sum_r dtheta_{j,r} = T_j log(p_fin/p0) et Sum_r dlogA_{j,r} = (beta_j - 1/2) log(p_fin/p0) (j = membres n..n+3 vrais ; candidats beta = 0,05..0,5), calcules evenement par evenement — ecart max relatif 4.4e-16
- PASS : identite Y = F_vrai(g=1) + Q_mesure + residu : |residu| <= S_up(T_5000) x en tout point — max |residu|/(S_up(T_5000) x) = 0.027
- PASS : identite Y = F_vrai(g=3) + Q_mesure + residu : |residu| <= S_up(T_5000) x en tout point — max |residu|/(S_up(T_5000) x) = 0.027
- PASS : identite Y = F_vrai(g=4) + Q_mesure + residu : |residu| <= S_up(T_5000) x en tout point — max |residu|/(S_up(T_5000) x) = 0.027
- PASS : identite par evenement Y_r = dF_r + dQ_r + d(residu), |d(residu)| <= S_up(T_5000)(x_r + x_{r+1}) (299 rangs, 36 evenements) — max |residu| = 2.98e-04
- PASS : tau = S_up(T_haut) x >= |Q_mesure| en tout point, g = 1, 3, 4 (T_haut = hauteur du membre de tete de la bande) — max |Q_mes|/tau = 1.017e-01
- PASS : enveloppe |c~(rho;x)| <= 2 sqrt(x)/(|rho||rho+1|) (membres 1..n+3, tous points) — 
- PASS : fait triangulaire : aucun candidat passant le critere ponctuel n'est exclu par un filtre des lectures 1, 2, 3, 4 (m = 12, 24, 36) : exclusions supplementaires = 0 — 0 exclusions supplementaires
- PASS : fait triangulaire, lecture 5 (12 U 24 U 36) : ponctuel sur la fenetre de 36 points, tous filtres : exclusions supplementaires = 0 — 0 exclusions supplementaires ; (ponctuel sur 13 points seul + filtres des fenetres larges : 0 exclusions, car les filtres lisent des points hors des 13)
- PASS : M_need <= M_triv pour chaque filtre (g = 1, 3, 4) — 44551 filtres x 3 ; rho max = 0.102
- PASS : couverture du vrai candidat (beta = 1/2, T_n exact) sous TOUTES les lectures (filtres de toutes les fenetres, borne S_up(T_n) M_triv) : 299/299 — echecs : []
- PASS : kappa_plancher = (d log(1+3m/p0))^2 <= kappa_reel = 2 cosh(d log(p_fin/p0)) - 2 pour toutes les fenetres (5 d, 3 m, 299 rangs) — 0 echecs []

## Mesures

### ρ(λ) = M_besoin / M_triv par canal (médianes sur les rangs ≤ N ; g = 1)

| N | m | global | AA | AB | BA | BB | magnitudes (tous) | préfixes (tous) |
|---|---|---|---|---|---|---|---|---|
| 15 | 12 | 1.16e-02 | 2.51e-03 | 5.96e-04 | 1.32e-03 | 3.74e-03 | 2.13e-03 | 2.15e-02 |
| 15 | 24 | 6.31e-03 | 1.42e-03 | 7.24e-04 | 1.02e-03 | 1.45e-03 | 1.31e-03 | 1.29e-02 |
| 15 | 36 | 8.19e-04 | 1.89e-03 | 2.16e-04 | 6.55e-04 | 1.19e-03 | 9.23e-04 | 8.69e-03 |
| 100 | 12 | 8.63e-03 | 8.10e-04 | 5.62e-04 | 1.01e-03 | 7.97e-04 | 7.70e-04 | 1.24e-02 |
| 100 | 24 | 5.15e-03 | 3.86e-04 | 2.58e-04 | 3.51e-04 | 5.95e-04 | 3.81e-04 | 9.28e-03 |
| 100 | 36 | 4.11e-03 | 2.73e-04 | 1.49e-04 | 2.13e-04 | 5.23e-04 | 3.07e-04 | 6.96e-03 |
| 300 | 12 | 6.81e-03 | 5.63e-04 | 3.95e-04 | 6.07e-04 | 3.59e-04 | 4.80e-04 | 8.52e-03 |
| 300 | 24 | 3.77e-03 | 2.01e-04 | 1.49e-04 | 2.06e-04 | 2.03e-04 | 1.97e-04 | 6.03e-03 |
| 300 | 36 | 2.80e-03 | 1.85e-04 | 8.38e-05 | 1.03e-04 | 2.06e-04 | 1.78e-04 | 4.89e-03 |

Mêmes médianes pour g = 3 et g = 4 (N = 300, m = 12) :

| g | global | AA | AB | BA | BB | préfixes |
|---|---|---|---|---|---|---|
| 3 | 6.81e-03 | 5.63e-04 | 3.96e-04 | 5.99e-04 | 3.55e-04 | 8.49e-03 |
| 4 | 6.80e-03 | 5.63e-04 | 3.96e-04 | 5.97e-04 | 3.53e-04 | 8.48e-03 |

Comparaison par rang (médiane des quatre canaux < ρ global ?) : N=15, m=12 : 14/14 ; N=15, m=24 : 13/14 ; N=15, m=36 : 8/14 ; N=100, m=12 : 99/99 ; N=100, m=24 : 98/99 ; N=100, m=36 : 93/99 ; N=300, m=12 : 299/299 ; N=300, m=24 : 298/299 ; N=300, m=36 : 293/299

### Signal de la petite bande contre borne et contre complément (N = 300, m = 12, fenêtre de 12 événements)

| g | canal | |λΔF_vrai|/(S_up M_triv) | |λΔF_vrai|/|λQ_vrai| | ρ |
|---|---|---|---|---|
| 1 | global | 2.42e-04 | 3.93e-02 | 6.81e-03 |
| 1 | AA | 1.67e-04 | 2.93e-01 | 5.63e-04 |
| 1 | AB | 8.22e-05 | 2.32e-01 | 3.95e-04 |
| 1 | BA | 9.56e-05 | 1.53e-01 | 6.07e-04 |
| 1 | BB | 1.60e-04 | 3.79e-01 | 3.59e-04 |
| 3 | global | 3.49e-04 | 5.63e-02 | 6.81e-03 |
| 3 | AA | 2.21e-04 | 3.74e-01 | 5.63e-04 |
| 3 | AB | 1.08e-04 | 2.76e-01 | 3.96e-04 |
| 3 | BA | 1.26e-04 | 1.92e-01 | 5.99e-04 |
| 3 | BB | 2.05e-04 | 5.25e-01 | 3.55e-04 |
| 4 | global | 3.76e-04 | 6.07e-02 | 6.80e-03 |
| 4 | AA | 2.39e-04 | 4.34e-01 | 5.63e-04 |
| 4 | AB | 1.30e-04 | 3.24e-01 | 3.96e-04 |
| 4 | BA | 1.39e-04 | 2.17e-01 | 5.97e-04 |
| 4 | BB | 2.32e-04 | 6.42e-01 | 3.53e-04 |

Interactions de la bande g = 3 sur 12 événements (médianes, 299 rangs) : part interne à la chaîne |Σ_{j≠k}ΔF_jΔF_k|/Σ(ΔF)² = 0.628 ; terme externe |2ΣΔFΔQ|/Σ(ΔF)² = 0.852 ; énergie du complément Σ(ΔQ)²/Σ(ΔF)² = 4.981 ; max_x |F|/enveloppe (somme des enveloppes 2√x/(|ρ||ρ+1|)) médian = 0.666.

### Ensembles admissibles (médiane des rangs ≤ N : nombre de couples ; étendue en T)

| N | ponctuel 12 | lect. 1 (12) | lect. 2 (12) | lect. 3 (12) | lect. 4 (12) | ponctuel 36 | lect. 5a | lect. 5b |
|---|---|---|---|---|---|---|---|---|
| 15 | 19000 ; 9.99 | 19000 ; 9.99 | 19000 ; 9.99 | 19000 ; 9.99 | 19000 ; 9.99 | 19000 ; 9.99 | 19000 ; 9.99 | 19000 ; 9.99 |
| 100 | 19000 ; 9.99 | 19000 ; 9.99 | 19000 ; 9.99 | 19000 ; 9.99 | 19000 ; 9.99 | 19000 ; 9.99 | 19000 ; 9.99 | 19000 ; 9.99 |
| 300 | 19000 ; 9.99 | 19000 ; 9.99 | 19000 ; 9.99 | 19000 ; 9.99 | 19000 ; 9.99 | 19000 ; 9.99 | 19000 ; 9.99 | 19000 ; 9.99 |

Lectures 1–4 pour m = 24 et 36 (nombre ; étendue) :

| N | m | ponctuel | lect. 1 | lect. 2 | lect. 3 | lect. 4 |
|---|---|---|---|---|---|---|
| 15 | 24 | 19000 ; 9.99 | 19000 ; 9.99 | 19000 ; 9.99 | 19000 ; 9.99 | 19000 ; 9.99 |
| 15 | 36 | 19000 ; 9.99 | 19000 ; 9.99 | 19000 ; 9.99 | 19000 ; 9.99 | 19000 ; 9.99 |
| 100 | 24 | 19000 ; 9.99 | 19000 ; 9.99 | 19000 ; 9.99 | 19000 ; 9.99 | 19000 ; 9.99 |
| 100 | 36 | 19000 ; 9.99 | 19000 ; 9.99 | 19000 ; 9.99 | 19000 ; 9.99 | 19000 ; 9.99 |
| 300 | 24 | 19000 ; 9.99 | 19000 ; 9.99 | 19000 ; 9.99 | 19000 ; 9.99 | 19000 ; 9.99 |
| 300 | 36 | 19000 ; 9.99 | 19000 ; 9.99 | 19000 ; 9.99 | 19000 ; 9.99 | 19000 ; 9.99 |

HYPOTHÉTIQUE (borne S_up(T)·M_besoin·(1+ε), ε = 0.5, M_besoin lu sur le complément VRAI : un oracle, NON un certificat), lectures cumulatives (1 : points + global ; 2 : + canaux ; 3 : + magnitudes ; 4 : + préfixes, m = 12 ; 5 : toutes fenêtres) :

| N | 1 | 2 | 3 | 4 | 5 |
|---|---|---|---|---|---|
| 15 | 1707 ; 9.76 | 36 ; 1.38 | 36 ; 1.38 | 26 ; 0.21 | 2 ; 0.01 |
| 100 | 17854 ; 9.99 | 408 ; 8.22 | 408 ; 8.22 | 316 ; 7.71 | 4 ; 0.05 |
| 300 | 19000 ; 9.99 | 1640 ; 9.13 | 1640 ; 9.13 | 1589 ; 9.06 | 7 ; 0.11 |

Couverture hypothétique du vrai candidat (fraction de rangs) : lecture 1 : 1.000 ; lecture 2 : 0.940 ; lecture 3 : 0.940 ; lecture 4 : 0.940 ; lecture 5 : 0.659. Couverture du point de grille le plus proche du vrai candidat (borne démontrée, lecture 5b, info) : 1.000.

### Écart de rupture G/(2τ), τ = S_up(T_n)·x (paire basse β = 1/2 − d et miroir contre profil ON à la hauteur T_n)

| N | d | médiane du max sur les points de fenêtre | max (rangs, m) | fraction de points G > 2τ | sup sur x ≥ 1 (grille dense) | κ_plancher / κ_nécessaire (méd.) | κ_réel / κ_nécessaire (méd.) | κ_nécessaire = 2τ/enveloppe (méd.) |
|---|---|---|---|---|---|---|---|---|
| 15 | 0.05 | 8.98e-03 | 1.62e-02 | 0.0000 | 4.28e-02 | 5.07e-05 | 5.70e-05 | 5.73e+02 |
| 15 | 0.1 | 9.03e-03 | 1.66e-02 | 0.0000 | 4.28e-02 | 2.03e-04 | 2.30e-04 | 5.73e+02 |
| 15 | 0.2 | 9.24e-03 | 1.85e-02 | 0.0000 | 4.28e-02 | 8.11e-04 | 9.49e-04 | 5.73e+02 |
| 15 | 0.3 | 9.60e-03 | 2.15e-02 | 0.0000 | 4.28e-02 | 1.83e-03 | 2.26e-03 | 5.73e+02 |
| 15 | 0.45 | 1.08e-02 | 3.01e-02 | 0.0000 | 4.27e-02 | 4.11e-03 | 5.86e-03 | 5.73e+02 |
| 100 | 0.05 | 1.55e-03 | 1.62e-02 | 0.0000 | 4.28e-02 | 8.50e-06 | 1.03e-05 | 2.67e+03 |
| 100 | 0.1 | 1.56e-03 | 1.66e-02 | 0.0000 | 4.28e-02 | 3.40e-05 | 4.14e-05 | 2.67e+03 |
| 100 | 0.2 | 1.62e-03 | 1.85e-02 | 0.0000 | 4.28e-02 | 1.36e-04 | 1.71e-04 | 2.67e+03 |
| 100 | 0.3 | 1.73e-03 | 2.15e-02 | 0.0000 | 4.28e-02 | 3.06e-04 | 4.07e-04 | 2.67e+03 |
| 100 | 0.45 | 2.36e-03 | 3.01e-02 | 0.0000 | 4.27e-02 | 6.89e-04 | 1.05e-03 | 2.67e+03 |
| 300 | 0.05 | 5.40e-04 | 1.62e-02 | 0.0000 | 4.28e-02 | 3.14e-06 | 3.67e-06 | 7.35e+03 |
| 300 | 0.1 | 5.45e-04 | 1.66e-02 | 0.0000 | 4.28e-02 | 1.26e-05 | 1.48e-05 | 7.35e+03 |
| 300 | 0.2 | 5.84e-04 | 1.85e-02 | 0.0000 | 4.28e-02 | 5.03e-05 | 6.09e-05 | 7.35e+03 |
| 300 | 0.3 | 6.56e-04 | 2.15e-02 | 0.0000 | 4.28e-02 | 1.13e-04 | 1.44e-04 | 7.35e+03 |
| 300 | 0.45 | 8.55e-04 | 3.01e-02 | 0.0000 | 4.27e-02 | 2.54e-04 | 3.63e-04 | 7.35e+03 |

## Hypothèses H1–H5 : critère, résultat, verdict (positif/négatif/non testable sous la borne démontrée)

**H1 (transitions séparées contre somme globale).** Critère : médiane de ρ des filtres de canal (lecture 2) < ρ du filtre global. Résultat (g = 1, N = 300, m = 12) : AA 5.63e-04, AB 3.95e-04, BA 6.07e-04, BB 3.59e-04 ; global 6.81e-03. Par rang, médiane des quatre canaux < global : 299/299 (m = 12), 298/299 (m = 24), 293/299 (m = 36). Verdict : POSITIF sur la mesure ρ ; NON TESTABLE comme exclusion sous la borne démontrée (avec M_triv, le canal ne retire aucun candidat de plus que le ponctuel).

**H2 (ordre au-delà des comptages).** Critère : ρ des filtres de préfixe (lecture 4) contre ρ des canaux (lecture 2). Résultat (g = 1, N = 300) : m = 12 préfixes 8.52e-03, canaux 4.80e-04, global 6.81e-03 ; m = 24 : 6.03e-03 / 1.92e-04 ; m = 36 : 4.89e-03 / 1.32e-04. Verdict : NÉGATIF (ρ préfixes ≥ ρ canaux) ; les préfixes sont les différences ponctuelles à l'ancre : équivalents au critère ponctuel sous la borne démontrée (NON TESTABLE comme gain).

**H3 (plusieurs fenêtres : enveloppes admissibles réduites).** Critère : taille de l'ensemble admissible, m = 12 contre 12 ∪ 24 ∪ 36. Résultat sous la borne démontrée (N = 300, médianes) : ponctuel 12 : 19000 couples, lecture 1–4 (m=12) : 19000/19000/19000/19000 ; lecture 5a (ponctuel 13 points + filtres de toutes fenêtres) : 19000 ; ponctuel 36 : 19000 ; lecture 5b : 19000. Les filtres n'ajoutent rien au ponctuel de leurs propres points (exclusions supplémentaires : 0 + 0) ; la réduction de 12 à 36 vient uniquement de points de plus, pas de la lecture conjointe. HYPOTHÉTIQUE (ε = 0.5, oracle) : lecture 1 19000, lecture 4 1589, lecture 5 7 couples ; couverture du vrai candidat 1.000/0.940/0.659. Verdict : NON TESTABLE sous la borne démontrée (égalité attendue et vérifiée) ; l'ensemble hypothétique n'est pas un certificat.

**H4 (signal de la petite bande conservé, majoration du complément réduite).** Critère : |λΔF_vrai|/(S_up M_triv) significatif et |λΔF_vrai|/|λQ_vrai| par canal. Résultat (g = 3, N = 300, m = 12) : signal/borne AA 2.21e-04, AB 1.08e-04, BA 1.26e-04, BB 2.05e-04, global 3.49e-04 ; signal/complément AA 3.74e-01, AB 2.76e-01, BA 1.92e-01, BB 5.25e-01, global 5.63e-02. Verdict : NÉGATIF sur le signal contre la borne démontrée (signal/borne < 1 : la borne certifiée est plus grande que la réponse de la petite bande) ; le rapport signal/complément mesure ce que la petite bande explique de Y, sans lien avec une exclusion certifiée.

**H5 (séparation suffisante pour la conservation).** Critère : G(x) > 2·S_up(T_n)·x en un point d'échantillon (discernabilité démontrée à ajouter dans Lean : `rupture_discriminable`). Résultat : à d = 0,2, N = 300 : médiane du maximum de G/(2τ) 5.84e-04, maximum 1.85e-02, sup sur tout x ≥ 1 4.28e-02, fraction de points G > 2τ 0.0000 ; à d = 0,45 : maximum 3.01e-02, sup dense 4.27e-02. Plus petit d avec G > 2τ : aucun parmi {0,05; 0,1; 0,2; 0,3; 0,45} sur les points de fenêtre ni sur la grille dense x ∈ [1, e^14]. Plancher grammatical : κ_plancher/κ_nécessaire médian à d = 0,2 (N = 300) 5.03e-05, κ_réel/κ_nécessaire 6.09e-05 (κ_nécessaire = 2τ/enveloppe ON au sommet de la fenêtre). Verdict : NÉGATIF sur ces hauteurs et horizons : l'écart de rupture est très en dessous de 2τ ; la discernabilité ne se déclenche pas.

## Portée

Observations sur des zéros publiés (≤ 5000) ; la borne du complément est l'exposant 1 (Lean `followingSum_norm_le_budget_linear`) combinée à la majoration de comptage de Rosser (externe, non compilée). Aucune dérivation, rien sur RH. La borne conjointe démontrée avec M_triv = Σ|λ_r| x_r est la conséquence directe de la borne ponctuelle (inégalité triangulaire) : elle ne gagne rien, quel que soit le filtre (canaux, magnitudes, ordre, fenêtres réunies) ; les écarts mesurés ρ(λ) < 1 indiquent seulement la place disponible. Pour qu'une lecture grammaticale exclue davantage, il faudrait une borne démontrée M(λ) < M_triv(λ), c'est-à-dire un contrôle des sommes de ΔQ le long d'un canal (annulation entre événements de même transition sur des plages de battement des hauteurs du complément) qui n'est pas dérivé ; les valeurs de ρ donnent l'ordre de grandeur de la réduction nécessaire. Les ensembles « hypothétiques » utilisent le complément vrai (oracle) et ne sont pas des certificats. Les fenêtres lisent des premiers petits (x ≲ 200) : la grille de 1000 hauteurs et 19 parties réelles n'est pas la fermeture de l'espace des candidats.
