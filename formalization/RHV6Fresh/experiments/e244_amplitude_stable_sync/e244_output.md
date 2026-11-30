# E244 -- amplitude stable et synchronisation (aucune normalisation)

## T1 loi par écart, canal lissé, 5000 zéros, p<2000 (303 écarts)
|C_n| médian 2.3908e-02 ; erreur |S-C| médiane 3.233e-05, max 3.309e-01 ; relative médiane 1.616e-03, p90 3.211e-02
[PASS] T1 : loi par écart (lissé) à 5000 zéros : erreur relative médiane 1.62e-03, max abs 3.31e-01 (plancher d'erreur de troncature) ; critère rel<5 %
pires écarts de la loi (p, erreur) : p=13: 3.59e-02, p=7: 1.03e-01, p=5: 1.13e-01, p=3: 2.65e-01, p=2: 3.31e-01

## T2 remplacement d'UN zéro authentique ; coefficient recomputé au nouveau point
k=  2 (a) beta=1/4, T                            max|D|=5.122e-02 rms=1.569e-02 rms/|C|med=0.656 rms/auth_k=0.766 pente=+0.06 med(|D|/erreur_loi)=2.6e+02 rms/|dρ|=6.274e-02
k=  2 (b) beta=1/2, T+0.1                        max|D|=4.126e-02 rms=1.258e-02 rms/|C|med=0.526 rms/auth_k=0.614 pente=+0.26 med(|D|/erreur_loi)=2.1e+02 rms/|dρ|=1.258e-01
k=  2 (b) beta=1/2, T+0.5                        max|D|=1.401e-01 rms=3.846e-02 rms/|C|med=1.609 rms/auth_k=1.877 pente=+0.09 med(|D|/erreur_loi)=6.4e+02 rms/|dρ|=7.692e-02
k=  2 (b) beta=1/2, T+demi-espacement(1.994)     max|D|=1.182e-01 rms=2.669e-02 rms/|C|med=1.117 rms/auth_k=1.303 pente=+0.02 med(|D|/erreur_loi)=2.4e+02 rms/|dρ|=1.338e-02
k=  2 (c) paire 1/4 & 3/4 a T, poids 1+1         max|D|=2.982e-01 rms=8.285e-02 rms/|C|med=3.465 rms/auth_k=4.044 pente=+0.20 med(|D|/erreur_loi)=1.5e+03 rms/|dρ|=3.314e-01
k=  2 (c) paire 1/4 & 3/4 a T, poids 1/2+1/2     max|D|=1.210e-01 rms=3.181e-02 rms/|C|med=1.331 rms/auth_k=1.553 pente=+0.42 med(|D|/erreur_loi)=5.8e+02 rms/|dρ|=1.273e-01
k= 10 (a) beta=1/4, T                            max|D|=2.174e-02 rms=6.150e-03 rms/|C|med=0.257 rms/auth_k=0.788 pente=+0.32 med(|D|/erreur_loi)=1.1e+02 rms/|dρ|=2.460e-02
k= 10 (b) beta=1/2, T+0.1                        max|D|=1.726e-02 rms=4.810e-03 rms/|C|med=0.201 rms/auth_k=0.617 pente=+0.48 med(|D|/erreur_loi)=8.6e+01 rms/|dρ|=4.810e-02
k= 10 (b) beta=1/2, T+0.5                        max|D|=5.456e-02 rms=1.528e-02 rms/|C|med=0.639 rms/auth_k=1.959 pente=+0.46 med(|D|/erreur_loi)=2.7e+02 rms/|dρ|=3.057e-02
k= 10 (b) beta=1/2, T+demi-espacement(1.598)     max|D|=5.142e-02 rms=1.173e-02 rms/|C|med=0.491 rms/auth_k=1.504 pente=+0.18 med(|D|/erreur_loi)=1.6e+02 rms/|dρ|=7.340e-03
k= 10 (c) paire 1/4 & 3/4 a T, poids 1+1         max|D|=1.249e-01 rms=3.328e-02 rms/|C|med=1.392 rms/auth_k=4.266 pente=+0.46 med(|D|/erreur_loi)=6.4e+02 rms/|dρ|=1.331e-01
k= 10 (c) paire 1/4 & 3/4 a T, poids 1/2+1/2     max|D|=4.989e-02 rms=1.288e-02 rms/|C|med=0.539 rms/auth_k=1.651 pente=+0.67 med(|D|/erreur_loi)=2.4e+02 rms/|dρ|=5.152e-02
k=100 (a) beta=1/4, T                            max|D|=2.201e-03 rms=7.652e-04 rms/|C|med=0.032 rms/auth_k=0.818 pente=+0.66 med(|D|/erreur_loi)=1.7e+01 rms/|dρ|=3.061e-03
k=100 (b) beta=1/2, T+0.1                        max|D|=2.226e-03 rms=6.455e-04 rms/|C|med=0.027 rms/auth_k=0.690 pente=+0.66 med(|D|/erreur_loi)=1.3e+01 rms/|dρ|=6.455e-03
k=100 (b) beta=1/2, T+0.5                        max|D|=4.844e-03 rms=1.831e-03 rms/|C|med=0.077 rms/auth_k=1.958 pente=+0.55 med(|D|/erreur_loi)=4.1e+01 rms/|dρ|=3.663e-03
k=100 (b) beta=1/2, T+demi-espacement(0.623)     max|D|=4.113e-03 rms=1.593e-03 rms/|C|med=0.067 rms/auth_k=1.703 pente=+0.48 med(|D|/erreur_loi)=3.9e+01 rms/|dρ|=2.558e-03
k=100 (c) paire 1/4 & 3/4 a T, poids 1+1         max|D|=1.442e-02 rms=4.532e-03 rms/|C|med=0.190 rms/auth_k=4.845 pente=+0.81 med(|D|/erreur_loi)=9.9e+01 rms/|dρ|=1.813e-02
k=100 (c) paire 1/4 & 3/4 a T, poids 1/2+1/2     max|D|=5.903e-03 rms=1.805e-03 rms/|C|med=0.076 rms/auth_k=1.930 pente=+1.02 med(|D|/erreur_loi)=3.9e+01 rms/|dρ|=7.221e-03
[PASS] T2(a) : AMPLITUDE_CHANGE_BREAKS_RECONSTRUCTION : rapport médian défaut/erreur-de-la-loi par écart, minimum sur variantes et k = 1.7e+01 ; critère > 10
[PASS] T2(b) : FREQUENCY_CHANGE_BREAKS_RECONSTRUCTION : rapport médian défaut/erreur-de-la-loi par écart, minimum sur variantes et k = 1.3e+01 ; critère > 10
[PASS] T2(c) : MIRROR_PAIR_BREAKS_RECONSTRUCTION : rapport médian défaut/erreur-de-la-loi par écart, minimum sur variantes et k = 3.9e+01 ; critère > 10
DIAGNOSTIC asymétrie (rms par unité de déplacement |Δρ|) : amplitude(a) k=2:6.274e-02, k=10:2.460e-02, k=100:3.061e-03 | fréquence(T+0.1) k=2:1.258e-01, k=10:4.810e-02, k=100:6.455e-03
[DIAGNOSTIC] T2-asymétrie : tout remplacement casse la reconstruction (l'identité exclut toute substitution, pas spécifiquement l'amplitude) ; la différence amplitude/fréquence n'est que de magnitude par unité de déplacement (voir lignes ci-dessus), pas de nature

## T3 compensation (HYPOTHÉTIQUE) du défaut d'amplitude k=10 sur G écarts, K autres zéros
G=12 K=12 | fréquence seule : dans 1.69e-05, transport 0.667 (|ΔT|max 0.07) | amplitude seule : dans 8.31e-05, transport 2.823 (β∈[0.22,0.51]) | coeff. libres : dans 9.16e-14, transport 93.785
G=12 K=24 | fréquence seule : dans 2.89e-06, transport 1.823 (|ΔT|max 0.07) | amplitude seule : dans 4.47e-05, transport 3.767 (β∈[0.06,0.61]) | coeff. libres : dans 1.56e-15, transport 1.673
G=24 K=24 | fréquence seule : dans 2.43e-06, transport 0.767 (|ΔT|max 0.10) | amplitude seule : dans 1.67e-05, transport 2.672 (β∈[0.34,0.59]) | coeff. libres : dans 1.87e-12, transport 3.448
G=24 K=48 | fréquence seule : dans 2.29e-06, transport 2.063 (|ΔT|max 0.06) | amplitude seule : dans 5.20e-05, transport 16.703 (β∈[0.09,0.82]) | coeff. libres : dans 1.14e-15, transport 2.508
G=36 K=36 | fréquence seule : dans 6.72e-06, transport 1.227 (|ΔT|max 0.11) | amplitude seule : dans 4.64e-05, transport 5.740 (β∈[0.08,0.76]) | coeff. libres : dans 6.66e-13, transport 4.736
G=36 K=72 | fréquence seule : dans 4.20e-06, transport 2.121 (|ΔT|max 0.20) | amplitude seule : dans 1.65e-05, transport 2.906 (β∈[0.31,0.55]) | coeff. libres : dans 2.54e-15, transport 2.640
[MESURE] T3-dans-la-fenêtre : résidu relatif dans la fenêtre : fréquence seule médian 3.54e-06, amplitude seule 4.55e-05 (ajustement non linéaire, K≥G ; ni l'un ni l'autre n'est contraint par la loi des vrais zéros)
[MESURE] T3-transport : résidu relatif sur les 36 écarts suivants : fréquence seule médian 1.525 (min 0.667), amplitude seule 3.337 (min 2.672), coefficients libres 3.044

## T4 contre-modèle β=1/4 : départ zéro 1 (ON), arrivée à T_l=T_2, β_l=1/4
phase_in_window = True
phase_excess = 0.011888357960508245
window_top = 0.023784561754531284
lam = 1.0005656787040293
lam_ge_1 = True
lam_lt = True
lam_bound = 1.0011320510423123
contacts_eq_line_times_lam = True
nested_k_ge_1 = True
nested_k_ge_0 = True
min_ratio = 0.05248724437159981
max_ratio = 0.8982644165198906
[PASS] T4-contrats : contrats géométriques réduits satisfaits par β_l=1/4 (λ=1.00057<1.00113, emboîtement k≥1) : aveugles à β
défaut arithmétique du remplacement zéro 2 → 1/4+iT_2 : max|D|=5.122e-02, rms/|C|med=0.656, med(|D|/erreur_loi)=2.6e+02
[PASS] T4-arithmétique : la famille modifiée ne reconstruit pas le reste avec les premiers de ζ (défaut non nul) ; cela montre seulement qu'un point de remplacement n'est pas un zéro de ζ, rien sur le zéro authentique

## T5a reclassification : intensité quadratique comme correction directe (N=300, p<2000)
lisse {'R2_lineaire': 0.8023, 'R2_intensite': 0.0001, 'R2_croise': 0.0028, 'R2_lin_plus_intensite': 0.8027, 'R2_lin_plus_croise': 0.8024, 'gain_intensite': 0.0004}
psi_brut {'R2_lineaire': 0.8524, 'R2_intensite': 0.4144, 'R2_croise': 0.0961, 'R2_lin_plus_intensite': 0.8586, 'R2_lin_plus_croise': 0.8524, 'gain_intensite': 0.0062}
[PASS] T5a : QUADRATIC_INTENSITY_AS_DIRECT_CORRECTION : R² linéaire 0.802 contre intensité 0.000 et croisé 0.003 (lissé) ; gain de l'intensité ajoutée 0.000 ; verdict REFUTED = l'intensité n'est pas la correction directe (les battements ne sont pas réfutés comme structure)

## T5b contacts : sous-ensemble sélectionné contre aléatoires STRATIFIÉS par hauteur (N=1000)
lisse : corr contact +0.5485 ; hasard non stratifié +0.8698±0.0037 (z=-86.1) ; hasard stratifié par hauteur +0.6313±0.0323 (z=-2.6)
psi_brut : corr contact +0.6705 ; hasard non stratifié +0.9142±0.0063 (z=-38.9) ; hasard stratifié par hauteur +0.7831±0.0168 (z=-6.7)
[MESURE] T5b : CONTACTS_STRATIFIED : lissé corr contact +0.549 contre stratifié +0.631±0.032 (z=-2.6) ; psi brut +0.671 contre +0.783±0.017 (z=-6.7) ; sélection spécifique après stratification : NON

## Verdicts
PER_GAP_LAW = PASS
AMPLITUDE_CHANGE_BREAKS_RECONSTRUCTION = TRUE
FREQUENCY_CHANGE_BREAKS_RECONSTRUCTION = TRUE
MIRROR_PAIR_BREAKS_RECONSTRUCTION = TRUE
FREQUENCY_ONLY_COMPENSATION_TRANSPORTS = FALSE
AMPLITUDE_ONLY_COMPENSATION_TRANSPORTS = FALSE
COUNTERMODEL_QUARTER_SATISFIES_CONTRACTS = TRUE
QUADRATIC_INTENSITY_AS_DIRECT_CORRECTION = REFUTED
CONTACTS_STRATIFIED = NOT_SPECIFIC

Durée : 61.9 s
