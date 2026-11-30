# E206 — registre des écarts de premiers (canal de comptage)

9591 écarts, x <= 1e+05, 5000 zéros, durée 116 s.

## Contrôles

- Lean gap_modulation_le_envelope : |Delta b_j| <= 2 p_n^{-1/2} g_n / log p_n, 5000 zéros x tous les écarts : PASS — rapport max 1.0000 sur 9591 écarts x 5000 zéros (x <= 1e+05)
- formule explicite du canal J tronquée à 5000 zéros (observation) : PASS — RMS(R_J - S_5000) aux premiers = 0.357 ; RMS(R_J) = 4.155
- Lean gapCountingEnvelope_grammar : g = 6 m + a sur tous les écarts : PASS — 9591 écarts
- Lean primeGap_ge_classFloor : g >= plancher(a) pour p_n > 3 : PASS — classes présentes [0, 2, 4]
- Lean countingDeficit_gap_bounds : 1 - g/log p_n <= Delta(pi - li_2) <= 1 - g/log p_{n+1} : PASS — 9591 écarts
- zéro 1 : |Delta b_n| <= enveloppe de l'écart (Lean) : PASS — max 1.000, médiane 0.687
- zéro 1, d = 0.1 : membre bas hypothétique sous l'enveloppe ON (Lean gap_envelope_le_onLine_of_low) : PASS — tous les écarts
- zéro 1, d = 0.25 : membre bas hypothétique sous l'enveloppe ON (Lean gap_envelope_le_onLine_of_low) : PASS — tous les écarts
- zéro 2 : |Delta b_n| <= enveloppe de l'écart (Lean) : PASS — max 1.000, médiane 0.706
- zéro 2, d = 0.1 : membre bas hypothétique sous l'enveloppe ON (Lean gap_envelope_le_onLine_of_low) : PASS — tous les écarts
- zéro 2, d = 0.25 : membre bas hypothétique sous l'enveloppe ON (Lean gap_envelope_le_onLine_of_low) : PASS — tous les écarts
- zéro 3 : |Delta b_n| <= enveloppe de l'écart (Lean) : PASS — max 1.000, médiane 0.700
- zéro 3, d = 0.1 : membre bas hypothétique sous l'enveloppe ON (Lean gap_envelope_le_onLine_of_low) : PASS — tous les écarts
- zéro 3, d = 0.25 : membre bas hypothétique sous l'enveloppe ON (Lean gap_envelope_le_onLine_of_low) : PASS — tous les écarts
- zéro 4 : |Delta b_n| <= enveloppe de l'écart (Lean) : PASS — max 1.000, médiane 0.701
- zéro 4, d = 0.1 : membre bas hypothétique sous l'enveloppe ON (Lean gap_envelope_le_onLine_of_low) : PASS — tous les écarts
- zéro 4, d = 0.25 : membre bas hypothétique sous l'enveloppe ON (Lean gap_envelope_le_onLine_of_low) : PASS — tous les écarts
- zéro 5 : |Delta b_n| <= enveloppe de l'écart (Lean) : PASS — max 1.000, médiane 0.694
- zéro 5, d = 0.1 : membre bas hypothétique sous l'enveloppe ON (Lean gap_envelope_le_onLine_of_low) : PASS — tous les écarts
- zéro 5, d = 0.25 : membre bas hypothétique sous l'enveloppe ON (Lean gap_envelope_le_onLine_of_low) : PASS — tous les écarts
- zéro 6 : |Delta b_n| <= enveloppe de l'écart (Lean) : PASS — max 1.000, médiane 0.694
- zéro 6, d = 0.1 : membre bas hypothétique sous l'enveloppe ON (Lean gap_envelope_le_onLine_of_low) : PASS — tous les écarts
- zéro 6, d = 0.25 : membre bas hypothétique sous l'enveloppe ON (Lean gap_envelope_le_onLine_of_low) : PASS — tous les écarts
- zéro 7 : |Delta b_n| <= enveloppe de l'écart (Lean) : PASS — max 1.000, médiane 0.703
- zéro 7, d = 0.1 : membre bas hypothétique sous l'enveloppe ON (Lean gap_envelope_le_onLine_of_low) : PASS — tous les écarts
- zéro 7, d = 0.25 : membre bas hypothétique sous l'enveloppe ON (Lean gap_envelope_le_onLine_of_low) : PASS — tous les écarts
- zéro 8 : |Delta b_n| <= enveloppe de l'écart (Lean) : PASS — max 1.000, médiane 0.697
- zéro 8, d = 0.1 : membre bas hypothétique sous l'enveloppe ON (Lean gap_envelope_le_onLine_of_low) : PASS — tous les écarts
- zéro 8, d = 0.25 : membre bas hypothétique sous l'enveloppe ON (Lean gap_envelope_le_onLine_of_low) : PASS — tous les écarts
- zéro 9 : |Delta b_n| <= enveloppe de l'écart (Lean) : PASS — max 1.000, médiane 0.703
- zéro 9, d = 0.1 : membre bas hypothétique sous l'enveloppe ON (Lean gap_envelope_le_onLine_of_low) : PASS — tous les écarts
- zéro 9, d = 0.25 : membre bas hypothétique sous l'enveloppe ON (Lean gap_envelope_le_onLine_of_low) : PASS — tous les écarts
- zéro 10 : |Delta b_n| <= enveloppe de l'écart (Lean) : PASS — max 1.000, médiane 0.706
- zéro 10, d = 0.1 : membre bas hypothétique sous l'enveloppe ON (Lean gap_envelope_le_onLine_of_low) : PASS — tous les écarts
- zéro 10, d = 0.25 : membre bas hypothétique sous l'enveloppe ON (Lean gap_envelope_le_onLine_of_low) : PASS — tous les écarts
- zéro 11 : |Delta b_n| <= enveloppe de l'écart (Lean) : PASS — max 1.000, médiane 0.707
- zéro 11, d = 0.1 : membre bas hypothétique sous l'enveloppe ON (Lean gap_envelope_le_onLine_of_low) : PASS — tous les écarts
- zéro 11, d = 0.25 : membre bas hypothétique sous l'enveloppe ON (Lean gap_envelope_le_onLine_of_low) : PASS — tous les écarts
- zéro 12 : |Delta b_n| <= enveloppe de l'écart (Lean) : PASS — max 1.000, médiane 0.701
- zéro 12, d = 0.1 : membre bas hypothétique sous l'enveloppe ON (Lean gap_envelope_le_onLine_of_low) : PASS — tous les écarts
- zéro 12, d = 0.25 : membre bas hypothétique sous l'enveloppe ON (Lean gap_envelope_le_onLine_of_low) : PASS — tous les écarts

## Passages

| zero | signe_U_fibre | corr_U_fibre | mediane_Q_sur_fibre | signe_U_fibre_interieur | corr_U_fibre_interieur | mediane_Q_sur_fibre_interieur | mediane_Q_sur_fibre_interieur_sur_sqrtp | mediane_fibre_sur_env | corr_fibre_env_cos | ecarts_avec_contact_li | fibre_sur_env_avec_contact_li | fibre_sur_env_sans_contact_li | signe_U_fibre_w36 | mediane_Q_sur_fibre_w36 | rupture_d0.1_part_ecarts_defaut_gt_Q | rupture_d0.25_part_ecarts_defaut_gt_Q |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 1 | 0.508 | 0.018 | 91.587 | 0.477 | 0.018 | 154.744 | 0.726 | 0.687 | 0.996 | 44 | 0.992 | 0.685 | 0.526 | 10.050 | 0.012 | 0.086 |
| 2 | 0.506 | 0.028 | 89.136 | 0.492 | 0.028 | 155.131 | 0.707 | 0.706 | 0.994 | 61 | 0.996 | 0.704 | 0.538 | 9.116 | 0.010 | 0.090 |
| 3 | 0.512 | 0.010 | 91.095 | 0.478 | 0.010 | 153.902 | 0.713 | 0.700 | 0.995 | 70 | 0.993 | 0.697 | 0.545 | 8.891 | 0.010 | 0.088 |
| 4 | 0.507 | 0.019 | 89.810 | 0.473 | 0.019 | 155.645 | 0.714 | 0.701 | 0.994 | 85 | 0.994 | 0.697 | 0.504 | 9.033 | 0.012 | 0.088 |
| 5 | 0.502 | 0.022 | 90.650 | 0.511 | 0.022 | 154.847 | 0.721 | 0.694 | 0.991 | 91 | 0.992 | 0.691 | 0.519 | 8.716 | 0.013 | 0.091 |
| 6 | 0.510 | 0.027 | 90.027 | 0.485 | 0.027 | 155.460 | 0.721 | 0.694 | 0.991 | 99 | 0.995 | 0.690 | 0.568 | 9.740 | 0.012 | 0.089 |
| 7 | 0.509 | 0.025 | 89.488 | 0.492 | 0.025 | 155.601 | 0.712 | 0.703 | 0.990 | 102 | 0.994 | 0.699 | 0.579 | 8.769 | 0.013 | 0.089 |
| 8 | 0.502 | 0.026 | 89.901 | 0.503 | 0.026 | 155.041 | 0.717 | 0.697 | 0.988 | 107 | 0.993 | 0.693 | 0.564 | 8.768 | 0.010 | 0.092 |
| 9 | 0.510 | 0.033 | 89.388 | 0.491 | 0.033 | 155.387 | 0.714 | 0.703 | 0.990 | 119 | 0.993 | 0.699 | 0.549 | 8.523 | 0.012 | 0.092 |
| 10 | 0.505 | 0.031 | 88.144 | 0.505 | 0.031 | 155.606 | 0.709 | 0.706 | 0.987 | 124 | 0.995 | 0.701 | 0.560 | 8.087 | 0.011 | 0.093 |
| 11 | 0.502 | 0.016 | 87.262 | 0.499 | 0.016 | 155.648 | 0.710 | 0.707 | 0.987 | 131 | 0.995 | 0.700 | 0.553 | 9.184 | 0.012 | 0.092 |
| 12 | 0.504 | 0.035 | 90.553 | 0.499 | 0.035 | 154.525 | 0.715 | 0.701 | 0.985 | 134 | 0.995 | 0.696 | 0.568 | 8.507 | 0.012 | 0.094 |
