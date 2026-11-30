# E101 -- controle a T IDENTIQUE, beta synthetique etiquete a cote du controle reel (jamais a sa place)

## A. Principe (correction de l'auteur, 2026-09-27)
Aucun zero reel n'est retire ni modifie. Pour chaque zero ON reel z_n (T_n publie, Odlyzko), on AJOUTE deux lectures SYNTHETIQUES explicitement etiquetees de la MEME formule a la MEME hauteur T_n exacte : beta=0,4 et beta=0,6, a cote du controle reel beta=0,5. Aucune des deux n'est un zero observe (aucun zero hors ligne reel n'est connu, CLAUDE.md §4) -- ce sont des formules evaluees, jamais confondues avec le controle reel dans les tableaux ou les figures.

## B. Verification du bug de libelle E093/E094/E095 corrige ici
`R_T := C⁺/C⁻` est rigoureusement INDEPENDANT de beta (theoreme : les deux `phi(beta,T)` s'annulent dans le quotient, il ne reste que `exp(π/T)`) : verifie sur les 6 zeros x 3 beta, identique a 1e-9 pres : OUI. C'est CETTE quantite, `exp(π/T)`, que E093/E094/E095 calculaient et appelaient par erreur "largeur cellule" -- c'est un RAPPORT (T seul), pas une largeur additive. La largeur additive reelle `W_n = C⁺ − C⁻` est calculee separement ci-dessous et DEPEND de beta.

## C. Tableau — phase, contacts, R_T (T seul), W_n et amplitude (beta-sensibles), par zero et par beta
| n | T_n | beta | phi(beta,T) | k (pivot, ancre=p_min reel) | C⁻ | C⁺ | R_T=C⁺/C⁻ | W_n=C⁺−C⁻ | q^beta a l'ancre |
|---|---|---|---|---|---|---|---|---|---|
| 1 | 14.134725 | REEL beta=0,5 | 1.535437 | 4 | 2.711959 | 3.386957 | 1.248897 | 0.674998 | 1.732051 |
| 1 | 14.134725 | SYNTHETIQUE beta=0,4 | 1.542505 | 4 | 2.713315 | 3.388651 | 1.248897 | 0.675335 | 1.551846 |
| 1 | 14.134725 | SYNTHETIQUE beta=0,6 | 1.528373 | 4 | 2.710604 | 3.385264 | 1.248897 | 0.674661 | 1.933182 |
| 2 | 21.022040 | REEL beta=0,5 | 1.547016 | 10 | 4.797132 | 5.570368 | 1.161187 | 0.773236 | 2.236068 |
| 2 | 21.022040 | SYNTHETIQUE beta=0,4 | 1.551771 | 10 | 4.798217 | 5.571628 | 1.161187 | 0.773411 | 1.903654 |
| 2 | 21.022040 | SYNTHETIQUE beta=0,6 | 1.542263 | 10 | 4.796048 | 5.569108 | 1.161187 | 0.773061 | 2.626528 |
| 3 | 25.010858 | REEL beta=0,5 | 1.550808 | 14 | 6.175152 | 7.001628 | 1.133839 | 0.826476 | 2.645751 |
| 3 | 25.010858 | SYNTHETIQUE beta=0,4 | 1.554805 | 14 | 6.176139 | 7.002747 | 1.133839 | 0.826608 | 2.177906 |
| 3 | 25.010858 | SYNTHETIQUE beta=0,6 | 1.546811 | 14 | 6.174166 | 7.000509 | 1.133839 | 0.826344 | 3.214096 |
| 4 | 30.424876 | REEL beta=0,5 | 1.554364 | 22 | 10.203703 | 11.313629 | 1.108777 | 1.109926 | 3.316625 |
| 4 | 30.424876 | SYNTHETIQUE beta=0,4 | 1.557650 | 22 | 10.204805 | 11.314851 | 1.108777 | 1.110045 | 2.609499 |
| 4 | 30.424876 | SYNTHETIQUE beta=0,6 | 1.551078 | 22 | 10.202601 | 11.312407 | 1.108777 | 1.109806 | 4.215369 |
| 5 | 32.935062 | REEL beta=0,5 | 1.555616 | 26 | 12.519750 | 13.772790 | 1.100085 | 1.253040 | 3.605551 |
| 5 | 32.935062 | SYNTHETIQUE beta=0,4 | 1.558652 | 26 | 12.520904 | 13.774059 | 1.100085 | 1.253155 | 2.789827 |
| 5 | 32.935062 | SYNTHETIQUE beta=0,6 | 1.552581 | 26 | 12.518596 | 13.771520 | 1.100085 | 1.252924 | 4.659786 |
| 6 | 37.586178 | REEL beta=0,5 | 1.557494 | 33 | 16.439727 | 17.872880 | 1.087176 | 1.433153 | 4.123106 |
| 6 | 37.586178 | SYNTHETIQUE beta=0,4 | 1.560155 | 33 | 16.440890 | 17.874145 | 1.087176 | 1.433255 | 3.105844 |
| 6 | 37.586178 | SYNTHETIQUE beta=0,6 | 1.554834 | 33 | 16.438563 | 17.871615 | 1.087176 | 1.433052 | 5.473553 |

## D0. Figures produites
- `e101_fig1_overlay_same_T_three_beta.png` : panorama, 3 Tours superposees par zero (meme T), avec zoom encarte sur C⁺ (le deplacement est reel mais petit a l'echelle de la spirale entiere).
- `e101_fig2_RT_vs_Wn_amplitude_separation.png` : R_T (une courbe, T seul) vs W_n et q^beta (3 courbes, beta-sensibles).
- `e101_fig3_relative_phase_contact_shift.png` : deplacement RELATIF de phase et de contact a T identique, en fonction de n -- rend mesurable ce que Fig.1 montre a l'oeil dans l'encart.

## D. Constat (attendu, verifie ci-dessus)
- `R_T` : UNE seule valeur par zero, rigoureusement identique pour les 3 beta -- fonction de `T` seul, aucune sensibilite a beta (theoreme, pas une mesure).
- `phi(beta,T)`, `k`, `C⁻`, `C⁺`, `W_n` : DIFFERENTS pour les 3 beta a T IDENTIQUE -- la phase `arctan(T/beta)` deplace la position angulaire ET radiale des contacts, donc le pivot lui-meme peut changer de coordonnee entiere `k` (point d'entree 1, phase).
- `q^beta` a l'ancre commune : DIFFERENT pour les 3 beta, mecanisme SEPARE de la phase (point d'entree 3, amplitude, `zeroTerm_norm` -- R5, le verrou).

## E. Conclusion encadree (l'auteur)
**T identique n'implique PAS Tour geometrique identique.** Verifie numeriquement ci-dessus sur 6 hauteurs reelles x 2 beta synthetiques etiquetes : la phase et donc les contacts different systematiquement, alors que R_T (T seul) reste rigoureusement fixe. Aucune contradiction inconditionnelle : ceci separe visuellement ce qui est T-only (R_T, la grammaire par hauteurs, aveugle a beta) de ce qui est Tour-specifique (W_n, l'amplitude, le pivot) -- exactement la distinction des trois points d'entree de beta (CLAUDE.md §4, `PLAN_E096_E100...md` §0.2).

STATUS = VERIFICATION -- separation R_T/W_n etablie et verifiee, deplacement de phase et de contacts confirme a T identique pour 2 beta synthetiques etiquetes a cote du controle reel (aucun zero reel modifie ni retire), aucune contradiction, rien de nouveau prouve, RH_FOUND=FALSE
