# E095 -- insertion d'une PAIRE MIROIR FORCEE (meme T, beta et 1-beta) dans la sequence ON reelle

## A. Fait compile invoque (Foundation/ZetaReflect.lean, port zeta23, niveau 2 -- incontestable)
`zeta_reflect_zero` + `zetaReflect_im` (meme hauteur T) + `zetaReflect_re` (beta -> 1-beta) : un zero hors ligne n'est JAMAIS isole, il vient toujours avec son miroir A LA MEME HAUTEUR EXACTE.

## B. Paire inseree : beta=0.35 et beta*=0.65, toutes deux a T=31.679969 (entre z_4 et z_5 reels)

## C. Sequence melangee triee par (T, beta) -- ordre O7 exact (`fnZeroOrderKey`)
| rang | label | T | beta | p_min | ecart de hauteur vs precedent |
|---|---|---|---|---|---|
| 1 | z_1 (ON) | 14.134725 | 0.5 | 3 | — |
| 2 | z_2 (ON) | 21.022040 | 0.5 | 5 | 6.887314 |
| 3 | z_3 (ON) | 25.010858 | 0.5 | 7 | 3.988818 |
| 4 | z_4 (ON) | 30.424876 | 0.5 | 11 | 5.414019 |
| 5 | w (OFF-PAIR) | 31.679969 | 0.35 | 13 | 1.255093 |
| 6 | w* (OFF-PAIR) | 31.679969 | 0.65 | 17 | 0.000000 |
| 7 | z_5 (ON) | 32.935062 | 0.5 | 19 | 1.255093 |
| 8 | z_6 (ON) | 37.586178 | 0.5 | 23 | 4.651117 |
| 9 | z_7 (ON) | 40.918719 | 0.5 | 29 | 3.332541 |
| 10 | z_8 (ON) | 43.327073 | 0.5 | 31 | 2.408354 |

## D. Constat sur la paire elle-meme
- ecart de hauteur ENTRE LES DEUX MEMBRES DE LA PAIRE : 0.00e+00 (nul a la precision flottante -- tautologie de construction, `zetaReflect_im`, PAS un resultat numerique). C'est EXACTEMENT le cas "meme fibre" de `thm_zeroPairHeightGap_zero_iff_sameFiber` (`ZeroGapGrammar.lean`) : ce cas n'est pas une curiosite marginale de la grammaire, c'est LA FORME OBLIGEE de toute insertion hors ligne authentique.
- la paire occupe deux rangs CONSECUTIFS (rang 5 et suivant) : l'ordre radial (beta d'abord le plus petit) les separe malgre l'egalite de hauteur, conformement a `thm_zeroMemberPrecedes_iff_height_radial_lex`.
- consequence sur le decalage (a comparer a E094, ou un OFF ISOLE decalait les zeros ON suivants de +1) : une PAIRE force un decalage de +2 pour tous les zeros ON situes apres elle -- deux crans, jamais un, parce que la paire occupe deux rangs entiers, jamais un seul.

## E. Verifications (attendues 100%, memes theoremes qu'E094, aucune restriction sur beta)
- increment de rang exactement 1 a CHAQUE passage (y compris celui, a hauteur egale, entre les deux membres de la paire) : OUI sur 9 passages.
- progression stricte p_min : 9/9.
- injectivite de p_min sur toute la sequence : OUI (10/10).

## F. Ce que ceci change, et ce que ceci ne change pas, par rapport a E094
- CHANGE : le modele. Une insertion OFF authentique n'est jamais un point isole (E094 le modelisait ainsi par simplicite, disclosed a l'epoque) -- elle est TOUJOURS cette paire a hauteur egale. Le "regime" reel qui restreint la forme d'une insertion hors ligne, compile et invocable des maintenant, EST cette contrainte de pairage (`zeta_reflect_zero`), pas une exclusion totale.
- NE CHANGE PAS : aucune contradiction n'apparait. Le decalage de rang (+2 au lieu de +1), la progression et l'injectivite restent des consequences forcees des memes theoremes sans hypothese sur beta. La grammaire des premiers tolere aussi bien la paire que le point isole.
- CE QUI RESTE OUVERT, HONNETEMENT : aucune region de la bande critique (0<beta<1, beta!=1/2) n'est exclue par un theoreme compile dans cette base pour la hauteur T_OFF choisie ou toute autre -- les regions sans zero connues en theorie analytique des nombres (pres de Re(s)=1, via de la Vallee Poussin/Vinogradov-Korobov) ne sont NI compilees ici NI suffisantes pour exclure le milieu de la bande : c'est exactement le contenu de RH, toujours ouvert. Affirmer un "regime" au-dela du pairage force serait fabriquer une premisse.

STATUS = VERIFICATION -- pairage force confirme (ecart de hauteur nul entre les deux membres, tautologie de zetaReflect_im), decalage de rang +2 (au lieu de +1 pour un isole), progression et injectivite intactes ; aucune contradiction ; aucune exclusion de la bande critique etablie au-dela du pairage
