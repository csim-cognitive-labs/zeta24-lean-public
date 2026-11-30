# E106 -- frontiere dernier rayon / Tour suivante : intrinseque ou injecte de l'exterieur ?

## Confirmation du detail graphique (E088, schema 1, jamais rejoue -- recalcule ici a l'identique)
- T1 (premier zero ON publie) = 14.134725142
- k = pivotCoordinate(0.5, T1, p_min(z1)=3) = 4
- C_k = C_4 = 2.711958785 ; C_(k+1) = C_5 = 3.386956682 (~ 3.387, tel que rapporte)
- correspond exactement a la valeur citee (3.387) : OUI

## Q1 -- la trajectoire de z1 s'arrete-t-elle physiquement au dernier rayon (comptage) ?
- C_6(z1) = 4.229959404 -- EXISTE, calcule explicitement (la suite geometrique ne s'arrete pas)
- C_7(z1) = 5.282782816 -- EXISTE, calcule explicitement (la suite geometrique ne s'arrete pas)
- C_8(z1) = 6.597650619 -- EXISTE, calcule explicitement (la suite geometrique ne s'arrete pas)
Reponse : NON. `ray(b,T,k) = exp((phi+k*pi)/T)` est definie pour tout k -- rien n'empeche de calculer C_6, C_7, C_8. Ce qui est choisi n'est PAS un arret physique, c'est LEQUEL de ces contacts compte comme reference de comptage -- deja un theoreme compile, rigide, `pivotCoordinate_isLeast` (`Direct/PivotCell.lean`) : le plus petit k tel que q <= C_(k+1)(b,T), avec q = p_min(z1) -- q est une donnee EXTERNE (rang de z1 dans l'enumeration des premiers), jamais derivable de (beta,T) seuls. Deja demontre negativement par E088 schema 3 (controle du collage) : forcer deux zeros distincts a partager (beta,T) ne force PAS Occ/p_min identiques -- la rigidite tangentielle ne porte que sur (beta,T), jamais sur le pivot p_min lui-meme.

Consequence sur la Tour SUIVANTE (z2, T2 reel publie != T1) : ce n'est PAS une continuation de la meme courbe -- rho = beta+iT differe (T change), donc la spirale elle-meme est un objet geometrique entierement distinct des le depart (Figure 1). Il n'y a rien a 'quitter' au sens d'une trajectoire partagee entre z1 et z2 : chaque zero a SA PROPRE courbe.

## Q2 -- paire OFF a MEME T (E095) : deux Tours authentiques sans progression de hauteur
- meme T = 14.134725142 pour les deux membres synthetiques etiquetes (beta=0.4 SYNTHETIQUE, beta=0.6 SYNTHETIQUE -- jamais un zero reel)
- rho(beta=0.4) = (0.4+14.134725142j) != rho(beta=0.6) = (0.6+14.134725142j) : deux courbes DIFFERENTES des le depart, jamais une seule trajectoire qui se scinderait

### Ordre entre les deux membres a T egal : intrinseque (fonction de (T,beta) SEUL), deja compile
`fnZeroOrderKey(z) := (T(z), beta(z))` (ordre lexicographique) ; `thm_zeroMemberPrecedes_iff_height_radial_lex` (`RHV3Lean/Objects/ZeroGapGrammar.lean`) : z precede z' ssi T(z) < T(z'), OU T(z)=T(z') ET beta(z) < beta(z'). A T egal, AUCUN rang premier n'intervient -- l'ordre ne depend que de (T,beta) du membre lui-meme.
- clef d'ordre (T,beta=0.4) = (14.134725142, 0.4) ; (T,beta=0.6) = (14.134725142, 0.6)
- (T,0.4) < (T,0.6) au sens lexicographique : OUI -- donc le membre a beta=0.4 PRECEDE (compile, intrinseque) celui a beta=0.6, meme si T ne progresse pas entre eux.

C'est exactement le DEUXIEME des trois points d'entree de beta (CLAUDE.md, 2026-09-27, correction 'beta entre par TROIS points, pas deux') : le tie-break lexicographique. Contrairement au pivot (Q1), CETTE decision-la EST intrinseque -- mais elle est deja connue, deja nommee, deja comptee comme point d'entree #2 de beta ; ce n'est pas un mecanisme nouveau.

## Verdict
L'intuition de l'auteur etait juste sur le fond (il existe bien un mecanisme, plus fondamental que le simple fait qu'il y ait une infinite de rayons) -- mais decompose precisement, ce mecanisme se resout en DEUX faits DEJA compiles, deja rigides, jamais un troisieme canal :
1. Quel rayon compte comme contact (le 'dernier rayon' de comptage) : `pivotCoordinate_isLeast`, theoreme rigide, mais PAS intrinseque a la seule geometrie (beta,T) -- exige p_min(z), une reference externe (rang dans l'enumeration des premiers). Deja demontre (E088 schema 3).
2. Quel membre precede l'autre quand T ne progresse pas : `thm_zeroMemberPrecedes_iff_height_radial_lex`, theoreme rigide, INTRINSEQUE (fonction de (T,beta) du membre seul). C'est le point d'entree #2 de beta, deja identifie.
Aucun des deux n'est un canal beta-visible NOUVEAU : le premier est deja range dans la question ouverte (rang/p_min, R1-R4, aucune n'atteint C_lecture) ; le second est deja l'un des trois points d'entree recences. Rien ici n'est 'plus discriminant que les ecarts modulo 6' au sens ou cela ouvrirait une contradiction OFF/ON : les deux faits coexistent deja sans contact demontre avec C_lecture. Aucune contradiction, RH_FOUND=FALSE.
