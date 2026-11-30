# E115 -- Couplage inter-Tours, deux premiers zeros ON reels publies (Odlyzko) : ON=separation VERTICALE (ΔT), OFF=separation LATERALE (Δβ, meme T)

z1 : rang n=1, T1=14.134725142, Occ(z1)=2, p_min(z1)=3, g_n=1 (=g_1, apres le premier premier '2' -- plancher universel g≥1 seul applicable ici, `primeGap_ge_one`)
z2 : rang n=2, T2=21.022039639, Occ(z2)=3, p_min(z2)=5 — le raccord partage p_min(z1)=Occ(z2)=3 EST le pivot commun p_(n+1) de la note de l'auteur
edge de z2 (Occ(z2)=3 -> p_min(z2)=5) : g_(n+1)=2, et Occ(z2)=3>2 -> le plancher FORT (`primeGap_ge_two_of_two_lt`) s'applique deja a ce cran, pas seulement le plancher universel (`primeGap_ge_one`).

## A. Separation ON (verticale) — z1, z2, deux vrais zeros distincts

- ΔT = T2 − T1 = 6.887314497
- espacement moyen local (asymptotique classique, Riemann–von Mangoldt, PAS un theoreme de ce depot) 2π/log(T1/2π) = 7.749771624
- S_1 = ΔT·log(T1/2π)/(2π) = 0.888711930 (normalisation type Montgomery, deja mesuree E114 sur 5000 zeros, stable ~1 — coherent ici sur ce seul couple)
- D_V := ΔT / (2π/log(T1/2π)) = 0.888711930  (= S_1, memes deux nombres, ecrit deux fois pour matcher la notation de l'auteur — PAS un theoreme, un observable experimental)

## B. Separation OFF (laterale) — controle synthetique meme T1, beta=0,4 / 0,6

- δ_mirror(β,T1) = φ(β,T1) − φ(1−β,T1) = 0.014131632 rad (VALEUR EXACTE, `phase_identity` ; independant de q)
- borne compilee `mirror_translation_lt` : 0 < δ_mirror < (1−2β)/T1 = 0.014149550 (OK — controle de coherence)
- pas de Tour (increment de phase par anneau) = π/T1 = 0.222260612
- D_H := δ_mirror / (π/T1) = 0.063581362  (normalisation EXPERIMENTALE proposee par l'auteur, jamais declaree canonique — §9/§10 de sa note)

- D² := D_V²+D_H² : ON = 0.789808895 (D_H=0, β1=β2=0,5 exactement) ; OFF = 0.004042590 (D_V=0, meme T par construction du miroir) — deux axes orthogonaux, PAS une metrique demontree imposee par les equations.

## C. Identite triviale (composition, PAS un theoreme Lean ce tour) et plancher mobile

- ΔΘ_1 = T1·r_1 = 5.731137858 (edge 2->3) ; ΔΘ_2 = T2·r_2 = 10.738596511 (edge 3->5, au RACCORD partage)
- somme telescopee attendue T1·log(p_min(z2)/Occ(z1)) = T1·log(5/2) = 12.951517645
- D_n := ΔΘ_1+ΔΘ_2 − T1·log(p_min(z2)/Occ(z1)) = 3.518216724
- (T2−T1)·r_2 = 3.518216724  -> identite verifiee a 8.88e-16 pres (OK)
- E_n^inter := δT_n·r_(n+1) = 3.518216724 > 0 (ON, δT>0 mesure directement, aucune circularite evitee ici — c'est exactement la limite que l'auteur souligne §5 de sa note : cette forme UTILISE encore ΔT>0, elle n'etablit rien de nouveau seule)
- pour OFF (δT=0 par construction du miroir) : E_n^inter^OFF = 0 necessairement
- plancher mobile compile sur l'edge de z2 (Occ(z2)=3>2 -> `primeGap_ge_two_of_two_lt` applicable) : ΔΘ_2 ≥ T2·log(1+2/Occ(z2)) = 10.738596511 ; mesure reelle ΔΘ_2=10.738596511 (OK, borne tenue (egalite exacte : r_n=log(1+g_n/p_n) est une identite, pas seulement une borne))

## D. Figures produites
- `e115_figA_analytic_plane_scaled.png` : plan analytique (β,T) reel, ON=segment vertical, OFF=segment lateral (zoom etiquete a droite, echelle honnete).
- `e115_figB_tower_log_view.png` : vue Tour logarithmique, z1/z2 (ON, raccord premier partage p_min(z1)=Occ(z2)=3) contre paire OFF synthetique a T1 (quasi-superposees).
- `e115_figC_normalized_axes.png` : D_V/D_H/D² normalises, ON vs OFF, deux axes distincts sur ce couple.

## E. Verdict honnete (correction explicite du vocabulaire, suite a la relecture demandee par l'auteur)
Ce script NE DEMONTRE PAS que les Tours OFF « s'attirent » au sens d'une dynamique (le mot exige un gradient oriente qui REDUIT une distance quand elle varie — non teste ici). Ce qui est etabli, compile et maintenant visualise a l'echelle reelle :
- ON (z1,z2 reels) : Δβ=0 (β=0,5 exactement pour les deux), ΔT=6.887314>0, D_V=0.8887 — separation VERTICALE, aucune separation laterale.
- OFF (synthetique, meme T1) : ΔT=0 par construction du miroir, δ_mirror=0.014132 rad>0, D_H=0.0636 — separation LATERALE seule, borne `mirror_translation_lt` verifiee (0.014132 < 0.014150).
- L'identite D_n=(T2−T1)·r_2 tient exactement (8.88e-16 d'ecart) — composition triviale de faits deja compiles, PAS un nouveau theoreme Lean ce tour ; E_n^inter UTILISE encore ΔT>0 dans sa definition (l'auteur le souligne lui-meme §5) — ne prouve donc rien de circulaire-libre.
- Plancher mobile (`primeGap_ge_two_of_two_lt`, deja compile) verifie sur ΔΘ_2 : 10.738597 ≥ 10.738597.
- D_V/D_H/D² restent des normalisations EXPERIMENTALES proposees par l'auteur (§9/§10 de sa note), PAS des metriques demontrees imposees par les equations — aucune declaration de canonicite n'est faite ici, conformement a l'exigence explicite.
- Metaphore corrigee, suivant l'avis du maitre mathematicien consulte : ON = separation spectrale verticale (motivee par Montgomery/GUE, jamais importee comme premisse) ; OFF = confinement miroir LATERAL a hauteur constante, O(1/T) — pas encore une force attractive demontree.

BORNÉ : D_H << D_V sur ce seul couple de zeros reels (0,063 vs 0,888) ; aucune extrapolation asymptotique faite ici (contrairement a la note de l'auteur §4, dont la limite T→∞ n'est PAS testee par ce script — candidate pour un futur E116 sur 5000 zeros).
NON DÉMONTRÉ : toute dynamique attractive/repulsive orientee ; toute metrique D canonique ; tout lien entre D_V/D_H et une contradiction OFF/ON.
SÉLECTIONS : Terminal/TranslationVsProgression.lean (`mirror_translation_lt`), Terminal/MirrorFrequency.lean (`phase_increment_eq_pi_span`), Terminal/ContinuousProgression.lean (`primeGap_ge_one`, `primeGap_ge_two_of_two_lt`, plancher mobile), E114 (S_n, cite). RH_FOUND=FALSE.
