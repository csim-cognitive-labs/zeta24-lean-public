# E121 -- forces verticales : serie complete des etages, chaine REELLE de zeros Odlyzko consecutifs

N=5 zeros REELS consecutifs (beta=0,5 pour tous, AUCUN synthetique sur cette chaine) :
T = [14.134725, 21.02204, 25.010858, 30.424876, 32.935062]
raccords assignes (convention deja utilisee E085-E118, p_min croit avec le rang) : [3, 5, 7, 11, 13]

## Série complète des étages (k, amplitude(k), énergie signée(k)) — Tour n=0 (T=14.134725) montrée en détail
| k | ray(k) | amplitude(k) | énergie signée(k) | Δ(k)=énergie(k+1)-énergie(k) |
|---|---|---|---|---|
| 0 | 1.1147 | 0.07464995 | 0.07464995 | -0.15807429 |
| 1 | 1.3922 | 0.08342434 | -0.08342434 | 0.17665442 |
| 2 | 1.7387 | 0.09323008 | 0.09323008 | -0.19741848 |
| 3 | 2.1715 | 0.10418839 | -0.10418839 | 0.22062315 |
| 4 | 2.7120 | 0.11643475 | 0.11643475 | -0.24655531 |
| 5 | 3.3870 | 0.13012055 | -0.13012055 | 0.27553555 |
| 6 | 4.2300 | 0.14541499 | 0.14541499 | -0.30792214 |
| 7 | 5.2828 | 0.16250715 | -0.16250715 | 0.34411547 |
| 8 | 6.5977 | 0.18160832 | 0.18160832 | nan |

## Énergie à SON PROPRE raccord, pour chaque Tour de la chaîne réelle (transmission verticale)
| n | T_n | raccord q_n | k du raccord | énergie signée à ce raccord | Δ_vertical = E_{n+1}(raccord n+1) - E_n(raccord n) |
|---|---|---|---|---|---|
| 0 | 14.134725 | 3 | 4 | 0.11643475 | -0.01227662 |
| 1 | 21.022040 | 5 | 10 | 0.10415813 | -0.00482172 |
| 2 | 25.010858 | 7 | 14 | 0.09933642 | 0.00563993 |
| 3 | 30.424876 | 11 | 22 | 0.10497635 | 0.00244468 |
| 4 | 32.935062 | 13 | 26 | 0.10742103 |  |

Δ_vertical (transmission réelle d'un Tour au suivant, à leurs propres raccords) : [-0.01227662, -0.00482172, 0.00563993, 0.00244468]
tous du même signe ? False (fait numérique brut sur cette chaîne de 5 zéros réels, aucune extrapolation)

## Distinction explicite : pas géométrique (β-aveugle, théorème) vs taux de croissance de l'amplitude (β-visible) -- E120 nommait 'pente' les deux à la fois, ce qui a produit la phrase contradictoire relevée par l'auteur.
pas géométrique à T=14.134725 (log(C_k+1)-log(C_k), theoreme, IDENTIQUE quel que soit β) : 0.222260612
taux de croissance log(amplitude) par étage à β=0,5 : 0.111130306 ; à β=0,7 : 0.155582428 -- DIFFÉRENT (le taux de croissance de l'AMPLITUDE dépend de β, contrairement au pas géométrique des rayons eux-mêmes ; E120 avait raison sur la formule mais tort de la décrire comme 'la pente, β-aveugle comme en E119' -- E119 portait sur le pas geometrique, pas sur ce taux).

## Vérification exhaustive du théorème déjà compilé `energy_balance_two_primes_false` (HorizontalExclusion.lean) : à MÊME T, aucun β≠0,5 ne peut satisfaire les DEUX égalités d'amplitude aux deux raccords simultanément.
β* qui égalise l'amplitude au raccord q1=3 (seul) : 0.4999999999999999
β* qui égalise l'amplitude au raccord q2=5 (seul) : 0.5
les deux β* coïncident-ils (seule façon de satisfaire les DEUX égalités à la fois) ? True
balayage exhaustif de β sur 2000 points : nombre de β qui satisfont les DEUX égalités simultanément (à 1e-6) : 0 (0 attendu, sauf β=0,5 lui-même — conforme au théorème `energy_balance_two_primes_false`, vérifié ici sur un balayage fin plutôt que sur 19 points comme en E120).

## Conclusion (corrections explicites des deux erreurs relevées par l'auteur sur E120)
1. La série complète des étages C_k, amplitude(k), énergie signée(k) et Δ(k) est maintenant explicitement construite (partie A) — E120 ne le faisait pas, l'objection est fondée et acceptée sans réserve.
2. Le 'pas géométrique' (β-aveugle, théorème `contactAt_consecutive_logWidth`, fait d'E119) et le 'taux de croissance de l'amplitude' (β-visible, `d(log amplitude)/dk = β·π/T`) sont maintenant nommés et tracés séparément (partie B) — E120 les confondait sous le mot 'pente', ce qui produisait la phrase contradictoire relevée par l'auteur ; corrigé.
3. Chaîne verticale réelle (partie A) : la transmission d'énergie au raccord, d'un zéro réel au suivant, est numériquement de signe NON constant sur les 5 zéros testés — fait brut, sans théorème, sans extrapolation à tout le domaine.
4. Le mécanisme déjà compilé (`energy_balance_two_primes_false`) est reconfirmé de façon EXHAUSTIVE (2000 points, pas 19) : 0 valeur(s) de β satisfont les deux égalités d'amplitude simultanément, hors β=0,5 lui-même — c'est un théorème, pas une observation statistique, et il est ici illustré sans l'affaiblir avec un critère d'encadrement ad hoc.

**Ce que ceci établit, honnêtement** : le mécanisme qui interdit à une Tour hors ligne (même T, β≠0,5) de reproduire EXACTEMENT l'énergie de la Tour réelle aux deux raccords à la fois est déjà un théorème compilé, confirmé ici sans faille sur un balayage exhaustif. **Ce que ceci n'établit PAS** : que cette égalité exacte aux deux raccords soit elle-même la condition que l'insertion verticale impose réellement — c'est exactement la 'relation de taille' identifiée dans CLAUDE.md §4 et le maître sémantique (§ poussée verticale, 2026-09-28) comme absente de la base et de Mathlib. Aucun théorème nouveau n'est produit ici ; E120 est retiré comme non concluant (l'auteur avait raison), remplacé par cette mesure directe et honnête.

STATUS = CORRECTION D'E120 + MESURE DIRECTE (aucun théorème nouveau) -- la chaîne verticale réelle et le mécanisme horizontal déjà compilé sont maintenant mesurés correctement, sans le critère ad hoc retiré. RH_FOUND inchangé.
