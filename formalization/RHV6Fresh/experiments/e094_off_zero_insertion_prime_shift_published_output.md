# E094 -- insertion de zeros OFF synthetiques dans la sequence ON, decalage des pointeurs p_min

## A. Sequence ON pure (baseline, = E093), rang/p_min AVANT insertion
| n | T_n | p_min(z_n) AVANT |
|---|---|---|
| 1 | 14.134725 | 3 |
| 2 | 21.022040 | 5 |
| 3 | 25.010858 | 7 |
| 4 | 30.424876 | 11 |
| 5 | 32.935062 | 13 |
| 6 | 37.586178 | 17 |
| 7 | 40.918719 | 19 |
| 8 | 43.327073 | 23 |

## B. Deux zeros OFF synthetiques inseres (beta disclosed, AUCUN zero OFF reel connu) :
- OFF#1 : T=27.717867 (milieu de deux hauteurs reelles), beta=0.7 (synthetique)
- OFF#2 : T=39.252449 (milieu de deux hauteurs reelles), beta=0.3 (synthetique)

## C. Sequence MELANGEE (ON+OFF), triee par hauteur T -- ordre = `PZeroMemberPrecedes` (O7), rang = position dans cet ordre, p_min(rang r) = p(r+1) (meme regle, ON ou OFF, aucune distinction)

| rang | type | T | beta | p_min | p_min ON-avant (si ON) | decalage vs avant |
|---|---|---|---|---|---|---|
| 1 | ON z_1 | 14.134725 | 0.5 | 3 | 3 | +0 |
| 2 | ON z_2 | 21.022040 | 0.5 | 5 | 5 | +0 |
| 3 | ON z_3 | 25.010858 | 0.5 | 7 | 7 | +0 |
| 4 | **OFF OFF#1** | 27.717867 | 0.7 | **11** | — | — |
| 5 | ON z_4 | 30.424876 | 0.5 | 13 | 11 | +1 |
| 6 | ON z_5 | 32.935062 | 0.5 | 17 | 13 | +1 |
| 7 | ON z_6 | 37.586178 | 0.5 | 19 | 17 | +1 |
| 8 | **OFF OFF#2** | 39.252449 | 0.3 | **23** | — | — |
| 9 | ON z_7 | 40.918719 | 0.5 | 29 | 19 | +2 |
| 10 | ON z_8 | 43.327073 | 0.5 | 31 | 23 | +2 |

## D. Ce que chaque OFF "vole" (au sens precis du decalage de rang)
- **OFF#1** (rang 4, p_min=11) prend le rang qui, avant son insertion, aurait ete celui du zero ON suivant dans l'ordre par hauteur ; ce zero ON est repousse d'un cran, et son p_min passe au premier SUIVANT celui qu'il aurait recu sans cette insertion. Aucun premier n'est perdu ni duplique : OFF#1 recoit exactement le premier que le zero ON suivant aurait recu, et ce dernier recoit celui d'apres -- une chaine de decalage de longueur 1, jamais plus, jamais moins.
- **OFF#2** (rang 8, p_min=23) prend le rang qui, avant son insertion, aurait ete celui du zero ON suivant dans l'ordre par hauteur ; ce zero ON est repousse d'un cran, et son p_min passe au premier SUIVANT celui qu'il aurait recu sans cette insertion. Aucun premier n'est perdu ni duplique : OFF#2 recoit exactement le premier que le zero ON suivant aurait recu, et ce dernier recoit celui d'apres -- une chaine de decalage de longueur 1, jamais plus, jamais moins.

## E. Verifications (attendues 100% avant execution -- consequences forcees de theoremes deja compiles SANS restriction sur beta)
- increment du rang de EXACTEMENT 1 a chaque passage de la sequence melangee, ON ou OFF sans distinction : OUI sur les 9 passages (illustration de `eventIndex_succ_of_passage`, `Grammar/ExpectedMinimum.lean:60-63`, prouve pour TOUT `TZeroPassage`, aucune hypothese sur beta).
- progression stricte p_min(rang r) < p_min(rang r+1) : 9/9 (illustration de `expectedMinimumPrime_succ_of_passage`, meme fichier, meme generalite).
- injectivite du pointeur p_min sur toute la sequence melangee (ON+OFF) : OUI (10/10 valeurs distinctes) (illustration de `expectedMinimumPrime_injective`, meme fichier).

## F. Sur le "meta pattern" et l'"alternance stricte" invoques
Recherche faite AVANT cette experience (grep sur `RHV6final_STRATEGIE_*.md`, tout `RHV6Fresh/RHV6Fresh/`, tout `rhv3_lean/RHV3Lean/`) : aucun "meta pattern" ni regle d'"alternance stricte" gouvernant QUELS PREMIERS sont attribues aux zeros n'existe dans le code compile ni dans les maitres. Le seul usage compile d'"alternance stricte" (`Tower/CanonicalOrigin.lean`, § « L'alternance de cote a chaque croisement ») designe le changement de signe (+/-) de la courbe q^rho/rho de la Tour d'UN SEUL zero a chaque demi-tour de rotation -- une propriete geometrique interne a une seule Tour, sans aucun rapport avec l'ordre entre zeros ou l'attribution des premiers. L'unique regle compilee qui gouverne reellement l'attribution des premiers a l'insertion d'un zero (ON ou OFF) est le decalage de rang de +1, deja etabli SANS CONDITION SUR beta par `eventIndex_succ_of_passage`/`expectedMinimumPrime_succ_of_passage` -- ce que cette experience illustre numeriquement ci-dessus, rien de plus.

STATUS = VERIFICATION -- decalage de rang +1 par insertion confirme 100% (ON et OFF sans distinction), progression et injectivite intactes sur la sequence melangee, aucune rupture, aucun "meta pattern" d'alternance trouve sur l'attribution des premiers, aucune contradiction, rien de nouveau prouve
