# Matrice de combinaison terminale

## Sélection automatique des trois meilleures survivantes

Barème ordinal commun : indépendance de RH, force de fermeture, support exact Lean, support du
holdout, puis nombre de maillons manquants. Les trois premières sont :

1. H2 — interlacement A/G : fermeture directe, support numérique le plus large, un mécanisme
   xi-spécifique global encore manquant.
2. H4 — jet central : identité de Taylor exacte et holdouts indépendants, mais borne uniforme du
   reste et transport sur A=0 manquants.
3. H12 — compteur droit concret : compteur/monotonie/argument-principe Lean prouvés, mais la seule
   prémisse terminale restante est une borne brute target-strength.

Le classement ne transforme aucun de ces maillons ouverts en prémisse.

## Compositions obligatoires

| Composition | Théorème réellement déduit si les prémisses complètes étaient prouvées | Verdict de la campagne |
|---|---|---|
| H2 + H3 | `∀y,t, 0<y<1/4 -> ¬(A=0 ∧ G=0)`; H3 devient redondante après H2 complète | Aucun maillon ouvert n'est éliminé; numérique + numérique n'est pas preuve |
| H2 + H4 | Même exclusion OFF, par interlacement ou par signe certifié de G sur A=0 | Les deux routes ont des obligations analytiques distinctes; pas de bootstrapping |
| H4 + H21 | `x≠0 -> y=x²>0`, puis certificat de G sur A=0 -> contradiction | Exact conditionnel; le reste uniforme H4 manque |
| H21 + H25 | `x≠0` donne dispersion positive et exponent miroir >1/2; une size-law centrale l'exclut | La size-law utile est RH-hard; aucune fermeture indépendante |
| H21 + H28 | Tout OFF injecte une dispersion positive dans le coefficient global proposé | Aucun coefficient indépendamment nul/de signe terminal n'a été trouvé |
| H22 + H28 | Un coefficient global rigide interdirait le discriminant orbital négatif | La rigidité connue de force suffisante est Laguerre–Pólya/Jensen complète, donc RH-hard |
| H12 + H25 | Deux critères terminaux alternatifs: borne du compteur ou size-law miroir | Aucun ne déduit l'autre; combinaison sans nouveau theorem |
| H12 + H33 | Une forme positive devrait borner le compteur brut par un reste décroissant | Aucun pont forme quadratique -> contour brut; Weil/Li complets sont RH-hard |
| H31 + H32 | Courbure + Wronskien global de signe pourraient empêcher permutation/collision | Les signes changent et J>0 à une intersection l'autorise; route fermée négativement |
| H29 + H34 | Même signe + coût uniforme donneraient un lower bound par nombre d'OFF | Le coût radial tend vers zéro lorsque x→0; H34 est réfutée |

## Combinaisons des trois meilleures

| Composition | Nouveau contenu exact | Maillon qui reste |
|---|---|---|
| H2 + H4 | Deux certificats indépendants du même no-common-zero | soit interlacement global, soit reste uniforme; aucun n'est dérivé de l'autre |
| H2 + H12 | H2 annulerait le support que H12 compte | H2 complète équivaut déjà à l'exclusion; H12 n'aide pas à prouver l'interlacement |
| H4 + H12 | Un certificat de jet pourrait annuler chaque contribution au compteur | il manque le passage uniforme sur toutes les composantes A=0, exactement le cœur H4 |
| H2 + H4 + H12 | exclusion locale A/G -> support droit vide -> compteur nul -> ligne critique | chaîne conditionnelle cohérente, mais son premier maillon universel n'est pas prouvé |

## Verdict

Aucune paire ni triple ne produit un théorème terminal nouveau à partir des seuls faits acquis.
La meilleure route empirique reste H2; la meilleure interface formelle reste H12. Elles décrivent
le même verrou à deux niveaux différents et ne se prouvent pas mutuellement avec les résultats
actuels.
