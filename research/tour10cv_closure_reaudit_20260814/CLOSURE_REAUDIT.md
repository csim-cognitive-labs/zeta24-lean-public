# Tour 10CV — Réaudit des clôtures après tour harmonique, χ₃, Chebyshev et E4a

Date : 2026-08-14
Base auditée : `main@86b412cff4dbc49a1fde180ba7b2654048ed5b10`

## 0. Règle de certification appliquée

Une piste n'est `CLOSED_NEGATIVE` que si :

```text
EXACT_ROUTE_FORMALIZED = true
NEGATIVE_THEOREM_OR_COUNTERMODEL = true
SCOPE_MATCHES_ROUTE = true
GRAMMAR_FIDELITY_CERTIFIED_IF_ROUTE_IS_GRAMMATICAL = true
```

Une équivalence à RH, une mesure finie, l'échec d'une instanciation, l'absence d'un lemme ou une représentation sans gain ne ferment jamais une classe plus large que l'objet effectivement testé.

Les acquis nouveaux utilisés pour la recertification sont :

```text
DH : towerCharacter P ρ = P^(-(ρ-1/2)); |q|=1 <-> Re ρ=1/2 ; réflexion q -> 1/conj(q)
DL/DM : sigma = chi_3 sur les premiers canoniques ; sélection de parité des étages
DO : chi_3 primitif ; équation fonctionnelle complétée s -> 1-s
DP/E2 : degré résiduel f, norme idéale N(p)=p^f, tour réunifiée ; d=Reρ-1/2 reste libre
DF : transport grammatical multiplicatif de module exactement 1 ; Chebyshev soudé à la grammaire
E4a/DP : localisation du pôle de -logDeriv est un fait générique de méromorphie, avec témoin hors ligne
```

## 1. Clôtures recertifiées — elles restent fermées dans leur portée exacte

| ID | Piste / classe exacte | Verdict 2026-08-14 | Motif de recertification |
|---|---|---|---|
| C01 | appariement direct `p_k <-> gamma_k` par rang | `CLOSED_EXACT_SCOPE` | la tour correcte utilise `m log p` et le caractère `q^m`, jamais un appariement de rang ; aucun acquis nouveau ne répare l'identification par rang |
| C02 | transition première locale seule -> signe/quadrant/occupation verticale | `CLOSED_EXACT_SCOPE` | le signe local `sigma=chi_3(p)` choisit un support d'étages mais DP laisse le rayon `d` libre ; une transition locale ne fixe pas `Re ρ` |
| C03 | canal zêta seul distingue les quatre transitions | `CLOSED_EXACT_SCOPE` | no-go algébrique inchangé : la composante commune est identique ; le différentiel `chi_3/L` est indispensable |
| C04 | méta-grammaire transformée seule exclut un mode hors ligne | `CLOSED_EXACT_SCOPE` | DN/DP renforcent la cause : après normalisation par la norme idéale, la fibre radiale reste libre |
| C05 | densité + parité + paquets déterminent le lift de ligne | `CLOSED_EXACT_SCOPE` | contre-modèle combinatoire exact inchangé ; les nouveaux objets globaux ne font pas partie de cette classe d'entrées |
| C06 | conservation `T` implique platitude spectrale continue | `CLOSED_EXACT_SCOPE` | l'inférence est fausse dans sa signature exacte ; aucun nouvel acquis ne modifie cette implication |
| C07 | signe/PSD fixe du déterminant de transition | `CLOSED_EXACT_SCOPE` | la candidate déterminantielle exacte reste réfutée ; ceci ne ferme PAS la positivité/PSD générale |
| C08 | monotonie universelle `Q/C` | `CLOSED_EXACT_SCOPE` | candidate universelle déjà réfutée ; `Q` reste disponible comme canal dérivé dans des objets plus riches |
| C09 | alternance + bords + `D_in/D_out` déterminent `Q` | `CLOSED_EXACT_SCOPE` | contre-modèle exact inchangé |
| C10 | quatre transitions de phase seules caractérisent les zéros | `CLOSED_EXACT_SCOPE` | la structure est générique ; la primitivité/équation fonctionnelle et le rayon ne sont pas contenus dans ces quatre labels seuls |
| C11 | objets reconstruits uniquement via `zerosPrimeCount/Position/Gap` détectent un zéro hors ligne | `CLOSED_EXACT_SCOPE` | le transport est fonctionnellement égal à l'histoire première ; l'identité de membre est effacée avant la grammaire |
| C12 | `CompleteGrammarBlockOf(count,pos,gap)` seul distingue une configuration hors ligne | `CLOSED_EXACT_SCOPE` | aveuglement exact de cet objet précis ; ne vaut PAS pour toute notion possible de grammaire fidèle |
| C13 | canonicalité / `M^Z=M` seule contraint `Re ρ` | `CLOSED_EXACT_SCOPE` | root cause R3 = transport/congrArg ; DH confirme que l'information de `Re ρ` vit dans le facteur radial/croissance, pas dans la canonicalité seule |
| C14 | jets de bord finis génériques déterminent le nombre de zéros intérieurs | `CLOSED_EXACT_SCOPE` | no-go générique exact ; une identité zêta-spécifique non locale reste hors de cette classe |
| C15 | majoration pointwise élémentaire de `|D|` / Chebyshev élémentaire donne le gain B4 requis | `CLOSED_EXACT_SCOPE` | ces bornes restent d'ordre `O(x)` et donnent le taux 1 ; les nouveaux canaux globaux ne transforment pas cette majoration pointwise en gain |
| C16 | cancellation entre termes exacts `primeGapExactMellinTerm` non négatifs | `CLOSED_EXACT_SCOPE` | non-négativité exacte ; la fermeture concerne cette cancellation précise, pas la route énergie/Mellin entière |
| C17 | factorisation Gram réduite congruente à `diag(w)` produit à elle seule un gain quantitatif | `CLOSED_EXACT_SCOPE` | changement de variables inversible / PSD par construction ; aucun gain ne peut venir de cette factorisation seule |
| C18 | chaîne locale Adjacent-block/Young avec multiplicateur `1+1/eta` contracte | `CLOSED_EXACT_SCOPE` | multiplicateur strictement >1 dans cette chaîne exacte ; n'interdit pas un autre opérateur global |
| C19 | potentiel/circulation déterminé par le profil d'état quantifié testé au Round 21 | `CLOSED_EXACT_SCOPE` | témoins exacts dans cette classe de profils ; la portée historique excluait déjà une obstruction granulaire universelle |
| C20 | règles locales simples par `Z'` testées | `CANDIDATE_REJECTED_ONLY` | le holdout réfute les règles testées, pas toute identité Hardy-Z locale/non locale |
| C21 | hypothèse `gamma -> gamma/m` comme auto-similarité des hauteurs de zéros | `CANDIDATE_REJECTED_ONLY` | test statistique négatif et identité de pairing neutre ; la tour correcte `q^m` reste acquise et active |

## 2. Clôtures nouvelles ou désormais beaucoup plus fortes

| ID | Piste / cause | Verdict | Théorème/contrôle décisif |
|---|---|---|---|
| N01 | localisation exacte d'un pôle simple de `-logDeriv` force la ligne critique | `CLOSED_NEGATIVE_CLASS` | E4a généralise à toute fonction analytique avec zéro fini et construit un témoin entier en `3/4+i` |
| N02 | localisation du pôle dans `m=1` / un secteur suffit terminalement | `CLOSED_AS_TERMINAL_CAUSE` | même si la localisation analytique complète était obtenue, E4a montre que le fait local « pôle simple au zéro » est aveugle à sa partie réelle |
| N03 | sélection scindé/inerte des étages force `d=0` | `CLOSED_NEGATIVE_INFERENCE` | DP : en coordonnée `N(p)=p^f`, les grilles redeviennent une même tour et `d` reste une déformation radiale libre |
| N04 | produit eulérien + bon comptage suffisent à imposer RH | `CLOSED_NEGATIVE_EXTERNAL_CLASS` | contrôle Beurling DMV ; portée limitée explicitement à ces ingrédients |
| N05 | compatibilité grammaticale/spectrale de module 1 peut être supposée comme pont | `FORBIDDEN_TARGET_STRENGTH` | cette compatibilité est déjà équivalente à la ligne critique ; détecteur, jamais prémisse |

## 3. Clôtures historiques qui doivent être rouvertes ou rétrécies

| ID | Ancienne lecture | Nouveau statut | Raison |
|---|---|---|---|
| R01 | « PSD est réfuté » | `REOPEN_GENERAL_PSD` | seul le déterminant à signe/PSD fixe et certaines représentations Gram sans gain sont réfutés ; `RIG-096` dit explicitement « PSD terminal non acquis » |
| R02 | « radial-beta ne doit plus être revisité » | `REOPEN_AS_COMPONENT` | DH fournit désormais un caractère radial exact `|q|=P^{-d}` soudé au canal premier ; radial seul ne contraint pas `d`, mais radial + structure globale n'est pas réfuté |
| R03 | « énergie/Mellin/B4 est une route fermée » | `OPEN_AUXILIARY_OR_COUPLING_ROUTE` | 10AA-RC a déjà retiré `ENERGY_ROUTE_IMPOSSIBLE`; les équivalences de norme ferment les réductions de représentation, pas la possibilité de prouver la borne avec `chi_3`, tour ou équation fonctionnelle |
| R04 | « structural phase complete => aucune nouvelle recomposition/structure » | `SCOPE_RESTRICTED` | valable pour les reparamétrisations du même objet B4/marked-state ; ne s'applique pas à un nouvel observable global `chi_3 × towerCharacter` ou à une contrainte issue de l'équation fonctionnelle |
| R05 | « toute grammaire identique est réfutée comme route » | `SCOPE_RESTRICTED` | seule la réalisation reconstruite/law-free testée est aveugle ; les correctifs AN/AZ ont déjà montré que la rigidité intrinsèque n'avait pas été placée dans l'objet testé |
| R06 | « Nyman-Beurling/Baez-Duarte fermé parce que RH-équivalent » | `TARGET_STRENGTH_NOT_CLOSED_NEGATIVE` | le protocole actuel interdit de transformer `P <-> RH` en clôture négative ; aucune indépendance/contre-classe n'a été certifiée pour toute preuve future de `P` |
| R07 | « Jensen/Turan fermé parce que all-degree = RH » | `TARGET_STRENGTH_NOT_CLOSED_NEGATIVE` | les certificats finis insuffisants restent classés ; l'équivalence globale ne ferme pas une preuve de l'énoncé à partir d'une structure nouvelle |
| R08 | « Li/Weil/positivité générale fermée » | `REOPEN_GENERAL_POSITIVITY` | les familles testées/circulaires restent classées, mais aucune classe exacte n'interdit une positivité globale utilisant la tour, `chi_3` primitif et l'équation fonctionnelle |
| R09 | « Q fermé donc inutilisable » | `DERIVED_NONTERMINAL_AVAILABLE` | `Q` est fermé seulement comme verrou indépendant ; il reste un observable dérivé admissible dans E3/E5 ou un couplage global |
| R10 | « autocorrélation adjacente = direction terminée » | `SCOPE_CORRECTED` | la somme additive adjacente reste non contrôlée ; le cocycle multiplicatif adjacent télescope exactement et est précisément compatible avec la tour |
| R11 | « aucune troisième route » | `WITHDRAW_BROAD_PROHIBITION` | il n'existe qu'un verrou terminal `LOCK-H`, mais plusieurs mécanismes de preuve peuvent l'attaquer ; une taxonomie de verrous n'est pas une interdiction de mécanismes |
| R12 | « seulement Hardy-Z boundary identity admissible » | `PRIORITY_NOT_EXCLUSIVITY` | E1 montre une structure globale primitivité/équation fonctionnelle ; E5 doit tester si elle produit un second pont indépendant sensible à `d` |
| R13 | « pôle/sector localisation est la piste principale » | `DEMOTED_TO_TRANSPORT_LEMMA` | E4a retire toute force terminale à la localisation locale ; elle reste utile comme transport de singularité |
| R14 | « support en m = premier couplage grammar/rayon donc fermeture possible » | `COUPLING_DETECTOR_ONLY` | DP normalise par la norme idéale et prouve que le couplage de grille ne fixe pas le rayon |

## 4. Énoncés de force cible qui ne doivent plus être appelés « fermetures »

Les objets suivants sont des détecteurs/équivalences ou des prémisses de force cible :

```text
|towerCharacter P rho| = 1 <-> Re rho = 1/2
GrammarSpectralTransportCompatibility <-> ligne critique
PrimeForcedTwoScaleRatioRecurrence <-> RH
Subexponential thetaMellin/scale-four energy -> RH et formulations lossless associées
ZeroGapRigidity <-> ligne critique globale
W=0 <-> RH
N'(1/2,T)=0 sur toutes fenêtres <-> ligne critique
```

Ils peuvent être des cibles à prouver depuis une cause indépendante. Leur équivalence n'est jamais une preuve qu'une telle dérivation est impossible.

## 5. Conséquence stratégique post-audit

Le verrou terminal reste unique :

```text
LOCK-H = OPEN
```

Mais la phrase « une seule route » est retirée. Les familles de mécanismes admissibles sont désormais :

```text
A. contrainte globale de primitivité / équation fonctionnelle réellement sensible à d ;
B. observable radial non aveugle construit sur towerCharacter puis contraint indépendamment ;
C. énergie/Mellin/B4 si un nouvel ingrédient global démontre la borne au lieu de la supposer ;
D. positivité/PSD globale hors des candidates exactes déjà réfutées ;
E. identité Hardy-Z/Turing/argument-principle non locale ;
F. second pont indépendant côté zéros identifié par E5 ;
G. combinaisons utilisant Q/cross/cobord comme canaux dérivés, jamais comme verrous autonomes.
```

La condition terminale commune à toutes est la même : produire un théorème indépendant qui réduit réellement l'ensemble des valeurs possibles de `d = Re rho - 1/2`, et non un détecteur qui encode seulement `d`.

## 6. Décision sur E3/E5

Les cinq prédictions pré-enregistrées E3 restent figées :

```text
P-E3-1 .. P-E3-5 : INCHANGÉES
```

Trois colonnes descriptives sont ajoutées à la sortie sans modifier les critères :

```text
DEPENDS_ON_D
DEPENDS_ON_PRIMITIVITY_FE
INDEPENDENT_ZERO_CONTENT
```

E3 a pour fonction de comprimer causalement les rigidités, pas de décider RH.

E5 est prioritaire immédiatement après E3 : chercher une manifestation côté zéros qui n'est pas obtenue par transport depuis l'histoire première et qui dépend réellement de `d`. Toute candidate E5 doit être soumise à un contrôle de déformation radiale et à un contrôle anti-circularité avant formalisation terminale.

## 7. Statut de recertification

```text
CLOSED_EXACT_SCOPE_PRESERVED         = true
BROAD_HISTORICAL_CLOSURES_REOPENED   = true
GENERAL_PSD_ROUTE_CLOSED             = false
GENERAL_RADIAL_ROUTE_CLOSED          = false
ENERGY_MELLIN_B4_ROUTE_CLOSED        = false
GENERAL_GRAMMAR_ROUTE_CLOSED         = false
NYMAN_BAEZ_DUARTE_NEGATIVELY_CLOSED  = false
JENSEN_TURAN_NEGATIVELY_CLOSED       = false
GENERAL_POSITIVITY_NEGATIVELY_CLOSED = false
POLE_LOCALIZATION_TERMINAL_CAUSE      = false
E2_SUPPORT_FORCES_D_ZERO              = false
E3_PREDICTIONS_CHANGED                = false
LOCK_H                                = OPEN
RIEMANN_HYPOTHESIS_PROVED             = false
```
