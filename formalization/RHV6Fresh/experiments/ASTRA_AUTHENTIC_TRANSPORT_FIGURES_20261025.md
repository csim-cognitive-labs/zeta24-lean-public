# Cahier graphique — transport authentique et conservation ON

Complément du plan `ASTRA_AUTHENTIC_TRANSPORT_CAUSAL_PLAN_20261025.md`. Les graphes ci-dessous sont des schémas logiques, pas des données. Luna doit produire les huit planches vectorielles décrites, avec sources reproductibles. Tracés symboliques autorisés ; aucune campagne numérique sur des premiers ou zéros. Ne pas convertir une flèche de recherche en flèche prouvée.

## Planche 1 — Quatre arêtes, événements enrichis et causalité

```mermaid
flowchart LR
  P[Premiers consécutifs authentiques] --> G[États 1 et 5 : quatre transitions]
  P --> Q[Écarts, positions, logarithmes et certificats de composité]
  G --> O[Orientation : somme égale à une différence de bords]
  O --> H[Canal orienté : preuve analytique T1 sur papier]
  G -. obligation .-> R[Relation de transport indépendante]
  Q -. obligation .-> R
  R -. préservation à démontrer .-> J[J entrant nul implique J sortant nul]
  J -. couverture requise .-> ON[Tous les zéros ON]
```

Dessiner en vis-à-vis l'automate 1↺, 5↺, 1→5, 5→1. Étiqueter chaque arête `(a,k,g,w)` et non seulement son type. Fournir la table des huit couples compatibles et la projection vers les sept couples de classes d'écarts. Un bandeau indique « automate abstrait ; réalisation arithmétique à vérifier séparément ». Les flèches pleines désignent ici des implications mathématiques exposées, pas nécessairement déjà compilées ; afficher un badge Lean distinct.

## Planche 2 — Pont arithmétique / géométrie des Tours

```mermaid
flowchart TB
  A[p et p suivant, s, a, k] --> B[r = log du rapport des premiers]
  B --> C[S = r / v]
  T[T et beta du zéro] --> V[v = pi / T]
  T --> U[u = arctan de T/beta divisé par T]
  V --> C
  U --> CT[log Cj = u + j v]
  V --> CT
  CT --> ETA[Coordonnées de cellule j et eta]
  A -. contrainte indépendante recherchée .-> PH[Origine absolue de phase]
  PH -. raccord à prouver .-> U
```

Important : les flèches T→u,v sont des calculs depuis les zéros. Elles ne doivent pas être coloriées comme une production depuis les premiers. Dessiner deux Tours et une même occurrence q, puis le raccord exact `uL−uE=vE(jE+etaE)−vL(jL+etaL)`. Montrer la branche principale, les bornes `0<eta≤1` et le successeur hors support si nécessaire.

## Planche 3 — Courbe ON et mesure de l'écart radial

Trois panneaux synchronisés par le même T symbolique :

1. Axes v>0,u>0 ; courbe exacte `u=F(v)=(v/pi)atan(2pi/v)` ; courbes paramétriques `u_beta(v)=(v/pi)atan(pi/(beta v))`, beta dans (0,1). Étiqueter « familles géométriques, pas zéros certifiés ».
2. Axes beta,J à T fixé ; `J=T[atan(T/beta)−atan(2T)]`, zéro à beta=1/2, fonction décroissante. Montrer les deux bornes de |J| du plan.
3. Axes T,D et T,J à beta fixé distinct de 1/2. À T→∞, `J→1/2−beta`, `D→0`. Justification : représentation intégrale et convergence uniforme du noyau sur le segment fixe. Cette tendance analytique ne signifie pas ON.

Afficher formule, domaine et limite, pas une régression. Ne pas tracer une symétrie impaire de J qui est fausse en général.

## Planche 4 — Miroir, ordre et détermination

```mermaid
flowchart LR
  E[Entrée ON : miroir fixe E] --> L[Sortie L admissible]
  E -. admissibilité réfléchie ouverte .-> ML[Miroir de L]
  L -. unicité seulement si les deux sorties sont admissibles .-> EQ[L égal à son miroir]
  ML -. même condition .-> EQ
```

Ajouter une coupe d'une fibre de hauteur T : `beta<1/2`, ligne1/2, `1−beta>1/2`. Miroir = flèches opposées ; ordre radial renversé. Comparer (a) ensemble invariant contenant deux points et (b) sortie unique invariante. L'absence de dédoublement ne doit pas être dessinée comme acquise.

## Planche 5 — Création d'un défaut : trois lois candidates

Présenter symboliquement :

- loi homogène `J_(n+1)=A_n J_n` : zéro reste zéro ;
- loi avec source `J_(n+1)=A_n J_n+b_n` : premier b non nul crée un défaut ;
- retour de cycle `0→d→0` : bilan nul, étape intermédiaire non nulle.

Pour la deuxième loi, afficher la solution exacte universelle

`J_N=(prod_{i=m}^{N−1} A_i)J_m + sum_{j=m}^{N−1}(prod_{i=j+1}^{N−1} A_i)b_j`.

Produits vides =1. Cette identité localise le terme à contrôler ; elle ne prouve pas que le transport authentique possède cette forme. Toute courbe illustrative porte « système abstrait ». Aucun coefficient ne doit être ajusté à des zéros.

## Planche 6 — Reconstruction fixée et modification du spectre

```mermaid
flowchart LR
  Z[Spectre admissible Z] --> S[Signal arithmétique complet S de Z]
  ZZ[Spectre modifié Z prime] --> SS[Signal S de Z prime]
  S -. égalité à vérifier .-> SS
  EQ[Injectivité dans la classe admissible] --> SAME[Égalité des signaux implique même spectre]
  SAME -. ne sélectionne pas beta à elle seule .-> OPEN[Pourquoi le spectre authentique est-il ON ?]
```

Montrer les enveloppes des modes unitaires normalisés `exp((beta−1/2)ell)` et le mode exact avec coefficient1/rho sur panneaux séparés. Axe ell=log x≥0. Les courbes ON et synthétiques illustrent la dépendance, pas des zéros observés. Pour un quartet exact conserver les coefficients1/rho ; un cosh seul ne les remplace pas.

## Planche 7 — Domaines analytiques et singularités

Plan complexe : frontières Re z=0,1/2,1. Trois bandes distinctes : H orienté holomorphe Re z>0 (preuve papier à formaliser), Q puissances holomorphe Re z>1/2 (idem), C commun série absolument convergente Re z>1 et continuation méromorphe via ζ. Retrait du pôle1 indiqué séparément. Aucun aplat « sans zéros » dans Re z>1/2 avant démonstration.

Relier chaque bande à sa cause : somme orientée bornée ; k≥2 dans les puissances ; budget du commun encore ouvert. Donner aussi la bande sans zéro déjà compilée avec largeur dépendante de T, sans la remplacer par une bande verticale fixe.

## Planche 8 — Tableau de livraison et flèches restantes

Lignes P0–P11, colonnes : formule / preuve papier / raccord authentique / Lean / axiomes / couverture / effet ON. Couleurs accessibles + texte : prouvé, conditionnel, ouvert, réfuté sous hypothèses données. Aucun score de « pourcentage RH ». Joindre un graphe montrant quelles obligations sont effectivement déchargées dans la livraison, avec liens vers fichiers et logs.

## Vérification graphique obligatoire

- Même convention de signe et même coefficient dans formule, code et légende.
- Axe physique x positif ; ell identifié comme logarithmique ; u réservé à l'origine des contacts.
- Paramètres libres déclarés, sans étiquette « zéro vrai ».
- Distinguer formule exacte, tendance prouvée, scénario abstrait, donnée historique et hypothèse.
- SVG/PDF avec sources ; pas d'image générée pour représenter une preuve ou des données.
- Aucun graphique ne constitue une certification de RH ni un gain d'exposant.
