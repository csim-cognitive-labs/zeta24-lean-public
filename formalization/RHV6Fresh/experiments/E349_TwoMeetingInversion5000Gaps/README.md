# E349 — Inversion exacte à deux rencontres depuis 5000 écarts premiers consécutifs (2026-10-20)

Déploiement du plan de l'auteur (« de l'identification de β à sa détermination exacte et à une preuve universelle de son
alignement » ; précision de l'auteur : l'horizon est 5000 ÉCARTS PREMIERS, pas 5000 zéros). Premiers seuls ; aucun zéro
fabriqué ; aucune normalisation radiale ; aucun Lean modifié ; but `:854` inchangé.

## Fichiers
- `e349_producer.py` : producteur, premiers seuls (contrôle statique : aucune référence aux zéros publiés). Canal lissé
  compilé en Lean `R(x) = Σ_{n<x} Λ(n)(1 − n/x) − x/2 + log 2π − ζ'(−1)/ζ(−1)/x − triviaux`, exact pour tout `x` ; échantillons =
  extrémités des 5000 premiers écarts consécutifs (premiers 2 … 48 619, `u ≤ 10,79`) ; modèle d'un signal `−2 Re(x^ρ/(ρ(ρ+1)))`,
  `(T, β)` libres, AUCUNE amplitude libre ; poids des résidus `sqrt(Δu)·log p/√p` ; balayage de `T` au pas 0,005 (non
  sous-échantillonné) × grille de `β`, raffinement local libre, deux tours de raffinement coordonnée par coordonnée (règles E343) ;
  inversion exacte à deux rencontres : contribution imposée `ĉ_n = R − Σ_{j≠n} ĉ_j` aux contacts propres
  `u_k = (arg ρ(ρ+1) + kπ)/T`, `β̂_k = T·log(|ĉ_n(u_{k+1})|/|ĉ_n(u_k)|)/π` ; horizons 128, 500, 1000, 2000, 5000 ; monde témoin
  `ζ(s−δ)ζ(s+δ)`, `δ = 0,1`.
- `e349_validator.py` : validation a posteriori (zéros publiés lus ICI seulement), lignes de base de `K` demi-tours, figure.
- Passages : `run1_K12_degenerescence_log.txt` / `run1_K12_results.json` (12 modes sans critère d'arrêt) ;
  `run2_K12_stop_log.txt` / `run2_K12_results.json` = `e349_results.json`, `e349_producer_log.md` (PRINCIPAL : critère
  d'arrêt sur la réduction du coût, journalisée) ; `run3_K5_results.json`, `run3_K5_validation.md` (contrôle à cinq modes) ;
  `e349_validation.md` ; `figures/e349_A_margins.png`.

## Résultats (premiers seuls, 5000 écarts)
1. **Identification.** Cinq fréquences retrouvées depuis les seuls premiers : 14,134 ; 21,021 ; 25,039 ; 30,423 ; 32,932
   (à 0,001–0,03 des hauteurs publiées, lues seulement à la validation) ; `β̂` de l'ajustement sur l'horizon :
   0,501 ; 0,505 ; 0,520 ; 0,505 ; 0,498 (passage à cinq modes : 0,502 ; 0,505 ; 0,507 ; 0,507 ; 0,499). Marge de
   l'ajustement sur l'horizon : 0,001 à 0,02. Pour le premier mode, cette marge décroît avec l'horizon
   (0,037 à 128 écarts → 0,001 à 5000). Une sixième fréquence (37,57) est trouvée au rang 8 ; au-delà de cinq modes
   l'extraction est DÉGÉNÉRÉE : modes parasites agglutinés autour de 25 à `β̂` 0,27–0,42, chacun réduisant le coût de 3,5–4 %,
   autant que le cinquième vrai mode (4,8 %) : aucun critère lu sur le coût ne les sépare (limite de la méthode sur ce canal
   et ces poids ; les 5000 écarts du canal lissé portent cinq fréquences nettes).
2. **Marge sur UN demi-tour : elle n'est PAS infime.** Inversion exacte à deux rencontres consécutives, modes identifiés :
   marge médiane `|β̂_k − 1/2|` = 0,74 ; 4,7 ; 4,4 ; 7,0 ; 10,8 (q90 : 2,3 à 29). Cause mesurée : la différence de l'avenir
   (signaux non extraits + queue) sur un demi-tour vaut 25 % ; 32 % ; 46 % ; 82 % ; 110 % du signal propre, alors que
   l'enveloppe propre ne varie que de `e^{π/(2T)} − 1` = 12 % ; 8 % ; 6 % ; 5 % ; 5 % par demi-tour ; le facteur `T/π` de
   l'inversion amplifie tout. Sur le premier mode, la suite des `β̂_k` de zêta et celle du témoin (β = 0,62) sont presque
   superposées (figure A, gauche) : la fluctuation par demi-tour est portée par les AUTRES fréquences, communes aux deux mondes ;
   elle ne contient aucune information radiale.
3. **La position radiale n'est lue que sur de longues lignes de base.** Deux rencontres séparées de `K` demi-tours (moyenne
   télescopée) : premier mode 0,74 (K = 1) → 0,58 → 0,21 → 0,11 → 0,05 (K = 20) ; deuxième mode 4,7 → 0,07 (K = 40) ;
   la marge tombe comme `1/K`. Autrement dit : l'information sur `β` est exactement celle d'une comparaison d'enveloppe sur
   l'horizon entier, c'est-à-dire d'une borne du complément sur tout l'horizon, pas d'une propriété locale.
4. **Témoin.** Membres hauts identifiés à `β̂` ≈ 0,619 (biais de 0,02 par le partenaire bas non résolu) ; partenaires bas
   trouvés étalés (14,18 ; 13,79 ; 14,28 à `β̂` ≈ 0,33–0,37) ; dérive médiane du rapport par demi-tour 0,083 contre 0,043 pour
   zêta (pas discriminant à ce niveau de bruit).

## Verdict sur le plan
- Étapes 1–3 exécutées (sens premiers → signal → `(T, β)` → contacts ; inversion exacte à deux rencontres ; isolement du seul
  terme inconnu, l'avenir sur un demi-tour).
- Étape 4 NÉGATIVE : il n'y a aucune marge sur un demi-tour ; la différence de l'avenir sur un demi-tour est du même ordre que
  le signal propre et identique dans le témoin. L'espoir « 5000 écarts rendent la marge infime » est vrai pour la valeur
  moyennée sur l'horizon (0,001–0,02) et faux pour toute lecture locale.
- Étape 5 non atteignable par cette voie : une propriété locale (un demi-tour, un écart) ne peut pas porter l'alignement ;
  ce qui porte `β` est la borne de l'avenir sur l'horizon entier, dont la forme démontrée est d'exposant 1 et dont la forme
  nécessaire (exposant 1/2 sur tous les suivants) est, compilée, équivalente au but. Identification ≠ exclusion : exacte et
  universelle par l'unicité, l'inversion rend la valeur réelle de `β`, elle ne la force pas.
- Étape 7 : résultat dit tel quel ; aucun changement Lean ; l'erreur `:854` reste.
