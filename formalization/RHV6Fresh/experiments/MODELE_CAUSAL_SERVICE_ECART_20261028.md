# Modèle de causalités : comment un écart premier est servi (2026-10-28)

> **RETRAIT (2026-10-28, auteur) :** toute conclusion de ce document reliant les écarts à la hauteur, ou lisant la hauteur comme cause, est retirée. Seuls trois paramètres sont étudiés : amplitude, fréquence, calage (points de rencontre). La hauteur n'est qu'une conséquence de la fréquence attendue. Voir `MODELE_CAUSAL_TROIS_PARAMETRES_20261028.md`, E387 et le maître sémantique §15.


Statut : analyse + modèle, écrits à la demande de l'auteur (« prononce-toi »). Aucun fichier Lean modifié. Légende des arêtes :
**[C]** compilé et inconditionnel ; **[C-cond]** compilé sous une condition nommée ; **[X]** expérimental (E386, E321, E343…) ;
**[H]** hypothèse de l'auteur non compilée ; **[⟺RH]** face de la clé, interdite comme entrée.

## A. Le modèle (sans formule)
1. **Donnée exacte** : chaque écart entre deux premiers consécutifs a une valeur connue, sa « demande ». [C] (`gapDemand_eq_sum`)
2. **Règle de reconstitution** : la demande de chaque écart est la somme, sur TOUS les zéros, de leurs parts ; chaque zéro
   participe à tous les écarts jusqu'à l'infini. Règle locale (un zéro, un écart) et globale (tous, partout). [C]
   (`prime_gap_joint_synchronization`, `memberJoint_gap_step`, `imposed_joint_gap`, `row_identity`)
3. **Une part se transporte d'un premier au suivant de deux façons seulement** : elle tourne d'un angle égal à sa fréquence fois la
   longueur logarithmique de l'écart (service par la fréquence) et elle est multipliée par sa position radiale élevée à cette
   longueur (service radial). Son calage reste celui du premier de départ. [C] (`memberJoint_gap_step`)
4. **Conséquences exactes** : la somme est linéaire ; une troncature finie laisse exactement la queue ; la demande exacte n'est
   jamais portée par un nombre fini de zéros (les sommes finies sont continues) ; un zéro est identifié par ses parts sur les
   écarts discrets au-delà de tout rang (il identifie, il ne contraint pas la position radiale). [C]
5. **Le déplacement d'un point de rencontre** d'un arrivant (départ sur la ligne) = part de fréquence + part radiale. [C]
   (`meeting_displacement_split`) La part de fréquence rentre les rencontres vers l'intérieur et resserre le pas ; la part radiale
   translate toute la grille d'un bloc. [C-cond : la part de fréquence est strictement négative SEULEMENT si la hauteur monte]
6. **Retrait de l'historique** : après retrait des membres déjà là, il ne reste que des membres de hauteur au moins égale à celle du
   dernier retiré (monotonie canonique, compilée au sens large). Le candidat à l'arrivée est la composante de plus basse fréquence
   du reste. [C large] [X : E386 retrouve cette fréquence à 0,02 près pour k ≤ 8]
7. **Strictement plus haute ?** Elle ne l'est pas si et seulement si l'arrivant est le jumeau de hauteur du précédent, c'est-à-dire
   la paire (β, 1−β). La demande du 28 octobre dit exactement : pas de jumeau de hauteur. [⟺RH] (`expectedFrequencyRises_iff_riemannHypothesis`)
8. **Ce que coûte un jumeau de hauteur** : il n'ajoute aucune fréquence nouvelle ; tout son effet est radial. Son effet relatif
   croît comme la puissance (β−½) du budget logarithmique cumulé de la fenêtre, budget qui tend vers l'infini avec la fenêtre.
   [C] (`window_drift_telescopes`, `mirror_pair_density`, `mirror_exceeds_domination_at_prime`)
9. **Qui arrête cette croissance ?** Uniquement une borne a priori sur la taille du reste arithmétique exact : toute borne de
   croissance d'exposant θ borne la position radiale de tout zéro par θ. [C] (`smoothedRemainder_growth_bounds_zero`) Avec la seule
   borne démontrée inconditionnellement (exposant 1), la position radiale n'est bornée que par 1. L'exposant ½ est RH. [⟺RH]

## B. Mon prononcé sur l'analyse collée par l'auteur
Ce qui est juste et compilé :
- le facteur d'amplitude multiplicatif par saut et la rotation d'angle fréquence × longueur logarithmique (nœud 3) ;
- un zéro hors ligne ne vient jamais seul : la symétrie fonctionnelle donne le miroir à la même hauteur, partie réelle 1−β ;
- les deux membres de la paire ont même fréquence et des calages différents (nœud 5, nœud 8) ;
- `gapDemand_eq_sum` et `imposed_joint_gap` existent comme décrit.
Ce qui n'est PAS démontré par ce texte, et pourquoi :
1. **« La suite des premiers impose une densité moyenne lissée de type O(√x). »** C'est l'énoncé à démontrer : la borne en racine
   carrée du reste arithmétique est équivalente à RH (nœud 9). Le texte l'utilise comme donnée. Circulaire.
2. **« Un zéro hors ligne réintroduit un reste non nul dans `localSynchronization`. »** `localSynchronization` est une identité
   vraie pour l'ensemble des vrais zéros, quelle que soit leur position. Si un zéro hors ligne existait, il serait dans la somme
   et l'identité resterait vraie. Il n'y a pas d'erreur injectée. Le raisonnement ne marche que dans un monde contrefactuel où
   l'on insère le zéro sans changer les autres, ce qui ne dit rien du monde réel. Le dépôt contient le contre-modèle de ce type
   (monde témoin) et la note « le reste de la somme est fixé par les vrais zéros, il n'« absorbe » jamais ».
3. **Le tableau traite séparément β > ½ et β < ½.** Par la symétrie fonctionnelle, un zéro à gauche entraîne son miroir à droite :
   il n'y a qu'un cas, la surtension du miroir, et son exclusion est exactement le point 1.
4. **« Interférence destructive naturelle qui maintenait l'équilibre sur la ligne critique »** : aucun énoncé du dépôt ne dit cela.
   Le facteur compilé d'une paire miroir est hyperbolique (nœud 8), il n'est pas une compensation.
5. **« Cette analyse inverse démontre que seule la valeur β = ½ ... »** : non. Dans la fenêtre finie testée, E386 retrouve
   la hauteur au centième mais ne résout β qu'à 0,03 à 0,05 près pour une dérive faible (§3 du README E386).
Verdict : l'analyse est une bonne description des deux canaux et de leur coût ; elle ne démontre pas la ligne critique, parce que
son pas décisif suppose la borne en racine carrée. C'est exactement la frontière que le dépôt a nommée à de nombreuses reprises.

## C. Ce que le modèle dit à faire (causalement, dans l'ordre)
1. L'obligation de départ (nœuds 1–2) est acquise : c'est la prémisse, pas le but.
2. Le but est de produire, à partir de l'arithmétique exacte des écarts et non d'une borne globale supposée, la limite de ce que
   le service radial d'un jumeau de hauteur peut absorber. Il n'y a que deux sources possibles : une borne a priori sur le reste
   (⟺ RH) ou une obstruction arithmétique locale qui dépend des poids exacts log p (la forme de saut de pente aux premiers,
   non tenue par aucune somme finie). La seconde est la seule piste qui ne soit pas une face de la clé.
3. Expérience suivante, bornée : mesurer, sur les écarts réels jusqu'à 10⁷, la part du service radial de la queue (membres
   k > K) qui est tenue par le saut de pente aux premiers (cohérence de phase aux log p) et non par une borne globale.
