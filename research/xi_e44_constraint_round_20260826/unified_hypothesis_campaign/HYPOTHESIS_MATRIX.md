# Matrice unifiée des hypothèses H1–H14 et H20–H39

Date : 2026-08-26. Les statuts portent sur les énoncés complets, pas sur leurs sous-identités
algébriques. `NUMERIC_SUPPORTED` ne signifie jamais preuve universelle.

## H1 — compteur droit nul par le contour

- STATEMENT: une identité de bord indépendante force `rightHalfMultiplicityNat T < 1`.
- SEMANTIC_MEANING: aucun vrai zéro strictement droit n'est enfermé sous `T`.
- WHY_IT_COULD_CLOSE: le compteur est naturel, monotone et équivalent au support OFF droit.
- DEPENDENCIES: `XiAGConcreteRightHalfDegree`, rectangle de CN, borne brute encore absente.
- CIRCULARITY_RISK: la nullité du contour ou du compteur est déjà la cible.
- KILL_TEST: appliquer les échelles décroissantes aux contours center-crossing positifs.
- EXPERIMENT: huit nouveaux couples strict-right/control après les cinq anciens.
- RESULT: le winding strict-right reste numérique; aucune échelle générique ne borne le contrôle.
- LEAN_ROUTE: compteur, monotonie et argument-principe compilés; aucune vanishing ajoutée.
- FINAL_STATUS: TARGET_STRENGTH.

## H2 — interlacement strict A/G

- STATEMENT: pour chaque `0<y<1/4`, les zéros en `t>0` de A et G alternent strictement.
- SEMANTIC_MEANING: A et G ne peuvent s'annuler ensemble hors centre.
- WHY_IT_COULD_CLOSE: l'interlacement global exclut directement chaque zéro OFF.
- DEPENDENCIES: régularité des familles, ordre initial, multiplicités, conservation jusqu'au bord.
- CIRCULARITY_RISK: l'interlacement global ne peut pas être supposé comme prémisse.
- KILL_TEST: perte d'alternance ou collision sur le maillage pré-enregistré jusqu'à `t=250`.
- EXPERIMENT: dix sections `x=.005..499`, distinctes des anciens scans bornés par 140.
- RESULT: enregistré dans `RESULTS.json`; aucune preuve Sturm spécifique à xi n'a été trouvée.
- LEAN_ROUTE: formaliser seulement après obtention d'un opérateur/invariant xi indépendant.
- FINAL_STATUS: NUMERIC_SUPPORTED.

## H3 — ancrage des courbes A=0 et transport du signe de G

- STATEMENT: chaque composante A=0 traverse radialement le strip, sans boucle, et G y garde son signe.
- SEMANTIC_MEANING: une composante A ne rencontre jamais une composante G.
- WHY_IT_COULD_CLOSE: cela exclut A=G=0 avec information topologique plus locale que H2.
- DEPENDENCIES: classification globale des composantes et contrôle des singularités.
- CIRCULARITY_RISK: poser `G≠0` sur toutes les composantes A est la cible.
- KILL_TEST: boucle intérieure, composante non ancrée, changement de signe ou collision.
- EXPERIMENT: suivi par sections jusqu'à 250, comparé aux 48 composantes anciennes jusqu'à 140.
- RESULT: aucun mécanisme différentiel global indépendant n'a été dérivé.
- LEAN_ROUTE: aucune prémisse de signe globale n'est ajoutée.
- FINAL_STATUS: NUMERIC_SUPPORTED.

## H4 — certificat de jet central

- STATEMENT: un jet fini de la fonction centrale h, plus une borne uniforme du reste, certifie G≠0 sur A=0.
- SEMANTIC_MEANING: la ligne centrale contrôlerait tout le demi-strip radial.
- WHY_IT_COULD_CLOSE: G non nul sur A=0 exclut chaque zéro commun OFF.
- DEPENDENCIES: identité de Taylor exacte, inégalités de dérivées et reste uniforme.
- CIRCULARITY_RISK: une borne ajustée à des zéros connus ne serait pas indépendante.
- KILL_TEST: erreur de signe sur rangs 61..120 pour N=0..4; H35 fixe aussi un seuil pour N=2.
- EXPERIMENT: huit valeurs x jusqu'à .499, nouveau holdout intégral 61..120.
- RESULT: voir `TDD_RESULTS.json`; aucune borne analytique uniforme du reste n'est acquise.
- LEAN_ROUTE: formaliser la borne seulement si elle est prouvée hors données.
- FINAL_STATUS: NUMERIC_SUPPORTED.

## H5 — transport du degré par E44

- STATEMENT: `det d(B,Gamma)/d(L,q)=m*pi*dB/dL<0` sur les cartes régulières.
- SEMANTIC_MEANING: E44 renverse l'orientation et conserve la valeur absolue du degré local.
- WHY_IT_COULD_CLOSE: permet de transporter un mécanisme d'exclusion déjà obtenu.
- DEPENDENCIES: régularité de carte et traitement séparé de q=0.
- CIRCULARITY_RISK: aucun; mais la carte ne peut pas diminuer un compteur entier.
- KILL_TEST: tentative d'utiliser l'inverse du Jacobien comme shrinker du degré brut.
- EXPERIMENT: kill-test conceptuel confirmé par invariance topologique.
- RESULT: formule corrigée avec le facteur m; route terminale autonome rejetée.
- LEAN_ROUTE: formalisation E44 complète encore optionnelle; algèbre papier exacte.
- FINAL_STATUS: PAPER_PROVED.

## H6 — foliation globale A/G

- STATEMENT: les deux familles forment une foliation alternée dont l'ordre ne permute jamais.
- SEMANTIC_MEANING: aucune collision/tangence ne peut créer un zéro commun.
- WHY_IT_COULD_CLOSE: implique H2 si les singularités et multiplicités sont traitées.
- DEPENDENCIES: compactness/exhaustion, continuation des branches, analyse des points critiques.
- CIRCULARITY_RISK: interdire toute collision globalement est proche du verrou final.
- KILL_TEST: permutation des étiquettes A/G ou singularité de branche dans le holdout.
- EXPERIMENT: ordre suivi sur les dix sections jusqu'à 250.
- RESULT: support fini seulement; aucune loi de foliation universelle.
- LEAN_ROUTE: aucune interface abstraite de foliation n'est ajoutée.
- FINAL_STATUS: NUMERIC_SUPPORTED.

## H7 — séparation verticale positive

- STATEMENT: tout gap A/G adjacent reste strictement positif; aucune monotonie n'est revendiquée.
- SEMANTIC_MEANING: les familles ne se touchent pas.
- WHY_IT_COULD_CLOSE: une borne positive uniforme exclurait un zéro commun.
- DEPENDENCIES: appariement global et contrôle en hauteur.
- CIRCULARITY_RISK: `gap>0` universel est une autre forme d'absence de collision.
- KILL_TEST: gap nul/négatif; l'ancienne monotonie est déjà réfutée.
- EXPERIMENT: gaps adjacents mesurés jusqu'à 250 et normalisés par RvM.
- RESULT: seulement fini et numérique.
- LEAN_ROUTE: aucune borne uniforme postulée.
- FINAL_STATUS: NUMERIC_SUPPORTED.

## H8 — changement de degré au neuvième point visible

- STATEMENT: le premier point intérieur change d'indice local par rapport aux huit triviaux.
- SEMANTIC_MEANING: la transition de régime serait détectée topologiquement au rang affiché 9.
- WHY_IT_COULD_CLOSE: fournirait un invariant local distinguant trivial/non trivial.
- DEPENDENCIES: windings locaux dans les coordonnées E44.
- CIRCULARITY_RISK: faible, mais le rang d'affichage n'est pas intrinsèque.
- KILL_TEST: comparer directement les neuf windings.
- EXPERIMENT: tous valent -1.
- RESULT: réfutation déjà stable; non rouvert.
- LEAN_ROUTE: aucune.
- FINAL_STATUS: REFUTED.

## H9 — factorisation directe Zext par défaut critique

- STATEMENT: une identité non circulaire factorise Zext par un défaut qui s'annule exactement au centre.
- SEMANTIC_MEANING: zerohood forcerait directement x=0.
- WHY_IT_COULD_CLOSE: le facteur restant serait démontré non nul pour un vrai zéro.
- DEPENDENCIES: identité analytique globale, pas une division construite après coup.
- CIRCULARITY_RISK: diviser par x ou par une fonction déjà nulle seulement au centre injecte la conclusion.
- KILL_TEST: évaluer Zext au centre à des hauteurs synthétiques non-zéros et hors centre.
- EXPERIMENT: Zext n'a pas de facteur radial universel; aucun résultant indépendant trouvé.
- RESULT: les factorisations naïves sont fermées; la classe large reste sans candidat précis.
- LEAN_ROUTE: aucune identité candidate à formaliser.
- FINAL_STATUS: OPEN.

## H10 — budget Anthropic

- STATEMENT: une fraction asymptotique au moins 2/3 est sur ligne, donc une paire A/G consomme deux unités OFF.
- SEMANTIC_MEANING: le nombre possible de zéros communs est quantitativement borné.
- WHY_IT_COULD_CLOSE: seulement en combinaison avec une rigidité locale/globale indépendante.
- DEPENDENCIES: entrée Lean externe auditée et transfert algébrique local.
- CIRCULARITY_RISK: conclure zéro à partir d'un budget positif est invalide.
- KILL_TEST: tightness rang/trace et paire OFF serrée versus double zéro ON.
- EXPERIMENT: ancien kill-test conservé.
- RESULT: budget utile, explicitement nonterminal.
- LEAN_ROUTE: conséquences algébriques locales compilées.
- FINAL_STATUS: LEAN_PROVED.

## H11 — échelle Riemann–von Mangoldt

- STATEMENT: RvM convertit la fraction OFF en budget absolu `O(T log T)`.
- SEMANTIC_MEANING: fixe l'échelle totale, pas la position radiale.
- WHY_IT_COULD_CLOSE: uniquement via un observable intrinsèque supplémentaire.
- DEPENDENCIES: adapter RvM déjà présent.
- CIRCULARITY_RISK: normaliser arbitrairement un terme croissant pour le faire décroître.
- KILL_TEST: budget absolu et produit naïf avec 1/log T.
- EXPERIMENT: croissance reconfirmée dans les rounds antérieurs.
- RESULT: infrastructure exacte nonterminale.
- LEAN_ROUTE: adapter conditionnel RvM et fallback brut compilés.
- FINAL_STATUS: LEAN_PROVED.

## H12 — compteur entier + reste décroissant

- STATEMENT: `(rightHalfMultiplicityNat T:Real) <= C*R(T)` avec `R(T)->0`.
- SEMANTIC_MEANING: le compteur OFF concret devient éventuellement inférieur à un.
- WHY_IT_COULD_CLOSE: quantification plus monotonie donnent zéro à toute hauteur.
- DEPENDENCIES: reste intrinsèque de bord et borne brute, tous deux indépendants des zéros intérieurs.
- CIRCULARITY_RISK: la borne brute implique déjà le résultat terminal.
- KILL_TEST: contours center-crossing et audit d'identifiabilité du label strict-right zéro.
- EXPERIMENT: huit nouveaux contours; aucun R intrinsèque retenu.
- RESULT: implication abstraite/concrète Lean prouvée, prémisse analytique toujours absente.
- LEAN_ROUTE: `XiAGConcreteRightHalfDegree`; la borne reste explicitement un argument.
- FINAL_STATUS: TARGET_STRENGTH.

## H13 — densité première dans un reste intrinsèque

- STATEMENT: la densité première apparaît après une cancellation exacte d'une vraie formule de bord.
- SEMANTIC_MEANING: un canal arithmétique pourrait fournir le R(T) de H12.
- WHY_IT_COULD_CLOSE: H13 plus une borne brute donnerait H12.
- DEPENDENCIES: identité bord/prime valide au-delà de Re>1 et contrôle du reste.
- CIRCULARITY_RISK: analyticité du prime channel aux zéros droits exclut déjà ces zéros.
- KILL_TEST: produit budget*density, restes RvM normalisés et correction prime-power.
- EXPERIMENT: aucun terme intrinsèque nouveau trouvé; le produit naïf reste réfuté.
- RESULT: la densité seule décroît mais ne contrôle aucun winding brut.
- LEAN_ROUTE: décroissance de `primeDensity` compilée; pont absent.
- FINAL_STATUS: OPEN.

## H14 — interlacement normalisé RvM

- STATEMENT: le gap A/G est une fraction positive uniforme de l'espacement RvM moyen.
- SEMANTIC_MEANING: les collisions seraient quantitativement séparées sur l'échelle naturelle.
- WHY_IT_COULD_CLOSE: une borne universelle positive implique H7 puis H2.
- DEPENDENCIES: contrôle individuel, pas seulement espacement moyen.
- CIRCULARITY_RISK: extrapoler une moyenne RvM en borne pointwise.
- KILL_TEST: seuil pré-enregistré 0.12 jusqu'à t=250.
- EXPERIMENT: dix sections radiales.
- RESULT: voir H37; aucune borne analytique uniforme.
- LEAN_ROUTE: aucune moyenne RvM n'est transformée en séparation pointwise.
- FINAL_STATUS: NUMERIC_SUPPORTED.

## H20 — collapse du premier moment

- STATEMENT: le miroir annule le moment radial impair; le quartet centré a somme nulle.
- SEMANTIC_MEANING: le barycentre oublie le signe radial.
- WHY_IT_COULD_CLOSE: ne ferme rien seul; il identifie le bon quotient.
- DEPENDENCIES: algèbre du quartet uniquement.
- CIRCULARITY_RISK: aucun.
- KILL_TEST: développement symbolique direct.
- EXPERIMENT: contrôles synthétiques concordants.
- RESULT: exact mais non discriminant.
- LEAN_ROUTE: `XiAGUnifiedExactInvariants.lean`.
- FINAL_STATUS: LEAN_PROVED.

## H21 — résidu radial de second moment

- STATEMENT: le premier invariant radial pair vaut `4*x^2`, nul ssi x=0 et positif sinon.
- SEMANTIC_MEANING: le quotient miroir conserve la distance au centre.
- WHY_IT_COULD_CLOSE: seulement si une cause indépendante force sa nullité universelle.
- DEPENDENCIES: algèbre du quartet.
- CIRCULARITY_RISK: imposer sa nullité à tout zéro est exactement target-strength.
- KILL_TEST: x=.01,.05,.1,.2,.4 et miroirs.
- EXPERIMENT: identité exacte et contrôles.
- RESULT: détecteur exact, pas mécanisme d'annulation.
- LEAN_ROUTE: équivalence zéro et positivité compilées.
- FINAL_STATUS: LEAN_PROVED.

## H22 — rigidité du facteur d'orbite Hadamard

- STATEMENT: une propriété indépendante interdit le discriminant négatif du facteur de quartet en u=z².
- SEMANTIC_MEANING: chaque quartet serait forcé sur l'axe imaginaire centré.
- WHY_IT_COULD_CLOSE: `Delta>=0` et gamma≠0 forcent x=0.
- DEPENDENCIES: propriété globale des coefficients/facteurs encore absente.
- CIRCULARITY_RISK: Laguerre–Pólya, Jensen tous degrés, Weil ou Li complets sont RH-équivalents.
- KILL_TEST: facteur entier symétrique synthétique avec quartet OFF.
- EXPERIMENT: Hadamard accepte ON et OFF; aucune rigidité sub-RH trouvée.
- RESULT: la force utile connue est RH-équivalente.
- LEAN_ROUTE: factorisation existante compilée; aucune positivité globale ajoutée.
- FINAL_STATUS: RH_HARD_EQUIVALENT.

## H23 — collapse total / énergie totale nulle

- STATEMENT: toute l'énergie centrée du quartet s'annule.
- SEMANTIC_MEANING: l'orbite entière deviendrait l'origine.
- WHY_IT_COULD_CLOSE: annulerait x et gamma.
- DEPENDENCIES: définition géométrique de l'énergie.
- CIRCULARITY_RISK: faible; l'énoncé est simplement faux.
- KILL_TEST: `4*(x²+gamma²)` avec gamma non nul.
- EXPERIMENT: positif même pour x=0.
- RESULT: réfuté sans ambiguïté.
- LEAN_ROUTE: aucune.
- FINAL_STATUS: REFUTED.

## H24 — quotient miroir identifie OFF à l'origine

- STATEMENT: identifier x et -x envoie tout OFF sur y=0.
- SEMANTIC_MEANING: la symétrie suffirait à centrer les zéros.
- WHY_IT_COULD_CLOSE: rendrait la réduction A/G inutile.
- DEPENDENCIES: quotient radial.
- CIRCULARITY_RISK: confusion entre identification du signe et annulation du module.
- KILL_TEST: x≠0 donne y=x²>0.
- EXPERIMENT: contrôles synthétiques.
- RESULT: réfuté; le quotient est précisément y=x².
- LEAN_ROUTE: invariance `(-x)^2=x^2` compilée.
- FINAL_STATUS: REFUTED.

## H25 — loi de taille miroir indépendante

- STATEMENT: une borne prime/xi en exponent 1/2 domine uniformément la paire miroir.
- SEMANTIC_MEANING: la croissance OFF d'exponent >1/2 devient impossible.
- WHY_IT_COULD_CLOSE: la croissance stricte miroir est déjà Lean prouvée.
- DEPENDENCIES: `ReflectedPairPsiSizeLaw` ou estimation équivalente de psi.
- CIRCULARITY_RISK: une borne `psi(x)-x=O(x^{1/2} log^k x)` de force suffisante est RH-hard.
- KILL_TEST: audit d'équivalence et comparaison aux théorèmes de taille disponibles.
- EXPERIMENT: ratios synthétiques confirment seulement la loi de puissance des rangées.
- RESULT: aucun majorant central indépendant disponible.
- LEAN_ROUTE: lower-growth exact compilé; upper bound absent.
- FINAL_STATUS: RH_HARD_EQUIVALENT.

## H26 — rigidité phase/amplitude après cancellation

- STATEMENT: après cancellation de phase, une monotonie d'amplitude interdit une double annulation OFF.
- SEMANTIC_MEANING: distinguer la taille radiale sans distinguer gauche/droite.
- WHY_IT_COULD_CLOSE: une borne xi indépendante pourrait contredire la croissance dominante.
- DEPENDENCIES: closed form AV et majorant terminal absent.
- CIRCULARITY_RISK: convertir la monotonie d'une rangée Perron en annulation de xi sans pont.
- KILL_TEST: points synthétiques OFF et plusieurs échelles.
- EXPERIMENT: monotonie des ratios observée/exacte, mais compatible avec les quartets OFF synthétiques.
- RESULT: sous-fait de croissance prouvé; prétention d'incompatibilité fermée.
- LEAN_ROUTE: phase cancellation et profil de norme déjà compilés.
- FINAL_STATUS: CLOSED_NEGATIVE.

## H27 — énergie miroir transportée vers A/G

- STATEMENT: un signe, une dérivée, moyenne ou borne exacte relie x² miroir à G ou au Jacobien A/G.
- SEMANTIC_MEANING: le détecteur radial alimenterait le verrou analytique local.
- WHY_IT_COULD_CLOSE: un lien non nul sur A=0 exclurait G=0.
- DEPENDENCIES: identité entre objets Perron/orbite et xi local.
- CIRCULARITY_RISK: `G=0 => residue=0` est déjà faux et interdit.
- KILL_TEST: contrôles synthétiques et comparaison des signes.
- EXPERIMENT: aucun lien exact plus faible stable n'a été identifié.
- RESULT: route directe fermée; pas de theorem candidat.
- LEAN_ROUTE: aucune implication fausse réintroduite.
- FINAL_STATUS: CLOSED_NEGATIVE.

## H28 — conservation de la dispersion par le produit global

- STATEMENT: un coefficient global de xi transporte la dispersion x² avec signe connu indépendamment.
- SEMANTIC_MEANING: les quartets OFF laisseraient une trace globale impossible.
- WHY_IT_COULD_CLOSE: un coefficient nul/de signe opposé exclurait toute dispersion.
- DEPENDENCIES: décomposition orbitale convergente et contrôle des autres quartets.
- CIRCULARITY_RISK: tous-degrés Jensen/Laguerre–Pólya revient à RH.
- KILL_TEST: coefficients de faible degré et quartets synthétiques.
- EXPERIMENT: moments faibles mélangent gamma et x; ils ne localisent pas chaque quartet.
- RESULT: aucun invariant fini terminal; classe libre encore ouverte.
- LEAN_ROUTE: le facteur de quartet exact est compilé, pas son signe global.
- FINAL_STATUS: OPEN.

## H29 — absence de compensation entre dispersions OFF

- STATEMENT: toutes les contributions de dispersion ont même signe dans un invariant global borné.
- SEMANTIC_MEANING: plusieurs OFF ne pourraient se masquer mutuellement.
- WHY_IT_COULD_CLOSE: coût positif total plus borne nulle/finie.
- DEPENDENCIES: invariant global convergent et majorant indépendant.
- CIRCULARITY_RISK: l'annulation universelle de la somme positive est target-strength.
- KILL_TEST: ensembles synthétiques de quartets et changements de pondération.
- EXPERIMENT: la somme brute de x² est positive, mais aucun observable global indépendamment nul ne l'égale.
- RESULT: noncompensation triviale sans mécanisme de borne terminale.
- LEAN_ROUTE: positivité terme à terme possible; conclusion interdite comme prémisse.
- FINAL_STATUS: TARGET_STRENGTH.

## H30 — convexité radiale de log|xi|

- STATEMENT: une convexité/concavité radiale xi spécifique interdit deux zéros symétriques OFF.
- SEMANTIC_MEANING: la forme radiale empêcherait la géométrie de quartet.
- WHY_IT_COULD_CLOSE: une convexité stricte appropriée contraint le nombre de zéros.
- DEPENDENCIES: domaine sans singularité et signe uniforme de la dérivée seconde.
- CIRCULARITY_RISK: une propriété générique de fonctions entières symétriques ne suffit pas.
- KILL_TEST: signe de la courbure sur les contrôles synthétiques et polynôme quartet générique.
- EXPERIMENT: signes enregistrés dans `RESULTS.json`.
- RESULT: la dérivée radiale seconde change de signe sur les contrôles pré-enregistrés.
- LEAN_ROUTE: aucune convexité globale postulée.
- FINAL_STATUS: REFUTED.

## H31 — courbure des courbes A=0/G=0

- STATEMENT: vitesses/courbures implicites possèdent un invariant empêchant toute collision.
- SEMANTIC_MEANING: la géométrie différentielle séparerait les deux familles.
- WHY_IT_COULD_CLOSE: une barrière globale rendrait H2 stable.
- DEPENDENCIES: dérivées secondes, non-annulation de F_t et signe global.
- CIRCULARITY_RISK: la positivité locale du Jacobien à une intersection ne l'exclut pas.
- KILL_TEST: variations de signe des courbures sur racines A/G du holdout.
- EXPERIMENT: échantillons et signes dans `differential_diagnostics`.
- RESULT: formules implicites exactes, mais aucun signe global de barrière.
- LEAN_ROUTE: vitesse et courbure génériques compilées dans le nouveau module.
- FINAL_STATUS: CLOSED_NEGATIVE.

## H32 — ratio de Wronskian radial

- STATEMENT: un Wronskien/Jacobien dérivé de A,G a un signe global incompatible avec A=G=0.
- SEMANTIC_MEANING: une orientation globale interdirait les intersections.
- WHY_IT_COULD_CLOSE: un invariant non nul au bon endroit exclurait la collision.
- DEPENDENCIES: signe sur tout le demi-strip, pas seulement au zéro.
- CIRCULARITY_RISK: J>0 à un zéro signifie intersection positive, pas absence d'intersection.
- KILL_TEST: signes du Jacobien sur la grille et phase-speed nul à un zéro commun.
- EXPERIMENT: diagnostic global dans `RESULTS.json`.
- RESULT: l'identité locale positive survit, le mécanisme d'exclusion global non.
- LEAN_ROUTE: J au zéro commun et phase-speed nul compilés algébriquement.
- FINAL_STATUS: REFUTED.

## H33 — noyau xi positif et dispersion

- STATEMENT: un noyau/form quadratique positif donne un terme OFF strictement positif alors que le total est indépendamment nul/borné.
- SEMANTIC_MEANING: la dispersion serait détectée par une positivité spécifique à xi.
- WHY_IT_COULD_CLOSE: pas de compensation dans une forme positive.
- DEPENDENCIES: représentation de noyau exacte et égalité/borne indépendante.
- CIRCULARITY_RISK: positivités complètes de Weil/Li sont RH-équivalentes.
- KILL_TEST: audit des noyaux présents et séparation des résultats complets versus tronqués.
- EXPERIMENT: aucune représentation locale disponible ne fournit la nullité requise.
- RESULT: les seules forces globales suffisantes identifiées sont RH-hard.
- LEAN_ROUTE: aucune positivité complète ajoutée.
- FINAL_STATUS: RH_HARD_EQUIVALENT.

## H34 — multiplicité + séparation

- STATEMENT: chaque OFF paie un coût uniforme positif dans une quantité globale bornée.
- SEMANTIC_MEANING: quantification et packing excluraient tous les OFF.
- WHY_IT_COULD_CLOSE: un coût minimal uniforme plus budget tendant vers zéro force zéro événement.
- DEPENDENCIES: séparation radiale/verticale uniforme en hauteur.
- CIRCULARITY_RISK: supposer une distance radiale minimale universelle.
- KILL_TEST: contrôles OFF avec x→0 et coût radial `4x²`.
- EXPERIMENT: le coût tend continûment vers zéro.
- RESULT: aucun coût minimal uniforme ne provient de la multiplicité seule.
- LEAN_ROUTE: positivité pour x≠0 compilée, sans lower bound uniforme.
- FINAL_STATUS: REFUTED.

## H35 — seuil numérique du jet N=2

- STATEMENT: sur rangs 61..120 et x≤.499, N=2 garde le signe et l'erreur relative sous 1e-3.
- SEMANTIC_MEANING: un très petit jet pourrait suffire si son reste devenait certifiable.
- WHY_IT_COULD_CLOSE: fournirait le cœur fini de H4.
- DEPENDENCIES: holdout pré-enregistré et futur théorème uniforme du reste.
- CIRCULARITY_RISK: le seuil est numérique et ne doit pas devenir prémisse universelle.
- KILL_TEST: une erreur de signe ou erreur relative ≥1e-3.
- EXPERIMENT: rangs 61..120, huit x, N=0..4.
- RESULT: 0 erreur de signe; erreur relative maximale N=2 = 4.63891e-4.
- LEAN_ROUTE: aucune promotion sans borne analytique.
- FINAL_STATUS: NUMERIC_SUPPORTED.

## H36 — signe du phase-speed entre zéros adjacents

- STATEMENT: `A*G_t-G*A_t` est positif au milieu de chaque paire adjacente testée.
- SEMANTIC_MEANING: la phase tournerait dans un seul sens entre les familles.
- WHY_IT_COULD_CLOSE: un signe global pourrait préserver l'ordre des passages par zéro.
- DEPENDENCIES: passage du milieu à tout l'intervalle et contrôle aux singularités.
- CIRCULARITY_RISK: au zéro commun le phase-speed vaut exactement zéro.
- KILL_TEST: un midpoint non positif.
- EXPERIMENT: toutes les paires adjacentes des dix sections.
- RESULT: phase-speed médian positif sur toutes les paires; minimum 1.59242e-161.
- LEAN_ROUTE: l'annulation exacte au zéro commun est compilée; aucune positivité globale.
- FINAL_STATUS: NUMERIC_SUPPORTED.

## H37 — seuil 0.12 du gap/RvM

- STATEMENT: `min gap/RvM spacing >= .12` jusqu'à 250 sur chaque section pré-enregistrée.
- SEMANTIC_MEANING: le gap ne s'effondre pas sur le nouveau domaine fini.
- WHY_IT_COULD_CLOSE: une version universelle positive impliquerait H14/H7.
- DEPENDENCIES: seuil fini et espacement moyen RvM.
- CIRCULARITY_RISK: extrapolation pointwise d'une moyenne asymptotique.
- KILL_TEST: ratio <.12 ou perte d'alternance.
- EXPERIMENT: dix sections, domaine 10..250.
- RESULT: alternance 10/10; ratio minimal observé = 0.1569666, au-dessus du seuil pré-enregistré.
- LEAN_ROUTE: aucune borne universelle extraite du seuil.
- FINAL_STATUS: NUMERIC_SUPPORTED.

## H38 — signe du moment orbital réciproque carré

- STATEMENT: la partie réelle de la somme réciproque-carrée du quartet distingue y=0 de y>0.
- SEMANTIC_MEANING: un coefficient Hadamard faible détecterait directement la dispersion.
- WHY_IT_COULD_CLOSE: un signe central connu exclurait les facteurs OFF.
- DEPENDENCIES: formule orbitale et distinction de signe.
- CIRCULARITY_RISK: faible; test algébrique synthétique direct.
- KILL_TEST: même signe pour contrôles centraux et OFF.
- EXPERIMENT: six gamma, six beta et miroirs.
- RESULT: le signe réciproque-carré est le même au centre et sur tous les contrôles OFF.
- LEAN_ROUTE: aucune après échec du discriminant.
- FINAL_STATUS: REFUTED.

## H39 — flux différentiel des arêtes gauches

- STATEMENT: après soustraction des crossings centraux comptés, l'écart des flux gauches reste borné en hauteur.
- SEMANTIC_MEANING: une cancellation spécifique au demi-strip droit pourrait exister.
- WHY_IT_COULD_CLOSE: une version analytique décroissante pourrait alimenter H12.
- DEPENDENCIES: phase déroulée, contrôle de toutes les autres arêtes et certification intervalle.
- CIRCULARITY_RISK: utiliser le winding central mesuré dans la définition du reste peut cacher le compteur.
- KILL_TEST: croissance du résidu sur les huit contours.
- EXPERIMENT: T=100..250, mêmes frontières sauf décalage central ±.0005.
- RESULT: résidu numérique dans [-0.00123465, 0.00000678202], sans certification ni loi de décroissance.
- LEAN_ROUTE: aucune identité de flux indépendante trouvée.
- FINAL_STATUS: OPEN.
