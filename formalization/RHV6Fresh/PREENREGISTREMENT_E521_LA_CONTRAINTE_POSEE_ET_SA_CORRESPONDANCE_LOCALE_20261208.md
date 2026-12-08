# Pré-enregistrement E521 : la contrainte posée comme théorème, et sa correspondance locale au premier partagé (2026-12-08)

Écrit avant toute compilation. L'hypothèse de Riemann n'est pas démontrée par nous : la preuve est celle de
Levent Alpöge, avec Claude (paquet externe `GRH`, `lsernau/grh-lean` rév. `72fead10`, Apache 2.0), déjà compilée dans
`formalization/RHClosure` par importation (aucun axiome ajouté, aucun `sorry`).

## Ordre de l'auteur (2026-12-08)

La méthode d'E509–E520 (refaire nous-mêmes la limite) est arrêtée. Nouvelle méthode :
1. poser comme **théorème prouvé** (non comme hypothèse) la limite compilée et prouvée par Alpöge ; ne refaire aucun calcul ;
2. résoudre tous nos énoncés ouverts et nos cibles pré-enregistrées par le local, en utilisant **uniquement** cette contrainte,
   sans hypothèse ni `sorry` ;
3. trouver la correspondance locale et démontrer la contrainte par le local et le premier partagé ;
4. le rapatriement des calculs externes (copie) est remis à plus tard et reste hors de cette vague.

## Ce qui est posé (aucun calcul refait)

Importés tels quels, comme théorèmes :
* `riemannHypothesis` (externe), `Bridge/StepA.lean` `zeta_zeros_in_strip_on_line` ;
* `Bridge/StepD.lean` `classCeiling` : pour `d` de la classe, `∀ᶠ x, primeError d (18480 q) x ≤ x^(8ε + 1/2 − 1)` ;
* `Bridge/StepE.lean` `classCeiling_at_meetings` (le même aux rencontres `M_n`) ;
* `own_ceiling` (plafond de notre somme lissée `smoothedRemainder`, exposant `1/2 + ε`) ;
* `Bridge/StepB.lean`/`StepD.lean`/`StepE.lean` : aucun porteur OFF.
Déjà fait avant E521 : 86 corollaires déchargés de l'argument `RiemannHypothesis` (`Bridge/StepC.lean`).

## Mise en garde écrite avant exécution (vacuité)

Une fois la contrainte posée, `OffCarrier → False` est un théorème. Tout énoncé de la forme « pour tout porteur OFF `K`, … »
devient vrai sans contenu. Un tel énoncé ne sera **pas** compté comme correspondance locale. Sont comptés seulement :
(i) les énoncés sur des objets qui existent (zéros réels, Tours de ces zéros, rencontres `M_n`, sommes sur les premiers) ;
(ii) les équivalences à deux sens entre la contrainte globale et un énoncé local au premier partagé ;
(iii) les énoncés paramétriques en `(β, T)` sans supposer que `β + iT` est un zéro.
Chaque énoncé livré porte sa catégorie : (i), (ii), (iii) ou « vide de contenu (porteur) ».

## Lots (un module isolé par lot, `Bridge/StepBV<k>.lean`, aucun fichier existant modifié)

* **BV1, la contrainte posée et les conditionnels restants.** Un point d'entrée unique qui nomme les théorèmes posés.
  Relevé des énoncés de `ClosureFromExternalRH`/`StepC` qui gardent d'autres hypothèses après décharge ; pour chacun :
  démontré depuis la contrainte seule, ou classé (faux / non conséquence / dépend d'un objet autre), avec la raison.
* **BV2 et BV3, les 116 propositions nommées de `RHV6Fresh/Terminal`** (BV2 : fichiers de A à G ; BV3 : de H à Z).
  Pour chaque `def … : Prop` : déjà théorème ? sinon démonstration depuis la contrainte seule, ou classement motivé.
* **BV4, correspondance locale, famille des Tours (somme `ψ`).** Cible : une équivalence compilée
  « plafond de `smoothedRemainder` à tout exposant `> 1/2` ⟺ propriété locale exacte au premier partagé pour chaque zéro »
  (candidats : rapport de cassure de la paire `p^(1−2β) = 1`, même mot / même poids de la Tour et de son miroir,
  amplitude `w·p^(1/2)` au premier partagé), puis la propriété locale comme théorème pour tout zéro réel et tout rang.
* **BV5, correspondance locale, famille de la somme du plafond (`primeError`).** Cibles :
  plafond à tout exposant `β ∈ (1/2, 1)` pour tout `d` de la classe (catégorie (i)) ; équivalence
  « plafond partout ⟺ plafond aux seules rencontres `M_n` » (à partir de `StepO`, avec l'écart entre rencontres
  contrôlé par un théorème, pas par une hypothèse) ; obligation d'écart de corde au raccord (`StepQ`) ;
  statut de `CeilingAtExponent`, `JunctionPairDominates`, des branches d'AQ5 et du lemme manquant d'E500 sous la contrainte.

## Critères

Succès d'un lot : module compilé (`EXIT=0`), sans `sorry`/`admit`/axiome/`native_decide`, axiomes standards, tableau complet
(aucune proposition du lot sans verdict). Un énoncé non obtenu est livré avec son type exact et l'erreur exacte.
Succès de la vague : au moins une équivalence de catégorie (ii) compilée dans chaque famille (BV4, BV5).
Ce que la vague ne prétend pas : une démonstration locale indépendante de la contrainte. Elle établit ce que la contrainte
impose au premier partagé et ce que le premier partagé suffit à rendre ; la preuve locale autonome vient après.
