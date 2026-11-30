# Production des contacts M9 et tentative de clôture

## Contrat applicable

Reprise initiale sur `1be1b403b5f0105d0a2e1ac480f00fea9f55b0bb` ; instructions
révisées intégrées par fast-forward jusqu'à `b67c86200ae1a250e7b2e2e2206c7d9621df8139`.
Les quatre maîtres ont été relus. Leurs nouvelles sections et l'instruction explicite
de l'utilisateur remplacent l'interdiction antérieure de produire les contacts via M9.
Les maîtres sémantique et mathématique n'ont pas été édités par cette implémentation.

La chaîne désormais implémentée est :

```text
z : TUpperNonTrivialZetaZero
  -> nZeroSourceIndex z
  -> memberMZOccurrence z = memberCanonicalAnchor z = fnPrimeAtRank (nZeroSourceIndex z)
  -> selectedAddress z = floor((T log p - arctan(T/beta))/pi)
  -> authenticStateFromZero z = selectedState z
  -> contacts, cellule, inversion T/beta, identité du membre
```

Le producteur ne reçoit que `z`. Ni premier extérieur, ni pivot expérimental, ni
adresse libre ne sont des arguments. Le rang Lean compte les prédécesseurs depuis
zéro ; il ne faut pas le confondre avec la numérotation expérimentale depuis un.
L'adresse tangentielle n'est pas ce rang. Le span est un par construction.

## Résultats Lean

`Tower/M9AuthenticContacts.lean` réutilise exactement le producteur historique
`selectedState`. Il ne crée aucune hypothèse d'authenticité. Le statut authentique
désigne ici précisément la nouvelle règle donnée par les maîtres.

Les certificats prouvent la formule du sélecteur, les deux incidences, la localisation
de l'occurrence, la largeur, les inversions, le même membre et les extrémités de cellule.
L'unicité sous les contacts sélectionnés est prouvée ; l'unicité sous la localisation
`C- ≤ p < C+` est également vérifiée dans le build.

La localisation est **[C-, C+)**. Le comptage historique utilise **(C-, C+]**.
L'égalité éventuelle `p = C-` n'est pas exclue par les résultats disponibles.
On ne conclut donc ni appartenance au bloc historique, ni singleton, ni identification
du comptage à l'extrémité avec le rang du membre à partir de cette seule localisation.

`Off/M9AuthenticMirror.lean` applique le même producteur au vrai miroir de zêta.
Sous OFF, les occurrences et les contacts inférieurs sont distincts. Le déplacement
logarithmique des deux extrémités est le même et non nul. Sa formule exacte est :

```text
log C-*(z) - log C-(z)
  = mirrorPhaseDisplacement z
    + (selectedAddress (mirror z) - selectedAddress z) * pi / T(z).
```

Les adresses sont recalculées séparément, comme demandé. La borne historique sur le
seul déplacement de phase ne borne pas cette somme. Aucune adresse commune n'est postulée.
`Off/IntrinsicContactTransport.lean` prouve aussi l'antisymétrie lorsqu'on échange les
deux états, sans indice ni arithmétique dans ses dépendances scientifiques.

Le successeur premier et la positivité du passage entre membres consécutifs sont
composés dans `authentic_occurrence_successor` et `authentic_passage_positive`.
Cela ne prouve pas une sortie géométrique de cellule, ni que deux miroirs arbitraires
sont eux-mêmes consécutifs.

## Première frontière restante : M

La frontière C antérieure est levée sous le **nouveau contrat**. La sélection origine 2
reste uniquement un contrôle historique. Le rapport `ZERO_ONLY_CONTACT_AUDIT_20260920.md`
est explicitement marqué comme antérieur au changement de contrat.

Le maître demande une collision entre progression canonique et lecture à hauteur
inchangée du même événement. La nouvelle sélection fournit deux états définis et
deux occurrences distinctes sous OFF, mais ne fournit pas l'égalité de ces occurrences.
La signature exacte de ce raccord, avec les objets actuellement disponibles, est :

```lean
∀ z : RHV3Lean.TUpperNonTrivialZetaZero,
  RHV5Fresh.memberMZOccurrence (RHV3Lean.zUpperMirrorZero z) =
    RHV5Fresh.memberMZOccurrence z
```

Cet énoncé est seulement `#check`é, pas déclaré comme axiome ni utilisé comme hypothèse
de la nouvelle construction. `Diagnostics/M9AuthenticClosure.lean` prouve
`mirrorOccurrenceEquality_iff_RH` : cet énoncé est équivalent à RH. Le poser comme
une loi acquise ferait donc disparaître artificiellement tout le problème terminal.

L'identité globale M^Z=M identifie les grammaires ; elle n'identifie pas deux positions
distinctes dans une même grammaire. SAME EVENT entre le bord droit d'un membre et le
bord gauche de son successeur est déjà prouvé ; il ne donne pas l'égalité des deux
occurrences de membres miroir. Le texte des maîtres exige ce raccord, mais les nouvelles
formules et les théorèmes historiques examinés ne contiennent pas de preuve de ce pas.

Cette constatation n'est pas une preuve d'impossibilité de RH. Elle localise le pas
non démontré dans cette tentative. Aucun `trueOffZero_impossible` ni théorème RH
inconditionnel n'a été ajouté.

## Audit A–O

Tous les chemins ci-dessous sont relatifs à `RHV5Fresh/`, sauf indication contraire.
« État fourni » désigne une entrée des lemmes génériques ; la route nouvelle l'instancie
par `authenticStateFromZero z`, sans prémisse scientifique supplémentaire.

| Flèche | Entrée → sortie | Corps / objet | Fichier | Dépendances et portée |
|---|---|---|---|---|
| A | vrai zéro → beta,T | `trueTowerCoordinates` | Tower/EffectiveContact.lean | Définitions et positivité ; sans M9 ni indice |
| B | vrai zéro → Tour | `trueTowerOf` | Tower/TowerOfTrueZero.lean | Famille calculée depuis le zéro |
| C | vrai zéro → état sélectionné | `authenticStateFromZero` | Tower/M9AuthenticContacts.lean | M9 puis floor interne ; aucun argument libre |
| D | contacts → beta,T | `authentic_recover_height`, `authentic_recover_beta` | idem | Largeur, tangente ; prouvés |
| E | contacts → même membre | `authentic_recovers_member`, `authentic_same_contacts_same_member` | idem | Inversions ; prouvés |
| F | contacts → cellule | `authenticCellFromZero`, `authentic_cell_endpoints` | idem | Projections ; prouvées |
| G | occurrence M9 → localisation | `authentic_occurrence_localized` | idem | Sens causal révisé ; [C-,C+) ; pas singleton |
| H | consécutifs → successeur, passage positif | `authentic_occurrence_successor`, `authentic_passage_positive` | Off/M9AuthenticMirror.lean | M9, ordre zéro-source ; pas sortie géométrique |
| I | OFF → vrai miroir | `trueOffMirror` | Zeta/TrueOffMirror.lean | Symétrie zêta ; seule hypothèse OFF |
| J | miroir → deux états | `authenticStateFromZero z`, `authenticStateFromZero (zUpperMirrorZero z)` | Tower/M9AuthenticContacts.lean | Même producteur appliqué deux fois |
| K | états → contacts miroir | `authentic_mirror_contacts_distinct` | Off/M9AuthenticMirror.lean | États effectivement produits ; OFF |
| L | contacts miroir → déplacement exact | `authentic_mirror_transport`, `authentic_mirror_displacement_exact` | idem | Phase + différence des adresses calculées ; non-nullité |
| M | même hauteur + M9 → collision | Non produit ; portée du résidu prouvée | Diagnostics/M9AuthenticClosure.lean | Égalité miroir des occurrences équivalente à RH |
| N | OFF → False | Non produit | — | Bloqué par M ; aucune prémisse substituée |
| O | aucun OFF → RH | Réduction historique `riemannHypothesis_of_rhv4_allUpperCentral` | Terminal/Universalization.lean | Réduction compilée ; son entrée n'est pas produite |

Le diagnostic géométrique et le contrôle origine 2 ont des audits séparés.
Le nouvel audit autorise M9 et les incidences calculées, et interdit dans la clôture
des producteurs `thresholdStateFromZero`, `chainState`, `receptionState`, `baseContacts`,
les lois terminales conditionnelles et les théorèmes RH. Il contrôle les axiomes
et vérifie que la clôture de l'occurrence ne dépend pas du producteur de contacts.
La causalité révisée est un graphe acyclique, pas une reconstruction rétroactive de M9.

## Validation et publication

Build final RHV5 : **PASS, 4053 jobs**. Les quatre autres projets Lean : **PASS**.
Audit de clôture M9 : **65775 constantes**, dépendances interdites **[]**, axiomes
**[Quot.sound, Classical.choice, propext]**, aucune dépendance inverse vers les contacts.
`git diff --check` : **PASS**. Aucun théorème RH inconditionnel à auditer.

Les commandes de validation sont `lake build` dans les cinq projets Lean et
`lake build RHV5Fresh.Diagnostics.M9AuthenticClosure` pour les signatures et axiomes.
Le seul `sorry` source relevé dans les cinq projets est préexistant dans
`rhv4_lean/RHV4Lean/Pending/ExperimentalInterMemberPiOverT.lean` ; il n'appartient pas
à la clôture des nouveaux producteurs. RHV5 : zéro `sorry`, zéro `admit`, zéro
déclaration `axiom`. Axiomes du noyau autorisés : `propext`, `Classical.choice`, `Quot.sound`.

Les sources et rapports de cette session sont destinés au commit demandé sur `main`.
Les artefacts `.lake` déjà présents et modifiés dans le workspace ne font pas partie
du commit. Les journaux complets locaux sont dans `/tmp/rhv5-*-build.log` et
`/tmp/rhv5-mirror-audit.log`.

`RH_FOUND = FALSE`

`FIRST_UNPROVED_ARROW = M`

`NEXT_MINIMAL_ACTION = Produire une preuve du raccord événementiel miroir ci-dessus,
à partir des constructions déjà prouvées, sans le poser comme loi.`
