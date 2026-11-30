# Audit Round27 — correction de l'alignement sémantique

Date : 2026-08-20
Base auditée : `3a619e01b197d34ee1add8d86ec89dc5cbbf63f4`
Statut : **AUDIT AUTORITATIF AVANT CORRECTION ROUND27G**

## 1. Verdict

La réimplémentation Round27A–F est un progrès architectural réel, mais le verdict `FULL_REIMPLEMENTATION_DONE = true` est trop fort.

Acquis solides à conserver :

- `SelectedPrimeBlock` généralise correctement la tour, le transport et l'opérateur à un bloc arbitraire ;
- les indices de fenêtre zéro et de bloc premier sont réellement découplés ;
- `CanonicalLocalizedZeroPrimePartnership` regroupe enfin le membre, le miroir, le bloc, les carriers, la fibre et le défaut dans un même type ;
- `FiberedPartnershipTDD P` est une amélioration majeure : les 33 champs sont syntaxiquement des propriétés d'un même paramètre `P` ;
- les 32 champs nonterminaux sont habités pour tout `P` canonique et la 33e propriété reste terminale ;
- Q1, Q2, Q3, Q4 et Q6 sont correctement identifiés comme contrôles génériques, Q5 comme reformulation terminale.

Mais quatre corrections restent nécessaires avant de déclarer la correspondance sémantique→Lean sans faille.

## 2. Correction C1 — le contexte local et `capture.zeroSide` ne sont toujours pas soudés

`CanonicalLocalizedZeroPrimePartnership` contient à la fois :

- `context : LocalZeroContext T`, déterminé par le vrai membre ;
- `capture : DecoupledZeroPrimeCapture`, dont `zeroSide` est une fenêtre de rang `zeroStart/zeroLength`.

Les champs de soudure ne relient que :

- la source (`capture_source`) ;
- la borne de hauteur (`capture_height`) ;
- le bloc premier (`block_start`, `block_len`).

Il n'existe aucun champ/théorème disant que `context` est une localisation de `capture.zeroSide`.

Plus fortement, `canonicalLocalizedPartnership ρ B zs zl` existe pour **tout** `zs,zl` alors que `context` reste inchangé. Donc `capture.zeroSide` ne participe pas au transport local du couple. C'est acceptable seulement si l'on déclare explicitement que la capture locale zéro n'est plus le porteur individuel : le contexte de hauteur est dérivé de la source globale, tandis que `zeroSide` est une vue documentaire indépendante.

Il est interdit de continuer à écrire que « le vrai couple est dans la fenêtre zéro de la capture » : ce n'est pas prouvé et ce n'est plus l'architecture réellement utilisée.

## 3. Correction C2 — le trouble collectif ordonné a été affaibli

La sémantique §§31–36 ne dit pas seulement « au moins deux membres ont la même hauteur ». Elle dit :

- collision de hauteur ;
- répétition dans l'histoire ordonnée ;
- modification des voisinages ;
- existence éventuelle d'un passage successif de gap nul ;
- trouble collectif ;
- persistance de la différence propre.

Round27A remplace ce niveau par la fibre de hauteur et prouve `card ≥ 2`. C'est correct pour la collision, mais plus faible que ce qui était déjà certifié dans :

- `Round26B4OrderedGapPositionInterface.lean` ;
- `Round26BASemanticIntruderChain.lean`.

Ces modules prouvent qu'un représentant positif hors ligne force **un vrai écart successif nul à une position de la constellation ordonnée**, avec une fenêtre locale de deux membres.

Ce résultat doit revenir dans la spine active. Il ne faut pas identifier cet écart vertical nul au défaut radial ; les deux doivent être deux manifestations distinctes du même cas hors ligne.

## 4. Correction C3 — la direction premiers → source zéro n'est pas intégrée au nouvel objet global

`GlobalZeroPrimePartnership` porte une source canonique et les méthodes zéro→premiers (`reconstructs_prime_history`, `MZ_eq_M`).

Mais la seconde direction sémantique (§40) — l'histoire première détermine la source zéro et ses multiplicités — n'est pas une méthode de ce nouvel objet. Le théorème existe déjà :

`primeDeterminedZeroSource_eq_canonical`.

Il faut le raccorder explicitement : pour toute continuation déterminée par les premiers, `primeDeterminedZeroSource F = G.source`.

Sans cette soudure, le type nommé « partenariat global » n'implémente pas encore littéralement la bidirectionnalité annoncée par la sémantique.

## 5. Correction C4 — le méta-no-go Round27F est surinterprété

Le théorème

```lean
unconditional_law_produces_field33_iff_rh (Q : Prop) (hQ : Q) :
  (Q → field33_global) ↔ RiemannHypothesis
```

est correct, mais **ce n'est pas un no-go sur les lois intrinsèques**.

Dès que `Q` est déjà prouvé, prouver `Q → field33` est logiquement équivalent à prouver `field33`, donc RH. C'est exactement ce qui se passe dans toute preuve modulaire : on prouve d'abord des lemmes, puis l'implication finale. Le théorème mesure la force restante ; il ne démontre pas qu'aucune loi intrinsèque non encore découverte ne peut fournir cette implication.

Conclusion correcte :

- Q1–Q6 testés sont classés ;
- l'espace entier des lois intrinsèques n'est PAS formellement épuisé ;
- la phrase « la recherche d'une loi intrinsèque est close » doit être retirée des documents maîtres.

## 6. H6 n'est pas encore le premier manque global

`SimultaneousTwoPositionPoleLaw` demande un pôle du canal premier aux deux positions radiales du couple.

C'est une loi :

- vraie-zéro spécifique ;
- analytique ;
- symétrique sous échange des deux positions ;
- sans orientation `tau15/tau51` dans son type ;
- sans implication connue vers `field33`.

Elle peut être une ressource de provenance analytique intéressante, mais elle ne satisfait pas encore le gate sémantique essentiel : **orientation sensitivity / incompatibilité du trouble**.

Elle doit être reclassée :

```text
H6_CLASS = ANALYTIC_PROVENANCE_CANDIDATE / UNRESOLVED
H6_IS_GLOBAL_FIRST_MISSING_RELATION = false
H6_IMPLIES_FIELD33 = unknown
H6_ORIENTATION_SENSITIVE = false at current type
```

Le fait que son ordre au bord critique ne soit pas prouvé mesure d'abord la portée analytique de `primePowerCorrectionMellin`; il ne localise pas automatiquement le verrou RH.

## 7. Correction sémantique de `MirrorPairDefect`

Le champ `radial = Re ρ - 1/2` est utilisable, mais la « différence propre » est plus fidèlement définie comme une propriété du couple lui-même avant choix de représentation :

```text
signedSeparation = Re(zero) - Re(mirror)
```

La réflexion doit ensuite donner :

```text
signedSeparation = 2 * radial
```

Cela clarifie que la différence propre appartient au couple, tandis que la lecture radiale `d` est une coordonnée dérivée utilisée par la tour.

## 8. État corrigé après audit

```text
ROUND27_A_F_COMPILE_STATUS = report says green; root-import verified
ARCHITECTURAL_PROGRESS = real
FULL_SEMANTIC_ALIGNMENT = false
TDD_DEPENDENT_ON_SAME_P = true
TDD_FIELD_COUNT = 33
NONTERMINAL_SURFACES_PROVED = 32/32
FIELD33 = open
OPEN_LOGICAL_LOCKS = 1

GLOBAL_ZERO_TO_PRIME = proved
GLOBAL_PRIME_TO_ZERO = proved in repository but not welded into Round27 Global object
LOCAL_HEIGHT_CONTEXT = proved
ORDERED_COLLECTIVE_TROUBLE = proved historically, missing from active Round27 spine
CAPTURE_ZERO_WINDOW_TO_LOCAL_CONTEXT = not proved; current architecture makes zero window independent
RADIAL_DEFECT_PERSISTENCE = proved
ORDERED_TROUBLE_TO_ACTIVE_PARTNERSHIP = not yet welded
META_NO_GO_CLOSES_ALL_INTRINSIC_LAWS = false
H6_GLOBAL_PRIORITY = not established
RH_PROVED = false
```

## 9. Travail Round27G

La correction doit être limitée et non destructive :

1. réactiver l'objet de trouble collectif ordonné à partir des théorèmes déjà prouvés ;
2. ajouter la direction premiers→source zéro comme méthode du partenariat global ;
3. rendre explicite, par théorème, que le contexte/opérateur de `canonicalLocalizedPartnership` est indépendant de `zeroStart/zeroLength`, afin de ne plus prétendre que `capture.zeroSide` est la localisation du couple ;
4. ajouter une définition intrinsèque de la séparation du couple et sa relation avec `radial` ;
5. construire un témoin commun : un même membre positif hors ligne produit à la fois un partenariat localisé sur la même borne de constellation et un trouble successif ordonné ;
6. ne pas modifier la 33e propriété ;
7. ne pas promouvoir H6.

Après compilation de Round27G, les documents maîtres devront être réécrits pour supprimer les surinterprétations de Round27F.
