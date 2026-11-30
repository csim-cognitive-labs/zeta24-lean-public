# RH — CORRECTION NORMATIVE DE L’AUDIT DES CONTRAINTES

**Date : 2026-08-28**  
**Statut : correction autoritative — P0/P1/P2 préservés — aucune nouvelle branche — aucun nouveau SI**

## 0. Correction immédiate

L’audit précédent a commis une faute de méthode : il a laissé l’ancien objet historique à trente-trois propriétés redevenir implicitement une seconde grille terminale, et il a présenté des conséquences dérivées comme si elles pouvaient devenir des questions séparées.

C’est interdit par la stratégie active.

La doctrine correcte est désormais réaffirmée sans ambiguïté :

```text
ACTIVE_SCIENTIFIC_BRANCH_COUNT = 1
UNIQUE_TERMINAL_IF_COUNT = 1
OPEN_SCIENTIFIC_QUESTIONS = 0
NEW_ROUTE_TO_SEARCH = 0
NEW_CONSTRAINT_TO_SEARCH = 0
ACTIVE_TERMINAL_IF = P0_FIRST_RETURN_MEMBER_RETURN
P1_PRESERVES_P0_IF = true
P2_PRESERVES_P0_IF = true
HISTORICAL_TDD_33_IS_ACTIVE_BRANCH = false
HISTORICAL_FIELD_33_IS_ACTIVE_IF = false
DERIVED_D1_D22_ARE_OPEN_QUESTIONS = false
DERIVED_D1_D22_ARE_NEW_PREMISES = false
```

Il n’existe qu’une seule branche scientifique :

> même vrai zéro → même partenariat → même premier retour → même mémoire individuelle → unique SI de retour individuel → contradiction avec le non-retour individuel hors-centre → RH.

Cette branche est celle de P0. P1 puis P2 ne font que l’enrichir sans jamais remplacer son SI.

---

# 1. Le seul SI actif

Le seul SI scientifique actif est celui déjà fixé par P0 :

> au premier retour réel de l’histoire première, la mémoire individuelle du même vrai zéro retrouve à la fin la même lecture qu’au début.

Il n’existe aucun deuxième SI.

Les identités ajoutées par P1 ne sont pas des SI : elles sont déjà des théorèmes du même contexte.

Les identités ajoutées par P2 ne sont pas des SI : source canonique, capture complète, même zéro, même miroir et identité de l’histoire première sont déjà des théorèmes du même contexte.

La fermeture active reste donc exactement :

```text
UNIQUE_IF = retour individuel du même membre au même premier retour
NEGATIVE_SIDE_ALREADY_PROVED = non-retour individuel hors-centre
TERMINAL_CONTRADICTION = même événement, retour et non-retour
```

---

# 2. Statut correct de l’ancien objet à trente-trois propriétés

L’objet historique du 19 août ne définit pas trente-trois questions ouvertes.

Son statut correct est :

- les trente-deux propriétés non terminales sont des faits déjà prouvés du même partenariat ;
- elles ne sont donc ni des SI, ni des questions, ni des branches ;
- la trente-troisième propriété historique est un ancien détecteur terminal de la position centrale ;
- elle n’est pas le SI actif de P0 ;
- elle ne doit pas être réintroduite dans la trajectoire active comme cible parallèle.

Ainsi :

```text
TDD_NONTERMINAL_PROPERTIES = CLOSED_FACTS
TDD_TERMINAL_PROPERTY = HISTORICAL_FORCE_AUDIT_ONLY
ACTIVE_TERMINAL_TARGET = P0_RETURN_IF_ONLY
```

Le TDD historique reste utile uniquement comme réservoir de rigidités déjà démontrées et comme audit anti-circularité.

---

# 3. Statut correct de C1 à C99

C1 à C99 ne sont pas quatre-vingt-dix-neuf hypothèses.

Elles forment un inventaire de rigidités déjà connues, de conditions d’admissibilité, de théorèmes de provenance, de détecteurs et de no-go.

Elles servent à vérifier que l’unique branche active ne perd aucune information en chemin.

Elles ne créent aucun nouveau SI.

Une contrainte C peut être :

- une condition intrinsèque déjà portée par l’objet ;
- un théorème déjà démontré ;
- une identité de provenance ;
- une rigidité de domaine ;
- un détecteur du même défaut ;
- une limitation méthodologique empêchant une fausse déduction.

Aucune C ne devient une prémisse terminale supplémentaire.

---

# 4. Statut correct des conséquences D1 à D22

D1 à D22 ne constituent ni une deuxième branche ni vingt-deux questions ouvertes.

Elles sont uniquement des lectures composées de contraintes déjà disponibles sur le même objet.

Elles doivent être utilisées de la manière suivante :

> si plusieurs rigidités déjà prouvées s’appliquent au même objet, leur conséquence sémantique peut être enregistrée pour mieux décrire cet objet ; cette conséquence n’est pas ajoutée comme hypothèse et n’ouvre aucun sous-problème indépendant.

Par conséquent :

```text
D1_D22_STATUS = DERIVED_DESCRIPTIVE_CLOSURE
D1_D22_OPEN_COUNT = 0
D1_D22_NEW_IF_COUNT = 0
D1_D22_NEW_BRANCH_COUNT = 0
```

Il est interdit de transformer une D non encore empaquetée sous un nom Lean en nouvelle question scientifique.

Si une composition n’est pas déjà exercée par un théorème nommé, cela signifie seulement que la documentation de la correspondance peut être améliorée. Cela ne crée pas une nouvelle obligation terminale.

---

# 5. Ce que l’audit des contraintes change réellement

L’audit C1 à C99 renforce la **certification de la même branche**, pas la structure logique de la démonstration.

Avant l’audit, nous savions déjà que P0 ferme RH sous un unique SI.

Après l’audit, nous savons mieux tout ce qui doit rester attaché au même cas avant d’utiliser ce SI : authenticité du zéro, admissibilité, quartet, source canonique, même histoire première, premier retour réel, fibre, Tour, contacts, E44, von Mangoldt, multiplicité, comptage et provenance.

Cela augmente la confiance dans la représentativité du contexte, mais ne change pas le terminal.

Le rôle de toutes ces rigidités est donc :

> saturer la description du même cas de P0 sans créer une deuxième preuve, un deuxième terminal ou un deuxième SI.

---

# 6. Ce qui est formellement interdit à partir de maintenant

Il est interdit de :

- rouvrir la propriété historique numéro trente-trois comme cible active ;
- créer un nouveau placeholder terminal parallèle à P0 ;
- compter les contraintes C comme des SI ;
- compter les conséquences D comme des questions ouvertes ;
- créer une branche « contacts », une branche « von Mangoldt », une branche « énergie », une branche « comptage » ou toute autre route terminale parallèle ;
- remplacer le retour individuel de P0 par une autre observable terminale ;
- demander à Codex de rechercher vingt-deux nouveaux ponts ;
- transformer une absence de wrapper Lean en nouvelle question scientifique.

Toutes les rigidités disponibles doivent être injectées uniquement comme **faits déjà acquis de la même branche** lorsqu’elles sont nécessaires à la certification de provenance.

---

# 7. Trajectoire unique restaurée

La trajectoire reste strictement linéaire :

```text
P0
→ P1
→ P2
→ P3
→ P4
→ P5
→ P6
```

Ce ne sont pas sept branches. Ce sont sept états successifs du **même placeholder**, contenant toujours le même SI jusqu’à ce que ce SI devienne un théorème.

À chaque palier :

- zéro identique ;
- premier retour identique ;
- début identique ;
- fin identique ;
- mémoire terminale identique ;
- unique SI identique ;
- fermeture RH conservée.

P6 n’est atteint que si le même SI de P0 est dérivé depuis les faits déjà absorbés. Aucune autre condition ne peut le remplacer.

---

# 8. Réponse correcte à la question sur la force de la démonstration

L’explicitation C1 à C99 ne crée pas une nouvelle démonstration.

Elle peut renforcer l’audit de la démonstration existante en montrant que davantage de rigidités déjà connues concernent effectivement le même cas.

Elle ne permet pas de déclarer que le SI est dérivé tant qu’un théorème de la branche unique ne produit pas ce même retour individuel.

Donc :

```text
P0_BETRAYED = false after this correction
P0_IS_NORMATIVE_TERMINAL = true
SCIENTIFIC_BRANCH_COUNT = 1
TERMINAL_IF_COUNT = 1
OPEN_SCIENTIFIC_QUESTIONS = 0
DERIVED_CONSTRAINTS_ARE_CONTEXT_ENRICHMENT_ONLY = true
```

---

# 9. Prochaine action autorisée

Ne pas lancer l’ancien prompt D1–D22 comme recherche de nouveaux ponts.

La seule action autorisée est de poursuivre la recertification conservatrice du P2 existant contre les contraintes d’admissibilité et de provenance déjà connues, puis de continuer la progression unique définie par les maîtres.

Aucun nouveau terminal, aucune nouvelle branche, aucun nouveau SI.