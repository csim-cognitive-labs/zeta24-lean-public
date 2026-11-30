# Tour 10M — expérience minimale : existe-t-il une règle canonique de position ?

AUTORITÉ SÉMANTIQUE LUE = true
PREFLIGHT P1–P12 = PASS

## 1. Objets mathématiques exacts étudiés

- l'histoire des nombres premiers, dans son ordre réel, avec ses écarts, ses transitions,
  ses patterns, ses familles, ses entrées, ses sorties, son ordre et sa densité globale ;
- la constellation des vrais zéros non triviaux certifiés, ordonnée par hauteur croissante,
  avec ses membres, leurs hauteurs et ses écarts internes.

## 2. Acquis consommés

- les cent vrais zéros certifiés du manifeste `ZETA_ZERO_MANIFEST.json` ;
- le domaine exact déjà retrouvé, arrêté à la position 47 (dernier premier correct 211) ;
- la constellation contenant un membre hors de la ligne critique contient son réfléchi,
  distinct et de même hauteur.

## 3. Unique proposition locale examinée

Existe-t-il, sur le domaine exact déjà retrouvé, une règle déterministe et canonique qui
assigne les membres ordonnés de la constellation à des positions distinctes de l'histoire des
premiers, en n'utilisant que les écarts, les transitions, les patterns, les familles, les
entrées, les sorties, l'ordre et la densité globale ?

## 4. Domaine exact retrouvé sans perturbation

Les 47 premières positions de l'histoire des nombres premiers. Aucune position au-delà ne peut
décider.

## 5. Modification expérimentale pré-enregistrée

Après le test sur la constellation des vrais zéros uniquement, les mêmes règles, inchangées,
sont appliquées à des constellations contenant des membres hors de la ligne critique,
fabriquées exclusivement comme contrôles négatifs.

## 6. Première différence exacte recherchée

Pour chaque règle candidate, la première position où l'assignation cesse d'être définie,
cesse d'être injective, cesse de conserver l'ordre, ou cesse de reproduire exactement l'objet
de l'histoire des premiers. Aucun score, aucune corrélation, aucun pourcentage.

## 7. Conclusions autorisées et interdites

Autorisées :

```text
A. une règle canonique exacte existe et est unique et stable ;
B. plusieurs assignations exactes restent possibles ;
C. aucune assignation exacte n'existe avec les objets actuels.
```

Interdites : inventer la densité globale comme mécanisme de placement ; conclure sur tous les
zéros ; conclure depuis une position située après la première différence ; remplacer la
correspondance exacte par une mesure globale.

## 8. Plafond de temps et ressources

```text
WALL_CLOCK_LIMIT_SECONDS = 1800
EXPERIMENT_HARD_STOP_SECONDS = 1200
MAX_WORKERS = 1  (le domaine compte 47 positions ; aucun parallélisme n'est nécessaire)
```

## 9. Validations

Manifeste certifié vérifié, tailles de préfixe multiples, stabilité et unicité contrôlées,
contrôles négatifs appliqués avec des règles inchangées.

## 10. Rapport

Uniquement sur la proposition locale du paragraphe 3.
