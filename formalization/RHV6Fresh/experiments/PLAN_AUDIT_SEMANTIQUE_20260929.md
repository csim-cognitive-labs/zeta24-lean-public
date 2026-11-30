# PLAN — Audit sémantique non adversarial des théorèmes compilés (auteur, 2026-09-29)

Rôles (ordre de l'auteur) : **collecte et production = Sonnet** ; **plans, contrôle et analyse finale
(conclusions) = Fable**. Tout incident est signalé à l'auteur. Aucun théorème n'est créé ni modifié ;
aucun fichier `.lean` de projet n'est touché. L'audit relie et qualifie ce qui existe.

## Livrables (dans le dépôt)

1. `formalization/RHV6Fresh/AUDIT_SEMANTIQUE_RHV6Fresh.md` — audit 1, RHV6Fresh seul ; pistes parquées
   en paragraphes séparés à la fin (« Ajout : pistes parquées »).
2. `formalization/AUDIT_SEMANTIQUE_CUMULE_TOUS_REPERTOIRES.md` — audit 2, même démarche, TOUS les autres
   projets Lean compilés du dépôt (`rhv3_lean`, `rhv2_fresh`, `rhv4_lean`, `RHV5Fresh`,
   `rh_gap_criterion`), cumulés avec l'audit 1.
3. Chacun se termine par une section « Conclusions » (rédigée par Fable), reprise dans le chat.

## Vocabulaire imposé

Les termes uniques du maître sémantique (`RHV6final_STRATEGIE_SEMANTIQUE.md`) : zéro, Tour propre,
origine canonique, rayon, deux contacts (incidence d'entrée, dernier rayon), cellule/anneau, pivot,
référence, minimum attendu, occurrence, cible constatée, place (index), passage, raccord, histoire
première, grammaire première, M^Z = M, miroir, membre, seconde Tour, constat de lecture, constat de
vérification, verticalité, entrelacement, superposition, capture, profondeur d'insertion, amplitude,
terme explicite. Un terme absent du maître est signalé comme « terme hors maître » et défini une fois.

## Statuts (un par vérité et par théorème)

- `CONFIRMÉE` — théorème compilé sans hypothèse Prop non déchargée (au-delà des données de l'objet).
- `CONFIRMÉE SOUS CONDITION` — la condition est nommée (ex. `β < 1/2`, consécutivité stricte).
- `ÉQUIVALENTE À RH` — énoncé `↔ RiemannHypothesis` (ou `↔` d'une prémisse elle-même `↔ RH`) :
  caractérisation, jamais vérité acquise.
- `IMPLIQUE RH SOUS PRÉMISSE` — `P → RiemannHypothesis` avec `P` non déchargée.
- `NON TRANSCRITE` — affirmée par le maître, aucun théorème ne l'établit.
- `AJOUT` — théorème compilé sans phrase correspondante dans le maître : vérité proposée à l'ajout.

## Phase A — collecte mécanique (Sonnet, 1 agent)

Extracteur Lean (`experiments/audit_semantique/DumpTheorems.lean` + script de lancement) exécuté via
`lake env lean --run` dans CHAQUE projet, sur tous les modules possédant un `.olean` à jour.
Sortie JSONL par projet (`data/<projet>.jsonl`), une ligne par théorème/lemme utilisateur (noms
internes, `match_`, `_proof_`, équations auto exclus) :
`name, module, kind, type (pretty), docstring, deps_project (constantes du projet utilisées par la
preuve), axioms (collectAxioms), uses_sorry, mentions_RH (le type contient RiemannHypothesis),
hyp_count (hypothèses Prop explicites)`.
Contrôle de compilation : `lake build` de la cible par défaut de chaque projet (résultat consigné) ;
modules hors cible par défaut : `.olean` présent et plus récent que le source, sinon « non compilé ».
Hors périmètre, consigné comme tel : `.claude/worktrees/*` (copie non construite), `archive/*`,
fichiers `.lean` isolés hors projet lake.

## Phase B — audit 1, RHV6Fresh (Sonnet, 1 + 4 agents)

- B0 : liste numérotée V1…Vn des vérités affirmées par le maître sémantique (citation, ligne, section).
- B1–B4 : par lots de fichiers, pour chaque théorème : énoncé sémantique en une phrase (vocabulaire
  imposé), statut, vérité(s) Vi rattachée(s) ou `AJOUT`, conséquences = théorèmes qui l'utilisent
  (graphe `deps_project`, jamais inventé). Lots : (1) Foundation/Tower/Voyage/Direct/Grammar ;
  (2) Terminal actifs A–L ; (3) Terminal actifs M–Z ; (4) pistes parquées (MirrorEventCollision,
  ReflectedTransition, CriticalityCharacterization, FixedLocusParity, StabilityCriteria,
  PrimePositivity) + Audit/Demonstration.
- B5 : assemblage : par vérité Vi → « cette vérité est confirmée… et provoque la série de conséquences
  suivantes » (cascade issue du graphe) ; puis AJOUTS ; puis NON TRANSCRITES ; puis pistes parquées ;
  annexe exhaustive (un théorème par ligne).

## Phase C — audit 2, tous les autres répertoires (Sonnet, 4 agents + assemblage)

Même gabarit, projet par projet (`rhv3_lean` ; `rhv2_fresh` ; `rhv4_lean` + `RHV5Fresh` ;
`rh_gap_criterion`), rattachement aux mêmes V1…Vn, plus un tableau de correspondance inter-projets
(même vérité établie dans plusieurs bases ; théorèmes RHV6 qui importent la base rhv3). Un projet
contenant un terme de type `RiemannHypothesis` est audité axiomes à l'appui : incident signalé si
`sorryAx` ou axiome non standard.

## Phase D — contrôle et conclusions (Fable)

Contrôle par échantillonnage (énoncé sémantique vs type Lean, statut, conséquences vs graphe) ;
rejet et reprise des fragments non conformes. Rédaction des conclusions des deux documents. Build,
commit, push sur `main`.
