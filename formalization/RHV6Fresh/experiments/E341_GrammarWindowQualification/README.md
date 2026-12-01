# E341 — Qualification de la fenêtre grammaticale et de l'identifiabilité avant l'inversion premiers → zéros

Le rapport complet est `REPORT.md`, le journal `JOURNAL_PASS_FAIL.md` et la matrice Lean `LEAN_CORRESPONDENCE_MATRIX.md`. Pour tout reproduire : `bash run_all.sh`.

| Dossier | Contenu |
|---|---|
| `producer/` | **Premiers seuls** : grammaire, fenêtres fermées, fonctionnelle lisse du plan du comptage, ajustement à coefficient canonique, borne du complément |
| `validator/` | Zéros certifiés (E176) et Odlyzko, exécuté **après** le producteur : tables par écart, contacts, contre-modèles paramétriques, contrôles |
| `noncircularity_check.py` | Contrôle de non-circularité : balayage statique et relance sous garde |
| `lean/` | Module expérimental séparé (9 théorèmes, EXIT = 0) |
| `producer_out/`, `validator_out/` | Données CSV et JSON |
| `figures/` | Figures |

Verdict : **IDENTIFIABLE SOUS CONDITIONS**. Statut : qualification, pas une preuve de RH.
- (T₁, β₁) est identifiable dès la fenêtre fermée [2,41].
- (T₂, β₂) l'est à partir de [2,10⁵].
- (T₃, β₃) exige un certificat N(30) = 3, absent de Lean.

**PLAN D'INVERSION E342 — EN ATTENTE DE VALIDATION.**
