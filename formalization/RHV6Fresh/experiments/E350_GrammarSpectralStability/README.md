# E350 — Extraction spectrale et recherche de la loi arithmétique de stabilité (2026-10-20)

Voir `E350_REPORT.md` (bilan), `E350_MATHEMATICS.md`, `E350_SPECTRAL_PROJECTIONS.md` (axe A), `E350_GRAMMAR_WINDOWS.md`
(axes B/C), `E350_LEAN_AUDIT.md` (axe D), `E350_AXIS_E_AUDIT.md` (axe E), `E350_TRACEABILITY.md`.

Reproduction (depuis ce répertoire, ≈ 9 min) :
```
python3 e350_axisA_projections.py            # premiers seuls → data/e350_axisA_results.json
python3 e350_axisBC_grammar_windows.py       # premiers seuls (+ contrefactuel B5 séparé) → data/e350_axisBC_results.json
python3 e350_validator.py                    # zéros publiés lus ICI seulement → data/e350_validation.md, décomposition, figures A
python3 e350_figures_bc.py                   # figure B/C
python3 e350_axisE_audit.py                  # E350_AXIS_E_AUDIT.md
```
Lean : `RHV6Fresh/Terminal/SpectralWindowProjection.lean` (21 théorèmes, axiomes standard), importé par `RHV6Fresh.lean` ;
`lake build RHV6Fresh` : une erreur (`DemonstrationChain.lean:854`), inchangée.
