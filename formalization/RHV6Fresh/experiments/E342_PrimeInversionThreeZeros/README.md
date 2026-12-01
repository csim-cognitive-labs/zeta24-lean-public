# E342 — rétro-ingénierie premiers → trois zéros, et buts Lean réduits

- `REPORT.md` : rapport (A : inversion exécutée ; B : Lean ; bilan).
- `TABLES.md`, `JOURNAL_PASS_FAIL.md` : générés par `make_tables.py` depuis les sorties gelées.
- `producer/` : premiers seuls (aucune hauteur, aucun β, aucune table de zéros ; `noncircularity_check.py`).
  `inverse_e342.py` (pics aveugles + ajustement à coefficient canonique, coupures 28 / 30),
  `weighted_fit_correction.py` (règle retenue : pondération par la borne du complément),
  `weighted_enclosure.py` (boîte conjointe linéarisée + contrôle non linéaire), `admissible_slices.py` (tranches 2D),
  `single_mode_rule.py` (pic → T, hauteur → β, phase → contrôle), `ghost_check.py` (fantômes).
- `validator/` : après gel ; zéros certifiés (E176) et table publiée ; contacts Z/D/C, tables par écart, figures,
  diagnostic ρ3.
- `lean/E342PrimeBand.lean` (+ `build_log.txt`) : `N(30) = 3` (certificat généré `RHV6Fresh/Terminal/ZetaBox30/*`),
  encadrement, exclusion locale, transport. Hors du graphe de `lake build RHV6Fresh`.
- Reproduction : `./run_all.sh`.
