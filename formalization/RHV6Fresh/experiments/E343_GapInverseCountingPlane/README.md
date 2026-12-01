# E343 — chemin inverse depuis des échantillons d'écarts premiers, plan du comptage autour de li

Question de l'auteur (2026-10-18) : depuis les courbes qui corrigent les écarts des premiers par rapport à li
(fréquences, amplitudes, points de rencontre), faire le chemin inverse SANS fixer β, et retrouver les zéros (T et β).

- `producer/inverse_gaps.py` : premiers seuls. Données = niveau de J0 − F sur chaque écart échantillonné (F = fond
  analytique de la formule explicite). Modèle = somme de K courbes −2 Re Ei((β + iT) log x), (T, β) libres, aucune
  amplitude libre. Balayage aveugle d'une première fréquence, ajustement conjoint à 3 modes, prolongement à K modes.
  Échantillons : 36, 108, 360 écarts consécutifs depuis 11 ; tous les écarts sous 10⁴ et 10⁵ ; fenêtres de 36 écarts à
  d'autres départs ; 36 écarts dispersés sur six décades (contrôle du repliement).
- `noncircularity_check.py` : analyse statique + réexécution sous garde (aucun accès aux zéros, déterminisme).
- `validator/validate_e343.py` : après gel ; zéros certifiés (E176) et table publiée ; règles des courbes lues sur les
  courbes reconstruites (espacement des rencontres → T, croissance de l'enveloppe → β, rencontres et contributions par
  écart contre les courbes certifiées) ; figures.
- `TABLES.md`, `JOURNAL_PASS_FAIL.md` : générés (`make_tables.py`). `AUDIT_METHODES_E334_E342.md` : audit de méthode.
- Reproduction : `./run_all.sh`.
