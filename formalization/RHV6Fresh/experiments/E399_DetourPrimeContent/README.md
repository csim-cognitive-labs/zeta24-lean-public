# E399 — résultats (exécuté le 2026-10-30, un passage, 3,08 s, aucune statistique)

Pré-enregistrement : `E399_PREREG.md` (écrit avant). Script : `e399_detour_prime_content.py` (crible exact jusqu'à 20 000 000,
1 270 607 premiers, comparaisons d'entiers). Sortie brute : `e399_results.json`, journal `e399_run.log`.

| Question | Résultat exact | Attendu (compilé) | Verdict |
|---|---|---|---|
| Q1 : égalités `p_{n+1}² = p_n · p_{n+2}` sur 1 270 604 rangs | 0 | 0 (`primeAtRank_sq_ne_mul`) | conforme |
| Q2 : rangs amplifiés (`>`) / atténués (`<`) | 655 103 / 615 501 | les deux signes présents (le compilé ne fixe pas le signe) | conforme |
| Q2 : premier rang de chaque signe | `>` en n = 1 (3, 5, 7 : 25 contre 21) ; `<` en n = 2 (5, 7, 11 : 49 contre 55) | — | consigné |
| Q3 : fichier réel strictement croissant (2 001 052 hauteurs) | oui | oui ⟹ aucune paire de même hauteur dans le catalogue, donc aucun détour réel ; sur un passage réel l'EXPOSANT radial est nul et le facteur `B^0` vaut un. La BASE `B` ne vaut jamais un (théorème `primeAtRank_sq_ne_mul`), ce que Q1 confirme. (Rectifié le 2026-10-30 : la version antérieure disait « base 1 sur tout passage réel », faux.) | conforme |

Dix premiers rangs admissibles (triplet exact, signe) : (3,5,7) > ; (5,7,11) < ; (7,11,13) > ; (11,13,17) < ; (13,17,19) > ;
(17,19,23) < ; (19,23,29) < ; (23,29,31) > ; (29,31,37) < ; (31,37,41) >.

Ce que ceci ne dit pas : rien sur `δ` (jamais calculé, aucun zéro synthétique), rien sur une contradiction (aucune loi compilée
n'impose au détour de transporter la valeur de la chaîne ON). Les comptes de Q2 sont un recensement, pas une loi.
