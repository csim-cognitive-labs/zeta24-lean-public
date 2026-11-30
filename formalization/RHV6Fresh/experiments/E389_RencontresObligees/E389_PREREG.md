# E389 — pré-enregistrement (2026-10-28, avant toute exécution)

Plan : `../PLAN_SONNET_TRIPLET_RENCONTRES_20261028.md` §2 ; cadre : maître sémantique §15. Exécutant : Sonnet 5.5.

## Question
Depuis les écarts premiers réels seuls (premiers de 211 à 299 993, comme E387), après retrait exact des contributions des k premiers
membres, la demande résiduelle impose-t-elle des rencontres dont l'espacement en coordonnée logarithmique donne la fréquence attendue
du membre k+1 ? La hauteur réelle du membre k+1 n'est JAMAIS une entrée : elle sert seulement de contrôle a posteriori.

## Définitions fixées d'avance
- Résidu R_k = demande des écarts (reste lissé des premiers) − somme exacte des contributions des membres 1..k (formule explicite, position radiale 1/2).
- Rencontres obligées lues = changements de signe de R_k en coordonnée logarithmique (interpolation linéaire entre deux premiers consécutifs).
- Espacement lu = médiane des intervalles entre rencontres consécutives ; fréquence attendue lue = π / espacement.
- Amplitude lue : rapport d'amplitude à la fréquence lue (ajustement libre par bloc, 4 blocs, comme E387) ; pente de l'amplitude.
- k = 0..7 (k = 0 : aucun historique ; les trois premiers membres dominent le résidu, lecture mélangée attendue).

## Critères d'avance (aucun réglage après exécution)
- C1 (fréquence, réel) : erreur relative entre fréquence attendue lue et hauteur réelle du membre k+1 < 5 % pour les k où le membre k+1
  domine le résidu. Tous les k sont rapportés, y compris les échecs ; aucun k n'est écarté.
- C2 (jumeau déterministe, formule tronquée à 5 000 zéros) : fréquence lue du jumeau à moins de 1 % de celle du réel.
- C3 (contrefactuel synthétique, membre k+1 remplacé par une paire miroir de même fréquence, position 0,45/0,55) : espacement lu inchangé
  à 2 % près (fréquence insensible à la position radiale) ; la pente d'amplitude lue change (canal radial = amplitude).
- Statuts toujours séparés : réel / jumeau / synthétique. Aucune évaluation de RH. Aucun zéro hors ligne n'est connu : le contrefactuel n'est PAS un zéro de zêta.
- Si un critère échoue : on le dit, on cherche la cause (mélange avec les membres voisins, échantillonnage des premiers), on ne change pas le critère.
