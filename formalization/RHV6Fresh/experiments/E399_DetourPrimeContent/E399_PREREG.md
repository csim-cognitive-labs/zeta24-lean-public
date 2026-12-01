# E399 — contenu premier du détour OFF : recensement exact sur la table des premiers (2026-10-30, rédigé AVANT exécution)

## Ce qui motive E399 (compilé, `Terminal/TransportAtSharedPrime.lean`, tentative 2)
- Le produit des trois transports du détour OFF (arrivée en `p_n`, sortie en `p_{n+1}`, reprise en `p_{n+2}`) vaut, lorsque le
  membre de reprise est sur la ligne, `(p_{n+1}² / (p_n · p_{n+2}))^δ` fois la valeur que transporte la chaîne ON entre les deux
  mêmes membres extrêmes (`detour_transport_product_onLine`). La base est un rationnel exact de la table des premiers.
- Cette base n'est jamais `1` (`detourPrimeContent_ne_one`, par `primeAtRank_sq_ne_mul` : un premier qui divise un produit de deux
  premiers distincts de lui est l'un d'eux). Elle dépasse `1` exactement quand le logarithme de l'écart `p_n → p_{n+1}` dépasse celui
  de l'écart `p_{n+1} → p_{n+2}` (`detourPrimeContent_gt_one_iff`).
- Le porteur a `n ≥ 1` (`one_le_n`), donc le plus petit triplet admissible est `(3, 5, 7)`.

## Consignes de l'auteur appliquées
Aucune fonction statistique, aucun reste prévisionnel, aucune valeur estimée. Les premiers sont produits par un crible exact (entiers),
les comparaisons sont des comparaisons d'entiers exacts (`p_{n+1}²` contre `p_n · p_{n+2}`). Le fichier réel des zéros n'est lu que
pour UNE vérification d'ordre (hauteurs strictement croissantes), pas pour une valeur. Aucun zéro synthétique : la puissance `δ` n'est
pas calculée (elle n'a pas de valeur réelle connue).

## Trois questions fixées (pas une de plus)
Q1 (EXACT, table des premiers). Pour tout rang `n` de `1` à `N − 2` (tous les premiers en dessous de 20 000 000), a-t-on
`p_{n+1}² ≠ p_n · p_{n+2}` ? Réponse attendue si le compilé est juste : zéro égalité.
Q2 (EXACT, recensement, pas une statistique). Combien de rangs ont `p_{n+1}² > p_n · p_{n+2}` (détour amplifié) et combien ont `<`
(détour atténué) ? Les deux signes apparaissent-ils dès les premiers rangs ? Attendu : les deux signes apparaissent (le compilé ne fixe
pas le signe, seulement qu'il n'est jamais nul) ; premiers rangs de chaque signe rapportés avec leurs triplets exacts.
Q3 (RÉEL, ordre seulement). Le fichier `odlyzko_zeros6_2001052.txt` est-il strictement croissant ligne à ligne ? Si oui, sur les
2 001 051 passages consécutifs réels, la base arithmétique du transport vaut `1` (positions radiales égales, `energyRatio_vertical_eq`)
et le transport vaut strictement moins que `1` : aucun détour n'y est observable, ce qui est attendu et ne certifie rien hors ligne.

## Ce que E399 ne peut PAS conclure, dit avant
Le signe du contenu premier ne contredit rien : aucune loi compilée n'impose au détour de transporter la valeur de la chaîne ON.
E399 ne mesure pas `δ`, ne compare pas à des zéros ON fictifs, ne calcule aucune moyenne. La frontière reste `ContinuationForced ⟺ RH`.

Bornes : un seul passage, délai maximal 300 s, aucune boucle de sondage.
