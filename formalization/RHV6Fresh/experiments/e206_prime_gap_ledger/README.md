# E206 — Registre d'un écart de premiers : enveloppe de chaque contribution, contacts sur li, partage du reste

Script : `../e206_prime_gap_ledger.py` (≈ 2 min ; 5000 zéros d'Odlyzko ; 9591 écarts de premiers, `x ≤ 10⁵`).
Résultats : `e206_output.md` (41 contrôles PASS, 0 FAIL). Tables : `e206_registre_ecarts_z1_z3.csv` (écart par écart, zéros 1–3,
`p ≤ 3000`), `e206_resume_passages.json` (passages vers les zéros 1–12). Lean : `RHV6Fresh/Terminal/PrimeGapLedger.lean`.

Sur chaque écart `[p_n, p_{n+1}]`, canal de comptage (`J₀` exact, fond `F`, reste `R_J = J₀ − F`), passage vers le zéro `n` :
- **déjà comblé** : incrément des zéros précédents ;
- **zéro suivant** : incrément `Δb_n` de sa contribution ;
- **au-dessus** : incrément des zéros suivants et de la troncature ;
- **non comblé** `U` = reste − déjà comblé = zéro suivant + au-dessus (identité).

Enveloppe de l'écart (Lean, démontrée pour tout zéro) : `|Δb| ≤ 2 p_n^{β−1} g_n / log p_n`, avec `g_n = 6 m_n + a_n`.

## Figure 1 — registre de chaque écart

![registre des écarts](e206_fig1_registre_ecarts.png)

Zéros 1, 2, 3, écarts jusqu'à `p = 3000`.
- Gris clair : l'enveloppe de l'écart, fixée par sa longueur et sa classe.
- Ligne de couleur : la part du zéro suivant ; elle reste dans l'enveloppe.
- Points gris : le reste non comblé par les zéros précédents. Points orange : la part des zéros au-dessus.
- Traits noirs : écarts contenant un contact de la contribution avec l'axe `li`.

Les bandes horizontales du reste non comblé suivent les écarts `g = 2, 4, 6, …` : c'est le saut du comptage moins la progression
du fond sur l'écart, porté presque entièrement par les zéros au-dessus.

## Figure 2 — reste non comblé contre part du zéro suivant

![non comblé contre zéro suivant](e206_fig2_non_comble_contre_fibre.png)

Les deux sont rapportés à l'enveloppe de l'écart. En couleur, les écarts qui contiennent un contact sur `li` : la part du zéro y
atteint ±1, c'est-à-dire toute l'enveloppe. Le reste non comblé s'étend jusqu'à plusieurs centaines d'enveloppes ; il ne suit pas le
signe du zéro suivant.

## Figure 3 — partage par passage, écart et fenêtres 12/24/36

![partage par passage](e206_fig3_partage_par_passage.png)

- Gauche : médiane du rapport « part des zéros au-dessus / part du zéro suivant » ≈ 90 par écart, ≈ 9 par fenêtre de 36 écarts.
- Droite : part des signes communs entre reste non comblé et zéro suivant ≈ 0,50 par écart, 0,50–0,58 par fenêtre.

## Figure 4 — rupture hypothétique (jamais un vrai zéro)

![rupture hypothétique](e206_fig4_rupture_hypothetique.png)

Le zéro `n` est remplacé par une paire `1/2 ± d` à la même hauteur. Le défaut sur l'écart dépasse la part des zéros au-dessus sur
≈ 1 % des écarts (`d = 0,1`) et ≈ 9 % (`d = 0,25`). Le membre haut de la paire sort de l'enveloppe de la ligne ; le membre bas y reste
(Lean `gap_envelope_le_onLine_of_low`).

## Ce qui est établi

- **Contacts sur `li` et enveloppe (observation, corrélation 0,99).** La part d'un zéro sur un écart vaut environ `|cos(T log p_n)|`
  fois l'enveloppe.
  - Écart qui contient un contact avec l'axe `li` : 0,99 de l'enveloppe.
  - Écart qui contient un extremum : 0,02.
  - Médiane : 0,70.
- **Partage du reste.**
  - L'identité « non comblé = zéro suivant + au-dessus » est démontrée dans le canal `ψ` lissé et vérifiée dans le canal de comptage.
  - Sur l'intérieur d'un écart, la part des zéros au-dessus vaut environ `0,71·√p` fois celle du zéro suivant : c'est la progression
    du fond, portée collectivement.
  - Le reste non comblé ne porte pas le signe du zéro suivant (0,48–0,51) ; corrélation 0,01–0,03.
- **Portée.** Observations, sauf les bornes Lean. Rien ici ne fixe la position radiale du zéro suivant : par écart, sa part est
  noyée sous celle des zéros au-dessus, que seule une borne du complément pourrait contrôler (acquise à l'exposant 1 seulement).
