# Pourquoi le plafond, même trouvé, ne se démontre pas sur l'infini par l'approche des Tours (2026-12-17)

Note de synthèse, **réécrite le 2026-12-17 sur ordre de l'auteur : toute analyse radiale est interdite.** La première version
expliquait le plafond par la position radiale et l'exposant des Tours ; elle est retirée. La note est écrite dans la route en
vigueur (CLAUDE.md §1bis) : contacts d'une Tour, mot des écarts, paire Tour–miroir, rencontre `M_n`, sélection des porteurs ;
fréquence avant hauteur. L'hypothèse de Riemann n'est pas démontrée par nous : le plafond est le théorème de Levent Alpöge, avec
Claude ; la question est pourquoi **nous** ne pouvons pas le démontrer sur l'infini avec nos objets. Tout ce qui est cité est compilé.

## 1. Ce qu'est le plafond : une loi sur toute la série des premiers

Le plafond borne la somme sur les premiers **en toutes les rencontres `M_n`, pour tous les rangs `n`** (forme aux rencontres :
`own_ceiling_at_meetings`, `classCeiling_at_meetings`). C'est un énoncé sur la série entière, jamais sur un rang, un premier ou un
intervalle fini. Compilé : un certificat sur un nombre fini de rangs ne donne aucun plafond sur la série
(`certificate100_no_ceiling_all_scales`, `finite_data_cannot_distinguish`, `docs/zeros_depuis_premiers_lean.md`).

## 2. Ce que lit une Tour : son mot, rang par rang

La route lit une Tour par ses contacts : le mot des écarts (E449, `tower_eq_of_same_word`), le mot de son miroir, fonction du sien
(`mirror_word_of_same_word`), et le test de la paire : **mots égaux ⟺ ligne** (`pair_words_eq_iff`). Le mot est exact et se lit
rang par rang, premier par premier ; la lecture au premier partagé est exacte (`pair_at_sharedPrime_from_lastContact`,
`pair_re_abs_closed`). Mais le test « mots égaux » porte sur **tous** les premiers : sur tout nombre fini de rangs, les deux mots de la
paire sont décalés d'au plus une cellule (E450) et aucun rang fini ne tranche. La lecture de la Tour procède donc dans l'ordre des
rangs, un à la fois ; le plafond exige la série entière d'un coup. C'est un ordre de quantificateurs que le canal des contacts ne
renverse pas : il n'existe aucun théorème « mot égal jusqu'au rang `N` ⟹ mot égal partout », et l'on sait pourquoi (section 3).

## 3. La rencontre est portée par la queue, jamais par une famille finie

Compilé (E437, repris en E525) : toute famille finie de Tours est continue ; le saut `log p` à la rencontre est porté par le
**reste** de la famille, quelle que soit sa taille (`meeting_not_recomposed_by_finite_family`, `residual_jump_at_sharedPrime`).
Les obligations O1–O5 de la reconstruction sont satisfaites par toute famille (R-Ψ sexies). Donc ce qu'une Tour fait à une
rencontre est lisible, ce que **la somme** y fait dépend de toutes les autres Tours ; et la somme des autres n'est pas majorée sous
la lecture de la Tour (`no_norm_majorant_below_amplitude`, `no_norm_majorant_le_two_amplitude`). Le plafond est une borne de la
somme en toutes les rencontres : il demande le contrôle de la queue infinie en chaque rang. Les Tours livrent des termes exacts un
à un ; elles ne livrent jamais la queue.

## 4. L'arête manquante est la sélection des porteurs, que le canal des contacts ne lit pas

CLAUDE.md §1bis : la causalité est complète en aval d'une Tour et **muette sur la sélection des porteurs** ; le poids `zeroMult` n'est
pas lu par le canal des contacts ; la grammaire des premiers n'est source d'aucune flèche de sélection (E427 niveau 2, E429 A4, E456 ;
confirmé 2026-12-16, `parallel-attacks/SYNTHESE.md` : « horloge vraie des premiers, ne contraint ni contacts ni porteurs »).
Le plafond est précisément une borne sur **l'ensemble des porteurs sélectionnés**, à tous les rangs : qui est porteur, avec quel
poids, à quelle fréquence. Lire une Tour, c'est lire un porteur déjà donné ; cela ne dit pas lesquels sont donnés. Une méthode qui
part des porteurs ne peut pas rendre sur leur sélection une information qu'elle a reçue en entrée.

## 5. Aucun horizon fini ne décide

Compilé en E525 (sans la preuve externe) : à son propre premier partagé, une Tour de rang assez grand pèse moins que la première
Tour (`tower_amplitude_lt_first_zero`) : la rencontre d'une Tour n'est pas le lieu où elle se distingue. La paire ne se distingue
du mot de ligne que **loin** du raccord (E450, E477 : écart alterné du second ordre ; `amplifier_retour_miroir.md` : seuils
`10^76` à `10^132` pour une paire proche). C'est pour cela que la méthode d'Alpöge regarde loin, dans la fenêtre `[t, t²]`,
`t = 10⁶ log x` (E526, `StepL`, `StepBZ1`). Pour tout horizon de rangs fixé, il existe une paire dont les mots coïncident jusqu'à
cet horizon : le plafond sur l'infini n'est la conséquence d'aucun ensemble borné de rencontres, de contacts ou de calculs.

## 6. Ce que la méthode d'Alpöge avec Claude a et que nos Tours n'ont pas

Dans leur chaîne, les Tours (les zéros) n'entrent que par le lemme de Landau, d'un seul côté : une paire hors du mot de ligne force
un dépassement loin. Le plafond, lui, vient d'une quantité **étrangère aux Tours**, bornée des deux côtés sans nommer aucun porteur :
un covolume (relèvements thêta, hauteurs, formule du produit), d'où l'inégalité (⋆) à deux échelles. Notre route possède la moitié
« Landau », compilée sans la preuve externe (`OffCarrier_excess_after_sharedPrime`, `collision_beyond_every_scale`). Elle ne possède
pas la moitié « plafond » : toutes nos identités à deux membres (`S = Σ Tours`, bilan de rencontre avec reste, bilan par contacts)
ont les porteurs dans l'un des membres. Il manque une quantité **du côté des premiers seuls**, égale à la somme, dont la borne se
démontre sans les porteurs ; du côté des premiers seuls nous n'avons que le budget d'une cellule = sa longueur (E446) et Tchebychev,
qui ne donnent pas le plafond (`plafond_premiers_seuls.md`).

## 7. En une phrase

Les Tours disent ce que chaque porteur écrit à chaque rencontre ; le plafond dit ce que la sélection complète des porteurs écrit à
toutes les rencontres. Passer de l'un à l'autre demande soit la sélection (ce qu'on cherche), soit une borne de la somme obtenue du
côté des premiers seuls (ce que la machine d'Alpöge fournit et que nos objets ne fournissent pas). Pour nous, le plafond est une
entrée : acquise par leur théorème, non démontrable par les Tours seules.

## Ce que cela n'enlève pas

La limite existe et vaut partout ; avec elle, notre chaîne ferme Q475 (E524) et la lit à partir du raccord (E526). Le dépassement
d'une paire hors du mot de ligne, la lecture exacte au premier partagé, le test « mots égaux ⟺ ligne » sont à nous. Le rapatriement
des calculs externes, remis à plus tard, porte exactement sur l'entrée de la section 6.
