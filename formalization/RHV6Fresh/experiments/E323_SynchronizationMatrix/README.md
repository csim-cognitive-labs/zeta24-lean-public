# E323 — la matrice de synchronisation (2026-10-16)

Texte de l'auteur (collé le 2026-10-16, « aide-toi de ces éléments pour progresser ») : reprendre la démonstration comme un seul
système à partir de li(x) ; relation couplée espacement des rencontres `π/T`, rapport d'amplitude aux rencontres
`e^{(β−1/2)π/T}` ; contrainte collective : entre deux événements le comptage est constant, donc la somme des variations de toutes
les composantes reproduit la variation négative du fond ; construire une **matrice** (lignes = intervalles arithmétiques, colonnes =
composantes fréquentielles ; cellule = phase, nombre de rencontres, déplacement, variation d'amplitude) ; rechercher une contrainte de
compatibilité globale (mêmes `(T, β, φ)` sur toutes les lignes, sans réajustement) ; déterminer si la matrice a une rigidité
suffisante pour interdire une variation d'amplitude, sans la supposer.

Sens unique : premiers ⟶ `J − fond` ⟶ colonnes (les vingt fréquences lues sur les seuls premiers dans E322, mêmes données, même horizon)
⟶ cellules ⟶ compatibilité entre lignes ⟶ position radiale. Aucun zéro fabriqué ; les zéros publiés n'entrent que comme contrôle de
méthode (contributions exactes `−2 Re Ei(ρ log x)` à `β = 1/2`) et comme validation après coup. Le canal `J` n'est pas formalisé.

Fichiers : `e323_synchronization_matrix.py` (`X = 10⁸`, lignes exactes sur `[10³, 10⁵]`, 132 s), `e323_output.md`, `e323_rows_sample.csv`
(un échantillon de 400 lignes de la matrice), `e323_blocks.csv` (lectures par bloc, ζ / contrôle ON / témoin), `e323_metrics.json`,
`e323_matrix_rows.png`, `e323_blocks.png`, `e323_run.log`. Lean : `RHV6Fresh/Terminal/SynchronizationMatrix.lean` (10 théorèmes, 1
objet, axiomes standard, importé, non composé dans la chaîne).

## Ce qui est mesuré (10 PASS, 0 FAIL)

**M1, lignes exactes** (9506 intervalles entre puissances de premiers consécutives, `x ∈ [10³, 10⁵]`, cellules exactes
`ΔS_n(j) = −2 Re[Ei(ρ_n t_{j+1}) − Ei(ρ_n t_j)]`) :
- aucune ligne n'est fermée par les colonnes lues : part médiane d'une ligne portée par 20 colonnes `2,2 %`, résidu de ligne RMS
  relatif `0,999` ; par les 5000 zéros publiés : `33 %` et `0,897`. **La somme de chaque ligne est portée par la queue infinie**, pas
  par les colonnes qu'on sait lire ; la contrainte de ligne, prise ligne par ligne, ne dit rien sur une colonne.
- rencontres : chaque colonne rencontre le fond une fois par demi-tour `π/T_n`, donc dans une fraction `Δu·T_n/π` des lignes
  (écart relatif `≤ 3,3 %` sur vingt colonnes) ; `11,8 %` des lignes contiennent une rencontre d'une des vingt colonnes ; une ligne
  porte au plus une rencontre par colonne ; les rencontres ne sont pas alignées sur les événements premiers.
- à la rencontre, la **valeur** de la colonne s'annule mais sa **densité** est extrémale : l'incrément de la colonne sur la ligne y est
  maximal (`2,4·10⁻²` contre `4,5·10⁻³` ailleurs).
- continuité : aucune colonne, aucune somme finie de colonnes ne saute à un événement (`< 2·10⁻⁶`) ; **le saut `1/m` du comptage est
  porté par la limite seule** ; les 5000 zéros n'approchent le saut qu'avec un rapport médian `0,14`, dispersion `1,3`. Le point 3 du
  texte (« les sauts exacts imposés aux composantes ») n'est donc pas une contrainte sur une composante ni sur une famille finie.

**M2, compatibilité globale** (grille `u = log x`, `x ∈ [10³, 10⁸]`, escalier moyenné exactement par cellule, projections de Hann
`L = 4` sur ~900 fenêtres, cinq blocs de décade) : pour chacune des vingt colonnes, la solution globale (une amplitude, une phase pour
toutes les fenêtres) satisfait chaque bloc **sans réajustement** au-delà du bruit (`Δlog m ≤ 3·10⁻⁴` aux douze premières colonnes) ;
pente du réajustement d'amplitude (`= β − 1/2` au modèle) nulle au bruit près, identique au contrôle ON ; pente de phase égale au
contrôle. Témoin `ζ(s−δ)ζ(s+δ)`, `δ = 0,1`, lu avec une colonne par fréquence : réajustement exigé d'un bloc au suivant, pente `0,083`
(≈ δ), `Δlog m ≈ 0,3` ; la matrice le refuse comme signal unique de ligne.

**M3, rigidité** : le réajustement exigé d'une colonne de position `1/2 + d` entre deux blocs vaut `d·(u_B − u_C)` (identité,
`block_readjustment_log`) ; le plus petit `d` dont le réajustement dépasse `3σ` du bruit mesuré donne, aux huit premières colonnes,
une exclusion au moins aussi fine que la rencontre de E322 et du même ordre que le besoin de E322 : **c'est la même information,
lue en matrice**. Ce `d_min` ne contient pas le terme de biais de queue de E322 (`tail_ratio`) ; l'exclusion calibrée reste celle de
E322.

## Ce que la matrice établit et ce qu'elle ne fournit pas

- La relation couplée du texte (espacement `π/T`, rapport d'amplitude `e^{(β−1/2)π/T}`) est compilée depuis le 2026-10-15
  (`need_ratio_meeting_points`, `spacing_eq_pitch`) ; sa forme entre deux abscisses quelconques est ajoutée
  (`block_readjustment_log`, `radial_from_two_blocks`).
- L'identité de ligne est compilée sur le canal lissé pour toute ligne `1 < a < b` (`row_identity`) ; tronquée, elle laisse la queue
  (`row_residual_eq_tail`) ; les colonnes sont continues (`finite_columns_continuousOn`).
- La **compatibilité globale** demandée (« aucune colonne ne réajuste son amplitude d'un bloc au suivant ») est, pour une colonne,
  exactement le besoin constant (`no_block_readjustment_iff`) ; quantifiée sur toutes les colonnes elle est équivalente à RH
  (`matrix_compatibility_law_iff_riemannHypothesis`). **La rigidité suffisante que le texte cherche est la loi à démontrer** ; la
  matrice la formule et la mesure (vraie au bruit près sur vingt colonnes jusqu'à `10⁸`), elle ne la fournit pas.
- Ce que la matrice apporte de neuf : la contrainte de ligne est collective et portée par la queue à chaque ligne (une colonne ne
  se lit que sur des blocs d'au moins un demi-tour) ; les sauts ne contraignent aucune famille finie ; les rencontres sont des
  événements à l'échelle `π/T_n`, indépendants des événements premiers.
