# E345 — Collaboration des cinq premiers zéros sur les 128 premiers écarts premiers (2026-10-20)

Mission de l'auteur intitulée « E304 — Étape clé : découvrir la loi de collaboration harmonieuse et de stabilité du régime
engagé ». Le nom E304 est déjà pris dans le dépôt (théorèmes A et B, `Terminal/GrammaticalRaccordJump.lean`, et
`experiments/e304_grammatical_raccord_probe`) ; l'expérience est numérotée E345. Script `e345_collaboration.py` (31 s),
8 PASS, 0 FAIL, 10 MESURE ; aucun fichier Lean modifié.

## 1. Objets et identités (contrôlées)

- Canal de comptage `J0(x) = Σ_{p^k ≤ x} 1/k` (milieu aux sauts), fond complet `F = li − log 2 + ∫_x^∞ dt/(t(t²−1) log t)`,
  `li` conservé séparément ; `S_i(x) = −2 Re Ei(ρ_i log x)` (branche vérifiée contre mpmath à 1e−10) ; `F_k = F + Σ_{i≤k} S_i`.
- 128 écarts `[p_j, p_{j+1}]`, `p_1 = 2 … p_129 = 727` ; `D_j = 1 + sauts internes − ΔF` sur 128/128 (identité vérifiée).
- `S_i = F_i − F_{i−1}` et `d_{i,j} = S_i(p_{j+1}) − S_i(p_j)` : les deux identités de la mission tiennent sur toute la grille.
- Registre complet : `individual_contributions.csv` (640 lignes : positions au début et à la fin, apport, évolution, somme partielle,
  complément, phase au milieu, enveloppe `2p^{β−1}g/log p`), `cumulative_curves.csv` (6385 abscisses), `prime_corrections.csv`,
  `collaboration_triplets.csv` (384), `contact_alignment.csv` (231 contacts), `spectral_remainder.csv`, `inverse_reconstruction.csv`.

## 2. Collaboration des signes (analyses A–D)

| Mesure | Résultat |
|---|---|
| Signe de `d_{i,j}` prédit par la phase du zéro au milieu de l'écart, `−signe cos(T_i log √(p_j p_{j+1}))` | 623/640 (les 17 autres : écart contenant un zéro de densité) |
| Signatures `(±,±,±,±,±)` distinctes sur 128 écarts | 31 sur 32 possibles ; 73 transitions ; la plus fréquente `+++−+` (11 fois) |
| Association signe / classe d'écart mod 6 (χ², écarts après 3) | aucune : `p` = 0,41 ; 0,44 ; 0,93 ; 0,07 ; 0,84 pour Z1…Z5 |
| Inversions (changements de signe de `d_{i,·}`) | 22, 29, 30, 39, 40 pour Z1…Z5 (croissant avec la fréquence) |
| Amplitude moyenne `|d_{i,j}|` | 0,092 ; 0,086 ; 0,086 ; 0,079 ; 0,076 (hiérarchie ON, `onLine_amplitude_hierarchy`) ; `|d|/enveloppe` ≈ 0,55–0,59 (= ⟨|cos|⟩) |
| Z1 dominant en amplitude | 32/128 écarts seulement : aucune Tour ne domine un écart donné (E264–E290 confirmé) |
| RMS de `D − Σ_{i≤k} d` pour `k = 0…5` | 0,506 → 0,482 → 0,474 → 0,459 → 0,455 → 0,446 (décroissante en moyenne, améliorée sur 65–69 écarts sur 128 à chaque ajout) |
| Signe de `Σ_{i≤5} d` = signe de `D` | 82/128 |

Réponse aux trois questions de la section 4 de la mission : (i) une Tour contribue dans le sens de Z1 ou en sens opposé selon
la valeur de `cos(T_i log x)` sur l'écart, c'est-à-dire selon sa phase propre à cette position ; (ii) l'organisation change
d'un écart à l'autre parce que les cinq phases `T_i log x` avancent à des vitesses différentes (`T_i`), à paramètres fixes ;
(iii) la succession des signatures n'est contrainte par aucune classe d'écart mod 6 (aucune association mesurable) : la
grammaire fixe les abscisses `p_j` où les phases sont lues, pas les signes.

## 3. Triplets et raccordement bilatéral

| Triplet | Signatures les plus fréquentes | signe(Σ₃) = signe(D) | RMS du complément hors triplet |
|---|---|---|---|
| Z1Z2Z3 | `+++` 24, `−−−` 19, `++−` 18, `−++` 17 | 80/128 | 0,459 |
| Z2Z3Z4 | `+++` 21, `++−` 20, `+−+` 19, `−−+` 18 | 75/128 | 0,474 |
| Z3Z4Z5 | `−+−` 22, `+−+` 21, `++−` 19, `−−+` 17 | 75/128 | 0,477 |

Question du zéro central : la configuration observée (par exemple Z2 `+`, Z3 `−`, Z4 `+`) est entièrement une conséquence des
trois couples `(β, T)` déjà fixés et des bornes de l'écart (`prime_gap_contributions_determine_point`, identité `gapTerm`). Aucune
relation entre `d_{i−1,j}`, `d_{i,j}` et `d_{i+1,j}` n'apparaît qui ne soit pas déjà cette dépendance : le « raccordement
bilatéral » est compatible avec les observations (il est vrai par identité), il n'est pas nécessaire au sens de la mission
(aucune contrainte entre voisins indépendante des paramètres n'a été trouvée). Le complément hors triplet (≈ 0,46–0,48 RMS)
est du même ordre que `D` lui-même (0,506) : aucun triplet ne porte un écart.

## 4. Contacts synchronisés aux écarts

- `log C_k − log Z_k = −arctan(β/T)/T` vérifié sur 231/231 couples (`contact_vs_densitySignChange`) ; `C_k` et le zéro de densité
  `Z_k` (extremum de `S_i`) tombent dans le même écart 228/231 fois (décalage ≈ 1/(2T²)).
- Un contact de phase n'est pas un changement de signe de la contribution : changement de signe de `d_{i,·}` à l'écart de `Z_k`
  142/231, à l'écart de `C_k` 139/231. Le signe de `d_{i,j}` est fixé par la phase au milieu, pas par le passage d'un contact.
- Emboîtement `C_k(Z_{i+1}) < C_k(Z_i)` pour tout `k ≥ 1` entre Tours ON consécutives : 0 défaut (`windingNested_of_onLine`).
- Les limites compilées (plancher `1 < C_k`, emboîtement, anneaux ON) ne contraignent pas l'organisation des signes : elles
  sont des fonctions de la hauteur (et de `λ`, lecture aveugle dès `|β − 1/2| ≤ εT²`, `ContactSensitivity`).

## 5. Complément spectral (jamais déclaré nul)

RMS de `D − Σ_{i≤N} d` : N = 5 : 0,446 ; 10 : 0,410 ; 50 : 0,271 ; 300 : 0,105 ; 1000 : 0,0375 ; 5000 : 0,0111. La reconstruction
exacte est portée par la somme infinie ; cinq zéros n'expliquent que 12 % de la variance de `D` ; aucune somme finie ne porte
un saut.

## 6. Stratégie inverse (passages 2–5, premiers seuls, paramètres masqués)

Données du producteur : niveaux `J0 − F` en trois points intérieurs de chacun des 128 écarts, fond, grammaire ; aucune hauteur,
aucun `β`, aucun comptage, aucune coupure (méthode E343 : amplitude fixée par `(T, β)`, écarts consécutifs, poids de quadrature,
balayage sans sous-échantillonnage).

| Passage | Résultat |
|---|---|
| Balayage aveugle à un mode | pics de réduction à T = 14,12 ; 25,00 ; 21,04 ; 30,44 ; 40,88 ; 32,92 ; 56,52 ; 37,56 (hauteurs de zêta, dans l'ordre du poids) |
| Prolongement K = 1…5, tous masqués | T̂ = 14,1296 ; 21,0118 ; 25,0193 ; 30,4217 ; 32,9294 (erreurs 5e−3 … 1e−2) ; β̂ = 0,508 ; 0,520 ; 0,526 ; 0,536 ; 0,545 |
| Unicité | un seul minimum à 1 % près à chaque stade (9 départs) ; profil en `β` à `T` libre : minimum en 0,5 pour les 5 modes, mais PLAT (coût 0,123 en 0,5 contre 0,126 en 0,4 et 0,130 en 0,3) |
| Continuation engagée (Z1…Zk exacts, Z_{k+1} masqué) | 4/4 retrouvés : T̂ = 21,015 ; 25,009 ; 30,438 ; 32,925 ; β̂ = 0,526 ; 0,523 ; 0,505 ; 0,539 |
| Contacts depuis les contributions reconstruites (extrema → T, enveloppe → β, puis C_k ; vrais contacts jamais injectés) | max `|Δlog C_k|` contre les contacts certifiés = 3,1e−3 (27 à 62 contacts par Tour) |
| Validation sur les écarts 129–256 | RMS(Σd̂ − Σd) = 0,032 pour RMS(Σd) = 0,115 ; mais RMS(D − Σd̂) = 0,79 ≈ RMS(D) = 0,77 : cinq zéros ne prédisent pas les corrections d'autres écarts |

Lecture : 128 écarts (horizon logarithmique 5,9) suffisent à ENGENDRER les cinq fréquences et à retrouver les contributions et
leurs contacts ; l'amplitude (`β`) est faiblement déterminée à cet horizon (biais croissant avec le rang, profil plat), ce que
E343 (9486 écarts, β̂ à 5e−3) et E334/E321 (X = 10⁸) resserrent. C'est une identification (unicité spectrale compilée), pas une
contrainte : aucune régularité « découverte » n'a été nécessaire, la formule explicite seule porte la reconstruction.

## 7. Confrontation ON/OFF (section 9) — configurations HYPOTHÉTIQUES, jamais un énoncé sur zêta

Remplacement du zéro central Z3 par `0,3 + 25,71 i` (hauteur à plus de 0,05 de toute hauteur publiée, aucune hauteur ON employée)
puis par la paire `0,3 ± … / 0,7 + 25,71 i` ; les corrections premières et le complément authentique sont conservés.

| Scénario | RMS du défaut par écart (hors complément authentique) | max | Emboîtement `C_k(Z4) < C_k(central) < C_k(Z2)` | `λ` |
|---|---|---|---|---|
| ON–ON–ON | 0 | 0 | dès k = 1 | 1 |
| ON–OFF–ON | 0,147 | 0,462 | dès k = 1 | 1,0003 |
| ON–OFF–miroir OFF | 0,420 | 1,254 | dès k = 1 (les deux membres) | 1,0003 / 0,9997 |

- Le défaut est celui d'un REMPLACEMENT (`replacement_not_reconstruct`, compilé) : il n'exclut pas une paire OFF authentique,
  conformément à la distinction de la mission et à la règle de l'auteur (2026-10-15).
- Les bornes de contacts ne séparent rien : la translation d'un membre à `β = 0,3`, `T ≈ 25,7` est `log λ = 3e−4`, l'emboîtement
  tient dès `k = 1` dans tous les scénarios. Aucune incompatibilité « corrections premières + contributions + bornes de contacts »
  n'apparaît sans supposer le remplacement.
- À famille finie, le défaut de remplacement (0,147) est plus petit que le complément authentique des cinq zéros (0,446) : il n'est
  lisible qu'une fois le complément connu (5000 zéros : 0,011), c'est-à-dire contre la reconstruction exacte, jamais contre les
  contacts ni contre la grammaire.

## 8. Propriété candidate et statut scientifique

- Propriété observée et expliquée : `d_{i,j}` est fixé par `(β_i, T_i)` et les bornes de l'écart ; son signe est celui de
  `−cos(T_i log x)` au milieu ; la « collaboration » est l'interférence des phases ; la grammaire mod 6 n'y entre pas ; cinq
  fréquences et leurs contacts se retrouvent depuis 128 corrections exactes (identification).
- Rigidité de la collaboration (encadré §12 de la mission) : la seule rigidité démontrée est l'unicité spectrale (`no_intruder`,
  `recovers_member`, `authentic_weight_rigid`, `replacement_not_reconstruct`), qui fixe la famille et ses multiplicités, pas sa
  position. Aucune loi de raccordement bilatéral indépendante des paramètres n'a été découverte ; les formes quantifiées
  (« besoin constant », « amplitude stable », « aucun passage de même hauteur ») sont ⟺ RH (compilé).
- Stabilité du régime : NON établie ; l'expérience ne fournit pas de propriété intermédiaire entre la stabilité collective
  (identité) et la stabilité du régime (but `:854`, `⊢ False`). But du build inchangé.

## 9. Contre-exemples et bornes de la mesure

- Scénario ON–ON–ON avec un zéro ON déplacé (E309, E321) : même nature de défaut qu'un OFF ; le défaut ne lit pas la position
  radiale, il lit le remplacement.
- Horizon : 128 écarts donnent `β̂` à 5e−2 ; une lecture de `β` à cette précision ne sépare pas 0,45 de 0,5 (sensibilité `1/T²`).
- La prédiction des corrections d'écarts non vus par cinq zéros échoue (RMS 0,79 contre 0,77) : aucune « loi des cinq premiers »
  ne remplace la somme infinie.

## 10. Règles tirées

- Ne pas présenter l'organisation des signes comme une loi de collaboration : c'est la lecture des phases `T_i log x` aux abscisses
  premières ; ne pas chercher sa cause dans la grammaire mod 6.
- Ne pas présenter la reconstruction des cinq couples depuis 128 écarts comme une contrainte (identification, horizon fini).
- Ne pas présenter le défaut d'un remplacement comme une exclusion d'une paire OFF authentique ; les bornes de contacts sont
  aveugles à `λ − 1 ≈ 3e−4`.
