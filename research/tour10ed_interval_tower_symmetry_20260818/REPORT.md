# Tour 10ED — symétrie de tour et grammaire d'intervalle

Date : 2026-08-18  
Base : `main@3e217262da5d8525374a326d90df96d5df343484` (Tour 10EC)  
Nature : expériences + dérivations exactes sur les objets existants ; aucun théorème RH revendiqué.

## 0. Question

Tour 10EC a montré que six formulations terminales différentes sont toutes des sockets `↔ RH`. Le présent tour remonte avant ces sockets. Il teste l'hypothèse suivante : le mauvais objet est un transport scalaire ou totalisé ; le bon objet doit conserver **les deux extrémités d'un intervalle premier, la grammaire interne orientée de cet intervalle, les deux positions réfléchies d'un vrai zéro, et l'involution qui échange les deux orientations**.

Le tour sépare trois sens de « deux points » :

1. les deux contacts consécutifs du mode `towerMode` de Round26CW ;
2. les deux extrémités `(p_M,p_N)` d'un bloc premier ;
3. les deux directions `tau15/tau51` / deux positions zéro `rho,rho*` du carrier orienté.

Les expériences ci-dessous rejettent l'identification littérale 1 = 2, mais confirment une structure forte au niveau 2+3.

## 1. Données et reproductibilité

Script : `research/tour10ed_interval_tower_symmetry_20260818/run_experiment.py`  
Sortie machine : `research/tour10ed_interval_tower_symmetry_20260818/results.json`

- 20 050 premiers, indexation `p_0=2`, donc `p_2=5`, `p_4=11` ;
- 100 premières hauteurs calculées par `mpmath.zetazero`, même méthode que le manifest certifié du dépôt ;
- seed `20260818` ;
- tolérances seulement pour les tests flottants ; les identités de gaps/états sont vérifiées en arithmétique entière.

## 2. E10ED-1 — la vraie grammaire d'un intervalle est plus riche que son holonomie

Pour `sigma_n in {+1,-1}` et les transitions `tau11,tau15,tau51,tau55`, le dépôt contient déjà le cobord discret et le lift de gap. Le tour les compose **sur un intervalle entier**.

Identités :

```text
count(tau15)-count(tau51) = (sigma_M-sigma_N)/2

p_N-p_M
 = 6 * sum_{n=M}^{N-1} k_n
 + 3 * sum_{n=M}^{N-1} cross_n
 + phi_N-phi_M
```

Donc, sur un retour `sigma_M=sigma_N` :

```text
count(tau15) = count(tau51)
number_of_changes is even
p_N-p_M = 6*sum k_n + 3*number_of_changes
```

Contrôles :

```text
19 997 / 19 997 transitions : lift de gap exact
100 000 / 100 000 intervalles aléatoires : identité agrégée exacte
49 559 / 49 559 retours : nombre de changements pair
49 559 / 49 559 retours : count(tau15)=count(tau51)
```

Cette égalité orientée de **comptage** est un invariant d'intervalle strictement plus fin que `prod(1-2 cross)=1`. Elle ne fixe aucun rayon et n'est pas une prémisse RH.

La compression par l'holonomie détruit énormément d'information. Parmi les retours sur les 20 000 premiers indices :

| transitions | intervalles retour | mots d'état distincts | fraction palindromique |
|---:|---:|---:|---:|
| 2 | 9 808 | 4 | 1.0000 |
| 3 | 9 799 | 8 | 0.4319 |
| 4 | 9 831 | 16 | 0.5074 |
| 5 | 9 942 | 32 | 0.2097 |
| 6 | 9 929 | 64 | 0.2625 |
| 8 | 10 062 | 255 | 0.1322 |
| 10 | 9 963 | 995 | 0.0675 |
| 12 | 9 928 | 3 250 | 0.0318 |

Conclusion : `holonomy=1` ne représente pas « la grammaire entre deux points ». Le mot ordonné, ses gaps relevés, ses deux comptes orientés et sa géométrie doivent être conservés.

## 3. E10ED-2 — observable Chebyshev réellement d'intervalle

Le théorème `primeGapMidpointError_succ_sub` de Round26DF est local. En le télescopant sur `[M,N)` :

```text
E_N-E_M
 = sum_{n=M}^{N-1} ((g_n+g_{n+1})/2 - log p_{n+1}).
```

Le même `E_j` possède dans Round26DF une décomposition zéro `LEFT+RIGHT+REST`. Donc **la différence de deux valeurs** fournit déjà un objet exact à deux extrémités dont le côté premier contient toute la géométrie locale de l'intervalle et dont le côté zéro existe formellement.

Contrôle flottant de l'identité prime-side :

```text
max résidu local sur ~20k positions     = 1.46e-11
max résidu sur 20 000 intervalles       = 1.55e-10
```

Les résidus sont de l'arrondi double ; l'identité Lean sous-jacente est exacte.

**Conséquence de recherche :** la différence `E_N-E_M`, plutôt qu'une seule valeur `p_n` ou le seul ratio `p_N/p_M`, est un candidat naturel pour transporter la grammaire interne vers le côté zéros.

## 4. E10ED-3 — rejet de l'identification littérale des contacts CW aux extrémités premières

Round26CW donne pour deux contacts consécutifs du mode de tour :

```text
Delta u = pi*m/gamma,  m>0.
```

Si les extrémités `[5,11]` étaient littéralement ces deux contacts, il faudrait `gamma*log(11/5)/pi` entier positif.

Sur 100 hauteurs :

```text
exact hits = 0
min distance à un entier positif = 1.081688e-4
médiane = 0.25936
```

Test plus large : pour chaque hauteur, 118 premiers de départ et `m=1..4`, on choisit le premier le plus proche du contact prédit.

```text
vraies hauteurs   : 47 200 paires, return=0.50074, palindrome=0.01392
hauteurs jitterées: 47 200 paires, return=0.50114, palindrome=0.01403
```

Aucun enrichissement grammatical. Verdict :

```text
REJECT: "deux contacts CW = deux premiers rationnels simples".
```

La symétrie de tour peut rester pertinente, mais les points premiers doivent être lus dans un carrier transformé / intervalle / orientation, pas comme zéros littéraux du cosinus.

## 5. E10ED-4 — piste quatre membres / deux gaps : confirmée comme outil d'identification, pas comme cause

Pour quatre hauteurs successives, on garde **deux gaps ordonnés** `g1,g2` et la signature d'échelle

```text
(exp(i*g1*log P), exp(i*g2*log P)).
```

97 fenêtres x 6 cibles = 582 tests ; recherche du plus proche faux premier parmi 19 998 candidats :

| codage | médiane distance au faux plus proche | faux aliases < 1e-5 |
|---|---:|---:|
| un gap | 1.3339e-4 | 30 |
| différence comprimée g2-g1 | 3.0887e-4 | 28 |
| **deux gaps ordonnés** | **9.9904e-3** | **0** |

Le résultat confirme l'expérience pilote de la discussion : conserver deux gaps améliore fortement l'identifiabilité de l'échelle. Il ne donne pas la provenance de la symétrie et reste `SECONDARY_SUPPORTED`.

## 6. E10ED-5 — la forme brute des gaps ne se transporte pas directement

Test de l'hypothèse naïve : une fenêtre de gaps de hauteurs serait une image affine directe d'un intervalle premier palindromique, après normalisation des deux extrémités.

Pour chaque longueur `L=2..6`, comparaison des fenêtres zéro aux formes `Delta log p / total` des retours palindromiques, face à 100 contrôles de même taille tirés parmi tous les intervalles.

```text
L=2 : sélection palindrome 0.00220 ; contrôle 0.00114  -> pire
L=3 : 0.02020 ; contrôle 0.01183                     -> pire
L=4 : 0.03209 ; contrôle 0.02665                     -> pire
L=5 : 0.05416 ; contrôle 0.05024                     -> pire
L=6 : 0.05819 ; contrôle 0.05976                     -> quasi neutre
```

Verdict :

```text
REJECT raw affine gap-shape transport.
```

La transformation doit garder phase/support/amplitude/orientation ; elle n'est pas une simple rescale des gaps.

## 7. E10ED-6 — expérience centrale : symétrie orientée de l'intervalle

Pour un mot d'état palindromique, si l'on code l'orientation d'une transition par

```text
o_r = +1 pour tau15
      -1 pour tau51
       0 sinon,
```

alors **exactement** :

```text
o_{L-1-r} = -o_r.
```

Pour des poids arbitraires `w_r` :

```text
D = sum o_r*w_r
  = 1/2 * sum o_r * (w_r - w_{mirror(r)}).
```

Donc :

```text
w_r = w_mirror(r) pour tout r
=> somme pondérée tau15 = somme pondérée tau51.
```

Ce n'est pas une hypothèse RH ; c'est une identité de symétrie d'intervalle.

Poids testés :

```text
w_r = log(p_r) / sqrt(p_r) * exp(-i*gamma*log p_r)
```

sur 5 805 retours palindromiques avec changement, pour cinq hauteurs :

| gamma | corr(mirror asymmetry, oriented weighted defect) |
|---:|---:|
| 14.1347 | 0.7957 |
| 21.0220 | 0.7981 |
| 49.7738 | 0.8017 |
| 143.1118 | 0.7911 |
| 236.5242 | 0.7661 |

Après **symétrisation exacte des poids par paires miroir**, le résidu maximal `tau15-tau51` tombe à :

```text
3.14e-16.
```

C'est le résultat positif principal du tour : la communauté de facteur / balance orientée n'est pas mystérieuse au niveau combinatoire. Elle apparaît exactement dès que la symétrie de l'intervalle s'étend aux poids transportés. Le verrou scientifique est maintenant de montrer que le vrai carrier de tour fournit cette symétrie de poids **dans la bonne coordonnée**, sans la supposer.

## 8. E10ED-7 — la commutation de la symétrie est exactement discriminante

Avec

```text
S = [[0,1],[1,0]]
T_d = [[0,R^-d],[R^d,0]], R>1,
```

on obtient :

```text
||S T_d - T_d S||_F = sqrt(2) * |R^d - R^-d|.
```

Donc la commutation vaut ssi `d=0`.

Sur le bloc `[5,11]` :

```text
d=+-0.02 -> 0.04460
d=+-0.05 -> 0.11153
d=+-0.10 -> 0.22324
d=+-0.20 -> 0.44787
d=0      -> 0
```

10 000 intervalles aléatoires, `d` non nul : 0 commutation accidentelle.

Lecture : `T^2=I` et le produit réciproque ne suffisent pas ; **la vraie covariance de renversement** est exactement la rigidité discriminante. Cela explique pourquoi la symétrie doit être recherchée en amont comme une commutation/fonctorialité, et non supposée sous forme `orientedFidelity`.

## 9. E10ED-8 — bloc minimal `[5,7,11]`

Sur les retours à deux transitions parmi les 20 000 premiers indices :

```text
(-,+,-) : 3392   = tau51,tau15
(+,-,+) : 3364   = tau15,tau51
(-,-,-) : 1529
(+,+,+) : 1523
```

Le bloc canonique `[5,7,11]` est de type

```text
inert -> split -> inert
 tau51    tau15
```

et les deux orientations partagent le **même premier central scindé 7**.

Le programme 10CV interprète un premier scindé dans `K=Q(sqrt(-3))` comme deux places conjuguées de même norme. Le dépôt n'a cependant pas construit ces deux places comme objets Lean distincts. Hypothèse à tester : le facteur commun recherché pourrait provenir de cette paire conjuguée au-dessus du même premier central. **Ne pas identifier `tau15/tau51` aux deux places sans construire le morphisme.**

## 10. E10ED-9 — la tour transporte réellement toute la grammaire d'intervalle par son support

Round26DO compile :

```text
floor m survives at p_n <=> sigma_n=+1 OR Even(m).
```

Donc :

```text
support_odd(n)  = (1+sigma_n)/2
support_even(n) = 1
sigma_n         = 2*support_odd(n)-1.
```

Expérience exhaustive/Monte Carlo :

```text
19 998 / 19 998 états reconstruits
19 997 / 19 997 transitions tau reconstruites
100 000 / 100 000 mots d'intervalle reconstruits
```

Conclusion forte :

```text
GRAMMAR_IS_TRANSPORTED_BY_TOWER_SUPPORT = CONFIRMED.
```

Mais elle est **transformée par parité d'étage**, pas copiée à l'identique. C'est la formulation correcte à réutiliser dans `M^Z=M`.

## 11. E10ED-10 — rejet de la symétrie miroir brute en `log p`

Une réflexion géométrique exacte d'un intervalle premier dans la coordonnée `u=log p` demanderait

```text
p_{M+r} * p_{N-r} = p_M * p_N
```

pour chaque paire intérieure. Pour des premiers distincts, l'unicité de factorisation interdit cette égalité non triviale.

Contrôle sur 28 038 retours palindromiques de longueurs 2..12 :

```text
exact nontrivial log-mirror intervals = 0.
```

Verdict :

```text
REJECT raw log-p mirror symmetry.
```

La symétrie exacte doit donc vivre dans le **carrier transformé** : paire orientée, places idéales, poids symétrisés, ou autre coordonnée réellement fournie par la tour.

## 12. Réintégration des expériences déjà faites dans la discussion

### Pilot terminal reflection — 2026-08-18

Le rapport conversationnel précédent a testé les signatures vrai-zéro/Perron :

```text
E-P1 ratio reflected scales : pente log-modulus = 2d à ~1e-16
E-P2 determinant reflected two-scale : zéro exactement à d=0
     résidu normalisé ~0.0082,0.0164,0.0410,0.0819,0.1626 pour d=.01,.02,.05,.10,.20
E-P3 1676 retours grammaticaux longueur 2..20 : aucun ne tue le mismatch radial à d=.05
E-P4 1657 retours non triviaux avec poids local signé : aucune cancellation exacte <1e-10
E-P5 deux produits Hermitiens indépendants récupèrent d à ~7e-16 malgré amplitudes complexes arbitraires indépendantes de l'échelle
E-P6 la précision de gamma n'affecte pas le déterminant : le défaut terminal est radial
```

Ces résultats restent valides comme diagnostic terminal : ils disent **où lit-on d**, pas **pourquoi la symétrie prime-side doit être conservée**.

### Pilot phase locale `Delta gamma log p_n`

La version naïve `Delta gamma_n log p_n in 2*pi*Z` avait été testée et rejetée :

```text
médiane distance au multiple entier : ~0.255 tour
médiane même avec quarts de tour     : ~0.060 tour
résultantes circulaires par transition: ~0.05 à 0.14
```

Conclusion maintenue : pas d'appariement local par rang `p_n <-> gamma_n`.

### Pilot quatre membres antérieur

Un premier test 97 fenêtres x 6 échelles avait donné :

```text
single gap median false distance  ~1.24e-4 ; 23 aliases <1e-5
compressed                         ~1.14e-4 ; 40 aliases <1e-5
two ordered gaps                  ~1.06e-3 ; 0 aliases <1e-5
```

E10ED-4 refait le test avec cibles déterministes et donne une séparation encore plus forte (`9.99e-3`, 0 alias). La conclusion est donc robuste qualitativement.

## 13. Hypothèses après expériences

### H-INT-1 — lifted interval grammar (`PRIMARY`)

Le producteur doit conserver avant toute somme :

```text
(p_M,p_N)
+ ordered state word sigma[M..N]
+ ordered transition word
+ lifted gaps k_n
+ tau15/tau51 orientation counts
+ floor-support transformation
+ member/height provenance on zero side.
```

### H-INT-2 — reversal covariance (`PRIMARY`)

La réflexion zéro et le renversement `tau15<->tau51` doivent agir sur **le même carrier** et avec la même normalisation. Forme recherchée : un carré commutatif avant `tsum`, avant `idealNorm`, avant norme seule.

### H-INT-3 — mirror-weight producer (`PRIMARY TESTABLE`)

La règle combinatoire E10ED-6 montre qu'une symétrie de poids par paires miroir produit l'égalité orientée. Il faut identifier la coordonnée réelle où les poids de tour sont ainsi appariés. La coordonnée brute `log p` est exclue par E10ED-10.

### H-INT-4 — split-place common factor (`SECONDARY HIGH VALUE`)

Sur `inert->split->inert`, les deux orientations partagent un même premier scindé. Tester si les deux places conjuguées de ce premier dans `Q(sqrt(-3))`, de même norme, réalisent les deux branches et imposent le facteur commun. Aucun raccourci `tau15=place1`, `tau51=place2` n'est autorisé.

### H-INT-5 — four-member/two-gap (`SECONDARY SUPPORTED`)

Conserver comme outil d'identification de l'échelle et possible lecture `edge-of-edge`; ne pas en faire le producteur principal sans soudure causale avec la grammaire d'intervalle.

### Rejets

```text
literal CW contact = rational prime endpoint        REJECTED
rank p_n <-> gamma_n                                REJECTED
raw normalized zero-gap = prime log-gap shape       REJECTED
raw log-p mirror symmetry                            REJECTED EXACTLY
holonomy=1 alone                                    INSUFFICIENT (10DK + E10ED-1)
six terminal sockets H1..H6                         REFORMULATIONS (10EC)
```

## 14. Prochain test utile — un seul programme, pas six sockets

1. Construire sur papier puis en Lean si possible le **mot grammatical d'intervalle** et prouver explicitement `count tau15 - count tau51 = boundary coboundary`.
2. Composer la différence `primeGapMidpointError N - primeGapMidpointError M` avec la décomposition zéro existante, sans sommer les membres entre eux.
3. Définir la paire orientée prime-side avant `idealNorm` et auditer l'éventuelle perte des deux places scindées.
4. Tester la commutation `prime reversal -> tower transport -> zero reflection` sur ce carrier complet.
5. Seulement si un facteur commun est dérivé d'une symétrie indépendante : le souder à EU/EN puis utiliser la fermeture déjà compilée.

```text
RIEMANN_HYPOTHESIS_PROVED = false
NEW_TERMINAL_SOCKET_CREATED = false
PRIMARY_GAIN = interval grammar + exact oriented-balance mechanism + tower-support transport
```
