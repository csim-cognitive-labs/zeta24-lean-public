# E334 : reconstruction spectrale inverse depuis les seuls nombres premiers

Entrée unique : les nombres premiers et leurs puissances (crible jusqu'à X = 1e8, 5 761 455 premiers, 5 762 859 atomes).
Sorties : les fréquences τ̂_j, les exposants d'amplitude β̂_j = 1/2 + d̂_j, les phases, les contacts, puis la réinjection dans le champ de comptage.
Les hauteurs publiées (Odlyzko) ne servent qu'à la validation finale (`validate.py`), exécutée après la reconstruction.

Aucun fichier Lean n'est touché. Le nom E333 étant déjà pris, l'expérience porte le nom E334. Elle accompagne le module `Terminal/InversePrimeSpectral.lean` et l'audit `AUDIT_INVERSE_E334_20261018.md`, écrits par une session parallèle ; elle ne les modifie pas.

Exécution : `python3 run_all.py` (≈ 5 min de reconstruction et 1 s de validation ; numpy, scipy, mpmath, matplotlib Agg).

## Cadre exact

- Poids : w(n) = Λ(n)/log n, J0(x) = Σ_{n<x} w(n) + ½ w(x) (demi-saut), F(x) = li(x) − log 2 + ∫_x^∞ dt/(t(t²−1) log t), C = J0 − F.
- En u = log x : les atomes sont en log n, de poids w(n). Le fond vaut dF = (e^u/u − 1/((e^{2u}−1)u)) du.
- **Normalisation corrigée** : A = −(u e^{−u/2}/2)·DC, et non e^{+u/2}. Les atomes de A valent −½ Λ(n) n^{−1/2} δ_{log n}, le fond vaut +½ b(u) du avec b(u) = e^{u/2} − e^{−u/2}/(e^{2u}−1) (le terme correctif absorbe exactement les zéros triviaux). Côté spectral, A = Σ_{T>0} e^{(β−1/2)u} cos(Tu). Le signe et la normalisation sont vérifiés en validation seulement (V0 : écart 1,7·10⁻⁷).
- Transformée testée contre une fenêtre lisse φ :
  N(τ) = ⟨A, φ e^{−iτu}⟩ / (½∫φ) = −[Σ Λ(n) n^{−1/2} φ(log n) e^{−iτ log n} − ∫ b φ e^{−iτu} du] / ∫φ.
  - La somme sur les atomes est **exacte**. Elle est calculée par des blocs de Taylor (`common.taylor_transform`) ; l'écart à la somme directe est de 10⁻¹³ (contrôle A0).
  - Le fond est calculé par Gauss–Legendre.
  - La fenêtre est une gaussienne tronquée à ±5s. Son modèle par pic est exact (forme de Faddeeva, `GaussWindow.Gt`).

## Non-circularité (E334-I)

| Contrôle | Résultat |
|---|---|
| I1 | `common.py` et `reconstruct.py` ne contiennent aucune occurrence de `odlyzko`, `zetazero`, `zeta` ou ζ (recherche textuelle). |
| I2 | Toutes les fonctions `mpmath` dont le nom contient « zeta », plus `siegelz`, `siegeltheta`, `grampoint`, `riemannr` et `primezeta`, sont remplacées par des pièges pendant la reconstruction ; aucune n'est appelée. |
| I3 | Un crochet d'audit Python journalise les fichiers ouverts : aucun fichier de `data/` n'est ouvert pendant la reconstruction. |
| I4 | Les empreintes SHA-256 de la liste des premiers et des sources sont enregistrées dans `results/non_circularity.json`. |

## Résultats par partie

Chaque partie distingue l'**identité** (vraie par construction), la **mesure** (numérique, finie) et ce qui **n'est pas conclu**.

### A : transformée fenêtrée des impulsions (X = 1e8)

- Mesure :
  - 106 composantes sur τ ∈ [8, 247], résidu global 3,5·10⁻⁷.
  - Phase des coefficients |ψ̂| ≈ 1,3·10⁻⁷ et amplitude |m̂ − 1| ≈ 1,5·10⁻⁷ (médianes).
  - d̂ est lu sur la pente de phase en τ, sans imposer m = 1 : |d̂| ≤ 1,4·10⁻⁸ sur les 10 premières, 1,6·10⁻⁸ en médiane.
  - Les paires proches (τ ≈ 185, 221, 231) sont séparées par l'ajustement conjoint ; leur précision se dégrade jusqu'à 10⁻⁵.
  - La fenêtre de Hann redonne les 30 premières positions à 4·10⁻⁴ près.
  - Les sous-fenêtres par décade figurent dans `A_decade_windows.csv`.
- Identité :
  - Contre une fenêtre gaussienne, la formule explicite fait de N(τ) une somme exacte de pics gaussiens centrés en chaque T.
  - La précision de 10⁻⁸ mesure donc la cohérence numérique entre les premiers et cette identité. Ce n'est pas une performance de la méthode.
- Non conclu :
  - Rien au-delà de τ ≈ 247.
  - Une valeur β̂ = 1/2 à 10⁻⁸ près est une mesure finie, pas une preuve.

### B : série de Dirichlet tronquée lissée, sans prolongement (X = 1e7)

- L_X(s) = Σ_{n≤X} Λ(n) n^{−s} φ(log n/log X), avec φ = 1 sur [0, ½] puis une décroissance en cos².
- σ = 0,6 et 0,75 : 37/37 fréquences de A sous 118 retrouvées. L'écart médian vaut 0,028 à σ = 0,6 et 0,055 à σ = 0,75.
- σ = 1 : 3 à 4 pics seulement.
- Le terme de pôle ∫ e^{(1−s)u} φ du est soustrait par quadrature. C'est une version tronquée de la série : elle est conçue pour lire des pics, non pour la précision.

### C : poursuite de modes sur les corrections par écart D_n = C(p_{n+1}) − C(p_n) (X = 1e6)

- **v1, déclarée avant exécution** (tous les écarts p ≥ 11, τ ≤ 120) : ÉCHEC (C1–C3).
  - Les grands écarts en u, pour p petit, replient les hautes fréquences : le premier mode extrait tombe à 111,5, sans correspondance.
  - Seules 4 des 10 premières fréquences de A sont retrouvées, |γ − ½| médian 0,064, cohérence par fenêtres mauvaise.
- **v2, refonte a posteriori, documentée** (p ≥ 1000, τ ≤ 60, amplitude rapportée au centre de fenêtre) :
  - 9 modes sur 10 tombent sur des fréquences de A (écart médian 1,7·10⁻³) ; γ̂ − ½ médian 2·10⁻⁴, a ≈ 2,00 et θ ≈ π, ce qui reproduit la densité −2x^{β−1}cos(T log x)/log x.
  - Le dixième mode est une fusion de la paire 48,005 / 49,774, non résolue (C4 ÉCHEC).
  - La cohérence sur trois fenêtres est bonne pour la plupart des modes, mais l'étendue médiane de τ vaut 0,12 (C6 ÉCHEC).
- Mesure : les dix modes n'expliquent presque rien du RMS par écart (0,797 → 0,797). Chaque D_n porte toutes les fréquences ; voir H et la section 7.

### D : phase du mode brut, contacts, inversion tangentielle (X = 1e6)

- Mesure :
  - La phase θ̂ du mode brut x^ρ/ρ est mesurée sur la transformée de R(u) = e^{−u/2}(ψ(e^u) − e^u + ½ log(1 − e^{−2u})).
  - Les sommes en escalier sont intégrées exactement (primitive K(u, τ) sur une grille de pas 10⁻⁵).
  - La constante log 2π est omise : sa contribution à τ ≥ 14 est inférieure à e^{−170}.
  - L'inversion β = τ̂/tan θ̂ donne |β − ½| ≤ 2,6·10⁻⁵ sur les 10 premières.
- Identités :
  - T = π/log(C+/C−) restitue τ̂ (écart 5·10⁻¹³).
  - Le mode reconstruit touche son enveloppe aux contacts (écart 3·10⁻¹⁶).
- Mesure :
  - Les contacts sont distincts des zéros de la densité.
  - Le décalage −arctan(β/T)/T est vérifié à 4·10⁻⁸ près.
  - |ρ̂| seul ne fixe β qu'à 3·10⁻³ près (sensibilité faible).
- Non conclu : l'inversion restitue l'entrée (θ̂ est arg ρ̂) ; ce n'est pas une contrainte nouvelle.

### E : amplitude par 8 fenêtres successives sur [log 10, log 1e8] (s = 0,6)

- Mesure :
  - Pentes de log|a_jk| en fonction du centre de fenêtre : |d| ≤ 7·10⁻¹⁰ pour les 10 premières fréquences, d'accord avec la pente de phase de la fenêtre pleine.
  - Les phases sont constantes à 2·10⁻⁷ près.
- Collectif ≠ individuel :
  - Le RMS collectif |N_k| vaut 0,80 à 0,93 selon la fenêtre, et ne dit rien d'un coefficient isolé.
  - Le résidu après déconvolution des modes est de l'ordre de 10⁻⁷.
  - La stabilité collective n'est jamais présentée comme une stabilité individuelle.

### G : régularité

- Énoncé :
  - Les sommes finies S_K = −Σ 2 Re Ei(ρ̂ log x) sont C^∞ (la branche est Ei(ρ log x)).
  - La limite C = J0 − F est C^∞ sur chaque écart ouvert et saute de w(p^k) en chaque p^k.
  - A est une mesure (des atomes plus une densité lisse), pas une fonction nulle part dérivable.
  - Aucune affirmation de non-dérivabilité n'est faite ; elle porterait sur un autre objet.
- Mesure sur x ∈ [2,5 ; 60], avec K = 3 → 106 :
  - sup de l'erreur sur les écarts ouverts : 0,21 → 0,07 ;
  - erreur médiane aux événements (valeur au demi-saut) : 0,041 → 0,008 ;
  - dépassement à droite du saut, rapporté au saut : ≈ 0,098 (ordre de Gibbs ≈ 0,09).

### H : réinjection des seuls modes reconstruits (écarts p ≤ 1e5)

RMS du résidu par écart en fonction de K :

| K | 0 | 10 | 106 |
|---|---|---|---|
| RMS | 0,753 | 0,750 | 0,736 |

La corrélation entre D et S_K passe de 0,02 à 0,21. La décroissance est monotone mais faible : 106 modes sont très loin de la résolution requise (section 7).

### J : convergence en X et en longueur de fenêtre

max |τ̂_j(X) − τ̂_j(1e8)| sur les 10 premières :

| X | 1e4 | 1e5 | 1e6 | 1e7 |
|---|---|---|---|---|
| écart | 6,6·10⁻⁵ | 1,1·10⁻⁷ | 1,6·10⁻⁸ | 2,2·10⁻⁸ |

- Le plancher numérique (~10⁻⁸) est atteint dès X = 1e6.
- Le critère J1, déclaré avant exécution, exigeait une amélioration stricte de 1e6 à 1e7 : ÉCHEC, puisque les deux valeurs sont au plancher. J2 (a posteriori) constate le plancher.
- Résolution : la largeur à mi-hauteur en τ vaut 2,355/s, contre 2π/L pour la longueur L de la fenêtre (`fig_J_convergence.png`).

### Section 7 : résolution requise par écart, T_req = π p_n/g_n

Médiane de T_req par décade :

| Décade | 10–100 | 10²–10³ | 10³–10⁴ | 10⁴–10⁵ | 10⁷–10⁸ |
|---|---|---|---|---|---|
| T_req médian | 34 | 274 | 2,2·10³ | 1,8·10⁴ | 1,1·10⁷ |

- Dès 10³, aucun écart n'a un T_req inférieur à la plus haute fréquence reconstruite (247).
- En validation seulement : le nombre de hauteurs publiées sous le T_req médian vaut 122 pour la décade 10²–10³ et 1720 pour 10³–10⁴.
- La résolution d'un écart individuel exige donc des milliers de modes, ce qui explique H.

## Validation (`validate.py`, séparée, exécutée en dernier)

| Contrôle | Résultat |
|---|---|
| V0 | Le N(τ) reconstruit égale la prédiction tirée des hauteurs publiées avec β = ½, à 1,7·10⁻⁷ près (signe et normalisation corrects). |
| V1 | Fréquences retrouvées : 3/3 et 10/10 (erreur max 1,3·10⁻⁸) ; 100/100 (erreur médiane 1,3·10⁻⁸, max 2,9·10⁻⁵ sur une paire proche). |
| V2 | 0 composante parasite ; 0 hauteur manquée sur les 105 publiées de la plage. |
| V3 | β̂ − ½ : max 1,4·10⁻⁸ sur les 10 premières, médiane 1,6·10⁻⁸. |

## Règles respectées

- Aucun zéro fabriqué, aucune configuration hors ligne, aucun remplacement ni insertion.
- Toutes les grandeurs sont des mesures finies (X ≤ 1e8, τ ≤ 250), jamais des preuves.
- Les critères échoués sont conservés au journal (`results/journal.md`) ; les refontes a posteriori sont signalées comme telles.

## Fichiers

- Code : `common.py`, `reconstruct.py`, `validate.py` (seul à lire les hauteurs publiées), `run_all.py`.
- `results/` :
  - données par méthode : `A_*.csv`, `B_peaks.csv`, `C_v1_*.csv`, `C_v2_*.csv`, `D_contacts.csv`, `E_*.csv`, `G_regularity.csv`, `H_reinjection.csv`, `J_convergence.csv`, `res_Treq_by_decade.csv`, `V_frequency_errors.csv` ;
  - synthèses JSON : `reconstruction_summary.json`, `validation_summary.json`, `non_circularity.json`, `checks_*.json` ;
  - `recovered.npz`, `journal.md`, `run_all.log`.
- `figures/` : `fig_A_transform_X1e8.png`, `fig_B_dirichlet.png`, `fig_C_pursuit.png`, `fig_D_contacts.png`, `fig_E_amplitudes.png`, `fig_G_H_regularity_reinjection.png`, `fig_J_convergence.png`, `fig_res_Treq.png`, `fig_V_validation.png`.
