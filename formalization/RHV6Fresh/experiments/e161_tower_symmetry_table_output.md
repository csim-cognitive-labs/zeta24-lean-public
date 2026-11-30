# E161 — table de symétrie d'une Tour entière

Contacts k = 0..400 ; défaut relatif = |Tour(u') − image| / |image| au point u' donné par la règle d'indice
(centrale k → k+1, arithmétique k → −k, critique k → 1−k) ; 'image sur la Tour' = part des points génériques
(non contacts) dont l'image est un point de la Tour (hors ligne : le module, strictement monotone, impose u' = u).

| membre | plan | transformation | défaut max (règle d'indice) | image sur la Tour | ordre conservé | sens d'enroulement |
|---|---|---|---|---|---|---|
| zêta T_1 (en ligne) | √x | centrale | 1.24e-13 | oui (tous) | oui | conservé |
| zêta T_1 (en ligne) | √x | axe arithmétique | 2.01e-13 | oui (tous) | renversé | inversé (Tour du conjugué, hauteur −T) |
| zêta T_1 (en ligne) | √x | axe critique | 1.30e-13 | oui (tous) | renversé | inversé (Tour du conjugué, hauteur −T) |
| zêta T_1 (en ligne) | brut | centrale | 1.18e-01 | 0.00 | oui | conservé |
| zêta T_1 (en ligne) | brut | axe arithmétique | 1.00e+00 | 0.00 | renversé | inversé (Tour du conjugué, hauteur −T) |
| zêta T_1 (en ligne) | brut | axe critique | 1.00e+00 | 0.00 | renversé | inversé (Tour du conjugué, hauteur −T) |
| zêta T_10 | √x | centrale | 1.24e-13 | oui (tous) | oui | conservé |
| zêta T_10 | √x | axe arithmétique | 1.39e-13 | oui (tous) | renversé | inversé (Tour du conjugué, hauteur −T) |
| zêta T_10 | √x | axe critique | 1.91e-13 | oui (tous) | renversé | inversé (Tour du conjugué, hauteur −T) |
| zêta T_10 | brut | centrale | 3.21e-02 | 0.00 | oui | conservé |
| zêta T_10 | brut | axe arithmétique | 1.00e+00 | 0.00 | renversé | inversé (Tour du conjugué, hauteur −T) |
| zêta T_10 | brut | axe critique | 1.00e+00 | 0.00 | renversé | inversé (Tour du conjugué, hauteur −T) |
| zêta T_100 | √x | centrale | 1.24e-13 | oui (tous) | oui | conservé |
| zêta T_100 | √x | axe arithmétique | 1.65e-13 | oui (tous) | renversé | inversé (Tour du conjugué, hauteur −T) |
| zêta T_100 | √x | axe critique | 1.87e-13 | oui (tous) | renversé | inversé (Tour du conjugué, hauteur −T) |
| zêta T_100 | brut | centrale | 6.66e-03 | 0.00 | oui | conservé |
| zêta T_100 | brut | axe arithmétique | 9.95e-01 | 0.00 | renversé | inversé (Tour du conjugué, hauteur −T) |
| zêta T_100 | brut | axe critique | 9.95e-01 | 0.00 | renversé | inversé (Tour du conjugué, hauteur −T) |
| monde décalé, 1/2+0,1+iT_1 | √x | centrale | 2.25e-02 | 0.00 | oui | conservé |
| monde décalé, 1/2+0,1+iT_1 | √x | axe arithmétique | 1.00e+00 | 0.00 | renversé | inversé (Tour du conjugué, hauteur −T) |
| monde décalé, 1/2+0,1+iT_1 | √x | axe critique | 1.00e+00 | 0.00 | renversé | inversé (Tour du conjugué, hauteur −T) |
| monde décalé, 1/2+0,1+iT_1 | brut | centrale | 1.43e-01 | 0.00 | oui | conservé |
| monde décalé, 1/2+0,1+iT_1 | brut | axe arithmétique | 1.00e+00 | 0.00 | renversé | inversé (Tour du conjugué, hauteur −T) |
| monde décalé, 1/2+0,1+iT_1 | brut | axe critique | 1.00e+00 | 0.00 | renversé | inversé (Tour du conjugué, hauteur −T) |
| monde décalé, 1/2+0,1+iT_100 | √x | centrale | 1.33e-03 | 0.00 | oui | conservé |
| monde décalé, 1/2+0,1+iT_100 | √x | axe arithmétique | 6.54e-01 | 0.00 | renversé | inversé (Tour du conjugué, hauteur −T) |
| monde décalé, 1/2+0,1+iT_100 | √x | axe critique | 6.54e-01 | 0.00 | renversé | inversé (Tour du conjugué, hauteur −T) |
| monde décalé, 1/2+0,1+iT_100 | brut | centrale | 8.00e-03 | 0.00 | oui | conservé |
| monde décalé, 1/2+0,1+iT_100 | brut | axe arithmétique | 9.98e-01 | 0.00 | renversé | inversé (Tour du conjugué, hauteur −T) |
| monde décalé, 1/2+0,1+iT_100 | brut | axe critique | 9.98e-01 | 0.00 | renversé | inversé (Tour du conjugué, hauteur −T) |

## Points premiers : la lecture arithmétique est orientée

Position de Tour (demi-tours) X(q) = (T log q − φ)/π. Centrale : X → X + 1 ; arithmétique : X → −X ; critique : X → 1 − X.
Image d'un premier q ≤ 2·10⁵ : position modulo la période (deux demi-tours) ; part des images à moins de 10⁻³ de la
position d'un premier, contre des positions uniformes. Modulo la période, les positions des premiers sont denses :
aucune des trois images n'est sélectionnée ni exclue par les premiers ; seul l'ordre les distingue.

| membre | transformation | part image ≈ premier | témoin uniforme | ordre des images |
|---|---|---|---|---|
| zêta T_1 | centrale | 1.000 | 1.000 | conservé |
| zêta T_1 | axe arithmétique | 1.000 | 1.000 | renversé |
| zêta T_1 | axe critique | 1.000 | 1.000 | renversé |
| zêta T_100 | centrale | 1.000 | 1.000 | conservé |
| zêta T_100 | axe arithmétique | 1.000 | 1.000 | renversé |
| zêta T_100 | axe critique | 1.000 | 1.000 | renversé |

Durée : 0.0 s
