# E215 — fenêtre E158 et interaction collective

Script : `../e215_window_collective.py` (2 s). Sorties : `e215_output.md` (7 PASS, 0 FAIL), `e215_fenetres_brutes.csv` (297 fenêtres ×
7 profondeurs, valeurs SIGNÉES, aucune moyenne : hauteurs, trois premiers partagés, deux écarts et leurs classes mod 6, charge, lectures
individuelles, terme de la paire et du double ON en `M₂`, comptages), `e215_metrics.json`. La paire centrale est HYPOTHÉTIQUE.

Identités exactes testées d'abord, passage par passage : (I1) `log charge = d·(log(M₂/M₁) − log(M₃/M₂))` (`log_charge_eq`, écart
< 1e−12) ; (I2) écart des lectures individuelles `2d·log(q/p)` (`central_amplitude_gap`, < 1e−9) ; (I3) terme de la paire pair en `d`
(`mirrorPairTerm_even`) ; (I4) paire − double ON d'ordre `d²` (rapport médian 0,524 à `½·d²·log²q·|double|`) ; (I5) comptage `ΔN = 4`
pour la paire et pour le double ON, `ΔD = 2` contre `0`.

![fenêtre](e215_fig_fenetre.png)

Gauche : charge signée par fenêtre (`d = 0,1`) ; son signe est celui de la différence seconde des trois premiers (52,2 % positives),
jamais celui de `d`. Milieu : lectures individuelles linéaires en `d`, terme collectif pair. Droite (gros plan) : l'écart collectif
commence à l'ordre `d²`.

## Lecture

La différence d'ordre (individuel linéaire, collectif quadratique) n'est pas une contradiction : le collectif EST la somme des deux
individuels, sans autre identité qui les relie. Chaque fenêtre satisfait (I1)–(I5) pour toute profondeur de la grille ; la sonde E
d'E217 (`False` sur une cellule) reste ouverte avec toutes ces identités en contexte. Le terme linéaire, impair en `d`, vit dans les
lectures d'une Tour isolée ; le canal premier (somme sur tous les membres) ne le contient pas. Une contrainte nouvelle exigerait une
identité analytique indépendante qui lise une Tour isolée depuis les premiers : aucune n'est connue (unicité spectrale = lecture du
pôle, E163). E158_NEW_CONSTRAINT = NOT_PROVED.
