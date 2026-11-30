"""E161 — table de symétrie d'une Tour entière (auteur, 2026-10-03, contre-vérification de LocalFourSectors).

Une seule Tour, tous ses contacts. Tour = terme x^rho/rho, en u = log x ; plan brut et plan ramené à l'échelle sqrt(x).
Trois transformations autour du centre (origine) : opposition centrale, réflexion par l'axe arithmétique (réel, porteur
des contacts), réflexion par l'axe critique (imaginaire). Pour chaque contact k = 0..K : l'image est-elle un point de la
Tour (même module), un contact (sur l'axe), avec quel indice ; l'ordre de lecture arithmétique est-il conservé ; le sens
d'enroulement ; l'image d'un point premier est-elle un point premier. Membres : zêta en ligne (T_1, T_10, T_100) ;
membre hors ligne du monde décalé (1/2 + delta + iT), delta = 0,1.
"""
import os, time
import numpy as np

t0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "e161_tower_symmetry_table_output.md")
Z = np.array([float(l) for l in open(os.path.join(HERE, "data", "odlyzko_zeros1_first5000.txt")) if l.strip()])
out = []; P = lambda s="": out.append(s)

N = 200_000
sv = np.ones(N + 1, bool); sv[:2] = False
for i in range(2, int(N ** .5) + 1):
    if sv[i]: sv[i * i::i] = False
primes = np.nonzero(sv)[0]

def curve(rho, u, scale):
    return np.exp((rho - scale) * u) / rho

P("# E161 — table de symétrie d'une Tour entière")
P()
P("Contacts k = 0..400 ; défaut relatif = |Tour(u') − image| / |image| au point u' donné par la règle d'indice")
P("(centrale k → k+1, arithmétique k → −k, critique k → 1−k) ; 'image sur la Tour' = part des points génériques")
P("(non contacts) dont l'image est un point de la Tour (hors ligne : le module, strictement monotone, impose u' = u).")
P()
P("| membre | plan | transformation | défaut max (règle d'indice) | image sur la Tour | ordre conservé | sens d'enroulement |")
P("|---|---|---|---|---|---|---|")
K = np.arange(0, 401)
for label, rho in [("zêta T_1 (en ligne)", 0.5 + 1j * Z[0]), ("zêta T_10", 0.5 + 1j * Z[9]), ("zêta T_100", 0.5 + 1j * Z[99]),
                   ("monde décalé, 1/2+0,1+iT_1", 0.6 + 1j * Z[0]), ("monde décalé, 1/2+0,1+iT_100", 0.6 + 1j * Z[99])]:
    T, phi = rho.imag, np.angle(rho)
    uk = (phi + K * np.pi) / T
    for plane, sc in (("√x", 0.5), ("brut", 0.0)):
        c = curve(rho, uk, sc)
        d = rho.real - sc
        for name, img, up, order in (
                ("centrale", -c, uk + np.pi / T, "oui"),
                ("axe arithmétique", np.conj(c), 2 * phi / T - uk, "renversé"),
                ("axe critique", -np.conj(c), (2 * phi + np.pi) / T - uk, "renversé")):
            dfx = np.max(np.abs(curve(rho, up, sc) - img) / np.abs(img))
            # existe-t-il u' de même module ? module a e^{d u} strictement monotone si d != 0 -> u' = u, image = point ?
            # points génériques (pas des contacts : un contact est fixe par la réflexion arithmétique, trivialement)
            ug = uk + 0.37 * np.pi / T
            cg = curve(rho, ug, sc)
            ig = {"centrale": -cg, "axe arithmétique": np.conj(cg), "axe critique": -np.conj(cg)}[name]
            if abs(d) < 1e-12:
                on = "oui (tous)"
            else:  # module strictement monotone : seul candidat u' = u
                on = f"{np.mean(np.abs(cg - ig) / np.abs(ig) < 1e-9):.2f}"
            sens = "conservé" if name == "centrale" else "inversé (Tour du conjugué, hauteur −T)"
            P(f"| {label} | {plane} | {name} | {dfx:.2e} | {on} | {order} | {sens} |")
P()
P("## Points premiers : la lecture arithmétique est orientée")
P()
P("Position de Tour (demi-tours) X(q) = (T log q − φ)/π. Centrale : X → X + 1 ; arithmétique : X → −X ; critique : X → 1 − X.")
P("Image d'un premier q ≤ 2·10⁵ : position modulo la période (deux demi-tours) ; part des images à moins de 10⁻³ de la")
P("position d'un premier, contre des positions uniformes. Modulo la période, les positions des premiers sont denses :")
P("aucune des trois images n'est sélectionnée ni exclue par les premiers ; seul l'ordre les distingue.")
P()
P("| membre | transformation | part image ≈ premier | témoin uniforme | ordre des images |")
P("|---|---|---|---|---|")
rng = np.random.default_rng(161)
for label, rho in [("zêta T_1", 0.5 + 1j * Z[0]), ("zêta T_100", 0.5 + 1j * Z[99])]:
    T, phi = rho.imag, np.angle(rho)
    X = (T * np.log(primes) - phi) / np.pi
    fr = np.mod(X, 2.0)  # période d'un tour = 2 demi-tours
    srt = np.sort(fr)
    def near(v):
        i = np.searchsorted(srt, v) % len(srt)
        return np.minimum(np.abs(srt[i] - v), np.abs(srt[i - 1] - v)) < 1e-3
    for name, img in (("centrale", np.mod(X + 1, 2)), ("axe arithmétique", np.mod(-X, 2)), ("axe critique", np.mod(1 - X, 2))):
        base = np.mean(near(rng.uniform(0, 2, len(X))))
        ordr = "conservé" if name == "centrale" else "renversé"
        P(f"| {label} | {name} | {np.mean(near(img)):.3f} | {base:.3f} | {ordr} |")
P()
P(f"Durée : {time.time() - t0:.1f} s")
open(OUT, "w").write("\n".join(out) + "\n"); print("\n".join(out))
