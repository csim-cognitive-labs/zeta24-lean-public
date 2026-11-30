"""Tour 10DH — E6b : loi d'echelle en x de chaque terme de bord du rectangle de Perron.

But unique : nommer l'INEGALITE exacte qu'il faudrait obtenir sur les termes de bord
pour que le residu (qui porte l'entier m) devienne dominant.

Rectangle fixe autour du vrai zero rho_1, x croissant.
"""

import json
import mpmath as mp

mp.mp.dps = 20


def nld(s):
    return -mp.zeta(s, derivative=1) / mp.zeta(s)


rho1 = mp.zetazero(1)
SL, SR, T0, T1 = mp.mpf("0.2"), mp.mpf("2.0"), mp.mpf("13.6"), mp.mpf("14.6")

rows = []
for x in (mp.mpf(10), mp.mpf(100), mp.mpf(1000), mp.mpf(10000), mp.mpf(100000)):
    def f(s, x=x):
        return nld(s) * x ** s / (s * (s + 1))

    bottom = mp.quad(lambda u: f(mp.mpc(u, T0)), [SL, SR]) / (2 * mp.pi)
    right = mp.quad(lambda v: f(mp.mpc(SR, v)) * 1j, [T0, T1]) / (2 * mp.pi)
    top = -mp.quad(lambda u: f(mp.mpc(u, T1)), [SL, SR]) / (2 * mp.pi)
    left = -mp.quad(lambda v: f(mp.mpc(SL, v)) * 1j, [T0, T1]) / (2 * mp.pi)
    res = -1 * x ** rho1 / (rho1 * (rho1 + 1))
    rows.append({
        "x": float(x),
        "abs_residue": float(abs(res)),
        "abs_bottom": float(abs(bottom)),
        "abs_right": float(abs(right)),
        "abs_top": float(abs(top)),
        "abs_left": float(abs(left)),
        "abs_horizontal": float(abs(bottom) + abs(top)),
        "residue_over_horizontal": float(abs(res) / (abs(bottom) + abs(top))),
        "residue_over_right": float(abs(res) / abs(right)),
    })
    print(rows[-1], flush=True)

# exposants empiriques d(log |terme|)/d(log x)
import math
exps = {}
for k in ("abs_residue", "abs_bottom", "abs_right", "abs_top", "abs_left"):
    a, b = rows[0], rows[-1]
    exps[k] = (math.log(b[k]) - math.log(a[k])) / (math.log(b["x"]) - math.log(a["x"]))
print("exposants empiriques :", {k: round(v, 4) for k, v in exps.items()})

json.dump({"rows": rows, "empirical_exponents": exps,
           "rectangle": {"sigma_L": float(SL), "sigma_R": float(SR),
                         "T0": float(T0), "T1": float(T1)}},
          open("e6b_edge_scaling.out.json", "w"), indent=2)
