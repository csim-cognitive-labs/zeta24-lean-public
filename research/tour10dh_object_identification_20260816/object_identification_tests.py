"""Tour 10DH — certification adversariale de l'OBJET de provenance.

Objet candidat :  SCALED_PRIME_CHANNEL_RESIDUE
    R_rho(w) = (w - rho) * (-zeta'/zeta)(w)

E1  seuil local : vrai zero  -> |R| -> m(rho) ; non-zero -> 0
E2  controle radialDeform   : Q-ratio continu en d ; R discontinu zero/non-zero
E3  multiplicite synthetique: (w-rho)(-f_m'/f_m) -> -m  pour f_m = (s-rho)^m g(s)
E4  support prime-power     : -zeta'/zeta = sum Lambda(n) n^-s, part p vs p^m (m>=2)
E5  Mellin de psi-x         : -zeta'/zeta(s) = s/(s-1) + s * M_E(s)
E6  Perron rectangle fini   : residu vs 4 bords, zero vs non-zero

Aucune experience ne devient un theoreme. Les verdicts sont des MESURES.
Usage :  ./venv/bin/python object_identification_tests.py
"""

import json
import math
import cmath

import mpmath as mp

mp.mp.dps = 25
OUT = {}


def neg_logderiv_zeta(s):
    s = mp.mpc(s)
    return -mp.zeta(s, derivative=1) / mp.zeta(s)


def scaled_residue(rho, w):
    return (w - rho) * neg_logderiv_zeta(w)


# ---------------------------------------------------------------------------
# E1 — seuil local : zerohood vs simple rayon
# ---------------------------------------------------------------------------
print("E1 ...", flush=True)
ZEROS = [mp.zetazero(k) for k in (1, 2, 3, 5, 10)]
RADII = [mp.mpf("1e-2"), mp.mpf("1e-3"), mp.mpf("1e-4"), mp.mpf("1e-5")]
ANGLES = [2 * mp.pi * k / 8 for k in range(8)]

e1_zeros = []
for rho in ZEROS:
    row = {"gamma": float(rho.imag), "re": float(rho.real), "by_radius": {}}
    for r in RADII:
        vals = [abs(scaled_residue(rho, rho + r * mp.expj(a))) for a in ANGLES]
        row["by_radius"][f"{float(r):.0e}"] = {
            "min": float(min(vals)), "max": float(max(vals)),
            "mean": float(sum(vals) / len(vals)),
        }
    e1_zeros.append(row)

# controle negatif : points NON zeros, memes hauteurs, rayons identiques
CTRL_RE = [mp.mpf("0.4"), mp.mpf("0.5"), mp.mpf("0.6"), mp.mpf("0.8")]
CTRL_T = [mp.mpf("20.0"), mp.mpf("27.0"), mp.mpf("35.5")]   # hauteurs sans zero proche
e1_ctrl = []
for t in CTRL_T:
    for sre in CTRL_RE:
        p0 = mp.mpc(sre, t)
        zval = abs(mp.zeta(p0))
        row = {"re": float(sre), "t": float(t), "abs_zeta": float(zval), "by_radius": {}}
        for r in RADII:
            vals = [abs(scaled_residue(p0, p0 + r * mp.expj(a))) for a in ANGLES]
            row["by_radius"][f"{float(r):.0e}"] = {
                "min": float(min(vals)), "max": float(max(vals)),
                "mean": float(sum(vals) / len(vals)),
            }
        e1_ctrl.append(row)

OUT["E1"] = {"true_zeros": e1_zeros, "non_zero_controls": e1_ctrl}

# ---------------------------------------------------------------------------
# E2 — controle radialDeform : Q-ratio vs scaled residue
#   Q_n(rho) = sigma_n * p_n^(-(rho-1/2)) ; bloc [2,4) : p_2 = 5, p_4 = 11
#   ||Q_4/Q_2|| = (11/5)^(-d),  d = Re rho - 1/2
# ---------------------------------------------------------------------------
print("E2 ...", flush=True)
P_M, P_N = mp.mpf(5), mp.mpf(11)


def q_ratio_norm(rho):
    d = rho.real - mp.mpf("0.5")
    return (P_N / P_M) ** (-d)


gamma1 = ZEROS[0].imag
DEFECTS = [mp.mpf("0.0"), mp.mpf("0.02"), mp.mpf("0.05"), mp.mpf("0.1"),
           mp.mpf("0.2"), mp.mpf("0.3")]
r_probe = mp.mpf("1e-4")
e2 = []
for d in DEFECTS:
    for sgn in ([1] if d == 0 else [-1, 1]):
        pt = mp.mpc(mp.mpf("0.5") + sgn * d, gamma1)
        vals = [abs(scaled_residue(pt, pt + r_probe * mp.expj(a))) for a in ANGLES]
        e2.append({
            "d_signed": float(sgn * d),
            "re": float(pt.real),
            "is_true_zero": bool(d == 0),
            "abs_zeta": float(abs(mp.zeta(pt))),
            "q_ratio_norm": float(q_ratio_norm(pt)),
            "scaled_residue_at_1e-4": float(sum(vals) / len(vals)),
        })
OUT["E2"] = {"gamma": float(gamma1), "block": "[2,4) p_2=5 p_4=11", "rows": e2}

# ---------------------------------------------------------------------------
# E3 — multiplicite synthetique
# ---------------------------------------------------------------------------
print("E3 ...", flush=True)
rho_t = mp.mpc("0.5", "14.0")


def g(s):
    return mp.exp(s / 10) + 2          # g(rho_t) != 0


def f_m(m, s):
    return (s - rho_t) ** m * g(s)


e3 = []
for m in (1, 2, 3, 4):
    row = {"m": m, "by_radius": {}}
    for r in RADII:
        vals = []
        for a in ANGLES:
            w = rho_t + r * mp.expj(a)
            ld = mp.diff(lambda z: f_m(m, z), w) / f_m(m, w)
            vals.append((w - rho_t) * (-ld))
        mean = sum(vals) / len(vals)
        row["by_radius"][f"{float(r):.0e}"] = {
            "mean_re": float(mean.real), "mean_im": float(mean.imag),
            "max_abs_dev_from_-m": float(max(abs(v + m) for v in vals)),
        }
    e3.append(row)
OUT["E3"] = e3

# ---------------------------------------------------------------------------
# E4 — identite du support prime-power sur Re(s) > 1
# ---------------------------------------------------------------------------
print("E4 ...", flush=True)
NMAX = 2_000_000


def primes_upto(n):
    sieve = bytearray([1]) * (n + 1)
    sieve[0:2] = b"\x00\x00"
    i = 2
    while i * i <= n:
        if sieve[i]:
            sieve[i * i:: i] = bytearray(len(sieve[i * i:: i]))
        i += 1
    return [i for i in range(2, n + 1) if sieve[i]]


PRIMES = primes_upto(NMAX)
# (n, Lambda(n), m) pour toute puissance de premier n = p^m <= NMAX
PP = []
for p in PRIMES:
    q, lp, m = p, math.log(p), 1
    while q <= NMAX:
        PP.append((q, lp, m))
        q *= p
        m += 1

E4_POINTS = [mp.mpc("1.5", "0"), mp.mpc("2.0", "0"), mp.mpc("3.0", "0"),
             mp.mpc("1.5", "14.1347"), mp.mpc("2.0", "30.0")]
e4 = []
for s in E4_POINTS:
    sc = complex(s)
    tot_p = 0j
    tot_pp = 0j
    for q, lp, m in PP:
        term = lp * (q ** (-sc))
        if m == 1:
            tot_p += term
        else:
            tot_pp += term
    exact = complex(neg_logderiv_zeta(s))
    trunc = tot_p + tot_pp
    e4.append({
        "s": [float(s.real), float(s.imag)],
        "exact_neg_logderiv": [exact.real, exact.imag],
        "truncated_vonMangoldt_sum": [trunc.real, trunc.imag],
        "abs_error": abs(exact - trunc),
        "rel_error": abs(exact - trunc) / abs(exact),
        "simple_primes_part": [tot_p.real, tot_p.imag],
        "higher_prime_powers_part": [tot_pp.real, tot_pp.imag],
        "higher_power_share_of_modulus": abs(tot_pp) / abs(trunc),
    })
OUT["E4"] = {"N": NMAX, "rows": e4}

# ---------------------------------------------------------------------------
# E5 — Mellin de psi - x, exactement, par morceaux
#   M_E(s) = int_1^X (psi(x)-x) x^(-s-1) dx      (s reel > 1)
#   prediction :  M_E(s) -> (-zeta'/zeta(s))/s - 1/(s-1)
# ---------------------------------------------------------------------------
print("E5 ...", flush=True)
PP_SORTED = sorted((q, lp) for q, lp, _ in PP)


def mellin_psi_minus_x(s, X):
    """Integrale exacte par morceaux (psi est en escalier)."""
    s = mp.mpf(s)
    total = mp.mpf(0)
    psi = mp.mpf(0)
    a = mp.mpf(1)
    for q, lp in PP_SORTED:
        if q > X:
            break
        b = mp.mpf(q)
        # int_a^b psi * x^(-s-1) dx  -  int_a^b x^(-s) dx
        total += psi * (a ** (-s) - b ** (-s)) / s
        total -= (b ** (1 - s) - a ** (1 - s)) / (1 - s)
        psi += mp.mpf(lp)
        a = b
    b = mp.mpf(X)
    total += psi * (a ** (-s) - b ** (-s)) / s
    total -= (b ** (1 - s) - a ** (1 - s)) / (1 - s)
    return total


e5 = []
for sre in ("1.5", "2.0", "3.0"):
    s = mp.mpf(sre)
    predicted = neg_logderiv_zeta(mp.mpc(s, 0)) / s - 1 / (s - 1)
    row = {"s": float(s), "predicted_M_E": float(predicted.real), "by_X": {}}
    for X in (10**3, 10**4, 10**5, 10**6, 2 * 10**6):
        got = mellin_psi_minus_x(s, X)
        row["by_X"][str(X)] = {
            "M_E_truncated": float(got),
            "abs_gap": float(abs(got - predicted.real)),
        }
    e5.append(row)
OUT["E5"] = e5

# ---------------------------------------------------------------------------
# E6 — Perron rectangle fini : residu vs bords, vrai zero vs controle
#   integrande : F(s) = (-zeta'/zeta)(s) * x^s / (s (s+1))     (Perron.f)
#   (1/2 i pi) * contour = somme des residus interieurs
#   au zero rho : residu = -m(rho) * x^rho / (rho (rho+1))
# ---------------------------------------------------------------------------
print("E6 ...", flush=True)
X_PERRON = mp.mpf(100)


def perron_integrand(s):
    return neg_logderiv_zeta(s) * X_PERRON ** s / (s * (s + 1))


def rectangle_edges(sL, sR, T0, T1, f):
    """Retourne les 4 integrales orientees positivement (bas, droite, haut, gauche)."""
    bottom = mp.quad(lambda u: f(mp.mpc(u, T0)), [sL, sR])
    right = mp.quad(lambda v: f(mp.mpc(sR, v)) * 1j, [T0, T1])
    top = -mp.quad(lambda u: f(mp.mpc(u, T1)), [sL, sR])
    left = -mp.quad(lambda v: f(mp.mpc(sL, v)) * 1j, [T0, T1])
    return bottom, right, top, left


def run_rect(name, sL, sR, T0, T1, expected_residues):
    b, r, t, l = rectangle_edges(sL, sR, T0, T1, perron_integrand)
    total = (b + r + t + l) / (2j * mp.pi)
    exp_sum = sum(expected_residues)
    return {
        "name": name,
        "sigma_L": float(sL), "sigma_R": float(sR),
        "T0": float(T0), "T1": float(T1),
        "bottom_edge_abs": float(abs(b / (2 * mp.pi))),
        "right_edge_abs": float(abs(r / (2 * mp.pi))),
        "top_edge_abs": float(abs(t / (2 * mp.pi))),
        "left_edge_abs": float(abs(l / (2 * mp.pi))),
        "vertical_edges_abs": float(abs(r / (2 * mp.pi)) + abs(l / (2 * mp.pi))),
        "horizontal_edges_abs": float(abs(b / (2 * mp.pi)) + abs(t / (2 * mp.pi))),
        "contour_over_2ipi": [float(total.real), float(total.imag)],
        "expected_residue_sum": [float(exp_sum.real), float(exp_sum.imag)],
        "abs_mismatch": float(abs(total - exp_sum)),
    }


rho1 = ZEROS[0]
res_rho1 = -1 * X_PERRON ** rho1 / (rho1 * (rho1 + 1))     # m = 1
e6 = []
# (a) rectangle contenant le VRAI zero rho_1 seul
e6.append(run_rect("true_zero_rho1", mp.mpf("0.2"), mp.mpf("0.8"),
                   mp.mpf("13.6"), mp.mpf("14.6"), [res_rho1]))
# (b) rectangle de CONTROLE, meme largeur, sans aucun zero
e6.append(run_rect("control_no_zero", mp.mpf("0.2"), mp.mpf("0.8"),
                   mp.mpf("18.5"), mp.mpf("19.5"), [mp.mpc(0)]))
# (c) rectangle DECENTRE : bord droit a Re = 2 (region prime-power sure)
e6.append(run_rect("true_zero_rho1_wide", mp.mpf("0.2"), mp.mpf("2.0"),
                   mp.mpf("13.6"), mp.mpf("14.6"), [res_rho1]))

# somme prime-power sur le bord droit sur : (1/2ipi) int_{sR} (sum Lambda(n) n^-s) x^s/(s(s+1)) ds
# = sum_{n<=x} Lambda(n) (1 - n/x)  (noyau de Perron lisse d'ordre 1), controle direct
smooth_psi = sum(lp * (1 - q / float(X_PERRON)) for q, lp in PP_SORTED if q <= float(X_PERRON))
OUT["E6"] = {
    "x": float(X_PERRON),
    "rectangles": e6,
    "smoothed_prime_power_sum": smooth_psi,
    "note": "smoothed_prime_power_sum = sum_{n<=x} Lambda(n)(1-n/x), la cible prime-side du noyau Perron.f",
}

with open("object_identification_tests.out.json", "w") as fh:
    json.dump(OUT, fh, indent=2)
print("done -> object_identification_tests.out.json")
