"""Tour 10DA — E1/E2/E3 : le collapse rang-1 des hypotheses operatorielles.

Objet teste : la classe des realisations SCALAIRES d'une isometrie partielle de rang 1,

    T = z * tau,     tau in {tau11, tau15, tau51, tau55},  z in C*.

C'est exactement la classe dans laquelle vivent H2, H3, H4, H8, H9, H10, H11, H12, H13
du document maitre docs/RH_Hypotheses.md, puisque le cote zero ne fournit qu'UN scalaire
par bloc :  z_MN(rho) = exp(-i gamma log r) * r^(-d),  r = p_N/p_M.

Aucune conclusion RH n'est tiree ici. On mesure uniquement la FORCE LOGIQUE des
hypotheses, c'est-a-dire l'ensemble des z qui les satisfont.

Usage :  ./venv/bin/python rank_one_collapse.py
"""

import itertools
import json

import numpy as np

SQ = 1.0 / np.sqrt(2.0)
v = np.array([SQ, SQ])          # canal COMMUN
w = np.array([SQ, -SQ])         # canal DIFFERENTIEL

TAU = {
    "t11": np.outer(v, v),
    "t15": np.outer(w, v),
    "t51": np.outer(v, w),
    "t55": np.outer(w, w),
}
# etats source/cible de chaque transition, dans la base (v, w) = (1, 5)
SRC = {"t11": "1", "t15": "1", "t51": "5", "t55": "5"}
TGT = {"t11": "1", "t15": "5", "t51": "1", "t55": "5"}

OUT = {}


def approx(a, b, tol=1e-12):
    return bool(np.max(np.abs(np.asarray(a) - np.asarray(b))) < tol)


# ----------------------------------------------------------------------------
# E1 — l'algebre finie : rang 1, isometries partielles, norme 1
# ----------------------------------------------------------------------------
e1 = {}
for k, t in TAU.items():
    e1[k] = {
        "rank": int(np.linalg.matrix_rank(t, tol=1e-12)),
        "op_norm": float(np.linalg.norm(t, 2)),
        "partial_isometry (t t* t == t)": approx(t @ t.conj().T @ t, t),
    }
OUT["E1_finite_algebra"] = e1

# ----------------------------------------------------------------------------
# E2 — LE COLLAPSE : pour T = z tau, chaque hypothese ne contraint que |z|
#
# On balaye z sur une grille (module, phase) et on evalue la valeur de verite
# EXACTE de chaque hypothese. Si la colonne "phase libre" est True partout, la
# gate G2 est respectee ; si l'ensemble des modules admissibles est {1}, la
# force logique est exactement d = 0.
# ----------------------------------------------------------------------------
mods = [0.25, 0.5, 0.8, 0.9999999, 1.0, 1.0000001, 1.25, 2.0, 4.0]
phases = [0.0, 0.7, np.pi / 2, 2.4, np.pi, 4.9]
TOL = 1e-6

tests = {}
for name, tau in TAU.items():
    for m, ph in itertools.product(mods, phases):
        z = m * np.exp(1j * ph)
        T = z * tau.astype(complex)
        Ts = T.conj().T
        tau_c = tau.astype(complex)

        rec = {
            # H2 : preservation de l'isometrie partielle
            "H2_TTsT_eq_T": approx(T @ Ts @ T, T, TOL),
            # H3 : contractivite (bloc unique)
            "H3_norm_le_1": bool(np.linalg.norm(T, 2) <= 1.0 + TOL),
            # H8 : defaut de projecteur nul
            "H8_TsT_eq_tausTau": approx(Ts @ T, tau_c.conj().T @ tau_c, TOL),
            # H12 : borne unilaterale avec constante C = 1.5 sur UN bloc
            "H12_norm_le_1p5": bool(np.linalg.norm(T, 2) <= 1.5 + TOL),
            # H13 : rayon spectral de la boucle (transitions t11 / t55 seules
            #       sont composables avec elles-memes)
            "H13_specrad_le_1": bool(
                max(abs(np.linalg.eigvals(T))) <= 1.0 + TOL
            ),
        }
        tests.setdefault(name, []).append(
            {"mod": m, "phase": round(float(ph), 4), **rec}
        )

# resume : pour chaque hypothese, l'ensemble des modules admissibles,
# et si la valeur de verite depend de la phase
summary = {}
for h in ["H2_TTsT_eq_T", "H3_norm_le_1", "H8_TsT_eq_tausTau",
          "H12_norm_le_1p5", "H13_specrad_le_1"]:
    ok_mods, phase_dep = set(), False
    for name, rows in tests.items():
        by_mod = {}
        for r in rows:
            by_mod.setdefault(r["mod"], set()).add(r[h])
        for m, vals in by_mod.items():
            if len(vals) > 1:
                phase_dep = True
            if True in vals:
                ok_mods.add(m)
    summary[h] = {
        "admissible_moduli": sorted(ok_mods),
        "depends_on_phase": phase_dep,
        "PHASE_SAFE": not phase_dep,
    }
OUT["E2_collapse_summary"] = summary

# ----------------------------------------------------------------------------
# E3 — H4 : la forme hermitienne positive definie.
#
# Deux formulations. La naive T* H T = H est VIDE en rang 1 (aucune H > 0 ne la
# satisfait, quel que soit z). La formulation correcte "isometrie partielle"
# restreint aux sous-espaces initial/final :
#
#     <H T x, T x> = <H x, x>   pour x dans le sous-espace initial (dim 1).
#
# Pour tau = |tgt><src| cela donne exactement   |z|^2 h_tgt = h_src,
# avec h_s = <H e_s, e_s>. Donc |z| est un COBORD de la fonction d'etat h :
# H4 == H5 == H13, et une BOUCLE (src == tgt) force |z| = 1.
# ----------------------------------------------------------------------------
rng = np.random.default_rng(20260815)
naive_solvable = False
for _ in range(20000):
    A = rng.normal(size=(2, 2))
    H = A @ A.T + 0.05 * np.eye(2)          # symetrique definie positive
    for name, tau in TAU.items():
        for m in [0.5, 1.0, 2.0]:
            T = (m * np.exp(0.3j)) * tau.astype(complex)
            if approx(T.conj().T @ H.astype(complex) @ T, H, 1e-9):
                naive_solvable = True

# forme restreinte : resolution exacte pour h = (h1, h5) > 0
basis = {"1": v, "5": w}
restricted = {}
for name, tau in TAU.items():
    s, t = SRC[name], TGT[name]
    restricted[name] = {
        "src": s, "tgt": t, "is_loop": s == t,
        "constraint": f"|z|^2 * h_{t} = h_{s}",
        "forces_|z|=1_alone": s == t,
    }
OUT["E3_hermitian"] = {
    "naive_TsHT_eq_H_has_solution_for_any_z": naive_solvable,
    "naive_form_is_VACUOUS_in_rank_one": not naive_solvable,
    "restricted_form_per_transition": restricted,
    "verdict": (
        "H4 restreinte == |z| est un cobord de l'etat (H5) ; une seule BOUCLE "
        "(src == tgt) donne |z| = 1. H4 == H5 == H13 en rang 1."
    ),
}

# ----------------------------------------------------------------------------
# E4 — la boucle existe-t-elle vraiment sur les premiers canoniques ?
#      (G1 : ne pas inventer une boucle absente du chemin canonique)
# ----------------------------------------------------------------------------
def primes(n):
    out, k = [], 2
    while len(out) < n:
        if all(k % q for q in out if q * q <= k):
            out.append(k)
        k += 1
    return out


P = primes(600)
P = [q for q in P if q > 3]              # apres les petits premiers
state = ["1" if q % 6 == 1 else "5" for q in P]
loops = [(i, j) for i in range(len(P)) for j in range(i + 1, min(i + 40, len(P)))
         if state[i] == state[j]]
OUT["E4_loops_on_real_primes"] = {
    "n_primes": len(P),
    "prime_range": [P[0], P[-1]],
    "n_loop_blocks_found": len(loops),
    "first_10_loops": [
        {"M": i, "N": j, "p_M": P[i], "p_N": P[j], "state": state[i],
         "ratio": round(P[j] / P[i], 6)}
        for i, j in loops[:10]
    ],
    "distinct_ratios_in_state_1": len({
        round(P[j] / P[i], 9) for i, j in loops if state[i] == "1"
    }),
}

# ----------------------------------------------------------------------------
# E5 — d-fidelite : le rayon du transport determine d, et reciproquement.
#      Certifie que TOUTE hypothese ecrite sur ||Q|| a pour ensemble de verite
#      un sous-ensemble de l'axe d. Aucune information zeta n'y entre.
# ----------------------------------------------------------------------------
ds = np.linspace(-0.45, 0.45, 91)
r = P[20] / P[3]
radii = r ** (-ds)
OUT["E5_d_faithfulness"] = {
    "ratio_used": round(r, 6),
    "map_d_to_radius_is_injective": bool(len(set(np.round(radii, 12))) == len(ds)),
    "radius_eq_1_iff_d_eq_0": bool(
        np.count_nonzero(np.abs(radii - 1.0) < 1e-12) == 1
        and abs(ds[int(np.argmin(np.abs(radii - 1.0)))]) < 1e-12
    ),
    "note": (
        "twistedTowerCharacter n rho = sigma n * (p n)^(-(rho - 1/2)) est une "
        "forme close elementaire : elle ne contient AUCUNE occurrence de zeta. "
        "Sa norme est p_n^(-d), fonction bijective de d. Toute propriete de "
        "cette famille a donc une valeur de verite calculable depuis d seul."
    ),
}

print(json.dumps(OUT, indent=2, default=str))
