#!/usr/bin/env python3
"""E342-A PRODUCTEUR — inversion aveugle premiers → trois couples (T, β).

Entrées autorisées : crible, puissances premières, poids Λ, fenêtres grammaticales fermées (grammar_windows.py),
fond analytique de la formule explicite, et entrées EXTERNES déclarées sans position de zéro :
  (E1) bande 0 < β < 1 ;
  (E2) majoration de N(T) de Trudgian (2014) ;
  (E3) comptage Lean : N(28) = 3 (`arrivals_count_twentyeight`) ; N(30) = 3 (`E342.zeroCountThirty_eq_three`,
       certificat généré ZetaBox30, compilé dans cette livraison).
Aucune hauteur, aucun β, aucune table de zéros (contrôlé par noncircularity_check.py).

Différences avec E341 :
  - horizons demandés : [2,41], [2,167], [2,617], [2,10067], [2,100019], [2,999959] ;
  - deux coupures certifiées (28 et 30) ;
  - encadrement NON LINÉAIRE de l'ensemble admissible
        Adm = {θ : ∀ω ∈ sondes, |P(ω) − M_θ(ω)| <= B(ω)}
    (P calculé depuis les premiers, B borne du complément) : extrémisation de chaque coordonnée sous contrainte, par
    optimisation locale à départs multiples. NUMÉRIQUE, NON CERTIFIÉ (pas d'arithmétique d'intervalles).
Usage : python3 inverse_e342.py CUT   (CUT ∈ {28, 30})
"""
import csv
import hashlib
import json
import math
import sys
from pathlib import Path

import numpy as np
from scipy.optimize import least_squares, minimize

sys.path.insert(0, str(Path(__file__).resolve().parent))
from spectral_core import Window, complement_bound, prime_power_atoms  # noqa: E402

OUT = Path(__file__).resolve().parent.parent / "producer_out"
T_CUT = float(sys.argv[1]) if len(sys.argv) > 1 else 30.0
N_CUT = 3
D_MAX = 0.5
OMEGA = np.arange(0.0, 32.0, 0.01)
BAND = (5.0, T_CUT)
XMAX = 1_100_000
TARGETS = (41, 167, 617, 10067, 100019, 999959)
PROBE = np.arange(BAND[0] + 0.05, BAND[1], 0.1)      # sondes de l'ensemble admissible


def closed_window_ends():
    ends = [5]
    with (OUT / "minimal_closed_windows.csv").open() as h:
        for r in csv.DictReader(h):
            ends.append(int(r["p_end"]))
    return ends


def pick_end(ends, target):
    return min(ends, key=lambda e: abs(math.log(e) - math.log(target)))


def blind_peaks(omega, P, band, k):
    a = np.abs(P)
    sel = np.where((omega > band[0]) & (omega < band[1]))[0]
    loc = [i for i in sel[1:-1] if a[i] >= a[i - 1] and a[i] >= a[i + 1]]
    loc.sort(key=lambda i: -a[i])
    return sorted(omega[i] for i in loc[:k])


def model(win, theta, omega):
    out = np.zeros(len(omega), dtype=complex)
    for j in range(len(theta) // 2):
        out += win.mode(theta[2 * j], theta[2 * j + 1], omega)
    return out


def fit(win, omega, P, T0):
    sel = (omega > BAND[0]) & (omega < BAND[1])
    om, Pv = omega[sel], P[sel]
    x0 = np.ravel([[t, 0.5] for t in T0])          # départ au centre de la bande (aucune contrainte)

    def res(x):
        r = Pv - model(win, x, om)
        return np.concatenate([r.real, r.imag])
    lb = np.ravel([[t - 2, 0.0] for t in T0]); ub = np.ravel([[t + 2, 1.0] for t in T0])
    s = least_squares(res, x0, bounds=(lb, ub), xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=20000)
    return s.x, s


def jacobian_at(win, theta, probes):
    h = 1e-6
    p = len(theta)

    def f(x):
        v = model(win, x, probes)
        return np.concatenate([v.real, v.imag])
    J = np.empty((2 * len(probes), p))
    for i in range(p):
        e = np.zeros(p); e[i] = h
        J[:, i] = (f(theta + e) - f(theta - e)) / (2 * h)
    return J


def admissible_box(win, theta, Pp, Bp, lin_half):
    """Bornes de chaque coordonnée sur Adm ∩ {T ∈ [0, T_CUT], β ∈ [0, 1]}, par extrémisation sous contrainte
    g(θ) = B(ω) − |P(ω) − M_θ(ω)| >= 0 en toute sonde (SLSQP, départs multiples). Numérique, non certifié."""
    rng = np.random.default_rng(12345)
    bounds = [(0.0, T_CUT) if i % 2 == 0 else (0.0, 1.0) for i in range(len(theta))]

    def cons(x):
        return Bp - np.abs(Pp - model(win, x, PROBE))

    feasible0 = bool(np.all(cons(theta) >= 0))
    box = np.zeros((len(theta), 2))
    for i in range(len(theta)):
        for s, col in ((+1, 1), (-1, 0)):
            best = theta[i]
            starts = [theta.copy()]
            for _ in range(6):
                starts.append(np.clip(theta + rng.normal(0, 1, len(theta)) * np.maximum(lin_half, 1e-6),
                                      [b[0] for b in bounds], [b[1] for b in bounds]))
            for x0 in starts:
                r = minimize(lambda x: -s * x[i], x0, method="SLSQP", bounds=bounds,
                             constraints=[dict(type="ineq", fun=cons)], options=dict(maxiter=300, ftol=1e-14))
                if r.success or np.all(cons(r.x) >= -1e-9):
                    if np.all(cons(r.x) >= -1e-9):
                        best = max(best, r.x[i]) if s > 0 else min(best, r.x[i])
            box[i, col] = best
    return box, feasible0


def main():
    atoms = prime_power_atoms(XMAX)
    ends = closed_window_ends()
    results = []
    for target in TARGETS:
        xb = pick_end(ends, target)
        cands = []
        for K in (2, 3, 4, 5, 6):
            win = Window(2, xb, K)
            P, n_atoms = win.prime_side(atoms, OMEGA)
            peaks = blind_peaks(OMEGA, P, BAND, N_CUT)
            B_pk, norms = complement_bound(win, np.array(peaks), T_CUT, D_MAX, n_cut_exact=N_CUT)
            score = float(np.max(B_pk[:2]) / norms[0])
            lobe = 2 * np.pi * (K + 1) / win.L
            if len(peaks) == N_CUT and min(np.diff(peaks)) > 0.5 * lobe:
                cands.append((score, K, win, P, n_atoms, peaks))
        cands.sort(key=lambda c: c[0])
        accepted = None
        for c in cands:
            th, so = fit(c[2], OMEGA, c[3], c[5])
            if all(BAND[0] < t < BAND[1] for t in th[0::2]) and all(1e-6 < b < 1 - 1e-6 for b in th[1::2]):
                accepted = (c, th, so)
                break
        if accepted is None:
            results.append(dict(window=[2, xb], cut=T_CUT, resolved=False, K_tried=[c[1] for c in cands]))
            print(json.dumps(results[-1])); sys.stdout.flush()
            continue
        (_, K, win, P, n_atoms, peaks), theta, sol = accepted
        probes = theta[0::2]
        B_probe, norms = complement_bound(win, probes, T_CUT, D_MAX, n_cut_exact=N_CUT)
        intw = norms[0]
        J = jacobian_at(win, theta, probes)
        sv = np.linalg.svd(J, compute_uv=False)
        lin_half = np.abs(np.linalg.inv(J)) @ np.concatenate([B_probe, B_probe])
        # ensemble admissible sur la grille de sondes
        Pp, _ = win.prime_side(atoms, PROBE)
        Bp, _ = complement_bound(win, PROBE, T_CUT, D_MAX, n_cut_exact=N_CUT)
        box, feas = admissible_box(win, theta, Pp, Bp, lin_half)
        T_int = [[float(box[2 * j, 0]), float(box[2 * j, 1])] for j in range(3)]
        b_int = [[float(box[2 * j + 1, 0]), float(box[2 * j + 1, 1])] for j in range(3)]
        disjoint = all(T_int[j][1] < T_int[j + 1][0] for j in range(2))
        Pk = win.prime_side(atoms, probes)[0]
        others = np.array([model(win, np.delete(theta, [2 * j, 2 * j + 1]), np.array([probes[j]]))[0]
                           for j in range(3)])
        A_iso = np.abs(Pk - others)
        rec = dict(resolved=True, window=[2, xb], cut=T_CUT, K=K, L=win.L, n_atoms=n_atoms, intw=intw,
                   blind_peaks=[float(x) for x in peaks], T_hat=theta[0::2].tolist(), beta_hat=theta[1::2].tolist(),
                   fit_cost=float(sol.cost), B_at_probes=B_probe.tolist(), B_over_intw=(B_probe / intw).tolist(),
                   halfwidth_T_lin=lin_half[0::2].tolist(), halfwidth_beta_lin=lin_half[1::2].tolist(),
                   jacobian_condition=float(sv[0] / sv[-1]),
                   fit_admissible=feas, T_interval_adm=T_int, beta_interval_adm=b_int, T_intervals_disjoint=disjoint,
                   A_isolated_over_quantum=(A_iso / intw).tolist(),
                   quantum_double_margin=((2 * intw - A_iso) / B_probe).tolist())
        results.append(rec)
        with (OUT / f"spectrum_cut{int(T_CUT)}_{xb}.csv").open("w", newline="") as h:
            w = csv.writer(h)
            w.writerow(["omega", "ReP", "ImP", "absP", "abs_model3"])
            M = model(win, theta, OMEGA)
            for i in range(0, len(OMEGA), 4):
                w.writerow([f"{OMEGA[i]:.3f}", P[i].real, P[i].imag, abs(P[i]), abs(M[i])])
        print(json.dumps({k: (np.round(v, 10).tolist() if isinstance(v, list) else v) for k, v in rec.items()
                          if k in ("window", "cut", "K", "T_hat", "beta_hat", "B_over_intw", "halfwidth_T_lin",
                                   "fit_admissible", "T_interval_adm", "beta_interval_adm", "T_intervals_disjoint")}))
        sys.stdout.flush()
    (OUT / f"inverse_results_cut{int(T_CUT)}.json").write_text(json.dumps(results, indent=1))
    man = dict(scripts={p.name: hashlib.sha256(p.read_bytes()).hexdigest()
                        for p in Path(__file__).resolve().parent.glob("*.py")},
               inputs=dict(XMAX=XMAX, T_CUT=T_CUT, N_CUT=N_CUT, D_MAX=D_MAX, TARGETS=TARGETS,
                           external=["(E1) 0<beta<1", "(E2) Trudgian 2014 N(T) bound",
                                     "(E3) N(28)=3 / N(30)=3 Lean certificates"]),
               python=sys.version.split()[0], numpy=np.__version__)
    (OUT / f"inverse_manifest_cut{int(T_CUT)}.json").write_text(json.dumps(man, indent=1))


if __name__ == "__main__":
    main()
