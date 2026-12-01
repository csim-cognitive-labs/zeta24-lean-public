#!/usr/bin/env python3
"""E341 PRODUCTEUR (parties V–VI) — identification depuis les seuls événements premiers.

Entrées autorisées : crible, puissances premières, poids, grammaire (fenêtres fermées), et
trois entrées analytiques EXTERNES déclarées, qui ne contiennent aucune position de zéro :
  (E1) bande critique 0 < β < 1 ;
  (E2) majoration explicite de N(T) de Trudgian (2014) ;
  (E3) certificat de COMPTAGE N(28) = 3 (Lean : `arrivals_count_twentyeight`), utilisé pour
       l'ordre du modèle et le terme −Φ(T_c)N(T_c) de la borne ; variante sans (E3) aussi
       calculée (N_lo de Trudgian).
Interdits (vérifiés par noncircularity_check.py) : hauteurs, β, tables et évaluateurs de zéros.

Sorties : producer_out/inverse_*.json, spectrum_*.csv.
"""
import csv
import hashlib
import json
import math
import sys
from pathlib import Path

import numpy as np
from scipy.optimize import least_squares

sys.path.insert(0, str(Path(__file__).resolve().parent))
from spectral_core import Window, complement_bound, prime_power_atoms  # noqa: E402

OUT = Path(__file__).resolve().parent.parent / "producer_out"
T_CUT = 28.0
N_CUT = 3            # (E3) certificat de comptage — aucune hauteur
D_MAX = 0.5          # (E1)
OMEGA = np.arange(0.0, 32.0, 0.01)
BAND = (5.0, T_CUT)
XMAX = 1_100_000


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
    return sorted(omega[i] for i in loc[:k]), loc


def model(win, theta, omega):
    out = np.zeros(len(omega), dtype=complex)
    for j in range(len(theta) // 2):
        out += win.mode(theta[2 * j], theta[2 * j + 1], omega)
    return out


def fit(win, omega, P, T0, free_amp=False):
    sel = (omega > BAND[0]) & (omega < BAND[1])
    om, Pv = omega[sel], P[sel]
    if not free_amp:
        x0 = np.ravel([[t, 0.5 - 0.0] for t in T0])  # β initial = centre de la bande (aucune contrainte)
        x0[1::2] = 0.5

        def res(x):
            r = Pv - model(win, x, om)
            return np.concatenate([r.real, r.imag])
        lb = np.ravel([[t - 2, 0.0] for t in T0]); ub = np.ravel([[t + 2, 1.0] for t in T0])
    else:
        x0 = np.ravel([[t, 0.5, 1.0] for t in T0])

        def res(x):
            r = Pv.copy()
            for j in range(len(T0)):
                r -= x[3 * j + 2] * win.mode(x[3 * j], x[3 * j + 1], om)
            return np.concatenate([r.real, r.imag])
        lb = np.ravel([[t - 2, 0.0, 0.0] for t in T0]); ub = np.ravel([[t + 2, 1.0, 5.0] for t in T0])
    s = least_squares(res, x0, bounds=(lb, ub), xtol=1e-14, ftol=1e-14, gtol=1e-14, max_nfev=20000)
    return s.x, s


def jacobian_at(win, theta, probes, free_amp=False, amps=None):
    """Jacobien réel (parties réelle et imaginaire empilées) des valeurs du modèle aux sondes."""
    h = 1e-6
    p = len(theta)
    def f(x):
        if free_amp:
            v = np.zeros(len(probes), dtype=complex)
            for j in range(p // 3):
                v += x[3 * j + 2] * win.mode(x[3 * j], x[3 * j + 1], probes)
        else:
            v = model(win, x, probes)
        return np.concatenate([v.real, v.imag])
    J = np.empty((2 * len(probes), p))
    for i in range(p):
        e = np.zeros(p); e[i] = h
        J[:, i] = (f(theta + e) - f(theta - e)) / (2 * h)
    return J


def main():
    atoms = prime_power_atoms(XMAX)
    ends = closed_window_ends()
    results = []
    for target in (41, 167, 617, 1997, 10007, 100003, 1000003):
        xb = pick_end(ends, target)
        if xb > XMAX:
            continue
        # choix de K par le producteur : minimise B/∫w aux pics détectés (aucune hauteur connue)
        cands = []
        for K in (2, 3, 4, 5, 6):
            win = Window(2, xb, K)
            P, n_atoms = win.prime_side(atoms, OMEGA)
            peaks, _ = blind_peaks(OMEGA, P, BAND, N_CUT)
            B_pk, norms = complement_bound(win, np.array(peaks), T_CUT, D_MAX, n_cut_exact=N_CUT)
            score = float(np.max(B_pk[:2]) / norms[0])   # deux premiers pics : coupure 28 trop proche du 3e
            # v2 : K admissible seulement s'il résout N_CUT pics séparés d'au moins une demi-largeur de lobe
            lobe = 2 * np.pi * (K + 1) / win.L
            if len(peaks) == N_CUT and min(np.diff(peaks)) > 0.5 * lobe:
                cands.append((score, K, win, P, n_atoms, peaks, B_pk, norms))
        cands.sort(key=lambda c: c[0])
        accepted = None
        for c in cands:
            th, so = fit(c[2], OMEGA, c[3], c[5])
            # v3 : acceptation sans donnée de zéro — T̂ dans la bande d'analyse, β̂ strictement intérieur à ]0, 1[
            if all(BAND[0] < t < BAND[1] for t in th[0::2]) and all(1e-6 < b < 1 - 1e-6 for b in th[1::2]):
                accepted = (c, th, so)
                break
        if accepted is None:
            results.append(dict(window=[2, xb], resolved=False, K_tried=[c[1] for c in cands],
                                note="aucun K ne donne trois modes dans la bande ]5, 28[ : fenêtre trop courte"))
            print(json.dumps(results[-1]))
            continue
        (_, K, win, P, n_atoms, peaks, B_pk, norms), theta, sol = accepted
        probes = theta[0::2]
        B_probe, _ = complement_bound(win, probes, T_CUT, D_MAX, n_cut_exact=N_CUT)
        B_probe_nocount, _ = complement_bound(win, probes, T_CUT, D_MAX, n_cut_exact=None)
        # variante (E3') : certificat HYPOTHÉTIQUE N(30) = 3 (non compilé dans Lean ; coupure plus loin du 3e pic)
        B_probe_30, _ = complement_bound(win, probes, 30.0, D_MAX, n_cut_exact=3)
        J = jacobian_at(win, theta, probes)
        sv = np.linalg.svd(J, compute_uv=False)
        Jinv = np.linalg.inv(J)
        # demi-largeurs linéarisées : |r_k| <= B_k pour chaque sonde (2 composantes réelles chacune)
        Bvec = np.concatenate([B_probe, B_probe])
        half = np.abs(Jinv) @ Bvec
        half30 = np.abs(Jinv) @ np.concatenate([B_probe_30, B_probe_30])
        # amplitude par quantum : |P(T̂_j)| comparé à ∫w (simple), 2∫w (double / paire)
        Pk = np.array([win.prime_side(atoms, np.array([t]))[0][0] for t in probes])
        intw = norms[0]
        # contributions croisées modélisées des autres modes à la sonde j
        others = np.array([model(win, np.delete(theta, [2 * j, 2 * j + 1]), np.array([probes[j]]))[0] for j in range(3)])
        cross = np.abs(others)
        # amplitude isolée du mode j : |P(T̂_j) − Σ_{k≠j} mode_k(T̂_j)| ; quanta : ∫w (simple ON), >= 2∫w (double, paire)
        A_iso = np.abs(Pk - others)
        # modèle à amplitude libre (diagnostic E338)
        thf, _ = fit(win, OMEGA, P, peaks, free_amp=True)
        Jf = jacobian_at(win, thf, np.concatenate([probes, probes + 0.5]), free_amp=True)
        svf = np.linalg.svd(Jf, compute_uv=False)
        sel = (OMEGA > BAND[0]) & (OMEGA < BAND[1])
        resid = np.abs(P - model(win, theta, OMEGA))[sel]
        rec = dict(resolved=True, window=[2, xb], K=K, L=win.L, n_atoms=n_atoms, intw=intw,
                   blind_peaks=peaks, theta_hat=theta.tolist(),
                   T_hat=theta[0::2].tolist(), beta_hat=theta[1::2].tolist(),
                   B_at_probes=B_probe.tolist(), B_at_probes_without_count=B_probe_nocount.tolist(),
                   B_over_intw=(B_probe / intw).tolist(),
                   halfwidth_T=half[0::2].tolist(), halfwidth_beta=half[1::2].tolist(),
                   jacobian_singular_values=sv.tolist(), jacobian_condition=float(sv[0] / sv[-1]),
                   free_amplitude_singular_values=svf.tolist(), free_amplitude_condition=float(svf[0] / svf[-1]),
                   free_amplitude_theta=thf.tolist(),
                   P_at_probes_abs=np.abs(Pk).tolist(), cross_modelled=cross.tolist(),
                   A_isolated=A_iso.tolist(),
                   quantum_simple_margin=((A_iso - intw) / np.maximum(B_probe, 1e-300)).tolist(),
                   quantum_double_margin=((2 * intw - A_iso) / np.maximum(B_probe, 1e-300)).tolist(),
                   B_at_probes_cut30_hypothetical=B_probe_30.tolist(),
                   halfwidth_T_cut30=half30[0::2].tolist(), halfwidth_beta_cut30=half30[1::2].tolist(),
                   residual_band_max=float(resid.max()), fit_cost=float(sol.cost))
        results.append(rec)
        with (OUT / f"spectrum_{xb}.csv").open("w", newline="") as h:
            w = csv.writer(h)
            w.writerow(["omega", "ReP", "ImP", "absP", "abs_model3"])
            M = model(win, theta, OMEGA)
            for i in range(0, len(OMEGA), 4):
                w.writerow([f"{OMEGA[i]:.3f}", P[i].real, P[i].imag, abs(P[i]), abs(M[i])])
        print(json.dumps({k: (np.round(v, 6).tolist() if isinstance(v, list) else v) for k, v in rec.items()
                          if k in ("window", "K", "T_hat", "beta_hat", "B_over_intw", "halfwidth_T", "halfwidth_beta",
                                   "jacobian_condition", "free_amplitude_condition", "quantum_simple_margin",
                                   "quantum_double_margin", "residual_band_max", "halfwidth_beta_cut30")}))
        sys.stdout.flush()
    (OUT / "inverse_results.json").write_text(json.dumps(results, indent=1))
    man = dict(scripts={p.name: hashlib.sha256(p.read_bytes()).hexdigest()
                        for p in Path(__file__).resolve().parent.glob("*.py")},
               inputs=dict(XMAX=XMAX, T_CUT=T_CUT, N_CUT=N_CUT, D_MAX=D_MAX,
                           external=["(E1) 0<beta<1", "(E2) Trudgian 2014 N(T) bound", "(E3) N(28)=3 Lean certificate"]),
               python=sys.version.split()[0], numpy=np.__version__)
    (OUT / "inverse_manifest.json").write_text(json.dumps(man, indent=1))


if __name__ == "__main__":
    main()
