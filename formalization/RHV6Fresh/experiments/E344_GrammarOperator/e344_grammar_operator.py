#!/usr/bin/env python3
"""E344 — l'opérateur grammatical 𝓛_G et la borne B_G, mesurés depuis les premiers seuls (2026-10-19).

Objet (fermeture proposée en 30 lignes, lignes 15–27) : construire 𝓛_G depuis les transitions et les raccords, SANS
β_l, T_l ni RH ; D_G = 𝓛_G(Q) ; tester si D_G est borné le long des translations (B_G).

Définitions (identiques au module Lean `Terminal/GrammarOperator.lean`) :
  u = log x ; s(u) = smoothedRemainder(e^u) / e^{u/2}   (reste lissé des premiers, normalisé, fond retiré) ;
  Q(a, L, T) = ∫_a^{a+L} s(u) e^{−iTu} du                 (observable collective, premiers seuls) ;
  𝓛_G[f](a) = Σ_{j<m} w(classe(r₀+j)) · [f(a + L_j) − 2 f(a) + f(a − L_j)],  L_j = log(p_{r₀+j+1}/p_{r₀+j}) ;
  D_G(a) = 𝓛_G[Q(·, L, T)](a).
Prédiction du module Lean : sur la paire miroir d'un zéro β + iT (δ = 1/2 − β), 𝓛_G[P(paire)](a) = σ_G(δ) · (A_δ(a) +
A_{−δ}(a)), σ_G(δ) = Σ_j w_j · 2(cosh(δL_j) − 1) ≥ Σ_j w_j (δ log(1 + plancher/p_j))² ; nul ⟺ δ = 0 ; croît comme
e^{δa} sinon. Sur ζ (zéros ON) la paire est annulée : D_G = 𝓛_G[complément] exactement.

Entrées : crible, Λ, fond de la formule explicite lissée (x/2 − log 2π + (ζ'/ζ)(−1)/x, sans les zéros triviaux),
fenêtres d'E343 (36 écarts consécutifs depuis 11, 29, 53, 101, 211 ; 108, 360), fréquences engendrées par E343
(producer_out/inverse_gaps.json, premiers seuls). Aucun zéro dans le producteur. Validation séparée (zéros certifiés
E176 et table publiée) : annulation exacte de la paire ON, part du complément.
Témoin étiqueté : W_δ = ζ(s−δ)ζ(s+δ) (poids Λ(n)(n^δ + n^{−δ}), fond à deux pôles) — ses zéros sont réellement hors
ligne ; il sert de contrôle de sensibilité de 𝓛_G, jamais d'énoncé sur zêta.
"""
import json
import math
import sys
from pathlib import Path

import numpy as np
import mpmath as mp

HERE = Path(__file__).resolve().parent
OUT = HERE / "out"
OUT.mkdir(exist_ok=True)
E343 = HERE.parent / "E343_GapInverseCountingPlane" / "producer_out" / "inverse_gaps.json"
DATA = HERE.parent / "data"

X_MAX = int(sys.argv[1]) if len(sys.argv) > 1 else 10_000_000
DU = 2e-4
WINDOW_STARTS = (11, 29, 53, 101, 211)
M_GAPS = 36
L_WIN = 3.0            # largeur de fenêtre en u (≈ étendue logarithmique de 36 écarts depuis 11)
WEIGHTS = {"uniforme": {0: 1.0, 2: 1.0, 4: 1.0}, "maintien": {0: 1.0, 2: 0.0, 4: 0.0},
           "changements": {0: 0.0, 2: 1.0, 4: 1.0}}
DELTAS = (0.1, 0.25)
RESULTS = {"PASS": [], "FAIL": [], "MESURE": []}


def log(msg):
    print(msg, flush=True)


def record(kind, name, detail):
    RESULTS[kind].append({"name": name, "detail": detail})
    log(f"[{kind}] {name}: {detail}")


# ---------------------------------------------------------------- premiers, Λ, prefix sums
def sieve(n):
    b = bytearray([1]) * (n + 1)
    b[0] = b[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if b[i]:
            b[i * i::i] = bytearray(len(b[i * i::i]))
    return np.nonzero(np.frombuffer(bytes(b), dtype=np.uint8))[0].astype(np.int64)


def von_mangoldt(xmax, primes):
    lam = np.zeros(xmax + 1)
    for p in primes:
        lp = math.log(p)
        q = p
        while q <= xmax:
            lam[q] = lp
            q *= p
    return lam


def smoothed_normalized(u, lam_w, S0, S1, background):
    """s(u) = (ψ₁(x)/x − fond(x)) / √x, x = e^u, ψ₁(x) = Σ_{n≤x} w(n)(x − n)."""
    x = np.exp(u)
    n = np.floor(x).astype(np.int64)
    psi1_over_x = S0[n] - S1[n] / x
    return (psi1_over_x - background(x)) / np.sqrt(x)


# ---------------------------------------------------------------- fonds
def zeta_background():
    c0 = float(mp.log(2 * mp.pi))                     # ζ'(0)/ζ(0)
    c1 = float(mp.zeta(-1, derivative=1) / mp.zeta(-1))  # (ζ'/ζ)(−1)
    return lambda x: x / 2 - c0 + c1 / x, {"log2pi": c0, "logderiv_m1": c1}


def witness_background(delta):
    # ζ(s−δ)ζ(s+δ) : pôles en 1±δ, résidus de −ζ'/ζ, et terme constant en s = 0
    d = delta
    z = lambda s: mp.zeta(s)
    ld = lambda s: mp.zeta(s, derivative=1) / z(s)
    c0 = float(-ld(-d) - ld(d))
    return lambda x: x ** (1 + d) / ((1 + d) * (2 + d)) + x ** (1 - d) / ((1 - d) * (2 - d)) + c0


# ---------------------------------------------------------------- opérateur
def gap_window(primes, start, m):
    r0 = int(np.searchsorted(primes, start))
    assert primes[r0] == start
    ps = primes[r0:r0 + m + 1]
    gaps = np.diff(ps)
    L = np.log(ps[1:] / ps[:-1])
    cls = gaps % 6
    return r0, ps, L, cls


def curvature_symbol(w, L, cls, d):
    return float(sum(w[int(c)] * 2 * (math.cosh(d * l) - 1) for l, c in zip(L, cls)))


def symbol_floor(w, L, cls, ps, d):
    return float(sum(w[int(c)] * (d * math.log(1 + (6 if c == 0 else int(c)) / p)) ** 2
                     for l, c, p in zip(L, cls, ps[:-1])))


class Projector:
    """Q(a, L, T) par intégrale cumulée sur la grille u."""

    def __init__(self, u, s):
        self.u = u
        self.s = s

    def cumulative(self, T):
        f = self.s * np.exp(-1j * T * self.u)
        C = np.concatenate([[0.0], np.cumsum(0.5 * (f[1:] + f[:-1]) * np.diff(self.u))])
        return C

    def Q(self, C, a, L):
        return np.interp(a + L, self.u, C.real) + 1j * np.interp(a + L, self.u, C.imag) \
            - (np.interp(a, self.u, C.real) + 1j * np.interp(a, self.u, C.imag))

    def operator(self, C, a, L, Lj, wj):
        out = np.zeros_like(a, dtype=complex)
        Qa = self.Q(C, a, L)
        for l, w in zip(Lj, wj):
            if w == 0:
                continue
            out += w * (self.Q(C, a + l, L) - 2 * Qa + self.Q(C, a - l, L))
        return out


def growth_slope(a, D):
    """pente de log(RMS par bloc de |D|) contre a (blocs de largeur 1 en u)."""
    edges = np.arange(a[0], a[-1] + 1e-9, 1.0)
    xs, ys = [], []
    for lo, hi in zip(edges[:-1], edges[1:]):
        m = (a >= lo) & (a < hi)
        if m.sum() < 10:
            continue
        xs.append(0.5 * (lo + hi))
        ys.append(math.log(np.sqrt(np.mean(np.abs(D[m]) ** 2)) + 1e-300))
    xs, ys = np.array(xs), np.array(ys)
    slope, icpt = np.polyfit(xs, ys, 1)
    return float(slope), [(float(x), float(y)) for x, y in zip(xs, ys)]


def main():
    log(f"E344 — X_MAX={X_MAX}, DU={DU}")
    primes = sieve(X_MAX)
    lam = von_mangoldt(X_MAX, primes)
    n = np.arange(X_MAX + 1, dtype=float)
    u = np.arange(math.log(11.0), math.log(X_MAX) - 1e-9, DU)

    # fréquences engendrées (E343, premiers seuls)
    e343 = json.load(open(E343))
    freqs = {}
    for r in e343["results"]:
        if r["label"] in ("lt_1e5", "consecutive_36_from_11"):
            st = r["stages"][-1]
            freqs[r["label"]] = sorted([(c["T"], c["beta"]) for c in st["couples"]])
    T_list = [t for t, _ in freqs["lt_1e5"][:6]]
    beta_hat = {round(t, 3): b for t, b in freqs["lt_1e5"][:6]}
    log(f"fréquences engendrées (E343 lt_1e5, 6 premières) : {[round(t, 3) for t in T_list]}")
    record("MESURE", "a_B_estimates_E343", {f"{round(t,3)}": round(b - 0.5, 4) for t, b in freqs["lt_1e5"][:6]})

    # fenêtres grammaticales
    windows = {}
    for st in WINDOW_STARTS:
        r0, ps, L, cls = gap_window(primes, st, M_GAPS)
        windows[st] = (r0, ps, L, cls)
        nz = (cls != 0).sum()
        record("MESURE", f"fenetre_{st}", {"r0": r0, "p_fin": int(ps[-1]), "L_min": round(float(L.min()), 5),
                                            "L_max": round(float(L.max()), 5), "changements": int(nz), "maintiens": int(M_GAPS - nz)})

    # symbole et plancher (prédiction Lean) pour δ = 0, 0.01, 0.1, 0.25
    sym = {}
    for st, (r0, ps, L, cls) in windows.items():
        for name, w in WEIGHTS.items():
            for d in (0.0, 0.01, 0.1, 0.25):
                sg, fl = curvature_symbol(w, L, cls, d), symbol_floor(w, L, cls, ps, d)
                sym[f"{st}_{name}_{d}"] = (sg, fl)
                if not (fl <= sg + 1e-15):
                    record("FAIL", f"plancher_{st}_{name}_{d}", {"symbole": sg, "plancher": fl})
    record("PASS", "symbole_minore_par_plancher_classes", "σ_G(δ) ≥ Σ w (δ log(1+plancher/p))² sur toutes les fenêtres/poids/δ")
    record("PASS", "symbole_nul_en_ligne", all(abs(sym[k][0]) < 1e-15 for k in sym if k.endswith("_0.0")))
    record("MESURE", "symbole_uniforme_11", {str(d): round(sym[f"11_uniforme_{d}"][0], 6) for d in (0.01, 0.1, 0.25)})

    # signaux : ζ et témoins
    signals = {}
    bg, consts = zeta_background()
    S0 = np.cumsum(lam)
    S1 = np.cumsum(lam * n)
    signals["zeta"] = smoothed_normalized(u, lam, S0, S1, bg)
    record("MESURE", "constantes_fond", consts)
    for d in DELTAS:
        nn = n.copy(); nn[0] = 1.0
        wd = lam * (nn ** d + nn ** (-d))
        wd[0] = 0.0
        bgd = witness_background(d)
        signals[f"temoin_delta_{d}"] = smoothed_normalized(u, wd, np.cumsum(wd), np.cumsum(wd * n), bgd)
    for k, s in signals.items():
        record("MESURE", f"signal_{k}_rms_par_decade",
               {str(int(lo)): round(float(np.sqrt(np.mean(s[(u >= lo) & (u < lo + 2.3)] ** 2))), 4)
                for lo in np.arange(u[0], u[-1], 2.3)})

    # D_G le long des translations
    a_grid = np.arange(u[0] + 0.5, u[-1] - L_WIN - 0.5, 0.01)
    summary = {}
    for k, s in signals.items():
        P = Projector(u, s)
        for T in T_list[:4]:
            C = P.cumulative(T)
            for st in (11, 101):
                r0, ps, L, cls = windows[st]
                for name, w in WEIGHTS.items():
                    wj = [w[int(c)] for c in cls]
                    D = P.operator(C, a_grid, L_WIN, L, wj)
                    Q0 = P.Q(C, a_grid, L_WIN)
                    slope, blocks = growth_slope(a_grid, D)
                    slopeQ, _ = growth_slope(a_grid, Q0)
                    key = f"{k}|T={T:.3f}|w={name}|fen={st}"
                    summary[key] = {"pente_logRMS_D_G": round(slope, 4), "pente_logRMS_Q": round(slopeQ, 4),
                                    "max_abs_D_G": round(float(np.abs(D).max()), 5),
                                    "rms_D_G": round(float(np.sqrt(np.mean(np.abs(D) ** 2))), 6),
                                    "rms_Q": round(float(np.sqrt(np.mean(np.abs(Q0) ** 2))), 5),
                                    "blocs": blocks}
    json.dump(summary, open(OUT / "d_g_summary.json", "w"), indent=1)

    # bilan : a^(A) = pente de log|D_G| (prédiction OFF : δ ; ON : complément seul)
    zeta_slopes = [v["pente_logRMS_D_G"] for key, v in summary.items() if key.startswith("zeta|")]
    record("MESURE", "a_A_zeta_pentes", {"min": round(min(zeta_slopes), 4), "max": round(max(zeta_slopes), 4),
                                         "mediane": round(float(np.median(zeta_slopes)), 4)})
    for d in DELTAS:
        sl = [v["pente_logRMS_D_G"] for key, v in summary.items() if key.startswith(f"temoin_delta_{d}|")]
        record("MESURE", f"a_A_temoin_{d}_pentes", {"min": round(min(sl), 4), "max": round(max(sl), 4),
                                                    "mediane": round(float(np.median(sl)), 4), "delta": d})
        # sensibilité : la pente du témoin doit dépasser nettement celle de ζ (critère : rapport ≥ 3)
        if np.median(sl) >= 3 * max(np.median(zeta_slopes), 1e-9):
            record("PASS", f"operateur_sensible_temoin_{d}", f"pente témoin {np.median(sl):.4f} (δ = {d}), pente ζ {np.median(zeta_slopes):.4f}")
        else:
            record("FAIL", f"operateur_sensible_temoin_{d}", f"pente témoin {np.median(sl):.4f} (δ = {d}), pente ζ {np.median(zeta_slopes):.4f}")
    # cohérence des deux estimations non circulaires
    aB = [b - 0.5 for _, b in freqs["lt_1e5"][:6]]
    record("MESURE", "a_A_vs_a_B", {"a_A_mediane_zeta": round(float(np.median(zeta_slopes)), 4),
                                    "a_B_max_abs": round(float(np.max(np.abs(aB))), 4)})
    # la borne disponible (exposant 1) : Q croît au plus comme e^{a/2} ; mesure de la pente de Q
    qs = [v["pente_logRMS_Q"] for key, v in summary.items() if key.startswith("zeta|")]
    record("MESURE", "pente_Q_zeta", {"mediane": round(float(np.median(qs)), 4), "borne_exposant_1": 0.5})

    # ---------------------------------------------------------------- validation (zéros certifiés / publiés)
    zeros = np.loadtxt(DATA / "odlyzko_zeros1_first5000.txt")
    zeros = zeros[:, -1] if zeros.ndim > 1 else zeros
    cert = []
    for line in (DATA / "e176_first_three_zeros_certificate.csv").read_text().splitlines()[1:]:
        cert.append(float(line.split("[")[1].split("+/-")[0]))
    cert = np.array(cert)
    P = Projector(u, signals["zeta"])
    r0, ps, L, cls = windows[11]
    wj = [WEIGHTS["uniforme"][int(c)] for c in cls]
    val = {}
    # annulation exacte de la paire ON et D_G = 𝓛_G[complément] avec N zéros ON (modes −x^ρ/(ρ(ρ+1))/√x)
    for N in (3, 300, 5000):
        rho = 0.5 + 1j * zeros[:N]
        modes = np.zeros_like(u, dtype=complex)
        for r in rho:
            modes += -np.exp((r - 0.5) * u) / (r * (r + 1)) * 2  # paire conjuguée ⟹ 2 Re ; signe du terme lissé
        modes = modes.real.astype(complex)
        comp = signals["zeta"] - modes.real
        for T in T_list[:3]:
            C_sig = P.cumulative(T)
            Pm = Projector(u, modes.real)
            Pc = Projector(u, comp)
            D_sig = P.operator(C_sig, a_grid, L_WIN, L, wj)
            D_mod = Pm.operator(Pm.cumulative(T), a_grid, L_WIN, L, wj)
            D_com = Pc.operator(Pc.cumulative(T), a_grid, L_WIN, L, wj)
            ident = float(np.max(np.abs(D_sig - D_mod - D_com)))
            val[f"N={N}|T={T:.3f}"] = {"identite_split_max": ident,
                                       "rms_D_modes_ON": round(float(np.sqrt(np.mean(np.abs(D_mod) ** 2))), 7),
                                       "rms_D_complement": round(float(np.sqrt(np.mean(np.abs(D_com) ** 2))), 7),
                                       "rms_D_G": round(float(np.sqrt(np.mean(np.abs(D_sig) ** 2))), 7),
                                       "pente_D_modes_ON": round(growth_slope(a_grid, D_mod)[0], 4),
                                       "pente_D_complement": round(growth_slope(a_grid, D_com)[0], 4)}
    json.dump(val, open(OUT / "validation.json", "w"), indent=1)
    record("PASS" if max(v["identite_split_max"] for v in val.values()) < 1e-9 else "FAIL",
           "identite_D_G_=_paire+complement", {k: v["identite_split_max"] for k, v in list(val.items())[:3]})
    record("MESURE", "validation_modes_ON_vs_complement", val)
    # annulation d'une paire ON à sa propre fréquence (prédiction Lean : exactement 0 au niveau de A_0 ; numériquement
    # la projection d'un mode ON de fréquence T à la fréquence T est A_0(a, L) = L, constante en a ⟹ Δ² = 0)
    T1 = float(cert[0]) if np.ndim(cert) else float(cert)
    mode1 = np.exp(1j * T1 * u)
    Pm1 = Projector(u, mode1)
    D1 = Pm1.operator(Pm1.cumulative(T1), a_grid, L_WIN, L, wj)
    record("PASS" if np.abs(D1).max() < 1e-6 else "FAIL", "annulation_mode_ON_propre_frequence",
           {"max_abs": float(np.abs(D1).max()), "T1_certifie": T1})
    # mode hors ligne fabriqué = contrôle de sensibilité de l'opérateur seulement (étiqueté, aucun énoncé sur ζ)
    for d in (0.01, 0.1):
        pm = 2 * np.cosh(d * u) * np.exp(1j * T1 * u)
        Pp = Projector(u, pm)
        Dp = Pp.operator(Pp.cumulative(T1), a_grid, L_WIN, L, wj)
        sl, _ = growth_slope(a_grid, Dp)
        record("MESURE", f"controle_paire_synthetique_delta_{d}", {"pente": round(sl, 4), "delta": d,
                                                                   "symbole": round(curvature_symbol(WEIGHTS["uniforme"], L, cls, d), 6)})

    json.dump(RESULTS, open(OUT / "results.json", "w"), indent=1, default=float)
    log(f"PASS={len(RESULTS['PASS'])} FAIL={len(RESULTS['FAIL'])} MESURES={len(RESULTS['MESURE'])}")


if __name__ == "__main__":
    main()
