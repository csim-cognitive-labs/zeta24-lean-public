#!/usr/bin/env python3
"""E313 — généralisation sur les premiers seuls (auteur, 2026-10-15 : « L'amplitude attendue ne change pas, seule la fréquence
change entre deux zéros. Le besoin de synchronisation reste constant à cause des points de rencontre. Généralise. »).

Aucun zéro fabriqué, aucun signal synthétique à paramètre modifié. Entrées : les seuls premiers (poids Λ, X = 1e8), canal lissé
démontré, échelle de la ligne (× e^{−u/2}). Les hauteurs publiées (Odlyzko) ne servent qu'à NOMMER les raies lues sur les premiers
(E311 les retrouve depuis les premiers seuls) ; le monde témoin ζ(s−δ)ζ(s+δ), δ = 0,1, est un contrôle (poids différents).

T4c (grille complète, douze raies) : à chaque raie, ajustement d'un mode d'exposant fixé b sur la grille b ∈ {0,30, 0,325, …, 0,70} ;
    résidu RMS(b) ; b du résidu minimal ; le résidu croît-il avec |b − 1/2| ? Contrôle témoin : b du résidu minimal = 0,6.
T6 (même fréquence deux fois, douze raies) : à chaque raie, paire libre c₁e^{du} + c₂e^{−du} contre un seul mode à exposant nul ;
    gain de résidu, d̂, amplitude totale / amplitude d'un seul signal (une paire authentique de même poids donnerait ≈ 2).
T7 (généralisation : amplitude attendue constante, fréquence seule changeante, besoin constant aux points de rencontre) :
    points de rencontre = passages par zéro du signal filtré à chaque raie (contacts) ; besoin = amplitude de l'enveloppe au point de
    rencontre ; (a) rapport des besoins à deux rencontres consécutives, attendu 1 (e^{(b−1/2)π/T} = 1), (b) pente du besoin sur tout
    l'horizon, attendu 0, (c) la fréquence seule change entre deux raies : espacement des rencontres π/T_k, amplitude attendue
    2/√(1/4+T²) ; témoin : rapport e^{δπ/T} ≠ 1, pente +δ.
Portée : mesures finies ; rien n'est démontré ; aucun Lean n'est modifié par ce script.
"""
import json, math, os, time
import numpy as np
from scipy.optimize import least_squares
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

HERE = os.path.dirname(os.path.abspath(__file__))
T0 = time.time()
XMAX = 10 ** 8
RES = []
NRAIES = 12


def check(label, cond, detail=""):
    RES.append((label, "PASS" if cond else "FAIL", detail)); print(f"- {label} : {'PASS' if cond else 'FAIL'} — {detail}", flush=True)


def note(label, detail):
    RES.append((label, "MESURE", detail)); print(f"- {label} : MESURE — {detail}", flush=True)


TS = np.loadtxt(os.path.join(os.path.dirname(HERE), "data", "odlyzko_zeros1_first5000.txt"))

sieve = np.ones(XMAX + 1, dtype=bool); sieve[:2] = False
for i in range(2, int(XMAX ** 0.5) + 1):
    if sieve[i]:
        sieve[i * i::i] = False
primes = np.nonzero(sieve)[0]; del sieve
pp, lam = [primes.astype(np.float64)], [np.log(primes)]
for p in primes[primes <= int(XMAX ** 0.5)]:
    q = p * p
    while q <= XMAX:
        pp.append(np.array([q], float)); lam.append(np.array([math.log(p)])); q *= p
pp = np.concatenate(pp); lam = np.concatenate(lam)
o = np.argsort(pp); pp, lam = pp[o], lam[o]
print(f"crible {len(primes)} premiers, {time.time() - T0:.1f}s", flush=True)


def smoothed_remainder(x, weights, background):
    c0 = np.cumsum(weights); c1 = np.cumsum(weights * pp)
    k = np.searchsorted(pp, x, side="left")
    s0 = np.where(k > 0, c0[np.maximum(k - 1, 0)], 0.0)
    s1 = np.where(k > 0, c1[np.maximum(k - 1, 0)], 0.0)
    return s0 - s1 / x - background(x)


U0, U1, DU = math.log(1e2), math.log(XMAX), 2e-4
u = np.arange(U0, U1, DU); x = np.exp(u)
R = smoothed_remainder(x, lam, lambda t: t / 2 - math.log(2 * math.pi))
DELTA = 0.1
wW = lam * (pp ** DELTA + pp ** (-DELTA))
RW = smoothed_remainder(x, wW, lambda t: t ** (1 + DELTA) / ((1 + DELTA) * (2 + DELTA))
                        + t ** (1 - DELTA) / ((1 - DELTA) * (2 - DELTA)) - 2 * math.log(2 * math.pi))
Rn, RWn = R * np.exp(-u / 2), RW * np.exp(-u / 2)
centers = np.arange(U0 + 2.5, U1 - 2.5, 0.05)


def window_profile(sig, uu, T, cents, L=4.0):
    half = int(round(L / 2 / DU)); s = np.arange(-half, half + 1) * DU
    h = 0.5 * (1 + np.cos(math.pi * s / (L / 2))); hn = np.trapezoid(h, s)
    out = np.empty(len(cents), complex)
    for j, c in enumerate(cents):
        k = int(round((c - uu[0]) / DU)); seg = sig[k - half:k + half + 1]
        out[j] = np.trapezoid(seg * h * np.exp(-1j * T * (c + s)), s) / hn
    return out


BGRID = [round(0.30 + 0.025 * i, 3) for i in range(17)]
SUB = 5
Tgrid = np.arange(5.0, 70.0, 0.01)


def spectrum(sig, uu, u0, u1, grid=Tgrid):
    m = (uu >= u0) & (uu <= u1)
    us, ss = uu[m][::SUB], sig[m][::SUB]
    w = 0.5 * (1 - np.cos(2 * math.pi * (us - u0) / (u1 - u0)))
    spec = np.empty(len(grid))
    for i in range(0, len(grid), 100):
        E = np.exp(-1j * np.outer(grid[i:i + 100], us))
        spec[i:i + 100] = np.abs(E @ (ss * w)) * DU * SUB
    return spec


def peak(spec, grid, T, half=1.5):
    m = np.abs(grid - T) <= half
    g, sp = grid[m], spec[m]
    i = int(np.argmax(sp)); Tpk = float(g[i])
    if 0 < i < len(sp) - 1:
        y0, y1, y2 = sp[i - 1], sp[i], sp[i + 1]; den = y0 - 2 * y1 + y2
        if den != 0:
            Tpk += (g[1] - g[0]) * 0.5 * (y0 - y2) / den
    return Tpk


spec_R, spec_W = spectrum(Rn, u, U0, U1), spectrum(RWn, u, U0, U1)
# fréquences LUES SUR LES PREMIERS (pic spectral) ; les hauteurs publiées ne servent qu'à nommer la raie
THAT = {"ζ": [peak(spec_R, Tgrid, float(TS[k])) for k in range(NRAIES)], "témoin": [peak(spec_W, Tgrid, float(TS[k])) for k in range(NRAIES)]}
print("fréquences lues sur les premiers :", " ".join(f"{t:.4f}" for t in THAT["ζ"]), flush=True)
t4c, t6, t7 = [], [], []
fig, ax = plt.subplots(2, 2, figsize=(13, 9))
for k in range(NRAIES):
    Tk = float(TS[k])
    rows = {}
    for nm, sig in (("ζ", Rn), ("témoin", RWn)):
        Tr = THAT[nm][k]; c = window_profile(sig, u, Tr, centers)
        fits = {}
        for bfix in BGRID:
            g = np.exp((bfix - 0.5) * centers)
            a = np.vdot(g, c) / np.vdot(g, g)  # moindres carrés linéaires à fréquence lue sur les premiers
            res = c - a * g
            fits[bfix] = (float(Tr), float(np.sqrt(np.mean(np.concatenate([res.real, res.imag]) ** 2))))
        bmin = min(fits, key=lambda b: fits[b][1])
        rms = np.array([fits[b][1] for b in BGRID]); bb = np.array(BGRID)
        # monotonie : le résidu croît de part et d'autre du minimum
        i = int(np.argmin(rms)); mono = bool(np.all(np.diff(rms[:i + 1]) <= 1e-9) and np.all(np.diff(rms[i:]) >= -1e-9))
        rows[nm] = dict(fits=fits, bmin=bmin, monotone=mono)
    t4c.append(dict(rank=k + 1, T=Tk, **rows))
    print(f"[T4c] raie {k+1} T={Tk:.4f} : ζ b* = {rows['ζ']['bmin']} (monotone {rows['ζ']['monotone']}) ; témoin b* = {rows['témoin']['bmin']} ; "
          + " ".join(f"{b}:{rows['ζ']['fits'][b][1]:.2e}" for b in BGRID), flush=True)
    ax[0, 0].plot(BGRID, [rows['ζ']['fits'][b][1] / rows['ζ']['fits'][rows['ζ']['bmin']][1] for b in BGRID], label=f"raie {k+1}")
    # ---- T6 (fréquence lue sur les premiers, projection fixée ; paire libre en d)
    Tr = THAT["ζ"][k]; cfix = window_profile(Rn, u, Tr, centers); a0 = cfix.mean()
    def resid6(p):
        model = complex(p[1], p[2]) * np.exp(p[0] * centers) + complex(p[3], p[4]) * np.exp(-p[0] * centers)
        return np.concatenate([(cfix - model).real, (cfix - model).imag])
    best = None
    for d0 in (0.02, 0.1, 0.2):
        r = least_squares(resid6, x0=[d0, a0.real / 2, a0.imag / 2, a0.real / 2, a0.imag / 2], method="lm", max_nfev=2000)
        rr = float(np.sqrt(np.mean(r.fun ** 2)))
        if best is None or rr < best[1]:
            best = (r, rr)
    r, rms_pair = best
    rms_on = rows["ζ"]["fits"][0.5][1]
    d_hat = abs(float(r.x[0])); amp_tot = abs(complex(r.x[1], r.x[2]) + complex(r.x[3], r.x[4]))
    a_on = 1 / abs(complex(0.5, Tk) * complex(1.5, Tk))
    t6.append(dict(rank=k + 1, T=Tk, d_hat=d_hat, rms_pair=rms_pair, rms_on=rms_on, gain=1 - rms_pair / rms_on, amp_total_over_on=amp_tot / a_on))
    print(f"[T6] raie {k+1} : paire libre d̂ = {d_hat:.4f}, RMS paire {rms_pair:.2e} contre un signal {rms_on:.2e} (gain {1 - rms_pair / rms_on:+.3f}), amplitude totale / un signal {amp_tot / a_on:.3f}", flush=True)
    # ---- T7 points de rencontre
    row7 = {}
    for nm, sig in (("ζ", Rn), ("témoin", RWn)):
        Tk = THAT[nm][k]; c = window_profile(sig, u, Tk, centers)
        # signal filtré réel à la raie : 2 Re(c e^{iT u}) ; rencontres = passages par zéro ; besoin = |c| (enveloppe) au point
        filt = 2 * np.real(c * np.exp(1j * Tk * centers))
        # raffinement : les rencontres exactes sont u_j = (arg c + π/2 + jπ − …)/T ; on lit l'enveloppe |c| aux centres encadrant
        ph = np.unwrap(np.angle(c)); tot = Tk * centers + ph  # phase totale du signal filtré
        jmin, jmax = math.ceil((tot[0] - math.pi / 2) / math.pi), math.floor((tot[-1] - math.pi / 2) / math.pi)
        meets = np.interp([math.pi / 2 + j * math.pi for j in range(jmin, jmax + 1)], tot, centers)
        need = np.exp(np.interp(meets, centers, np.log(np.abs(c))))
        ratio = need[1:] / need[:-1]
        slope = float(np.polyfit(meets, np.log(need), 1)[0])
        spacing = float(np.mean(np.diff(meets)))
        row7[nm] = dict(n_meetings=int(len(meets)), ratio_mean=float(ratio.mean()), ratio_std=float(ratio.std()), slope=slope,
                        spacing=spacing, spacing_expected=math.pi / Tk, need_mean=float(need.mean()), need_expected=a_on)
    t7.append(dict(rank=k + 1, T=Tk, **row7))
    print(f"[T7] raie {k+1} T={Tk:.4f} : ζ rencontres {row7['ζ']['n_meetings']}, rapport des besoins consécutifs {row7['ζ']['ratio_mean']:.5f} ± {row7['ζ']['ratio_std']:.5f}, pente {row7['ζ']['slope']:+.5f}, espacement {row7['ζ']['spacing']:.5f} (π/T {math.pi / Tk:.5f}), besoin moyen / attendu {row7['ζ']['need_mean'] / a_on:.4f} ; témoin rapport {row7['témoin']['ratio_mean']:.5f}, pente {row7['témoin']['slope']:+.5f}", flush=True)
    ax[0, 1].plot(np.arange(len(ratio)), np.ones(len(ratio)) * row7['ζ']['ratio_mean'], alpha=0)  # placeholder
ax[0, 0].set_title("T4c résidu relatif RMS(b)/RMS(b*) sur les premiers seuls, douze raies"); ax[0, 0].set_xlabel("exposant fixé b"); ax[0, 0].set_yscale("log"); ax[0, 0].legend(fontsize=6)

check("T4c : sur les premiers seuls, pour chacune des douze raies, l'exposant du résidu minimal sur la grille 0,30…0,70 (pas 0,025) est 0,5 et le résidu croît de part et d'autre",
      all(r["ζ"]["bmin"] == 0.5 and r["ζ"]["monotone"] for r in t4c), "; ".join(f"raie {r['rank']}: b* {r['ζ']['bmin']}, monotone {r['ζ']['monotone']}" for r in t4c))
check("T4c témoin δ = 0,1 (paire 1/2 ± δ, lue par un seul exposant) : l'exposant du résidu minimal est > 0,5 (jamais 0,5) sur les douze raies",
      all(r["témoin"]["bmin"] > 0.5 for r in t4c), "; ".join(f"raie {r['rank']}: b* {r['témoin']['bmin']}" for r in t4c))
note("T4c : résidu RMS à b = 0,5 / 0,45 / 0,4 / 0,3 par raie (ζ)", "; ".join(f"raie {r['rank']}: {r['ζ']['fits'][0.5][1]:.1e} / {r['ζ']['fits'][0.45][1]:.1e} / {r['ζ']['fits'][0.4][1]:.1e} / {r['ζ']['fits'][0.3][1]:.1e}" for r in t4c))
check("T6 : sur les premiers, à chacune des douze raies, une paire libre à la même fréquence n'améliore pas l'ajustement d'un seul signal de plus de 5 % et l'amplitude totale reste < 1,5 × un signal (une paire de même poids donnerait ≈ 2) : la fréquence n'apparaît qu'une fois",
      all(r["gain"] < 0.05 and r["amp_total_over_on"] < 1.5 for r in t6), "; ".join(f"raie {r['rank']}: d̂ {r['d_hat']:.3f}, gain {r['gain']:+.3f}, amplitude/un signal {r['amp_total_over_on']:.2f}" for r in t6))
check("T7a : besoin constant aux points de rencontre : rapport des besoins à deux rencontres consécutives = 1 ± 0,005 (moyenne) sur les douze raies ; témoin : rapport > 1 + δπ/(2T)",
      all(abs(r["ζ"]["ratio_mean"] - 1) < 0.005 for r in t7) and all(r["témoin"]["ratio_mean"] > 1 + DELTA * math.pi / (2 * r["T"]) for r in t7),
      "; ".join(f"raie {r['rank']}: ζ {r['ζ']['ratio_mean']:.5f}, témoin {r['témoin']['ratio_mean']:.5f} (attendu témoin e^{{δπ/T}} = {math.exp(DELTA * math.pi / r['T']):.5f})" for r in t7))
check("T7b : l'amplitude attendue ne change pas le long des premiers : pente du besoin |s| ≤ 0,005 sur les douze raies ; témoin : pente ≥ 0,05",
      all(abs(r["ζ"]["slope"]) <= 0.005 for r in t7) and all(r["témoin"]["slope"] >= 0.05 for r in t7),
      "; ".join(f"raie {r['rank']}: ζ {r['ζ']['slope']:+.4f}, témoin {r['témoin']['slope']:+.4f}" for r in t7))
check("T7c : seule la fréquence change entre deux raies : espacement des rencontres = π/T_k à 1 % et besoin moyen = amplitude attendue 2/√(1/4+T²) (lissée : 1/(|ρ||ρ+1|)) à 5 % sur les douze raies",
      all(abs(r["ζ"]["spacing"] / r["ζ"]["spacing_expected"] - 1) < 0.01 and abs(r["ζ"]["need_mean"] / r["ζ"]["need_expected"] - 1) < 0.05 for r in t7),
      "; ".join(f"raie {r['rank']}: espacement/π·T {r['ζ']['spacing'] / r['ζ']['spacing_expected']:.4f}, besoin/attendu {r['ζ']['need_mean'] / r['ζ']['need_expected']:.4f}" for r in t7))
check("T7d : les besoins attendus décroissent strictement d'une raie à la suivante (fréquence croissante, amplitude attendue plus faible), lus sur les premiers",
      all(t7[i]["ζ"]["need_mean"] > t7[i + 1]["ζ"]["need_mean"] for i in range(NRAIES - 1)), "; ".join(f"{r['ζ']['need_mean']:.2e}" for r in t7))

ax[1, 0].plot([r["rank"] for r in t7], [r["ζ"]["ratio_mean"] for r in t7], "o-", label="ζ (premiers seuls)")
ax[1, 0].plot([r["rank"] for r in t7], [r["témoin"]["ratio_mean"] for r in t7], "s--", label="témoin δ = 0,1")
ax[1, 0].axhline(1, color="k", lw=0.5); ax[1, 0].set_title("T7a rapport des besoins à deux rencontres consécutives"); ax[1, 0].set_xlabel("raie"); ax[1, 0].legend(fontsize=7)
ax[1, 1].plot([r["T"] for r in t7], [r["ζ"]["need_mean"] for r in t7], "o", label="besoin moyen lu (ζ)")
ax[1, 1].plot([r["T"] for r in t7], [r["ζ"]["need_expected"] for r in t7], "-", label="amplitude attendue 1/(|ρ||ρ+1|)")
ax[1, 1].set_title("T7c amplitude attendue par fréquence"); ax[1, 1].set_xlabel("T"); ax[1, 1].legend(fontsize=7)
plt.tight_layout(); plt.savefig(os.path.join(HERE, "e313_constant_amplitude_need.png"), dpi=130)

json.dump(dict(frequencies_read=THAT, bgrid=BGRID, t4c=t4c, t6=t6, t7=t7, results=RES, seconds=time.time() - T0), open(os.path.join(HERE, "e313_metrics.json"), "w"), indent=1, ensure_ascii=False, default=str)
with open(os.path.join(HERE, "e313_output.md"), "w") as f:
    f.write("# E313 — sortie\n\n")
    for lab, st, det in RES:
        f.write(f"- {lab} : {st} — {det}\n")
    f.write(f"\ntotal {time.time() - T0:.0f}s\n")
print(f"total {time.time() - T0:.0f}s")
