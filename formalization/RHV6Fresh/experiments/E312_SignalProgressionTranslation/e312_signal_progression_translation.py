#!/usr/bin/env python3
"""E312 — tests avec des signaux (auteur, 2026-10-15) : « si tu changes β la progression de ton signal change totalement et ne
peut pas être de même fréquence qu'un ON qui ne progresse QUE par la hauteur ; la translation détruit la relation et affaiblit la
fréquence ».

Protocole déclaré avant exécution. Signal = terme lissé exact d'un couple (β, T) : s(u) = 2 Re(−e^{ρu}/(ρ(ρ+1))), ρ = β + iT, u = log x,
lu à l'échelle de la ligne (× e^{−u/2}). Couples testés à la fréquence du deuxième zéro T₂ : ON (1/2), translatés (0,45, 0,4, 0,3, 0,25),
miroir (0,6), paire (0,4 + 0,6).
T1 progression de la phase : fréquence instantanée dφ/du du signal analytique (projection Hann glissante à T₂) ; attendu analytique :
   T₂ pour TOUT β (la translation ne change pas la fréquence d'un mode pur) — à vérifier, pas à supposer.
T2 contacts : passages par zéro ; espacement π/T (fréquence) et décalage (translation λ) ; amplitude aux contacts : constante (ON)
   ou pente β − 1/2 (translaté).
T3 raie spectrale sur l'horizon entier et par fenêtre : position du pic, hauteur, largeur à mi-hauteur ; « affaiblit la fréquence » =
   hauteur du pic par fenêtre : constante (ON) ou e^{(β−1/2)u₀} (translaté) ; largeur = résolution + |β − 1/2| (à mesurer).
T4 côté premiers (canal lissé démontré, X = 1e8, premiers seuls, aucun zéro en entrée) : pour les six premières raies lues sur les
   premiers, (a) hauteur du pic par décade (la fréquence s'affaiblit-elle ?), (b) fréquence ajustée T̂(β) et résidu RMS(β) pour
   β fixé à 0,5 / 0,45 / 0,4 / 0,3 (un couple translaté peut-il occuper la même fréquence avec le même résidu ?), (c) la même
   lecture sur le monde témoin ζ(s−δ)ζ(s+δ), δ = 0,1 (tous ses couples sont translatés) et sur le synthétique ON (300 zéros).
T6 « même fréquence deux fois » (correction de l'auteur : le miroir d'un couple changé est à la même hauteur) : sur les premiers,
   à chaque raie, ajustement d'une PAIRE à la même fréquence, c(u₀) = c₁ e^{d u₀} + c₂ e^{−d u₀}, d libre, contre un seul mode
   ON ; d̂ lu, gain de résidu ; une paire authentique à cette fréquence donnerait d̂ ≠ 0 et une amplitude totale ≈ 2 × ON.
T5 « le couple ne peut pas grandir ensemble » : sur les premiers, à la fréquence T̂_k, exposant lu b_k (E311) et amplitude ĉ_k ;
   comparer le couple lu (T̂_k, b_k, |ĉ_k|) à l'amplitude maximale admissible d'un ON à cette fréquence 2/√(1/4+T²) et à celle d'un
   couple translaté ; rapport mesuré.
Portée : mesures ; aucune démonstration ; aucun Lean modifié.
"""
import csv, json, math, os, time
import numpy as np
from scipy.optimize import least_squares
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

HERE = os.path.dirname(os.path.abspath(__file__))
T0 = time.time()
XMAX = 10 ** 8
OUT, RES = [], []


def check(label, cond, detail=""):
    RES.append((label, "PASS" if cond else "FAIL", detail)); print(f"- {label} : {'PASS' if cond else 'FAIL'} — {detail}", flush=True)


def note(label, detail):
    RES.append((label, "MESURE", detail)); print(f"- {label} : MESURE — {detail}", flush=True)


TS = np.loadtxt(os.path.join(os.path.dirname(HERE), "data", "odlyzko_zeros1_first5000.txt"))
T2 = float(TS[1])

# ---------------- crible et canal lissé (identique à E311)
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


def term(uu, beta, T, m=1):
    r = complex(beta, T)
    return 2 * np.real(-m * np.exp(r * uu) / (r * (r + 1)))


Rsyn = sum(term(u, 0.5, t) for t in TS[:300]) * np.exp(-u / 2)

# ---------------- outils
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


def line(spec, grid, T, half=1.5):
    m = np.abs(grid - T) <= half
    g, s = grid[m], spec[m]
    i = int(np.argmax(s)); pk = float(s[i]); Tpk = float(g[i])
    if 0 < i < len(s) - 1:
        y0, y1, y2 = s[i - 1], s[i], s[i + 1]; den = y0 - 2 * y1 + y2
        if den != 0:
            Tpk += (g[1] - g[0]) * 0.5 * (y0 - y2) / den
    above = np.nonzero(s >= pk / 2)[0]
    width = float(g[above[-1]] - g[above[0]]) if len(above) else float("nan")
    return Tpk, pk, width


def window_profile(sig, uu, T, centers, L=4.0):
    half = int(round(L / 2 / DU)); s = np.arange(-half, half + 1) * DU
    h = 0.5 * (1 + np.cos(math.pi * s / (L / 2))); hn = np.trapezoid(h, s)
    out = np.empty(len(centers), complex)
    for j, c in enumerate(centers):
        k = int(round((c - uu[0]) / DU)); seg = sig[k - half:k + half + 1]
        out[j] = np.trapezoid(seg * h * np.exp(-1j * T * (c + s)), s) / hn
    return out


def zero_crossings(sig, uu):
    idx = np.nonzero(np.sign(sig[:-1]) * np.sign(sig[1:]) < 0)[0]
    return uu[idx] - sig[idx] * DU / (sig[idx + 1] - sig[idx])


# ================= T1–T3 signaux synthétiques à T₂
betas = [0.5, 0.45, 0.4, 0.3, 0.25, 0.6]
centers = np.arange(U0 + 2.5, U1 - 2.5, 0.05)
t13 = []
fig, ax = plt.subplots(2, 2, figsize=(13, 9))
specs_full = {}
for b in betas + ["paire"]:
    if b == "paire":
        s = (term(u, 0.4, T2) + term(u, 0.6, T2)) * np.exp(-u / 2); lab = "paire 0,4+0,6"; bb = None
    else:
        s = term(u, b, T2) * np.exp(-u / 2); lab = f"β = {b}"; bb = b
    # T1 fréquence instantanée
    c = window_profile(s, u, T2, centers)
    ph = np.unwrap(np.angle(c)); finst = T2 + np.gradient(ph, centers)
    # T2 contacts
    zc = zero_crossings(s, u); sp = np.diff(zc)
    amp_c = np.abs(np.interp(zc + sp.mean() / 2 if False else zc, u, s))  # amplitude aux contacts = 0 ; on lit l'enveloppe |c|
    env_slope = float(np.polyfit(centers, np.log(np.abs(c)), 1)[0])
    # T3 raie
    spec = spectrum(s, u, U0, U1); Tpk, pk, wd = line(spec, Tgrid, T2); specs_full[lab] = spec
    pk_dec = []
    for d0 in (math.log(1e3), math.log(1e4), math.log(1e5), math.log(1e6)):
        sp2 = spectrum(s, u, d0, d0 + math.log(100.0)); pk_dec.append(line(sp2, Tgrid, T2)[1])
    row = dict(couple=lab, beta=bb, finst_mean=float(finst.mean()), finst_std=float(finst.std()), finst_max_dev=float(np.max(np.abs(finst - T2))),
               contact_spacing_mean=float(sp.mean()), contact_spacing_expected=math.pi / T2, contact_offset=float((zc[0] * T2 / math.pi) % 1),
               envelope_slope=env_slope, line_T=Tpk, line_peak=pk, line_width=wd,
               peak_by_decade=[float(v) for v in pk_dec], peak_ratio_last_first=float(pk_dec[-1] / pk_dec[0]))
    t13.append(row)
    print(f"[T1-T3] {lab:14s} f_inst = {finst.mean():.4f} ± {finst.std():.4f} (max écart {np.max(np.abs(finst - T2)):.4f}) ; "
          f"pas des contacts {sp.mean():.5f} (π/T = {math.pi / T2:.5f}) ; pente enveloppe {env_slope:+.4f} ; "
          f"raie T = {Tpk:.3f}, pic {pk:.4f}, largeur {wd:.3f} ; pic par décade {np.round(pk_dec, 4).tolist()}", flush=True)
    ax[0, 0].plot(centers, finst, label=lab); ax[0, 1].plot(centers, np.log(np.abs(c)), label=lab)
    m = np.abs(Tgrid - T2) < 3; ax[1, 0].plot(Tgrid[m], spec[m] / spec[m].max(), label=lab)
ax[0, 0].set_title("T1 fréquence instantanée dφ/du à T₂ (synthétique)"); ax[0, 0].set_xlabel("u = log x"); ax[0, 0].legend(fontsize=7)
ax[0, 1].set_title("T2 log-enveloppe de la projection (pente = β − 1/2)"); ax[0, 1].set_xlabel("u = log x"); ax[0, 1].legend(fontsize=7)
ax[1, 0].set_title("T3 raie spectrale normalisée sur l'horizon entier"); ax[1, 0].set_xlabel("T"); ax[1, 0].legend(fontsize=7)

on = t13[0]
check("T1 : fréquence instantanée = T₂ à 1e−3 pour TOUS les couples (la translation ne change pas la fréquence d'un mode pur)",
      all(r["finst_max_dev"] < 1e-3 for r in t13 if r["beta"] is not None), "; ".join(f"{r['couple']}: écart max {r['finst_max_dev']:.1e}" for r in t13))
check("T2 : espacement des contacts = π/T₂ à 1e−4 pour tous les couples ; décalage (translation) ≠ 0 dès β ≠ 1/2",
      all(abs(r["contact_spacing_mean"] - math.pi / T2) < 1e-4 for r in t13) and all(abs(r["contact_offset"] - on["contact_offset"]) > 1e-4 for r in t13 if r["beta"] not in (None, 0.5)),
      "; ".join(f"{r['couple']}: pas {r['contact_spacing_mean']:.5f}, phase de contact {r['contact_offset']:.4f}" for r in t13))
check("T2 : pente de l'enveloppe = β − 1/2 à 1e−3 (ON : 0 ; translaté : ≠ 0 ; paire : lue sur le miroir)",
      all(abs(r["envelope_slope"] - (r["beta"] - 0.5)) < 1e-3 for r in t13 if r["beta"] is not None), "; ".join(f"{r['couple']}: {r['envelope_slope']:+.4f}" for r in t13))
note("T3 : raie sur l'horizon entier (position, hauteur, largeur à mi-hauteur)", "; ".join(f"{r['couple']}: T {r['line_T']:.3f}, pic {r['line_peak']:.4f}, largeur {r['line_width']:.3f}" for r in t13))
check("T3 : « affaiblit la fréquence » = hauteur du pic par décade : constante pour ON (rapport 1 ± 0,02), décroissante pour β < 1/2, croissante pour β > 1/2",
      abs(on["peak_ratio_last_first"] - 1) < 0.02 and all(r["peak_ratio_last_first"] < 0.9 for r in t13 if r["beta"] is not None and r["beta"] < 0.5) and all(r["peak_ratio_last_first"] > 1.1 for r in t13 if r["beta"] is not None and r["beta"] > 0.5),
      "; ".join(f"{r['couple']}: dernier/premier {r['peak_ratio_last_first']:.3f}" for r in t13))
check("T3 : la position du pic reste T₂ à 0,05 pour tous les couples (la translation ne déplace pas la raie)",
      all(abs(r["line_T"] - T2) < 0.05 for r in t13), "; ".join(f"{r['couple']}: {r['line_T']:.3f}" for r in t13))

# ================= T4 côté premiers
spec_R, spec_W, spec_S = spectrum(Rn, u, U0, U1), spectrum(RWn, u, U0, U1), spectrum(Rsyn, u, U0, U1)
t4 = []
decs = [(math.log(10 ** k), math.log(10 ** (k + 2))) for k in (2, 3, 4, 5, 6)]
for k in range(6):
    Tk = float(TS[k]); rows = {}
    for nm, sig, sp in (("ζ", Rn, spec_R), ("témoin δ=0,1", RWn, spec_W), ("synthétique ON", Rsyn, spec_S)):
        Tpk, pk, wd = line(sp, Tgrid, Tk)
        pks = [line(spectrum(sig, u, a, b), Tgrid, Tk)[1] for a, b in decs]
        cen = np.array([(a + b) / 2 for a, b in decs]); slope = float(np.polyfit(cen, np.log(pks), 1)[0])
        # (b) T̂(β) et résidu RMS(β), β fixé, sur le résidu après retrait des autres cinq raies synthétiques ? non : ajustement direct
        # d'un seul mode 2Re(c e^{(β+iT)u}) e^{−u/2} sur le signal filtré autour de Tk (Hann L=4 glissant) — on compare les β.
        fits = {}
        for bfix in (0.3, 0.4, 0.45, 0.5, 0.55, 0.6):
            def resid(p, bfix=bfix):
                c = window_profile(sig, u, p[0], centers)  # projection à la fréquence p[0]
                model = complex(p[1], p[2]) * np.exp((bfix - 0.5) * centers)
                return np.concatenate([(c - model).real, (c - model).imag])
            c0 = window_profile(sig, u, Tk, centers); a0 = c0.mean()
            r = least_squares(resid, x0=[Tk, a0.real, a0.imag], method="lm", max_nfev=200)
            fits[bfix] = (float(r.x[0]), float(np.sqrt(np.mean(r.fun ** 2))))
        rows[nm] = dict(line_T=Tpk, peak=pk, width=wd, peak_slope_by_window=slope, fits=fits)
        print(f"[T4] raie {k+1} T={Tk:.4f} {nm:14s} pic T {Tpk:.3f} largeur {wd:.3f} pente du pic par fenêtre {slope:+.4f} ; "
              + " ; ".join(f"β={b}: T̂ {fits[b][0]:.4f}, RMS {fits[b][1]:.5f}" for b in fits), flush=True)
    t4.append(dict(rank=k + 1, T=Tk, **{nm: rows[nm] for nm in rows}))
check("T4a : sur les premiers seuls, la hauteur du pic de chaque raie (six premières) est constante par fenêtre : pente |s| ≤ 0,02 (synthétique ON : même borne) ; témoin : pente ≈ +δ",
      all(abs(r["ζ"]["peak_slope_by_window"]) <= 0.02 for r in t4) and all(abs(r["synthétique ON"]["peak_slope_by_window"]) <= 0.02 for r in t4) and all(r["témoin δ=0,1"]["peak_slope_by_window"] > 0.05 for r in t4),
      "; ".join(f"raie {r['rank']}: ζ {r['ζ']['peak_slope_by_window']:+.4f}, syn {r['synthétique ON']['peak_slope_by_window']:+.4f}, témoin {r['témoin δ=0,1']['peak_slope_by_window']:+.4f}" for r in t4))
check("T4b : sur les premiers seuls, à β fixé, le résidu est minimal à β = 1/2 pour les six raies et T̂ bouge de < 0,05 entre β = 0,5 et 0,4 (la translation dégrade l'ajustement, elle ne déplace pas la fréquence)",
      all(min(r["ζ"]["fits"], key=lambda b: r["ζ"]["fits"][b][1]) == 0.5 for r in t4) and all(abs(r["ζ"]["fits"][0.5][0] - r["ζ"]["fits"][0.4][0]) < 0.05 for r in t4),
      "; ".join(f"raie {r['rank']}: RMS(0,5) {r['ζ']['fits'][0.5][1]:.5f}, RMS(0,4) {r['ζ']['fits'][0.4][1]:.5f}, RMS(0,3) {r['ζ']['fits'][0.3][1]:.5f}, ΔT̂ {r['ζ']['fits'][0.5][0] - r['ζ']['fits'][0.4][0]:+.4f}" for r in t4))
check("T4c : témoin δ = 0,1 (couples translatés à 1/2 ± δ) : sur la grille β ∈ {0,3 … 0,6} le résidu minimal est à β = 0,6 pour les six raies, jamais à 1/2",
      all(min(r["témoin δ=0,1"]["fits"], key=lambda b: r["témoin δ=0,1"]["fits"][b][1]) == 0.6 for r in t4),
      "; ".join(f"raie {r['rank']}: β du résidu minimal {min(r['témoin δ=0,1']['fits'], key=lambda b: r['témoin δ=0,1']['fits'][b][1])}, RMS(0,5) {r['témoin δ=0,1']['fits'][0.5][1]:.5f}, RMS(0,6) {r['témoin δ=0,1']['fits'][0.6][1]:.5f}" for r in t4))

# ================= T5 le couple lu contre l'amplitude maximale admissible
t5 = []
for k in range(6):
    Tk = float(TS[k]); c = window_profile(Rn, u, Tk, centers)
    b = float(np.polyfit(centers, np.log(np.abs(c)), 1)[0]) + 0.5
    amp = float(np.exp(np.polyfit(centers, np.log(np.abs(c)), 1)[1]))  # |c| à u = 0 (extrapolé)
    # amplitude lissée normalisée d'un terme ON : |−1/(ρ(ρ+1))| ; amplitude du terme brut : 1/|ρ|
    a_on = 1 / abs(complex(0.5, Tk) * complex(1.5, Tk))
    t5.append(dict(rank=k + 1, T=Tk, b=b, amp_read=amp, amp_on=a_on, ratio=amp / a_on))
    print(f"[T5] raie {k+1} T={Tk:.4f} : couple lu (T, b) = ({Tk:.4f}, {b:.4f}), |ĉ| {amp:.5f}, amplitude ON exacte {a_on:.5f}, rapport {amp / a_on:.4f}", flush=True)
check("T5 : le couple lu sur les premiers (fréquence, exposant, amplitude) est celui du terme ON exact à cette fréquence : |b − 1/2| ≤ 0,02 et rapport d'amplitude 1 ± 0,1 sur les six raies",
      all(abs(r["b"] - 0.5) <= 0.02 and abs(r["ratio"] - 1) <= 0.1 for r in t5), "; ".join(f"raie {r['rank']}: b {r['b']:.4f}, rapport {r['ratio']:.3f}" for r in t5))

# ================= T6 même fréquence deux fois ?
t6 = []
for k in range(6):
    Tk = float(TS[k])
    def resid6(p):
        c = window_profile(Rn, u, p[0], centers)
        model = complex(p[2], p[3]) * np.exp(p[1] * centers) + complex(p[4], p[5]) * np.exp(-p[1] * centers)
        return np.concatenate([(c - model).real, (c - model).imag])
    c0 = window_profile(Rn, u, Tk, centers); a0 = c0.mean()
    best = None
    for d0 in (0.02, 0.1, 0.2):
        r = least_squares(resid6, x0=[Tk, d0, a0.real / 2, a0.imag / 2, a0.real / 2, a0.imag / 2], method="lm", max_nfev=400)
        rms = float(np.sqrt(np.mean(r.fun ** 2)))
        if best is None or rms < best[1]:
            best = (r, rms)
    r, rms_pair = best
    rms_on = t4[k]["ζ"]["fits"][0.5][1]
    d_hat = abs(float(r.x[1])); amp_tot = abs(complex(r.x[2], r.x[3]) + complex(r.x[4], r.x[5]))  # valeur en u = 0 (à d → 0 les deux termes sont colinéaires : seule la somme est lue)
    a_on = 1 / abs(complex(0.5, Tk) * complex(1.5, Tk))
    t6.append(dict(rank=k + 1, T=Tk, d_hat=d_hat, rms_pair=rms_pair, rms_on=rms_on, gain=1 - rms_pair / rms_on, amp_total_over_on=amp_tot / a_on))
    print(f"[T6] raie {k+1} T={Tk:.4f} : paire libre d̂ = {d_hat:.4f}, RMS paire {rms_pair:.5f} contre un mode ON {rms_on:.5f} (gain {1 - rms_pair / rms_on:+.3f}), amplitude totale / ON {amp_tot / a_on:.3f}", flush=True)
check("T6 : sur les premiers, une paire libre à la même fréquence n'améliore pas l'ajustement d'un seul mode ON de plus de 5 % et son amplitude de la paire en u = 0 reste ≈ 1 × ON (une paire authentique de même poids donnerait 2 ×) : la fréquence n'apparaît qu'une fois",
      all(r["gain"] < 0.05 and r["amp_total_over_on"] < 1.5 for r in t6), "; ".join(f"raie {r['rank']}: d̂ {r['d_hat']:.3f}, gain {r['gain']:+.3f}, amplitude/ON {r['amp_total_over_on']:.2f}" for r in t6))

m = (Tgrid > 10) & (Tgrid < 60)
ax[1, 1].plot(Tgrid[m], spec_R[m], label="ζ (premiers seuls)"); ax[1, 1].plot(Tgrid[m], spec_S[m], "--", label="synthétique ON 300"); ax[1, 1].plot(Tgrid[m], spec_W[m], ":", label="témoin δ=0,1")
ax[1, 1].set_title("T4 spectre du canal lissé normalisé, horizon entier"); ax[1, 1].set_xlabel("T"); ax[1, 1].legend(fontsize=7)
plt.tight_layout(); plt.savefig(os.path.join(HERE, "e312_signal_progression_translation.png"), dpi=130)

json.dump(dict(T2=T2, t13=t13, t4=t4, t5=t5, t6=t6, results=RES, seconds=time.time() - T0), open(os.path.join(HERE, "e312_metrics.json"), "w"), indent=1, ensure_ascii=False)
with open(os.path.join(HERE, "e312_output.md"), "w") as f:
    f.write("# E312 — sortie\n\n")
    for lab, st, det in RES:
        f.write(f"- {lab} : {st} — {det}\n")
    f.write(f"\ntotal {time.time() - T0:.0f}s\n")
print(f"total {time.time() - T0:.0f}s")
