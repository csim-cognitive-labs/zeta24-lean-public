#!/usr/bin/env python3
"""E311b — correction demandée (texte collé, 2026-10-15) : séparer, pour les douze zéros identifiés par E311,
  (1) la valeur réelle certifiée β_j = 1/2 (rangs 1–3 : compilée dans Lean, N(15) = 1, N(22) = 2, N(28) = 3 + miroir ;
      rangs 4–12 : certification externe, Arb/Turing, E174, jamais un terme Lean) ;
  (2) la valeur reconstruite β̂_j depuis les seuls premiers (exposant libre, E311) ;
  (3) l'erreur d'inversion β̂_j − 1/2 ;
  (4) l'erreur sur la hauteur T̂_j − T_j, avec des hauteurs de référence à haute précision (mpmath, 30 chiffres),
et quantifier la part exacte de l'arrondi des hauteurs dans l'erreur.

Protocole, déclaré avant exécution :
P1  Mêmes entrées qu'E311 (crible 1e8, canal lissé démontré en Lean, u ∈ [log 1e2, log 1e8], pas 2e−4, fenêtre L = 4).
P2  Hauteurs de référence T_j, j = 1..300, par mpmath.zetazero à 30 chiffres ; contrôle contre le fichier Odlyzko (9 décimales).
P3  Pipeline LIBRE (E311 à l'identique : fréquence lue sur le résidu, exposant libre, retrait) ; à chaque étape k, sur le résidu
    R_{k−1} AVANT retrait, le même exposant est lu avec quatre hauteurs : T̂_k (libre), T_j (référence 30 chiffres, j = rang
    identifié après coup), T_j arrondi à d = 1..6 décimales, T_j ± h (h = 0,01) pour la pente dβ/dT.
    Décomposition exacte : β̂_libre − 1/2 = (β̂_libre − β̂_réf) + (β̂_réf − 1/2) = erreur de hauteur + erreur d'inversion à hauteur exacte.
P4  Pipeline RÉFÉRENCE : retrait successif des rangs 1..12 avec T_j exact à chaque étape (exposant libre) ; variantes avec
    T_j arrondi à d = 1..6 décimales à TOUTES les étapes : effet de l'arrondi sur toute l'inversion.
P5  Contrôle : signal synthétique des 300 zéros de référence à exposant 1/2 exact, P3 et P4 à l'identique :
    l'erreur d'inversion à hauteur exacte sur le synthétique est l'erreur de la méthode (fenêtre, voisins), sans premiers.
P6  Critères déclarés : (a) T_j (mpmath) et Odlyzko concordent à 1e−8 sur 300 zéros ; (b) à hauteur exacte, l'erreur d'inversion
    sur ζ et sur le synthétique diffèrent de moins de 2e−3 sur les douze modes ; (c) arrondir T_j à 4 décimales déplace β̂ de moins
    de 1e−3 sur les douze modes (pipeline référence) ; (d) la prédiction linéaire (dβ/dT)·(T̂ − T_j) reproduit l'erreur de hauteur
    à 25 % près quand celle-ci dépasse 1e−3. Les mesures sont consignées telles quelles, critères non modifiés après exécution.
Portée : mesure finie sur un horizon fini ; aucune démonstration ; aucun Lean modifié ; le but Lean est inchangé.
"""
import csv, json, math, os, time
import numpy as np
import mpmath as mp
from scipy.optimize import least_squares
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
XMAX = 10**8
K_MODES = 12
L_WIN = 4.0
LOG = []
PAL = ["#2a78d6", "#eb6834", "#1baf7a", "#eda100", "#e87ba4", "#008300"]


def check(label, cond, detail=""):
    LOG.append(f"- {label} : {'PASS' if cond else 'FAIL'} — {detail}")


def note(label, detail):
    LOG.append(f"- {label} : MESURE — {detail}")


# ---------------- P2 hauteurs de référence à 30 chiffres
mp.mp.dps = 30
TREF_STR = [mp.nstr(mp.zetazero(n).imag, 25) for n in range(1, 301)]
TREF = np.array([float(s) for s in TREF_STR])
TS_ODL = np.loadtxt(os.path.join(os.path.dirname(HERE), "data", "odlyzko_zeros1_first5000.txt"))[:300]
check("P6a : hauteurs de référence mpmath (30 chiffres) et fichier Odlyzko (9 décimales) concordent à 1e−8 sur 300 zéros",
      float(np.max(np.abs(TREF - TS_ODL))) < 1e-8, f"écart max {float(np.max(np.abs(TREF - TS_ODL))):.2e}")
print(f"références : T_1 = {TREF_STR[0]}, T_12 = {TREF_STR[11]}  {time.time() - T0:.1f}s", flush=True)
CERT = {1: "Lean (N(15)=1)", 2: "Lean (N(22)=2)", 3: "Lean (N(28)=3)"}


def certification(rank):
    return CERT.get(rank, "externe (Arb/Turing, E174)")


# ---------------- P1 crible, Λ, canal lissé (identique à E311)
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
print(f"crible {len(primes)} premiers, {len(pp)} puissances, {time.time() - T0:.1f}s", flush=True)


def smoothed_remainder(x, weights, background):
    c0 = np.cumsum(weights); c1 = np.cumsum(weights * pp)
    k = np.searchsorted(pp, x, side="left")
    s0 = np.where(k > 0, c0[np.maximum(k - 1, 0)], 0.0)
    s1 = np.where(k > 0, c1[np.maximum(k - 1, 0)], 0.0)
    return s0 - s1 / x - background(x)


U0, U1, DU = math.log(1e2), math.log(XMAX), 2e-4
u = np.arange(U0, U1, DU); x = np.exp(u)
R = smoothed_remainder(x, lam, lambda t: t / 2 - math.log(2 * math.pi))

SUB = 5
Tgrid = np.arange(5.0, 70.0, 0.01)


def spectrum(sig, uu, u0, u1):
    us, ss = uu[::SUB], sig[::SUB]
    w = 0.5 * (1 - np.cos(2 * math.pi * (us - u0) / (u1 - u0)))
    spec = np.empty(len(Tgrid))
    for i in range(0, len(Tgrid), 100):
        E = np.exp(-1j * np.outer(Tgrid[i:i + 100], us))
        spec[i:i + 100] = np.abs(E @ (ss * w)) * DU * SUB
    return spec


def pick_peak(spec, excluded):
    mask = np.ones(len(Tgrid), bool)
    for Te in excluded:
        mask &= np.abs(Tgrid - Te) > 0.5
    sp = np.where(mask, spec, -1.0)
    iT = int(np.argmax(sp)); T_hat = float(Tgrid[iT])
    if 0 < iT < len(Tgrid) - 1 and mask[iT - 1] and mask[iT + 1]:
        y0, y1, y2 = spec[iT - 1], spec[iT], spec[iT + 1]
        den = y0 - 2 * y1 + y2
        if den != 0:
            T_hat += 0.01 * 0.5 * (y0 - y2) / den
    return T_hat


CENTERS = np.arange(math.log(1e3) + L_WIN / 2, u[-1] - L_WIN / 2, 0.05)
_half = int(round(L_WIN / 2 / DU)); _s = np.arange(-_half, _half + 1) * DU
_h = 0.5 * (1 + np.cos(math.pi * _s / (L_WIN / 2))); _hn = np.trapezoid(_h, _s)


def amplitude_profile(sig, uu, T):
    out = np.empty(len(CENTERS), complex)
    for j, c in enumerate(CENTERS):
        k = int(round((c - uu[0]) / DU))
        seg = sig[k - _half:k + _half + 1]
        out[j] = np.trapezoid(seg * _h * np.exp(-1j * T * (c + _s)), _s) / _hn
    return out


def slope_with_jackknife(cc, y, width=math.log(10)):
    b, _ = np.polyfit(cc, y, 1)
    blocks = np.floor((cc - cc[0]) / width).astype(int); ids = np.unique(blocks)
    bs = np.array([np.polyfit(cc[blocks != bid], y[blocks != bid], 1)[0] for bid in ids]); n = len(ids)
    se = math.sqrt((n - 1) / n * np.sum((bs - bs.mean()) ** 2)) if n > 1 else float("nan")
    return float(b), float(se)


def exponent_at(sig, uu, T):
    """exposant lu avec la hauteur T (libre ou de référence) : pente de log|c(u₀)|."""
    return slope_with_jackknife(CENTERS, np.log(np.abs(amplitude_profile(sig, uu, T))))


def fit_complex_amplitude(sig, uu, T, beta):
    wgt = np.exp(-beta * uu); e = np.exp(beta * uu)
    A = np.stack([2 * e * np.cos(T * uu), -2 * e * np.sin(T * uu)], axis=1) * wgt[:, None]
    sol, *_ = np.linalg.lstsq(A, sig * wgt, rcond=None)
    return complex(sol[0], sol[1])


def mode(uu, c, T, beta):
    return 2 * np.real(c * np.exp((beta + 1j * T) * uu))


def synthetic(uu, heights, beta=0.5, m=1):
    s = np.zeros_like(uu)
    for T in heights:
        r = complex(beta, T)
        s += 2 * np.real(-m * np.exp(r * uu) / (r * (r + 1)))
    return s


DECIMALS = [1, 2, 3, 4, 5, 6]
H_SENS = 0.01


def free_pipeline(sig, uu, label):
    """P3 : pipeline libre d'E311 ; à chaque étape, lectures de l'exposant avec T̂, T_ref, T_ref arrondi, T_ref ± h."""
    res = sig.copy(); rows = []
    for k in range(1, K_MODES + 1):
        T_hat = pick_peak(spectrum(res, uu, uu[0], uu[-1]), [r["T_hat"] for r in rows])
        j = int(np.argmin(np.abs(TREF - T_hat))); T_ref = float(TREF[j])
        b_free, se_free = exponent_at(res, uu, T_hat)
        b_ref, se_ref = exponent_at(res, uu, T_ref)
        b_round = {d: exponent_at(res, uu, round(T_ref, d))[0] for d in DECIMALS}
        b_plus = exponent_at(res, uu, T_ref + H_SENS)[0]; b_minus = exponent_at(res, uu, T_ref - H_SENS)[0]
        dbdT = (b_plus - b_minus) / (2 * H_SENS)
        c = fit_complex_amplitude(res, uu, T_hat, b_free)
        res = res - mode(uu, c, T_hat, b_free)
        rows.append(dict(k=k, rank=j + 1, T_ref_str=TREF_STR[j], T_ref=T_ref, T_hat=T_hat, dT=T_hat - T_ref,
                         b_free=b_free, se_free=se_free, b_ref=b_ref, se_ref=se_ref, b_round=b_round, dbdT=dbdT,
                         err_total=b_free - 0.5, err_height=b_free - b_ref, err_inv=b_ref - 0.5,
                         err_height_linear=dbdT * (T_hat - T_ref)))
        print(f"[{label}] k={k} rang {j + 1}: T̂ = {T_hat:.6f}  T_ref = {T_ref:.12f}  ΔT = {T_hat - T_ref:+.6f}  "
              f"β̂(T̂) = {b_free:.6f}  β̂(T_ref) = {b_ref:.6f}  dβ/dT = {dbdT:+.4f}  {time.time() - T0:.0f}s", flush=True)
    return rows


def reference_pipeline(sig, uu, decimals=None):
    """P4 : retrait successif des rangs 1..12 avec T_ref (exact ou arrondi à `decimals`) à chaque étape ; exposant libre."""
    res = sig.copy(); out = []
    for k in range(1, K_MODES + 1):
        T = float(TREF[k - 1]) if decimals is None else round(float(TREF[k - 1]), decimals)
        b, se = exponent_at(res, uu, T)
        c = fit_complex_amplitude(res, uu, T, b)
        res = res - mode(uu, c, T, b)
        out.append(dict(k=k, T=T, b=b, se=se))
    return out


# ---------------- ζ
rows_z = free_pipeline(R, u, "ζ libre")
ref_z = reference_pipeline(R, u)
ref_z_round = {d: reference_pipeline(R, u, d) for d in DECIMALS}
# ---------------- synthétique (300 zéros de référence, exposant 1/2 exact)
Rsyn = synthetic(u, TREF)
rows_s = free_pipeline(Rsyn, u, "synthétique libre")
ref_s = reference_pipeline(Rsyn, u)
ref_s_round = {d: reference_pipeline(Rsyn, u, d) for d in DECIMALS}

# ---------------- critères déclarés et mesures
ranks_z = [r["rank"] for r in rows_z]
check("P3 : les douze rangs identifiés par le pipeline libre sont 1..12 (validation après extraction)",
      sorted(ranks_z) == list(range(1, 13)), "rangs " + ", ".join(map(str, ranks_z)))
note("P3 erreur de hauteur T̂_j − T_j (référence à 30 chiffres), pipeline libre ζ",
     " ; ".join(f"j={r['rank']}: {r['dT']:+.6f}" for r in rows_z))
note("P3 décomposition β̂_libre − 1/2 = (β̂_libre − β̂_réf) + (β̂_réf − 1/2), ζ",
     " ; ".join(f"j={r['rank']}: total {r['err_total']:+.5f} = hauteur {r['err_height']:+.5f} + inversion {r['err_inv']:+.5f}"
                for r in rows_z))
shares = []
for r in rows_z:
    den = abs(r["err_height"]) + abs(r["err_inv"])
    shares.append(abs(r["err_height"]) / den if den > 0 else float("nan"))
note("P3 part de l'erreur de hauteur, |hauteur| / (|hauteur| + |inversion|), ζ",
     " ; ".join(f"j={r['rank']}: {s:.2f}" for r, s in zip(rows_z, shares)))
syn_by_rank = {r["rank"]: r for r in rows_s}
pairs = [(r, syn_by_rank.get(r["rank"])) for r in rows_z]
check("P6b : à hauteur exacte, erreur d'inversion ζ et synthétique différant de moins de 2e−3 sur les douze modes",
      all(s is not None and abs(r["err_inv"] - s["err_inv"]) < 2e-3 for r, s in pairs),
      " ; ".join(f"j={r['rank']}: ζ {r['err_inv']:+.5f}, syn {(s['err_inv'] if s else float('nan')):+.5f}" for r, s in pairs))
note("P3 pente dβ/dT au voisinage de T_j (h = 0,01), ζ", " ; ".join(f"j={r['rank']}: {r['dbdT']:+.4f}" for r in rows_z))
big = [r for r in rows_z if abs(r["err_height"]) > 1e-3]
check("P6d : prédiction linéaire (dβ/dT)(T̂ − T_j) = erreur de hauteur à 25 % près quand |erreur| > 1e−3",
      all(abs(r["err_height_linear"] - r["err_height"]) <= 0.25 * abs(r["err_height"]) for r in big),
      " ; ".join(f"j={r['rank']}: mesurée {r['err_height']:+.5f}, linéaire {r['err_height_linear']:+.5f}" for r in big)
      or "aucun mode avec |erreur de hauteur| > 1e−3")
note("P3 β̂ lu sur R_{k−1} (ζ) avec T_j arrondi à d décimales, écart à β̂(T_j exact)",
     " ; ".join(f"j={r['rank']}: " + " ".join(f"d{d}:{r['b_round'][d] - r['b_ref']:+.1e}" for d in DECIMALS) for r in rows_z))
note("P4 pipeline référence ζ (T_j exact à chaque étape) : β̂_j − 1/2",
     " ; ".join(f"j={m['k']}: {m['b'] - 0.5:+.5f} ± {m['se']:.5f}" for m in ref_z))
note("P4 pipeline référence synthétique (exposant 1/2 exact) : β̂_j − 1/2 = erreur de la méthode à hauteurs exactes",
     " ; ".join(f"j={m['k']}: {m['b'] - 0.5:+.5f}" for m in ref_s))
for d in DECIMALS:
    note(f"P4 pipeline référence ζ, T_j arrondi à {d} décimale(s) à toutes les étapes : β̂_j(d) − β̂_j(exact)",
         " ; ".join(f"j={m['k']}: {md['b'] - m['b']:+.1e}" for m, md in zip(ref_z, ref_z_round[d])))
check("P6c : arrondir T_j à 4 décimales déplace β̂_j de moins de 1e−3 sur les douze modes (pipeline référence ζ)",
      all(abs(md["b"] - m["b"]) < 1e-3 for m, md in zip(ref_z, ref_z_round[4])),
      f"écart max {max(abs(md['b'] - m['b']) for m, md in zip(ref_z, ref_z_round[4])):.1e}")
note("P4 écart max |β̂_j(d) − β̂_j(exact)| par nombre de décimales d, pipeline référence ζ",
     " ; ".join(f"d={d}: {max(abs(md['b'] - m['b']) for m, md in zip(ref_z, ref_z_round[d])):.1e}" for d in DECIMALS))
note("P4 même mesure, synthétique",
     " ; ".join(f"d={d}: {max(abs(md['b'] - m['b']) for m, md in zip(ref_s, ref_s_round[d])):.1e}" for d in DECIMALS))

# ---------------- sorties
with open(os.path.join(HERE, "e311b_separation.csv"), "w", newline="") as f:
    w = csv.writer(f)
    w.writerow(["k", "rang", "beta_certifie", "certification", "T_ref_30chiffres", "T_hat", "dT", "beta_hat_libre", "se_libre",
                "beta_hat_Tref", "se_Tref", "err_totale", "err_hauteur", "err_inversion", "dbeta_dT", "err_hauteur_lineaire",
                "part_hauteur"] + [f"beta_hat_Tref_arrondi_{d}" for d in DECIMALS]
               + ["beta_pipeline_ref", "beta_pipeline_ref_syn", "beta_hat_libre_syn", "err_inversion_syn"])
    for r, s, m, ms in zip(rows_z, shares, ref_z, ref_s):
        sy = syn_by_rank.get(r["rank"])
        w.writerow([r["k"], r["rank"], "0.5", certification(r["rank"]), r["T_ref_str"], f"{r['T_hat']:.6f}", f"{r['dT']:+.6f}",
                    f"{r['b_free']:.6f}", f"{r['se_free']:.6f}", f"{r['b_ref']:.6f}", f"{r['se_ref']:.6f}",
                    f"{r['err_total']:+.6f}", f"{r['err_height']:+.6f}", f"{r['err_inv']:+.6f}", f"{r['dbdT']:+.5f}",
                    f"{r['err_height_linear']:+.6f}", f"{s:.3f}"] + [f"{r['b_round'][d]:.6f}" for d in DECIMALS]
                   + [f"{m['b']:.6f}", f"{ms['b']:.6f}", f"{sy['b_free']:.6f}" if sy else "", f"{sy['err_inv']:+.6f}" if sy else ""])
metrics = dict(xmax=XMAX, K=K_MODES, L=L_WIN, decimals=DECIMALS, h_sens=H_SENS,
               zeta_free=[{k: v for k, v in r.items()} for r in rows_z], zeta_ref=ref_z,
               zeta_ref_round={d: ref_z_round[d] for d in DECIMALS}, syn_free=rows_s, syn_ref=ref_s,
               syn_ref_round={d: ref_s_round[d] for d in DECIMALS}, shares=shares, seconds=time.time() - T0)
json.dump(metrics, open(os.path.join(HERE, "e311b_metrics.json"), "w"), indent=1, default=str)

fig, ax = plt.subplots(1, 3, figsize=(16, 4.6))
rk = [r["rank"] for r in rows_z]
ax[0].bar(np.array(rk) - 0.2, [r["err_height"] for r in rows_z], 0.4, color=PAL[0], label="erreur de hauteur β̂(T̂) − β̂(T_j)")
ax[0].bar(np.array(rk) + 0.2, [r["err_inv"] for r in rows_z], 0.4, color=PAL[1], label="erreur d'inversion β̂(T_j) − 1/2")
ax[0].plot(rk, [syn_by_rank[r["rank"]]["err_inv"] if r["rank"] in syn_by_rank else np.nan for r in rows_z], "k_", ms=12,
           label="inversion, synthétique")
ax[0].axhline(0, color="#888", lw=1); ax[0].set_xlabel("rang j"); ax[0].set_ylabel("écart à 1/2"); ax[0].legend(fontsize=7)
ax[0].set_title("E311b — décomposition de β̂_j − 1/2 (ζ)")
for i, r in enumerate(rows_z):
    ax[1].plot(DECIMALS, [abs(ref_z_round[d][i]["b"] - ref_z[i]["b"]) + 1e-9 for d in DECIMALS], "o-", ms=3, lw=1,
               color=plt.cm.viridis(i / 11), label=f"j={r['rank']}" if i % 3 == 0 else None)
ax[1].set_yscale("log"); ax[1].set_xlabel("décimales conservées sur T_j"); ax[1].set_ylabel("|β̂_j(arrondi) − β̂_j(exact)|")
ax[1].legend(fontsize=7); ax[1].set_title("effet de l'arrondi des hauteurs (pipeline référence)")
ax[2].plot(rk, [r["dT"] for r in rows_z], "o", color=PAL[0], label="T̂_j − T_j (ζ)")
ax[2].plot([r["rank"] for r in rows_s], [r["dT"] for r in rows_s], "s", color=PAL[2], ms=4, label="synthétique")
ax[2].axhline(0, color="#888", lw=1); ax[2].set_xlabel("rang j"); ax[2].set_ylabel("erreur de hauteur"); ax[2].legend(fontsize=7)
ax[2].set_title("T̂_j − T_j, référence à 30 chiffres")
plt.tight_layout(); plt.savefig(os.path.join(HERE, "e311b_separation.png"), dpi=130)

with open(os.path.join(HERE, "e311b_output.md"), "w") as f:
    f.write("# E311b — séparation certifié / reconstruit / erreur d'inversion / erreur de hauteur\n\n")
    f.write(f"X = {XMAX:.0e}, K = {K_MODES}, L = {L_WIN}, {time.time() - T0:.0f} s. Hauteurs de référence mpmath à 30 chiffres.\n\n")
    f.write("| j | β certifié | certification | T_j (référence) | T̂_j | T̂_j − T_j | β̂_j (T̂) | β̂_j (T_j) | β̂_j − 1/2 | part hauteur | "
            "part inversion | β̂_j syn (T_j) − 1/2 |\n|---|---|---|---|---|---|---|---|---|---|---|---|\n")
    for r, s in zip(rows_z, shares):
        sy = syn_by_rank.get(r["rank"])
        f.write(f"| {r['rank']} | 1/2 | {certification(r['rank'])} | {r['T_ref_str'][:16]} | {r['T_hat']:.6f} | {r['dT']:+.6f} | "
                f"{r['b_free']:.6f} | {r['b_ref']:.6f} | {r['err_total']:+.6f} | {r['err_height']:+.6f} | {r['err_inv']:+.6f} | "
                f"{(sy['err_inv'] if sy else float('nan')):+.6f} |\n")
    f.write("\n## Contrôles et mesures\n\n" + "\n".join(LOG) + "\n")
print("\n".join(LOG)); print(f"total {time.time() - T0:.0f}s")
