#!/usr/bin/env python3
"""E333 — Architecture du champ de comptage : modes, contributions, contacts, résidus, limite spectrale, grammaire.

Canal J exact : J0(x) = F(x) + Σ_ρ b_ρ(x), F = li − log 2 + ∫_x^∞ dt/(t(t²−1) log t), b_ρ = −2 Re Ei(ρ log x).
Zéros publiés seulement (β = 1/2) : mpmath (N ≤ 10), Odlyzko (N > 10). Aucun zéro fabriqué ni déplacé,
aucune configuration hors ligne, aucun remplacement ni insertion. Le facteur x^(β−1/2) n'est jamais retiré :
pour les zéros publiés il vaut 1 identiquement ; les unités de chaque niveau sont écrites dans les tables.
Aucun écart n'est attribué à un zéro ; g_n (longueur) et D_n (correction de comptage) sont distincts ;
les contacts de Tour ne sont pas des événements premiers.

Parties A–H, une fonction par partie. Usage : python3 e333_counting_field.py
"""
import sys, json, time, math
from pathlib import Path
import numpy as np
import mpmath as mp
from scipy.special import expi, sici
from scipy.optimize import brentq
from scipy.stats import spearmanr

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "E330_ThreeZeroResultant"))
from resultant_common import zeros, sieve, counts, Fbg, b_ei, S_ei, corr_term, to_json  # noqa: E402
import matplotlib; matplotlib.use("Agg"); import matplotlib.pyplot as plt  # noqa: E402

BETA = 0.5
T3 = zeros(3)                       # mpmath, 30 chiffres
T5 = zeros(5000)                    # Odlyzko
TZ = {N: (zeros(N) if N <= 10 else T5[:N]) for N in [3, 10, 100, 1000, 5000]}
RES = {}
LOG = []
CHECKS = []


def say(*a):
    s = " ".join(str(t) for t in a); print(s, flush=True); LOG.append(s)


def check(name, ok, detail=""):
    CHECKS.append(dict(name=name, ok=bool(ok), detail=detail))
    say(f"  [{'PASS' if ok else 'FAIL'}] {name} : {detail}")


def phi(T, beta=BETA):
    return math.atan(T / beta)


def bcount(T, x, beta=BETA):
    """b(x) = −2 Re Ei(ρ log x), scalaire ou tableau, un seul zéro."""
    return -2 * np.real(expi(complex(beta, T) * np.log(np.asarray(x, float))))


def bdens(T, x, beta=BETA):
    x = np.asarray(x, float); return -2 * x ** (beta - 1) * np.cos(T * np.log(x)) / np.log(x)


def craw(T, x, beta=BETA):
    x = np.asarray(x, float); r = complex(beta, T)
    return -2 * np.real(x ** r / r)


def partial_sums(x, Ns, chunk=250):
    x = np.atleast_1d(np.asarray(x, float)); L = np.log(x); out = {}; acc = np.zeros_like(x); done = 0
    for N in sorted(Ns):
        if N <= 10:
            out[N] = (-2 * np.real(expi((0.5 + 1j * TZ[N])[:, None] * L[None, :]))).sum(0); continue
        while done < N:
            k = min(chunk, N - done); T = T5[done:done + k]
            acc += (-2 * np.real(expi((0.5 + 1j * T)[:, None] * L[None, :]))).sum(0); done += k
        out[N] = acc.copy()
    return out


def dens_sum(x, N, chunk=250):
    x = np.asarray(x, float); L = np.log(x); s = np.zeros_like(x); T = TZ[N] if N <= 10 else T5[:N]
    for i in range(0, len(T), chunk):
        s += np.cos(np.outer(T[i:i + chunk], L)).sum(0)
    return -2 * s / (np.sqrt(x) * L)


def boot_ci(v, f=np.mean, B=2000, seed=0):
    v = np.asarray(v); rng = np.random.default_rng(seed)
    if len(v) < 2: return [float("nan"), float("nan")]
    s = [f(v[rng.integers(0, len(v), len(v))]) for _ in range(B)]
    return [float(np.percentile(s, 2.5)), float(np.percentile(s, 97.5))]


rms = lambda v: float(np.sqrt(np.mean(np.asarray(v) ** 2)))
P1000 = sieve(1100); P1000 = P1000[P1000 <= 1000]


# =========================================================================== A
def part_A():
    say("\n=== A : contributions b_1, b_2, b_3, S_3, S_100, S_1000 sur un seul repère, x ∈ [2, 60], unités de comptage")
    xx = np.linspace(2.0, 60.0, 8001)
    B = b_ei(T3, xx); SS = partial_sums(xx, [3, 100, 1000]); Fx = Fbg(xx)
    P = sieve(70); _, J0x = counts(P, xx)
    check("A1 S_3 = b_1 + b_2 + b_3 (deux implémentations)", np.max(np.abs(B.sum(0) - SS[3])) < 1e-12,
          f"écart max {np.max(np.abs(B.sum(0) - SS[3])):.1e}")
    mp.mp.dps = 30
    worst = 0.0
    for x in [2.0, 7.3, 31.0, 59.0]:
        for t in T3:
            w = mp.mpc(0.5, t) * mp.log(x); ref = float(-2 * mp.re(-mp.e1(-w) + 1j * mp.pi))
            worst = max(worst, abs(ref - bcount(t, x)))
    check("A2 branche Ei(z) = −E1(−z) + iπ (Im z > 0) contre scipy", worst < 1e-12, f"écart max {worst:.1e}")
    with open(HERE / "E333_A_contributions.csv", "w") as f:
        f.write("x,F,J0,b1,b2,b3,S3,S100,S1000\n")
        for i in range(0, len(xx), 10):
            f.write(f"{xx[i]:.5f},{Fx[i]:.8f},{J0x[i]:.6f},{B[0,i]:.8f},{B[1,i]:.8f},{B[2,i]:.8f},"
                    f"{SS[3][i]:.8f},{SS[100][i]:.8f},{SS[1000][i]:.8f}\n")
    fig, ax = plt.subplots(figsize=(15, 7.5))
    ax.step(xx, J0x, where="post", color="black", lw=1.6, label="J0(x) (premiers et puissances, saut 1/k)")
    ax.plot(xx, Fx, color="#888888", lw=1.4, ls="--", label="fond F(x) = li − log 2 + ∫…")
    for j, c in zip(range(3), ["#e6550d", "#31a354", "#756bb1"]):
        ax.plot(xx, Fx + B[j], color=c, lw=0.9, alpha=0.8, label=f"F + b_{j+1}  (T = {T3[j]:.4f})")
    for N, c, lw in [(3, "#fd8d3c", 1.4), (100, "#6baed6", 1.2), (1000, "#08306b", 1.5)]:
        ax.plot(xx, Fx + SS[N], color=c, lw=lw, label=f"F + S_{N}")
    for p in P[P <= 60]: ax.axvline(p, color="#dddddd", lw=0.5, zorder=0)
    ax.set_xlim(2, 60); ax.set_xlabel("x (abscisse réelle ; traits : premiers)")
    ax.set_ylabel("unités de comptage (canal J)")
    ax.set_title("E333-A — fond, escalier, contributions individuelles et sommes, même repère, mêmes unités")
    ax.grid(alpha=0.25); ax.legend(fontsize=8, loc="upper left"); fig.tight_layout()
    fig.savefig(HERE / "E333_A_contributions.png", dpi=140); plt.close(fig)
    mask = np.isin(np.round(xx, 6), [])
    xs = xx[(xx > 2.5)]
    res = {N: rms((Fx + SS[N] - J0x)[xx > 2.5]) for N in [3, 100, 1000]}
    for N, v in res.items(): say(f"  RMS de (F + S_{N} − J0) sur ]2,5 ; 60] (grille) : {v:.4f}")
    amp = {j + 1: float(np.max(np.abs(B[j]))) for j in range(3)}
    say("  max |b_j| sur [2, 60] : " + ", ".join(f"b_{k} {v:.4f}" for k, v in amp.items()))
    RES["A"] = dict(rms_vs_J0=res, max_abs_b=amp)


# =========================================================================== B
def part_B():
    say("\n=== B : fréquences — période log 2π/T, période algébrique locale 2πx/T, D_k, demi-périodes par écart")
    out = {}
    for j, T in enumerate(T3):
        out[f"zero{j+1}"] = dict(T=float(T), log_period=2 * math.pi / T,
                                 alg_period={x: 2 * math.pi * x / T for x in [2, 10, 100, 1000]})
        say(f"  zéro {j+1} : T = {T:.6f}, période en u = log x : 2π/T = {2*math.pi/T:.5f} ; "
            f"période locale en x : 2πx/T = " + ", ".join(f"{2*math.pi*x/T:.3f} (x={x})" for x in [2, 10, 100, 1000]))
        k = np.arange(0, int(T * math.log(1000) / math.pi) + 2)
        Dk = np.exp((math.pi / 2 + k * math.pi) / T)
        ratio_err = np.max(np.abs(Dk[1:] / Dk[:-1] / math.exp(math.pi / T) - 1))
        lin = (np.diff(Dk) - math.pi * Dk[:-1] / T) / np.diff(Dk)
        pred = 1 - (math.exp(math.pi / T) - 1) ** -1 * math.pi / T  # erreur relative exacte de l'approximation linéaire
        check(f"B1 zéro {j+1} : D_(k+1)/D_k = e^(π/T)", ratio_err < 1e-13, f"écart relatif max {ratio_err:.1e}")
        check(f"B2 zéro {j+1} : (ΔD − πD/T)/ΔD = 1 − (π/T)/(e^(π/T) − 1) (constant, ≈ π/(2T))",
              np.max(np.abs(lin - pred)) < 1e-12, f"valeur {pred:.5f} ; π/(2T) = {math.pi/(2*T):.5f}")
        out[f"zero{j+1}"]["linear_rel_error"] = pred
    # demi-périodes par écart
    Tsel = {1: T5[0], 10: T5[9], 100: T5[99], 1000: T5[999]}
    a, b = P1000[:-1].astype(float), P1000[1:].astype(float); g = b - a
    rows = {}
    for n, T in Tsel.items():
        h = T * np.log(b / a) / math.pi
        approx = T * g / (math.pi * a)
        rows[n] = h
        out[f"halfperiods_zero{n}"] = dict(T=float(T), mean=float(h.mean()), min=float(h.min()), max=float(h.max()),
                                           frac_lt_1=float(np.mean(h < 1)), corr_with_g=float(np.corrcoef(h, g)[0, 1]),
                                           spearman_with_g_over_p=float(spearmanr(h, g / a)[0]),
                                           max_rel_err_Tg_over_pi_p=float(np.max(np.abs(approx / h - 1))))
        o = out[f"halfperiods_zero{n}"]
        say(f"  zéro {n:4d} (T = {T:.3f}) : demi-périodes par écart moyenne {o['mean']:.3f}, min {o['min']:.4f}, max {o['max']:.2f},"
            f" fraction < 1 : {o['frac_lt_1']:.3f} ; corr(h, g) {o['corr_with_g']:.3f} ; Spearman(h, g/p) {o['spearman_with_g_over_p']:.4f}")
        check(f"B3 zéro {n} : h_n = T log(p_(n+1)/p_n)/π est fonction de g_n/p_n seul (Spearman = 1)",
              abs(o["spearman_with_g_over_p"] - 1) < 1e-12, "identité, aucune lecture du zéro au-delà de T")
    with open(HERE / "E333_B_demi_periodes.csv", "w") as f:
        f.write("p,q,g," + ",".join(f"h_zero{n}" for n in Tsel) + "\n")
        for i in range(len(g)):
            f.write(f"{int(a[i])},{int(b[i])},{int(g[i])}," + ",".join(f"{rows[n][i]:.6f}" for n in Tsel) + "\n")
    fig, ax = plt.subplots(1, 2, figsize=(14, 5))
    for n, c in zip(Tsel, ["#e6550d", "#31a354", "#3182bd", "#08306b"]):
        ax[0].plot(a, rows[n], ".", ms=3, color=c, label=f"zéro {n} (T={Tsel[n]:.1f})")
    ax[0].axhline(1, color="k", lw=0.6); ax[0].set_yscale("log"); ax[0].set_xlabel("p_n")
    ax[0].set_ylabel("demi-périodes du zéro dans [p_n, p_(n+1)] (sans unité)"); ax[0].legend(fontsize=8)
    ax[0].set_title("h_n = T·log(p_(n+1)/p_n)/π")
    ax[1].plot(a, g, ".", ms=3, color="k"); ax[1].set_xlabel("p_n"); ax[1].set_ylabel("g_n = p_(n+1) − p_n (unités de x)")
    ax[1].set_title("longueurs des écarts (pour comparaison, objet distinct)")
    fig.tight_layout(); fig.savefig(HERE / "E333_B_frequences.png", dpi=140); plt.close(fig)
    RES["B"] = out


# =========================================================================== C
def part_C():
    say("\n=== C : amplitudes du zéro 1 — trois niveaux, unités explicites")
    T = T3[0]; r = complex(BETA, T); ar = abs(r)
    x = np.logspace(np.log10(2), 12, 400); u = np.log(x)
    U = np.exp(1j * T * u); W = np.exp((BETA - 0.5) * u) * np.exp(1j * T * u)
    env_dens = 2 * x ** (BETA - 1) / u
    E = expi(r * u); b = -2 * np.real(E); env_b = 2 * np.abs(E)
    asym = -2 * np.real(x ** r / (r * u)); env_asym = 2 * x ** BETA / (ar * u)
    relerr = np.abs(b - asym) / env_asym; pred = 1 / (ar * u)
    big = x > 1e4
    check("C1 |U| = 1", np.max(np.abs(np.abs(U) - 1)) < 1e-12, "niveau 1, sans unité")
    check("C2 |W| = e^((β−1/2)u) = 1 pour β = 1/2 (facteur présent, égal à 1, non retiré)",
          np.max(np.abs(np.abs(W) - 1)) < 1e-12, "niveau 2, sans unité")
    # b' log x = c' (identité) en quelques points
    xs = np.array([3.0, 17.0, 250.0, 9000.0]); h = 1e-6 * xs
    cprime = (craw(T, xs + h) - craw(T, xs - h)) / (2 * h)
    check("C3 b'(x)·log x = c'(x) (différences centrées)", np.max(np.abs(bdens(T, xs) * np.log(xs) - cprime) / np.abs(cprime).max()) < 1e-6,
          f"écart relatif max {np.max(np.abs(bdens(T, xs)*np.log(xs) - cprime)/np.abs(cprime).max()):.1e}")
    bp = (bcount(T, xs + h) - bcount(T, xs - h)) / (2 * h)
    check("C4 dérivée de b = −2 x^(β−1) cos(T log x)/log x", np.max(np.abs(bp - bdens(T, xs)) / np.abs(bdens(T, xs)).max()) < 1e-6,
          f"écart relatif max {np.max(np.abs(bp - bdens(T, xs))/np.abs(bdens(T, xs)).max()):.1e}")
    ratio = relerr[big] / pred[big]
    check("C5 erreur relative de l'asymptotique −2Re(x^ρ/(ρ log x)) ≈ 1/(|ρ| log x) (rapport ∈ [0,3 ; 1,7] au-delà de 10⁴, hors annulations)",
          np.median(ratio) > 0.3 and np.median(ratio) < 1.7, f"médiane du rapport {np.median(ratio):.3f}, max {ratio.max():.3f}")
    env_ratio = env_b / env_asym
    check("C6 enveloppe 2|Ei(ρ log x)| / (2x^β/(|ρ| log x)) → 1", abs(env_ratio[-1] - 1) < 0.01,
          f"à x = 10¹² : {env_ratio[-1]:.5f} ; à x = 2 : {env_ratio[0]:.3f}")
    with open(HERE / "E333_C_amplitudes.csv", "w") as f:
        f.write("x,absU,absW,env_density,b,env_b,asym,env_asym,relerr_asym,pred_1_over_rho_logx\n")
        for i in range(len(x)):
            f.write(f"{x[i]:.6e},{abs(U[i]):.12f},{abs(W[i]):.12f},{env_dens[i]:.6e},{b[i]:.6e},{env_b[i]:.6e},"
                    f"{asym[i]:.6e},{env_asym[i]:.6e},{relerr[i]:.6e},{pred[i]:.6e}\n")
    units = [
        ("U = e^{iTu}", "sans unité", "|U| = 1"),
        ("W = e^{(β−1/2)u} e^{iTu}", "sans unité ; facteur x^{β−1/2} = 1 pour β = 1/2", "|W| = 1"),
        ("b(x) = −2 Re Ei(ρ log x)", "unités de comptage (canal J, saut 1 par premier)", "enveloppe 2|Ei| ~ 2√x/(|ρ| log x)"),
        ("b'(x)", "comptage par unité de x", "enveloppe 2x^{β−1}/log x"),
        ("c(x) = −2 Re(x^ρ/ρ)", "unités du canal ψ (ψ − x, poids log p)", "enveloppe 2x^β/|ρ|"),
        ("c'(x) = b'(x)·log x", "ψ par unité de x", "enveloppe 2x^{β−1} (c' = −2 Re x^{ρ−1})"),
    ]
    for o, un, e in units: say(f"  unités : {o:28s} | {un:55s} | {e}")
    fig, ax = plt.subplots(1, 2, figsize=(14, 5))
    ax[0].loglog(x, np.abs(U), label="|U| (sans unité)"); ax[0].loglog(x, np.abs(W), "--", label="|W| (sans unité)")
    ax[0].loglog(x, env_dens, label="2x^(β−1)/log x (comptage / unité de x)")
    ax[0].loglog(x, env_b, label="2|Ei(ρ log x)| (comptage)"); ax[0].loglog(x, np.abs(b), lw=0.5, alpha=0.6, label="|b| (comptage)")
    ax[0].loglog(x, env_asym, ":", label="2x^β/(|ρ| log x) (comptage)")
    ax[0].set_xlabel("x"); ax[0].set_title("zéro 1 : niveaux et enveloppes (unités dans la légende)"); ax[0].legend(fontsize=7)
    ax[1].loglog(x, relerr, lw=0.6, label="|b − asymptotique| / enveloppe asymptotique")
    ax[1].loglog(x, pred, "k--", label="1/(|ρ| log x)"); ax[1].set_xlabel("x"); ax[1].legend(fontsize=8)
    ax[1].set_title("erreur relative de −2Re(x^ρ/(ρ log x))")
    fig.tight_layout(); fig.savefig(HERE / "E333_C_amplitudes.png", dpi=140); plt.close(fig)
    RES["C"] = dict(units=units, median_ratio_relerr_pred=float(np.median(ratio)), env_ratio_1e12=float(env_ratio[-1]),
                    env_ratio_2=float(env_ratio[0]))


# =========================================================================== D
def families(T, xmax=1000.0, xmin=2.0, beta=BETA):
    f = phi(T, beta); K = np.arange(-5, int(T * math.log(xmax) / math.pi) + 3)
    C = np.exp((f + K * math.pi) / T); D = np.exp((math.pi / 2 + K * math.pi) / T); Z = np.exp((f + math.pi / 2 + K * math.pi) / T)
    sel = lambda A: A[(A >= xmin) & (A <= xmax)]
    # B : zéros de b, encadrés par deux extrema consécutifs D_k, D_(k+1) (b monotone entre deux)
    Dall = D[(D >= 1.05) & (D <= xmax * 1.5)]
    Bz = []
    for lo, hi in zip(Dall[:-1], Dall[1:]):
        fl, fh = bcount(T, lo, beta), bcount(T, hi, beta)
        if fl * fh < 0: Bz.append(brentq(lambda t: bcount(T, t, beta), lo, hi, xtol=1e-15, rtol=1e-15))
    Bz = np.array(Bz)
    return sel(C), sel(D), sel(Z), sel(Bz), f


def inversion(A):
    """Inversion tangentielle depuis deux points consécutifs : T = π/log(A_(k+1)/A_k), β = T/tan(T log A_k)."""
    Tn = math.pi / np.log(A[1:] / A[:-1]); bn = Tn / np.tan(Tn * np.log(A[:-1])); return Tn, bn


def part_D():
    say("\n=== D : familles de contacts C, D, Z, B (séparées) pour les zéros 1, 2, 3 sur [2, 1000]")
    out = {}
    P = P1000.astype(float)
    # témoin de densité : points x_m = li^(-1)(m) (densité 1/log x), même nombre que de premiers
    mp.mp.dps = 20
    lis = [float(mp.findroot(lambda y: mp.li(y) - mp.li(2) - m, 2 + m * math.log(2 + m))) for m in range(len(P))]
    lis = np.array(lis)
    figdat = []
    for j, T in enumerate(T3):
        C, D, Z, Bz, f = families(T)
        o = dict(T=float(T), n=dict(C=len(C), D=len(D), Z=len(Z), B=len(Bz)))
        k = min(len(C), len(D))
        # aligner C_k et D_k par l'indice (même k) : D_k/C_k
        Kc = np.round((T * np.log(C) - f) / math.pi); Kd = np.round((T * np.log(D) - math.pi / 2) / math.pi)
        common = np.intersect1d(Kc, Kd)
        off = np.array([math.log(D[Kd == kk][0] / C[Kc == kk][0]) for kk in common])
        pred = math.atan(BETA / T) / T
        check(f"D1 zéro {j+1} : log(D_k/C_k) = arctan(β/T)/T", np.max(np.abs(off - pred)) < 1e-12,
              f"prédit {pred:.6e}, écart max {np.max(np.abs(off - pred)):.1e} ({len(common)} indices)")
        Kz = np.round((T * np.log(Z) - f - math.pi / 2) / math.pi); com2 = np.intersect1d(Kc, Kz)
        offz = np.array([math.log(Z[Kz == kk][0] / C[Kc == kk][0]) for kk in com2])
        check(f"D2 zéro {j+1} : log(Z_k/C_k) = π/(2T)", np.max(np.abs(offz - math.pi / (2 * T))) < 1e-12,
              f"π/(2T) = {math.pi/(2*T):.6f}")
        # B contre Z : décalage mesuré en u contre −arg(1 + 1/w)/T (premier ordre) et contre la phase exacte
        uB = np.log(Bz); uZ_near = np.array([np.log(Z[np.argmin(np.abs(np.log(Z) - ub))]) for ub in uB])
        meas = uB - uZ_near
        w = complex(BETA, T) * uB
        pred1 = -np.angle(1 + 1 / w) / T
        pred2 = -np.angle(1 + 1 / w + 2 / w ** 2 + 6 / w ** 3) / T
        e1 = np.abs(meas - pred1); e2 = np.abs(meas - pred2)
        say(f"  zéro {j+1} : {len(Bz)} zéros de b ; décalage u_B − u_Z mesuré de {meas.min():+.3e} à {meas.max():+.3e} ;"
            f" |mesuré − ordre 1| max {e1.max():.2e} ; |mesuré − ordre 3| max {e2.max():.2e}")
        check(f"D3 zéro {j+1} : u_B − u_Z ≈ −arg(1 + 1/(ρ log x))/T (ordre 1, erreur < 10 % du décalage hors x < 5)",
              np.all(e1[Bz > 5] < 0.1 * np.abs(meas[Bz > 5]) + 1e-12),
              f"erreur relative max {np.max(e1[Bz>5]/np.abs(meas[Bz>5])):.3f}")
        # inversion
        Tc, bc = inversion(C); Td, bd = inversion(D); Tz, bz = inversion(Z)
        check(f"D4 zéro {j+1} : inversion tangentielle sur C restitue (β, T)",
              np.max(np.abs(Tc - T)) < 1e-9 and np.max(np.abs(bc - BETA)) < 1e-8,
              f"|ΔT| max {np.max(np.abs(Tc-T)):.1e}, |Δβ| max {np.max(np.abs(bc-BETA)):.1e}")
        o["inversion"] = dict(C=dict(T=[float(Tc.min()), float(Tc.max())], beta=[float(bc.min()), float(bc.max())]),
                              D=dict(T=[float(Td.min()), float(Td.max())], beta=[float(bd.min()), float(bd.max())]),
                              Z=dict(T=[float(Tz.min()), float(Tz.max())], beta=[float(bz.min()), float(bz.max())]))
        if len(Bz) > 2:
            Tb, bb = inversion(Bz)
            o["inversion"]["B"] = dict(T=[float(Tb.min()), float(Tb.max())], beta=[float(bb.min()), float(bb.max())])
        say(f"  inversion appliquée à D : T ∈ [{Td.min():.6f}, {Td.max():.6f}], « β » ∈ [{bd.min():.2e}, {bd.max():.2e}] (tan infinie : 0, pas β)")
        say(f"  inversion appliquée à Z : « β » ∈ [{bz.min():.4f}, {bz.max():.4f}] (= −T²/β = {-T*T/BETA:.2f})")
        if len(Bz) > 2:
            say(f"  inversion appliquée à B : T ∈ [{Tb.min():.4f}, {Tb.max():.4f}], « β » ∈ [{bb.min():.3f}, {bb.max():.3f}]")
        check(f"D5 zéro {j+1} : l'inversion sur D ne donne pas β (donne ≈ 0)", np.max(np.abs(bd)) < 1e-6, "")
        # distances des premiers aux familles (en fraction de l'espacement π/T en u ; ∈ [0, 1/2])
        dist = {}
        for name, A in [("C", C), ("D", D), ("Z", Z), ("B", Bz)]:
            if len(A) < 2: continue
            lA = np.log(np.r_[A.min() * math.exp(-math.pi / T), A, A.max() * math.exp(math.pi / T)])
            dp = np.array([np.min(np.abs(lA - math.log(p))) for p in P]) * T / math.pi
            dl = np.array([np.min(np.abs(lA - math.log(p))) for p in lis]) * T / math.pi
            dist[name] = dict(primes_mean=float(dp.mean()), primes_frac_lt_eighth_period=float(np.mean(dp < 0.25)),
                              primes_frac_lt_quarter_period=float(np.mean(dp <= 0.5 + 1e-12)),
                              lidensity_mean=float(dl.mean()), lidensity_frac_lt_eighth=float(np.mean(dl < 0.25)))
        o["prime_distances"] = dist
        say("  distances des 168 premiers (fraction de l'espacement π/T, ∈ [0, ½]) : " +
            " ; ".join(f"{k}: moy {v['primes_mean']:.3f}, < ¼ esp. {v['primes_frac_lt_eighth_period']:.3f} "
                        f"(témoin li⁻¹ : {v['lidensity_mean']:.3f}, {v['lidensity_frac_lt_eighth']:.3f})" for k, v in dist.items()))
        say("  (« à moins d'un quart de période locale » = ½ espacement : satisfait par TOUT point, fraction 1 par construction)")
        out[f"zero{j+1}"] = o
        figdat.append((T, C, D, Z, Bz))
        with open(HERE / f"E333_D_contacts_zero{j+1}.csv", "w") as fh:
            fh.write("famille,x,u\n")
            for name, A in [("C", C), ("D", D), ("Z", Z), ("B", Bz)]:
                for a in A: fh.write(f"{name},{a:.15g},{math.log(a):.15g}\n")
    fig, axs = plt.subplots(3, 1, figsize=(14, 8), sharex=True)
    for ax, (T, C, D, Z, Bz) in zip(axs, figdat):
        xx = np.linspace(2, 60, 6000); ax.plot(xx, craw(T, xx) / (2 * xx ** BETA / abs(complex(BETA, T))), color="#bbbbbb", lw=0.8, label="c/(2x^β/|ρ|) (sans unité)")
        ax.plot(xx, bcount(T, xx) / (2 * np.abs(expi(complex(BETA, T) * np.log(xx)))), color="#9ecae1", lw=0.8, label="b/(2|Ei|) (sans unité)")
        for name, A, mk, c in [("C", C, "v", "#e6550d"), ("D", D, "o", "#31a354"), ("Z", Z, "s", "#756bb1"), ("B", Bz, "x", "#08306b")]:
            A = A[A <= 60]; ax.plot(A, np.full(len(A), {"C": 1.15, "D": 1.3, "Z": 1.45, "B": 1.6}[name]), mk, ms=4, color=c, ls="", label=name)
        for p in sieve(60): ax.axvline(p, color="#eeeeee", lw=0.6, zorder=0)
        ax.set_title(f"T = {T:.4f}", fontsize=9); ax.set_ylim(-1.2, 1.75)
    axs[0].legend(fontsize=7, ncol=6, loc="lower right"); axs[-1].set_xlabel("x (traits : premiers ; P = événements, non tracés comme contacts)")
    fig.suptitle("E333-D — familles C (contact d'enveloppe de c), D (extrema), Z (zéros de c), B (zéros de b), séparées")
    fig.tight_layout(); fig.savefig(HERE / "E333_D_contacts.png", dpi=140); plt.close(fig)
    RES["D"] = out


# =========================================================================== E
def gap_data():
    P = P1000; a, b = P[:-1], P[1:]
    pi0, J0p = counts(P, P.astype(float)); Fp = Fbg(P.astype(float))
    D = np.diff(J0p - Fp); dJ = np.diff(J0p); g = b - a
    internal = np.array([dj - 1 > 1e-12 for dj in dJ])
    return a, b, g, D, dJ, internal, J0p, Fp


def part_E():
    say("\n=== E : mêmes 167 écarts, E_(n,N) = D_n − ΔS_N, N = 3, 10, 100, 1000, 5000")
    a, b, g, D, dJ, internal, J0p, Fp = gap_data()
    Sp = partial_sums(P1000.astype(float), [3, 10, 100, 1000, 5000])
    ref = json.load(open(HERE.parent / "E332_SuccessiveSumsSameGaps/E332_resultats.json"))["summary"]
    out = {}; Etab = {}
    for N in [3, 10, 100, 1000, 5000]:
        E = D - np.diff(Sp[N]); Etab[N] = E
        r = g * T5[N - 1] / (math.pi * a) if N > 10 else g * TZ[N][-1] / (math.pi * a)
        o = dict(rms=rms(E), max=float(np.max(np.abs(E))))
        check(f"E1 N={N} : RMS reproduit E332", abs(o["rms"] - ref[str(N)]["rms"]) < 1e-9 * max(1, ref[str(N)]["rms"]) + 1e-12,
              f"{o['rms']:.6e} contre {ref[str(N)]['rms']:.6e}")
        bins = {"g=1": g == 1, "g=2": g == 2, "g=4": g == 4, "g=6": g == 6, "g≥8": g >= 8}
        o["by_g"] = {k: dict(n=int(m.sum()), rms=rms(E[m]) if m.any() else None) for k, m in bins.items()}
        o["by_internal_power"] = {"avec": dict(n=int(internal.sum()), rms=rms(E[internal])),
                                  "sans": dict(n=int((~internal).sum()), rms=rms(E[~internal]))}
        res_m = r > 1
        o["resolution"] = dict(n_resolved=int(res_m.sum()), rms_resolved=rms(E[res_m]) if res_m.any() else None,
                               rms_unresolved=rms(E[~res_m]) if (~res_m).any() else None,
                               spearman_absE_r=float(spearmanr(np.abs(E), r)[0]))
        out[N] = o
        say(f"  N={N:5d} : RMS {o['rms']:.4e} ; par g : " + ", ".join(f"{k} (n={v['n']}) {v['rms']:.3e}" for k, v in o["by_g"].items() if v['rms'] is not None)
            + f" ; puissances internes : avec {o['by_internal_power']['avec']['rms']:.3e} (n={o['by_internal_power']['avec']['n']}),"
            f" sans {o['by_internal_power']['sans']['rms']:.3e} ; résolus r>1 : {o['resolution']['n_resolved']}/167"
            f" RMS {o['resolution']['rms_resolved']} / non résolus {o['resolution']['rms_unresolved']} ; Spearman(|E|, r) {o['resolution']['spearman_absE_r']:.3f}")
    with open(HERE / "E333_E_ecarts.csv", "w") as f:
        f.write("p,q,g,dJ0,puissance_interne,D_n," + ",".join(f"E_{N},r_{N}" for N in Etab) + "\n")
        for i in range(len(g)):
            f.write(f"{a[i]},{b[i]},{g[i]},{dJ[i]:.6f},{int(internal[i])},{D[i]:.8f}," +
                    ",".join(f"{Etab[N][i]:.4e},{g[i]*(T5[N-1] if N>10 else TZ[N][-1])/(math.pi*a[i]):.4f}" for N in Etab) + "\n")
    fig, ax = plt.subplots(figsize=(9, 6))
    for N, c in zip([100, 1000, 5000], ["#6baed6", "#2171b5", "#08306b"]):
        r = g * T5[N - 1] / (math.pi * a); ax.loglog(r, np.abs(Etab[N]), ".", color=c, ms=4, label=f"N={N}")
    ax.axvline(1, color="k", lw=0.6); ax.set_xlabel("r = g_n·T_N/(π p_n)  (sans unité ; > 1 : écart résolu)")
    ax.set_ylabel("|E_(n,N)| (unités de comptage)"); ax.legend(); ax.set_title("E333-E — reste par écart contre résolution locale")
    fig.tight_layout(); fig.savefig(HERE / "E333_E_reste_resolution.png", dpi=140); plt.close(fig)
    RES["E"] = out
    return Etab


# =========================================================================== F
def part_F():
    say("\n=== F : limite spectrale — demi-saut, Gibbs, largeur ; détecteur de pics réimplémenté (grille en u)")
    gibbs_th = sici(math.pi)[0] / math.pi - 0.5
    y = brentq(lambda t: sici(t)[0] - 0.4 * math.pi, 0.1, 3.0)
    width_th = 2 * y / math.pi
    say(f"  théorie (noyau de Dirichlet, saut unité) : Si(π)/π − 1/2 = {gibbs_th:.5f} ; largeur 10–90 % = 2y/π·(pπ/T_N), Si(y) = 0,4π ⟹ {width_th:.4f}")
    P = sieve(1100); out = {"gibbs_theory": gibbs_th, "width_theory": width_th, "cases": {}}
    for p in [11, 97, 997]:
        for N in [100, 1000, 5000]:
            resol = p * math.pi / T5[N - 1]
            nb = min(p - P[P < p].max(), P[P > p].min() - p)
            if 6 * resol >= nb:
                say(f"   p={p} N={N} : non résolu (6·pπ/T_N = {6*resol:.2f} ≥ écart voisin {nb})"); continue
            xx = np.linspace(p - 6 * resol, p + 6 * resol, 4001)
            tot = Fbg(xx) + partial_sums(xx, [N])[N]; _, J0x = counts(P, xx); err = tot - J0x
            at_p = float(np.interp(p, xx, err)); over = float(np.max(err[xx > p]))
            Jm, Jp = J0x[xx < p][-1], J0x[xx > p][0]
            yy = tot - (Jm + Jp) / 2 + 0.5
            c = np.where((yy[:-1] < 0.1) & (yy[1:] >= 0.1))[0]; d = np.where((yy[:-1] < 0.9) & (yy[1:] >= 0.9))[0]
            width = float(xx[d[-1]] - xx[c[0]])
            out["cases"][f"{p}_{N}"] = dict(at_p=at_p, overshoot=over, width=width, resol=resol, ratio=width / resol)
            say(f"   p={p:4d} N={N:5d} : (F+S_N−J0)(p) {at_p:+.2e} ; dépassement {over:.4f} ; largeur/(pπ/T_N) {width/resol:.4f}")
    cs = out["cases"]
    check("F1 valeur au saut → demi-saut (|·| < 5·10⁻³ à N = 5000)", all(abs(cs[f"{p}_5000"]["at_p"]) < 5e-3 for p in [11, 97, 997]),
          ", ".join(f"{cs[f'{p}_5000']['at_p']:+.1e}" for p in [11, 97, 997]))
    check("F2 dépassement ≈ Si(π)/π − 1/2 (|écart| < 0,01, cas résolus N ≥ 1000)",
          all(abs(v["overshoot"] - gibbs_th) < 0.01 for k, v in cs.items() if not k.endswith("_100")),
          ", ".join(f"{k}:{v['overshoot']:.4f}" for k, v in cs.items()))
    rat = [v["ratio"] for k, v in cs.items() if not k.endswith("_100")]
    check("F3 largeur 10–90 % / (pπ/T_N) ≈ 2y/π (|écart| < 0,05)", all(abs(r - width_th) < 0.05 for r in rat),
          f"mesuré {min(rat):.3f}–{max(rat):.3f}, théorie {width_th:.3f}")
    # détecteur de pics réimplémenté : grille uniforme en u, pas π/(20 T_N), départ x0 ∈ {2,0 ; 1,5}
    say("  détecteur : hauteur réduite S_N'·πx/T_N, maxima locaux, tolérance pπ/(2T_N), plage xπ/T_N < 1 ; seuils 0,4–0,8")
    pk = {}
    pw = {4: .5, 8: 1 / 3, 9: .5, 16: .25, 25: .5, 27: 1 / 3, 32: .2, 49: .5, 64: 1 / 6, 81: .25, 121: .5, 125: 1 / 3,
          128: 1 / 7, 169: .5, 243: .2, 256: .125, 289: .5, 343: 1 / 3, 361: .5, 512: 1 / 9, 529: .5, 625: .25, 729: 1 / 6, 841: .5, 961: .5}
    for N in [100, 1000, 5000]:
        TN = T5[N - 1]; hi = min(1000.0, TN / math.pi)
        for x0 in [2.0, 1.5]:
            du = math.pi / (20 * TN); u = np.arange(math.log(x0), math.log(hi) + du, du); xx = np.exp(u)
            red = dens_sum(xx, N) * math.pi * xx / TN
            loc = np.where((red[1:-1] > red[:-2]) & (red[1:-1] >= red[2:]))[0] + 1
            Pr = P[P <= hi - 1]
            for th in [0.4, 0.5, 0.6, 0.7, 0.8]:
                peaks = xx[loc[red[loc] >= th]]
                tol = lambda e: e * math.pi / (2 * TN)
                found = [int(p) for p in Pr if len(peaks) and np.min(np.abs(peaks - p)) < tol(p)]
                extra = [float(t) for t in peaks if np.min(np.abs(Pr - t)) >= tol(t)]
                at_pw = [k for k in pw if k <= hi and len(peaks) and np.min(np.abs(peaks - k)) < tol(k)]
                other = [t for t in extra if not any(abs(t - k) < tol(k) for k in pw)]
                pk[f"N{N}_x0{x0}_th{th}"] = dict(range=hi, primes=len(Pr), found=len(found), missed=[int(p) for p in Pr if p not in found],
                                                 peaks_at_prime_powers=at_pw, other_peaks=len(other))
            r6 = pk[f"N{N}_x0{x0}_th0.6"]
            say(f"   N={N:5d} départ x0={x0} plage [{x0},{hi:.0f}] : " + " ; ".join(
                f"seuil {th}: {pk[f'N{N}_x0{x0}_th{th}']['found']}/{len(Pr)} (puiss. {len(pk[f'N{N}_x0{x0}_th{th}']['peaks_at_prime_powers'])}, autres {pk[f'N{N}_x0{x0}_th{th}']['other_peaks']})"
                for th in [0.4, 0.5, 0.6, 0.7, 0.8]) + f" ; manqués à 0,6 : {r6['missed']}")
    check("F4 détecteur réimplémenté, x0 = 2,0, seuil 0,6, N = 5000 : 167/168 (2 manqué, bord), comme E332",
          pk["N5000_x02.0_th0.6"]["found"] == 167 and pk["N5000_x02.0_th0.6"]["missed"] == [2], str(pk["N5000_x02.0_th0.6"]["missed"]))
    check("F5 départ de grille x0 = 1,5 : le premier 2 est retrouvé (manque d'E332 = effet de bord)",
          2 not in pk["N5000_x01.5_th0.6"]["missed"], f"manqués {pk['N5000_x01.5_th0.6']['missed']}")
    out["peaks"] = pk
    # figure de sensibilité
    fig, ax = plt.subplots(figsize=(8, 5))
    for N, c in zip([100, 1000, 5000], ["#6baed6", "#2171b5", "#08306b"]):
        th = [0.4, 0.5, 0.6, 0.7, 0.8]
        ax.plot(th, [pk[f"N{N}_x01.5_th{t}"]["found"] / pk[f"N{N}_x01.5_th{t}"]["primes"] for t in th], "o-", color=c, label=f"N={N} premiers")
        ax.plot(th, [len(pk[f"N{N}_x01.5_th{t}"]["peaks_at_prime_powers"]) / max(1, pk[f"N{N}_x01.5_th{t}"]["primes"]) for t in th], "s--", color=c, alpha=0.6, label=f"N={N} pics aux puissances (÷ #premiers)")
    ax.set_xlabel("seuil de hauteur réduite"); ax.set_ylabel("fraction"); ax.legend(fontsize=8); ax.grid(alpha=0.3)
    ax.set_title("E333-F — sensibilité du détecteur (départ x0 = 1,5)")
    fig.tight_layout(); fig.savefig(HERE / "E333_F_seuils.png", dpi=140); plt.close(fig)
    RES["F"] = out


# =========================================================================== G
def part_G():
    say("\n=== G : aux contacts C_k du zéro 1 — quel objet est C_k")
    T = T3[0]; r = complex(BETA, T); f = phi(T)
    K = np.arange(0, 60); C = np.exp((f + K * math.pi) / T); m = (C >= 2) & (C <= 1000); K, C = K[m], C[m]
    b1 = bcount(T, C); bp = bdens(T, C); cn = craw(T, C) / (2 * C ** BETA / abs(r))
    Sx = partial_sums(C, [100, 5000]); _, J0c = counts(sieve(1100), C); Fc = Fbg(C)
    E100 = Sx[100] - (J0c - Fc); E5000 = Sx[5000] - (J0c - Fc)
    P = sieve(1100).astype(float)
    dp = np.array([np.min(np.abs(P - c)) for c in C])
    rows = []
    for i in range(len(C)):
        rows.append(dict(k=int(K[i]), C=float(C[i]), b1=float(b1[i]), b1prime=float(bp[i]), c_over_env=float(cn[i]),
                         S100_minus_corr=float(E100[i]), S5000_minus_corr=float(E5000[i]), dist_nearest_prime=float(dp[i])))
    check("G1 c(C_k)/(2C_k^β/|ρ|) = −(−1)^k·… = ±1 (contact d'enveloppe du terme brut)", np.max(np.abs(np.abs(cn) - 1)) < 1e-12,
          f"{len(C)} contacts, écart max {np.max(np.abs(np.abs(cn) - 1)):.1e}, signes alternés {bool(np.all(np.diff(np.sign(cn)) != 0))}")
    check("G2 b_1'(C_k) ≠ 0 : C_k n'est pas un extremum de b_1 (ni de c ; les extrema sont D_k)",
          np.min(np.abs(bp) / (2 * C ** (BETA - 1) / np.log(C))) > 0.03,
          f"|cos(T log C_k)| = sin(arctan(β/T))... min {np.min(np.abs(bp) / (2*C**(BETA-1)/np.log(C))):.5f} = β/|ρ| = {BETA/abs(r):.5f}")
    check("G3 b_1(C_k) ≠ 0 : C_k n'est pas un zéro de b_1", np.min(np.abs(b1)) > 1e-3, f"min |b_1(C_k)| {np.min(np.abs(b1)):.4f}")
    check("G4 C_k n'est pas un événement premier (aucun C_k entier ; distance au premier le plus proche > 0)",
          np.min(np.abs(C - np.round(C))) > 1e-6, f"distance min à un premier {dp.min():.4f}")
    say(f"  à N = 5000, |S_N − (J0 − F)| aux C_k : médiane {np.median(np.abs(E5000)):.4f}, max {np.max(np.abs(E5000)):.4f} ;"
        f" N = 100 : médiane {np.median(np.abs(E100)):.4f}")
    with open(HERE / "E333_G_contacts_zero1.csv", "w") as fh:
        fh.write(",".join(rows[0].keys()) + "\n")
        for rr in rows: fh.write(",".join(f"{v}" for v in rr.values()) + "\n")
    RES["G"] = dict(n=len(C), rows=rows)


# =========================================================================== H
def part_H(Etab):
    say("\n=== H : grammaire — transitions mod 6 et magnitudes ; identité D_n = ΔJ0 − ΔF par écart")
    a, b, g, D, dJ, internal, J0p, Fp = gap_data()
    # identité ΔJ0 = 1 + Σ_{p^k ∈ ]p_n, p_(n+1)[} 1/k
    P = P1000
    pw = {}
    for p in P:
        z, k = int(p) ** 2, 2
        while z <= 1000: pw[z] = 1 / k; z *= int(p); k += 1
    pred = np.array([1 + sum(v for z, v in pw.items() if a[i] < z < b[i]) for i in range(len(a))])
    check("H1 ΔJ0 = 1 + Σ puissances internes 1/k (demi-saut aux deux bornes)", np.max(np.abs(pred - dJ)) < 1e-12,
          f"écart max {np.max(np.abs(pred - dJ)):.1e}")
    mp.mp.dps = 25
    dF = np.array([float(mp.quad(lambda t: (1 - 1 / (t * (t * t - 1))) / mp.log(t), [a[i], b[i]])) for i in range(len(a))])
    check("H2 ΔF = ∫ (1 − 1/(t(t²−1)))/log t dt sur chaque écart", np.max(np.abs(dF - np.diff(Fp))) < 1e-10,
          f"écart max {np.max(np.abs(dF - np.diff(Fp))):.1e}")
    check("H3 D_n = ΔJ0 − ΔF (identité par écart)", np.max(np.abs(D - (pred - dF))) < 1e-10, f"écart max {np.max(np.abs(D - (pred - dF))):.1e}")
    m = a > 3
    tr = np.array([f"t{a[i] % 6}{b[i] % 6}" for i in range(len(a))])
    out = {"by_transition": {}, "by_g": {}}
    for t in ["t11", "t15", "t51", "t55"]:
        s = m & (tr == t)
        out["by_transition"][t] = dict(n=int(s.sum()), g_values=sorted(set(int(v) for v in g[s])),
                                       D_mean=float(D[s].mean()), D_mean_ci=boot_ci(D[s]),
                                       E100_rms=rms(Etab[100][s]), E100_rms_ci=boot_ci(Etab[100][s], rms),
                                       E5000_rms=rms(Etab[5000][s]), E5000_rms_ci=boot_ci(Etab[5000][s], rms))
    for gg in sorted(set(int(v) for v in g[m])):
        s = m & (g == gg)
        if s.sum() < 3: continue
        out["by_g"][gg] = dict(n=int(s.sum()), D_mean=float(D[s].mean()), D_mean_ci=boot_ci(D[s]),
                               E5000_rms=rms(Etab[5000][s]), E5000_rms_ci=boot_ci(Etab[5000][s], rms))
    for t, v in out["by_transition"].items():
        say(f"  {t} (n={v['n']}, g ∈ {v['g_values'][:6]}{'…' if len(v['g_values'])>6 else ''}) : moyenne D {v['D_mean']:+.3f} "
            f"[{v['D_mean_ci'][0]:+.3f}, {v['D_mean_ci'][1]:+.3f}] ; RMS E_100 {v['E100_rms']:.3f} ; RMS E_5000 {v['E5000_rms']:.4f} [{v['E5000_rms_ci'][0]:.4f}, {v['E5000_rms_ci'][1]:.4f}]")
    for gg, v in out["by_g"].items():
        say(f"  g={gg:2d} (n={v['n']:3d}) : moyenne D {v['D_mean']:+.3f} [{v['D_mean_ci'][0]:+.3f}, {v['D_mean_ci'][1]:+.3f}] ; RMS E_5000 {v['E5000_rms']:.4f}")
    check("H4 classe d'écart mod 6 = transition (g ≡ 0 ⟺ t11/t55, g ≡ 4 ⟺ t15, g ≡ 2 ⟺ t51)",
          all(((g[i] % 6 == 0) == (tr[i] in ("t11", "t55"))) and ((g[i] % 6 == 4) == (tr[i] == "t15")) and ((g[i] % 6 == 2) == (tr[i] == "t51"))
              for i in range(len(g)) if m[i]), "identité")
    approx = 1 - g / np.log(a)
    out["corr_D_vs_1_minus_g_over_logp"] = float(np.corrcoef(D, approx)[0, 1])
    say(f"  corr(D_n, 1 − g_n/log p_n) = {out['corr_D_vs_1_minus_g_over_logp']:.4f} (conséquence de l'identité H3, pas une loi)")
    with open(HERE / "E333_H_grammaire.csv", "w") as fh:
        fh.write("p,q,g,transition,dJ0,dF,D_n,E_100,E_5000\n")
        for i in range(len(a)):
            fh.write(f"{a[i]},{b[i]},{g[i]},{tr[i] if m[i] else 'NA'},{dJ[i]:.6f},{dF[i]:.10f},{D[i]:.10f},{Etab[100][i]:.4e},{Etab[5000][i]:.4e}\n")
    fig, ax = plt.subplots(1, 2, figsize=(13, 5))
    ts = ["t11", "t15", "t51", "t55"]
    ax[0].boxplot([D[m & (tr == t)] for t in ts], tick_labels=ts); ax[0].set_ylabel("D_n (unités de comptage)")
    ax[0].set_title("correction exacte par transition (pas de causalité)")
    ax[1].boxplot([Etab[5000][m & (tr == t)] for t in ts], tick_labels=ts); ax[1].set_ylabel("E_(n,5000) (unités de comptage)")
    ax[1].set_title("reste après 5000 zéros, par transition")
    fig.tight_layout(); fig.savefig(HERE / "E333_H_grammaire.png", dpi=140); plt.close(fig)
    RES["H"] = out


if __name__ == "__main__":
    t0 = time.time()
    part_A(); part_B(); part_C(); part_D()
    Etab = part_E(); part_F(); part_G(); part_H(Etab)
    npass = sum(c["ok"] for c in CHECKS); nfail = len(CHECKS) - npass
    say(f"\nBILAN : {npass} PASS, {nfail} FAIL ; durée {time.time()-t0:.0f} s")
    for c in CHECKS:
        if not c["ok"]: say(f"  FAIL : {c['name']} — {c['detail']}")
    json.dump(to_json(dict(results=RES, checks=CHECKS)), open(HERE / "E333_resultats.json", "w"), indent=1, ensure_ascii=False)
    (HERE / "E333_journal.txt").write_text("\n".join(LOG) + "\n")
