#!/usr/bin/env python3
"""E332 — Sommes successives S_N sur les MÊMES écarts premiers, canal J exact.

Canal J (comptage pondéré, saut 1 en chaque premier, 1/k en chaque p^k) :
    J0(x) = F(x) + Σ_ρ b_ρ(x),  F(x) = li(x) − log 2 + ∫_x^∞ dt/(t(t²−1) log t),  b_ρ(x) = −2 Re Ei(ρ log x),
J0 au demi-saut. Tous les zéros contribuent au même écart : on n'attribue aucun écart à un zéro.
Objet suivi, écart par écart : la correction arithmétique exacte D_n = Δ(J0 − F) sur [p_n, p_{n+1}]
contre l'incrément ΔS_N de la somme des N premiers zéros, N = 3, 10, 100, 1000, 5000.
On distingue la longueur g_n = p_{n+1} − p_n de la variation de comptage ΔJ0 = 1 + Σ_{p^k ∈ ]p_n, p_{n+1}[} 1/k.
Limite spectrale : une somme finie de contributions continues ne porte pas les sauts ; on mesure la valeur au saut
(demi-saut), le dépassement de Gibbs et la largeur de transition, puis la localisation des événements par les pics
de la densité F' + S_N'. Aucun zéro fabriqué, aucune normalisation : hauteurs de mpmath (N ≤ 10) et d'Odlyzko.
"""
import sys, json, time
from pathlib import Path
import numpy as np
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "E330_ThreeZeroResultant"))
from resultant_common import zeros, sieve, counts, Fbg
from scipy.special import expi
import matplotlib; matplotlib.use("Agg"); import matplotlib.pyplot as plt

NS = [3, 10, 100, 1000, 5000]
TZ = {N: zeros(N) for N in NS}          # N ≤ 10 : mpmath ; sinon Odlyzko (préfixes du même fichier)
T5 = TZ[5000]
assert np.allclose(TZ[100], T5[:100]) and np.allclose(TZ[3], T5[:3], atol=1e-6)

def partial_sums(x, Ns=NS, chunk=250):
    """S_N(x) pour chaque N de Ns, par accumulation des zéros dans l'ordre des hauteurs."""
    x = np.atleast_1d(np.asarray(x, float)); L = np.log(x); out = {}; acc = np.zeros_like(x); done = 0
    small = {N: TZ[N] for N in Ns if N <= 10}
    for N in Ns:
        if N <= 10:
            out[N] = (-2 * np.real(expi((0.5 + 1j * small[N])[:, None] * L[None, :]))).sum(0); continue
        while done < N:
            k = min(chunk, N - done); T = T5[done:done + k]
            acc += (-2 * np.real(expi((0.5 + 1j * T)[:, None] * L[None, :]))).sum(0); done += k
        out[N] = acc.copy()
    return out

def dens_partial(x, N):
    """Densité S_N'(x) = −2/(√x log x) Σ_j cos(T_j log x) (dérivée exacte de b_ρ, ρ = 1/2 + iT)."""
    x = np.asarray(x, float); L = np.log(x); s = np.zeros_like(x); T = TZ[N] if N <= 10 else T5[:N]
    for i in range(0, len(T), 250):
        s += np.cos(np.outer(T[i:i + 250], L)).sum(0)
    return -2 * s / (np.sqrt(x) * L)

log = []
def say(*a):
    s = " ".join(str(t) for t in a); print(s, flush=True); log.append(s)

t0 = time.time()
XMAX = 1000
P = sieve(XMAX + 50); P = P[P <= XMAX]
pi0, J0p = counts(P, P.astype(float))
Fp = Fbg(P.astype(float)); Sp = partial_sums(P.astype(float))
a, b = P[:-1], P[1:]
D = np.diff(J0p - Fp)                         # correction arithmétique exacte par écart (demi-saut aux bornes)
dJ = np.diff(J0p); g = b - a
rows = []
say(f"[écarts] {len(D)} écarts premiers de 2 à {P[-1]} ; ΔJ0 = 1 + puissances internes ; g = longueur (non reconstruite)")
summary = {}
for N in NS:
    dS = np.diff(Sp[N]); r = D - dS
    summary[N] = dict(rms=float(np.sqrt(np.mean(r**2))), max=float(np.max(np.abs(r))),
                      rms_D=float(np.sqrt(np.mean(D**2))), sign=float(np.mean(np.sign(dS) == np.sign(D))),
                      corr=float(np.corrcoef(dS, D)[0, 1]))
    say(f"[N={N:5d}] reste par écart : RMS {summary[N]['rms']:.2e}  max {summary[N]['max']:.2e}"
        f"  (RMS de la correction {summary[N]['rms_D']:.3f}) ; signes {summary[N]['sign']:.3f} ; corr {summary[N]['corr']:.4f}")
# décroissance en N par tranche d'abscisse
for lo, hi in [(2, 30), (30, 200), (200, 1000)]:
    m = (a >= lo) & (b <= hi)
    rr = [np.sqrt(np.mean((D[m] - np.diff(Sp[N])[m])**2)) for N in NS[2:]]
    slope = np.polyfit(np.log(NS[2:]), np.log(rr), 1)[0]
    say(f"[décroissance] écarts dans [{lo},{hi}] : RMS reste N=100/1000/5000 = " + " / ".join(f"{v:.2e}" for v in rr) + f" ; pente log-log {slope:.2f}")
    summary[f"slope_{lo}_{hi}"] = float(slope)
with open(HERE / "E332_ecarts.csv", "w") as f:
    f.write("p,q,g,dJ0,D_exact," + ",".join(f"dS_{N},reste_{N}" for N in NS) + "\n")
    for i in range(len(D)):
        f.write(f"{a[i]},{b[i]},{g[i]},{dJ[i]:.6f},{D[i]:.6f}," + ",".join(f"{np.diff(Sp[N])[i]:.6f},{D[i]-np.diff(Sp[N])[i]:.3e}" for N in NS) + "\n")

# limite spectrale : valeur au saut, Gibbs, largeur
say("[limite] au premier p : F + S_N(p) contre J0(p) au demi-saut ; dépassement après le saut ; largeur 10–90 %")
gib = {}
for p in [11, 97, 997]:
    for N in NS[2:]:
        w = 6 * p * np.pi / T5[N - 1]           # quelques largeurs de résolution p·π/T_N
        xx = np.linspace(p - w, p + w, 4001)
        S = partial_sums(xx, [N])[N]; tot = Fbg(xx) + S
        _, J0x = counts(P, xx)
        base_lo = J0x[0] - Fbg(xx[:1])[0] + Fbg(xx[:1])[0]
        jump = 1.0 if p not in (4, 8, 9) else 0.5
        Jm, Jp = J0x[xx < p][-1], J0x[xx > p][0]
        err = tot - J0x
        at_p = np.interp(p, xx, err)
        right = xx > p; over = np.max(err[right]) if Jp > Jm else np.nan
        # largeur : passage de 10 % à 90 % du saut de (F + S_N) − F(lisse)
        y = (tot - (Jm + Jp) / 2 + 0.5)
        c = np.where((y[:-1] < 0.1) & (y[1:] >= 0.1))[0]; d = np.where((y[:-1] < 0.9) & (y[1:] >= 0.9))[0]
        width = float(xx[d[-1]] - xx[c[0]]) if len(c) and len(d) else np.nan
        gib[(p, N)] = dict(at_p=float(at_p), overshoot=float(over), width=width, resol=float(p * np.pi / T5[N - 1]))
        resolved = 6 * p * np.pi / T5[N - 1] < min(p - P[P < p].max(), P[P > p].min() - p if (P > p).any() else 99)
        gib[(p, N)]["resolved"] = bool(resolved)
        if not resolved:
            say(f"   p={p:4d} N={N:5d} : résolution p·π/T_N = {p*np.pi/T5[N-1]:.3f} × 6 (fenêtre) ≥ écart voisin : saut non isolé, aucune mesure de Gibbs"); continue
        say(f"   p={p:4d} N={N:5d} : (F+S_N − J0)(p) = {at_p:+.4f} ; dépassement {over:+.4f} (Gibbs 0,0895) ; "
            f"largeur 10–90 % {width:.4f} ; p·π/T_N {p*np.pi/T5[N-1]:.4f} ; rapport {width/(p*np.pi/T5[N-1]):.3f}")

# localisation des événements : pics de la densité F' + S_N' (dérivée exacte, aucun lissage)
# Un saut de poids w en p donne, pour la troncature à T_N, un pic de hauteur ≈ w·T_N/(π p) au-dessus de la densité lisse
# (noyau de Dirichlet en u = log x), lobes secondaires ≈ 0,22 de la hauteur. On garde les pics dont la hauteur réduite
# (S_N'·π x/T_N) dépasse 0,6 (premiers, w = 1), seulement sur la plage où la résolution x·π/T_N est < 1 (écarts ≥ 2 séparés).
say("[événements] pics de S_N' de hauteur réduite S_N'·πx/T_N ≥ 0,6, sur la plage où la résolution xπ/T_N < 1")
pk = []
for N in [100, 1000, 5000]:
    xmax_res = T5[N - 1] / np.pi            # x·π/T_N < 1
    hi = min(XMAX, xmax_res)
    xx = np.linspace(2.0, hi, int(400 * hi) + 1)
    red = dens_partial(xx, N) * np.pi * xx / T5[N - 1]
    i = np.where((red[1:-1] > red[:-2]) & (red[1:-1] >= red[2:]) & (red[1:-1] >= 0.6))[0] + 1
    peaks = xx[i]
    Pr = P[P <= hi - 1]
    tol = lambda e: e * np.pi / (2 * T5[N - 1])
    found = [p for p in Pr if len(peaks) and np.min(np.abs(peaks - p)) < tol(p)]
    false = [t for t in peaks if np.min(np.abs(P - t)) >= tol(t)]
    # écarts retrouvés : différences entre pics consécutifs associés à des premiers consécutifs
    assoc = np.array([peaks[np.argmin(np.abs(peaks - p))] for p in found])
    ok_gaps = 0; tot_gaps = 0
    for k in range(len(Pr) - 1):
        tot_gaps += 1
        if Pr[k] in found and Pr[k + 1] in found:
            gg = assoc[found.index(Pr[k + 1])] - assoc[found.index(Pr[k])]
            if round(gg) == Pr[k + 1] - Pr[k]: ok_gaps += 1
    say(f"   N={N:5d} : plage [2, {hi:.0f}] ; {len(Pr)} premiers ; {len(found)} retrouvés ; {len(false)} pics hors premier ;"
        f" écarts g_n retrouvés à l'entier près {ok_gaps}/{tot_gaps} ; manqués {[int(p) for p in Pr if p not in found]}")
    pk.append(dict(N=N, range=float(hi), primes=len(Pr), found=len(found), false=len(false), gaps_ok=ok_gaps, gaps=tot_gaps))

# figure : un seul repère, x réel, unités de comptage
xx = np.linspace(2.0, 50.0, 12001)
SS = partial_sums(xx); Fx = Fbg(xx); pi0x, J0x = counts(sieve(60), xx)
fig, ax = plt.subplots(figsize=(15, 7.5))
cols = ["#c6dbef", "#9ecae1", "#6baed6", "#2171b5", "#08306b"]
ax.step(xx, J0x - Fx, where="post", color="black", lw=1.6, label="correction exacte J0(x) − F(x)  (premiers seuls)")
for N, c in zip(NS, cols):
    ax.plot(xx, SS[N], color=c, lw=1.3 if N < 5000 else 1.6, label=f"S_{N}(x) = Σ_{{j≤{N}}} −2 Re Ei(ρ_j log x)")
Pq = sieve(60); Pq = Pq[Pq <= 50]
_, J0p50 = counts(Pq, Pq.astype(float))
ax.plot(Pq, J0p50 - Fbg(Pq.astype(float)), "o", color="black", ms=4, label="J0 au demi-saut aux premiers")
for p in Pq: ax.axvline(p, color="#bbbbbb", lw=0.5, zorder=0)
for p, q in zip(Pq[:-1], Pq[1:]):
    d = np.interp(q, Pq, J0p50 - Fbg(Pq.astype(float))) - np.interp(p, Pq, J0p50 - Fbg(Pq.astype(float)))
    ax.annotate(f"{d:+.2f}", ((p + q) / 2, -1.55), ha="center", fontsize=7, color="#444444")
    ax.annotate("", (q, -1.42), (p, -1.42), arrowprops=dict(arrowstyle="<->", lw=0.6, color="#888888"))
ax.text(2.2, -1.75, "écarts premiers [p, q] ; valeur = correction exacte ΔJ0 − ΔF sur l'écart (ΔJ0 = 1 + puissances internes)", fontsize=7, color="#444444")
ax.set_xlabel("x (abscisse réelle ; traits verticaux : premiers)"); ax.set_ylabel("unités de comptage (canal J)")
ax.set_title("E332 — mêmes écarts premiers, sommes successives S_3, S_10, S_100, S_1000, S_5000 contre la correction exacte J0 − F")
ax.set_xlim(2, 50); ax.set_ylim(-1.9, 1.2); ax.grid(alpha=0.25); ax.legend(loc="upper right", fontsize=8)
fig.tight_layout(); fig.savefig(HERE / "E332_sommes_successives.png", dpi=150); fig.savefig(HERE / "E332_sommes_successives.svg")

# zoom limite spectrale autour de 23 (même canal, même repère)
fig, ax = plt.subplots(figsize=(10, 5.5))
xx = np.linspace(21.5, 24.5, 6001); SS = partial_sums(xx); Fx = Fbg(xx); _, J0x = counts(sieve(60), xx)
ax.step(xx, J0x - Fx, where="post", color="black", lw=1.6, label="J0 − F (saut 1 en 23)")
for N, c in zip(NS, cols): ax.plot(xx, SS[N], color=c, lw=1.3, label=f"S_{N}")
ax.axvline(23, color="#bbbbbb", lw=0.6)
ax.set_title("E332 — limite spectrale au saut x = 23 : demi-saut, dépassement de Gibbs, largeur ≈ 23·π/T_N")
ax.set_xlabel("x"); ax.set_ylabel("unités de comptage (canal J)"); ax.grid(alpha=0.25); ax.legend(fontsize=8)
fig.tight_layout(); fig.savefig(HERE / "E332_limite_spectrale_23.png", dpi=150)

json.dump(dict(summary={str(k): v for k, v in summary.items()},
               gibbs={f"{k[0]}_{k[1]}": v for k, v in gib.items()}, peaks=pk), open(HERE / "E332_resultats.json", "w"), indent=1)
say(f"durée {time.time()-t0:.0f} s")
(HERE / "E332_journal.txt").write_text("\n".join(log) + "\n")
