#!/usr/bin/env python3
"""E150 — Li / reste / hauteur / pente radiale, avec le monde témoin aux mêmes hauteurs (auteur, 2026-10-02).

Architecture testée (proposition de l'auteur) : Li → densité macroscopique ; hauteurs T_n → enroulement, résolution π/T_n ;
positions radiales β_n → pente d'amplitude du raffinement. Question : le raffinement exact autour du fond, lu sur les
premiers seuls, impose-t-il la pente 1/2, et rejette-t-il le monde témoin de mêmes hauteurs ?

Objets (rien d'autre que les premiers, les poids exacts, et les 300 hauteurs publiées d'Odlyzko) :
  ζ   : ψ(x) = Σ_{n≤x} Λ(n) ; fond x − log 2π − ½ log(1 − x⁻²) ; membres ρ_n = 1/2 + iT_n.
  W_δ : ζ(s−δ)ζ(s+δ) (monde témoin compilé, ShiftedWorld) ; ψ_W(x) = Σ_{n≤x} Λ(n)(n^δ + n^{−δ}) ; fond
        x^{1+δ}/(1+δ) + x^{1−δ}/(1−δ) + c_W + zéros triviaux ; membres ρ_n ± δ : MÊMES hauteurs T_n, β = 1/2 ± δ.
  S_δ : contrôle non-monde : arithmétique de ζ, membres déplacés en 1/2 ± δ aux mêmes hauteurs (formule, pas une fonction).
Panneaux :
  A. Fond Li : π(x) − Li(x) en quatre unités (% Li, comptage, distance log x·|R|, écarts premiers locaux).
  B. Hauteur → résolution : erreur de troncature ε_N (N = 1..300) et premier couple d'événements Λ ≠ 0 non séparé par
     la reconstruction à N membres, comparé au tamis de la Tour N (E151) et à π/T_N.
  C. Pente radiale lue sur l'arithmétique seule : amplitude de la fréquence T_n dans le reste normalisé e^{−u/2}R(e^u),
     fenêtre glissante en u = log x ; pente d log A_n/du = β_n − 1/2. ζ contre W_δ (mêmes T_n).
  D. Horizon : pente de croissance de max|R| par décade (ζ : 1/2 ; W_δ : 1/2 + δ) ; hauteur au-delà de laquelle un membre
     hors ligne de décalage d n'émerge pas du reste observé jusqu'à X.
"""
import math, os, time
import numpy as np
import mpmath as mp

t0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "e150_li_remainder_height_radial_slope_output.md")
T = np.array([float(l) for l in open(os.path.join(HERE, "data", "odlyzko_zeros1_first300.txt")) if l.strip()])
assert len(T) == 300
XMAX = 10 ** 8
DELTA = 0.1
out = []
P = out.append

# ---------- arithmétique exacte ----------
s = np.ones(XMAX + 1, dtype=bool); s[:2] = False
for i in range(2, int(XMAX ** .5) + 1):
    if s[i]: s[i * i::i] = False
PR = np.nonzero(s)[0]; del s
pp, lg = [], []
for p in PR[PR <= int(XMAX ** .5) + 1]:
    q = int(p) * int(p)
    while q <= XMAX: pp.append(q); lg.append(math.log(p)); q *= int(p)
EV = np.concatenate([PR.astype(np.float64), np.array(pp, dtype=np.float64)])
LW = np.concatenate([np.log(PR.astype(np.float64)), np.array(lg)])
o = np.argsort(EV); EV, LW = EV[o], LW[o]
CUM = np.cumsum(LW)
CUMW = np.cumsum(LW * (EV ** DELTA + EV ** (-DELTA)))


def psi(x):  # ψ normalisé (moyenne aux sauts sans importance sur une grille générique)
    i = np.searchsorted(EV, x, side="right")
    return np.where(i > 0, CUM[np.maximum(i - 1, 0)], 0.0)


def psiW(x):
    i = np.searchsorted(EV, x, side="right")
    return np.where(i > 0, CUMW[np.maximum(i - 1, 0)], 0.0)


def bg_zeta(x):
    return x - math.log(2 * math.pi) - 0.5 * np.log(1 - x ** -2.0)


mp.mp.dps = 30
cW = float(-mp.diff(mp.zeta, DELTA) / mp.zeta(DELTA) - mp.diff(mp.zeta, -DELTA) / mp.zeta(-DELTA))


def bg_W(x):
    v = x ** (1 + DELTA) / (1 + DELTA) + x ** (1 - DELTA) / (1 - DELTA) + cW
    for k in range(1, 60):  # zéros triviaux de ζ(s∓δ) en −2k ± δ
        v = v - x ** (DELTA - 2 * k) / (DELTA - 2 * k) - x ** (-DELTA - 2 * k) / (-DELTA - 2 * k)
    return v


def zero_sum(x, betas, N):  # Σ_{n≤N} 2 Re x^ρ/ρ
    u = np.log(x)[None, :]
    acc = np.zeros(u.shape[1])
    for k in range(0, N, 10):
        r = (betas[k:min(N, k + 10)] + 1j * T[k:min(N, k + 10)])[:, None]
        acc += 2 * np.real(np.exp(r * u) / r).sum(axis=0)
    return acc


# ---------- A. fond Li en quatre unités ----------
P("# E150 — Li / reste / hauteur / pente radiale (auteur, 2026-10-02)\n")
P(f"Données : premiers et puissances ≤ {XMAX:.0e} (crible), 300 hauteurs publiées d'Odlyzko ; monde témoin W_δ = ζ(s−δ)ζ(s+δ), "
  f"δ = {DELTA} (mêmes hauteurs, β = 1/2 ± δ) ; constante de W calculée par mpmath (c_W = {cW:.6f}).\n")
P("## A. Le fond Li : taille du reste en quatre unités\n")
P("| x | π(x) | Li(x) | R = π − Li | |R|/Li | |R| (comptage) | |R|·log x | écart local g | |R|·log x / g | (ψ − x)/√x |")
P("|---|---|---|---|---|---|---|---|---|---|")
for e in range(2, 9):
    x = 10 ** e
    pi_x = int(np.searchsorted(PR, x, side="right"))
    li = float(mp.li(x))
    R = pi_x - li
    i = np.searchsorted(PR, x)
    nxt = int(PR[i]) if i < len(PR) else next(m for m in range(x + 1, x + 1000)
                                               if all(m % int(p) for p in PR[PR <= int(m ** .5) + 1]))
    g = nxt - int(PR[i - 1])
    rpsi = (float(psi(np.array([float(x)]))[0]) - x) / math.sqrt(x)
    P(f"| 10^{e} | {pi_x} | {li:.1f} | {R:+.1f} | {abs(R) / li:.2e} | {abs(R):.1f} | {abs(R) * math.log(x):.1f} | {g} | "
      f"{abs(R) * math.log(x) / g:.1f} | {rpsi:+.3f} |")
P("\nLecture : en relatif le reste s'efface (10⁻¹ → 10⁻⁴) ; en comptage il croît (5 → 754) ; en distance il vaut de 5 à "
  "plusieurs centaines d'écarts premiers locaux : Li fixe l'échelle, pas les événements.\n")

# ---------- B. hauteur → résolution ----------
P("## B. Hauteur → résolution : la reconstruction à N membres contre le tamis de la Tour N\n")
NS = [1, 2, 5, 10, 20, 50, 100, 200, 300]
xs = np.exp(np.linspace(math.log(50), math.log(2e4), 60000))
exact = psi(xs)
P("| N | T_N | π/T_N | RMS ε_N (comptage, ε/log x) | RMS ε_N/√x | 1er couple non séparé (reconstruction) | log du rapport | "
  "1er couple de premiers dans une même cellule (Tour N) | log du rapport |")
P("|---|---|---|---|---|---|---|---|---|")
half = np.full(300, 0.5)
evs = EV[EV <= 2e4]
uu = np.linspace(math.log(1.5), math.log(2e4), 400000)


def first_unresolved(N):
    # densité reconstruite en u : e^u − 2 Σ e^{u/2} cos(T u)·… dérivée exacte de Σ 2Re x^ρ/ρ en u : 2 Re x^ρ
    d = np.exp(uu)  # dérivée du fond principal (constante et zéros triviaux négligeables)
    acc = np.zeros_like(uu)
    for k in range(0, N, 10):
        r = (0.5 + 1j * T[k:min(N, k + 10)])[:, None]
        acc += 2 * np.real(np.exp(r * uu[None, :])).sum(axis=0)
    dens = (d - acc) * np.exp(-uu)  # densité relative ; un pic par événement résolu
    mx = np.nonzero((dens[1:-1] > dens[:-2]) & (dens[1:-1] >= dens[2:]))[0] + 1
    peaks = uu[mx]
    le = np.log(evs)
    for a, b in zip(le[:-1], le[1:]):
        # séparé si un maximum distinct tombe dans chaque demi-intervalle propre
        m = 0.5 * (a + b)
        lo = peaks[(peaks > a - (b - a)) & (peaks < m)]
        hi = peaks[(peaks >= m) & (peaks < b + (b - a))]
        if len(lo) == 0 or len(hi) == 0:
            return math.exp(a), math.exp(b)
    return None


def tower_sieve(N):
    h = T[N - 1]
    phi = math.atan(h / 0.5)
    pr = PR[PR < 1e6].astype(np.float64)
    cells = np.ceil((h * np.log(pr) - phi) / math.pi)
    same = np.nonzero(cells[1:] == cells[:-1])[0]
    i = same[0]
    return int(pr[i]), int(pr[i + 1])


rowsB = []
for N in NS:
    rec = bg_zeta(xs) - zero_sum(xs, half, N)
    eps = exact - rec
    rms_c = float(np.sqrt(np.mean((eps / np.log(xs)) ** 2)))
    rms_s = float(np.sqrt(np.mean((eps / np.sqrt(xs)) ** 2)))
    fu = first_unresolved(N)
    ts = tower_sieve(N)
    lr = math.log(fu[1] / fu[0]) if fu else float("nan")
    rowsB.append((N, T[N - 1], rms_c, rms_s, fu, ts))
    P(f"| {N} | {T[N - 1]:.2f} | {math.pi / T[N - 1]:.4f} | {rms_c:.3f} | {rms_s:.4f} | "
      f"{'(%d, %d)' % (round(fu[0]), round(fu[1])) if fu else '—'} | {lr:.4f} | ({ts[0]}, {ts[1]}) | {math.log(ts[1] / ts[0]):.4f} |")
a = np.polyfit(np.log([r[1] for r in rowsB[2:]]), np.log([r[3] for r in rowsB[2:]]), 1)[0]
b = np.polyfit(np.log([r[1] for r in rowsB[2:]]),
               np.log([math.log(r[4][1] / r[4][0]) for r in rowsB[2:] if r[4]]), 1)[0] if all(r[4] for r in rowsB[2:]) else float("nan")
P(f"\nPente log-log de RMS ε_N/√x en T_N (N ≥ 5) : {a:.3f} ; pente du log-rapport du premier couple non séparé en T_N : {b:.3f} "
  "(− 1 = résolution en π/T_N).\n")

# ---------- C. pente radiale lue sur l'arithmétique seule ----------
P("## C. Pente radiale lue sur les premiers seuls : amplitude de la fréquence T_n dans le reste normalisé\n")
P("Reste normalisé F(u) = e^{−u/2}(ψ(e^u) − fond(e^u)), sans aucun zéro. Fenêtre de Hann de largeur L en u, centre u₀ ; "
  "A_n(u₀) = |Σ w F e^{−iT_n u}| / Σ w. Prédiction de la formule explicite : A_n ≈ e^{(β_n−1/2)u₀}/|ρ_n| (ζ) ; "
  "pour W_δ, A_n ≈ (e^{δu₀} + e^{−δu₀})/|ρ_n|, dont la pente ajustée sur les mêmes centres est δ·⟨tanh δu₀⟩.\n")
U = np.linspace(math.log(30), math.log(XMAX), 300000)
Xu = np.exp(U)
Fz = np.exp(-U / 2) * (psi(Xu) - bg_zeta(Xu))
Fw = np.exp(-U / 2) * (psiW(Xu) - bg_W(Xu))
Sd = np.exp(-U / 2) * (psi(Xu) - (bg_zeta(Xu) - 0.5 * (zero_sum(Xu, np.full(300, 0.5 + DELTA), 300)
                                                         + zero_sum(Xu, np.full(300, 0.5 - DELTA), 300))))
L = 7.0
centers = np.arange(math.log(30) + L / 2, math.log(XMAX) - L / 2 + 1e-9, 0.5)


def amp(F, h, c):
    m = (U > c - L / 2) & (U < c + L / 2)
    w = 0.5 * (1 + np.cos(2 * math.pi * (U[m] - c) / L))
    return abs(np.sum(w * F[m] * np.exp(-1j * h * U[m]))) / np.sum(w)


P(f"Largeur L = {L} ({len(centers)} centres de {centers[0]:.1f} à {centers[-1]:.1f}). Résolution spectrale ≈ 4π/L = "
  f"{4 * math.pi / L:.2f} en hauteur : un membre n est isolé tant que ses voisins sont à plus de ≈ {4 * math.pi / L:.2f}.\n")
predW = np.polyfit(centers, np.log(2 * np.cosh(DELTA * centers)), 1)[0]
P("| n | T_n | écart min aux voisins | isolé | pente ζ (préd. 0) | pente W_δ (préd. %.4f) |" % predW + "  A_n·|ρ_n| ζ au centre médian (préd. 1) |")
P("|---|---|---|---|---|---|---|")
slz, slw, iso = [], [], []
for n in [1, 2, 3, 4, 5, 6, 8, 10, 15, 20, 30, 40, 50]:
    h = T[n - 1]
    gap = min([abs(h - T[j]) for j in (n - 2, n) if 0 <= j < 300])
    az = np.array([amp(Fz, h, c) for c in centers]); aw = np.array([amp(Fw, h, c) for c in centers])
    pz = np.polyfit(centers, np.log(az), 1)[0]; pw = np.polyfit(centers, np.log(aw), 1)[0]
    ok = gap > 4 * math.pi / L
    slz.append(pz); slw.append(pw); iso.append(ok)
    P(f"| {n} | {h:.3f} | {gap:.3f} | {'oui' if ok else 'non'} | {pz:+.4f} | {pw:+.4f} | "
      f"{np.median(az) * abs(complex(0.5, h)):.3f} |")
slz, slw, iso = np.array(slz), np.array(slw), np.array(iso)
P(f"\nMembres isolés : pente ζ moyenne {slz[iso].mean():+.4f} (écart-type {slz[iso].std():.4f}), pente W_δ moyenne "
  f"{slw[iso].mean():+.4f} (prédiction δ·⟨tanh δu₀⟩ = {predW:.4f}, δ = {DELTA}). Membres non isolés : pente ζ {slz[~iso].mean():+.4f}, W_δ {slw[~iso].mean():+.4f}.\n")

# contrôle non-monde : arithmétique de ζ, membres déplacés
P("Contrôle S_δ (arithmétique de ζ, membres placés en 1/2 ± δ aux mêmes hauteurs) : écart à l'arithmétique exacte, "
  "max |F_ζ − F_S| par décade :\n")
P("| décade | max |ψ − reconstruction S_δ|/√x | max |ψ − reconstruction ζ (300)|/√x |")
P("|---|---|---|")
recz = np.exp(-U / 2) * (psi(Xu) - (bg_zeta(Xu) - zero_sum(Xu, np.full(300, 0.5), 300)))
for e in range(2, 9):
    m = (Xu >= 10 ** (e - 1)) & (Xu < 10 ** e)
    if m.any():
        P(f"| 10^{e - 1}–10^{e} | {np.max(np.abs(Sd[m])):.3f} | {np.max(np.abs(recz[m])):.3f} |")
P("\nLecture : avec les poids exacts de ζ, la reconstruction par les membres déplacés diverge comme x^δ ; avec les "
  "vrais membres elle reste bornée. C'est la lecture de l'unicité (le canal détermine chaque membre), pas une loi.\n")

# ---------- D. horizon ----------
P("## D. Croissance du reste et horizon de lecture\n")
P("| décade | max|R_ζ|/√x | max|R_W|/√x | max|R_W|/x^{1/2+δ} |")
P("|---|---|---|---|")
mz, mw = [], []
for e in range(3, 9):
    m = (Xu >= 10 ** (e - 1)) & (Xu < 10 ** e)
    a1 = np.max(np.abs(Fz[m])); a2 = np.max(np.abs(Fw[m])); a3 = np.max(np.abs(Fw[m] * np.exp(-DELTA * U[m])))
    mz.append(a1); mw.append(a2)
    P(f"| 10^{e - 1}–10^{e} | {a1:.3f} | {a2:.3f} | {a3:.3f} |")
ez = np.polyfit(np.arange(3, 9) * math.log(10), np.log(mz), 1)[0]
ew = np.polyfit(np.arange(3, 9) * math.log(10), np.log(mw), 1)[0]
P(f"\nExposant de croissance ajusté du reste normalisé : ζ {ez:+.3f} (préd. 0), W_δ {ew:+.3f} (préd. +δ = {DELTA}).\n")
M = float(np.max(np.abs(Fz)))
P(f"Horizon : sur x ≤ {XMAX:.0e}, max|R_ζ|/√x = {M:.2f}. Un membre hors ligne (1/2 + d, T*) ajoute au reste normalisé une "
  "oscillation d'amplitude ≈ 2x^d/T* ; il dépasse le reste observé seulement si x ≥ (M·T*/2)^{1/d}.\n")
P("| d | T* = 10³ | T* = 10⁶ | T* = 10¹² | T* = 10²² |")
P("|---|---|---|---|---|")
for d in [0.01, 0.05, 0.1, 0.25]:
    P("| " + str(d) + " | " + " | ".join(f"10^{(math.log10(M * t / 2) / d):.0f}" for t in [1e3, 1e6, 1e12, 1e22]) + " |")
# ---------- E. transports D entre hauteurs consécutives (E152) ----------
P("## E. Transport radial D entre hauteurs consécutives, lu sur les premiers seuls (E152)\n")
P("D_{n,n+1} = pente en u₀ de log(A_{n+1}/A_n) (spectre du reste normalisé, même fenêtre). Compilé : D = β_{n+1} − β_n ; "
  "le paquet de hauteur (membre + miroir) a l'amplitude x^β + x^{1−β} ≥ 2√x, égalité ⟺ en ligne.\n")
P("| n → n+1 | isolés | D ζ (préd. 0) | D W_δ (mêmes T_n) | pente absolue W_δ en n |")
P("|---|---|---|---|---|")
Dz, Dw = [], []
for n in [1, 2, 3, 4, 5, 6, 14, 29, 49]:
    hs = [T[n - 1], T[n]]
    gaps = [min(abs(h - T[j]) for j in range(300) if T[j] != h) for h in hs]
    az = [np.array([amp(Fz, h, c) for c in centers]) for h in hs]
    aw = [np.array([amp(Fw, h, c) for c in centers]) for h in hs]
    dz = np.polyfit(centers, np.log(az[1] / az[0]), 1)[0]
    dw = np.polyfit(centers, np.log(aw[1] / aw[0]), 1)[0]
    pw = np.polyfit(centers, np.log(aw[0]), 1)[0]
    ok = min(gaps) > 4 * math.pi / L
    if ok: Dz.append(dz); Dw.append(dw)
    P(f"| {n} → {n + 1} | {'oui' if ok else 'non'} | {dz:+.4f} | {dw:+.4f} | {pw:+.4f} |")
P(f"\nPassages isolés : D ζ moyen {np.mean(Dz):+.4f}, D W_δ moyen {np.mean(Dw):+.4f} : le transport entre hauteurs est plat "
  "dans les deux mondes ; seule la pente absolue (rapportée à √x) sépare W_δ. La platitude entre hauteurs n'ancre pas 1/2 ; "
  "l'ancre est l'exposant critique, lu à chaque fréquence par le paquet membre + miroir.\n")
P(f"\nDurée : {time.time() - t0:.0f} s.")
open(OUT, "w").write("\n".join(out) + "\n")
print("\n".join(out))
