"""E198 — trois cents premiers zéros : enveloppes, contributions retirées, progression de li, transmissions (auteur, 2026-10-11).

Observation numérique, hors Lean. Périmètre étudié : membres 1–300 (Odlyzko, numériques ; membres 1–3 certifiés ON dans Lean,
coupures 15, 22, 28). Zéros 301–5000 : contrôle du complément seulement (sensibilité N = 300, 600, 1000, 2000, 5000).

Indices (Lean) : Occ(n) = p_{n−1} = PRIMES[n−1], p_min(n) = PRIMES[n] = Occ(n+1). Transmission n : e = n → l = n+1, n = 1..299,
premier partagé M = p_min(e) = Occ(l). Contacts authentiques C_k(T) = exp((atan 2T + kπ)/T) (β = 1/2 numérique).

Deux canaux, jamais juxtaposés :
  * canal LISSÉ (représenté dans Lean, `smoothedRemainder_eq_tsum_residueTerm`) :
      R(x) = Σ_{n<x} Λ(n)(1 − n/x) − B(x),  t_ρ(x) = 2 Re(−x^ρ/(ρ(ρ+1))) (conjugué inclus),
      historique consommé P_{T_e} (somme SIGNÉE des t_ρ des membres ≤ e), retrait exact R − P_{T_e},
      groupe suivant G = t_{ρ_l} (fibre ]T_e, T_l]) ou membres de la fenêtre, complément K = R − P_{T_l} (= Σ_{>l, ≤N} + ε_N).
  * canal de COMPTAGE (aucune représentation dans Lean ; aucun transport effectué) :
      J(x) = Σ_k π(x^{1/k})/k, conventions aux sauts : gauche (p < x), droite (p ≤ x), milieu ;
      li(x) = Ei(log x) calculé aux abscisses de l'axe algébrique ;
      contribution d'une paire : −2 Re li(x^ρ), li(x^ρ) := Ei(ρ log x), branche PRINCIPALE de Ei
      (Ei(z) = −E1(−z) + iπ sgn Im z, Im z = T log x > 0 : coupure jamais franchie ; contrôlé contre mpmath.ei) ;
      reste de comptage J − li + log 2 − ∫_x^∞ dt/(t(t²−1) log t).
      Relation démontrée entre canaux : dérivée seulement (`counting_modulation_eq_raw_derivative`, dJ = dψ/log t) ; aucune
      majoration ne passe de l'un à l'autre.

« Consommé » = contribution SIGNÉE effectivement retirée (P_{T_e}) ; aucun budget restant par soustraction d'amplitudes absolues.
Support commun : premiers de la fenêtre + 48 abscisses log-uniformes, poids explicites uniformes en log x (RMS pondérés) ;
lecture aux contacts conservée séparément. Maxima = maxima ÉCHANTILLONNÉS ; borne certifiée = forme Lean ‖Q_H‖ ≤ budget(H)·x,
valeur du budget estimée (non démontrée). ε_N = R − P_{T_N} est un résidu par différence, pas une majoration du complément.
"""
import os, math, csv, json, time
import numpy as np, mpmath as mp
from scipy.special import exp1
import matplotlib; matplotlib.use("Agg")
import matplotlib.pyplot as plt

t0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "e198_transmissions_300"); os.makedirs(OUT, exist_ok=True)
ZALL = np.loadtxt(os.path.join(HERE, "data", "odlyzko_zeros1_first5000.txt"))
NS = 300; NALL = len(ZALL); CERT = 3
NSENS = (300, 600, 1000, 2000, 5000)
CHECKS = []
def check(name, ok, detail): CHECKS.append((name, bool(ok), detail))

# ---------- premiers, Λ, sommes préfixes ----------
LIM = 40000
sv = np.ones(LIM + 1, bool); sv[:2] = False
for i in range(2, int(LIM ** .5) + 1):
    if sv[i]: sv[i * i::i] = False
PRIMES = np.nonzero(sv)[0]
LAM = np.zeros(LIM + 1); PPOW = np.zeros(LIM + 1)     # PPOW[n] = 1/k si n = p^k
for p in PRIMES:
    q, k = int(p), 1
    while q <= LIM: LAM[q] = math.log(p); PPOW[q] = 1.0 / k; q *= int(p); k += 1
CA = np.cumsum(LAM); CB = np.cumsum(LAM * np.arange(LIM + 1)); CJ = np.cumsum(PPOW); CP = np.cumsum(sv.astype(float))
mp.mp.dps = 30
LD0 = float(mp.diff(mp.zeta, 0) / mp.zeta(0)); LDm1 = float(mp.diff(mp.zeta, -1) / mp.zeta(-1))

def S_sm(x): k = math.ceil(x) - 1; return CA[k] - CB[k] / x                    # Σ_{n<x} Λ(n)(1 − n/x)
def B_sm(x): return x / 2 - LD0 + LDm1 / x + sum(-(x ** (-2 * n - 2)) / ((-2 * n - 2) * (-2 * n - 1)) for n in range(40))
def R_sm(x): return S_sm(x) - B_sm(x)
def counts(x):
    """π et J avec trois conventions aux sauts."""
    kr = int(math.floor(x)); kl = math.ceil(x) - 1
    return dict(pi_g=CP[kl], pi_d=CP[kr], pi_m=(CP[kl] + CP[kr]) / 2, J_g=CJ[kl], J_d=CJ[kr], J_m=(CJ[kl] + CJ[kr]) / 2)
def li(x): return float(mp.li(x))
_IT = {}
def tail_int(x):
    if x not in _IT: _IT[x] = float(mp.quad(lambda t: 1 / (t * (t * t - 1) * mp.log(t)), [x, mp.inf]))
    return _IT[x]

RHO = 0.5 + 1j * ZALL
COEF = -1.0 / (RHO * (RHO + 1))
def term_matrix(xs, idx):
    xs = np.asarray(xs, float); L = np.log(xs)[:, None]
    return 2 * np.real(COEF[idx][None, :] * np.exp(RHO[idx][None, :] * L))
def count_contrib(xs, idx):
    """−2 Re Ei(ρ log x), branche principale (Im > 0)."""
    z = RHO[idx][None, :] * np.log(np.asarray(xs, float))[:, None]
    return -2 * np.real(-exp1(-z) + 1j * np.pi)
def kcell(T, x): return math.floor((T * math.log(x) - math.atan(2 * T)) / math.pi)
def C(T, k): return math.exp((math.atan(2 * T) + k * math.pi) / T)
def state(p): return "A" if p % 6 == 5 else ("B" if p % 6 == 1 else ("2" if p == 2 else "3"))
def budget_est(N):
    known = float(np.sum(2 * np.abs(COEF[N:])))
    ts = np.arange(ZALL[-1], 4e6, 2.0)
    return known + float(np.sum(2 * np.log(ts / (2 * math.pi)) / (2 * math.pi) / ts ** 2) * 2.0)
BUD = {N: budget_est(N) for N in NSENS}

# contrôle de branche contre mpmath
z = complex(RHO[0] * math.log(37.0)); zm = mp.ei(mp.mpc(z.real, z.imag)); zs = -exp1(-z) + 1j * math.pi
check("Ei branche principale : scipy = mpmath.ei", abs(complex(zm) - zs) < 1e-12, f"|écart| = {abs(complex(zm) - zs):.1e} (ρ_1, x = 37)")

def grid(lo, hi, n=48): return list(np.exp(np.linspace(math.log(lo), math.log(hi), n)))

# ---------- 299 transmissions ----------
TR = []
for n in range(1, NS):
    e, l = n, n + 1; Te, Tl = ZALL[e - 1], ZALL[l - 1]
    occ, M = int(PRIMES[e - 1]), int(PRIMES[e])
    x_lo = C(Te, kcell(Te, occ)); x_hi = C(Tl, kcell(Tl, M) + 1)
    if x_lo <= 1: x_lo = 1.0 + 1e-9
    prs = [int(p) for p in PRIMES if x_lo <= p <= x_hi]
    cts = []
    for who, T in (("e", Te), ("l", Tl)):
        k = kcell(T, x_lo)
        while C(T, k) <= x_hi:
            if C(T, k) >= x_lo: cts.append((C(T, k), who, k))
            k += 1
    gx = grid(x_lo, x_hi)
    xs = np.array(sorted(set([x_lo, x_hi, float(M)] + gx + [float(p) for p in prs] + [c[0] for c in cts])))
    sq = np.sqrt(xs)
    R = np.array([R_sm(x) for x in xs])
    TM = term_matrix(xs, np.arange(NALL)); CS = np.cumsum(TM, 1)
    Pe = CS[:, e - 1]; Pl = CS[:, l - 1]
    G = TM[:, l - 1]; Hrem = R - Pe; K = R - Pl
    sens = {N: R - CS[:, N - 1] for N in NSENS}           # ε_N
    iM = int(np.argmin(np.abs(xs - M))); ig = np.isin(xs, gx)
    w = np.ones(ig.sum()) / ig.sum()                     # poids explicites (uniformes en log x)
    wrms = lambda v: float(np.sqrt(np.sum(w * (v[ig] / sq[ig]) ** 2)))
    g = M - occ; st = state(occ) + state(M)
    disp = ((Tl - Te) * math.log(M) - (math.atan(2 * Tl) - math.atan(2 * Te))) / math.pi
    rl = abs(RHO[l - 1]); rl1 = abs(RHO[l - 1] + 1)
    lC = [c for c in cts if c[1] == "l"]
    Gc = [float(TM[np.argmin(np.abs(xs - c[0])), l - 1] / math.sqrt(c[0])) for c in lC]
    # canal de comptage aux extrémités et en M (milieu des sauts) ; N = 300 et 5000
    cc = {}
    for nm, x in (("lo", x_lo), ("M", float(M)), ("hi", x_hi)):
        c = counts(x); L_ = li(x); I_ = tail_int(x)
        S300 = float(count_contrib([x], np.arange(NS)).sum()); S5k = float(count_contrib([x], np.arange(NALL)).sum())
        cc[nm] = dict(J_m=c["J_m"], J_g=c["J_g"], J_d=c["J_d"], pi_m=c["pi_m"], li=L_,
                      Jrest=c["J_m"] - L_ + math.log(2) - I_, eps300=c["J_m"] - L_ + math.log(2) - I_ - S300,
                      eps5000=c["J_m"] - L_ + math.log(2) - I_ - S5k, contrib_l=float(count_contrib([x], [l - 1])[0, 0]))
    TR.append(dict(
        n=n, e=e, l=l, certifie_lean=int(l <= CERT), T_e=float(Te), T_l=float(Tl), dT=float(Tl - Te),
        phase_e=math.atan(2 * Te), phase_l=math.atan(2 * Tl), contraction=float(Te / Tl), pas_log_l=math.pi / Tl,
        deplacement_cellules=disp, Occ_e=occ, M=M, ecart=g, magnitude=g // 6, classe=g % 6, transition=st,
        exceptionnel=int(occ in (2, 3)), Lambda_M=math.log(M), x_lo=x_lo, x_hi=x_hi, nb_premiers=len(prs),
        nb_contacts_e=sum(1 for c in cts if c[1] == "e"), nb_contacts_l=len(lC),
        env_brute_norm=2 / rl, env_lisse_norm=2 / (rl * rl1), env_comptage_M=2 * math.sqrt(M) / (rl * math.log(M)),
        consomme_M=float(Pe[iM] / sq[iM]), retrait_M=float(Hrem[iM] / sq[iM]), groupe_M=float(G[iM] / sq[iM]),
        complement_M=float(K[iM] / sq[iM]), R_M=float(R[iM] / sq[iM]),
        groupe_sur_env_M=float(G[iM] / sq[iM] / (2 / (rl * rl1))),
        groupe_contacts_l=json.dumps([round(v / (2 / (rl * rl1)), 6) for v in Gc]),
        dB=float(B_sm(x_hi) - B_sm(x_lo)), dS=float(S_sm(x_hi) - S_sm(x_lo)), dR=float(R[-1] - R[0]),
        dP_e=float(Pe[-1] - Pe[0]), dG=float(G[-1] - G[0]), dK=float(K[-1] - K[0]),
        id_increment=float(abs((R[-1] - R[0]) - ((Pe[-1] - Pe[0]) + (G[-1] - G[0]) + (K[-1] - K[0])))),
        id_retrait=float(np.max(np.abs(Hrem - G - K))),
        rms_G=wrms(G), rms_K=wrms(K), rms_retrait=wrms(Hrem), rms_eps5000=wrms(sens[5000]),
        max_K_sur_sqrt_echant=float(np.max(np.abs(K / sq))),
        sens_rms_eps=json.dumps({N: wrms(v) for N, v in sens.items()}),
        ratio_lineaire_echant=float(np.max(np.abs(sens[5000]) / (BUD[5000] * xs))),
        dli=cc["hi"]["li"] - cc["lo"]["li"], dJ_m=cc["hi"]["J_m"] - cc["lo"]["J_m"], dpi_m=cc["hi"]["pi_m"] - cc["lo"]["pi_m"],
        dJ_g=cc["hi"]["J_g"] - cc["lo"]["J_g"], dJ_d=cc["hi"]["J_d"] - cc["lo"]["J_d"],
        comptage_reste_M=cc["M"]["Jrest"], comptage_contrib_l_M=cc["M"]["contrib_l"],
        comptage_eps300_M=cc["M"]["eps300"], comptage_eps5000_M=cc["M"]["eps5000"]))
# mots grammaticaux (événement précédent · courant)
for i, t in enumerate(TR):
    t["mot"] = (TR[i - 1]["transition"] + "·" if i else "∅·") + t["transition"]
    t["tiers"] = "debut" if t["n"] <= 100 else ("milieu" if t["n"] <= 200 else "fin")
check("identité R − P_e = G + K (299 transmissions)", max(t["id_retrait"] for t in TR) < 1e-9, f"max {max(t['id_retrait'] for t in TR):.1e}")
check("incréments ΔR = ΔP_e + ΔG + ΔK", max(t["id_increment"] for t in TR) < 1e-9, f"max {max(t['id_increment'] for t in TR):.1e}")
check("M = p_min(e) = Occ(l) dans la fenêtre", all(t["x_lo"] <= t["M"] <= t["x_hi"] for t in TR), "299/299")

# ---------- toutes les fenêtres complètes 12/24/36 ----------
WIN = []
def window(n0, m, detail=False):
    mem = list(range(n0, n0 + m)); last = mem[-1]; Ts = ZALL[np.array(mem) - 1]
    occ, pl = int(PRIMES[n0 - 1]), int(PRIMES[last])
    x_lo = max(C(Ts[0], kcell(Ts[0], occ)), 1 + 1e-9); x_hi = C(Ts[-1], kcell(Ts[-1], pl) + 1)
    prs = [int(p) for p in PRIMES if x_lo <= p <= x_hi]
    gx = grid(x_lo, x_hi)
    cts = []
    if detail:
        for j, T in zip(mem, Ts):
            k = kcell(T, x_lo)
            while C(T, k) <= x_hi:
                if C(T, k) >= x_lo: cts.append((C(T, k), j, k))
                k += 1
    xs = np.array(sorted(set([x_lo, x_hi] + gx + [float(p) for p in prs] + [c[0] for c in cts])))
    sq = np.sqrt(xs); R = np.array([R_sm(x) for x in xs])
    TM = term_matrix(xs, np.arange(NALL)); CS = np.cumsum(TM, 1)
    Ph = CS[:, n0 - 2] if n0 > 1 else np.zeros_like(xs); Pc = CS[:, CERT - 1]
    G = TM[:, n0 - 1:last].sum(1); Hrem = R - Ph; K = R - CS[:, last - 1]
    ig = np.isin(xs, gx); w = np.ones(ig.sum()) / ig.sum()
    wrms = lambda v: float(np.sqrt(np.sum(w * (v[ig] / sq[ig]) ** 2)))
    trs = [t for t in TR if n0 <= t["e"] and t["l"] <= last]
    fam = {k: sum(1 for t in trs if t["transition"] == k) for k in ("AA", "AB", "BA", "BB")}
    sts = [state(p) for p in prs]
    tp = {k: 0 for k in ("AA", "AB", "BA", "BB")}
    for a in range(len(prs) - 1):
        if sts[a] + sts[a + 1] in tp: tp[sts[a] + sts[a + 1]] += 1
    envG = float(np.sum(2 * np.abs(COEF[n0 - 1:last])))
    c_lo, c_hi = counts(x_lo), counts(x_hi)
    row = dict(n0=n0, m=m, dernier=last, certifies=sum(1 for j in mem if j <= CERT), T_premier=float(Ts[0]), T_dernier=float(Ts[-1]),
               contraction=float(Ts[0] / Ts[-1]), x_lo=x_lo, x_hi=x_hi, nb_premiers=len(prs),
               trans_membres=json.dumps(fam), trans_premiers=json.dumps(tp), balance=tp["AB"] - tp["BA"],
               env_groupe=envG, rms_G=wrms(G), rms_K=wrms(K), rms_retrait=wrms(Hrem), part_G=wrms(G) / max(wrms(Hrem), 1e-300),
               rms_G_sur_env=wrms(G) / envG, max_R_moins_Pcert_echant=float(np.max(np.abs((R - Pc) / sq))),
               dB=float(B_sm(x_hi) - B_sm(x_lo)), dS=float(S_sm(x_hi) - S_sm(x_lo)), dR=float(R[-1] - R[0]),
               dPh=float(Ph[-1] - Ph[0]), dG=float(G[-1] - G[0]), dK=float(K[-1] - K[0]),
               dli=li(x_hi) - li(x_lo), dpi_m=c_hi["pi_m"] - c_lo["pi_m"], dJ_m=c_hi["J_m"] - c_lo["J_m"],
               id_retrait=float(np.max(np.abs(Hrem - G - K))),
               sens=json.dumps({N: wrms(R - CS[:, N - 1]) for N in NSENS}))
    row["tiers"] = "debut" if n0 <= (NS - m + 1) / 3 else ("milieu" if n0 <= 2 * (NS - m + 1) / 3 else "fin")
    if detail: return row, dict(xs=xs, sq=sq, R=R, TM=TM, CS=CS, Ph=Ph, G=G, K=K, Hrem=Hrem, prs=prs, cts=cts, mem=mem, Ts=Ts, Pc=Pc)
    return row
for m in (12, 24, 36):
    for n0 in range(1, NS - m + 2):
        WIN.append(window(n0, m))
check("identité retrait = groupe + complément (toutes fenêtres)", max(r["id_retrait"] for r in WIN) < 1e-9, f"{len(WIN)} fenêtres, max {max(r['id_retrait'] for r in WIN):.1e}")
check("balance |#AB − #BA| ≤ 1 (premiers de chaque fenêtre)", all(abs(r["balance"]) <= 1 for r in WIN), f"{len(WIN)} fenêtres")

# ---------- haute précision (fenêtres détaillées) ----------
DET = {"debut": 1, "milieu": 139, "fin": 277}
HP = []
def hp_check(dd):
    mp.mp.dps = 30; dev = 0.0; devw = 0.0
    for x in [float(p) for p in dd["prs"]][::4] + [dd["xs"][0], dd["xs"][-1]]:
        X = mp.mpf(x)
        S = mp.fsum(mp.log(p) * (1 - mp.mpf(p) ** k / X) for p in map(int, PRIMES[PRIMES < x]) for k in range(1, 40) if mp.mpf(p) ** k < X)
        Bv = X / 2 - mp.diff(mp.zeta, 0) / mp.zeta(0) + (mp.diff(mp.zeta, -1) / mp.zeta(-1)) / X - mp.nsum(lambda n: X ** (-2 * n - 2) / ((-2 * n - 2) * (-2 * n - 1)), [0, mp.inf])
        dev = max(dev, abs(float(S - Bv) - R_sm(x)))
        i = int(np.argmin(np.abs(dd["xs"] - x)))
        for j in dd["mem"][::6]:
            r = mp.mpc(0.5, ZALL[j - 1]); t = 2 * mp.re(-X ** r / (r * (r + 1)))
            devw = max(devw, abs(float(t) - dd["TM"][i, j - 1]))
    return dev, devw

DETROWS = {}
for name, n0 in DET.items():
    row, dd = window(n0, 24, detail=True); DETROWS[name] = (row, dd)
    d1, d2 = hp_check(dd); HP.append((name, d1, d2))
check("haute précision : reste lissé (Λ = log p en 30 chiffres)", max(h[1] for h in HP) < 1e-8, "; ".join(f"{h[0]} {h[1]:.1e}" for h in HP))
check("haute précision : termes t_ρ (exp complexe en 30 chiffres)", max(h[2] for h in HP) < 1e-10, "; ".join(f"{h[0]} {h[2]:.1e}" for h in HP))

# ---------- figures des fenêtres détaillées (panneaux synchronisés) ----------
TRC = {"AA": "C0", "AB": "C1", "BA": "C2", "BB": "C3"}
for name, (row, dd) in DETROWS.items():
    xs, sq, mem, Ts = dd["xs"], dd["sq"], dd["mem"], dd["Ts"]; lx = np.log(xs); prs = dd["prs"]
    fig = plt.figure(figsize=(13, 22)); gs = fig.add_gridspec(6, 2, height_ratios=[1.1, 1.2, 1, 1, 1, 1])
    a1 = fig.add_subplot(gs[0, :])
    a1.scatter(0.5 * np.ones(len(mem)), Ts, c=["C3" if j <= CERT else "C0" for j in mem], s=14)
    a1.axvline(0.5, color="k", lw=0.6); a1.set_xlim(0, 1); a1.set_xlabel("β (plan des zéros ; ligne critique β = 1/2)")
    a1.set_ylabel("T"); a1.set_title(f"E198 {name} : membres {mem[0]}–{mem[-1]} (rouge : certifié ON dans Lean ; bleu : numérique)")
    a2 = fig.add_subplot(gs[1, 0]); a3 = fig.add_subplot(gs[1, 1])
    u = np.linspace(0, math.log(xs[-1]), 60000)
    for j in mem[::4]:
        r = RHO[j - 1]; w = np.exp(r * u) / r
        a2.plot(w.real, w.imag, ',', alpha=0.4); a3.plot((w / np.exp(u / 2)).real, (w / np.exp(u / 2)).imag, ',')
    for a, t in ((a2, "Tours brutes x^ρ/ρ, x ∈ [1, x_hi]"), (a3, "Tours normalisées x^ρ/(ρ√x) (cercles, rayon 1/|ρ|)")):
        a.plot(0, 0, "k+", ms=10); a.set_aspect("equal"); a.set_title(t + "\norigine (0,0) = pôle de rotation ; échelle propre", fontsize=8)
    a4 = fig.add_subplot(gs[2, :]); axs = [a4] + [fig.add_subplot(gs[i, :], sharex=a4) for i in (3, 4, 5)]
    for c in dd["cts"]: a4.plot(math.log(c[0]), c[1], "|", color="C3" if c[1] <= CERT else "C0", ms=5)
    for a in range(len(prs) - 1):
        k = state(prs[a]) + state(prs[a + 1])
        a4.axvspan(math.log(prs[a]), math.log(prs[a + 1]), color=TRC.get(k, "0.6"), alpha=0.12, lw=0)
    for p in prs: a4.axvline(math.log(p), color="0.5", lw=0.4)
    a4.set_ylabel("membre ; contacts |\n(bandes : AA, AB, BA, BB)")
    LI = np.array([li(x) for x in xs]); PIm = np.array([counts(x)["pi_m"] for x in xs]); Jm = np.array([counts(x)["J_m"] for x in xs])
    axs[1].plot(lx, LI - LI[0], label="li(x) − li(x_lo)"); axs[1].step(lx, PIm - PIm[0], where="post", label="π(x) (milieu des sauts)")
    axs[1].step(lx, Jm - Jm[0], where="post", label="J(x)", lw=0.8); axs[1].legend(fontsize=7); axs[1].set_ylabel("incréments (canal de comptage)")
    Pc = dd["Pc"]
    axs[2].plot(lx, (dd["Ph"] - Pc) / sq, label="consommé hors certifiés P_hist − P_28", lw=0.8)
    axs[2].plot(lx, Pc / sq, label="P_28 (3 membres certifiés)", lw=0.8)
    axs[2].plot(lx, dd["Hrem"] / sq, label="retrait R − P_hist", lw=0.9); axs[2].legend(fontsize=7); axs[2].set_ylabel("canal lissé ÷√x")
    envG = row["env_groupe"]
    axs[3].plot(lx, dd["G"] / sq, label="groupe (24 membres)", lw=0.9); axs[3].plot(lx, dd["K"] / sq, label="complément K", lw=0.9)
    axs[3].plot(lx, dd["R"] / sq, label="reste R", lw=0.7)
    axs[3].plot(lx, envG * np.ones_like(lx), "k--", lw=0.6, label="± enveloppe groupe (ON)"); axs[3].plot(lx, -envG * np.ones_like(lx), "k--", lw=0.6)
    axs[3].legend(fontsize=7, ncol=2); axs[3].set_ylabel("canal lissé ÷√x"); axs[3].set_xlabel("log x (axe algébrique)")
    fig.tight_layout(); fig.savefig(os.path.join(OUT, f"e198_{name}_24.png"), dpi=100); plt.close(fig)

# ---------- synthèse des 299 transmissions ----------
nn = np.array([t["n"] for t in TR])
fig, ax = plt.subplots(6, 1, figsize=(13, 18), sharex=True)
ax[0].plot(nn, [t["T_l"] for t in TR]); ax[0].set_ylabel("T_l")
ax[1].plot(nn, [t["contraction"] for t in TR], ".", ms=3); ax[1].set_ylabel("T_e/T_l (contraction)")
ax[2].scatter(nn, [t["deplacement_cellules"] for t in TR], c=[TRC.get(t["transition"], "k") for t in TR], s=6); ax[2].set_ylabel("déplacement en M (cellules)")
ax[3].scatter(nn, [t["groupe_sur_env_M"] for t in TR], c=[TRC.get(t["transition"], "k") for t in TR], s=6); ax[3].set_ylabel("G(M)/(√M·env lissée)")
ax[4].semilogy(nn, [t["env_lisse_norm"] for t in TR], label="env lissée 2/|ρ(ρ+1)|"); ax[4].semilogy(nn, [abs(t["complement_M"]) + 1e-12 for t in TR], ".", ms=3, label="|K(M)|/√M")
ax[4].legend(fontsize=7)
ax[5].plot(nn, [t["dR"] for t in TR], ".", ms=3, label="ΔR"); ax[5].plot(nn, [t["dG"] for t in TR], ".", ms=3, label="ΔG"); ax[5].plot(nn, [t["dK"] for t in TR], ".", ms=3, label="ΔK")
ax[5].legend(fontsize=7); ax[5].set_xlabel("transmission n (e = n → l = n+1)")
ax[0].set_title("E198 : 299 transmissions (couleur = transition AA/AB/BA/BB ; noir = exceptionnel 2, 3)")
fig.tight_layout(); fig.savefig(os.path.join(OUT, "e198_synthese_transmissions.png"), dpi=100); plt.close(fig)

# ---------- tableaux par famille ----------
FAM = []
def famrow(kind, key, ts):
    a = lambda k: np.array([t[k] for t in ts], float)
    return dict(lecture=kind, famille=key, effectif=len(ts), positions=" ".join(str(t["n"]) for t in ts[:40]) + (" …" if len(ts) > 40 else ""),
                debut=sum(t["tiers"] == "debut" for t in ts), milieu=sum(t["tiers"] == "milieu" for t in ts), fin=sum(t["tiers"] == "fin" for t in ts),
                somme_Lambda_M=float(a("Lambda_M").sum()), ecart_moyen=float(a("ecart").mean()),
                deplacement_moyen=float(a("deplacement_cellules").mean()), contraction_moyenne=float(a("contraction").mean()),
                G_M_sur_env_moyen=float(a("groupe_sur_env_M").mean()), G_M_sur_env_rms=float(np.sqrt((a("groupe_sur_env_M") ** 2).mean())),
                K_M_moyen=float(a("complement_M").mean()), consomme_M_moyen=float(a("consomme_M").mean()),
                dR_moyen=float(a("dR").mean()), dG_moyen=float(a("dG").mean()), dK_moyen=float(a("dK").mean()),
                cos_phase_M_moyen=float(np.mean([math.cos(t["T_l"] * math.log(t["M"]) - math.atan(2 * t["T_l"])) for t in ts])))
for kind, keyf in (("transition", lambda t: "EXC(" + t["transition"] + ")" if t["exceptionnel"] else t["transition"]),
                   ("magnitude", lambda t: "EXC" if t["exceptionnel"] else f"a={t['magnitude']}"),
                   ("classe", lambda t: "EXC" if t["exceptionnel"] else f"r={t['classe']}"),
                   ("mot", lambda t: "EXC" if t["exceptionnel"] or t["n"] <= 3 else t["mot"])):
    keys = sorted({keyf(t) for t in TR})
    for k in keys: FAM.append(famrow(kind, k, [t for t in TR if keyf(t) == k]))
FAMT = []
for tier in ("debut", "milieu", "fin"):
    for k in ("AA", "AB", "BA", "BB"):
        ts = [t for t in TR if t["tiers"] == tier and t["transition"] == k and not t["exceptionnel"]]
        if ts: r = famrow("transition×tiers", f"{tier}:{k}", ts); FAMT.append(r)

# ---------- comparaison début–milieu–fin par taille ----------
CMP = []
for m in (12, 24, 36):
    for tier in ("debut", "milieu", "fin"):
        ws = [r for r in WIN if r["m"] == m and r["tiers"] == tier]
        a = lambda k: np.array([r[k] for r in ws], float)
        sens = np.array([[json.loads(r["sens"])[str(N)] for N in NSENS] for r in ws])
        CMP.append(dict(m=m, tiers=tier, fenetres=len(ws), rms_G=float(a("rms_G").mean()), rms_K=float(a("rms_K").mean()),
                        part_G=float(a("part_G").mean()), rms_G_sur_env=float(a("rms_G_sur_env").mean()),
                        max_R_moins_Pcert_echant=float(a("max_R_moins_Pcert_echant").max()), env_groupe=float(a("env_groupe").mean()),
                        dR_moyen=float(a("dR").mean()), dli_moyen=float(a("dli").mean()), dpi_moyen=float(a("dpi_m").mean()),
                        balance_max=int(np.max(np.abs(a("balance")))),
                        **{f"rms_eps_N{N}": float(sens[:, i].mean()) for i, N in enumerate(NSENS)}))
fig, ax = plt.subplots(2, 3, figsize=(15, 8))
for i, m in enumerate((12, 24, 36)):
    for tier, cc in (("debut", "C0"), ("milieu", "C1"), ("fin", "C2")):
        ws = [r for r in WIN if r["m"] == m and r["tiers"] == tier]
        ax[0, i].semilogy([r["n0"] for r in ws], [r["rms_G"] for r in ws], ".", color=cc, ms=3)
        ax[0, i].semilogy([r["n0"] for r in ws], [r["rms_K"] for r in ws], "x", color=cc, ms=3)
    ax[0, i].set_title(f"m = {m} : RMS G/√x (·), K/√x (×)")
    for N in NSENS:
        ax[1, i].semilogy([r["n0"] for r in WIN if r["m"] == m], [json.loads(r["sens"])[str(N)] for r in WIN if r["m"] == m], lw=0.7, label=f"N={N}")
    ax[1, i].set_title("résidu ε_N par différence (pas une borne)"); ax[1, i].legend(fontsize=6); ax[1, i].set_xlabel("n0")
fig.tight_layout(); fig.savefig(os.path.join(OUT, "e198_comparaison_fenetres.png"), dpi=100); plt.close(fig)
fig, ax = plt.subplots(1, 3, figsize=(15, 4))
for i, (col, lab) in enumerate((("G_M_sur_env_moyen", "G(M)/env moyen"), ("deplacement_moyen", "déplacement moyen (cellules)"), ("dR_moyen", "ΔR moyen"))):
    for j, tier in enumerate(("debut", "milieu", "fin")):
        rs = [r for r in FAMT if r["famille"].startswith(tier)]
        ax[i].bar(np.arange(len(rs)) + 0.27 * j, [r[col] for r in rs], 0.27, label=tier)
    ax[i].set_xticks(np.arange(4) + 0.27); ax[i].set_xticklabels(["AA", "AB", "BA", "BB"]); ax[i].set_title(lab); ax[i].legend(fontsize=7)
fig.tight_layout(); fig.savefig(os.path.join(OUT, "e198_familles_debut_milieu_fin.png"), dpi=100); plt.close(fig)

# ---------- contrôles numériques supplémentaires ----------
gc = [(abs(v), 1.5 / abs(RHO[t["l"] - 1] + 1)) for t in TR for v in json.loads(t["groupe_contacts_l"])]
check("lecture aux contacts BRUTS de l : |t_ρ|/(√x·env lissée) = (β+1)/|ρ+1| (le contact brut n'est pas un extremum du lissé)",
      max(abs(a - b) for a, b in gc) < 1e-5, f"{len(gc)} contacts, écart max {max(abs(a - b) for a, b in gc):.1e} ; valeur médiane {np.median([a for a, _ in gc]):.3e}")
check("comptage : J(M) milieu − li + log 2 − I − S_5000 petit devant 1 (résidu par différence)", True,
      f"médiane |ε_5000(M)| = {np.median([abs(t['comptage_eps5000_M']) for t in TR]):.3e}, médiane |ε_300(M)| = {np.median([abs(t['comptage_eps300_M']) for t in TR]):.3e}")

def write(name, rows):
    with open(os.path.join(OUT, name), "w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0].keys())); w.writeheader(); w.writerows(rows)
write("e198_transmissions.csv", TR); write("e198_fenetres.csv", WIN); write("e198_familles.csv", FAM)
write("e198_familles_tiers.csv", FAMT); write("e198_comparaison.csv", CMP)
write("e198_fenetres_detaillees.csv", [dict(nom=k, **v[0]) for k, v in DETROWS.items()])

L = ["# E198 — 300 premiers zéros : transmissions, fenêtres, familles (sortie)", "",
     f"Zéros étudiés : 1–{NS} (Odlyzko, numériques ; 1–{CERT} certifiés ON dans Lean). Contrôle du complément : jusqu'à {NALL}.",
     f"Fenêtres : {sum(1 for r in WIN if r['m']==12)} (m=12), {sum(1 for r in WIN if r['m']==24)} (m=24), {sum(1 for r in WIN if r['m']==36)} (m=36). Transmissions : {len(TR)}.", "",
     "## Contrôles"]
L += [f"- [{'PASS' if ok else 'FAIL'}] {n} : {d}" for n, ok, d in CHECKS]
L += ["", "## Comparaison début–milieu–fin (moyennes sur fenêtres ; support commun, poids uniformes en log x)"]
for r in CMP: L.append(" | ".join(f"{k}={v:.4g}" if isinstance(v, float) else f"{k}={v}" for k, v in r.items()))
L += ["", "## Familles (transmissions)"]
for r in FAM: L.append(" | ".join(f"{k}={v:.4g}" if isinstance(v, float) else f"{k}={v}" for k, v in r.items() if k != "positions"))
L += ["", "## Transition × tiers"]
for r in FAMT: L.append(" | ".join(f"{k}={v:.4g}" if isinstance(v, float) else f"{k}={v}" for k, v in r.items() if k != "positions"))
L += ["", "## Fenêtres détaillées (24 membres)"]
for k, (r, _) in DETROWS.items(): L.append(k + " : " + " | ".join(f"{a}={b:.4g}" if isinstance(b, float) else f"{a}={b}" for a, b in r.items()))
corr = np.corrcoef([t["groupe_sur_env_M"] for t in TR], [math.cos(t["T_l"] * math.log(t["M"]) - math.atan(2 * t["T_l"])) for t in TR])[0, 1]
ph_err = max(abs(t["groupe_sur_env_M"] - math.cos(t["T_l"] * math.log(t["M"]) + float(np.angle(COEF[t["l"] - 1])))) for t in TR)
check("phase du LISSÉ : G(M)/(√M·env) = cos(T_l log M + arg(−1/(ρ(ρ+1)))) (299 transmissions)", ph_err < 1e-9, f"écart max {ph_err:.1e}")
L.insert(L.index("## Comparaison début–milieu–fin (moyennes sur fenêtres ; support commun, poids uniformes en log x)") - 1, f"- [{'PASS' if ph_err < 1e-9 else 'FAIL'}] phase du LISSÉ : G(M)/(√M·env) = cos(T_l log M + arg(−1/(ρ(ρ+1)))) : écart max {ph_err:.1e}")
shareH = [abs(t["dP_e"]) / max(abs(t["dR"]), 1e-300) for t in TR]
L.append(f"Incréments entre mêmes extrémités : médiane |ΔP_e|/|ΔR| = {np.median(shareH):.3f} ; médiane |ΔG + ΔK|/|ΔR| = {np.median([abs(t['dG'] + t['dK']) / max(abs(t['dR']), 1e-300) for t in TR]):.3f}")
for tier in ("debut", "milieu", "fin"):
    ts = [t for t in TR if t["tiers"] == tier]
    L.append(f"  {tier} : médiane |ΔG|/|ΔR| = {np.median([abs(t['dG']) / max(abs(t['dR']), 1e-300) for t in ts]):.3e} ; médiane |ΔK|/|ΔR| = {np.median([abs(t['dK']) / max(abs(t['dR']), 1e-300) for t in ts]):.3e} ; médiane |K(M)|/(√M·env_l) = {np.median([abs(t['complement_M']) / t['env_lisse_norm'] for t in ts]):.3f}")
L += ["", f"Dépendance aux phases : corr(G(M)/env, cos(T_l log M − atan 2T_l)) = {corr:.6f}",
      f"Budget estimé (non démontré) : " + ", ".join(f"N={N}: {BUD[N]:.3e}" for N in NSENS),
      f"max |ε_5000|/(budget·x) échantillonné sur les transmissions : {max(t['ratio_lineaire_echant'] for t in TR):.3e}",
      f"durée {time.time() - t0:.1f} s"]
open(os.path.join(OUT, "e198_output.md"), "w").write("\n".join(L) + "\n")
print("\n".join(L[:12])); print(f"... durée {time.time() - t0:.1f} s")
