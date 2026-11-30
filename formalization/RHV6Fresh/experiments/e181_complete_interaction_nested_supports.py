#!/usr/bin/env python3
"""E181 — Interaction complète (queue finie + résidu), supports emboîtés, convention des sauts, quatre canaux.

Directive de l'auteur (2026-10-07, point 7) : partir d'E180 et de ses données authentiques (zéros publiés d'Odlyzko,
data/odlyzko_zeros1_first300.txt ; aucun membre synthétique) ; mesurer E_n − E_1, 2(I_1 − I_n), leur différence D_n − D_1,
la part finie de l'interaction et l'interaction résiduelle ; les contributions des quatre canaux (AA, BB, AB, BA) sur les
fenêtres de 12, 24, 36 événements ; corriger l'interprétation du signe (I_n < I_1 : l'interaction RENFORCE l'avantage du
premier dans D_1 − D_n) ; séparer l'effet du nombre de membres de celui de la taille du support (supports emboîtés) ;
augmenter la résolution jusqu'à stabilisation ; insérer les points de saut et leur convention exacte ; ne présenter aucun
maximum échantillonné comme un supremum certifié.

CONVENTIONS (E178/E180) : canal BRUT normalisé. Support xs (abscisses > 1, ici des entiers) ;
  R(x) = (psi_0(x) − (x − log 2π − ½ log(1 − x^−2)))/√x, psi_0 = psi au MILIEU des sauts (psi(q) − Λ(q)/2 en q = p^k) ;
  c_n(x) = −2 m_n Re(x^ρ_n/ρ_n)/√x = −m_n A_n(x) cos(T_n log x − φ_n), A_n(x) = 2 x^{β−1/2}/|ρ_n|, m_n = 1 (zéros publiés simples) ;
  r_n = R − Σ_{j≤n} c_j, E_n = ‖c_n‖², I_n = ⟨r_n, c_n⟩, D_n = ‖r_{n−1}‖² − ‖r_n‖² = E_n + 2 I_n ;
  D_n − D_1 = (E_n − E_1) − 2(I_1 − I_n) ;
  interaction complète I_n = Σ_{n<j≤N} ⟨c_j, c_n⟩ (part finie) + ⟨r_N, c_n⟩ (résidu), pour tout N ≥ n (identité, vérifiée).
  Événements premiers r : p_r → p_{r+1} (PR[r], indexation 0 : p_0 = 2) ; g = 6M + a, a ∈ {0, 2, 4} ; état A (p ≡ 5 mod 6), B (p ≡ 1) ;
  transitions AA, BB (maintiens), AB (a = 2), BA (a = 4) ; fenêtres = blocs consécutifs [a, a+W), a = 2 + Wk, sans sélection.
  Sur le support « premiers », le produit scalaire ⟨c_1, c_n⟩ = Σ_i c_1(p_i) c_n(p_i) se découpe par l'événement r = i qui part de p_i :
  c'est la « contribution du canal » de la transition de cet événement.

PORTÉE : observations numériques sur des configurations ENTIÈREMENT ON (300 zéros publiés, β = 1/2) : elles mesurent les
compensations et testent une borne candidate ; elles ne démontrent pas la captivité universelle ; la prémisse réduite y est vide
sous l'ancre ON (gain_restricted_of_all_onLine). Aucun théorème, aucune prémisse modifiés par ce script. Rien ici ne démontre RH.
"""
import os, math, time, csv, platform
import numpy as np

T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.join(HERE, "data")
TS = np.array([float(l) for l in open(os.path.join(DATA, "odlyzko_zeros1_first300.txt")) if l.strip()]); assert len(TS) == 300
BETA, MULT = 0.5, 1
RHO = BETA + 1j * TS; PHI = np.angle(RHO)
XMAX = 10_000
LOG = []; OBS = []
def check(label, cond, detail, hard=True):
    ok = bool(cond); (LOG if hard else OBS).append((label, ok, detail))
    if hard: assert ok, f"{label} : {detail}"

def sieve(N):
    s = np.ones(N + 1, dtype=bool); s[:2] = False
    for i in range(2, int(N ** .5) + 1):
        if s[i]: s[i * i::i] = False
    return np.nonzero(s)[0]
PR = sieve(10200); PRL = PR.tolist()
PP = []
for p in PRL:
    if p > XMAX: break
    q, k = p, 1
    while q <= XMAX: PP.append((q, math.log(p))); q *= p; k += 1
PP.sort()
PPq = np.array([a for a, _ in PP], int); PPl = np.array([b for _, b in PP])
LAMV = np.bincount(PPq, weights=PPl, minlength=XMAX + 2); CUMPSI = np.cumsum(LAMV)
LOG2PI = math.log(2 * math.pi)
def background(x): return x - LOG2PI - 0.5 * math.log(1 - float(x) ** -2.0)
def psi_conv(n, conv):
    """psi au point entier n : 'mid' = psi(n) − Λ(n)/2 ; 'left' = psi(n−) ; 'right' = psi(n+)."""
    if conv == "mid": return CUMPSI[n] - LAMV[n] / 2
    if conv == "left": return CUMPSI[n] - LAMV[n]
    return CUMPSI[n]
def R_vec(xs, conv="mid"):
    return np.array([(psi_conv(int(x), conv) - background(x)) / math.sqrt(x) for x in xs])
def contribs(xs, K):
    rho = RHO[:K]; xs = xs.astype(float)
    return -2 * MULT * (np.exp(np.outer(rho, np.log(xs))) / rho[:, None]).real / np.sqrt(xs)[None, :]
def gains(xs, K, conv="mid"):
    xs = np.asarray(xs); R = R_vec(xs, conv); C = contribs(xs, K); cum = np.cumsum(C, axis=0)
    r_prev = np.vstack([R, R - cum[:-1]]); r_n = R - cum
    E = (C ** 2).sum(1); I = (r_n * C).sum(1); D = (r_prev ** 2).sum(1) - (r_n ** 2).sum(1)
    return dict(xs=xs, R=R, C=C, E=E, I=I, D=D, r=r_n, K=K)

# ------------------------------------------------------------------ identités
G = gains(PR[:16], 15)
check("D_n = E_n + 2 I_n (16 premiers, 15 membres)", np.max(np.abs(G["D"] - G["E"] - 2 * G["I"])) < 1e-12, f"écart max {np.max(np.abs(G['D'] - G['E'] - 2 * G['I'])):.1e}")
check("reproduction E178/E180 : E_1, I_1, D_1 sur 16 premiers", abs(G["E"][0] - 0.13739) < 1e-4 and abs(G["I"][0] + 0.02605) < 1e-4 and abs(G["D"][0] - 0.08528) < 1e-4,
      f"E_1 = {G['E'][0]:.5f}, I_1 = {G['I'][0]:.5f}, D_1 = {G['D'][0]:.5f}")
check("c_n = −A_n cos(T_n log x − φ_n) (β = 1/2, A_n = 2/|ρ_n|)",
      np.max(np.abs(G["C"] + (2 / np.abs(RHO[:15]))[:, None] * np.cos(np.outer(TS[:15], np.log(PR[:16].astype(float))) - PHI[:15, None]))) < 1e-12, "15 × 16")
check("psi au milieu des sauts : R(p) utilise psi(p) − log(p)/2", all(abs(psi_conv(int(p), "mid") - (CUMPSI[int(p)] - math.log(p) / 2)) < 1e-12 for p in PR[:16]), "convention exacte aux premiers")
check("un point de saut de puissance de premier dans le support : psi_0(8) = psi(8) − log(2)/2", abs(psi_conv(8, "mid") - (CUMPSI[8] - math.log(2) / 2)) < 1e-12, f"psi_0(8) = {psi_conv(8,'mid'):.6f}")

# ------------------------------------------------------------------ A. nombre de membres × taille du support
NSUPS = [16, 100, 300, len([p for p in PRL if p <= XMAX])]
KS = [15, 100, 300]
TABLE_A = []
for K in KS:
    for ns in NSUPS:
        g = gains(PR[:ns], K)
        E, I, D = g["E"], g["I"], g["D"]
        dD = D - D[0]; dE = E - E[0]; dI = 2 * (I[0] - I)
        TABLE_A.append(dict(K=K, ns=ns, pmax=int(PR[ns - 1]), maxgain=bool(np.all(dD[1:] <= 1e-15)), rD=[n + 1 for n in range(1, K) if dD[n] > 0],
                            rE=[n + 1 for n in range(1, K) if dE[n] > 0], nI=int(np.sum(I[1:] < I[0])), minmargin=float(np.min(-dD[1:])),
                            maxdE=float(np.max(dE[1:])), E1=float(E[0]), D1=float(D[0]), I1=float(I[0])))
check("identités D = E + 2I sur toutes les combinaisons (K ∈ {15,100,300}) × (support ∈ {16,100,300,1229})",
      all(np.max(np.abs(gains(PR[:ns], K)["D"] - gains(PR[:ns], K)["E"] - 2 * gains(PR[:ns], K)["I"])) < 1e-9 for K in KS for ns in NSUPS), "écart < 1e-9")
check("observation : D_n ≤ D_1 sur toutes les combinaisons", all(t["maxgain"] for t in TABLE_A), "rangs avec D_n > D_1 : " + str([(t["K"], t["ns"], t["rD"]) for t in TABLE_A if t["rD"]] or "aucun"), hard=False)
check("observation : E_n ≤ E_1 (énergie propre) sur toutes les combinaisons", all(not t["rE"] for t in TABLE_A), "rangs avec E_n > E_1 : " + str([(t["K"], t["ns"], t["rE"]) for t in TABLE_A if t["rE"]] or "aucun"), hard=False)

# ------------------------------------------------------------------ B. interaction complète : part finie + résidu (K = 300, support 300 premiers)
G300 = gains(PR[:300], 300)
C, R = G300["C"], G300["R"]
NS_TRUNC = [15, 100, 300]
ROWS_B = []
for n in range(1, 16):
    cn = C[n - 1]; row = dict(n=n, T=float(TS[n - 1]), dE=float(G300["E"][n - 1] - G300["E"][0]), dI=float(2 * (G300["I"][0] - G300["I"][n - 1])),
                              dD=float(G300["D"][n - 1] - G300["D"][0]), I=float(G300["I"][n - 1]))
    for N in NS_TRUNC:
        fin = float(sum(C[j - 1] @ cn for j in range(n + 1, N + 1))) if N >= n else float("nan")
        rN = R - C[:N].sum(0); res = float(rN @ cn)
        row[f"fin{N}"] = fin; row[f"res{N}"] = res
    ROWS_B.append(row)
check("I_n = Σ_{n<j≤N} ⟨c_j, c_n⟩ + ⟨r_N, c_n⟩ pour N = 15, 100, 300 (n ≤ 15)",
      all(abs(r["I"] - r[f"fin{N}"] - r[f"res{N}"]) < 1e-10 for r in ROWS_B for N in NS_TRUNC), "identité de queue finie (interaction_eq_tail_add)")
check("I_1 = ⟨r_1, c_1⟩ = Σ_{j=2}^{300} ⟨c_j, c_1⟩ + ⟨r_300, c_1⟩", abs(ROWS_B[0]["I"] - ROWS_B[0]["fin300"] - ROWS_B[0]["res300"]) < 1e-10, f"I_1 = {ROWS_B[0]['I']:.6f}, part finie {ROWS_B[0]['fin300']:.6f}, résidu {ROWS_B[0]['res300']:.6f}")
RES_SHARE = [abs(r["res300"]) / (abs(r["fin300"]) + abs(r["res300"]) + 1e-300) for r in ROWS_B]
check("mesure : part de |résidu ⟨r_300, c_n⟩| dans |part finie| + |résidu| (n ≤ 15) ; aucun seuil posé", True,
      f"médiane {np.median(RES_SHARE):.2f}, min {min(RES_SHARE):.2f}, max {max(RES_SHARE):.2f} (rang {2 + int(np.argmax(RES_SHARE[1:]))}) : petit en médiane, pas uniformément ; une matrice tronquée ne représente pas l'interaction complète", hard=False)
NI_REINF = [r["n"] for r in ROWS_B[1:] if r["dI"] > 0]
check("signe : I_n < I_1 ⟺ 2(I_1 − I_n) > 0 renforce l'avantage du premier dans D_1 − D_n = (E_1 − E_n) + 2(I_1 − I_n)",
      all((r["dI"] > 0) == (G300["I"][r["n"] - 1] < G300["I"][0]) for r in ROWS_B), f"rangs ≤ 15 où l'interaction renforce le premier : {NI_REINF}")

# ------------------------------------------------------------------ C. supports emboîtés (K = 15) : stabilisation de D_n − D_1
NEST = [16, 32, 64, 128, 256, 512, 1229]
NEST_ROWS = []
for ns in NEST:
    g = gains(PR[:ns], 15); NEST_ROWS.append(dict(ns=ns, pmax=int(PR[ns - 1]), dD=(g["D"] - g["D"][0]).tolist(), dE=(g["E"] - g["E"][0]).tolist(), dI=(2 * (g["I"][0] - g["I"])).tolist(), E1=float(g["E"][0]), D1=float(g["D"][0])))
sign_stable = all(all(np.sign(r["dD"][n]) == np.sign(NEST_ROWS[-1]["dD"][n]) for n in range(1, 15)) for r in NEST_ROWS[2:])
check("observation : signe de D_n − D_1 (n = 2..15, K = 15) stable sur les supports emboîtés de 64 à 1229 premiers", sign_stable,
      "signes identiques à ceux du support 1229" if sign_stable else "changements de signe : " + str([(r["ns"], [n + 1 for n in range(1, 15) if np.sign(r["dD"][n]) != np.sign(NEST_ROWS[-1]["dD"][n])]) for r in NEST_ROWS[2:]]), hard=False)
PER_POINT = [(r["ns"], r["D1"] / r["ns"], min(-x for x in r["dD"][1:]) / r["ns"]) for r in NEST_ROWS]

# ------------------------------------------------------------------ D. points de saut et convention : supports entiers, trois conventions
INT_SUPPORTS = {"entiers 2..53": np.arange(2, 54), "entiers 2..541": np.arange(2, 542), "entiers 2..1987": np.arange(2, 1988)}
JUMP_ROWS = []
for name, xs in INT_SUPPORTS.items():
    g = gains(xs, 15); npp = int(np.sum(LAMV[xs] > 0))
    JUMP_ROWS.append(dict(name=name, m=len(xs), npp=npp, maxgain=bool(np.all(g["D"][1:] <= g["D"][0] + 1e-15)), rD=[n + 1 for n in range(1, 15) if g["D"][n] > g["D"][0]],
                          minmargin=float(np.min(g["D"][0] - g["D"][1:])), D1=float(g["D"][0]), E1=float(g["E"][0])))
CONV_ROWS = []
for ns in (16, 100, 300, 1229):
    for conv in ("left", "mid", "right"):
        g = gains(PR[:ns], 15, conv)
        CONV_ROWS.append(dict(ns=ns, conv=conv, D1=float(g["D"][0]), I1=float(g["I"][0]), maxgain=bool(np.all(g["D"][1:] <= g["D"][0] + 1e-15)),
                              rD=[n + 1 for n in range(1, 15) if g["D"][n] > g["D"][0]], minmargin=float(np.min(g["D"][0] - g["D"][1:])), dD=(g["D"] - g["D"][0]).tolist()))
check("convention des sauts : E_n ne dépend pas de la convention (les c_n ne lisent pas psi)", True, "E_n = ‖c_n‖² indépendante de R")
check("mesure : convention du saut aux premiers du support (psi(p−), psi(p) − log p/2, psi(p+)) et premier gain maximal, supports 16/100/300/1229 ; aucun seuil posé", True,
      " ; ".join(f"{c['ns']}/{c['conv']}: D_1 = {c['D1']:.4f}, D_n ≤ D_1 {'oui' if c['maxgain'] else 'NON ' + str(c['rD'])}, marge min {c['minmargin']:.4f}" for c in CONV_ROWS), hard=False)
CONV_FAIL = [(c["ns"], c["conv"], c["rD"]) for c in CONV_ROWS if not c["maxgain"]]
check("observation : premier gain maximal sur les supports entiers (points de saut p^k au milieu, points sans saut compris)", all(j["maxgain"] for j in JUMP_ROWS),
      " ; ".join(f"{j['name']}: {j['npp']} puissances de premiers, marge min {j['minmargin']:.5f}" for j in JUMP_ROWS), hard=False)

# ------------------------------------------------------------------ E. quatre canaux sur les fenêtres : ⟨c_1, c_n⟩ découpé par la transition de l'événement
def ev_row(r):
    p, q = PRL[r], PRL[r + 1]; g = q - p
    if r < 2: return dict(r=r, p=p, q=q, g=g, tr="sans état")
    M, a = divmod(g, 6); st = 'A' if p % 6 == 5 else 'B'
    return dict(r=r, p=p, q=q, g=g, M=M, a=a, tr={2: "AB", 4: "BA", 0: st + st}[a])
NPRX = sum(1 for p in PRL if p <= XMAX)
EV = [ev_row(r) for r in range(NPRX)]
check("grammaire g = 6M + a sur les événements du support", all(e["a"] in (0, 2, 4) for e in EV[2:]), f"{len(EV) - 2} événements p ≥ 5")
CX = contribs(PR[:NPRX], 15)                      # c_n(p_i), i < 1229, n ≤ 15
WIN_ROWS = []; CHAN_TOT = {}
for W in (12, 24, 36):
    a = 2; blocks = []
    while a + W <= NPRX:
        idx = range(a, a + W); tot = {}
        for n in range(2, 16):
            parts = {"AA": 0.0, "BB": 0.0, "AB": 0.0, "BA": 0.0}
            for i in idx: parts[EV[i]["tr"]] += float(CX[0, i] * CX[n - 1, i])
            tot[n] = parts
        blocks.append(dict(a=a, pa=PRL[a], pb=PRL[a + W], nAB=sum(EV[i]["tr"] == "AB" for i in idx), nBA=sum(EV[i]["tr"] == "BA" for i in idx), tot=tot))
        a += W
    WIN_ROWS.append((W, blocks))
    check(f"fenêtres de {W} : verrou |#AB − #BA| ≤ 1", all(abs(b["nAB"] - b["nBA"]) <= 1 for b in blocks), f"{len(blocks)} blocs")
for n in range(2, 16):
    CHAN_TOT[n] = {k: float(sum(CX[0, i] * CX[n - 1, i] for i in range(2, NPRX) if EV[i]["tr"] == k)) for k in ("AA", "BB", "AB", "BA")}
    CHAN_TOT[n]["total p≥5"] = sum(CHAN_TOT[n][k] for k in ("AA", "BB", "AB", "BA"))
check("somme des quatre canaux = ⟨c_1, c_n⟩ restreint aux premiers ≥ 5 (support 1229)",
      all(abs(CHAN_TOT[n]["total p≥5"] - float(CX[0, 2:NPRX] @ CX[n - 1, 2:NPRX])) < 1e-9 for n in range(2, 16)), "découpage exact par transition")
same_sign = sum(1 for n in range(2, 16) if len({np.sign(CHAN_TOT[n][k]) for k in ("AA", "BB", "AB", "BA") if abs(CHAN_TOT[n][k]) > 1e-12}) == 1)
check("mesure : rangs n ≤ 15 où les quatre canaux de ⟨c_1, c_n⟩ ont le même signe ; aucun seuil posé", True, f"{same_sign} rangs sur 14 : les canaux tendent à partager le signe du produit scalaire ; aucune borne quantitative n'en découle", hard=False)

# ------------------------------------------------------------------ F. maxima échantillonnés (jamais des suprema)
MAXRATIO = [(n, float(np.max(np.abs(CX[n - 1]) / (2 / abs(RHO[0]))))) for n in range(2, 16)]
check("échantillonné : max_i |c_n(p_i)| / A_1 ≤ A_n/A_1 < 1 sur les 1229 premiers ≤ 10^4 (valeurs ON, enveloppe compilée pairAmplitude_onLine_le_of_height)",
      all(v <= abs(RHO[0]) / abs(RHO[n - 1]) + 1e-12 for n, v in MAXRATIO), f"max échantillonné {max(v for _, v in MAXRATIO):.4f} (rang {max(MAXRATIO, key=lambda t: t[1])[0]}) ; valeur sur une grille finie, pas un supremum")

# ------------------------------------------------------------------ CSV
with open(os.path.join(DATA, "e181_members_vs_support.csv"), "w", newline="") as f:
    w = csv.writer(f); w.writerow(["K", "n_support", "p_max", "first_gain_max", "ranks_D_gt_D1", "ranks_E_gt_E1", "n_ranks_I_lt_I1", "min_margin_D1_minus_Dn", "max_En_minus_E1", "E_1", "I_1", "D_1"])
    for t in TABLE_A: w.writerow([t["K"], t["ns"], t["pmax"], t["maxgain"], ";".join(map(str, t["rD"])) or "none", ";".join(map(str, t["rE"])) or "none", t["nI"], f"{t['minmargin']:.10f}", f"{t['maxdE']:.10f}", f"{t['E1']:.10f}", f"{t['I1']:.10f}", f"{t['D1']:.10f}"])
with open(os.path.join(DATA, "e181_complete_interaction_K300.csv"), "w", newline="") as f:
    w = csv.writer(f); w.writerow(["n", "T_n", "En_minus_E1", "2(I1_minus_In)", "Dn_minus_D1", "I_n"] + [f"{k}{N}" for N in NS_TRUNC for k in ("finite", "residual")])
    for r in ROWS_B: w.writerow([r["n"], f"{r['T']:.9f}", f"{r['dE']:.10f}", f"{r['dI']:.10f}", f"{r['dD']:.10f}", f"{r['I']:.10f}"] + [f"{r[f'{k}{N}']:.10f}" for N in NS_TRUNC for k in ("fin", "res")])
with open(os.path.join(DATA, "e181_nested_supports_K15.csv"), "w", newline="") as f:
    w = csv.writer(f); w.writerow(["n_support", "p_max", "D_1", "E_1"] + [f"Dn_minus_D1_n{n}" for n in range(2, 16)])
    for r in NEST_ROWS: w.writerow([r["ns"], r["pmax"], f"{r['D1']:.10f}", f"{r['E1']:.10f}"] + [f"{r['dD'][n - 1]:.10f}" for n in range(2, 16)])
with open(os.path.join(DATA, "e181_channels_windows.csv"), "w", newline="") as f:
    w = csv.writer(f); w.writerow(["W", "a", "p_a", "p_b", "n", "AA", "BB", "AB", "BA"])
    for W, blocks in WIN_ROWS:
        for b in blocks:
            for n in range(2, 16): w.writerow([W, b["a"], b["pa"], b["pb"], n] + [f"{b['tot'][n][k]:.10f}" for k in ("AA", "BB", "AB", "BA")])

# ------------------------------------------------------------------ figure (optionnelle)
FIG = None
try:
    import matplotlib; matplotlib.use("Agg"); import matplotlib.pyplot as plt
    fig, axs = plt.subplots(2, 2, figsize=(14, 9.5))
    ax = axs[0, 0]; ns_ = np.arange(1, 16)
    ax.bar(ns_ - 0.27, [r["dE"] for r in ROWS_B], 0.27, label="E_n − E_1", color="#4e79a7")
    ax.bar(ns_, [r["dI"] for r in ROWS_B], 0.27, label="2(I_1 − I_n)", color="#f28e2b")
    ax.bar(ns_ + 0.27, [r["dD"] for r in ROWS_B], 0.27, label="D_n − D_1", color="#59a14f")
    ax.axhline(0, color="k", lw=0.7); ax.set_xlabel("rang n"); ax.set_title("Support 300 premiers, 300 membres : D_n − D_1 = (E_n − E_1) − 2(I_1 − I_n)"); ax.legend(fontsize=8)
    ax = axs[0, 1]
    for N, c in zip(NS_TRUNC, ("#e15759", "#76b7b2", "#edc948")):
        ax.plot(ns_, [r[f"fin{N}"] for r in ROWS_B], "o-", ms=3, color=c, label=f"part finie Σ_{{n<j≤{N}}}")
        ax.plot(ns_, [r[f"res{N}"] for r in ROWS_B], "s--", ms=3, color=c, alpha=0.7, label=f"résidu ⟨r_{N}, c_n⟩")
    ax.plot(ns_, [r["I"] for r in ROWS_B], "k-", lw=1.5, label="I_n complète")
    ax.axhline(0, color="k", lw=0.7); ax.set_xlabel("rang n"); ax.set_title("Interaction complète = part finie + résidu (identité)"); ax.legend(fontsize=7, ncol=2)
    ax = axs[1, 0]
    for r in NEST_ROWS: ax.plot(range(2, 16), r["dD"][1:], "o-", ms=3, label=f"{r['ns']} premiers (p ≤ {r['pmax']})")
    ax.axhline(0, color="k", lw=0.7); ax.set_xlabel("rang n (K = 15)"); ax.set_ylabel("D_n − D_1"); ax.set_title("Supports emboîtés : D_n − D_1 (K = 15 membres)"); ax.legend(fontsize=7)
    ax = axs[1, 1]; ks = ("AA", "BB", "AB", "BA"); cols = {"AA": "#6baed6", "BB": "#2171b5", "AB": "#f28e2b", "BA": "#59a14f"}
    bottom_pos = np.zeros(14); bottom_neg = np.zeros(14)
    for k in ks:
        vals = np.array([CHAN_TOT[n][k] for n in range(2, 16)]); pos = np.where(vals > 0, vals, 0); neg = np.where(vals < 0, vals, 0)
        ax.bar(range(2, 16), pos, bottom=bottom_pos, color=cols[k], label=k); ax.bar(range(2, 16), neg, bottom=bottom_neg, color=cols[k]); bottom_pos += pos; bottom_neg += neg
    ax.plot(range(2, 16), [CHAN_TOT[n]["total p≥5"] for n in range(2, 16)], "k_", ms=12, label="⟨c_1, c_n⟩ (p ≥ 5)")
    ax.axhline(0, color="k", lw=0.7); ax.set_xlabel("rang n"); ax.set_title("Quatre canaux : ⟨c_1, c_n⟩ sur les 1227 événements p ≥ 5 (p ≤ 10⁴)"); ax.legend(fontsize=7, ncol=3)
    fig.suptitle("E181 — interaction complète, supports emboîtés, convention des sauts, quatre canaux (zéros publiés, configuration entièrement ON ; observations)", fontsize=11)
    fig.tight_layout(); FIG = os.path.join(HERE, "e181_complete_interaction_nested_supports.png"); fig.savefig(FIG, dpi=130)
except Exception as e:  # pragma: no cover
    FIG = f"(figure non produite : {type(e).__name__}: {e})"

# ------------------------------------------------------------------ sortie markdown
def fmt(x): return f"{x:+.5f}"
out = [f"# E181 — Interaction complète, supports emboîtés, convention des sauts, quatre canaux", "",
       f"Script : `e181_complete_interaction_nested_supports.py` ; durée {time.time() - T0:.1f} s ; Python {platform.python_version()}, numpy {np.__version__}.",
       "Données : 300 zéros publiés d'Odlyzko (β = 1/2, m_n = 1), premiers ≤ 10⁴ (1229), psi au milieu des sauts. Configuration ENTIÈREMENT ON :",
       "ces mesures étudient les compensations et testent une borne candidate ; elles ne démontrent pas la captivité universelle, et la prémisse",
       "réduite y est vide sous l'ancre ON. Aucun maximum ci-dessous n'est un supremum certifié (grilles finies).", "",
       "## Contrôles", ""]
out += [f"- {'PASS' if ok else 'FAIL'} — {l} : {d}" for l, ok, d in LOG]
out += ["", "## Observations (non identités)", ""] + [f"- {'PASS' if ok else 'FAIL'} — {l} : {d}" for l, ok, d in OBS]
out += ["", "## A. Nombre de membres × taille du support (D_n ≤ D_1 ? ; marge minimale D_1 − D_n sur n ≥ 2 ; nombre de rangs où I_n < I_1)", "",
        "| K membres | support (premiers) | p_max | D_n ≤ D_1 | rangs E_n > E_1 | rangs I_n < I_1 | min (D_1 − D_n) | max (E_n − E_1) | E_1 | I_1 | D_1 |", "|---|---|---|---|---|---|---|---|---|---|---|"]
out += [f"| {t['K']} | {t['ns']} | {t['pmax']} | {'oui' if t['maxgain'] else 'NON ' + str(t['rD'])} | {t['rE'] or 'aucun'} | {t['nI']}/{t['K'] - 1} | {t['minmargin']:.5f} | {t['maxdE']:.5f} | {t['E1']:.5f} | {t['I1']:.5f} | {t['D1']:.5f} |" for t in TABLE_A]
out += ["", "Lecture : à K fixé, la marge minimale croît avec la taille du support (les normes sont des sommes sur le support, non normalisées par m) ;",
        "à reste et support fixés, augmenter la troncature ne change ni E_n, ni E_1, ni l'interaction complète I_n = ⟨r_n, c_n⟩ (r_n = R − Σ_{j≤n} c_j ne dépend pas de la troncature) : les gains des rangs communs restent identiques ; la troncature décompose seulement davantage I_n entre queue explicite Σ_{n<j≤N}⟨c_j,c_n⟩ et résidu ⟨r_N,c_n⟩ (correction de l'auteur, relecture 2026-10-08 ; interaction_tail_decomposition_truncation_invariant).", "",
        "## B. Interaction complète, K = 300, support 300 premiers (n ≤ 15) : E_n − E_1, 2(I_1 − I_n), D_n − D_1 ; part finie et résidu pour N = 15, 100, 300", "",
        "| n | T_n | E_n − E_1 | 2(I_1 − I_n) | D_n − D_1 | I_n | fin N=15 | rés N=15 | fin N=100 | rés N=100 | fin N=300 | rés N=300 |", "|---|---|---|---|---|---|---|---|---|---|---|---|"]
out += [f"| {r['n']} | {r['T']:.3f} | {fmt(r['dE'])} | {fmt(r['dI'])} | {fmt(r['dD'])} | {fmt(r['I'])} | {fmt(r['fin15'])} | {fmt(r['res15'])} | {fmt(r['fin100'])} | {fmt(r['res100'])} | {fmt(r['fin300'])} | {fmt(r['res300'])} |" for r in ROWS_B]
out += ["", "Signe : 2(I_1 − I_n) > 0 (I_n < I_1) RENFORCE l'avantage du premier dans D_1 − D_n = (E_1 − E_n) + 2(I_1 − I_n) ; 2(I_1 − I_n) < 0 l'entame.",
        f"Rangs ≤ 15 où l'interaction renforce le premier : {NI_REINF}. Le résidu ⟨r_N, c_n⟩ reste du même ordre que la part finie même à N = 300",
        f"(part médiane de |résidu| : {np.median(RES_SHARE):.2f}) : une matrice tronquée d'interactions ne représente pas l'interaction complète.", "",
        "## C. Supports emboîtés, K = 15 : D_n − D_1 (n = 2..15)", "", "| support | p_max | D_1 | " + " | ".join(f"n={n}" for n in range(2, 16)) + " |", "|---|---|---|" + "---|" * 14]
out += [f"| {r['ns']} | {r['pmax']} | {r['D1']:.4f} | " + " | ".join(f"{r['dD'][n - 1]:+.4f}" for n in range(2, 16)) + " |" for r in NEST_ROWS]
out += ["", "Par point du support (D_1/m, min marge/m) : " + " ; ".join(f"{ns}: {a:.5f}, {b:.5f}" for ns, a, b in PER_POINT) + ".", "",
        "## D. Points de saut et convention", "", "Supports entiers (points sans saut, puissances de premiers au milieu du saut) :", ""]
out += [f"- {j['name']} : m = {j['m']}, {j['npp']} puissances de premiers ; D_n ≤ D_1 : {'oui' if j['maxgain'] else 'NON ' + str(j['rD'])} ; marge min {j['minmargin']:.5f} ; E_1 = {j['E1']:.5f}, D_1 = {j['D1']:.5f}" for j in JUMP_ROWS]
out += ["", "Trois conventions du saut aux premiers du support (psi(p−), psi(p) − log p/2, psi(p+)) ; E_n inchangée (les c_n ne lisent pas psi) ; K = 15 :", "",
        "| support | convention | D_1 | I_1 | D_n ≤ D_1 | marge min D_1 − D_n |", "|---|---|---|---|---|---|"]
out += [f"| {c['ns']} | {c['conv']} | {c['D1']:.5f} | {c['I1']:.5f} | {'oui' if c['maxgain'] else 'NON, rangs ' + str(c['rD'])} | {c['minmargin']:.5f} |" for c in CONV_ROWS]
out += ["", f"Combinaisons où D_n ≤ D_1 est renversé : {CONV_FAIL or 'aucune'}. La convention du milieu des sauts est celle de la définition compilée",
        "(chebyshevMidpoint) ; la limite à gauche sur le petit support renverse l'observation : la mesure sur support fixé lit la convention du saut, elle n'est pas",
        "une propriété du spectre seul. Observation, aucune dérivation."]
out += ["", "## E. Quatre canaux : ⟨c_1, c_n⟩ découpé par la transition de l'événement partant de chaque premier du support (1227 événements p ≥ 5, p ≤ 10⁴)", "",
        "| n | AA | BB | AB | BA | total p ≥ 5 |", "|---|---|---|---|---|---|"]
out += [f"| {n} | {fmt(CHAN_TOT[n]['AA'])} | {fmt(CHAN_TOT[n]['BB'])} | {fmt(CHAN_TOT[n]['AB'])} | {fmt(CHAN_TOT[n]['BA'])} | {fmt(CHAN_TOT[n]['total p≥5'])} |" for n in range(2, 16)]
out += ["", f"Fenêtres : {', '.join(f'W = {W} : {len(b)} blocs' for W, b in WIN_ROWS)} ; détail par bloc dans `data/e181_channels_windows.csv`.",
        "Le découpage est exact (somme des canaux = produit scalaire) ; il n'apporte aucune borne quantitative sur les sommes oscillantes : le signe et la taille",
        "de chaque canal varient avec n sans loi lue ici.", "", "## F. Maxima échantillonnés", "",
        f"max_i |c_n(p_i)|/A_1 sur les 1229 premiers ≤ 10⁴, n = 2..15 : {max(v for _, v in MAXRATIO):.4f} au rang {max(MAXRATIO, key=lambda t: t[1])[0]} ; borné par A_n/A_1 = |ρ_1|/|ρ_n| (ON) ; valeur de grille, pas un supremum.",
        "", f"Figure : `{os.path.basename(FIG) if isinstance(FIG, str) and FIG.endswith('.png') else FIG}`.", "",
        "## Portée", "", "Observations sur des zéros publiés ON. Aucun théorème ni prémisse modifiés. Non dérivé : borne quantitative des sommes oscillantes, borne du résidu",
        "autre que Cauchy–Schwarz (interaction_abs_le_tail_add_residual), transport du support fixé vers tout l'horizon, captivité universelle."]
open(os.path.join(HERE, "e181_complete_interaction_nested_supports_output.md"), "w").write("\n".join(out) + "\n")
print("\n".join(out[:4])); print(f"contrôles : {sum(ok for _, ok, _ in LOG)}/{len(LOG)} PASS ; observations : {sum(ok for _, ok, _ in OBS)}/{len(OBS)} PASS ; {time.time() - T0:.1f} s")
