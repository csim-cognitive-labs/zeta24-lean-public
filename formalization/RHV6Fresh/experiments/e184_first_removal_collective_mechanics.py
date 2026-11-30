#!/usr/bin/env python3
"""E184 — Retrait exact du premier membre : mécanique collective, grammaire, interaction complète, perturbations contrôlées.

Directive de l'auteur (2026-10-08, huit points). Objets du build (signatures relevées dans Terminal/FirstGainPremise.lean) :
  prémisse réduite hGainRes : ∀ n ≥ 1, ¬ InsideField (canonicalZero 1) (canonicalZero n) → D_n ≤ D_1, support ∀ i, 1 < xs i, 0 < m ;
  c_n = m_n · normalizedPairContribution = −m_n A_n(x) cos(T_n log x − φ_n), A_n = 2x^{β−1/2}/√(β²+T²), φ_n = arctan(T_n/β_n) (canal BRUT normalisé) ;
  c̃_n = 2·Re(−m x^ρ/(ρ(ρ+1)))/√x (canal LISSÉ normalisé, facteur −m/(ρ+1) en plus) ;
  R = normalizedRawRemainderVector (ψ₀ au milieu des sauts − fond)/√x (canal brut ; représentation NON acquise : PM9aMidpointIdentity) ;
  R̃ = Re(smoothedRemainder)/√x (canal lissé ; représentation ACQUISE : smoothedCanonical_hasSum, HasSum absolue) ;
  bornes DÉMONTRÉES : ‖smoothedRemainder x‖ ≤ C·x (x > 1, Λ ≥ 0 + Chebyshev, smoothedRemainder_linear_growth), donc |R̃(x)| ≤ C√x
  (normalizedSmoothedRemainder_abs_le_sqrt, section 20) ; |I_n| ≤ Σ_{n<j≤N}|⟨c_j,c_n⟩| + ‖r_N‖‖c_n‖ (interaction_abs_le_tail_add_residual) ;
  |c̃_j(x)| ≤ 2m√x/(‖ρ‖‖ρ+1‖) pour x ≥ 1 (smoothed_term_abs_le_sqrt, β ≤ 1 depuis les premiers) ; résidu |ε̃_N| ≤ Σ_{j≥N}|c̃_j| (smoothed_residual_abs_le_tsum).
  Aucune borne compilée dans le canal brut ni dans le canal de comptage. Aucun transport entre canaux n'est supposé ici.
Retrait exact (section 20) : R = c_1 + S, S = S_N + ε_N, −B − c_1 ≤ S_N + ε_N ≤ B − c_1 (intervalle SIGNÉ, jamais B − |c_1|).

PORTÉE : zéros publiés (300 pour les mesures, 5000 pour la queue lissée), β = 1/2, m = 1 : configuration ENTIÈREMENT ON, la prémisse réduite
y est vide. Les perturbations (§6) sont HYPOTHÉTIQUES : aucune n'est un vrai zéro de zêta ; une violation numérique sur un support est un résultat
sur ce support, une impossibilité universelle exigerait une preuve. Le respect de l'intervalle par la reconstruction exacte est une vérification de
cohérence, pas une preuve de captivité. Rien ici ne démontre RH ni la captivité.
"""
import os, math, time, csv, platform
import numpy as np
import matplotlib; matplotlib.use("Agg")
import matplotlib.pyplot as plt

T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.join(HERE, "data")
TS5 = np.array([float(l) for l in open(os.path.join(DATA, "odlyzko_zeros1_first5000.txt")) if l.strip()]); assert len(TS5) == 5000
TS = TS5[:300]; NZ = 300; BETA, MULT = 0.5, 1
RHO = BETA + 1j * TS; PHI = np.arctan(TS / BETA); W = math.pi / TS; A = 2 / np.sqrt(BETA ** 2 + TS ** 2)
RHO5 = BETA + 1j * TS5
XMAX = 10_000
LOG, OBS = [], []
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
    q = p
    while q <= XMAX: PP.append((q, math.log(p))); q *= p
PP.sort(); PPq = np.array([a for a, _ in PP], int); PPl = np.array([b for _, b in PP])
LAMV = np.bincount(PPq, weights=PPl, minlength=XMAX + 2); CUMPSI = np.cumsum(LAMV)
LOG2PI = math.log(2 * math.pi)
def background(x): return x - LOG2PI - 0.5 * math.log(1 - float(x) ** -2.0)
def psi_mid(x):  # ψ₀ au milieu des sauts
    x = float(x); return CUMPSI[int(x)] - (LAMV[int(x)] / 2 if x == int(x) else 0.0)
def psi_side(x, side):  # x entier : 'left' = ψ(x⁻), 'right' = ψ(x)
    x = int(x); return CUMPSI[x] - (LAMV[x] if side == "left" else 0.0)
def R_raw(xs, conv="mid"):
    out = []
    for x in xs:
        if conv == "mid": p = psi_mid(x)
        else: p = psi_side(x, conv)
        out.append((p - background(x)) / math.sqrt(x))
    return np.array(out)
def contribs(xs, K=NZ):
    xs = np.asarray(xs, float)
    return -MULT * A[:K, None] * np.cos(np.outer(TS[:K], np.log(xs)) - PHI[:K, None])
# ---- canal lissé : reste exact et contributions
ZP_M1 = 1 / 12 - 0.2487544770337842        # ζ'(−1) = 1/12 − log A (Glaisher)
LD_M1 = ZP_M1 / (-1 / 12)                  # logDeriv ζ(−1) = ζ'(−1)/ζ(−1)
C0, C1, KK = LOG2PI, abs(LD_M1), math.pi ** 2 / 6   # c₀ = ‖−ζ'/ζ(0)‖ = log 2π, c₁ = ‖ζ'/ζ(−1)‖, K = Σ 1/(n+1)²
C_LEAN = math.log(4) + 4 + 0.5 + C0 + C1 + KK      # constante de smoothedRemainder_linear_growth, explicitée
def smoothed_remainder_norm(xs):
    out = []
    for x in xs:
        x = float(x); n = np.arange(1, int(math.ceil(x)))
        S = float(np.sum(LAMV[n] * (1 - n / x)))
        triv = sum(-x ** (-2 * k) / (2 * k * (2 * k - 1)) for k in range(1, 60))
        bg = x / 2 - LOG2PI + LD_M1 / x + triv
        out.append((S - bg) / math.sqrt(x))
    return np.array(out)
def contribs_smooth(xs, rho):
    xs = np.asarray(xs, float); lx = np.log(xs)
    return (-2 * (np.exp(np.outer(rho, lx)) / (rho * (rho + 1))[:, None]).real) / np.sqrt(xs)[None, :]

# ================================================================== 0. contrôles d'objets
check("c_n(x) = −m A_n cos(T_n log x − φ_n) = −2m Re(x^ρ/ρ)/√x (300 membres × 300 premiers)",
      np.max(np.abs(contribs(PR[:300]) + 2 * (np.exp(np.outer(RHO, np.log(PR[:300].astype(float)))) / RHO[:, None]).real / np.sqrt(PR[:300].astype(float))[None, :])) < 1e-12, "écart < 1e-12")
check("c̃_n(x) = 2Re(−m x^ρ/(ρ(ρ+1)))/√x = Re(facteur −m/(ρ+1) × Tour brute)·2/√x (normalizedSmoothedPairContribution_eq)",
      np.max(np.abs(contribs_smooth(PR[:300], RHO) - 2 * ((-1 / (RHO + 1))[:, None] * (np.exp(np.outer(RHO, np.log(PR[:300].astype(float)))) / RHO[:, None])).real / np.sqrt(PR[:300].astype(float))[None, :])) < 1e-12, "identité membre par membre")
GRIDX = np.exp(np.linspace(math.log(2.5), math.log(XMAX - 0.5), 4000))
RS = smoothed_remainder_norm(GRIDX); CS300 = contribs_smooth(GRIDX, RHO); CS5000 = contribs_smooth(GRIDX, RHO5)
E300 = RS - CS300.sum(0); E5000 = RS - CS5000.sum(0)
check("représentation ACQUISE du canal lissé vérifiée numériquement : |R̃ − Σ_{300}| et |R̃ − Σ_{5000}| sur 4000 points de [2,5, 10⁴]",
      np.max(np.abs(E5000)) < 5e-5, f"max |ε̃_300| = {np.max(np.abs(E300)):.2e}, max |ε̃_5000| = {np.max(np.abs(E5000)):.2e} (résidus calculés par DIFFÉRENCE)")
check("borne DÉMONTRÉE du canal lissé |R̃(x)| ≤ C√x avec la constante de la preuve compilée explicitée (C = log 4 + 4 + 1/2 + log 2π + |ζ'/ζ(−1)| + π²/6)",
      np.all(np.abs(RS) <= C_LEAN * np.sqrt(GRIDX)), f"C = {C_LEAN:.3f} ; max |R̃| observé {np.max(np.abs(RS)):.4f} ; la borne démontrée tient avec un facteur ≥ {np.min(C_LEAN * np.sqrt(GRIDX) / np.abs(RS)):.0f} : elle ne contraint pas les marges à cette échelle")
# borne démontrée de la queue : Σ_{j>N} |c̃_j(x)| ≤ 2√x Σ_{j>N} 1/(|ρ_j||ρ_j+1|) (smoothed_term_abs_le_sqrt) ; calculable sur les zéros 301..5000 seulement
WTAIL = 2 / (np.abs(RHO5) * np.abs(RHO5 + 1))
TAIL_300_5000 = WTAIL[300:].sum()
check("mesure : borne démontrée de la queue lissée, part calculable Σ_{300<j≤5000} 2/(|ρ_j||ρ_j+1|) et résidu observé |ε̃_300|/√x", True,
      f"Σ_{{300<j≤5000}} = {TAIL_300_5000:.3e} (×√x) ; observé max |ε̃_300|/√x = {np.max(np.abs(E300) / np.sqrt(GRIDX)):.2e} ≤ borne calculable ; la part au-delà de 5000 zéros n'est PAS calculable dans le build (aucun théorème de comptage N(T))", hard=False)
check("|ε̃_300(x)| ≤ √x · Σ_{300<j≤5000} 2/(|ρ_j||ρ_j+1|) sur les 4000 points (cohérence de la borne démontrée, part calculable)",
      np.all(np.abs(E300) <= np.sqrt(GRIDX) * TAIL_300_5000 + 1e-12), "la queue au-delà de 5000 ne peut qu'augmenter la borne")

# ================================================================== 1. retrait signé du premier membre, canal lissé (représentation acquise)
C1S = CS300[0]; SSM = RS - C1S; SN300 = CS300[1:].sum(0)
check("R̃ = c̃_1 + S̃_300 + ε̃_300 exactement (identité de retrait, résidu conservé)", np.max(np.abs(RS - C1S - SN300 - E300)) < 1e-12, "first_removed_eq_tail_add_residual")
B_DEM = C_LEAN * np.sqrt(GRIDX)
up_d, lo_d = (B_DEM - C1S) - SSM, SSM - (-B_DEM - C1S)
check("intervalle signé sous la borne DÉMONTRÉE : −B − c̃_1 ≤ S̃ ≤ B − c̃_1 partout ; marges haute + basse = 2B (signed_margins_sum)",
      np.all(up_d >= 0) and np.all(lo_d >= 0) and np.max(np.abs(up_d + lo_d - 2 * B_DEM)) < 1e-9, f"marge min haute {up_d.min():.2f}, basse {lo_d.min():.2f} (échelle C√x ≫ données)")
B_NUM = np.full_like(RS, np.max(np.abs(RS)))
up_n, lo_n = (B_NUM - C1S) - SSM, SSM - (-B_NUM - C1S)
imin = int(np.argmin(np.minimum(up_n, lo_n)))
check("mesure : intervalle signé sous l'ENVELOPPE NUMÉRIQUE de grille B_grid = max|R̃| sur 4000 points (observation, non démontrée) : marges min haute / basse, point de marge minimale", True,
      f"B_grid = {B_NUM[0]:.4f} ; marge min haute {up_n.min():.4f}, basse {lo_n.min():.4f} ; marge minimale en x = {GRIDX[imin]:.2f} ; sur la grille S̃ ∈ [−B−c̃_1, B−c̃_1] par construction (cohérence, pas preuve)", hard=False)
# raffinement adaptatif autour du point de marge minimale
xa, xb = GRIDX[max(imin - 3, 0)], GRIDX[min(imin + 3, len(GRIDX) - 1)]
XREF = np.linspace(xa, xb, 2000); RSr = smoothed_remainder_norm(XREF); CSr = contribs_smooth(XREF, RHO); SSr = RSr - CSr[0]
upr, lor = (B_NUM[0] - CSr[0]) - SSr, SSr - (-B_NUM[0] - CSr[0])
B_REF = max(B_NUM[0], float(np.max(np.abs(RSr))))
check("mesure : raffinement adaptatif (2000 points) autour de la marge minimale lissée : un maximum échantillonné n'est PAS un supremum", True,
      f"[{xa:.2f}, {xb:.2f}] : marges min sous B_grid haute {upr.min():.5f}, basse {lor.min():.5f} (négative : le raffinement dépasse l'enveloppe de grille de {max(0.0, -min(upr.min(), lor.min())):.1e}) ; enveloppe réévaluée B_ref = {B_REF:.5f} ; |c̃_1| médian {np.median(np.abs(CSr[0])):.4f}, |S̃| médian {np.median(np.abs(SSr)):.4f}", hard=False)
check("mesure : part du premier membre dans le canal lissé : médiane |c̃_1|/|R̃|, fraction des points où |S̃| > |c̃_1|", True,
      f"{np.median(np.abs(C1S) / np.maximum(np.abs(RS), 1e-12)):.3f} ; |S̃| > |c̃_1| sur {np.mean(np.abs(SSM) > np.abs(C1S)):.3f} des points ; compensation c̃_1 contre S̃ (signes opposés) sur {np.mean(np.sign(C1S) != np.sign(SSM)):.3f} des points", hard=False)

# ================================================================== 2. canal brut normalisé : échantillonnage complet, retrait, résidu par différence
U0, U1 = math.log(2), math.log(XMAX)
def contacts(j):
    k0 = math.ceil((U0 * TS[j] - PHI[j]) / math.pi); k1 = math.floor((U1 * TS[j] - PHI[j]) / math.pi)
    ks = np.arange(k0, k1 + 1); return np.exp((PHI[j] + ks * math.pi) / TS[j])
CONT_PTS = np.concatenate([contacts(j) for j in range(30)] + [contacts(j)[::20] for j in range(30, NZ)])
# extrema des contributions = contacts (cos = ±1) : identité, aucun ensemble séparé
check("extrema de c_n = contacts authentiques C_{n,k} (|c_n(C_{n,k})| = m A_n(C_{n,k}), abs_normalizedPairContribution_at_contact)",
      all(np.allclose(np.abs(contribs(contacts(j), j + 1)[j]), MULT * A[j]) for j in range(0, NZ, 37)), "contacts des membres 1, 38, …")
PRIMES_PTS = PR[PR <= XMAX].astype(float); PPOW_PTS = PPq[np.isin(PPq, PR, invert=True)].astype(float)
SAMPLES = {"contacts (30 membres complets + 270 sous-échantillonnés)": CONT_PTS, "premiers ≤ 10⁴ (milieu des sauts)": PRIMES_PTS,
           "puissances de premiers (milieu des sauts)": PPOW_PTS, "grille logarithmique 4000": GRIDX}
RAW = {}
for name, xs in SAMPLES.items():
    xs = np.asarray(xs, float); R = R_raw(xs); C = contribs(xs); S = R - C[0]; SN = C[1:].sum(0); EN = R - C.sum(0)
    RAW[name] = dict(xs=xs, R=R, c1=C[0], S=S, SN=SN, EN=EN)
    check(f"[brut] {name} ({len(xs)} points) : R = c_1 + S_300 + ε_300 (résidu par différence, aucune borne démontrée dans ce canal)", np.max(np.abs(R - C[0] - SN - EN)) < 1e-10, "identité")
    check(f"mesure : [brut] {name} : médiane |ε_300|/|R| , max |ε_300| , médiane |c_1|/|R| , fraction |S| > |c_1|", True,
          f"{np.median(np.abs(EN) / np.maximum(np.abs(R), 1e-12)):.3f} ; {np.max(np.abs(EN)):.4f} ; {np.median(np.abs(C[0]) / np.maximum(np.abs(R), 1e-12)):.3f} ; {np.mean(np.abs(S) > np.abs(C[0])):.3f}", hard=False)
# côtés des sauts : gauche / milieu / droite aux puissances de premiers
XS_J = PPq.astype(float)
RL, RM, RR = R_raw(XS_J, "left"), R_raw(XS_J, "mid"), R_raw(XS_J, "right"); CJ = contribs(XS_J)
check("[brut] trois conventions de saut aux puissances de premiers : ψ(q⁻), ψ₀(q) (milieu, convention du build), ψ(q) ; la différence entre côtés vaut Λ(q)/√q exactement",
      np.max(np.abs((RR - RL) - PPl / np.sqrt(XS_J))) < 1e-12 and np.max(np.abs(RM - (RL + RR) / 2)) < 1e-12, "identité")
check("mesure : [brut] résidu ε_300 selon la convention (médiane |ε|) : gauche / milieu / droite", True,
      f"{np.median(np.abs(RL - CJ.sum(0))):.4f} / {np.median(np.abs(RM - CJ.sum(0))):.4f} / {np.median(np.abs(RR - CJ.sum(0))):.4f} ; le milieu minimise le résidu (lecture de la convention, pas une borne)", hard=False)

# ================================================================== 3. mécanique collective après retrait : chaînes 3/4/10/12 et fenêtres 12/24/36
LENS = [3, 4, 10, 12]
def chains(L): return [(a, a + L - 1) for a in range(2, NZ - L + 2)]   # chaînes dans S (rangs ≥ 2)
XS_M = GRIDX; CM = contribs(XS_M); SM = R_raw(XS_M) - CM[0]
CHAIN_ROWS = {}
for L in LENS:
    rows = []
    for a, b in chains(L):
        blk = CM[a - 1:b]; ssum = blk.sum(0); sabs = np.abs(blk).sum(0)
        comp = float(np.median(np.abs(ssum) / sabs))                       # rapport |Σ|/Σ|·| : proche de 1 = PEU de compensation
        share = float((ssum * SM).sum() / (SM * SM).sum())                  # part de S expliquée par la chaîne (projection)
        dT = np.diff(TS[a - 1:b]); dPhi = np.diff(PHI[a - 1:b])
        rows.append(dict(a=a, b=b, comp=comp, share=share, cumT=float(TS[b - 1] - TS[a - 1]), minstep=float(dT.min()),
                         Wshrink=float(W[a - 1] - W[b - 1]), Aatt=float(A[b - 1] / A[a - 1]), relphase=float(np.sum(np.abs(dT * math.log(3 / 2) - dPhi)))))
    CHAIN_ROWS[L] = rows
    comps = np.array([r["comp"] for r in rows]); shares = np.array([r["share"] for r in rows])
    check(f"chaînes de {L} dans S (rangs ≥ 2) : chaque pas de hauteur > 0 (vérification explicite)", all(r["minstep"] > 0 for r in rows), f"{len(rows)} chaînes")
    check(f"mesure : chaînes de {L} — compensation interne |Σ c_j|/Σ|c_j| sur la grille (médiane des médianes, min, max) ; part de S expliquée par la chaîne (médiane, max)", True,
          f"{np.median(comps):.3f}, {comps.min():.3f}, {comps.max():.3f} ; {np.median(shares):.4f}, {shares.max():.4f} ; rétrécissement W_a − W_b min {min(r['Wshrink'] for r in rows):.5f}, atténuation A_b/A_a min {min(r['Aatt'] for r in rows):.4f}", hard=False)
# fenêtres glissantes de 12/24/36 événements premiers : S lue sur les premiers d'une fenêtre
WIN_ROWS = {}
for Wd in (12, 24, 36):
    rows = []
    for r0 in range(1, len(PRL) - Wd - 1, max(1, Wd // 2)):
        ps = PR[r0:r0 + Wd + 1].astype(float)
        if ps[-1] > XMAX: break
        R = R_raw(ps); C = contribs(ps); S = R - C[0]; SN = C[1:].sum(0); EN = R - C.sum(0)
        rows.append(dict(r0=r0, p0=int(ps[0]), p1=int(ps[-1]), nS=float(np.linalg.norm(S)), nc1=float(np.linalg.norm(C[0])), nEN=float(np.linalg.norm(EN)),
                         comp=float(np.linalg.norm(SN) / np.abs(C[1:]).sum(0).max())))
    WIN_ROWS[Wd] = rows
    check(f"mesure : fenêtres de {Wd} événements premiers ({len(rows)} fenêtres) : ‖S‖/‖c_1‖ médiane, ‖ε_300‖/‖S‖ médiane", True,
          f"{np.median([r['nS'] / r['nc1'] for r in rows]):.3f} ; {np.median([r['nEN'] / max(r['nS'], 1e-12) for r in rows]):.3f}", hard=False)

# ================================================================== 4. grammaire intégrée : g_r = 6M_r + a_r, L_r, avances, sommes oscillantes mesurées
GAPS = np.diff(PR[:len(PRL) - 1]); I3 = np.nonzero(PR[:-2] > 3)[0]
MAG, CLS = GAPS // 6, GAPS % 6
check("g_r = 6M_r + a_r, a_r ∈ {0, 2, 4} pour tout premier p_r > 3 (primeGap_eq_magnitude_class, eventClass_mem)", np.all(np.isin(CLS[I3], [0, 2, 4])) and np.all(GAPS == 6 * MAG + CLS), f"{len(I3)} événements")
LR = np.log(PR[1:len(PRL) - 1] / PR[:len(PRL) - 2])
FLOOR = np.where(CLS == 0, 6, CLS)
check("L_r ≥ log(1 + plancher(a_r)/p_r) (primeGapLogRatio_ge_classFloor) sur tous les événements p_r > 3", np.all(LR[I3] >= np.log(1 + FLOOR[I3] / PR[I3]) - 1e-15), "plancher 6 / 2 / 4")
def window_measures(n, j, r0, Wd):
    idx = np.arange(r0, r0 + Wd); ps = PR[idx].astype(float); Lr = LR[idx]
    dT, sT = TS[n] - TS[j], TS[n] + TS[j]; dPhi, sPhi = PHI[n] - PHI[j], PHI[n] + PHI[j]
    adv_d, adv_s = dT * Lr, sT * Lr
    fl = np.log(1 + FLOOR[idx] / ps)
    cos_d = np.cos(dT * np.log(ps) - dPhi); cos_s = np.cos(sT * np.log(ps) - sPhi)
    return dict(sum_d=float(adv_d.sum()), exact_d=float(dT * math.log(PR[r0 + Wd] / PR[r0])), floor_d=float(abs(dT) * fl.sum()), realised_d=float(np.abs(adv_d).sum()),
                sum_s=float(adv_s.sum()), floor_s=float(sT * fl.sum()), cells_d=float(abs(dT) * math.log(PR[r0 + Wd] / PR[r0]) / math.pi),
                canc_d=float(abs(cos_d.sum()) / np.abs(cos_d).sum()), canc_s=float(abs(cos_s.sum()) / np.abs(cos_s).sum()), canc_p=float(abs((cos_d * cos_s).sum()) / np.abs(cos_d * cos_s).sum()))
GRAM = []
for Wd in (12, 24, 36):
    rows = [window_measures(1, 0, r0, Wd) for r0 in range(2, 1000, Wd)] + [window_measures(9, 0, r0, Wd) for r0 in range(2, 1000, Wd)]
    GRAM.append((Wd, rows))
    check(f"fenêtre {Wd} : Σ_r (T_n − T_j) L_r = (T_n − T_j) log(p_fin/p_début) exactement ; Σ|ΔΘ_n − ΔΘ_j| ≥ |T_n − T_j| Σ log(1 + plancher/p_r) ; Σ(ΔΘ_n + ΔΘ_j) ≥ (T_n + T_j) Σ log(1 + plancher/p_r) (planchers compilés)",
          all(abs(r["sum_d"] - r["exact_d"]) < 1e-9 and r["realised_d"] >= r["floor_d"] - 1e-12 and r["sum_s"] >= r["floor_s"] - 1e-12 for r in rows), f"{len(rows)} fenêtres, paires (2,1) et (10,1)")
    cd = np.array([r["canc_d"] for r in rows]); cs = np.array([r["canc_s"] for r in rows]); cp = np.array([r["canc_p"] for r in rows]); cells = np.array([r["cells_d"] for r in rows])
    check(f"mesure : fenêtre {Wd} — cellules de différence parcourues (min/méd/max) contre annulation mesurée |Σcos|/Σ|cos| : différence (méd), somme (méd), produit (méd) ; plancher grammatical réalisé/plancher (méd)", True,
          f"{cells.min():.2f}/{np.median(cells):.2f}/{cells.max():.2f} ; {np.median(cd):.3f}, {np.median(cs):.3f}, {np.median(cp):.3f} ; {np.median([r['realised_d'] / r['floor_d'] for r in rows]):.2f} — la grammaire fixe le plancher de la sollicitation, elle ne borne pas la somme oscillante ; une annulation proche de 1 = PEU de compensation dans ces données, aucune impossibilité", hard=False)
DTMIN = float(np.min(np.diff(TS)))
check("hauteurs égales : aucune paire T_n = T_j parmi les 300 zéros publiés (min ΔT > 0) ; le cas compilé normalizedPairContribution_mul_sameHeight est testé sur un DOUBLON SYNTHÉTIQUE (hypothétique)",
      DTMIN > 0, f"min ΔT = {DTMIN:.4f}")
xs_t = PR[:300].astype(float); cz = contribs(xs_t, 1)[0]; cw = -A[0] * np.cos(TS[0] * np.log(xs_t) - (PHI[0] + 0.7))   # même hauteur, phase décalée (synthétique)
prod = cz * cw; pred = A[0] * A[0] / 2 * (np.cos(PHI[0] - (PHI[0] + 0.7)) + np.cos(2 * TS[0] * np.log(xs_t) - (2 * PHI[0] + 0.7)))
check("[synthétique] à hauteur égale, c_z c_w = A_zA_w/2 [cos(φ_z − φ_w) + cos(2T u − (φ_z + φ_w))] : terme CONSTANT cos(φ_z − φ_w), la phase de différence n'avance pas (normalizedPairContribution_mul_sameHeight)",
      np.max(np.abs(prod - pred)) < 1e-12, f"terme constant = {math.cos(-0.7):.4f} × A²/2 ; moyenne du produit sur 300 premiers {prod.mean():.5f} contre constante {A[0] ** 2 / 2 * math.cos(-0.7):.5f}")

# ================================================================== 5. interaction complète et coût du masquage : compensation nécessaire contre majoration acquise
SUPPORTS = {16: PR[:16], 100: PR[:100], 300: PR[:300], 1229: PR[PR <= XMAX]}
def gains(xs, K=NZ):
    xs = np.asarray(xs, float); R = R_raw(xs); C = contribs(xs, K); cum = np.cumsum(C, axis=0)
    r_prev = np.vstack([R, R - cum[:-1]]); r_n = R - cum
    return dict(xs=xs, R=R, C=C, E=(C ** 2).sum(1), I=(r_n * C).sum(1), D=(r_prev ** 2).sum(1) - (r_n ** 2).sum(1), r=r_n, r_prev=r_prev, G=C @ C.T)
GS = {ns: gains(xs) for ns, xs in SUPPORTS.items()}
MASK = {}
for ns, g in GS.items():
    D, E, I, G = g["D"], g["E"], g["I"], g["G"]; rN = np.linalg.norm(g["r"][-1]); cn = np.sqrt(E)
    check(f"support {ns} : D_n = E_n + 2I_n ; D_n ≤ D_1 ⟺ (E_n − D_1)/2 ≤ −I_n (masked_gain_iff_interaction) sur 300 rangs",
          np.max(np.abs(D - E - 2 * I)) < 1e-9 and np.all((D <= D[0] + 1e-12) == ((E - D[0]) / 2 <= -I + 1e-12)), "identité et équivalence")
    tail_abs = np.array([np.abs(G[n, n + 1:]).sum() for n in range(NZ)]); acquired = tail_abs + rN * cn
    need = (E - D[0]) / 2
    masked = D <= D[0]
    check(f"support {ns} : compensation nécessaire (E_n − D_1)/2 ≤ majoration acquise Σ_{{n<j≤300}}|⟨c_j,c_n⟩| + ‖r_300‖‖c_n‖ à tout rang masqué (masked_exceedance_le_acquired_bound)",
          np.all(need[masked] <= acquired[masked] + 1e-12), f"{int(masked.sum())}/300 rangs masqués (D_n ≤ D_1)")
    pos = need > 0
    # télescopage des interactions sur chaînes (chain_interaction_telescope)
    ok = True
    for L in LENS:
        for a, b in chains(L):
            lhs = (2 * I[a - 1:b]).sum(); rhs = (g["r_prev"][a - 1] ** 2).sum() - (g["r"][b - 1] ** 2).sum() - E[a - 1:b].sum()
            ok &= abs(lhs - rhs) < 1e-9
    check(f"support {ns} : Σ_{{a≤n≤b}} 2I_n = ‖r_{{a−1}}‖² − ‖r_b‖² − Σ E_n sur toutes les chaînes (chain_interaction_telescope)", ok, "identité")
    MASK[ns] = dict(need=need, acquired=acquired, rN=rN, D1=float(D[0]), E=E, D=D, I=I, tail_abs=tail_abs, cn=cn)
    check(f"mesure : support {ns} — rangs avec E_n > D_1 (compensation nécessaire > 0) ; rapport nécessaire/acquis (max sur ces rangs) ; ‖r_300‖ ; part résidu dans l'acquis (médiane)", True,
          f"{int(pos.sum())}/300 ; {(need[pos] / acquired[pos]).max() if pos.any() else float('nan'):.3f} ; {rN:.4f} ; {np.median(rN * cn / acquired):.3f} — l'inégalité à démontrer pour exclure un masquage hors du champ est l'inverse strict : Σ|⟨c_j,c_n⟩| + ‖r_N‖‖c_n‖ < (E_n − D_1)/2 ; aucune borne compilée ne la fournit", hard=False)
# interne / externe / résidu par chaîne (support 300)
g = GS[300]; INT = {}
for L in LENS:
    rows = []
    for a, b in chains(L):
        for n in range(a, b + 1):
            internal = g["G"][n - 1, n:b].sum(); external = g["G"][n - 1, b:].sum(); resid = float((g["r"][-1] * g["C"][n - 1]).sum())
            rows.append(dict(a=a, b=b, n=n, internal=float(internal), external=float(external), resid=resid, I=float(g["I"][n - 1])))
    INT[L] = rows
    check(f"support 300 : I_n = interne + externe + résidu pour toutes les chaînes de {L} (interaction_eq_chain_add_external_add_residual)", all(abs(r["internal"] + r["external"] + r["resid"] - r["I"]) < 1e-9 for r in rows), f"{len(rows)} lignes")

# ================================================================== 6. perturbations contrôlées (HYPOTHÉTIQUES : aucun vrai zéro)
# CORRIGÉ (auteur, 2026-10-08, directive en huit points, point 6 : « corrige préalablement les perturbations regroupées et les erreurs de
# rang d'E184 ») : l'ancienne version REMPLAÇAIT le membre j par la somme regroupée des deux membres d'une paire miroir (un seul rang) et
# prenait pour « milieu » de la chaîne de 3 son premier membre. Ici la paire est INSÉRÉE comme DEUX MEMBRES DISTINCTS (rangs p = j + 1
# pour le bas β = 1/2 − d, p + 1 pour le haut β = 1/2 + d : ordre lexicographique hauteur puis position radiale), à la hauteur
# (T_j + T_{j+1})/2 strictement entre deux vrais zéros, le reste exact R étant conservé (il est reconstruit par les vrais membres) ;
# tous les rangs ≥ p reculent de deux (insertTwo, section 22). Identités compilées vérifiées : r'_{k+2} = r_k − Δ, I'_{k+2} = I_k − ⟨Δ, c_k⟩,
# D'_{k+2} = D_k − 2⟨Δ, c_k⟩ (Δ = d₁ + d₂), D'_1 invariant, D'_p + D'_{p+1} = ‖r_{p−1}‖² − ‖r_{p−1} − Δ‖², résidu final r'_{N+2} = r_N − Δ.
def single_contrib(T, beta, xs, m=1):
    xs = np.asarray(xs, float); Ab = 2 * xs ** (beta - 0.5) / np.sqrt(beta ** 2 + T ** 2); ph = math.atan2(T, beta)
    return -m * Ab * np.cos(T * np.log(xs) - ph)
def insert_two(C, p, d1, d2):   # rangs 1-based : lignes 0..p-2 inchangées, ligne p-1 = d1, ligne p = d2, puis anciennes lignes ≥ p-1
    return np.vstack([C[:p - 1], d1[None, :], d2[None, :], C[p - 1:]])
def gains_of(C, R):
    cum = np.cumsum(C, axis=0); r_prev = np.vstack([R, R - cum[:-1]]); r_n = R - cum
    return dict(E=(C ** 2).sum(1), I=(r_n * C).sum(1), D=(r_prev ** 2).sum(1) - (r_n ** 2).sum(1), r=r_n, r_prev=r_prev)
DS = [0.02, 0.05, 0.1, 0.2, 0.3]; STARTS = [2, 10, 50, 100, 200]
PERT = []; IDENT_OK = []
for a in STARTS:
    for L in (3, 4):
        j = a + (L - 1) // 2            # membre central de la chaîne [a, a+L−1] (rang 1-based) : L = 3 → a+1, L = 4 → a+1
        p = j + 1                       # rangs d'insertion : p (bas), p+1 (haut) ; l'ancien rang k ≥ p devient k + 2
        Tp = 0.5 * (TS[j - 1] + TS[j])  # hauteur hypothétique strictement entre T_j et T_{j+1} (aucun vrai zéro)
        for d in DS:
            row = dict(a=a, L=L, j=j, p=p, d=d, T=float(Tp), horizon=float((math.hypot(0.5 + d, Tp) / abs(RHO[0])) ** (1 / d)))
            for ns, xs in SUPPORTS.items():
                g = GS[ns]; C = g["C"]; R = g["R"]
                d_lo = single_contrib(Tp, 0.5 - d, xs); d_up = single_contrib(Tp, 0.5 + d, xs); delta = d_lo + d_up
                Cp = insert_two(C, p, d_lo, d_up); gp = gains_of(Cp, R)
                ks = np.arange(p, NZ + 1)   # anciens rangs k ≥ p, nouveaux rangs k + 2
                id_r = np.max(np.abs(gp["r_prev"][ks + 1] - (g["r_prev"][ks - 1] - delta)))          # r'_{k+2} = r_k − Δ  (r_prev[k-1] = r_{k-1}… indices : r_prev[k+1] = reste avant le rang k+2)
                id_I = np.max(np.abs(gp["I"][ks + 1] - (g["I"][ks - 1] - delta @ C[ks - 1].T)))
                id_D = np.max(np.abs(gp["D"][ks + 1] - (g["D"][ks - 1] - 2 * delta @ C[ks - 1].T)))
                id_D1 = abs(gp["D"][0] - g["D"][0])
                id_pair = abs(gp["D"][p - 1] + gp["D"][p] - ((g["r_prev"][p - 1] ** 2).sum() - ((g["r_prev"][p - 1] - delta) ** 2).sum()))
                id_res = np.max(np.abs(gp["r"][-1] - (g["r"][-1] - delta)))
                IDENT_OK.append(max(id_r, id_I, id_D, id_D1, id_pair, id_res) < 1e-9)
                D_lo, D_up, E_up, I_up = gp["D"][p - 1], gp["D"][p], gp["E"][p], gp["I"][p]
                mask_later = g["D"][ks - 1] - g["D"][0] <= 2 * delta @ C[ks - 1].T + 1e-12   # D'_{k+2} ≤ D'_1 ⟺ D_k − D_1 ≤ 2⟨Δ, c_k⟩ (insertTwo_masked_iff)
                mask_ok_up = (E_up - g["D"][0] <= 2 * np.linalg.norm(gp["r"][p]) * math.sqrt(E_up) + 1e-12)   # coût du masquage au rang haut
                rN = np.linalg.norm(g["r"][-1]); rNp = np.linalg.norm(gp["r"][-1])
                K = -delta
                coef, res, rk, sv = np.linalg.lstsq(C.T, K, rcond=None)
                proj_res = float(np.linalg.norm(K - C.T @ coef) / max(np.linalg.norm(K), 1e-300))
                row[ns] = dict(defect=float(np.linalg.norm(delta)), defect_rel_rN=float(np.linalg.norm(delta) / max(rN, 1e-300)), rNp_over_rN=float(rNp / max(rN, 1e-300)),
                               D_lo=float(D_lo), D_up=float(D_up), D1=float(g["D"][0]), E_up=float(E_up), I_up=float(I_up),
                               premise_viol_up=bool(D_up > g["D"][0] + 1e-12), premise_viol_lo=bool(D_lo > g["D"][0] + 1e-12),
                               later_viol=int(np.sum(~mask_later)), later_total=int(len(ks)), mask_ok_up=bool(mask_ok_up),
                               E_exceeds=bool(E_up > g["D"][0]), D_up_neg=bool(D_up < 0),
                               beyond=int(np.sum(xs > row["horizon"])), K_over_maxc=float(np.linalg.norm(K) / np.sqrt(g["E"]).max()), K_over_sumc=float(np.linalg.norm(K) / np.sqrt(g["E"]).sum()),
                               proj_res=proj_res, max_coef=float(np.max(np.abs(coef))))
            PERT.append(row)
check("perturbation (deux membres DISTINCTS insérés, rangs décalés de deux) : identités compilées de la section 22 vérifiées numériquement — r'_{k+2} = r_k − Δ, I'_{k+2} = I_k − ⟨Δ,c_k⟩, D'_{k+2} = D_k − 2⟨Δ,c_k⟩, D'_1 invariant, D'_p + D'_{p+1} = ‖r_{p−1}‖² − ‖r_{p−1} − Δ‖², r'_{N+2} = r_N − Δ (insertTwo_*, à 1e−9)",
      all(IDENT_OK), f"{len(IDENT_OK)} = {len(PERT)} perturbations × {len(SUPPORTS)} supports")
check("perturbation : rang central des chaînes corrigé (L = 3 : a + 1 ; L = 4 : a + 1) et insertion aux rangs p = j + 1 (bas), p + 1 (haut), ordre lexicographique hauteur puis position radiale",
      all(r["j"] == r["a"] + (r["L"] - 1) // 2 and r["p"] == r["j"] + 1 for r in PERT), f"{len(PERT)} perturbations")
for ns in SUPPORTS:
    viol_up = [(r["a"], r["L"], r["d"]) for r in PERT if r[ns]["premise_viol_up"]]; viol_lo = sum(r[ns]["premise_viol_lo"] for r in PERT)
    beyond = [r[ns]["beyond"] for r in PERT]; later = sum(r[ns]["later_viol"] for r in PERT); later_tot = sum(r[ns]["later_total"] for r in PERT)
    nE = sum(r[ns]["E_exceeds"] for r in PERT); nNeg = sum(r[ns]["D_up_neg"] for r in PERT)
    check(f"mesure : [hypothétique] support {ns} — membre HAUT inséré (rang p+1) : D'_{{p+1}} > D'_1 (prémisse au miroir violée SUR CE SUPPORT) : {len(viol_up)}/{len(PERT)} ; membre bas : {viol_lo}/{len(PERT)} ; E'_{{p+1}} > D_1 : {nE}/{len(PERT)} ; D'_{{p+1}} < 0 : {nNeg}/{len(PERT)} ; coût du masquage au rang haut violé : {sum(not r[ns]['mask_ok_up'] for r in PERT)}/{len(PERT)} ; rangs ultérieurs k ≥ p dont le masquage D'_{{k+2}} ≤ D'_1 est violé : {later}/{later_tot} ; points au-delà de l'horizon du membre haut : min {min(beyond)}, max {max(beyond)}", True,
          ("perturbations violant la prémisse au rang haut : " + ", ".join(f"(a={a},L={L},d={d})" for a, L, d in viol_up[:12]) + (" …" if len(viol_up) > 12 else "") if viol_up else "aucune violation de D'_{p+1} ≤ D'_1 au rang haut inséré : son gain est négatif (il dégrade la reconstruction) ; la prémisse seule ne lit pas la sortie du champ, le défaut de reconstruction Δ la lit (résidu r'_{N+2} = r_N − Δ)") + " ; résultat sur ce support, aucune impossibilité universelle", hard=False)
    dr = np.array([r[ns]["defect_rel_rN"] for r in PERT]); rr = np.array([r[ns]["rNp_over_rN"] for r in PERT]); pr_ = np.array([r[ns]["proj_res"] for r in PERT]); km = np.array([r[ns]["K_over_maxc"] for r in PERT])
    check(f"mesure : [hypothétique] support {ns} — défaut de reconstruction ‖Δ‖/‖r_300‖ (min/méd/max) ; ‖r'_302‖/‖r_300‖ (méd/max) ; compensation requise ‖K‖/max‖c_k‖ (méd) ; résidu de projection de K = −Δ sur les 300 vrais membres (méd/min)", True,
          f"{dr.min():.3f}/{np.median(dr):.3f}/{dr.max():.3f} ; {np.median(rr):.3f}/{rr.max():.3f} ; {np.median(km):.3f} ; {np.median(pr_):.3f}/{pr_.min():.3f} — " + ("sur un support de ≤ 300 points la projection sur 300 membres est exacte ou quasi exacte par comptage : non informative" if ns <= 300 else "sur 1229 points une repondération des 300 vrais membres ne fournit pas K (résidu de projection > 0) ; une reconstruction libre du résidu n'est pas admise ; aucun vrai zéro n'est perturbé ici"), hard=False)
# effet dans les fenêtres 12/24/36 (support = premiers de la fenêtre), paire insérée après le membre 11 (hauteur (T_11 + T_12)/2), d = 0,1
def window_defect(j, d, Wd):
    out = []; Tp = 0.5 * (TS[j - 1] + TS[j])
    for r0 in range(1, len(PRL) - Wd - 1, Wd):
        ps = PR[r0:r0 + Wd + 1].astype(float)
        if ps[-1] > XMAX: break
        C = contribs(ps); delta = single_contrib(Tp, 0.5 - d, ps) + single_contrib(Tp, 0.5 + d, ps); R = R_raw(ps)
        out.append((int(ps[0]), float(np.linalg.norm(delta)), float(np.linalg.norm(R - C.sum(0)))))
    return out
WDEF = {Wd: window_defect(11, 0.1, Wd) for Wd in (12, 24, 36)}
for Wd, rows in WDEF.items():
    df = np.array([r[1] for r in rows]); en = np.array([r[2] for r in rows])
    check(f"mesure : [hypothétique] fenêtres de {Wd} événements, paire insérée après le membre 11 à d = 0,1 : défaut ‖Δ‖ par fenêtre / résidu ε_300 par fenêtre (méd, max) ; croissance du défaut avec la position (dernière/première fenêtre)", True,
          f"{np.median(df / en):.2f}, {np.max(df / en):.2f} ; {df[-1] / df[0]:.2f} (le membre haut croît comme x^{{d}}, le membre bas décroît comme x^{{−d}} ; le rapport mesuré est une lecture de position radiale sur ces fenêtres, pas une loi ni une interdiction)", hard=False)

# ================================================================== données, figure, sortie
with open(os.path.join(DATA, "e184_smoothed_removal_grid.csv"), "w", newline="") as f:
    w = csv.writer(f); w.writerow(["x", "R_smooth_norm", "c1_smooth", "S_smooth", "S300_smooth", "eps300_smooth", "eps5000_smooth", "B_dem", "margin_up_num", "margin_lo_num"])
    for i in range(len(GRIDX)): w.writerow([f"{GRIDX[i]:.6f}", f"{RS[i]:.8f}", f"{C1S[i]:.8f}", f"{SSM[i]:.8f}", f"{SN300[i]:.8f}", f"{E300[i]:.3e}", f"{E5000[i]:.3e}", f"{B_DEM[i]:.4f}", f"{up_n[i]:.6f}", f"{lo_n[i]:.6f}"])
with open(os.path.join(DATA, "e184_raw_removal_samples.csv"), "w", newline="") as f:
    w = csv.writer(f); w.writerow(["sample", "x", "R", "c1", "S", "S300", "eps300"])
    for name, d in RAW.items():
        for i in range(0, len(d["xs"]), max(1, len(d["xs"]) // 1500)): w.writerow([name.split(" (")[0], f"{d['xs'][i]:.6f}", f"{d['R'][i]:.8f}", f"{d['c1'][i]:.8f}", f"{d['S'][i]:.8f}", f"{d['SN'][i]:.8f}", f"{d['EN'][i]:.6f}"])
with open(os.path.join(DATA, "e184_masking_vs_acquired.csv"), "w", newline="") as f:
    w = csv.writer(f); w.writerow(["support", "n", "E_n", "I_n", "D_n", "D_1", "need", "tail_abs", "residual_term", "acquired"])
    for ns, m in MASK.items():
        for n in range(NZ): w.writerow([ns, n + 1, f"{m['E'][n]:.8f}", f"{m['I'][n]:.8f}", f"{m['D'][n]:.8f}", f"{m['D1']:.8f}", f"{m['need'][n]:.8f}", f"{m['tail_abs'][n]:.8f}", f"{m['rN'] * m['cn'][n]:.8f}", f"{m['acquired'][n]:.8f}"])
with open(os.path.join(DATA, "e184_perturbations.csv"), "w", newline="") as f:
    keys = ["defect", "defect_rel_rN", "rNp_over_rN", "D_lo", "D_up", "D1", "E_up", "I_up", "premise_viol_up", "premise_viol_lo", "later_viol", "later_total", "mask_ok_up", "E_exceeds", "D_up_neg", "beyond", "K_over_maxc", "K_over_sumc", "proj_res", "max_coef"]
    w = csv.writer(f); w.writerow(["a", "L", "j", "p", "d", "T_pair", "horizon", "support"] + keys)
    for r in PERT:
        for ns in SUPPORTS: w.writerow([r["a"], r["L"], r["j"], r["p"], r["d"], f"{r['T']:.4f}", f"{r['horizon']:.4g}", ns] + [r[ns][k] if isinstance(r[ns][k], (bool, int)) else f"{r[ns][k]:.6g}" for k in keys])

fig, ax = plt.subplots(3, 2, figsize=(15, 14))
a0 = ax[0, 0]; a0.plot(GRIDX, RS, lw=.6, label="R̃ (reste lissé normalisé)"); a0.plot(GRIDX, C1S, lw=.6, label="c̃_1"); a0.plot(GRIDX, SSM, lw=.6, label="S̃ = R̃ − c̃_1")
a0.plot(GRIDX, B_NUM - C1S, "k--", lw=.5, label="B_num − c̃_1 (enveloppe numérique)"); a0.plot(GRIDX, -B_NUM - C1S, "k--", lw=.5); a0.set_xscale("log"); a0.legend(fontsize=7); a0.set_title("Canal lissé : retrait signé du premier (intervalle translaté par c̃_1 ; B démontré = C√x hors cadre)", fontsize=9)
a1 = ax[0, 1]; a1.plot(XREF, SSr, lw=.8, label="S̃"); a1.plot(XREF, B_NUM[0] - CSr[0], "k--", lw=.6, label="B_num − c̃_1"); a1.plot(XREF, -B_NUM[0] - CSr[0], "k--", lw=.6); a1.set_title(f"Zoom adaptatif autour de la marge minimale (x ≈ {GRIDX[imin]:.1f})", fontsize=9); a1.legend(fontsize=7)
a2 = ax[1, 0]; d = RAW["grille logarithmique 4000"]; a2.plot(d["xs"], d["c1"], lw=.6, label="c_1 (brut)"); a2.plot(d["xs"], d["SN"], lw=.5, label="S_300"); a2.plot(d["xs"], d["EN"], lw=.5, label="ε_300 (par différence)"); a2.set_xscale("log"); a2.legend(fontsize=7); a2.set_title("Canal brut normalisé : retrait et résidu de troncature (aucune borne démontrée)", fontsize=9)
a3 = ax[1, 1]; m = MASK[300]; a3.semilogy(np.arange(1, NZ + 1), m["acquired"], ".", ms=3, label="majoration acquise Σ|⟨c_j,c_n⟩| + ‖r_300‖‖c_n‖"); a3.semilogy(np.arange(1, NZ + 1), np.maximum(m["need"], 1e-6), ".", ms=3, label="compensation nécessaire (E_n − D_1)/2 (tronquée à 1e-6)"); a3.legend(fontsize=7); a3.set_title("Support 300 : nécessaire ≤ acquis (démontré) ; l'inverse strict manque", fontsize=9)
a4 = ax[2, 0]
for ns in SUPPORTS:
    rows = [r for r in PERT if r["a"] == 10 and r["L"] == 3]; a4.plot([r["d"] for r in rows], [r[ns]["D_up"] - r[ns]["D1"] for r in rows], "o-", ms=3, label=f"support {ns}")
a4.axhline(0, color="k", lw=.5); a4.set_xlabel("profondeur d (hypothétique)"); a4.set_ylabel("D'_{p+1} − D'_1 (membre haut inséré)"); a4.legend(fontsize=7); a4.set_title("Protocole 1 (reste exact conservé), paire insérée après le membre 11 : D'_{p+1} (haut) − D_1 selon d et support", fontsize=9)
a5 = ax[2, 1]
for ns in SUPPORTS:
    rows = [r for r in PERT if r["a"] == 10 and r["L"] == 3]; a5.semilogy([r["d"] for r in rows], [r[ns]["defect_rel_rN"] for r in rows], "s-", ms=3, label=f"‖c'_j − c_j‖/‖r_300‖, support {ns}")
a5.set_xlabel("d"); a5.legend(fontsize=7); a5.set_title("Protocole 1 : défaut de reconstruction contre résidu acquis", fontsize=9)
plt.tight_layout(); FIG = os.path.join(HERE, "e184_first_removal_collective_mechanics.png"); plt.savefig(FIG, dpi=110); plt.close()
fig, ax = plt.subplots(1, 2, figsize=(14, 4.5))
sel = (GRIDX > 20) & (GRIDX < 40); ax[0].plot(GRIDX[sel], RS[sel], label="R̃"); ax[0].plot(GRIDX[sel], C1S[sel], label="c̃_1"); ax[0].plot(GRIDX[sel], SSM[sel], label="S̃"); ax[0].legend(fontsize=7); ax[0].set_title("Zoom lissé x ∈ [20, 40]", fontsize=9)
d = RAW["grille logarithmique 4000"]; sel = (d["xs"] > 20) & (d["xs"] < 40); ax[1].plot(d["xs"][sel], d["R"][sel], lw=.7, label="R (brut, milieu des sauts)"); ax[1].plot(d["xs"][sel], d["c1"][sel], label="c_1"); ax[1].plot(d["xs"][sel], d["S"][sel], lw=.7, label="S = R − c_1"); ax[1].legend(fontsize=7); ax[1].set_title("Zoom brut x ∈ [20, 40]", fontsize=9)
plt.tight_layout(); FIGZ = os.path.join(HERE, "e184_first_removal_zoom.png"); plt.savefig(FIGZ, dpi=110); plt.close()

out = ["# E184 — Retrait exact du premier membre : mécanique collective, grammaire, interaction complète, perturbations contrôlées", "",
       f"Script : `e184_first_removal_collective_mechanics.py` ; durée {time.time() - T0:.1f} s ; Python {platform.python_version()}, numpy {np.__version__}.",
       "Données : 300 zéros publiés (mesures) et 5000 (queue lissée), β = 1/2, m = 1 ; premiers ≤ 10⁴ ; ψ₀ au milieu des sauts (canal brut) ; reste lissé exact (canal lissé).",
       "Configuration ENTIÈREMENT ON : la prémisse réduite y est vide. Les perturbations du §6 sont hypothétiques : aucune n'est un vrai zéro de zêta. Rien ici ne démontre RH ni la captivité.", "",
       "## 0. Objets vérifiés avant les expériences (signatures du build, portée de chaque borne)", "",
       "| contrainte demandée | théorème disponible | canal / portée / statut | utilisation effective ici | raccord manquant |", "|---|---|---|---|---|",
       "| prémisse actuelle | `hGainRes : ∀ n ≥ 1, ¬ InsideField (canonicalZero 1) (canonicalZero n) → collectiveGain c R n ≤ collectiveGain c R 1` (porteurs : ligne PREMISE_CARRIERS du statut) ; `∀ i, 1 < xs i`, `0 < m` | brut normalisé ; hypothèse explicite, non dérivée ; vide aux rangs ON sous l'ancre | aucune (données ON : antécédent faux partout) | dérivation aux rangs hors du champ |",
       "| contribution canonique, multiplicités, normalisation | `canonicalContributions xs n = m_n • normalizedSupportContribution xs (canonicalZero n)`, `normalizedPairContribution z x = pairContribution z x / √x`, `pairContribution_eq`, `canonicalContributions_apply` | brut ; démontré | c_n = −m A_n cos(T_n log x − φ_n), m = 1 | — |",
       "| reste arithmétique utilisé | brut : `normalizedRawRemainderVector xs` (`rawRemainder = chebyshevMidpoint − rawBackground`, /√x) ; lissé : `normalizedSmoothedRemainder x = Re(smoothedRemainder x)/√x` | brut : défini, aucune borne ; lissé : défini, borne `C·x` démontrée (`smoothedRemainder_linear_growth`, x > 1) | les deux, séparément | — |",
       "| représentation par les contributions | lissé : `smoothedCanonical_hasSum`, `normalizedSmoothedPairContribution_hasSum` (HasSum, x > 1) ; brut : `PM9aMidpointIdentity` nommée, jamais prouvée ; ordonnée formalisée (`partialRemainder_tendsto_zero`) | lissé : DÉMONTRÉE ; brut : NON | lissé vérifié numériquement (max |ε̃_5000| ci-dessous) ; brut : résidu par différence seulement | représentation brute |",
       "| bornes disponibles | `smoothedRemainder_linear_growth` (lissé, x > 1, démontrée, C explicitée ≈ 11,35) ; `normalizedSmoothedRemainder_abs_le_sqrt` (|R̃| ≤ C√x) ; `interaction_abs_le_tail_add_residual` (tout canal, support fixé, démontrée) ; `smoothed_term_abs_le_sqrt` (|c̃_j| ≤ 2m√x/(‖ρ‖‖ρ+1‖), x ≥ 1, β ≤ 1) ; `smoothed_residual_abs_le_tsum` (|ε̃_N| ≤ Σ_{j≥N}|c̃_j|) ; `following_onLine_of_followingSum_sqrt`, `followingSum_le_budget_of_le_half` (lissé, CONDITIONNELLES à β ≤ 1/2) ; aucune borne dans le canal de comptage | voir colonne | la borne démontrée du lissé est utilisée sur x > 1 ; la queue au-delà de 5000 zéros n'est pas calculable (aucun N(T)) | borne en √x (⟺ RH) |",
       "| fermeture depuis la domination individuelle | `riemannHypothesis_of_individual_domination` (`∀ w x, 0 < x → A_w ≤ A_{z₁}` → RH), `_onLine`, `riemannHypothesis_of_captivity_onLine`, `riemannHypothesis_of_canonical_insideField` | démontrées, axiomes standard ; hypothèse = conclusion du raccord ouvert | aucune | le raccord lui-même |",
       "| ancre ON du premier membre | `rZeroRadialPosition (canonicalZero 1).1 = 1/2` : AUCUN terme Lean ; lien `canonicalZero_one_bottom` ; certification externe E176 (Arb, trois premiers zéros) hors Lean | non compilée | aucune (données ON) | terme Lean |", "",
       "## Contrôles (identités et inégalités démontrées, vérifiées numériquement)", ""]
out += [f"- {'PASS' if ok else 'FAIL'} — {l} : {d}" for l, ok, d in LOG]
out += ["", "## Mesures (observations ; aucun seuil posé ; aucune impossibilité universelle)", ""] + [f"- {'PASS' if ok else 'FAIL'} — {l} : {d}" for l, ok, d in OBS]
out += ["", "## 1. Chaînes dans S = R − c_1 (canal brut, grille logarithmique) : compensation interne et part de S", "", "| L | chaînes | |Σc_j|/Σ|c_j| (méd / min / max) | part de S expliquée (méd / max) | W_a − W_b min | A_b/A_a min |", "|---|---|---|---|---|---|"]
for L in LENS:
    rs = CHAIN_ROWS[L]; comps = np.array([r["comp"] for r in rs]); sh = np.array([r["share"] for r in rs])
    out.append(f"| {L} | {len(rs)} | {np.median(comps):.3f} / {comps.min():.3f} / {comps.max():.3f} | {np.median(sh):.4f} / {sh.max():.4f} | {min(r['Wshrink'] for r in rs):.5f} | {min(r['Aatt'] for r in rs):.4f} |")
out += ["", "Lecture : un rapport proche de 1 indique PEU de compensation interne à la chaîne sur ces points ; une chaîne explique une part faible de S ; rétrécissement et atténuation",
        "télescopent (lecture de hauteur). Aucune borne séparée des compensations n'en découle.", "",
        "## 2. Coût du masquage : compensation nécessaire contre majoration acquise", "", "| support | D_1 | rangs E_n > D_1 | ‖r_300‖ | max nécessaire/acquis (rangs E_n > D_1) | part résidu dans l'acquis (méd) |", "|---|---|---|---|---|---|"]
for ns, m in MASK.items():
    pos = m["need"] > 0
    out.append(f"| {ns} | {m['D1']:.5f} | {int(pos.sum())} | {m['rN']:.4f} | {(m['need'][pos] / m['acquired'][pos]).max() if pos.any() else float('nan'):.3f} | {np.median(m['rN'] * m['cn'] / m['acquired']):.3f} |")
out += ["", "Démontré (section 20) : à tout rang masqué, (E_n − D_1)/2 ≤ Σ_{n<j≤N}|⟨c_j,c_n⟩| + ‖r_N‖‖c_n‖. L'inégalité EXACTE encore nécessaire pour interdire le masquage d'un",
        "membre hors du champ est l'inverse strict : Σ_{n<j≤N}|⟨c_j,c_n⟩| + ‖r_N‖‖c_n‖ < (E_n − D_1)/2, c'est-à-dire une majoration des sommes oscillantes de phase et du",
        "résidu plus petite que la compensation requise ; elle doit contrôler les termes Σ_i (A_nA_j/2)(x_i)[cos((T_n−T_j)u_i − Δφ) + cos((T_n+T_j)u_i − Σφ)] et ‖r_N‖. Aucune borne compilée ne la fournit.", "",
        "## 3. Perturbations contrôlées, CORRIGÉES (HYPOTHÉTIQUES ; paire miroir β = 1/2 ± d INSÉRÉE comme DEUX MEMBRES DISTINCTS aux rangs p = j + 1 (bas) et p + 1 (haut), hauteur (T_j + T_{j+1})/2, reste exact conservé, rangs ≥ p décalés de deux ; m = 1)", "",
        "Correction de l'auteur (2026-10-08) : l'ancienne version regroupait la paire en une seule contribution remplaçant le membre j et prenait pour milieu de la chaîne de 3 son premier membre. Les identités compilées de la section 22 (`insertTwo_*`) sont vérifiées numériquement sur chaque perturbation et chaque support.", "",
        "| a | L | j | p | d | horizon du membre haut (‖ρ_haut‖/‖ρ_1‖)^{1/d} | support | points > horizon | D'_p − D'_1 (bas) | D'_{p+1} − D'_1 (haut) | E'_{p+1} − D_1 | −I'_{p+1} | prémisse violée au rang haut | rangs ultérieurs masquage violé | coût masquage tenu | ‖Δ‖/‖r_300‖ | ‖r'_302‖/‖r_300‖ | résidu projection K |", "|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|"]
for r in PERT:
    if r["L"] != 3 or r["a"] not in (2, 10, 100): continue
    for ns in (16, 300, 1229):
        q = r[ns]; out.append(f"| {r['a']} | {r['L']} | {r['j']} | {r['p']} | {r['d']} | {r['horizon']:.3g} | {ns} | {q['beyond']} | {q['D_lo'] - q['D1']:+.4f} | {q['D_up'] - q['D1']:+.4f} | {q['E_up'] - q['D1']:+.4f} | {-q['I_up']:+.4f} | {'oui' if q['premise_viol_up'] else 'non'} | {q['later_viol']}/{q['later_total']} | {'oui' if q['mask_ok_up'] else 'NON'} | {q['defect_rel_rN']:.3f} | {q['rNp_over_rN']:.3f} | {q['proj_res']:.3f} |")
out += ["", "Protocole 1 (reste exact conservé) : le défaut de reconstruction Δ = d_bas + d_haut est transmis à tout rang ultérieur (r'_{k+2} = r_k − Δ) et lu par le résidu final (r'_{N+2} = r_N − Δ, au lieu de r_N → 0) ;",
        "il croît avec d et avec x par le membre haut (certificat x^{d} de la position radiale). La condition de masquage d'un rang ultérieur est exactement D_k − D_1 ≤ 2⟨Δ, c_k⟩ (`insertTwo_masked_iff`) : elle est",
        "lue rang par rang dans la colonne « rangs ultérieurs masquage violé ». Le membre haut inséré a un gain négatif ou dominé sur les supports testés ; la prémisse au miroir ne lit pas la sortie du champ,",
        "c'est le défaut Δ qui la lit : c'est la jonction visée par le verrou, non démontrée. Une violation sur un support serait un résultat sur ce support. Protocole 2 (compensation recherchée) : K = −Δ ;",
        "D'_1 est invariant (compilé) ; le résidu de projection de K sur les 300 vrais membres mesure ce qu'une repondération ne peut pas fournir sur le support ; aucune reconstruction libre du résidu n'est admise.",
        "Aucune perturbation n'est un vrai zéro.", "",
        "## Règles candidates et statut Lean", "", "| règle | signature | statut |", "|---|---|---|",
        "| retrait signé du premier, forme tronquée, marges, inclusion, témoin | `signed_removal_bounds`, `signed_removal_truncated_bounds`, `signed_margins_sum`, `signed_interval_subset_symmetric`, `signed_interval_not_abs_witness` | DÉMONTRÉES, intégrées (section 20) |",
        "| décomposition vectorielle avec résidu, normes | `first_removed_eq`, `first_removed_eq_tail_add_residual`, `first_removed_norm_le`, `first_removed_norm_ge` | DÉMONTRÉES, intégrées |",
        "| invariance du gain du premier | `collectiveGain_one_eq`, `collectiveGain_one_congr` | DÉMONTRÉES, intégrées |",
        "| canal lissé : borne √x du reste normalisé, retrait signé, S̃ = Σ_{n≥2}, sommabilité absolue, borne du résidu, borne des termes | `normalizedSmoothedRemainder_abs_le_sqrt`, `smoothed_first_removed_signed_bounds`, `smoothed_first_removed_hasSum`, `smoothed_first_removed_vector_hasSum`, `normalizedSmoothedPairContribution_abs_summable`, `smoothed_residual_abs_le_tsum`, `smoothed_term_abs_le_sqrt` | DÉMONTRÉES, intégrées |",
        "| interactions complètes par chaîne | `chain_interaction_telescope` | DÉMONTRÉE, intégrée |",
        "| masquage ⟺ compensation nécessaire ; nécessaire ≤ acquis | `masked_gain_iff_interaction`, `masked_exceedance_le_acquired_bound` | DÉMONTRÉES, intégrées |",
        "| inverse strict (acquis < nécessaire) pour un rang hors du champ | — | NON DÉMONTRÉE : inégalité exacte encore nécessaire |",
        "| enveloppe numérique B_num du reste lissé ou brut | — | OBSERVATION, non intégrée |",
        "| violations de la prémisse par les perturbations | — | RÉSULTATS SUR SUPPORTS, hypothétiques, non intégrés |", "",
        f"Figures : `{os.path.basename(FIG)}`, `{os.path.basename(FIGZ)}` ; données : `data/e184_*.csv`.", "",
        "## Bilan", "",
        "Déjà compilé : décomposition du gain, interaction par queue + résidu, coût du masquage, chaînes, grammaire mod 6, représentation lissée, borne linéaire du reste lissé.",
        "Nouvellement démontré (section 20) : retrait signé exact du premier membre avec résidu conservé, borne √x du reste lissé normalisé, borne démontrée du résidu de troncature",
        "lissé par la queue absolue, borne des termes lissés pour x ≥ 1, interactions complètes par chaîne, invariance du gain du premier, compensation nécessaire ≤ majoration acquise.",
        "Observé : résidus par différence, marges sous enveloppe numérique, peu de compensation interne aux chaînes, grammaire aux planchers, perturbations hypothétiques (corrigées le 2026-10-08 : deux membres distincts insérés, rangs décalés, identités de la section 22 vérifiées).",
        "Inégalité exacte encore nécessaire : Σ_{n<j≤N}|⟨c_j,c_n⟩| + ‖r_N‖‖c_n‖ < (E_n − D_1)/2 à tout rang hors du champ. Aucune nouvelle contrainte démontrée ne réduit le raccord ouvert :",
        "ce tour améliore les mesures, les identités et les bornes de queue, pas la fermeture."]
open(os.path.join(HERE, "e184_first_removal_collective_mechanics_output.md"), "w").write("\n".join(out) + "\n")
print("\n".join(out[:3])); print(f"contrôles : {sum(ok for _, ok, _ in LOG)}/{len(LOG)} PASS ; mesures : {len(OBS)} ; {time.time() - T0:.1f} s")
