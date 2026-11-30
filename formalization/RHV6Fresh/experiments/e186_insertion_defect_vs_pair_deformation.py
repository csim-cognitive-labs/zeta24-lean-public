#!/usr/bin/env python3
"""E186 — Défaut d'insertion contre déformation propre d'une paire miroir ; compensation par le complément complet sur des fenêtres
adaptées aux battements (auteur, 2026-10-08, directive en six points, point 5, et relecture E181–E185).

Objets du build (signatures relevées) :
  insertTwo (section 22) : famille conservée + deux membres distincts aux rangs p, p+1, rangs ≥ p décalés de deux ; D'_{k+2} = D_k − 2⟨Δ,c_k⟩, Δ = d₁ + d₂ ;
  insertTwo_sum_tendsto / defect_zero_of_insertTwo_reconstructs / insertTwo_not_reconstruct (Terminal/InsertionExclusion.lean) : la famille insérée somme
  vers R + Δ ; Δ ≠ 0 ⟹ elle ne reconstruit pas R ; AVEUGLE à la position radiale (insertTwo_not_reconstruct_onLine_pair) ;
  complement_modification_tendsto : un complément modifié qui rétablit R somme exactement vers −Δ ;
  grouped_profiles_not_identically_zero : une paire hypothétique à multiplicités positives n'est pas identiquement nulle ;
  normalizedPairContribution_mul : c_n c_j = (A_nA_j/2)[cos((T_n−T_j)u − Δφ) + cos((T_n+T_j)u − Σφ)] (deux cosinus pondérés) ;
  interaction_tail_decomposition_truncation_invariant (E181 corrigée : la troncature ne change pas I_n).
Canal BRUT normalisé (R = (ψ₀ − fond)/√x, représentation NON acquise) sur supports de premiers ; canal LISSÉ normalisé (représentation ACQUISE) sur grille.
Zéros publiés (300 ; 5000 pour la queue lissée), β = 1/2, m = 1 : configuration entièrement ON. Toute insertion est HYPOTHÉTIQUE (aucun vrai zéro).
Un résidu défini PAR DIFFÉRENCE n'est jamais une compensation démontrée admissible.
"""
import os, math, time, csv, platform
import numpy as np

T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.join(HERE, "data")
TS5 = np.array([float(l) for l in open(os.path.join(DATA, "odlyzko_zeros1_first5000.txt")) if l.strip()]); assert len(TS5) == 5000
TS = TS5[:300]; NZ = 300; BETA = 0.5
RHO = BETA + 1j * TS; PHI = np.arctan(TS / BETA); A = 2 / np.sqrt(BETA ** 2 + TS ** 2); RHO5 = BETA + 1j * TS5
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
def psi_mid(x):
    x = float(x); return CUMPSI[int(x)] - (LAMV[int(x)] / 2 if x == int(x) else 0.0)
def R_raw(xs): return np.array([(psi_mid(x) - background(x)) / math.sqrt(x) for x in xs])
def contribs(xs, K=NZ):
    xs = np.asarray(xs, float)
    return -A[:K, None] * np.cos(np.outer(TS[:K], np.log(xs)) - PHI[:K, None])
def single_contrib(T, beta, xs, m=1):
    xs = np.asarray(xs, float); Ab = 2 * xs ** (beta - 0.5) / np.sqrt(beta ** 2 + T ** 2); ph = math.atan2(T, beta)
    return -m * Ab * np.cos(T * np.log(xs) - ph)
ZP_M1 = 1 / 12 - 0.2487544770337842; LD_M1 = ZP_M1 / (-1 / 12)
def smoothed_remainder_norm(xs):
    out = []
    for x in xs:
        x = float(x); n = np.arange(1, int(math.ceil(x))); S = float(np.sum(LAMV[n] * (1 - n / x)))
        triv = sum(-x ** (-2 * k) / (2 * k * (2 * k - 1)) for k in range(1, 60)); bg = x / 2 - LOG2PI + LD_M1 / x + triv
        out.append((S - bg) / math.sqrt(x))
    return np.array(out)
def contribs_smooth(xs, rho, m=1):
    xs = np.asarray(xs, float); lx = np.log(xs)
    return (-2 * m * (np.exp(np.outer(rho, lx)) / (rho * (rho + 1))[:, None]).real) / np.sqrt(xs)[None, :]
def insert_two(C, p, d1, d2): return np.vstack([C[:p - 1], d1[None, :], d2[None, :], C[p - 1:]])
def replace_one(C, j, d1, d2): return np.vstack([C[:j - 1], d1[None, :], d2[None, :], C[j:]])   # le membre j est RETIRÉ, la paire prend sa place
def gains_of(C, R):
    cum = np.cumsum(C, axis=0); r_prev = np.vstack([R, R - cum[:-1]]); r_n = R - cum
    return dict(E=(C ** 2).sum(1), I=(r_n * C).sum(1), D=(r_prev ** 2).sum(1) - (r_n ** 2).sum(1), r=r_n, r_prev=r_prev)
SUPPORTS = {16: PR[:16], 100: PR[:100], 300: PR[:300], 1229: PR[PR <= XMAX]}
GS = {ns: dict(xs=xs.astype(float), R=R_raw(xs.astype(float)), C=contribs(xs.astype(float))) for ns, xs in SUPPORTS.items()}
for ns, g in GS.items(): g.update(gains_of(g["C"], g["R"]))
GAPS = np.diff(PR[:len(PRL) - 1]); CLS = GAPS % 6; MAG = GAPS // 6

# ================================================================== 1. insertion contre remplacement ; contrôle ON à même hauteur
DS = [0.02, 0.05, 0.1, 0.2, 0.3]; STARTS = [2, 10, 50, 100, 200]
ROWS = []
for a in STARTS:
    for L in (3, 4):
        j = a + (L - 1) // 2; p = j + 1; Tp = 0.5 * (TS[j - 1] + TS[j])
        for d in DS:
            row = dict(a=a, L=L, j=j, p=p, d=d, T=float(Tp))
            for ns, xs in SUPPORTS.items():
                g = GS[ns]; C, R = g["C"], g["R"]
                d_lo = single_contrib(Tp, 0.5 - d, xs); d_up = single_contrib(Tp, 0.5 + d, xs)
                on1 = single_contrib(Tp, 0.5, xs); on2 = single_contrib(Tp, 0.5, xs)       # CONTRÔLE : deux contributions ON, même hauteur, mêmes multiplicités, même canal
                delta_ins = d_lo + d_up; delta_rep = d_lo + d_up - C[j - 1]; delta_on = on1 + on2
                gi = gains_of(insert_two(C, p, d_lo, d_up), R); gr = gains_of(replace_one(C, j, d_lo, d_up), R); go = gains_of(insert_two(C, p, on1, on2), R)
                ks = np.arange(p, NZ + 1)
                # identités (insertion) : r'_{N+2} = r_N − Δ ; D'_{k+2} = D_k − 2⟨Δ,c_k⟩ ; remplacement : résidu r''_{N+1} = r_N − Δ_rep
                id_ins = max(np.max(np.abs(gi["r"][-1] - (g["r"][-1] - delta_ins))), np.max(np.abs(gi["D"][ks + 1] - (g["D"][ks - 1] - 2 * delta_ins @ C[ks - 1].T))))
                id_rep = np.max(np.abs(gr["r"][-1] - (g["r"][-1] - delta_rep)))
                id_on = max(np.max(np.abs(go["r"][-1] - (g["r"][-1] - delta_on))), np.max(np.abs(go["D"][ks + 1] - (g["D"][ks - 1] - 2 * delta_on @ C[ks - 1].T))))
                D1 = g["D"][0]
                row[ns] = dict(ident=float(max(id_ins, id_rep, id_on)), n_ins=float(np.linalg.norm(delta_ins)), n_rep=float(np.linalg.norm(delta_rep)), n_on=float(np.linalg.norm(delta_on)),
                               n_diff=float(np.linalg.norm(delta_ins - delta_on)), cos_pair_on=float(delta_ins @ delta_on / max(np.linalg.norm(delta_ins) * np.linalg.norm(delta_on), 1e-300)),
                               rN=float(np.linalg.norm(g["r"][-1])),
                               D_lo=float(gi["D"][p - 1] - D1), D_up=float(gi["D"][p] - D1), D_on1=float(go["D"][p - 1] - D1), D_on2=float(go["D"][p] - D1),
                               later_viol_pair=int(np.sum(gi["D"][ks + 1] > gi["D"][0] + 1e-12)), later_viol_on=int(np.sum(go["D"][ks + 1] > go["D"][0] + 1e-12)), later_total=int(len(ks)),
                               seq_change_pair=float(np.max(np.abs(gi["D"][ks + 1] - g["D"][ks - 1]))), seq_change_on=float(np.max(np.abs(go["D"][ks + 1] - g["D"][ks - 1]))),
                               D1_inv=float(abs(gi["D"][0] - D1) + abs(go["D"][0] - D1)))
            ROWS.append(row)
check("insertion (deux membres distincts, rangs décalés de deux) : r'_{N+2} = r_N − Δ et D'_{k+2} = D_k − 2⟨Δ,c_k⟩ ; remplacement : r''_{N+1} = r_N − (Δ − c_j) ; contrôle ON : mêmes identités (section 22 ; aveugles à β)",
      all(r[ns]["ident"] < 1e-9 for r in ROWS for ns in SUPPORTS), f"{len(ROWS)} configurations × {len(SUPPORTS)} supports")
check("D'_1 invariant par insertion (paire ou ON) sur tous les supports (insertTwo_collectiveGain_one)", all(r[ns]["D1_inv"] < 1e-12 for r in ROWS for ns in SUPPORTS), "identité")
check("insertion ≠ remplacement : les défauts Δ_ins = d_bas + d_haut et Δ_rep = Δ_ins − c_j diffèrent sur chaque support (‖Δ_ins − Δ_rep‖ = ‖c_j‖ > 0)",
      all(abs(np.linalg.norm(GS[ns]["C"][r["j"] - 1]) - np.linalg.norm(0)) > 0 and r[ns]["n_rep"] != r[ns]["n_ins"] for r in ROWS for ns in SUPPORTS), "distinction tenue")
check("défaut d'insertion non nul pour la paire miroir ET pour le contrôle ON (deux membres ON à même hauteur) sur tous les supports : une insertion ON provoque elle aussi un défaut de reconstruction (correction de l'auteur, relecture E184)",
      all(r[ns]["n_ins"] > 1e-6 and r[ns]["n_on"] > 1e-6 for r in ROWS for ns in SUPPORTS), f"min ‖Δ_pair‖ = {min(r[ns]['n_ins'] for r in ROWS for ns in SUPPORTS):.3e}, min ‖Δ_ON‖ = {min(r[ns]['n_on'] for r in ROWS for ns in SUPPORTS):.3e}")
for ns in SUPPORTS:
    ni = np.array([r[ns]["n_ins"] for r in ROWS]); no = np.array([r[ns]["n_on"] for r in ROWS]); nd = np.array([r[ns]["n_diff"] for r in ROWS]); cs = np.array([r[ns]["cos_pair_on"] for r in ROWS])
    ds = np.array([r["d"] for r in ROWS])
    check(f"mesure : support {ns} — ‖Δ_pair‖/‖Δ_ON‖ (min/méd/max) ; déformation propre de la paire ‖Δ_pair − Δ_ON‖/‖Δ_ON‖ (méd ; par d : " +
          ", ".join(f"d={d}: {np.median(nd[ds == d] / no[ds == d]):.3f}" for d in DS) + ") ; cos(Δ_pair, Δ_ON) (min)", True,
          f"{(ni / no).min():.3f}/{np.median(ni / no):.3f}/{(ni / no).max():.3f} ; {np.median(nd / no):.3f} ; {cs.min():.3f} — le défaut d'insertion est commun aux deux ; seule la différence Δ_pair − Δ_ON isole la modification conjointe des phases et amplitudes", hard=False)
    lp = sum(r[ns]["later_viol_pair"] for r in ROWS); lo_ = sum(r[ns]["later_viol_on"] for r in ROWS); lt = sum(r[ns]["later_total"] for r in ROWS)
    dup = np.array([r[ns]["D_up"] for r in ROWS]); dlo = np.array([r[ns]["D_lo"] for r in ROWS]); don = np.array([max(r[ns]["D_on1"], r[ns]["D_on2"]) for r in ROWS])
    check(f"mesure : support {ns} — gains des deux membres insérés et de toute la suite : D'_{{p+1}} − D'_1 (haut, max), D'_p − D'_1 (bas, max), contrôle ON max(D'_p, D'_{{p+1}}) − D'_1 (max) ; rangs ultérieurs D'_{{k+2}} > D'_1 : paire {lp}/{lt}, ON {lo_}/{lt} ; variation max des gains ultérieurs |D'_{{k+2}} − D_k| (paire méd / ON méd)", True,
          f"{dup.max():+.4f} ; {dlo.max():+.4f} ; {don.max():+.4f} ; {np.median([r[ns]['seq_change_pair'] for r in ROWS]):.4f} / {np.median([r[ns]['seq_change_on'] for r in ROWS]):.4f} — toute la suite est modifiée par 2⟨Δ,c_k⟩, pour la paire comme pour le contrôle ON", hard=False)

# ================================================================== 2. canal lissé (représentation acquise) : résidu → −Δ pour la paire ET pour le contrôle ON
GRIDX = np.exp(np.linspace(math.log(2.5), math.log(XMAX - 0.5), 2000)); RS = smoothed_remainder_norm(GRIDX)
CS5000 = contribs_smooth(GRIDX, RHO5); E5000 = RS - CS5000.sum(0)
j = 11; Tp = 0.5 * (TS[j - 1] + TS[j]); SM_ROWS = []
for d in DS:
    rp = np.array([0.5 - d + 1j * Tp, 0.5 + d + 1j * Tp]); ro = np.array([0.5 + 1j * Tp, 0.5 + 1j * Tp])
    dp = contribs_smooth(GRIDX, rp).sum(0); do = contribs_smooth(GRIDX, ro).sum(0)
    res_p = RS - CS5000.sum(0) - dp; res_o = RS - CS5000.sum(0) - do
    SM_ROWS.append((d, float(np.max(np.abs(res_p + dp - E5000))), float(np.max(np.abs(dp))), float(np.max(np.abs(do))), float(np.max(np.abs(dp - do))), float(np.max(np.abs(E5000)))))
check("[lissé, représentation acquise] résidu après insertion = ε_5000 − Δ exactement (paire et contrôle ON) ; Δ_pair et Δ_ON non identiquement nuls sur la grille (hypothetical_mirror_pair_smoothed_not_identically_zero ; insertTwo_residual_tendsto)",
      all(r[1] < 1e-12 and r[2] > 1e-6 and r[3] > 1e-6 for r in SM_ROWS), " ; ".join(f"d={r[0]}: max|Δ_pair| {r[2]:.3e}, max|Δ_ON| {r[3]:.3e}, max|Δ_pair − Δ_ON| {r[4]:.3e}, max|ε_5000| {r[5]:.1e}" for r in SM_ROWS))

# ================================================================== 3. chaînes 3/4/10/12 AVEC leur complément ; magnitudes et classes des événements conservées
LENS = [3, 4, 10, 12]; CM = contribs(GRIDX); SM = R_raw(GRIDX) - CM[0]; CHAIN = {}
def chains(L): return [(a, a + L - 1) for a in range(2, NZ - L + 2)]
# événements premiers de la fenêtre de la chaîne : premiers de rang a..b (occurrences), magnitudes et classes conservées
for L in LENS:
    rows = []
    for a, b in chains(L):
        blk = CM[a - 1:b]; ssum = blk.sum(0); comp = SM - ssum          # complément = S − chaîne (contient le résidu PAR DIFFÉRENCE)
        comp_int = float(np.median(np.abs(ssum) / np.abs(blk).sum(0)))
        cosv = float((ssum * comp).sum() / max(np.linalg.norm(ssum) * np.linalg.norm(comp), 1e-300))
        ratio = float(np.linalg.norm(SM) / (np.linalg.norm(ssum) + np.linalg.norm(comp)))
        ev = np.arange(a - 1, b); cls = CLS[ev]; mag = MAG[ev]
        rows.append(dict(a=a, b=b, comp_int=comp_int, cos=cosv, ratio=ratio, n0=int(np.sum(cls == 0)), n2=int(np.sum(cls == 2)), n4=int(np.sum(cls == 4)), magsum=int(mag.sum())))
    CHAIN[L] = rows
    ci = np.array([r["comp_int"] for r in rows]); co = np.array([r["cos"] for r in rows]); ra = np.array([r["ratio"] for r in rows])
    check(f"mesure : chaînes de {L} avec complément ({len(rows)}) — compensation interne |Σc|/Σ|c| (méd) ; cos(chaîne, complément) (méd/min) ; ‖S‖/(‖chaîne‖ + ‖complément‖) (méd) ; classes mod 6 des événements de la chaîne (0/2/4, total) ; magnitudes Σ⌊g/6⌋ (méd)", True,
          f"{np.median(ci):.3f} ; {np.median(co):+.3f}/{co.min():+.3f} ; {np.median(ra):.3f} ; {sum(r['n0'] for r in rows)}/{sum(r['n2'] for r in rows)}/{sum(r['n4'] for r in rows)} ; {np.median([r['magsum'] for r in rows]):.0f} — la compensation collective par le complément est substantielle (médianes 0,43 → 0,21 de E184 conservées dans l'analyse) ; le complément lu par différence contient le résidu", hard=False)
check("chaînes de 3/4/10/12 : la compensation interne médiane décroît avec la longueur (E184 : 0,43 → 0,21 ; valeurs à conserver dans l'analyse)",
      all(np.median([r["comp_int"] for r in CHAIN[LENS[i]]]) >= np.median([r["comp_int"] for r in CHAIN[LENS[i + 1]]]) for i in range(len(LENS) - 1)),
      " / ".join(f"L={L}: {np.median([r['comp_int'] for r in CHAIN[L]]):.3f}" for L in LENS))

# ================================================================== 4. somme pondérée des deux cosinus de l'interaction ⟨Δ, c_k⟩ ; fenêtres 12/24/36 et fenêtres adaptées aux battements ; résidu
XS = SUPPORTS[1229].astype(float); LX = np.log(XS); C1229 = GS[1229]["C"]
def two_cos(Td, bd, Tk, idx):   # produit d(x) c_k(x) sur les points idx : (A_d A_k/2)[cos((Td−Tk)u − Δφ) + cos((Td+Tk)u − Σφ)]
    Ad = 2 * XS[idx] ** (bd - 0.5) / math.hypot(bd, Td); Ak = A[Tk]; phd = math.atan2(Td, bd); phk = PHI[Tk]
    u = LX[idx]; w = Ad * Ak / 2
    return w * np.cos((Td - TS[Tk]) * u - (phd - phk)), w * np.cos((Td + TS[Tk]) * u - (phd + phk)), w
WIN = []
for d in (0.05, 0.2):
    for k in (0, 9):          # interaction avec c_1 et avec c_10
        tot = (single_contrib(Tp, 0.5 - d, XS) + single_contrib(Tp, 0.5 + d, XS)) @ C1229[k]
        beat_len = math.pi / abs(Tp - TS[k])          # longueur logarithmique d'un demi-tour de battement
        for Wd in (12, 24, 36, "battement×1", "battement×2", "battement×4"):
            if isinstance(Wd, int): starts = list(range(0, len(XS) - Wd, Wd)); wins = [np.arange(s, s + Wd) for s in starts]
            else:
                kk = int(Wd[-1]); wins = []; s = 0
                while s < len(XS):
                    e = s
                    while e < len(XS) and LX[e] - LX[s] < kk * beat_len: e += 1
                    if e - s >= 2: wins.append(np.arange(s, min(e, len(XS))))
                    s = max(e, s + 1)
            sd = ss = sa = 0.0; canc = []
            for idx in wins:
                cd, cs_, w = two_cos(Tp, 0.5 - d, k, idx); cd2, cs2, w2 = two_cos(Tp, 0.5 + d, k, idx)
                sd += cd.sum() + cd2.sum(); ss += cs_.sum() + cs2.sum(); sa += (w + w2).sum() * 2
                canc.append(abs(cd.sum() + cd2.sum()) / max(np.abs(cd).sum() + np.abs(cd2).sum(), 1e-300))
            covered = np.concatenate(wins) if wins else np.array([], int); resid = tot - (sd + ss)
            WIN.append(dict(d=d, k=k + 1, W=str(Wd), nwin=len(wins), sum_d=sd, sum_s=ss, resid=resid, tot=tot, canc_med=float(np.median(canc)) if canc else float("nan"), frac=len(covered) / len(XS), beat=beat_len))
check("⟨Δ, c_k⟩ = Σ_fenêtres [cosinus de différence + cosinus de somme pondérés] + résidu (points hors fenêtres) — identité sur support 1229, Δ = paire (bas + haut)",
      all(abs(r["sum_d"] + r["sum_s"] + r["resid"] - r["tot"]) < 1e-9 for r in WIN), f"{len(WIN)} décompositions (d ∈ {{0,05 ; 0,2}}, k ∈ {{1, 10}}, 6 types de fenêtres)")
for d in (0.05, 0.2):
    for k in (1, 10):
        rows = [r for r in WIN if r["d"] == d and r["k"] == k]
        check(f"mesure : d = {d}, interaction ⟨Δ, c_{k}⟩ (total {rows[0]['tot']:+.4f}) — par type de fenêtre : nombre, part des points couverts, Σ cos-différence, Σ cos-somme, résidu hors fenêtres, annulation médiane |Σcos_d|/Σ|cos_d| par fenêtre (battement : longueur log d'un demi-tour {rows[0]['beat']:.3f})", True,
              " ; ".join(f"{r['W']}: {r['nwin']} fen., {r['frac']:.2f}, {r['sum_d']:+.4f}, {r['sum_s']:+.4f}, {r['resid']:+.4f}, {r['canc_med']:.3f}" for r in rows) + " — l'annulation observée augmente avec la longueur de battement couverte ; aucune borne uniforme n'en découle", hard=False)

# ================================================================== 5. ajustement du complément sur un support initial, test sans réajustement ; coefficients réels contre multiplicités admissibles
FIT = []
for d in (0.05, 0.1, 0.2):
    for p in (3, 11, 51):
        Tq = 0.5 * (TS[p - 2] + TS[p - 1])
        deltas = {ns: single_contrib(Tq, 0.5 - d, GS[ns]["xs"]) + single_contrib(Tq, 0.5 + d, GS[ns]["xs"]) for ns in SUPPORTS}
        for fit_ns in (16, 100):
            C = GS[fit_ns]["C"][1:]            # 299 membres conservés (rangs ≥ 2), coefficients réels libres δ_j
            K = -deltas[fit_ns]
            coef = np.linalg.lstsq(C.T, K, rcond=None)[0]
            coef_int = np.maximum(np.rint(coef), -0.0)     # AJUSTEMENT ESSAYÉ 1 : arrondi ; multiplicités admissibles m_j + δm_j ≥ 1, m_j = 1 ⟹ δm_j ∈ ℕ (aucun retrait)
            # AJUSTEMENT ESSAYÉ 2 : descente par coordonnées sur δm ∈ ℕ (3 passes), résidu minimisé sur le support d'ajustement seulement ;
            # aucun des deux n'est une recherche exhaustive des multiplicités admissibles.
            coef_cd = coef_int.copy(); res_cd = np.linalg.norm(K - C.T @ coef_cd)
            for _pass in range(3):
                for jj in range(len(coef_cd)):
                    for step in (+1, -1):
                        cand = coef_cd[jj] + step
                        if cand < 0: continue
                        trial = coef_cd.copy(); trial[jj] = cand; r_t = np.linalg.norm(K - C.T @ trial)
                        if r_t < res_cd - 1e-12: coef_cd, res_cd = trial, r_t
            row = dict(d=d, p=p, fit=fit_ns, maxcoef=float(np.max(np.abs(coef))), nint=int(np.count_nonzero(coef_int)), ncd=int(np.count_nonzero(coef_cd)),
                       maxcd=int(np.max(coef_cd)))
            for ns in SUPPORTS:
                Cs = GS[ns]["C"][1:]; Ks = -deltas[ns]
                row[ns] = (float(np.linalg.norm(Ks - Cs.T @ coef) / np.linalg.norm(Ks)), float(np.linalg.norm(Ks - Cs.T @ coef_int) / np.linalg.norm(Ks)),
                           float(np.linalg.norm(Ks - Cs.T @ coef_cd) / np.linalg.norm(Ks)))
            FIT.append(row)
check("ajustement du complément (299 coefficients réels libres) sur le support initial : résidu relatif ≈ 0 sur ce support (système sous-déterminé) ; sans réajustement, le résidu relatif sur les supports suivants (100/300/1229) n'est pas nul",
      all(r[r["fit"]][0] < 1e-6 and r[1229][0] > 0.05 for r in FIT), f"{len(FIT)} ajustements")
for fit_ns in (16, 100):
    rows = [r for r in FIT if r["fit"] == fit_ns]
    mod_rows = [r for r in rows if r["ncd"] > 0]
    check(f"mesure : ajustement sur {fit_ns} premiers puis test SANS réajustement — résidu relatif ‖−Δ − C^Tδ‖/‖Δ‖ (coefficients réels : méd par support 16/100/300/1229 ; essai 1 arrondi entier δm ∈ ℕ : méd ; essai 2 descente par coordonnées δm ∈ ℕ : méd) ; max|δ| réel (méd) ; multiplicités modifiées essai 1 / essai 2 (méd, max) ; sur les cas où l'essai 2 modifie des multiplicités : résidu min sur le support d'ajustement, résidu min hors de ce support", True,
          "réels " + "/".join(f"{np.median([r[ns][0] for r in rows]):.3f}" for ns in SUPPORTS) + " ; essai 1 " + "/".join(f"{np.median([r[ns][1] for r in rows]):.3f}" for ns in SUPPORTS) +
          " ; essai 2 " + "/".join(f"{np.median([r[ns][2] for r in rows]):.3f}" for ns in SUPPORTS) +
          f" ; {np.median([r['maxcoef'] for r in rows]):.2f} ; {np.median([r['nint'] for r in rows]):.0f} ({max(r['nint'] for r in rows)}) / {np.median([r['ncd'] for r in rows]):.0f} ({max(r['ncd'] for r in rows)}) ; " +
          (f"{min(r[fit_ns][2] for r in mod_rows):.3f} ; {min(min(r[ns][2] for ns in SUPPORTS if ns > fit_ns) for r in mod_rows):.3f}" if mod_rows else "aucun cas") +
          " — certains ajustements entiers MODIFIENT des multiplicités et abaissent le résidu sur le support d'ajustement ; hors de ce support, sans réajustement, le défaut de reconstruction reste de l'ordre de ‖Δ‖ ; deux ajustements essayés ne sont pas une recherche exhaustive ; un résidu par différence n'est pas une compensation démontrée", hard=False)

# ================================================================== rapport
dur = time.time() - T0
out = ["# E186 — Défaut d'insertion contre déformation propre d'une paire miroir ; compensation par le complément complet sur des fenêtres adaptées aux battements", "",
       f"Script : `e186_insertion_defect_vs_pair_deformation.py` ; durée {dur:.1f} s ; Python {platform.python_version()}, numpy {np.__version__}.", "",
       "Directive de l'auteur (2026-10-08, six points, point 5 ; relecture E181–E185). Lean (build principal, `Terminal/InsertionExclusion.lean`) : `insertTwo_sum_tendsto`, `defect_zero_of_insertTwo_reconstructs`,",
       "`insertTwo_not_reconstruct` (aveugle à la position radiale : `insertTwo_not_reconstruct_onLine_pair`), `complement_modification_tendsto`, `grouped_profiles_not_identically_zero`,",
       "`hypothetical_mirror_pair_insertion_excluded`, `no_representation_carries_intruder`, `authentic_weight_rigid`. Correction majeure de l'auteur : interdire une insertion dans une représentation",
       "complète ne suffit pas à interdire une rupture du régime ; une insertion ON supplémentaire provoque elle aussi un défaut de reconstruction ; ce défaut doit être distingué de l'effet propre",
       "d'une paire miroir. Toutes les insertions sont HYPOTHÉTIQUES (aucun vrai zéro). Un résidu défini par différence n'est jamais une compensation démontrée admissible.", "",
       f"## Contrôles ({sum(1 for l in LOG if l[1])}/{len(LOG)} PASS) et mesures ({len(OBS)})", ""]
for lab, ok, det in LOG: out.append(f"- {'PASS' if ok else 'FAIL'} — {lab} : {det}")
for lab, ok, det in OBS: out.append(f"- {lab} : {det}")
out += ["", "## 1. Insertion contre remplacement ; paire miroir contre contrôle ON (support 1229, d et rang)", "",
        "| a | L | j | p | d | ‖Δ_pair‖ | ‖Δ_ON‖ | ‖Δ_pair − Δ_ON‖ | ‖Δ_rep‖ | D'_p − D'_1 (bas) | D'_{p+1} − D'_1 (haut) | ON : max − D'_1 | ultérieurs violés paire / ON |", "|---|---|---|---|---|---|---|---|---|---|---|---|---|"]
for r in ROWS:
    if r["L"] != 3 or r["a"] not in (2, 10, 100): continue
    q = r[1229]; out.append(f"| {r['a']} | {r['L']} | {r['j']} | {r['p']} | {r['d']} | {q['n_ins']:.4f} | {q['n_on']:.4f} | {q['n_diff']:.4f} | {q['n_rep']:.4f} | {q['D_lo']:+.4f} | {q['D_up']:+.4f} | {max(q['D_on1'], q['D_on2']):+.4f} | {q['later_viol_pair']} / {q['later_viol_on']} sur {q['later_total']} |")
out += ["", "Lecture : insertion (famille conservée, rangs décalés de deux, défaut Δ = d_bas + d_haut) et remplacement (membre j retiré, défaut Δ − c_j) sont deux opérations distinctes. Le défaut",
        "d'insertion existe pour la paire miroir ET pour deux contributions ON à même hauteur, mêmes multiplicités, même canal : il lit l'ajout d'une contribution, pas l'écart à la ligne.",
        "Seule la différence Δ_pair − Δ_ON isole la modification conjointe des phases et des amplitudes due à la position radiale (elle croît avec d). Ce contrôle ne représente pas une autre",
        "famille de vrais zéros.", "",
        "## 2. Chaînes de 3/4/10/12 avec leur complément (grille logarithmique, canal brut, S = R − c_1)", "", "| L | chaînes | compensation interne médiane | cos(chaîne, complément) méd / min | ‖S‖/(‖chaîne‖+‖complément‖) méd | classes 0/2/4 | Σ magnitudes méd |", "|---|---|---|---|---|---|---|"]
for L in LENS:
    rows = CHAIN[L]; out.append(f"| {L} | {len(rows)} | {np.median([r['comp_int'] for r in rows]):.3f} | {np.median([r['cos'] for r in rows]):+.3f} / {min(r['cos'] for r in rows):+.3f} | {np.median([r['ratio'] for r in rows]):.3f} | {sum(r['n0'] for r in rows)}/{sum(r['n2'] for r in rows)}/{sum(r['n4'] for r in rows)} | {np.median([r['magsum'] for r in rows]):.0f} |")
out += ["", "Lecture : la compensation interne décroît avec la longueur (0,43 → 0,21, valeurs d'E184 conservées) : compensation collective substantielle, à garder dans l'analyse ; le complément (lu",
        "par différence, résidu compris) est en général anticorrélé à la chaîne ; magnitudes et classes mod 6 des événements sont conservées et rapportées.", "",
        "## 3. Deux cosinus pondérés de ⟨Δ, c_k⟩ par fenêtres (12/24/36 premiers ; fenêtres adaptées aux battements : longueur logarithmique = 1, 2, 4 demi-tours de battement π/|T_Δ − T_k|), résidu hors fenêtres", "",
        "| d | k | fenêtre | nombre | couverture | Σ cos-diff | Σ cos-somme | résidu | annulation médiane |", "|---|---|---|---|---|---|---|---|---|"]
for r in WIN: out.append(f"| {r['d']} | {r['k']} | {r['W']} | {r['nwin']} | {r['frac']:.2f} | {r['sum_d']:+.4f} | {r['sum_s']:+.4f} | {r['resid']:+.4f} | {r['canc_med']:.3f} |")
out += ["", "Lecture : sur une fenêtre de 12 événements le battement est souvent < 1/2 demi-tour (annulation ≈ 1 : peu de compensation OBSERVÉE, aucune impossibilité) ; les fenêtres adaptées aux battements",
        "(≥ 1 demi-tour) montrent une annulation plus forte ; aucune borne uniforme n'en découle (E182 corrigée).", "",
        "## 4. Complément ajusté sur un support initial, testé sans réajustement ; coefficients réels contre multiplicités admissibles", "",
        "| d | p | ajusté sur | résidu rel. réel 16/100/300/1229 | essai 1 (arrondi) 16/100/300/1229 | essai 2 (descente) 16/100/300/1229 | max |δ| réel | modifiées essai 1 / essai 2 | δm max essai 2 |", "|---|---|---|---|---|---|---|---|---|"]
for r in FIT: out.append(f"| {r['d']} | {r['p']} | {r['fit']} | " + "/".join(f"{r[ns][0]:.3f}" for ns in SUPPORTS) + " | " + "/".join(f"{r[ns][1]:.3f}" for ns in SUPPORTS) + " | " + "/".join(f"{r[ns][2]:.3f}" for ns in SUPPORTS) + f" | {r['maxcoef']:.2f} | {r['nint']} / {r['ncd']} | {r['maxcd']} |")
out += ["", "Lecture (corrigée, auteur, 2026-10-08) : des coefficients réels libres représentent −Δ sur le support d'ajustement (système sous-déterminé) et échouent sur les supports suivants sans",
        "réajustement. Les ajustements à multiplicités admissibles (entières, ≥ 1 : aucun membre retiré) MODIFIENT effectivement des multiplicités dans plusieurs cas (jusqu'à une centaine de membres",
        "sur l'ajustement à 100 premiers) et abaissent le résidu sur le support d'ajustement ; hors de ce support, sans réajustement, le défaut de reconstruction reste de l'ordre de ‖Δ‖ (résidu relatif",
        "proche de 1 ou supérieur). Deux ajustements essayés (arrondi, descente par coordonnées) ne constituent pas une recherche exhaustive des multiplicités admissibles. Rigidité compilée : dans",
        "toute représentation spectrale du canal lissé, un intrus a le poids nul et chaque membre authentique garde sa multiplicité (`no_representation_carries_intruder`, `authentic_weight_rigid`) ;",
        "cette unicité ne prouve pas que la famille authentique est ON.", "",
        "## Bilan", "",
        "Compilé (build principal) : exclusion d'une insertion dans une famille complète par unicité de la limite, instance lissée point par point et par coordonnée, non-annulation d'une paire",
        "hypothétique, obligation exacte du complément (somme vers −Δ), rigidité spectrale (aucun intrus, multiplicités fixes). Mesuré : le défaut d'insertion est commun à la paire miroir et au",
        "contrôle ON ; la déformation propre de la paire est la différence Δ_pair − Δ_ON ; la compensation collective par le complément est substantielle (0,43 → 0,21) ; les repondérations",
        "entières essayées modifient des multiplicités et abaissent le résidu sur le support d'ajustement, mais leur défaut de reconstruction hors de ce support reste de l'ordre de ‖Δ‖ (recherche non",
        "exhaustive). Non démontré : qu'un membre OFF de la famille AUTHENTIQUE (sans insertion) contredise la reconstruction ; borne uniforme des cosinus de",
        "l'interaction par fenêtre adaptée aux battements."]
open(os.path.join(HERE, "e186_insertion_defect_vs_pair_deformation_output.md"), "w").write("\n".join(out) + "\n")
with open(os.path.join(DATA, "e186_insertions.csv"), "w", newline="") as f:
    w = csv.writer(f); w.writerow(["a", "L", "j", "p", "d", "support", "n_ins", "n_on", "n_diff", "n_rep", "D_lo", "D_up", "D_on_max", "later_viol_pair", "later_viol_on", "later_total"])
    for r in ROWS:
        for ns in SUPPORTS:
            q = r[ns]; w.writerow([r["a"], r["L"], r["j"], r["p"], r["d"], ns, q["n_ins"], q["n_on"], q["n_diff"], q["n_rep"], q["D_lo"], q["D_up"], max(q["D_on1"], q["D_on2"]), q["later_viol_pair"], q["later_viol_on"], q["later_total"]])
print(f"E186 : {sum(1 for l in LOG if l[1])}/{len(LOG)} PASS, {len(OBS)} mesures, {dur:.1f} s")
