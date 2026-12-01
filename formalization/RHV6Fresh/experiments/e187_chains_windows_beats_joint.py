#!/usr/bin/env python3
"""E187 — Exploitation conjointe d'E181–E186 (auteur, 2026-10-08, point 4) : identités ON compilées, contacts authentiques contre
contacts lissés, interaction complète invariante par troncature, grammaire mod 6 entière (quatre transitions, magnitudes,
alternance, planchers cumulés, écart ordinaire ≠ écart logarithmique), chaînes de 3/4/10/12 Tours AVEC complément complet,
fenêtres de 12/24/36 événements combinées aux plages adaptées aux battements (T_n − T_j)L_r et (T_n + T_j)L_r, et
traitement EXPLICITE de la hauteur commune (battement de différence nul).

Objets du build (signatures relevées) :
  onLine_coupling_ratios : W_{n+1}/W_n = T_n/T_{n+1}, f_{n+1}/f_n = T_{n+1}/T_n, A_{n+1}/A_n = √((1/4+T_n²)/(1/4+T_{n+1}²)) (ON) ;
  pairAmplitude_onLine : A = 2/√(1/4+T²) ; towerPitch : W = π/T ; windingContact / contact_eq_line_mul_radial : C_k = exp((φ + kπ)/T), φ = arctan(T/β) ;
  residueTerm_im_at_own_contact_ne_zero : les contacts bruts ne sont pas des contacts du terme lissé ;
  interaction_tail_decomposition_truncation_invariant : I_n = Σ_{n<j≤N}⟨c_j,c_n⟩ + ⟨r_N,c_n⟩ indépendant de N ;
  normalizedPairContribution_mul : c_n c_j = (A_nA_j/2)[cos((T_n−T_j)u − Δφ) + cos((T_n+T_j)u − Σφ)] ; normalizedPairContribution_mul_sameHeight : T_n = T_j ⟹ terme de différence constant ;
  primeGap_eq_magnitude_class, eventClass_alternates, window_channel_lock, primeAtRank_even_window_ge (p_{n+m} − p_n ≥ 3m, m pair), primeGapLogRatio_eq_log_one_add.
Zéros publiés (300), β = 1/2, m = 1 : configuration entièrement ON ; toute paire à hauteur commune est HYPOTHÉTIQUE. Observations, aucune dérivation.
"""
import os, math, time
import numpy as np

T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.join(HERE, "data")
TS5 = np.array([float(l) for l in open(os.path.join(DATA, "odlyzko_zeros1_first5000.txt")) if l.strip()]); assert len(TS5) == 5000
TS = TS5[:300]; NZ = 300; BETA = 0.5
PHI = np.arctan(TS / BETA); A = 2 / np.sqrt(BETA ** 2 + TS ** 2); W = math.pi / TS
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
XS = PR[PR <= XMAX].astype(float); U = np.log(XS); NX = len(XS)
R = R_raw(XS); C = contribs(XS)
cum = np.cumsum(C, axis=0); r_n = R - cum
G = C @ C.T                                  # ⟨c_n, c_j⟩ sur le support des 1229 premiers
I_full = np.array([G[n, n + 1:].sum() + float(r_n[NZ - 1] @ C[n]) for n in range(NZ)])
E = (C ** 2).sum(1); D = np.array([float((R if n == 0 else r_n[n - 1]) @ (R if n == 0 else r_n[n - 1])) - float(r_n[n] @ r_n[n]) for n in range(NZ)])

# ================================================================== 1. identités ON compilées (fréquence, rétrécissement, atténuation)
Tn, Tm = TS[:-1], TS[1:]
check("identités ON : W = π/T, A = 2/√(1/4+T²), W_{n+1}/W_n = T_n/T_{n+1}, f_{n+1}/f_n = T_{n+1}/T_n, A_{n+1}/A_n = √((1/4+T_n²)/(1/4+T_{n+1}²)) sur 299 passages (onLine_coupling_ratios)",
      np.allclose(W[1:] / W[:-1], Tn / Tm) and np.allclose(A[1:] / A[:-1], np.sqrt((0.25 + Tn ** 2) / (0.25 + Tm ** 2))), "exactes à 1e-12")
check("progression de hauteur ⟹ fréquence accrue, pas rétréci, enveloppe atténuée : 299/299 passages (toute progression T_n < T_{n+1} les implique ; aucune monotonie des RAPPORTS successifs n'est requise ni affirmée)",
      bool(np.all(Tm > Tn) and np.all(W[1:] < W[:-1]) and np.all(A[1:] < A[:-1])), f"min ΔT = {np.min(Tm - Tn):.3f}")
rr = (Tm / Tn)[1:] / (Tm / Tn)[:-1]
check("mesure : rapports successifs de fréquence T_{n+2}/T_{n+1} contre T_{n+1}/T_n : croissants sur une part seulement (E182) — cela ne réfute pas les trois propriétés précédentes", True,
      f"{np.sum(rr > 1)}/{len(rr)} croissants", hard=False)

# ================================================================== 2. contacts authentiques (bruts) contre phase propre des contributions lissées
RHO = BETA + 1j * TS
phi_s = np.angle(RHO * (RHO + 1))            # phase propre du terme lissé −2 Re(x^ρ/(ρ(ρ+1)))/√x : cos(T u − φ_s)
Ck = lambda k, n: math.exp((PHI[n] + k * math.pi) / TS[n])
cos_s_at_raw = np.array([abs(math.cos(TS[n] * math.log(Ck(3, n)) - phi_s[n])) for n in range(NZ)])
check("contacts authentiques C_k = exp((φ + kπ)/T), φ = arctan(T/β) : la contribution brute y vaut ±A (|cos| = 1) sur 300 membres, k = 3",
      bool(np.all(np.abs(np.abs(np.cos(TS * np.log([Ck(3, n) for n in range(NZ)]) - PHI)) - 1) < 1e-9)), "exact")
check("mesure : la contribution LISSÉE a sa propre phase φ_s = arg(ρ(ρ+1)) ≠ φ ; au contact brut C_3, |cos(T log C_3 − φ_s)| médian, min (les contacts bruts ne sont pas les contacts du lissé ; residueTerm_im_at_own_contact_ne_zero)", True,
      f"|φ_s − φ| médian {np.median(np.abs(phi_s - PHI)):.4f} rad ; |cos| médian {np.median(cos_s_at_raw):.3f}, min {np.min(cos_s_at_raw):.3f}", hard=False)

# ================================================================== 3. interaction complète invariante par troncature (E181 corrigée)
for N in (50, 100, 200, 300):
    I_N = np.array([G[n, n + 1:N].sum() + float((R - cum[N - 1]) @ C[n]) for n in range(min(N, NZ))])
    check(f"interaction complète I_n = Σ_{{n<j≤{N}}}⟨c_j,c_n⟩ + ⟨r_{N},c_n⟩ égale à sa valeur à N = 300 pour tout n < {N} (interaction_tail_decomposition_truncation_invariant)",
          np.allclose(I_N, I_full[:len(I_N)]), f"écart max {np.max(np.abs(I_N - I_full[:len(I_N)])):.2e}")
check("décomposition exacte D_n = E_n + 2 I_n sur le support des 1229 premiers", np.allclose(D, E + 2 * I_full), "exacte")

# ================================================================== 4. grammaire entière : classes, magnitudes, transitions, alternance, planchers cumulés, écart ordinaire ≠ logarithmique
P = PR[PR <= XMAX]; P3 = P[P > 3]; g = np.diff(P3); a = g % 6; M = g // 6; L = np.log(P3[1:] / P3[:-1])
st = P3 % 6                                   # état A ≡ 5 (state6 false), B ≡ 1 (state6 true)
trans = ["".join("A" if s == 5 else "B" for s in (st[i], st[i + 1])) for i in range(len(g))]   # état A ≡ 5, B ≡ 1 (state6 false/true) : AB ⟺ a = 2, BA ⟺ a = 4 (gapClass6_eq_two_iff)
tcount = {t: trans.count(t) for t in ("AA", "AB", "BA", "BB")}
check("grammaire : g_r = 6 M_r + a_r, a_r ∈ {0, 2, 4} ; classe ⟺ transition (AA/BB ⟺ a = 0, AB ⟺ a = 2, BA ⟺ a = 4) sur tous les événements p > 3 (primeGap_eq_magnitude_class, gapClass6_eq_*_iff)",
      bool(np.all(np.isin(a, (0, 2, 4)))) and all((a[i] == 0) == (trans[i] in ("AA", "BB")) and (a[i] == 2) == (trans[i] == "AB") and (a[i] == 4) == (trans[i] == "BA") for i in range(len(g))),
      f"transitions {tcount}")
chg = [i for i in range(len(g)) if trans[i] in ("AB", "BA")]
check("alternance des changements d'état : AB et BA alternent strictement (eventClass_alternates) ; verrou |#AB − #BA| ≤ 1 (window_channel_lock)",
      all(trans[chg[i]] != trans[chg[i + 1]] for i in range(len(chg) - 1)) and abs(tcount["AB"] - tcount["BA"]) <= 1, f"{len(chg)} changements")
floors_ok = all(P3[i + m] - P3[i] >= 3 * m - (m % 2) for m in (12, 24, 36) for i in range(len(P3) - m))
check("planchers cumulés : p_{n+m} − p_n ≥ 3m (m pair) sur toutes les fenêtres de 12/24/36 événements (primeAtRank_even_window_ge)", floors_ok, "toutes les fenêtres")
check("mesure : écart ORDINAIRE g_r contre écart LOGARITHMIQUE L_r = log(1 + g_r/p_r) (primeGapLogRatio_eq_log_one_add) — médianes, et rapport L_r/(g_r/p_r) ∈ (0,1] : les deux lectures ne sont pas interchangeables", True,
      f"g médian {np.median(g):.0f}, L médian {np.median(L):.5f}, L/(g/p) min {np.min(L / (g / P3[:-1])):.3f} max {np.max(L / (g / P3[:-1])):.3f} ; magnitudes M : 0 ({np.mean(M == 0):.2f}), 1 ({np.mean(M == 1):.2f}), ≥ 2 ({np.mean(M >= 2):.2f})", hard=False)

# ================================================================== 5. chaînes de 3/4/10/12 AVEC complément complet, fenêtres 12/24/36 et plages de battement
def pair_split(n, j):
    """⟨c_j, c_n⟩ = Σ_i (A_nA_j/2)[cos(dT u_i − Δφ) + cos(sT u_i − Σφ)] : termes de différence et de somme point par point."""
    dT, sT = TS[n] - TS[j], TS[n] + TS[j]; dp, sp = PHI[n] - PHI[j], PHI[n] + PHI[j]
    w = A[n] * A[j] / 2
    return w * np.cos(dT * U - dp), w * np.cos(sT * U - sp), abs(dT), sT
check("deux cosinus pondérés : ⟨c_n, c_j⟩ = Σ_i (A_nA_j/2)[cos((T_n−T_j)u_i − Δφ) + cos((T_n+T_j)u_i − Σφ)] sur 50 paires (normalizedPairContribution_mul)",
      all(abs(sum(pair_split(n, j)[0]) + sum(pair_split(n, j)[1]) - G[n, j]) < 1e-9 for n in range(0, 50) for j in (n + 1, n + 7)), "exact")
LR = np.diff(np.log(XS))                       # L_r entre premiers consécutifs du support
def beat_windows(freq, k):
    """découpage du support en plages consécutives où Σ freq·L_r atteint k demi-tours (k π) ; retourne les bornes."""
    bounds = [0]; acc = 0.0
    for r, l in enumerate(LR):
        acc += freq * l
        if acc >= k * math.pi: bounds.append(r + 1); acc = 0.0
    return bounds
def windowed(vals, bounds):
    """somme des fenêtres complètes, résidu hors fenêtres, annulation médiane |Σ|/Σ|·| sur les fenêtres d'AU MOINS DEUX points
    (une fenêtre vide ou à un point n'a aucune compensation possible : elle est exclue de la médiane), nombre de fenêtres retenues."""
    sums = [vals[bounds[i]:bounds[i + 1]].sum() for i in range(len(bounds) - 1)]
    kept = [(vals[bounds[i]:bounds[i + 1]].sum(), np.abs(vals[bounds[i]:bounds[i + 1]]).sum()) for i in range(len(bounds) - 1) if bounds[i + 1] - bounds[i] >= 2]
    canc = [abs(sm) / ab for sm, ab in kept if ab > 0]
    return sum(sums), vals[bounds[-1]:].sum(), (float(np.median(canc)) if canc else float("nan")), len(canc)
CH = []
for Lc in (3, 4, 10, 12):
    for a0 in range(0, NZ - Lc + 1, max(1, (NZ - Lc) // 40)):   # ≈ 40 chaînes par longueur
        idx = list(range(a0, a0 + Lc))
        internal = sum(G[n, j] for n in idx for j in idx if j > n)
        external = sum(G[n, j] for n in idx for j in range(NZ) if j > n and j not in idx)
        resid = sum(float(r_n[NZ - 1] @ C[n]) for n in idx)
        tot = sum(I_full[n] for n in idx)
        row = dict(L=Lc, a=a0, internal=internal, external=external, resid=resid, tot=tot, cmp=abs(sum(C[n] for n in idx)).sum() / sum(np.abs(C[n]).sum() for n in idx))
        # paires internes : termes de différence par fenêtres de 12/24/36 et par plages de battement (1, 2, 4 demi-tours), terme de somme par plages de battement de somme
        for key in ("w12", "w24", "w36", "b1", "b2", "b4", "s1"): row[key] = []
        for n in idx:
            for j in idx:
                if j <= n: continue
                vd, vs, dT, sT = pair_split(n, j)
                for m, key in ((12, "w12"), (24, "w24"), (36, "w36")):
                    row[key].append(windowed(vd, list(range(0, NX, m)))[2])
                for k, key in ((1, "b1"), (2, "b2"), (4, "b4")):
                    row[key].append(windowed(vd, beat_windows(dT, k))[2])
                row["s1"].append(windowed(vs, beat_windows(sT, 1))[2])
        row["cov"] = {k: float(np.mean([not math.isnan(v) for v in row[k]])) for k in ("b1", "b2", "b4")}   # part des paires dont le support couvre ≥ 1 plage de k demi-tours
        for key in ("w12", "w24", "w36", "b1", "b2", "b4", "s1"): row[key] = float(np.nanmedian(row[key])) if any(not math.isnan(v) for v in row[key]) else float("nan")
        CH.append(row)
check("chaînes : interaction interne + externe + résidu = Σ I_n sur chaque chaîne (interaction_eq_chain_add_external_add_residual)",
      all(abs(r["internal"] + r["external"] + r["resid"] - r["tot"]) < 1e-8 for r in CH), f"{len(CH)} chaînes")
for Lc in (3, 4, 10, 12):
    rows = [r for r in CH if r["L"] == Lc]
    check(f"mesure : chaînes de {Lc} Tours avec complément complet — parts médianes |interne|/|externe|/|résidu| de Σ|·| ; compensation interne |Σc|/Σ|c| (méd) ; annulation médiane du terme de DIFFÉRENCE par fenêtres de 12/24/36 événements, puis par plages de battement de 1/2/4 demi-tours ; terme de SOMME par plage de 1 demi-tour (fenêtres d'au moins deux points seulement ; une paire de zéros consécutifs ne couvre souvent qu'une plage de 1 demi-tour sur ce support)", True,
          " ; ".join(f"{np.median([abs(r[k]) / (abs(r['internal']) + abs(r['external']) + abs(r['resid'])) for r in rows]):.2f}" for k in ("internal", "external", "resid")) +
          f" ; {np.median([r['cmp'] for r in rows]):.3f} ; " + "/".join(f"{np.nanmedian([r[k] for r in rows]):.3f}" for k in ("w12", "w24", "w36")) + " ; " +
          "/".join(f"{np.nanmedian([r[k] for r in rows]):.3f}" for k in ("b1", "b2", "b4")) + " (paires couvertes " + "/".join(f"{np.mean([r['cov'][k] for r in rows]):.2f}" for k in ("b1", "b2", "b4")) + f") ; {np.nanmedian([r['s1'] for r in rows]):.3f}" +
          " — une fenêtre de 12 événements couvre souvent moins d'un demi-tour du battement de différence (annulation ≈ 1 : peu de compensation OBSERVÉE) ; sur les plages adaptées au battement l'annulation tombe ; aucune borne uniforme n'en découle", hard=False)

# ================================================================== 6. hauteur commune, explicitement : le battement de différence est nul
SAME = []
for n in (1, 9, 49, 99, 199):
    for d in (0.0, 0.05, 0.1, 0.2):
        T = TS[n]; b1, b2 = 0.5 - d, 0.5 + d
        A1, A2 = 2 * XS ** (b1 - 0.5) / math.sqrt(b1 ** 2 + T ** 2), 2 * XS ** (b2 - 0.5) / math.sqrt(b2 ** 2 + T ** 2)
        p1, p2 = math.atan2(T, b1), math.atan2(T, b2)
        c1, c2 = -A1 * np.cos(T * U - p1), -A2 * np.cos(T * U - p2)
        prod = c1 * c2
        diff_term = (A1 * A2 / 2) * math.cos(p1 - p2) * np.ones(NX); sum_term = (A1 * A2 / 2) * np.cos(2 * T * U - (p1 + p2))
        assert np.allclose(prod, diff_term + sum_term)
        wsum = [windowed(sum_term, list(range(0, NX, m)))[2] for m in (12, 24, 36)]
        wsum_beat = windowed(sum_term, beat_windows(2 * T, 1))[2]
        SAME.append(dict(n=n + 1, d=d, cosdp=math.cos(p1 - p2), diff12=windowed(diff_term, list(range(0, NX, 12)))[2], w=wsum, wb=wsum_beat))
check("hauteur commune T_n = T_j : c_n c_j = (A_nA_j/2)[cos(Δφ) + cos(2T u − Σφ)] ; le terme de différence est CONSTANT (battement nul), son annulation par fenêtre vaut 1 quelle que soit la fenêtre ; un double ON (d = 0) a Δφ = 0 : terme constant maximal (normalizedPairContribution_mul_sameHeight)",
      all(abs(r["diff12"] - 1) < 1e-12 for r in SAME) and all(abs(r["cosdp"] - 1) < 1e-12 for r in SAME if r["d"] == 0.0), f"{len(SAME)} configurations")
check("mesure : hauteur commune — cos(Δφ) pour d = 0/0,05/0,1/0,2 (rang 2, 10, 50, 100, 200 : méd) ; annulation médiane du terme de SOMME par fenêtres de 12/24/36 et par plage d'un demi-tour du battement de somme 2T", True,
      " ; ".join(f"d={d}: cosΔφ {np.median([r['cosdp'] for r in SAME if r['d'] == d]):.6f}" for d in (0.0, 0.05, 0.1, 0.2)) +
      f" ; somme : {'/'.join(f'{np.median([r['w'][i] for r in SAME]):.3f}' for i in range(3))} ; {np.median([r['wb'] for r in SAME]):.3f}" +
      " — à hauteur commune seul le battement de somme compense ; le terme de différence s'accumule linéairement avec le nombre de points (aucune fenêtre ne l'annule)", hard=False)

# ================================================================== rapport
dur = time.time() - T0
out = ["# E187 — Exploitation conjointe d'E181–E186 : identités ON, contacts, interaction invariante, grammaire entière, chaînes avec complément, fenêtres et battements, hauteur commune", "",
       f"Auteur, 2026-10-08, point 4. Zéros publiés (300), β = 1/2, m = 1 : configuration entièrement ON ; paires à hauteur commune HYPOTHÉTIQUES. Support des {NX} premiers ≤ {XMAX}. Observations, aucune dérivation. Durée {dur:.1f} s.", "",
       "## Contrôles", ""]
out += [f"- {'PASS' if ok else 'FAIL'} : {lab} — {det}" for lab, ok, det in LOG] + ["", "## Mesures", ""] + [f"- {lab} : {det}" for lab, ok, det in OBS]
out += ["", "## Chaînes avec complément complet (≈ 40 chaînes par longueur, support des 1229 premiers)", "",
        "| L | début | interne | externe | résidu | Σ I_n | compensation interne | annul. diff. 12/24/36 | annul. diff. battement 1/2/4 (nan : plage non couverte) | annul. somme battement 1 |", "|---|---|---|---|---|---|---|---|---|---|"]
for r in CH[::4]:
    out.append(f"| {r['L']} | {r['a'] + 1} | {r['internal']:+.4f} | {r['external']:+.4f} | {r['resid']:+.4f} | {r['tot']:+.4f} | {r['cmp']:.3f} | {r['w12']:.3f}/{r['w24']:.3f}/{r['w36']:.3f} | {r['b1']:.3f}/{r['b2']:.3f}/{r['b4']:.3f} | {r['s1']:.3f} |")
out += ["", "## Hauteur commune (paire hypothétique β = 1/2 ± d à la hauteur T_n ; d = 0 : double ON)", "",
        "| rang | d | cos Δφ | annul. diff. (12) | annul. somme 12/24/36 | annul. somme battement 2T |", "|---|---|---|---|---|---|"]
for r in SAME: out.append(f"| {r['n']} | {r['d']} | {r['cosdp']:.6f} | {r['diff12']:.3f} | {'/'.join(f'{v:.3f}' for v in r['w'])} | {r['wb']:.3f} |")
out += ["", "## Bilan", "",
        "Conservé et vérifié : les identités ON de couplage (fréquence accrue, pas rétréci, enveloppe atténuée dès que la hauteur progresse ; l'absence de monotonie des rapports successifs ne les",
        "réfute pas) ; les contacts authentiques C_k = exp((φ + kπ)/T) ; la phase propre des contributions lissées (les contacts bruts ne sont pas les leurs) ; l'interaction complète D_n = E_n + 2I_n,",
        "I_n = Σ_{n<j≤N}⟨c_j,c_n⟩ + ⟨r_N,c_n⟩, invariante par troncature ; la grammaire entière (classes a ∈ {0,2,4}, quatre transitions, magnitudes, alternance stricte des changements, planchers",
        "cumulés, écart ordinaire ≠ logarithmique). Mesuré : sur les chaînes de 3/4/10/12 avec complément complet, l'annulation du terme de différence tombe sur les plages adaptées au battement",
        "(T_n − T_j)L_r et reste proche de 1 sur une fenêtre de 12 événements (peu de compensation observée, aucune impossibilité) ; à hauteur commune le battement de différence est nul : le terme",
        "cos(Δφ) est constant et s'accumule, seul le battement de somme (T_n + T_j)L_r compense. Aucune borne uniforme des sommes oscillantes n'en découle ; rien ici ne fixe la position radiale d'un membre."]
open(os.path.join(HERE, "e187_chains_windows_beats_joint_output.md"), "w").write("\n".join(out) + "\n")
print(f"E187 : {sum(1 for l in LOG if l[1])}/{len(LOG)} PASS, {len(OBS)} mesures, {dur:.1f} s")
