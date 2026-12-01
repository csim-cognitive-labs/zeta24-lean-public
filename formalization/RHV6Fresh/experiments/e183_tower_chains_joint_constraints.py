#!/usr/bin/env python3
"""E183 — Chaînes de 3, 4, 10 et 12 Tours : hauteur, contacts, couplage, reconstruction collective, grammaire mod 6.

Directive de l'auteur (2026-10-08) : étudier conjointement les chaînes de trois et quatre Tours, puis de dix et douze, sur les
300 zéros publiés (Odlyzko, data/odlyzko_zeros1_first300.txt), TOUTES les fenêtres consécutives admissibles (aucune sélection),
avec les conventions arithmétiques du build (canal brut normalisé, psi au milieu des sauts, support fixé, multiplicité 1).
Cinq mesures réunies par chaîne : (1) progression cumulée des hauteurs contre l'échelle moyenne s(T) = 2π/log(T/2π) et progression
normalisée Σ (T_{j+1} − T_j)/s(T_j) ; (2) contacts authentiques log C_{j,k} = (φ_j + kπ)/T_j, W_j = π/T_j, sur une même plage
logarithmique, changement d'intervalle ≠ translation de phase, recouvrements et persistance ; (3) couplage amplitude–résolution
A_j = 2/√(1/4 + T_j²) = 2W_j/√(π² + W_j²/4), fréquence, rétrécissement, atténuation, et leur VARIATION entre passages ; (4) reconstruction
collective : E_j, I_j, D_j, I_j = Σ_{j<ℓ≤N}⟨c_ℓ, c_j⟩ + ⟨r_N, c_j⟩ découpée en interne à la chaîne / externe / résidu ; (5) grammaire
mod 6 sur des fenêtres de 12, 24, 36 événements premiers, quatre canaux, alternance, planchers, effets sur (T_j ∓ T_ℓ) L_r.

CORRECTIONS de l'auteur appliquées : la troncature ne change pas l'interaction complète (identité vérifiée) ; un rapport proche de 1
entre somme signée et somme des valeurs absolues indique PEU de compensation ; une valeur arrondie à 1 ne démontre aucune impossibilité
de borne ; la fréquence de différence seule ne contrôle pas le produit (les deux arguments sont mesurés) ; les mesures entièrement ON
ne prouvent pas la captivité de tous les vrais membres. Aucun minimum observé n'est un théorème ; une progression cumulée positive
n'exclut pas un pas nul : chaque pas est vérifié explicitement.

PORTÉE : observations sur une configuration ENTIÈREMENT ON ; la prémisse réduite y est vide sous l'ancre ON. Aucun théorème, aucune
prémisse modifiés par ce script. Rien ici ne démontre RH ni la captivité universelle.
"""
import os, math, time, csv, platform
import numpy as np

T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.join(HERE, "data")
TS = np.array([float(l) for l in open(os.path.join(DATA, "odlyzko_zeros1_first300.txt")) if l.strip()]); assert len(TS) == 300
NZ = 300; BETA, MULT = 0.5, 1
RHO = BETA + 1j * TS; PHI = np.arctan(TS / BETA)          # φ_j = arctan(T_j/β_j)
W = math.pi / TS; F = TS / math.pi; A = 2 / np.sqrt(BETA ** 2 + TS ** 2)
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
PR = sieve(10200); PRL = PR.tolist(); NPRX = sum(1 for p in PRL if p <= XMAX)
PP = []
for p in PRL:
    if p > XMAX: break
    q = p
    while q <= XMAX: PP.append((q, math.log(p))); q *= p
PPq = np.array([a for a, _ in PP], int); PPl = np.array([b for _, b in PP])
LAMV = np.bincount(PPq, weights=PPl, minlength=XMAX + 2); CUMPSI = np.cumsum(LAMV)
LOG2PI = math.log(2 * math.pi)
def background(x): return x - LOG2PI - 0.5 * math.log(1 - float(x) ** -2.0)
def R_vec(xs): return np.array([(CUMPSI[int(x)] - LAMV[int(x)] / 2 - background(x)) / math.sqrt(x) for x in xs])
def contribs(xs, K):
    xs = xs.astype(float)
    return -MULT * A[:K, None] * np.cos(np.outer(TS[:K], np.log(xs)) - PHI[:K, None])
def gains(xs, K):
    xs = np.asarray(xs); R = R_vec(xs); C = contribs(xs, K); cum = np.cumsum(C, axis=0)
    r_prev = np.vstack([R, R - cum[:-1]]); r_n = R - cum
    return dict(xs=xs, R=R, C=C, E=(C ** 2).sum(1), I=(r_n * C).sum(1), D=(r_prev ** 2).sum(1) - (r_n ** 2).sum(1), r=r_n, r_prev=r_prev, G=C @ C.T)
check("c_j(x) = −m_j A_j(x) cos(T_j log x − φ_j) coïncide avec −2 m Re(x^ρ/ρ)/√x (300 × 300 premiers)",
      np.max(np.abs(contribs(PR[:300], 300) + 2 * (np.exp(np.outer(RHO, np.log(PR[:300].astype(float)))) / RHO[:, None]).real / np.sqrt(PR[:300].astype(float))[None, :])) < 1e-12, "écart < 1e-12")
check("φ_j = arctan(T_j/β_j) = arg ρ_j (β = 1/2)", np.max(np.abs(PHI - np.angle(RHO))) < 1e-14, "300 membres")
check("A_j = 2/√(1/4 + T_j²) = 2W_j/√(π² + W_j²/4) (identité ON)", np.max(np.abs(A - 2 * W / np.sqrt(math.pi ** 2 + W ** 2 / 4))) < 1e-15, "300 membres")

LENS = [3, 4, 10, 12]
def chains(L): return [(a, a + L - 1) for a in range(1, NZ - L + 2)]        # rangs 1-based, [a, b] inclus, b − a + 1 = L membres
def s_scale(T): return 2 * math.pi / math.log(T / (2 * math.pi))

# ------------------------------------------------------------------ 1. progression des hauteurs
DT = np.diff(TS); S = np.array([s_scale(t) for t in TS])
check("chaque pas T_{j+1} − T_j > 0 sur les 299 passages (vérification explicite, aucun pas nul)", np.all(DT > 0), f"min ΔT = {DT.min():.6f} (passage {int(DT.argmin()) + 1} → {int(DT.argmin()) + 2}), max {DT.max():.4f}")
check("s(T) = 2π/log(T/2π) : décroissante sur les 300 hauteurs, s(T_1) = %.4f, s(T_300) = %.4f" % (S[0], S[-1]), np.all(np.diff(S) < 0), "échelle moyenne, pas une séparation minimale")
STEP_NORM = DT / S[:-1]
HEIGHT = {}
for L in LENS:
    rows = []
    for a, b in chains(L):
        i = slice(a - 1, b - 1)
        rows.append(dict(a=a, b=b, cum=float(TS[b - 1] - TS[a - 1]), norm=float(STEP_NORM[i].sum()), minstep=float(DT[i].min()), minnorm=float(STEP_NORM[i].min()), allpos=bool(np.all(DT[i] > 0))))
    HEIGHT[L] = rows
    check(f"chaînes de {L} : toutes les {len(rows)} fenêtres consécutives ; chaque pas > 0 dans chaque chaîne", all(r["allpos"] for r in rows), "aucun pas nul")
    nm = np.array([r["norm"] for r in rows]); mi = int(nm.argmin()); ma = int(nm.argmax())
    check(f"mesure : progression normalisée cumulée Σ ΔT_j/s(T_j) sur {L - 1} passages — min {nm.min():.3f} (chaîne {rows[mi]['a']}–{rows[mi]['b']}), médiane {np.median(nm):.3f}, max {nm.max():.3f} (chaîne {rows[ma]['a']}–{rows[ma]['b']}) ; attendu ≈ {L - 1} si ΔT ≈ s", True,
          f"minimum OBSERVÉ sur une grille finie, aucun théorème ; min du pas normalisé dans la chaîne la plus serrée {rows[mi]['minnorm']:.3f}", hard=False)
frac_below = float(np.mean(STEP_NORM < 1))
check("mesure : fraction des 299 pas avec ΔT < s(T) (le pas est sous l'échelle moyenne)", True, f"{frac_below:.3f} ; min ΔT/s = {STEP_NORM.min():.3f}, max {STEP_NORM.max():.3f} ; une échelle moyenne n'est pas une séparation individuelle", hard=False)
# stabilité du minimum normalisé selon la position (premier/dernier tiers des hauteurs)
STAB = {}
for L in LENS:
    nm = np.array([r["norm"] for r in HEIGHT[L]]); n3 = len(nm) // 3
    STAB[L] = (float(nm[:n3].min()), float(nm[n3:2 * n3].min()), float(nm[2 * n3:].min()))

# ------------------------------------------------------------------ 2. contacts authentiques sur une même plage logarithmique
U0, U1 = math.log(2), math.log(XMAX)
def contacts(j):  # indices authentiques k, log C_{j,k} ∈ [U0, U1]
    k0 = math.ceil((U0 * TS[j] - PHI[j]) / math.pi); k1 = math.floor((U1 * TS[j] - PHI[j]) / math.pi)
    ks = np.arange(k0, k1 + 1); return ks, (PHI[j] + ks * math.pi) / TS[j]
CONT = [contacts(j) for j in range(NZ)]
NC = np.array([len(c[0]) for c in CONT]); EXPECT = (U1 - U0) / W
check("nombre de contacts sur [log 2, log 10⁴] : |n_j − (U1 − U0)/W_j| ≤ 1 pour les 300 Tours", np.all(np.abs(NC - EXPECT) <= 1), f"n_1 = {NC[0]}, n_300 = {NC[-1]} ; indices authentiques k conservés")
check("log C_{j,k+1} − log C_{j,k} = W_j = π/T_j (changement d'intervalle lu entre Tours, pas dans une Tour)", all(np.max(np.abs(np.diff(c[1]) - W[j])) < 1e-12 for j, c in enumerate(CONT) if len(c[1]) > 1), "300 Tours")
PHASE_OFFSET = PHI / TS                     # position du contact d'indice 0 : translation de phase
CONTACT_ROWS = {}
for L in LENS:
    rows = []
    for a, b in chains(L):
        js = list(range(a - 1, b - 1))     # passages j → j+1 dans la chaîne
        dW = [float(W[j] - W[j + 1]) for j in js]; dPh = [float(PHASE_OFFSET[j + 1] - PHASE_OFFSET[j]) for j in js]
        # recouvrement : fraction des cellules de j (sur la plage) contenant ≥ 1 contact de j+1 ; nombre de contacts de j+1 par cellule ∈ {m, m+1}
        cov = []; mult_ok = True; pers = []
        for j in js:
            uj = CONT[j][1]; un = CONT[j + 1][1]
            if len(uj) < 2: continue
            cnt = np.histogram(un, bins=uj)[0]
            cov.append(float(np.mean(cnt >= 1))); mlo = math.floor(TS[j + 1] / TS[j]); mult_ok &= bool(np.all((cnt >= mlo) & (cnt <= mlo + 1)))
            h = len(cnt) // 2; pers.append((float(np.mean(cnt[:h] >= 1)), float(np.mean(cnt[h:] >= 1))))
        rows.append(dict(a=a, b=b, cumW=float(W[a - 1] - W[b - 1]), sum_dW=float(sum(dW)), cumPh=float(sum(dPh)), cov_min=min(cov), cov_med=float(np.median(cov)), mult_ok=mult_ok,
                         pers=(min(p[0] for p in pers), min(p[1] for p in pers)), nc_a=int(NC[a - 1]), nc_b=int(NC[b - 1])))
    CONTACT_ROWS[L] = rows
    check(f"chaînes de {L} : Σ (W_j − W_{{j+1}}) = W_a − W_b (télescopage du rétrécissement) sur {len(rows)} chaînes", all(abs(r["cumW"] - r["sum_dW"]) < 1e-14 for r in rows), "identité")
    check(f"chaînes de {L} : contacts de j+1 par cellule de j ∈ {{⌊T_{{j+1}}/T_j⌋, ⌊T_{{j+1}}/T_j⌋ + 1}} (recouvrement par le seul rapport des hauteurs)", all(r["mult_ok"] for r in rows), "toutes les cellules de la plage")
    cm = min(r["cov_min"] for r in rows); cmed = float(np.median([r["cov_med"] for r in rows]))
    check(f"mesure : chaînes de {L} — fraction des cellules de j recouvertes par ≥ 1 contact de j+1 : min {cm:.3f}, médiane {cmed:.3f} ; persistance (première / seconde moitié de la plage) min {min(r['pers'][0] for r in rows):.3f} / {min(r['pers'][1] for r in rows):.3f}", True,
          "recouvrement intégral dès que T_{j+1} ≥ T_j (⌊T_{j+1}/T_j⌋ ≥ 1) ; lecture de hauteur, identique pour toute position radiale ; le recouvrement des cellules n'est PAS la captivité : il ne dit rien de l'enfermement de l'amplitude ni de la conservation du régime", hard=False)
check("translation de phase ≠ changement d'intervalle : écart des positions d'indice 0 (φ_{j+1}/T_{j+1} − φ_j/T_j) et W_j − W_{j+1} sont deux lectures distinctes", True,
      f"sur 299 passages, W décroît 299/299 ; la translation de phase est négative {int(np.sum(np.diff(PHASE_OFFSET) < 0))}/299 fois (φ/T décroît car φ → π/2 et T croît)", hard=False)

# ------------------------------------------------------------------ 3. couplage amplitude–résolution et variation entre passages
rW = W[1:] / W[:-1]; rF = F[1:] / F[:-1]; rA = A[1:] / A[:-1]
check("rapports successifs : W_{j+1}/W_j = T_j/T_{j+1}, f_{j+1}/f_j = T_{j+1}/T_j, A_{j+1}/A_j = √((1/4+T_j²)/(1/4+T_{j+1}²)) (299 passages)",
      np.max(np.abs(rW - TS[:-1] / TS[1:])) < 1e-15 and np.max(np.abs(rF - TS[1:] / TS[:-1])) < 1e-15 and np.max(np.abs(rA - np.sqrt((0.25 + TS[:-1] ** 2) / (0.25 + TS[1:] ** 2)))) < 1e-15, "identités onLine_coupling_ratios")
check("T_j/T_{j+1} < A_{j+1}/A_j < 1 (onLine_amplitude_ratio_between) sur 299 passages", np.all(rW < rA) and np.all(rA < 1), f"min A-ratio {rA.min():.4f}, min W-ratio {rW.min():.4f}")
COUP = {}
for L in LENS:
    rows = []
    for a, b in chains(L):
        i = slice(a - 1, b - 1)
        rr = rF[i]; acc = np.diff(rr)   # variation du rapport de fréquence entre passages successifs
        rows.append(dict(a=a, b=b, prodF=float(np.prod(rr)), endF=float(F[b - 1] / F[a - 1]), prodA=float(np.prod(rA[i])), endA=float(A[b - 1] / A[a - 1]),
                         n_acc=int(np.sum(acc > 0)), n_dec=int(np.sum(acc < 0)), mono_up=bool(np.all(acc > 0)), mono_down=bool(np.all(acc < 0))))
    COUP[L] = rows
    check(f"chaînes de {L} : Π rapports = rapport des bouts (fréquence et enveloppe)", all(abs(r["prodF"] - r["endF"]) < 1e-12 and abs(r["prodA"] - r["endA"]) < 1e-12 for r in rows), "télescopage multiplicatif")
    nu = sum(r["mono_up"] for r in rows); nd = sum(r["mono_down"] for r in rows)
    check(f"mesure : chaînes de {L} — variation du rapport de fréquence f_{{j+1}}/f_j entre passages : rapport croissant à chaque passage (« accélération ») dans {nu}/{len(rows)} chaînes, décroissant dans {nd}/{len(rows)}, mixte dans {len(rows) - nu - nd}", True,
          "augmentation de fréquence acquise (rapport > 1 partout) ; aucune accélération comme loi", hard=False)

# ------------------------------------------------------------------ 4. reconstruction collective : interne / externe / résidu sur chaîne
SUPPORTS = {16: PR[:16], 100: PR[:100], 300: PR[:300]}
GS = {ns: gains(xs, NZ) for ns, xs in SUPPORTS.items()}
for ns, g in GS.items():
    check(f"support {ns} premiers : D_j = E_j + 2 I_j (300 membres)", np.max(np.abs(g["D"] - g["E"] - 2 * g["I"])) < 1e-10, "identité")
    # télescopage sur chaînes : Σ_{a≤j≤b} D_j = ‖r_{a−1}‖² − ‖r_b‖²
    ok = True
    for L in LENS:
        for a, b in chains(L):
            lhs = g["D"][a - 1:b].sum(); rhs = (g["r_prev"][a - 1] ** 2).sum() - (g["r"][b - 1] ** 2).sum()
            ok &= abs(lhs - rhs) < 1e-9
    check(f"support {ns} : Σ_{{a≤j≤b}} D_j = ‖r_{{a−1}}‖² − ‖r_b‖² sur toutes les chaînes (chain_gain_telescope)", ok, "identité de télescopage")
    # masquage : E_j − D_1 ≤ 2‖r_j‖‖c_j‖ dès que D_j ≤ D_1 (masked_gain_requires_residual)
    rn = np.sqrt((g["r"] ** 2).sum(1)); cn = np.sqrt(g["E"])
    mask = g["D"] <= g["D"][0]
    check(f"support {ns} : E_j − D_1 ≤ 2‖r_j‖‖c_j‖ à tout rang où D_j ≤ D_1 (masked_gain_requires_residual ; {int(mask.sum())}/300 rangs)", np.all((g["E"] - g["D"][0])[mask] <= 2 * (rn * cn)[mask] + 1e-12), "inégalité démontrée, vérifiée")
G300 = GS[300]; Gm = G300["G"]; Cm = G300["C"]; Rv = G300["R"]
rN = G300["r"][NZ - 1]                                   # r_300
INT = {}
for L in LENS:
    rows = []
    for a, b in chains(L):
        for j in range(a, b + 1):
            internal = float(Gm[j - 1, j:b].sum()); external = float(Gm[j - 1, b:NZ].sum()); resid = float(rN @ Cm[j - 1])
            # troncature à N = b : queue finie = interne, résidu' = externe + résidu
            rb = Rv - Cm[:b].sum(0); resid_b = float(rb @ Cm[j - 1])
            rows.append(dict(a=a, b=b, j=j, I=float(G300["I"][j - 1]), internal=internal, external=external, resid=resid, resid_b=resid_b,
                             X=float((G300["E"][j - 1] - G300["E"][0]) - 2 * (G300["I"][0] - G300["I"][j - 1]))))
    INT[L] = rows
    check(f"chaînes de {L} : I_j = Σ_{{j<ℓ≤b}}⟨c_ℓ,c_j⟩ + Σ_{{b<ℓ≤300}}⟨c_ℓ,c_j⟩ + ⟨r_300,c_j⟩ (interne + externe + résidu, support 300)", all(abs(r["I"] - r["internal"] - r["external"] - r["resid"]) < 1e-9 for r in rows), "interaction_eq_chain_add_external_add_residual")
    check(f"chaînes de {L} : troncature N = b contre N = 300 : même I_j, résidu' = externe + résidu (invariance de la troncature)", all(abs(r["resid_b"] - r["external"] - r["resid"]) < 1e-9 for r in rows), "interaction_tail_decomposition_truncation_invariant")
    ri = np.array([abs(r["internal"]) for r in rows]); re_ = np.array([abs(r["external"]) for r in rows]); rr = np.array([abs(r["resid"]) for r in rows]); tot = ri + re_ + rr + 1e-300
    check(f"mesure : chaînes de {L} — parts médianes |interne| / |externe| / |résidu| dans |interne| + |externe| + |résidu| : {np.median(ri / tot):.2f} / {np.median(re_ / tot):.2f} / {np.median(rr / tot):.2f}", True,
          "l'interaction d'un membre de la chaîne est portée surtout par les membres extérieurs à la chaîne et par le résidu ; une chaîne courte n'isole pas son interaction", hard=False)
X_all = (G300["E"] - G300["E"][0]) - 2 * (G300["I"][0] - G300["I"])
check("quantité cible X_j = (E_j − E_1) − 2(I_1 − I_j) = D_j − D_1 (gain_excess_iff) sur 300 rangs, support 300", np.max(np.abs(X_all - (G300["D"] - G300["D"][0]))) < 1e-10, "identité")
check(f"observation : X_j ≤ 0 à tous les rangs 2..300 (support 300 premiers) — aucun rang hors du champ dans les données ON, l'antécédent ¬InsideField est faux partout : ceci ne teste pas l'obligation d'excès", np.all(X_all[1:] <= 0),
      f"max X_j (j ≥ 2) = {X_all[1:].max():.5f} au rang {2 + int(X_all[1:].argmax())} ; min = {X_all[1:].min():.5f}", hard=False)
MINMARG = {ns: (float(-(GS[ns]["D"][1:] - GS[ns]["D"][0]).max()), 2 + int((GS[ns]["D"][1:] - GS[ns]["D"][0]).argmax()), int(np.sum(GS[ns]["D"][1:] > GS[ns]["D"][0]))) for ns in SUPPORTS}
# correction de l'auteur (2026-10-08) : la marge minimale est −max_j (D_j − D_1), au rang argmax ; l'ancienne version affichait −min (la plus GRANDE marge) avec le rang de la plus petite
for ns in SUPPORTS:
    d = GS[ns]["D"][1:] - GS[ns]["D"][0]
    check(f"support {ns} : marge minimale D_1 − D_j = −max_j (D_j − D_1) = D_1 − D_j au rang affiché (cohérence valeur / rang)", abs(MINMARG[ns][0] - (GS[ns]["D"][0] - GS[ns]["D"][MINMARG[ns][1] - 1])) < 1e-12 and MINMARG[ns][0] <= -d.min() + 1e-12, "valeur et rang lus sur le même membre ; marge minimale ≤ marge maximale")
check("mesure : marge minimale D_1 − D_j (j ≥ 2, 300 membres) par support et violations D_j > D_1 : " + " ; ".join(f"{ns} premiers : {m:.5f} (rang {r}), violations {v}" for ns, (m, r, v) in MINMARG.items()), True, "stabilité selon le support ; minima observés, pas de théorème", hard=False)
SIGN_STAB = int(np.sum(np.sign(GS[16]["D"][1:] - GS[16]["D"][0]) != np.sign(GS[300]["D"][1:] - GS[300]["D"][0])))
check("mesure : rangs (2..300) où le signe de D_j − D_1 diffère entre support 16 et support 300", True, f"{SIGN_STAB} rangs", hard=False)

# ------------------------------------------------------------------ 5. grammaire mod 6 sur fenêtres de 12, 24, 36 événements ; effets sur (T_j ∓ T_ℓ) L_r
def ev(r):
    p, q = PRL[r], PRL[r + 1]; g = q - p; Lr = math.log(q / p)
    if r < 2: return dict(r=r, p=p, q=q, g=g, L=Lr, tr="sans état", M=None, a=None)
    M, a = divmod(g, 6); st = 'A' if p % 6 == 5 else 'B'
    return dict(r=r, p=p, q=q, g=g, L=Lr, M=M, a=a, tr={2: "AB", 4: "BA", 0: st + st}[a])
EV = [ev(r) for r in range(NPRX)]
check("g = 6M + a, a ∈ {0, 2, 4} sur les événements p ≥ 5", all(e["a"] in (0, 2, 4) for e in EV[2:]), f"{NPRX - 2} événements")
changes = [e["tr"] for e in EV[2:] if e["tr"] in ("AB", "BA")]
check("alternance des changements d'état : AB et BA alternent strictement", all(changes[i] != changes[i + 1] for i in range(len(changes) - 1)), f"{len(changes)} changements")
GRAM = []
PAIRS = [(1, 2), (1, 3), (1, 4), (1, 12), (2, 3), (11, 12)]   # paires (j, ℓ) de membres (rangs) dont les arguments sont lus
for Wd in (12, 24, 36):
    a = 2; blocks = []
    while a + Wd <= NPRX:
        idx = list(range(a, a + Wd)); Ls = np.array([EV[i]["L"] for i in idx]); pa, pb = PRL[a], PRL[a + Wd]
        floor_ok = (pb - pa) >= (3 * Wd if Wd % 2 == 0 else 3 * Wd - 1)
        nAB = sum(EV[i]["tr"] == "AB" for i in idx); nBA = sum(EV[i]["tr"] == "BA" for i in idx)
        chan = {c: float(sum(EV[i]["L"] for i in idx if EV[i]["tr"] == c)) for c in ("AA", "BB", "AB", "BA")}
        row = dict(W=Wd, a=a, pa=pa, pb=pb, sumL=float(Ls.sum()), floor_ok=floor_ok, nAB=nAB, nBA=nBA, chan=chan, args={})
        for (j, l) in PAIRS:
            dT, sT = TS[j - 1] - TS[l - 1], TS[j - 1] + TS[l - 1]
            # sommes des incréments des deux arguments et cellules parcourues ; annulation des deux cosinus et du produit sur la fenêtre
            u = np.log(np.array([PRL[i] for i in idx], float))
            cd = np.cos(dT * u - (PHI[j - 1] - PHI[l - 1])); cs = np.cos(sT * u - (PHI[j - 1] + PHI[l - 1])); prod = cd + cs
            row["args"][(j, l)] = dict(sum_d=float(dT * Ls.sum()), sum_s=float(sT * Ls.sum()), cells_d=float(abs(dT) * Ls.sum() / math.pi), cells_s=float(sT * Ls.sum() / math.pi),
                                        canc_d=float(abs(cd.sum()) / np.abs(cd).sum()), canc_s=float(abs(cs.sum()) / np.abs(cs).sum()), canc_p=float(abs(prod.sum()) / np.abs(prod).sum()))
        blocks.append(row); a += Wd
    GRAM.append((Wd, blocks))
    check(f"fenêtres de {Wd} événements : Σ_r (T_j − T_ℓ) L_r = (T_j − T_ℓ) log(p_fin/p_début) et idem pour la somme (relative_phase_window_sum) sur {len(blocks)} blocs × {len(PAIRS)} paires",
          all(abs(b["args"][pr]["sum_d"] - (TS[pr[0] - 1] - TS[pr[1] - 1]) * math.log(b["pb"] / b["pa"])) < 1e-9 and abs(b["args"][pr]["sum_s"] - (TS[pr[0] - 1] + TS[pr[1] - 1]) * math.log(b["pb"] / b["pa"])) < 1e-9 for b in blocks for pr in PAIRS), "identité")
    check(f"fenêtres de {Wd} : plancher p_{{a+W}} − p_a ≥ {3 * Wd if Wd % 2 == 0 else 3 * Wd - 1} (primeAtRank_even_window_ge) et verrou |#AB − #BA| ≤ 1", all(b["floor_ok"] and abs(b["nAB"] - b["nBA"]) <= 1 for b in blocks), f"{len(blocks)} blocs")
    cd = [b["args"][(1, 2)]["canc_d"] for b in blocks]; cs = [b["args"][(1, 2)]["canc_s"] for b in blocks]; cp = [b["args"][(1, 2)]["canc_p"] for b in blocks]
    cells_d = [b["args"][(1, 2)]["cells_d"] for b in blocks]
    check(f"mesure : fenêtres de {Wd}, paire (1, 2) — cellules parcourues par l'argument de différence : min {min(cells_d):.2f}, max {max(cells_d):.2f} ; |Σcos|/Σ|cos| différence médiane {np.median(cd):.3f}, somme {np.median(cs):.3f}, produit complet {np.median(cp):.3f}", True,
          "proche de 1 = PEU de compensation sur la fenêtre ; une valeur arrondie à 1 ne démontre aucune impossibilité de borne ; la fréquence de différence seule ne contrôle pas le produit (les deux arguments sont lus)", hard=False)
    share = {c: float(np.median([b["chan"][c] / b["sumL"] for b in blocks])) for c in ("AA", "BB", "AB", "BA")}
    check(f"mesure : fenêtres de {Wd} — part médiane de Σ L_r par canal (AA/BB/AB/BA) : {share['AA']:.2f}/{share['BB']:.2f}/{share['AB']:.2f}/{share['BA']:.2f}", True, "les canaux répartissent la sollicitation, ils ne la bornent pas", hard=False)
check("longueur d'une chaîne de zéros (3, 4, 10, 12 membres) ≠ longueur d'une fenêtre première (12, 24, 36 événements) : objets distincts, mesurés séparément", True, "aucune identification", hard=False)
# corrélation battement–annulation pour toutes les paires de la chaîne 1..12 sur les fenêtres de 12
pairs12 = [(j, l) for j in range(1, 13) for l in range(j + 1, 13)]
bl12 = GRAM[0][1]; beats = []; cancs = []
for (j, l) in pairs12:
    dT = TS[j - 1] - TS[l - 1]
    for b in bl12:
        u = np.log(np.array([PRL[i] for i in range(b["a"], b["a"] + 12)], float))
        cd = np.cos(dT * u - (PHI[j - 1] - PHI[l - 1])); beats.append(abs(dT) * b["sumL"] / math.pi); cancs.append(abs(cd.sum()) / np.abs(cd).sum())
beats = np.array(beats); cancs = np.array(cancs)
lo = cancs[beats < 0.5]; hi = cancs[beats > 4]
check(f"mesure : chaîne 1..12, 66 paires × {len(bl12)} fenêtres de 12 — annulation médiane de l'argument de différence quand il parcourt < 1/2 demi-tour : {np.median(lo):.3f} ({len(lo)} cas) ; > 4 demi-tours : {np.median(hi):.3f} ({len(hi)} cas)", True,
      "une médiane proche de 1 indique PEU de compensation dans ces données sur une fenêtre où l'argument de différence avance de moins d'un demi-tour ; elle ne prouve aucune impossibilité universelle, et aucun horizon minimal n'en découle ; l'obligation manquante (borne uniforme des sommes oscillantes sur des plages de fenêtres) reste non dérivée", hard=False)

# ------------------------------------------------------------------ 5b. variations obligatoires de la grammaire mod 6 : TOUTES vérifiées, et leurs impacts (auteur, 2026-10-08)
EV5 = EV[2:]                                                  # événements p ≥ 5 (états définis)
FLOOR = {"AA": 6, "BB": 6, "AB": 2, "BA": 4}
def floor_of(e): return 6 if e["a"] == 0 else e["a"]
check("mod 6 (i) : tout premier p ≥ 5 du support est ≡ 1 ou 5 (deux états A/B)", all(e["p"] % 6 in (1, 5) for e in EV5) and all(e["q"] % 6 in (1, 5) for e in EV5), f"{len(EV5)} événements, {len(EV5) + 1} premiers")
check("mod 6 (ii) : g_r ≡ 0, 2, 4 (classe a_r ∈ {0, 2, 4}) sur tous les événements", all(e["a"] in (0, 2, 4) for e in EV5), "primeGap_eq_magnitude_class, eventClass_mem")
check("mod 6 (iii) : a = 2 ⟺ A→B, a = 4 ⟺ B→A, a = 0 ⟺ état gardé (gapClass6_eq_two_iff / _four_iff / _zero_iff)",
      all(((e["a"] == 2) == (e["p"] % 6 == 5 and e["q"] % 6 == 1)) and ((e["a"] == 4) == (e["p"] % 6 == 1 and e["q"] % 6 == 5)) and ((e["a"] == 0) == (e["p"] % 6 == e["q"] % 6)) for e in EV5), "tous les événements")
check("mod 6 (iv) : les changements AB et BA alternent strictement (eventClass_alternates)", all(changes[i] != changes[i + 1] for i in range(len(changes) - 1)), f"{len(changes)} changements")
two_changes = [(EV5[i], EV5[i + 1]) for i in range(len(EV5) - 1) if EV5[i]["a"] != 0 and EV5[i + 1]["a"] != 0]
check("mod 6 (v) : deux changements consécutifs : r − p = 6(M + M' + 1) ≥ 6 (alternating_two_step_gap)", all(e2["q"] - e1["p"] == 6 * (e1["M"] + e2["M"] + 1) for e1, e2 in two_changes) and all(e2["q"] - e1["p"] >= 6 for e1, e2 in two_changes), f"{len(two_changes)} paires")
ret_ok = True
for Wd, blocks in GRAM:
    for b in blocks:
        ps = [PRL[i] for i in range(b["a"], b["a"] + Wd + 1)]
        ret_ok &= all(((ps[k] % 6 == ps[0] % 6) == ((ps[k] - ps[0]) % 6 == 0)) for k in range(1, len(ps)))
check("mod 6 (vi) : retour à l'état de départ ⟺ avance cumulée ≡ 0 mod 6, pour tout premier de toute fenêtre (state_return_iff_two_step_mod6)", ret_ok, "fenêtres 12/24/36")
check("mod 6 (vii) : plancher par classe g_r ≥ 6 (maintien), ≥ 2 (AB), ≥ 4 (BA) sur tous les événements (primeGap_ge_classFloor)", all(e["g"] >= floor_of(e) for e in EV5), "tous les événements")
ATT = {c: (sum(1 for e in EV5 if e["tr"] == c and e["g"] == FLOOR[c]), sum(1 for e in EV5 if e["tr"] == c)) for c in ("AA", "BB", "AB", "BA")}
check("mesure : événements atteignant exactement leur plancher de classe (g = plancher) : " + ", ".join(f"{c} {a}/{n}" for c, (a, n) in ATT.items()), True, "les planchers sont atteints dans chaque classe : aucun plancher plus fort par classe n'est vrai", hard=False)
check("mod 6 (viii) : plancher à deux pas g_r + g_{r+1} ≥ 6 sur tous les événements", all(EV5[i]["g"] + EV5[i + 1]["g"] >= 6 for i in range(len(EV5) - 1)), "primeAtRank_two_step_ge_six")
check("mod 6 (ix) : planchers de fenêtre p_{a+m} − p_a ≥ 3m (m pair) sur toutes les fenêtres de 12/24/36 (primeAtRank_even_window_ge)", all(b["floor_ok"] for _, blocks in GRAM for b in blocks), "toutes")
check("mod 6 (x) : verrou des canaux |#AB − #BA| ≤ 1 sur toutes les fenêtres (window_channel_lock)", all(abs(b["nAB"] - b["nBA"]) <= 1 for _, blocks in GRAM for b in blocks), "toutes")
# impacts sur les deux arguments, par événement, pour les 66 paires de la chaîne 1..12
IMP = {c: [] for c in FLOOR}; imp_ok = True; sum_ok = True
for e in EV5[:NPRX - 2]:
    fl = math.log(1 + floor_of(e) / e["p"])
    IMP[e["tr"]].append(e["L"] / fl)
    for (j, l) in pairs12:
        dT, sT = TS[j - 1] - TS[l - 1], TS[j - 1] + TS[l - 1]
        imp_ok &= abs(dT) * fl <= abs(dT * e["L"]) + 1e-12            # relative_phaseIncrement_abs_ge_classFloor
        sum_ok &= sT * fl <= sT * e["L"] + 1e-12                        # sum_phaseIncrement_ge_classFloor
check("mod 6 (xi) : variation obligatoire de l'argument de différence |ΔΘ_j − ΔΘ_ℓ| ≥ |T_j − T_ℓ| log(1 + plancher/p_r), 66 paires × tous les événements", imp_ok, "relative_phaseIncrement_abs_ge_classFloor")
check("mod 6 (xii) : variation obligatoire de l'argument de somme ΔΘ_j + ΔΘ_ℓ ≥ (T_j + T_ℓ) log(1 + plancher/p_r)", sum_ok, "sum_phaseIncrement_ge_classFloor")
check("mesure : rapport réalisé/plancher L_r / log(1 + plancher/p_r) par classe (médiane ; min = 1 atteint) : " + ", ".join(f"{c} {np.median(v):.2f} (min {min(v):.3f}, n = {len(v)})" for c, v in IMP.items()), True,
      "la grammaire fixe le plancher de chaque sollicitation, la réalisation dépasse le plancher d'un facteur variable : aucune borne supérieure lue", hard=False)
# impacts par fenêtre : cellules OBLIGATOIRES de l'argument de différence (somme des planchers par classe, et plancher 3m) contre cellules réalisées, paire (1, 2)
WIN_IMP = []
for Wd, blocks in GRAM:
    ratios = []; ratios3m = []
    for b in blocks:
        es = [EV[i] for i in range(b["a"], b["a"] + Wd)]
        fl_sum = sum(math.log(1 + floor_of(e) / e["p"]) for e in es); fl_3m = math.log(1 + 3 * Wd / b["pa"])
        dT = abs(TS[0] - TS[1]); realized = dT * b["sumL"] / math.pi
        ratios.append(realized / (dT * fl_sum / math.pi)); ratios3m.append(realized / (dT * fl_3m / math.pi))
        b["cells_floor_class"] = dT * fl_sum / math.pi; b["cells_floor_3m"] = dT * fl_3m / math.pi
    check(f"mod 6 (xiii) : fenêtres de {Wd} — cellules réalisées de l'argument de différence ≥ Σ planchers par classe ET ≥ plancher 3m (deux minorants distincts, relative_phase_window_ge)", all(r >= 1 - 1e-12 for r in ratios) and all(r >= 1 - 1e-12 for r in ratios3m), f"{len(blocks)} blocs")
    n_class_stronger = sum(1 for b in blocks if b["cells_floor_class"] > b["cells_floor_3m"])
    WIN_IMP.append((Wd, float(np.median(ratios)), float(min(ratios)), float(np.median(ratios3m)), n_class_stronger, len(blocks)))
check("mesure : réalisé / obligatoire (Σ planchers par classe) par fenêtre, paire (1, 2) : " + ", ".join(f"W = {Wd} : médiane {m:.2f}, min {mi:.2f} (contre plancher 3m : médiane {m3:.2f} ; classes plus fortes sur {ns}/{nb} blocs)" for Wd, m, mi, m3, ns, nb in WIN_IMP), True,
      "deux minorants distincts (Σ planchers par classe, plancher 3m), aucun ne domine l'autre ; les cellules obligatoires n'empêchent aucune annulation au-delà du plancher", hard=False)
CLASS_L = {c: float(np.mean([e["L"] * e["p"] for e in EV5 if e["tr"] == c])) for c in FLOOR}
check("mesure : sollicitation moyenne p·L_r ≈ écart moyen par classe : " + ", ".join(f"{c} {v:.2f}" for c, v in CLASS_L.items()), True, "AB et BA (changements) sont plus courts en moyenne que les maintiens AA/BB", hard=False)

# ------------------------------------------------------------------ données
with open(os.path.join(DATA, "e183_chains_height_contacts_coupling.csv"), "w", newline="") as f:
    w = csv.writer(f); w.writerow(["L", "a", "b", "T_a", "T_b", "cumDT", "normDT", "minstep", "minnorm", "W_a-W_b", "cum_phase_offset", "cov_min", "cov_med", "pers_half1", "pers_half2", "prodF", "prodA", "n_acc", "n_dec"])
    for L in LENS:
        for h, c, k in zip(HEIGHT[L], CONTACT_ROWS[L], COUP[L]):
            w.writerow([L, h["a"], h["b"], f"{TS[h['a'] - 1]:.6f}", f"{TS[h['b'] - 1]:.6f}", f"{h['cum']:.6f}", f"{h['norm']:.6f}", f"{h['minstep']:.6f}", f"{h['minnorm']:.6f}", f"{c['cumW']:.8f}", f"{c['cumPh']:.8f}", f"{c['cov_min']:.4f}", f"{c['cov_med']:.4f}", f"{c['pers'][0]:.4f}", f"{c['pers'][1]:.4f}", f"{k['prodF']:.6f}", f"{k['prodA']:.6f}", k["n_acc"], k["n_dec"]])
with open(os.path.join(DATA, "e183_chain_interactions_support300.csv"), "w", newline="") as f:
    w = csv.writer(f); w.writerow(["L", "a", "b", "j", "I_j", "internal", "external", "residual", "residual_N=b", "X_j"])
    for L in LENS:
        for r in INT[L]: w.writerow([L, r["a"], r["b"], r["j"], f"{r['I']:.8f}", f"{r['internal']:.8f}", f"{r['external']:.8f}", f"{r['resid']:.8f}", f"{r['resid_b']:.8f}", f"{r['X']:.8f}"])
with open(os.path.join(DATA, "e183_grammar_windows_arguments.csv"), "w", newline="") as f:
    w = csv.writer(f); w.writerow(["W", "a", "p_a", "p_b", "sumL", "nAB", "nBA", "L_AA", "L_BB", "L_AB", "L_BA", "j", "l", "sum_diff_arg", "sum_sum_arg", "cells_diff", "cells_sum", "canc_diff", "canc_sum", "canc_prod"])
    for Wd, blocks in GRAM:
        for b in blocks:
            for pr, v in b["args"].items(): w.writerow([Wd, b["a"], b["pa"], b["pb"], f"{b['sumL']:.8f}", b["nAB"], b["nBA"]] + [f"{b['chan'][c]:.8f}" for c in ("AA", "BB", "AB", "BA")] + [pr[0], pr[1]] + [f"{v[k]:.6f}" for k in ("sum_d", "sum_s", "cells_d", "cells_s", "canc_d", "canc_s", "canc_p")])
with open(os.path.join(DATA, "e183_gains_300_by_support.csv"), "w", newline="") as f:
    w = csv.writer(f); w.writerow(["j", "T_j", "A_j", "W_j"] + [f"{k}_{ns}" for ns in SUPPORTS for k in ("E", "I", "D", "X")])
    for j in range(NZ): w.writerow([j + 1, f"{TS[j]:.6f}", f"{A[j]:.6f}", f"{W[j]:.6f}"] + [f"{v:.8f}" for ns in SUPPORTS for v in (GS[ns]["E"][j], GS[ns]["I"][j], GS[ns]["D"][j], GS[ns]["D"][j] - GS[ns]["D"][0])])

# ------------------------------------------------------------------ figure : hauteur, contacts, enveloppe, interaction complète alignés (chaînes 1–4 et 1–12)
try:
    import matplotlib; matplotlib.use("Agg"); import matplotlib.pyplot as plt
    fig, axs = plt.subplots(4, 2, figsize=(16, 15))
    for col, (a, b) in enumerate([(1, 4), (1, 12)]):
        js = list(range(a, b + 1)); ax = axs[0, col]
        ax.plot(js, TS[a - 1:b], "o-", label="T_j"); ax.plot(js[:-1], [TS[j - 1] + S[j - 1] for j in js[:-1]], "s--", label="T_j + s(T_j)")
        ax.set_title(f"chaîne {a}–{b} : hauteurs et échelle moyenne s(T) ; pas min {DT[a - 1:b - 1].min():.3f}, Σ ΔT/s = {STEP_NORM[a - 1:b - 1].sum():.2f}"); ax.legend(fontsize=8); ax.set_xlabel("rang j")
        ax = axs[1, col]
        for j in js:
            ks, us = CONT[j - 1]; sel = us < math.log(200); ax.vlines(us[sel], j - 0.4, j + 0.4, lw=0.8)
        ax.set_yticks(js); ax.set_xlabel("log x (contacts authentiques, plage [log 2, log 200])"); ax.set_title("contacts log C_{j,k} = (φ_j + kπ)/T_j ; W_j = π/T_j")
        ax = axs[2, col]
        ax.bar(js, A[a - 1:b], color="tab:blue", alpha=0.7, label="A_j = 2/√(1/4+T_j²) (constante ON)"); ax.axhline(A[0], color="k", ls="--", lw=0.8, label="A_1 (champ du premier)")
        ax.plot(js, 1 / F[a - 1:b] * F[a - 1], "r.-", label="f_a/f_j"); ax.set_title("enveloppe et fréquence relative"); ax.legend(fontsize=8); ax.set_xlabel("rang j")
        ax = axs[3, col]
        rows = [r for r in INT[b - a + 1] if r["a"] == a]
        ax.bar([r["j"] - 0.25 for r in rows], [r["internal"] for r in rows], 0.25, label="interne à la chaîne"); ax.bar([r["j"] for r in rows], [r["external"] for r in rows], 0.25, label="externe (b < ℓ ≤ 300)")
        ax.bar([r["j"] + 0.25 for r in rows], [r["resid"] for r in rows], 0.25, label="résidu ⟨r_300, c_j⟩"); ax.plot([r["j"] for r in rows], [r["I"] for r in rows], "k.-", label="I_j complète")
        ax.axhline(0, color="k", lw=0.6); ax.set_title("interaction complète (support 300 premiers, 300 membres)"); ax.legend(fontsize=7); ax.set_xlabel("rang j")
    fig.suptitle("E183 — chaînes de Tours : hauteur, contacts, enveloppe, interaction complète (zéros publiés ON ; observations, aucune dérivation)", fontsize=12)
    fig.tight_layout(); FIG = os.path.join(HERE, "e183_tower_chains_joint_constraints.png"); fig.savefig(FIG, dpi=120)
except Exception as e:  # pragma: no cover
    FIG = f"(figure non produite : {type(e).__name__}: {e})"

# ------------------------------------------------------------------ sortie markdown
out = ["# E183 — Chaînes de 3, 4, 10 et 12 Tours : hauteur, contacts, couplage, reconstruction collective, grammaire mod 6", "",
       f"Script : `e183_tower_chains_joint_constraints.py` ; durée {time.time() - T0:.1f} s ; Python {platform.python_version()}, numpy {np.__version__}.",
       "Données : 300 zéros publiés d'Odlyzko (β = 1/2, m = 1), premiers ≤ 10⁴, psi au milieu des sauts, supports 16/100/300 premiers, 300 membres.",
       "Toutes les fenêtres consécutives de 3, 4, 10, 12 zéros (298, 297, 291, 289 chaînes), aucune sélection. Configuration ENTIÈREMENT ON : la prémisse",
       "réduite y est vide ; ces mesures ne prouvent pas la captivité de tous les vrais membres. Aucun minimum observé n'est un théorème.", "",
       "## Contrôles (identités et inégalités démontrées, vérifiées numériquement)", ""]
out += [f"- {'PASS' if ok else 'FAIL'} — {l} : {d}" for l, ok, d in LOG]
out += ["", "## Mesures (observations ; aucun seuil posé)", ""] + [f"- {'PASS' if ok else 'FAIL'} — {l} : {d}" for l, ok, d in OBS]
out += ["", "## 1. Progression des hauteurs par longueur de chaîne (progression normalisée Σ ΔT_j/s(T_j))", "",
        "| L | chaînes | min | médiane | max | min par tiers des hauteurs (bas / milieu / haut) | chaîne du min | pas min dans cette chaîne |", "|---|---|---|---|---|---|---|---|"]
for L in LENS:
    nm = np.array([r["norm"] for r in HEIGHT[L]]); mi = int(nm.argmin())
    out.append(f"| {L} | {len(nm)} | {nm.min():.3f} | {np.median(nm):.3f} | {nm.max():.3f} | {STAB[L][0]:.3f} / {STAB[L][1]:.3f} / {STAB[L][2]:.3f} | {HEIGHT[L][mi]['a']}–{HEIGHT[L][mi]['b']} | {HEIGHT[L][mi]['minstep']:.4f} |")
out += ["", "Lecture : la progression normalisée croît avec L (somme de L − 1 pas) ; son minimum par tiers varie : minimum observé, stabilité limitée, aucune séparation",
        "minimale individuelle n'en découle. Chaque pas est strictement positif dans toutes les chaînes (vérifié explicitement) ; une progression cumulée positive seule",
        "ne l'aurait pas garanti (cumulative_pos_not_strict_witness).", "",
        "## 2. Contacts (plage [log 2, log 10⁴]) : rétrécissement cumulé W_a − W_b, translation de phase cumulée, recouvrement et persistance", "",
        "| L | W_a − W_b (min / max) | translation de phase cumulée (min / max) | recouvrement min | persistance min (½ / ½) |", "|---|---|---|---|---|"]
for L in LENS:
    rs = CONTACT_ROWS[L]
    out.append(f"| {L} | {min(r['cumW'] for r in rs):.5f} / {max(r['cumW'] for r in rs):.5f} | {min(r['cumPh'] for r in rs):+.5f} / {max(r['cumPh'] for r in rs):+.5f} | {min(r['cov_min'] for r in rs):.3f} | {min(r['pers'][0] for r in rs):.3f} / {min(r['pers'][1] for r in rs):.3f} |")
out += ["", "Changement d'intervalle (W_j − W_{j+1} > 0 sur tous les passages) et translation de phase (position d'indice 0) sont deux lectures distinctes ; le recouvrement des",
        "cellules est intégral et persistant dès que la hauteur augmente : c'est une lecture de hauteur, vraie pour toute position radiale, elle ne sépare rien. Le recouvrement des cellules",
        "n'est pas la captivité : il ne démontre ni l'enfermement de l'amplitude de la Tour suivante ni l'obligation de conserver le régime.", "",
        "## 3. Couplage : rapports par passage et leur variation (chaînes)", "", "| L | chaînes | rapport de fréquence croissant à chaque passage | décroissant à chaque passage | mixte |", "|---|---|---|---|---|"]
for L in LENS:
    rs = COUP[L]; nu = sum(r["mono_up"] for r in rs); nd = sum(r["mono_down"] for r in rs)
    out.append(f"| {L} | {len(rs)} | {nu} | {nd} | {len(rs) - nu - nd} |")
out += ["", f"Sur les 299 passages : f_{{j+1}}/f_j > 1 partout (acquis), A_{{j+1}}/A_j ∈ ]T_j/T_{{j+1}}, 1[ partout ; variation du rapport de fréquence > 0 sur {int(np.sum(np.diff(rF) > 0))}/298,",
        f"< 0 sur {int(np.sum(np.diff(rF) < 0))}/298 : aucune accélération comme loi.", "",
        "## 4. Reconstruction collective (support 300 premiers, 300 membres) : interaction interne / externe / résidu par longueur de chaîne", "",
        "| L | lignes (chaîne, membre) | part médiane interne | externe | résidu | max |interne|/|I_j| |", "|---|---|---|---|---|---|"]
for L in LENS:
    rows = INT[L]; ri = np.array([abs(r["internal"]) for r in rows]); re_ = np.array([abs(r["external"]) for r in rows]); rr = np.array([abs(r["resid"]) for r in rows]); tot = ri + re_ + rr + 1e-300; Ij = np.array([abs(r["I"]) for r in rows]) + 1e-300
    out.append(f"| {L} | {len(rows)} | {np.median(ri / tot):.2f} | {np.median(re_ / tot):.2f} | {np.median(rr / tot):.2f} | {np.max(ri / Ij):.1f} |")
out += ["", "Marge minimale D_1 − D_j (j ≥ 2) et violations par support : " + " ; ".join(f"{ns} premiers : {m:.5f} (rang {r}), {v} violation(s)" for ns, (m, r, v) in MINMARG.items()) + f" ; signes différents 16 contre 300 : {SIGN_STAB} rangs.",
        "La quantité cible X_j = (E_j − E_1) − 2(I_1 − I_j) = D_j − D_1 est ≤ 0 à tous les rangs : dans les données ON, aucun rang n'est hors du champ, l'antécédent de",
        "l'obligation d'excès est faux partout ; l'observation ne la teste pas. Le coût d'un masquage (E_j − D_1 ≤ 2‖r_j‖‖c_j‖, démontré) est vérifié à tous les rangs ; c'est une",
        "condition NÉCESSAIRE au masquage, pas son interdiction : aucune borne acquise ne montre que le reste est trop petit pour la compensation requise, et sur le support de 300",
        "premiers aucun membre testé ne satisfait la condition d'excès E_j > D_1 qui rendrait ce coût contraignant.", "",
        "## 5. Grammaire mod 6 sur fenêtres de 12 / 24 / 36 événements : arguments (T_j ∓ T_ℓ) L_r, paire (1, 2)", "",
        "| W | blocs | cellules de différence (min / max) | cellules de somme (min / max) | annulation différence (méd.) | somme (méd.) | produit (méd.) | planchers et verrou |", "|---|---|---|---|---|---|---|---|"]
for Wd, blocks in GRAM:
    g = lambda k: [b["args"][(1, 2)][k] for b in blocks]
    out.append(f"| {Wd} | {len(blocks)} | {min(g('cells_d')):.2f} / {max(g('cells_d')):.2f} | {min(g('cells_s')):.1f} / {max(g('cells_s')):.1f} | {np.median(g('canc_d')):.3f} | {np.median(g('canc_s')):.3f} | {np.median(g('canc_p')):.3f} | tous |")
out += ["", "Les sommes des deux arguments sur une fenêtre sont exactes ((T_j ∓ T_ℓ) log(p_fin/p_début)) ; la fenêtre répartit la sollicitation entre les quatre canaux sans la borner.",
        "Un rapport |Σ cos|/Σ|cos| proche de 1 indique PEU de compensation sur la fenêtre ; une valeur arrondie à 1 ne démontre aucune impossibilité de borne ; la",
        "fréquence de différence seule ne contrôle pas le produit (colonnes somme et produit).", "",
        "## 5b. Variations obligatoires de la grammaire mod 6 : toutes vérifiées (contrôles (i)–(xiii)) et impacts par classe", "",
        "| classe | transition | plancher d'écart | événements | atteignant le plancher | médiane L_r / plancher | p·L_r moyen |", "|---|---|---|---|---|---|---|"]
for c in ("AA", "BB", "AB", "BA"):
    a, n = ATT[c]; out.append(f"| a = {0 if c in ('AA','BB') else (2 if c == 'AB' else 4)} | {c} | {FLOOR[c]} | {n} | {a} | {np.median(IMP[c]):.2f} (min {min(IMP[c]):.3f}) | {CLASS_L[c]:.2f} |")
out += ["", "Impacts obligatoires sur les deux arguments à chaque événement : |ΔΘ_j − ΔΘ_ℓ| ≥ |T_j − T_ℓ| log(1 + plancher/p_r) et ΔΘ_j + ΔΘ_ℓ ≥ (T_j + T_ℓ) log(1 + plancher/p_r)",
        "(compilés : relative_phaseIncrement_abs_ge_classFloor, sum_phaseIncrement_ge_classFloor) ; par fenêtre : cellules réalisées ≥ Σ planchers par classe et ≥ plancher 3m (deux minorants distincts) :",
        " ; ".join(f"W = {Wd} : réalisé / Σ planchers par classe médiane {m:.2f}, min {mi:.2f} ; réalisé / plancher 3m médiane {m3:.2f} ; Σ planchers par classe plus fort que 3m sur {ns}/{nb} blocs" for Wd, m, mi, m3, ns, nb in WIN_IMP) + ".",
        "La grammaire impose ces variations minimales ; elle ne fixe pas la réalisation au-delà du plancher et ne borne pas les sommes oscillantes.", "",
        "## Règles candidates et statut Lean", "",
        "| règle | signature proposée | dépendances | statut |", "|---|---|---|---|",
        "| télescopage des gains sur une chaîne | `chain_gain_telescope (c R) (ha : 1 ≤ a) (hab : a ≤ b) : Σ_{Ico a b} D_n = ‖r_a‖² − ‖r_b‖²` | collectiveGain_eq_energy_drop | DÉMONTRÉE, intégrée |",
        "| interaction interne / externe / résidu | `interaction_eq_chain_add_external_add_residual (hnb : n ≤ b) (hbN : b ≤ N)` | interaction_eq_tail_add, Finset.sum_Ioc_consecutive | DÉMONTRÉE, intégrée |",
        "| invariance de la troncature | `interaction_tail_decomposition_truncation_invariant (hnN) (hnN')` | interaction_eq_tail_add | DÉMONTRÉE, intégrée |",
        "| coût d'un masquage | `masked_gain_requires_interaction`, `masked_gain_requires_residual (hD : D_n ≤ D_1) : ‖c_n‖² − D_1 ≤ 2‖r_n‖‖c_n‖` ; instance `canonical_masked_exceedance_requires_residual (hGainRes) (hNot)` | collectiveGain_eq_ownEnergy_add_interaction, abs_real_inner_le_norm | DÉMONTRÉE, intégrée (conséquence de la prémisse, pas sa dérivation) |",
        "| progression cumulée = somme des pas ; stricte ⟹ positive ; positive ⇏ stricte | `cumulative_height_eq_sum_steps`, `cumulative_height_pos_of_strict`, `cumulative_pos_not_strict_witness` | Finset.sum_range_sub, Finset.sum_pos | DÉMONTRÉES, intégrées |",
        "| rétrécissement cumulé des intervalles | `pitch_chain_telescope (z : ℕ → TrueZero) (a k)` | Finset.sum_range_sub' | DÉMONTRÉE, intégrée |",
        "| planchers par classe mod 6 et variations obligatoires des deux arguments | `primeGap_ge_classFloor`, `gapClass6_eq_two_iff/_four_iff/_zero_iff`, `primeGapLogRatio_ge_classFloor`, `relative_phaseIncrement_abs_ge_classFloor`, `sum_phaseIncrement_ge_classFloor` | primeGap_eq_magnitude_class, eventClass_mem, relative_phaseIncrement, phaseIncrement_eq_height_mul_ratio | DÉMONTRÉES, intégrées |",
        "| séparation normalisée minimale Σ ΔT/s(T) ≥ c | aucune | — | OBSERVATION (minimum de grille), non intégrée |",
        "| recouvrement intégral des cellules | aucune nouvelle (⌊T_{j+1}/T_j⌋ ≥ 1) | windingContact_strictAnti_height | lecture de hauteur, déjà compilée en substance, non séparatrice |",
        "| obligation d'excès ¬InsideField ⟹ (E_j − E_1) − 2(I_1 − I_j) > 0 | `canonical_insideField_of_gain_excess` la reçoit en HYPOTHÈSE | — | NON DÉMONTRÉE ; jamais ajoutée comme prémisse |",
        "| borne uniforme des sommes oscillantes sur des plages de fenêtres | aucune | — | NON DÉMONTRÉE (obligation exacte manquante) |", "",
        f"Figure : `{os.path.basename(FIG) if isinstance(FIG, str) and FIG.endswith('.png') else FIG}` ; données : `data/e183_*.csv`.", "",
        "## Réponse à la question posée", "",
        "Aucune preuve de la suffisance des contraintes conjointes compilées (chaque pas de hauteur positif, rétrécissement et atténuation télescopés, recouvrement des cellules,",
        "découpage exact de l'interaction) à interdire une sortie du champ masquée n'a été produite ; leur insuffisance mathématique n'est pas établie non plus. Le coût d'un masquage",
        "est démontré comme condition nécessaire (une énergie propre au-dessus de D_1 exige une interaction négative d'au moins (E_j − D_1)/2 et un reste après le rang de norme au",
        "moins (‖c_j‖² − D_1)/(2‖c_j‖)) ; aucune borne acquise ne montre que ce reste est trop petit. Les données entièrement ON ne testent pas une sortie du champ. L'obligation",
        "d'excès reste non dérivée ; la borne uniforme des sommes oscillantes sur des plages de fenêtres reste non dérivée."]
open(os.path.join(HERE, "e183_tower_chains_joint_constraints_output.md"), "w").write("\n".join(out) + "\n")
print("\n".join(out[:3])); print(f"contrôles : {sum(ok for _, ok, _ in LOG)}/{len(LOG)} PASS ; mesures : {len(OBS)} ; {time.time() - T0:.1f} s")
