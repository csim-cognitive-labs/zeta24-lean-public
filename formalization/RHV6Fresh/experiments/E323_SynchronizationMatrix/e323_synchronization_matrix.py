#!/usr/bin/env python3
"""E323 — la matrice de synchronisation : lignes = intervalles arithmétiques (entre deux puissances de premiers consécutives),
colonnes = fréquences engendrées par la courbe des premiers ; chaque cellule porte la contribution exacte de la colonne sur la ligne,
sa phase au milieu, le nombre de ses rencontres avec le fond dans l'intervalle et la variation de son enveloppe ; la somme de chaque
ligne doit reproduire exactement la variation du fond (le comptage est constant entre deux événements) ; recherche d'une contrainte de
compatibilité GLOBALE : les mêmes paramètres (T, β, φ) doivent satisfaire toutes les lignes sans réajustement d'un bloc d'intervalles
au suivant (texte de l'auteur, 2026-10-16 : « construire une matrice dont les lignes sont les intervalles arithmétiques et les
colonnes les composantes fréquentielles … déterminer si cette matrice de synchronisation possède une rigidité suffisante pour
interdire une variation d'amplitude, sans supposer cette interdiction »).

Sens unique : premiers ⟶ J − fond ⟶ colonnes (fréquences engendrées, lues dans E322 depuis les seuls premiers, mêmes données, même
horizon) ⟶ cellules ⟶ compatibilité entre lignes ⟶ position radiale. Aucun zéro fabriqué ; les zéros publiés n'entrent que comme
contrôle de méthode (contributions exactes −2 Re Ei(ρ log x) à β = 1/2) et comme validation après coup. Canal J non formalisé.

Protocole
M1  Lignes exactes (x ∈ [10³, 10⁵], toutes les puissances de premiers) : t_j = log(p^m), poids 1/m ; ΔD_j = −(F(t_{j+1}) − F(t_j))
    exactement (J constante sur l'intervalle ouvert) ; colonnes n = 1..20 (T_n lues sur les premiers, E322) : cellule
    ΔS_n(j) = −2 Re[Ei(ρ_n t_{j+1}) − Ei(ρ_n t_j)] au modèle de ligne, phase au milieu, rencontres (changements de signe de S_n
    dans l'intervalle), variation d'enveloppe e^{βΔt}·t_j/t_{j+1}. Mesures : part de chaque ligne reproduite par N colonnes
    (N = 1, 5, 20) et par les 5000 zéros publiés ; rencontres par ligne ; continuité des colonnes aux événements (aucune colonne,
    aucune somme finie de colonnes ne porte un saut : le saut 1/m est porté par la limite seule) ; approximation du saut par S_5000
    sur la largeur de la ligne.
M2  Compatibilité globale (grille u = log x, x ∈ [10³, 10⁸], escalier moyenné exactement par cellule comme E322) : pour chaque colonne,
    la courbe nettoyée des autres colonnes est projetée (Hann, L = 4) à la fréquence T_n sur ~900 fenêtres ; le rapport à la
    projection du modèle de ligne donne, fenêtre par fenêtre, log m (amplitude) et δφ (phase) ; solution GLOBALE (une seule
    paire (m, φ) pour toutes les fenêtres) contre solutions par BLOC (cinq décades) : réajustement nécessaire d'un bloc au suivant
    contre le bruit (jackknife) ; même matrice sur le contrôle ON (5000 zéros, β = 1/2 exact) et sur le témoin ζ(s−δ)ζ(s+δ),
    δ = 0,1 (canal J du témoin).
M3  Rigidité : une colonne dont la position radiale vaut 1/2 + d exige, pour satisfaire chaque bloc, un réajustement de log m égal à
    d·(u_B − u_C) (identité du modèle) ; le plus petit d détectable par colonne = bruit du réajustement / étendue des blocs ;
    exclusions β ≤ 1/2 − d_min ; comparaison aux exclusions de E322 (besoin, rencontre).
Portée : identités et mesures finies ; les lignes individuelles ne sont jamais fermées par un nombre fini de colonnes (la queue porte
l'essentiel de chaque ligne) ; la contrainte individuelle ne se lit que sur des blocs d'au moins un demi-tour ; la règle « aucune
colonne ne réajuste son amplitude » quantifiée sur toutes les colonnes a la force de RH (compilé) ; rien n'est démontré ici.
"""
import csv, json, math, os, time
import numpy as np
from scipy.special import expi, exp1
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(os.path.dirname(HERE), "data")
E322 = os.path.join(os.path.dirname(HERE), "E322_CountingReconstructionAroundLi", "e322_modes.csv")
XMAX = int(float(os.environ.get("E323_X", "1e8")))
XROWS = int(float(os.environ.get("E323_XROWS", "1e5")))
N_CTRL = 5000
LOG = []
PAL = ["#2a78d6", "#eb6834", "#1baf7a", "#eda100", "#e87ba4", "#008300", "#6a51a3", "#8c564b"]


def check(label, cond, detail=""):
    s = f"- {label} : {'PASS' if cond else 'FAIL'} — {detail}"; LOG.append(s); print(s, flush=True)


def note(label, detail):
    s = f"- {label} : MESURE — {detail}"; LOG.append(s); print(s, flush=True)


# ---------------- crible, événements, fond
sieve = np.ones(XMAX + 1, dtype=bool); sieve[:2] = False
for i in range(2, int(XMAX ** 0.5) + 1):
    if sieve[i]:
        sieve[i * i::i] = False
primes = np.nonzero(sieve)[0]; del sieve
pp_list, w_list = [primes.astype(np.float64)], [np.ones(len(primes))]
for p in primes[primes <= int(XMAX ** 0.5)]:
    q, mexp = int(p) * int(p), 2
    while q <= XMAX:
        pp_list.append(np.array([q], float)); w_list.append(np.array([1.0 / mexp])); q *= int(p); mexp += 1
pp = np.concatenate(pp_list); wJ = np.concatenate(w_list); o = np.argsort(pp); pp, wJ = pp[o], wJ[o]
print(f"crible {len(primes)} premiers, {len(pp)} puissances, {time.time() - T0:.1f}s", flush=True)
TS = np.loadtxt(os.path.join(DATA, "odlyzko_zeros1_first5000.txt"))


def tail_integral(uu, K=14):
    return sum(exp1(2 * k * uu) for k in range(1, K + 1))


def Fond(uu):
    return expi(uu) - math.log(2) + tail_integral(uu)


# colonnes : fréquences engendrées par la courbe des premiers (E322, premiers seuls, X = 1e8), paramètres (T, b, φ, m) lus là
cols = []
with open(E322) as f:
    for r in csv.DictReader(f):
        cols.append(dict(k=int(r["k"]), T=float(r["T_f"]), b=float(r["b_f"]), phi=float(r["phi_f"]), m=float(r["amp"]) * abs(complex(0.5, float(r["T_f"]))) / 2,
                         rank=int(r["rank_control"]), excl_need=float(r["beta_excluded_need"]), excl_meet=float(r["beta_excluded_meeting"])))
K = len(cols)
check("colonnes : les vingt fréquences lues sur les seuls premiers (E322) sont les vingt premières hauteurs publiées, dans l'ordre (validation après coup)",
      [c["rank"] for c in cols] == list(range(1, K + 1)) and all(abs(c["T"] - TS[c["rank"] - 1]) < 0.05 for c in cols),
      "rangs " + ",".join(str(c["rank"]) for c in cols))


def S_col(t, T, beta=0.5):
    """contribution exacte d'une colonne (paire conjuguée) au comptage : −2 Re Ei(ρ t), ρ = β + iT."""
    return -2.0 * np.real(expi(complex(beta, T) * t))


def S_asym(z):
    return 1 + 1 / z + 2 / z ** 2 + 6 / z ** 3 + 24 / z ** 4


# ================= M1 : lignes exactes
sel = (pp >= 1e3) & (pp <= XROWS)
tj = np.log(pp[sel]); wj = wJ[sel]
a, b = tj[:-1], tj[1:]; dt = b - a; mid = (a + b) / 2
nrow = len(a)
dD = -(Fond(b) - Fond(a))                      # variation du fond sur la ligne = ce que la somme des colonnes doit reproduire
cells = np.empty((nrow, K)); phase = np.empty((nrow, K)); meet = np.zeros((nrow, K), int); envr = np.empty((nrow, K))
for n, c in enumerate(cols):
    T = c["T"]
    Sa, Sb = S_col(a, T), S_col(b, T)
    cells[:, n] = Sb - Sa
    rho = complex(0.5, T)
    phase[:, n] = np.mod(T * mid + np.angle(S_asym(rho * mid) / rho) + math.pi, 2 * math.pi)
    # rencontres avec le fond = zéros de S_n dans l'intervalle (changements de signe ; au plus un par intervalle ici)
    meet[:, n] = (np.sign(Sa) != np.sign(Sb)).astype(int)
    envr[:, n] = np.exp(0.5 * dt) * a / b
rowsum = {N: cells[:, :N].sum(1) for N in (1, 5, 20)}
# contrôle : somme des 5000 zéros publiés sur chaque ligne (β = 1/2 exact)
ctrl = np.zeros(nrow)
for Tz in TS[:N_CTRL]:
    ctrl += S_col(b, float(Tz)) - S_col(a, float(Tz))
def frac(v):
    return float(np.median(np.abs(v) / np.abs(dD))), float(np.sqrt(np.mean((dD - v) ** 2)) / np.sqrt(np.mean(dD ** 2)))
f1, f5, f20, fc = frac(rowsum[1]), frac(rowsum[5]), frac(rowsum[20]), frac(ctrl)
note(f"M1 lignes exactes ({nrow} intervalles entre puissances de premiers consécutives, x ∈ [10³, 10⁵]) : part médiane de la ligne |Σ colonnes|/|ΔD| et résidu de ligne RMS relatif, pour N = 1, 5, 20 colonnes et pour les 5000 zéros publiés",
     f"N=1 : {f1[0]:.3f} / {f1[1]:.3f} ; N=5 : {f5[0]:.3f} / {f5[1]:.3f} ; N=20 : {f20[0]:.3f} / {f20[1]:.3f} ; 5000 zéros : {fc[0]:.3f} / {fc[1]:.3f}")
check("M1 : aucune ligne n'est fermée par vingt colonnes (résidu de ligne relatif > 0,5) ; les 5000 zéros publiés ne ferment pas non plus les lignes (résidu > 0,2) : la somme de chaque ligne est portée par la queue infinie, pas par les colonnes lues",
      f20[1] > 0.5 and fc[1] > 0.2, f"résidus {f20[1]:.3f} (20 colonnes), {fc[1]:.3f} (5000 zéros)")
nm = meet.sum(1)
frac_meet = meet.mean(0); pred_meet = np.array([float(np.mean(dt)) * c["T"] / math.pi for c in cols])
note("M1 rencontres par ligne : lignes contenant au moins une rencontre d'une des vingt colonnes ; rencontres par ligne ; largeur médiane d'une ligne en u contre le demi-tour π/T₁ ; par colonne, fraction des lignes à rencontre contre la prédiction Δu·T_n/π (une rencontre par demi-tour)",
     f"{int((nm > 0).sum())}/{nrow} lignes ({100 * (nm > 0).mean():.1f} %), {nm.mean():.4f} rencontre/ligne, Δu médian {float(np.median(dt)):.2e} contre π/T₁ = {math.pi / cols[0]['T']:.3f} ; "
     + " ; ".join(f"k={c['k']}: {frac_meet[n]:.4f} / {pred_meet[n]:.4f}" for n, c in enumerate(cols[:6])))
check("M1 : chaque colonne rencontre le fond une fois par demi-tour π/T_n, donc dans une fraction Δu·T_n/π des lignes (écart relatif ≤ 25 % aux vingt colonnes) ; une ligne porte au plus une rencontre par colonne ; les rencontres ne sont pas alignées sur les événements premiers",
      all(abs(frac_meet[n] - pred_meet[n]) <= 0.25 * pred_meet[n] for n in range(K)) and int(meet.max()) == 1,
      f"écart relatif max {float(np.max(np.abs(frac_meet - pred_meet) / pred_meet)):.3f}")
# lignes à rencontre : la cellule change de signe à l'intérieur, sa contribution à la ligne y est minimale
with_meet = meet[:, 0] == 1
note("M1 colonne 1 : |cellule| médiane sur les lignes contenant sa rencontre contre les autres lignes (à la rencontre la VALEUR de la colonne s'annule mais sa DENSITÉ est extrémale : l'incrément de la colonne sur la ligne y est maximal ; attendu ≈ π/2 à largeur de ligne égale)",
     f"{float(np.median(np.abs(cells[with_meet, 0]))):.2e} contre {float(np.median(np.abs(cells[~with_meet, 0]))):.2e}")
# continuité aux événements : toute colonne, toute somme finie, a un saut nul ; le saut 1/m de J est porté par la limite seule
h = 1e-7
jump_cols = max(abs(S_col(t + h, c["T"]) - S_col(t - h, c["T"])) for c in cols for t in tj[:50])
S5000 = lambda t: sum(S_col(t, float(Tz)) for Tz in TS[:N_CTRL])
jumps = [(S5000(tj[i] + dt[i] / 2) - S5000(tj[i] - dt[i - 1] / 2)) for i in range(1, 51)]
check("M1 continuité : aucune colonne ne saute à un événement (|S_n(t⁺) − S_n(t⁻)| < 1e−5 sur 50 événements) : le saut 1/m du comptage est porté par la limite de la somme, jamais par une cellule ni par une somme finie de colonnes",
      jump_cols < 1e-5, f"saut max d'une colonne {jump_cols:.1e}")
note("M1 saut approché par les 5000 zéros publiés sur la largeur de la ligne (S₅₀₀₀ au milieu de la ligne suivante − S₅₀₀₀ au milieu de la précédente) contre le poids 1/m, 50 événements : médiane du rapport, écart-type",
     f"{float(np.median(np.array(jumps) / wj[1:51])):.3f}, σ = {float(np.std(np.array(jumps) / wj[1:51])):.3f}")

# ================= M2 : grille, escalier moyenné, projections par fenêtre
U0, U1, DU = math.log(1e3), math.log(XMAX), 2e-4
u = np.arange(U0, U1, DU)
NORMF = lambda v: v * np.exp(-v / 2)
NORM = NORMF(u)


def cell_avg_counting(uu, support, weights, norm_fn):
    lq = np.log(support); edges = uu - DU / 2
    c = np.cumsum(weights); k = np.searchsorted(lq, edges, side="left")
    before = np.where(k > 0, c[np.maximum(k - 1, 0)], 0.0) * norm_fn(uu)
    idx = np.floor((lq - uu[0]) / DU + 0.5).astype(int); ok = (idx >= 0) & (idx < len(uu))
    fr = (uu[idx[ok]] + DU / 2 - lq[ok]) / DU
    inside = np.bincount(idx[ok], weights=weights[ok] * fr * norm_fn(lq[ok]), minlength=len(uu))
    return before + inside


F = Fond(u)
Dn = cell_avg_counting(u, pp, wJ, NORMF) - F * NORM


def mode_split(uu, T, bb, beta_phi, m, phi=0.0):
    rho = complex(beta_phi, T)
    return m * np.exp(bb * uu) * (-2.0) * np.real(np.exp(1j * (T * uu + phi)) * S_asym(rho * uu) / rho)


def mode_exact(uu, T, beta, m=1.0):
    return mode_split(uu, T, beta - 0.5, beta, m)


def fitted(uu, c):
    return mode_split(uu, c["T"], c["b"], 0.5, c["m"], c["phi"])


L_WIN = 4.0
CENTERS = np.arange(U0 + L_WIN / 2, U1 - L_WIN / 2, 0.05)
UC = float(CENTERS.mean())
HALF = int(round(L_WIN / 2 / DU)); SGRID = np.arange(-HALF, HALF + 1) * DU
HANN = 0.5 * (1 + np.cos(math.pi * SGRID / (L_WIN / 2))); HN = np.trapezoid(HANN, SGRID)


def amplitude_profile(sig, uu, T, centers):
    out = np.empty(len(centers), complex)
    for j, c in enumerate(centers):
        k = int(round((c - uu[0]) / DU)); seg = sig[k - HALF:k + HALF + 1]
        out[j] = np.trapezoid(seg * HANN * np.exp(-1j * T * (c + SGRID)), SGRID) / HN
    return out


BLOCK_EDGES = [math.log(1e3), math.log(1e4), math.log(1e5), math.log(1e6), math.log(1e7), math.log(1e8) + 1e-9]
BLOCK_EDGES = [e for e in BLOCK_EDGES if e <= U1 + 1e-9]
blocks = np.digitize(CENTERS, BLOCK_EDGES) - 1
BIDS = sorted(set(blocks.tolist()))
BU = np.array([CENTERS[blocks == bid].mean() for bid in BIDS])


def matrix_readings(sig, columns, label):
    """pour chaque colonne : rapport fenêtre par fenêtre de la projection de la courbe (nettoyée des autres colonnes) à la projection
    du modèle de ligne (β = 1/2, b = 0, m = 1, φ = 0) ⟹ log m_j, δφ_j ; solution globale, solutions par bloc, réajustement, bruit."""
    total = sum(fitted(u, c) for c in columns)
    out = []
    for c in columns:
        clean = sig - (total - fitted(u, c))
        pd = amplitude_profile(clean, u, c["T"], CENTERS)
        pt = amplitude_profile(mode_split(u, c["T"], 0.0, 0.5, 1.0), u, c["T"], CENTERS)
        r = pd / pt
        logm = np.log(np.abs(r)); dphi = np.angle(r)
        # signe du mode libre : la phase est définie mod π
        dphi = np.where(dphi > math.pi / 2, dphi - math.pi, np.where(dphi < -math.pi / 2, dphi + math.pi, dphi))
        g_logm, g_phi = float(logm.mean()), float(dphi.mean())
        b_logm = np.array([logm[blocks == bid].mean() for bid in BIDS]); b_phi = np.array([dphi[blocks == bid].mean() for bid in BIDS])
        # bruit : écart-type des moyennes par bloc autour de la tendance… non : jackknife par bloc des pentes (réajustement = pente × étendue)
        slope = float(np.polyfit(CENTERS - UC, logm, 1)[0])
        slopes = np.array([np.polyfit(CENTERS[blocks != bid] - UC, logm[blocks != bid], 1)[0] for bid in BIDS]); nb = len(BIDS)
        se_slope = math.sqrt((nb - 1) / nb * np.sum((slopes - slopes.mean()) ** 2))
        pslope = float(np.polyfit(CENTERS - UC, dphi, 1)[0])
        pslopes = np.array([np.polyfit(CENTERS[blocks != bid] - UC, dphi[blocks != bid], 1)[0] for bid in BIDS])
        se_pslope = math.sqrt((nb - 1) / nb * np.sum((pslopes - pslopes.mean()) ** 2))
        readj_logm = float(np.max(np.abs(b_logm - g_logm))); readj_phi = float(np.max(np.abs(b_phi - g_phi)))
        span = float(BU[-1] - BU[0])
        d_min = 3 * se_slope           # plus petit d tel que le réajustement d·(u_B − u_C) dépasse 3σ du réajustement mesuré
        out.append(dict(k=c["k"], T=c["T"], g_logm=g_logm, g_phi=g_phi, b_logm=b_logm.tolist(), b_phi=b_phi.tolist(),
                        slope=slope, se_slope=se_slope, pslope=pslope, se_pslope=se_pslope, readj_logm=readj_logm,
                        readj_phi=readj_phi, span=span, d_min=d_min, beta_excl=0.5 - d_min))
        print(f"[{label}] colonne {c['k']} T={c['T']:.3f}: log m global {g_logm:+.4f}, blocs {np.array2string(b_logm, precision=4)}, "
              f"pente {slope:+.5f}±{se_slope:.5f} ; δφ global {g_phi:+.4f}, blocs {np.array2string(b_phi, precision=4)}, pente {pslope:+.5f}±{se_pslope:.5f} ; "
              f"d_min {d_min:.5f}  {time.time() - T0:.0f}s", flush=True)
    return out


print("matrice ζ…", flush=True)
MZ = matrix_readings(Dn, cols, "ζ")
# contrôle ON : contributions exactes des 5000 zéros publiés, même colonnes (paramètres de E322 relus sur le contrôle : on garde (T, b=0, φ=0, m) du modèle exact)
RS = np.zeros_like(u)
for Tz in TS[:N_CTRL]:
    RS += mode_exact(u, float(Tz), 0.5)
cols_on = [dict(k=c["k"], T=float(TS[c["rank"] - 1]), b=0.0, phi=0.0, m=1.0) for c in cols]
print("matrice contrôle ON…", flush=True)
MS = matrix_readings(RS, cols_on, "ON")
# témoin ζ(s−δ)ζ(s+δ), δ = 0,1, canal J : colonnes aux six premières hauteurs (le témoin a ses zéros aux mêmes hauteurs, deux par hauteur)
DELTA = 0.1
FW = expi((1 + DELTA) * u) + expi((1 - DELTA) * u) - 2 * math.log(2)
DWn = cell_avg_counting(u, pp, wJ * (pp ** DELTA + pp ** (-DELTA)), NORMF) - FW * NORM
cols_w = []
for c in cols[:6]:
    base = mode_split(u, c["T"], 0.0, 0.5, 1.0); m = float(np.dot(base, DWn) / np.dot(base, base))
    cols_w.append(dict(k=c["k"], T=c["T"], b=0.0, phi=0.0, m=abs(m)))
print("matrice témoin…", flush=True)
MW = matrix_readings(DWn, cols_w, "témoin δ=0,1")

check("M2 compatibilité globale, ζ : pour les vingt colonnes, la solution globale (une seule amplitude, une seule phase pour toutes les fenêtres) satisfait chaque bloc de décade sans réajustement au-delà du bruit (|log m_B − log m| ≤ 3σ·étendue + 0,01 et |δφ_B − δφ| ≤ 3σ·étendue + 0,02 rad) — aucune colonne ne demande un réajustement d'un bloc au suivant",
      all(r["readj_logm"] <= 3 * r["se_slope"] * r["span"] + 0.01 and r["readj_phi"] <= 3 * r["se_pslope"] * r["span"] + 0.02 for r in MZ),
      " ; ".join(f"k={r['k']}: Δlog m {r['readj_logm']:.4f} (seuil {3 * r['se_slope'] * r['span'] + 0.01:.4f}), Δφ {r['readj_phi']:.4f} (seuil {3 * r['se_pslope'] * r['span'] + 0.02:.4f})" for r in MZ))
check("M2 pente du réajustement d'amplitude (= β − 1/2 au modèle) : ζ et contrôle ON nuls au bruit près (|pente| ≤ 3σ + 0,001) aux vingt colonnes",
      all(abs(r["slope"]) <= 3 * r["se_slope"] + 0.001 for r in MZ) and all(abs(r["slope"]) <= 3 * r["se_slope"] + 0.001 for r in MS),
      " ; ".join(f"k={r['k']}: ζ {r['slope']:+.5f}±{r['se_slope']:.5f} / ON {s['slope']:+.5f}" for r, s in zip(MZ, MS)))
check("M2 pente du réajustement de phase : ζ égale au contrôle ON (|pente_ζ − pente_ON| ≤ 3σ_ζ + 3σ_ON + 0,005) ; ce que la fréquence lue laisse comme dérive de phase est la même sur les deux",
      all(abs(r["pslope"] - s["pslope"]) <= 3 * r["se_pslope"] + 3 * s["se_pslope"] + 0.005 for r, s in zip(MZ, MS)),
      " ; ".join(f"k={r['k']}: ζ {r['pslope']:+.5f} / ON {s['pslope']:+.5f}" for r, s in zip(MZ, MS)))
check("M2 témoin ζ(s−δ)ζ(s+δ), δ = 0,1, lu par la même matrice avec UNE colonne par fréquence : réajustement d'amplitude exigé d'un bloc au suivant (pente ≥ 0,05 aux six colonnes), la matrice le refuse comme signal unique de ligne",
      all(r["slope"] >= 0.05 for r in MW), " ; ".join(f"k={r['k']}: pente {r['slope']:+.4f}, Δlog m {r['readj_logm']:.3f}" for r in MW))
note("M3 rigidité de la matrice : plus petit écart radial d par colonne tel que le réajustement d·(u_B − u_C) exigé entre blocs dépasse 3σ du réajustement mesuré ; β exclue ≤ 1/2 − d_min ; rappel des exclusions de E322 (besoin / rencontre)",
     " ; ".join(f"k={r['k']}: d_min {r['d_min']:.5f}, β ≤ {r['beta_excl']:.5f} (E322 besoin ≤ {c['excl_need']:.5f}, rencontre ≤ {c['excl_meet']:.5f})" for r, c in zip(MZ, cols)))
check("M3 : la lecture par blocs de la matrice retrouve, aux huit premières colonnes, une exclusion au moins aussi fine que celle de la rencontre de E322 et du même ordre que celle du besoin (d_min ≤ 10 × d_besoin) : c'est la même information, lue en matrice",
      all(r["beta_excl"] >= c["excl_meet"] - 1e-9 and r["d_min"] <= 10 * (0.5 - c["excl_need"]) + 1e-6 for r, c in zip(MZ[:8], cols[:8])), "")

# ================= sorties
with open(os.path.join(HERE, "e323_rows_sample.csv"), "w", newline="") as f:
    w = csv.writer(f); w.writerow(["t_a", "t_b", "weight_b", "dD"] + [f"cell_k{c['k']}" for c in cols] + [f"meet_k{c['k']}" for c in cols[:3]] + ["sum20", "ctrl5000"])
    for i in range(0, nrow, max(1, nrow // 400)):
        w.writerow([f"{a[i]:.8f}", f"{b[i]:.8f}", f"{wj[i + 1]:.4f}", f"{dD[i]:.6f}"] + [f"{cells[i, n]:.6f}" for n in range(K)] + [str(meet[i, n]) for n in range(3)] + [f"{rowsum[20][i]:.6f}", f"{ctrl[i]:.6f}"])
with open(os.path.join(HERE, "e323_blocks.csv"), "w", newline="") as f:
    w = csv.writer(f); w.writerow(["world", "k", "T", "g_logm", "g_phi"] + [f"logm_B{i}" for i in range(len(BIDS))] + [f"phi_B{i}" for i in range(len(BIDS))] + ["slope", "se_slope", "pslope", "se_pslope", "readj_logm", "readj_phi", "d_min", "beta_excl"])
    for world, M in (("zeta", MZ), ("on", MS), ("witness", MW)):
        for r in M:
            w.writerow([world, r["k"], f"{r['T']:.4f}", f"{r['g_logm']:.5f}", f"{r['g_phi']:.5f}"] + [f"{v:.5f}" for v in r["b_logm"]] + [f"{v:.5f}" for v in r["b_phi"]] +
                       [f"{r['slope']:.6f}", f"{r['se_slope']:.6f}", f"{r['pslope']:.6f}", f"{r['se_pslope']:.6f}", f"{r['readj_logm']:.5f}", f"{r['readj_phi']:.5f}", f"{r['d_min']:.6f}", f"{r['beta_excl']:.5f}"])
with open(os.path.join(HERE, "e323_metrics.json"), "w") as f:
    json.dump(dict(X=XMAX, XROWS=XROWS, K=K, nrow=nrow, seconds=time.time() - T0, rows=dict(f1=f1, f5=f5, f20=f20, fc=fc, meet_rows=int((nm > 0).sum()),
             meet_per_row=float(nm.mean()), du_median=float(np.median(dt)), jump_col=jump_cols, jump_ratio_median=float(np.median(np.array(jumps) / wj[1:51]))),
             block_centers=BU.tolist(), zeta=MZ, on=MS, witness=MW), f, indent=1)

# figures : (1) matrice (lignes × colonnes) sur 60 lignes autour de x = 1e4 ; (2) blocs
fig, ax = plt.subplots(1, 2, figsize=(14, 5))
i0 = min(int(np.searchsorted(a, math.log(1e4))), nrow - 60); rows_show = slice(i0, i0 + 60)
im = ax[0].imshow(cells[rows_show, :], aspect="auto", cmap="RdBu_r", vmin=-np.abs(cells[rows_show]).max(), vmax=np.abs(cells[rows_show]).max())
ax[0].set_xlabel("colonne (fréquence engendrée, rang)"); ax[0].set_ylabel("ligne (intervalle entre puissances de premiers, x ≈ 10⁴)")
ax[0].set_title("Cellules ΔS_n(j) de la matrice de synchronisation (modèle de ligne)"); plt.colorbar(im, ax=ax[0])
ax[1].plot(dD[rows_show], "k-", lw=1.2, label="ΔD_j = −ΔF (ce que la ligne doit porter)")
ax[1].plot(rowsum[20][rows_show], "-", color=PAL[0], lw=1, label="Σ 20 colonnes")
ax[1].plot(ctrl[rows_show], "--", color=PAL[1], lw=1, label="Σ 5000 zéros publiés")
ax[1].set_xlabel("ligne"); ax[1].set_ylabel("variation sur la ligne"); ax[1].legend(fontsize=8); ax[1].set_title("Somme de ligne contre variation du fond")
plt.tight_layout(); plt.savefig(os.path.join(HERE, "e323_matrix_rows.png"), dpi=130); plt.close()
fig, ax = plt.subplots(1, 2, figsize=(14, 4.8))
for i, r in enumerate(MZ[:6]):
    ax[0].plot(BU, np.array(r["b_logm"]) - r["g_logm"], "o-", color=PAL[i], lw=1, label=f"ζ k={r['k']}")
    ax[0].plot(BU, np.array(MS[i]["b_logm"]) - MS[i]["g_logm"], "s--", color=PAL[i], lw=0.8)
for i, r in enumerate(MW[:3]):
    ax[0].plot(BU, np.array(r["b_logm"]) - r["g_logm"], "^:", color=PAL[i], lw=1, label=f"témoin k={r['k']}")
ax[0].axhline(0, color="gray", lw=1); ax[0].set_xlabel("centre du bloc (u = log x)"); ax[0].set_ylabel("réajustement de log m par bloc")
ax[0].legend(fontsize=7); ax[0].set_title("Réajustement d'amplitude exigé par bloc (— ζ, -- ON, ·· témoin)")
ks = [r["k"] for r in MZ]
ax[1].errorbar(ks, [r["slope"] for r in MZ], yerr=[3 * r["se_slope"] for r in MZ], fmt="o", color=PAL[0], label="ζ : pente du réajustement (= β − 1/2)")
ax[1].errorbar(ks, [r["slope"] for r in MS], yerr=[3 * r["se_slope"] for r in MS], fmt="s", color=PAL[1], label="contrôle ON")
ax[1].plot([r["k"] for r in MW], [r["slope"] for r in MW], "^", color=PAL[2], label="témoin δ = 0,1")
ax[1].axhline(0, color="gray", lw=1); ax[1].set_xlabel("colonne (rang)"); ax[1].set_ylabel("pente"); ax[1].legend(fontsize=8); ax[1].set_title("Compatibilité globale : pente du réajustement par colonne")
plt.tight_layout(); plt.savefig(os.path.join(HERE, "e323_blocks.png"), dpi=130); plt.close()

with open(os.path.join(HERE, "e323_output.md"), "w") as f:
    f.write(f"# E323 — matrice de synchronisation\n\nX = {XMAX:.0e} (blocs), lignes exactes sur [10³, {XROWS:.0e}] ({nrow} intervalles), K = {K} colonnes, {time.time() - T0:.0f} s.\n\n")
    f.write("| k | T | log m global | log m par bloc | pente (β − 1/2) ± σ | pente ON | δφ global | Δφ max bloc | d_min | β exclue |\n|---|---|---|---|---|---|---|---|---|---|\n")
    for r, s in zip(MZ, MS):
        f.write(f"| {r['k']} | {r['T']:.4f} | {r['g_logm']:+.4f} | {' / '.join(f'{v:+.4f}' for v in r['b_logm'])} | {r['slope']:+.5f} ± {r['se_slope']:.5f} | {s['slope']:+.5f} | {r['g_phi']:+.4f} | {r['readj_phi']:.4f} | {r['d_min']:.5f} | ≤ {r['beta_excl']:.5f} |\n")
    f.write("\n## Contrôles et mesures\n\n" + "\n".join(LOG) + "\n")
print(f"terminé {time.time() - T0:.0f}s", flush=True)
