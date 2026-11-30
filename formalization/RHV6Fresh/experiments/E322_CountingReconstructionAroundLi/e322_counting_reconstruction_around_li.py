#!/usr/bin/env python3
"""E322 — reconstruction du comptage des premiers autour de li(x) : les fréquences lues sur les premiers, ajoutées successivement au
fond, leurs rencontres avec le fond, leurs déplacements, leurs amplitudes, les résidus de reconstruction, et la limite de la
reconstruction collective (auteur, 2026-10-16, vérification de E321 : « les composantes ne doivent pas être analysées comme des courbes
isolées autour de zéro ; elles modifient collectivement la reconstruction du comptage autour de li(x) ; partir de la fonction de Riemann
J(x) = Σ_{p^m ≤ x} 1/m, J = li − Σ_ρ li(x^ρ) − log 2 + ∫_x^∞ dt/(t(t²−1) log t) ; amplitude x^β/(|ρ| log x), dépendance radiale normalisée
x^{β−1/2} ; la vraie expérience part de li, ajoute successivement les contributions des fréquences extraites des premiers, mesure les
rencontres avec le fond, leurs déplacements, les amplitudes et les résidus ; la propriété nulle part dérivable doit être examinée sur la
limite de la reconstruction collective »).

Sens unique : premiers ⟶ J(x) − fond ⟶ fréquences engendrées (trois paramètres libres chacune) ⟶ rencontre de chacune avec le fond,
déplacement, besoin ⟶ position radiale. Aucun zéro fabriqué, aucun OFF à une hauteur de zêta ; les zéros publiés n'entrent qu'après
l'extraction (validation) et comme contrôle de MÉTHODE (contributions exactes à β = 1/2 exact, même pipeline). Le canal J n'est pas
formalisé en Lean (formule explicite de J absente du dépôt) : toute mesure ici est numérique.

Protocole
Q1  J(x) exact par crible (X = 1e8, puissances comptées 1/m), fond F(x) = li(x) − log 2 + Σ_{k≥1} E1(2k log x) (= ∫_x^∞ dt/(t(t²−1) log t)),
    résidu D = J − F = −Σ_ρ li(x^ρ) aux points de continuité ; lu en u = log x, normalisé D̃ = D · u · e^{−u/2} (l'amplitude asymptotique
    d'une contribution est x^β/(|ρ| log x), normalisée x^{β−1/2}/|ρ|). La fonction en escalier J n'est PAS échantillonnée sur la grille
    (une somme de Riemann sur un escalier a une erreur aux sauts, blanche en fréquence, ~1e−4 relatif, qui déplace les phases lues de
    ~5e−3 rad : constaté, corrigé) : on prend sa MOYENNE EXACTE sur chaque cellule de la grille (pas DU = 2e−4 en u), ce qui ramène
    l'erreur à ~1e−8 (vérifié sur la différence avec la somme exacte des 5000 zéros publiés).
Q2  Contribution exacte d'une paire (β, T) : b(u) = −2 Re Ei(ρu), ρ = β + iT (branche de E302 : Re Ei = −Re E1(−z), la constante iπ
    n'affecte pas la partie réelle) ; forme normalisée M(u; β, T) = −2 e^{(β−1/2)u} Re[e^{iTu} S(ρu)/ρ], S(z) = 1 + 1/z + 2/z² + 6/z³ + 24/z⁴
    (vérifié contre scipy.expi) ; modèle SÉPARÉ pour les lectures : m e^{bu} · (−2) Re[e^{iTu} S(ρ_φ u)/ρ_φ] : b lit le BESOIN (enveloppe,
    β_d = 1/2 + b), ρ_φ = β_φ + iT lit la RENCONTRE (phase : positions des zéros de la contribution = rencontres avec le fond li).
Q3  Extraction successive de K = 20 fréquences sur D̃ (pic du spectre de Hann, profil fenêtré L = 4, progression de phase locale ⟹ T̂ et
    phase au centre, inversion de la phase du modèle exact ⟹ β_φ, pente du profil ⟹ b), ajustement non linéaire du modèle séparé (T, b,
    β_φ, m), retrait ; nettoyage mutuel en deux passes (chaque mode relu sur D̃ moins les autres). Lecture après coup : T̂ contre les zéros
    publiés.
Q4  Rencontres avec le fond : zéros de la contribution bande-passée de chaque fréquence (fenêtre de Hann) comparés aux zéros du modèle à
    β = 1/2 et même T : déplacement Δu(c) le long de u (par fenêtre), moyenne et dispersion ; translation log λ̂ = Δu ; même mesure sur le
    contrôle ON (biais de méthode) ; résolution calibrée : ε = |biais| + 3σ_ζ + 3σ_ON, β exclue ≤ 1/2 − ε(T² + 1/4) (`meeting_shift_detects`).
Q5  Amplitudes : besoin b par fréquence (jackknife par décade) contre le contrôle ON ; β exclue par le besoin ≤ 1/2 − ε_b.
Q6  Résidus de reconstruction : RMS de D̃ − Σ_{j≤N} M̂_j pour N = 0..20 (ζ) contre le contrôle ON tronqué aux mêmes N (ce qui reste =
    fréquences plus hautes) ; profil du résidu quand UNE fréquence change sa position radiale (β_j libre sur grille, les autres fixées,
    m par moindres carrés) : minimum et creux pour les six premières fréquences, ζ et contrôle ON ; paquet à paire miroir libre (un seul
    signal) contre témoin ζ(s−δ)ζ(s+δ), δ = 0,1 (canal J du témoin : J_W = Σ (p^{mδ} + p^{−mδ})/m, fond li(x^{1+δ}) + li(x^{1−δ}) − 2 log 2).
Q7  Limite de la reconstruction collective : la limite est J − F elle-même (identité, zéros publiés non nécessaires) ; dérivable en tout
    point qui n'est pas une puissance de premier, dérivée −1/log x + 1/(x(x²−1) log x), sauts 1/m en p^m ; sommes partielles S_N
    (5000 zéros publiés, contrôle) : convergence de S_N vers D en des points de continuité, non-convergence de la série dérivée terme à
    terme S_N′, moyennes de Cesàro, pente maximale de S_N au voisinage d'un premier (Gibbs).
Portée : mesures finies ; ce qui est exclu à chaque fréquence est une position radiale assez basse, jamais une position arbitrairement
proche d'une demi ; la règle quantifiée sur toutes les fréquences a la force de RH (compilé) ; rien n'est démontré ici.
"""
import csv, json, math, os, time
import numpy as np
from scipy.optimize import brentq
from scipy.special import expi, exp1
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(os.path.dirname(HERE), "data")
XMAX = int(float(os.environ.get("E322_X", "1e8")))
K_MODES = int(os.environ.get("E322_K", "20"))
K_CTRL = 6
N_CTRL = int(os.environ.get("E322_NCTRL", "5000"))
LOG = []
PAL = ["#2a78d6", "#eb6834", "#1baf7a", "#eda100", "#e87ba4", "#008300", "#6a51a3", "#8c564b"]


def check(label, cond, detail=""):
    s = f"- {label} : {'PASS' if cond else 'FAIL'} — {detail}"; LOG.append(s); print(s, flush=True)


def note(label, detail):
    s = f"- {label} : MESURE — {detail}"; LOG.append(s); print(s, flush=True)


# ---------------- Q1 : crible, J(x), fond, résidu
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

U0, U1, DU = math.log(1e3), math.log(XMAX), 2e-4
u = np.arange(U0, U1, DU); x = np.exp(u)


def counting_sum(xx, support, weights):
    c = np.cumsum(weights); k = np.searchsorted(support, xx, side="right")
    return np.where(k > 0, c[np.maximum(k - 1, 0)], 0.0)


def cell_avg_counting(uu, support, weights, norm_fn):
    """moyenne exacte sur chaque cellule [u_i − DU/2, u_i + DU/2] de (fonction de comptage × norm) : comptage avant la cellule ×
    norm(u_i) + Σ_{sauts dans la cellule} w·(u_i + DU/2 − log q)/DU · norm(log q) (règle du point milieu sur la partie lisse)."""
    lq = np.log(support); edges = uu - DU / 2
    c = np.cumsum(weights); k = np.searchsorted(lq, edges, side="left")
    before = np.where(k > 0, c[np.maximum(k - 1, 0)], 0.0) * norm_fn(uu)
    idx = np.floor((lq - uu[0]) / DU + 0.5).astype(int); ok = (idx >= 0) & (idx < len(uu))
    frac = (uu[idx[ok]] + DU / 2 - lq[ok]) / DU
    inside = np.bincount(idx[ok], weights=weights[ok] * frac * norm_fn(lq[ok]), minlength=len(uu))
    return before + inside


def tail_integral(uu, K=14):
    return sum(exp1(2 * k * uu) for k in range(1, K + 1))


NORMF = lambda v: v * np.exp(-v / 2)
NORM = NORMF(u)
J = counting_sum(x, pp, wJ)                       # valeur ponctuelle (figures)
F = expi(u) - math.log(2) + tail_integral(u)
D = J - F
Dn = cell_avg_counting(u, pp, wJ, NORMF) - F * NORM   # résidu normalisé, escalier moyenné exactement par cellule
from scipy.integrate import quad
check("Q1 fond : Σ_k E1(2k log x) = ∫_x^∞ dt/(t(t²−1) log t) (x = 10³, écart absolu < 1e−10 ; la valeur vaut 6,8·10⁻⁸)",
      abs(tail_integral(np.array([math.log(1e3)]))[0] - quad(lambda t: 1 / (t * (t * t - 1) * math.log(t)), 1e3, np.inf)[0]) < 1e-10,
      f"{tail_integral(np.array([math.log(1e3)]))[0]:.6e}")

# ---------------- Q2 : contribution exacte et modèle séparé
def S_asym(z):
    return 1 + 1 / z + 2 / z ** 2 + 6 / z ** 3 + 24 / z ** 4


def mode_split(uu, T, b, beta_phi, m, phi=0.0):
    """modèle séparé : m e^{bu} · (−2) Re[e^{i(Tu + φ)} S(ρ_φ u)/ρ_φ] ; b = besoin, ρ_φ = β_φ + iT (forme exacte de la phase),
    φ = décalage de phase libre par rapport à la forme exacte à β_φ (lu ensuite comme une position radiale par inversion)."""
    rho = complex(beta_phi, T)
    return m * np.exp(b * uu) * (-2.0) * np.real(np.exp(1j * (T * uu + phi)) * S_asym(rho * uu) / rho)


def mode_exact(uu, T, beta, m=1.0):
    return mode_split(uu, T, beta - 0.5, beta, m)


uu_t = u[u >= math.log(1e3)]
rho_t = complex(0.5, 14.134725141734693)
ex = -2 * np.real(expi(rho_t * uu_t)) * uu_t * np.exp(-uu_t / 2)
check("Q2 forme normalisée M(u; β, T) = −2 e^{(β−1/2)u} Re[e^{iTu} S(ρu)/ρ] contre −2 Re Ei(ρu)·u e^{−u/2} (scipy.expi, écart relatif < 1e−7, u ≥ log 10³)",
      float(np.max(np.abs(ex - mode_exact(uu_t, 14.134725141734693, 0.5)))) < 1e-7 * float(np.max(np.abs(ex))),
      f"écart max {float(np.max(np.abs(ex - mode_exact(uu_t, 14.134725141734693, 0.5)))):.1e}")


def phase_template(beta, T, uc):
    """phase constante φ du modèle normalisé écrit 2A cos(Tu + φ) au centre uc : φ = arg(S(ρ uc)/ρ) + π."""
    rho = complex(beta, T)
    return math.pi + float(np.angle(S_asym(rho * uc) / rho))


def wrap_to(th, ref):
    k = round((th - ref) / math.pi)
    return th - k * math.pi


def beta_from_phase(phi_c, T, uc):
    """β telle que la phase exacte au centre vaille φ_c (mod π) ; φ_c est la phase totale (forme à β = 1/2 + décalage φ)."""
    ref = phase_template(0.5, T, uc); thw = wrap_to(phi_c, ref)
    f = lambda b: phase_template(b, T, uc) - thw
    lo, hi = 1e-4, 1 - 1e-4
    if f(lo) * f(hi) > 0:
        return float("nan")
    return float(brentq(f, lo, hi))


def dphase_dbeta(T, uc, beta=0.5, h=1e-4):
    return (phase_template(beta + h, T, uc) - phase_template(beta - h, T, uc)) / (2 * h)


# ---------------- outils d'extraction (E321)
SUB = 5
Tgrid = np.arange(5.0, 100.0, 0.01)
L_WIN = 4.0
CENTERS = np.arange(math.log(1e3) + L_WIN / 2, U1 - L_WIN / 2, 0.05)
UC = float(CENTERS.mean())


def spectrum(sig, uu, u0, u1):
    us, ss = uu[::SUB], sig[::SUB]
    w = 0.5 * (1 - np.cos(2 * math.pi * (us - u0) / (u1 - u0)))
    spec = np.empty(len(Tgrid))
    for i in range(0, len(Tgrid), 100):
        E = np.exp(-1j * np.outer(Tgrid[i:i + 100], us))
        spec[i:i + 100] = np.abs(E @ (ss * w)) * DU * SUB
    return spec


def pick_peak(spec, excluded):
    mask = np.ones(len(Tgrid), bool)
    for Te in excluded:
        mask &= np.abs(Tgrid - Te) > 0.5
    sp = np.where(mask, spec, -1.0)
    iT = int(np.argmax(sp)); T_hat = float(Tgrid[iT])
    if 0 < iT < len(Tgrid) - 1 and mask[iT - 1] and mask[iT + 1]:
        y0, y1, y2 = spec[iT - 1], spec[iT], spec[iT + 1]
        den = y0 - 2 * y1 + y2
        if den != 0:
            T_hat += 0.01 * 0.5 * (y0 - y2) / den
    return T_hat, float(spec[iT])


HALF = int(round(L_WIN / 2 / DU))
SGRID = np.arange(-HALF, HALF + 1) * DU
HANN = 0.5 * (1 + np.cos(math.pi * SGRID / (L_WIN / 2)))
HN = np.trapezoid(HANN, SGRID)


def amplitude_profile(sig, uu, T, centers):
    out = np.empty(len(centers), complex)
    for j, c in enumerate(centers):
        k = int(round((c - uu[0]) / DU))
        seg = sig[k - HALF:k + HALF + 1]
        out[j] = np.trapezoid(seg * HANN * np.exp(-1j * T * (c + SGRID)), SGRID) / HN
    return out


def slope_with_jackknife(cc, y, width=math.log(10)):
    b, k = np.polyfit(cc, y, 1)
    blocks = np.floor((cc - cc[0]) / width).astype(int); ids = np.unique(blocks)
    bs = np.array([np.polyfit(cc[blocks != bid], y[blocks != bid], 1)[0] for bid in ids]); n = len(ids)
    se = math.sqrt((n - 1) / n * np.sum((bs - bs.mean()) ** 2)) if n > 1 else float("nan")
    return float(b), float(k), float(se)


def local_phase_reading(prof, centers, T_hat):
    psi = np.unwrap(np.angle(prof)); uc = float(centers.mean())
    A = np.stack([np.ones_like(centers), centers - uc], 1)
    sol, *_ = np.linalg.lstsq(A, psi, rcond=None)
    phi_c, dT = float(sol[0]), float(sol[1])
    r = psi - A @ sol; s2 = float(np.sum(r ** 2) / max(len(psi) - 2, 1))
    cov = np.linalg.inv(A.T @ A) * s2
    return T_hat + dT, phi_c, math.sqrt(cov[0, 0]), math.sqrt(cov[1, 1]), uc, psi


def read_mode(sig, uu, T_start, m=None, label="", k=0, verbose=True):
    """lecture DIFFÉRENTIELLE d'un mode contre le modèle exact de ligne (β = 1/2, même T, même besoin) : profils fenêtrés de Hann de
    la courbe et du modèle ; la différence des phases locales progresse comme (T_vrai − T)·(u − u_c) + δφ (⟹ fréquence corrigée et
    décalage de phase au centre, lu comme déplacement des rencontres Δu = −δφ/T et comme position radiale par inversion de la phase
    exacte) ; la différence des log-enveloppes progresse comme (b_vrai − b)·u (⟹ besoin) ; amplitude m par moindres carrés linéaires.
    Aucun ajustement non linéaire sur l'horizon entier (sur ce canal, où les fréquences non modélisées ont l'amplitude du mode lu, il
    déplace T de ~1e−2 par interférence ; les lectures fenêtrées de Hann y sont protégées)."""
    T, b = T_start, 0.0
    for it in range(4):
        tmpl = mode_split(uu, T, b, 0.5, 1.0)
        pd = amplitude_profile(sig, uu, T, CENTERS); pt = amplitude_profile(tmpl, uu, T, CENTERS)
        dpsi = np.unwrap(np.angle(pd * np.conj(pt)))
        A = np.stack([np.ones_like(CENTERS), CENTERS - UC], 1)
        sol, *_ = np.linalg.lstsq(A, dpsi, rcond=None)
        r = dpsi - A @ sol; s2 = float(np.sum(r ** 2) / max(len(dpsi) - 2, 1)); cov = np.linalg.inv(A.T @ A) * s2
        dphi_c, dT = float(sol[0]), float(sol[1]); sig_dphi, sig_dT = math.sqrt(cov[0, 0]), math.sqrt(cov[1, 1])
        T += dT
        lr = np.log(np.abs(pd)) - np.log(np.abs(pt))
        db, _, se_b = slope_with_jackknife(CENTERS, lr); b = min(max(b + db, -0.45), 0.45)
    tmpl = mode_split(uu, T, b, 0.5, 1.0)
    pd = amplitude_profile(sig, uu, T, CENTERS); pt = amplitude_profile(tmpl, uu, T, CENTERS)
    dpsi_w = np.array([wrap_to(v, 0.0) for v in np.angle(pd * np.conj(pt))])   # décalage par fenêtre, signe du mode libre (mod π)
    dphi_c = float(np.median(dpsi_w)) if abs(dphi_c) > math.pi / 2 else dphi_c
    dphi_c = wrap_to(dphi_c, 0.0)
    base = mode_split(uu, T, b, 0.5, 1.0, dphi_c); m_f = float(np.dot(base, sig) / np.dot(base, base))
    phi_f = dphi_c
    if m_f < 0:
        m_f = -m_f; phi_f = wrap_to(phi_f + math.pi, 0.0)
    du_meet = -dpsi_w / T                              # Δu > 0 : rencontre plus loin que la ligne (λ > 1, en dessous d'une demi)
    blocks = np.floor((CENTERS - CENTERS[0]) / math.log(10)).astype(int); ids = np.unique(blocks)
    means = np.array([du_meet[blocks != bid].mean() for bid in ids]); n = len(ids)
    sig_du = math.sqrt((n - 1) / n * np.sum((means - means.mean()) ** 2)) if n > 1 else float("nan")
    sig_phi = max(sig_dphi, sig_du * T)
    bphi = beta_from_phase(phase_template(0.5, T, UC) + dphi_c, T, UC)
    out = dict(k=k, T_hat=T_start, T_corr=T, sig_dT=sig_dT, uc=UC, b=b, se=se_b, beta_phi=bphi, dphi=dphi_c, phi_f=phi_f,
               sig_phi=sig_phi, T_f=T, b_f=b, beta_phi_f=bphi, m_f=m_f, sig_T_f=sig_dT, sig_b_f=se_b,
               sig_beta_phi=sig_phi / abs(dphase_dbeta(T, UC)), sig_b=se_b,
               log_lambda=float(du_meet.mean()), sig_log_lambda=max(sig_du, sig_phi / T), du_meet=du_meet.tolist(),
               amp=m_f * 2 / abs(complex(0.5, T)))
    if verbose:
        print(f"[{label}] mode {k}: T={T:.4f}±{sig_dT:.4f} b={b:+.4f}±{se_b:.4f} δφ={dphi_c:+.4f}±{sig_phi:.4f} β_φ={bphi:.4f}±{out['sig_beta_phi']:.4f} "
              f"m={m_f:.3f} Δu_rencontre={out['log_lambda']:+.1e}±{out['sig_log_lambda']:.1e}  {time.time() - T0:.0f}s", flush=True)
    return out


def extract(sig, uu, label, K, verbose=True):
    res = sig.copy(); modes = []
    for k in range(1, K + 1):
        spec = spectrum(res, uu, uu[0], uu[-1])
        T_hat, peak = pick_peak(spec, [m["T_hat"] for m in modes])
        m = read_mode(res, uu, T_hat, label=label, k=k, verbose=verbose); m["peak"] = peak
        res = res - fitted(uu, m)
        m["rms_after"] = float(np.sqrt(np.mean(res[uu >= math.log(1e3)] ** 2)))
        modes.append(m)
    return modes, res


def fitted(uu, m):
    return mode_split(uu, m["T_f"], m["b_f"], 0.5, m["m_f"], m["phi_f"])


def mutual_cleaning(sig, uu, modes, label, passes=2, verbose=True):
    for it in range(passes):
        total = sum(fitted(uu, m) for m in modes)
        for i, m in enumerate(modes):
            clean = sig - (total - fitted(uu, m))
            new = read_mode(clean, uu, m["T_f"], label=f"{label} nettoyé" if it == passes - 1 else f"{label} passe {it + 1}", k=m["k"],
                            verbose=(verbose and it == passes - 1))
            new["T_hat"] = m["T_hat"]; new["peak"] = m["peak"]; new["rms_after"] = m["rms_after"]; modes[i] = new
    total = sum(fitted(uu, m) for m in modes)
    return sig - total


def pair_packet(uu, T, beta, m):
    return mode_exact(uu, T, beta, m) + mode_exact(uu, T, 1 - beta, m)


def fit_pair_grid(sig, uu, T):
    best = None; rms_half = None
    sel = uu >= math.log(1e3)
    for beta in np.arange(0.30, 0.7001, 0.005):
        base = pair_packet(uu, T, beta, 1.0)[sel]
        m = float(np.dot(base, sig[sel]) / np.dot(base, base))
        rms = float(np.sqrt(np.mean((sig[sel] - m * base) ** 2)))
        if abs(beta - 0.5) < 1e-9:
            rms_half = rms
        if best is None or rms < best[2]:
            best = (float(beta), m, rms)
    return best[0], best[1], (rms_half - best[2]) / rms_half, rms_half, best[2]


def single_profile(sig, uu, T, grid):
    """profil du résidu quand UNE fréquence change sa position radiale : RMS(β) du résidu sig − m(β) M(u; β, T), m par moindres carrés."""
    sel = uu >= math.log(1e3); out = []
    for beta in grid:
        base = mode_exact(uu, T, beta)[sel]
        m = float(np.dot(base, sig[sel]) / np.dot(base, base))
        out.append(float(np.sqrt(np.mean((sig[sel] - m * base) ** 2))))
    return np.array(out)


# ================= Q3 : extraction et nettoyage sur ζ
modes, res_final = extract(Dn, u, "ζ", K_MODES)
print("nettoyage mutuel (deux passes)…", flush=True)
res_clean = mutual_cleaning(Dn, u, modes, "ζ")
SEL = u >= math.log(1e3)
for m in modes:
    tot = sum(fitted(u, mm) for mm in modes if mm is not m)
    clean = Dn - tot
    bp, mp, gain, rms_half, rms_best = fit_pair_grid(clean, u, m["T_f"])
    m.update(pair_beta=bp, pair_d=abs(bp - 0.5), pair_m=mp, pair_gain=gain, single_rms=rms_half, pair_rms=rms_best)

# ================= contrôle ON : contributions exactes des 300 zéros publiés à β = 1/2 exact, même pipeline
TS = np.loadtxt(os.path.join(DATA, "odlyzko_zeros1_first5000.txt"))
RS = np.zeros_like(u)
for Tj in TS[:N_CTRL]:
    RS += mode_exact(u, float(Tj), 0.5)
modesS, resS = extract(RS, u, "contrôle ON", K_MODES, verbose=False)
resS_clean = mutual_cleaning(RS, u, modesS, "contrôle ON", verbose=True)
for m in modesS:
    tot = sum(fitted(u, mm) for mm in modesS if mm is not m)
    bp, mp, gain, rms_half, rms_best = fit_pair_grid(RS - tot, u, m["T_f"])
    m.update(pair_beta=bp, pair_d=abs(bp - 0.5), pair_m=mp, pair_gain=gain)
# plancher de résolution : part de ζ absente du contrôle (zéros au-delà du N_CTRL-ième, exacte : D̃ − Σ contrôle), projetée à chaque
# fréquence et rapportée au mode lu (fuite de la queue sur la rencontre et sur le besoin)
DELTA_TAIL = Dn - RS
check(f"Q1 : la différence entre la courbe des premiers et la somme exacte des {N_CTRL} zéros publiés ne projette sur aucune des vingt fréquences à plus de 1e−4 du mode lu (repliement de l'escalier supprimé ; échantillonnée, la différence projetait à ~2e−3)",
      all(float(np.mean(np.abs(amplitude_profile(DELTA_TAIL, u, m["T_f"], CENTERS)))) / float(np.mean(np.abs(amplitude_profile(fitted(u, m), u, m["T_f"], CENTERS)))) < 1e-4 for m in modes),
      " ; ".join(f"k={m['k']}: {float(np.mean(np.abs(amplitude_profile(DELTA_TAIL, u, m['T_f'], CENTERS)))) / float(np.mean(np.abs(amplitude_profile(fitted(u, m), u, m['T_f'], CENTERS)))):.1e}" for m in modes))
for m in modes:
    m["tail_ratio"] = float(np.mean(np.abs(amplitude_profile(DELTA_TAIL, u, m["T_f"], CENTERS)))) / float(np.mean(np.abs(amplitude_profile(fitted(u, m), u, m["T_f"], CENTERS))))
    j = int(np.argmin([abs(ms["T_f"] - m["T_f"]) for ms in modesS])); ms = modesS[j]; m["ctrl"] = j
    m["syn_T"] = ms["T_f"]; m["syn_log_lambda"] = ms["log_lambda"]; m["syn_sig_log_lambda"] = ms["sig_log_lambda"]
    m["syn_b"] = ms["b_f"]; m["syn_sig_b"] = ms["sig_b"]; m["syn_pair_d"] = ms["pair_d"]; m["syn_beta_phi"] = ms["beta_phi_f"]
    m["syn_dphi"] = ms["dphi"]; m["syn_sig_phi"] = ms["sig_phi"]
    m["eps_lambda"] = abs(ms["log_lambda"]) + 3 * m["sig_log_lambda"] + 3 * ms["sig_log_lambda"] + m["tail_ratio"] / m["T_f"]
    m["eps_b"] = abs(ms["b_f"]) + 3 * m["sig_b"] + 3 * ms["sig_b"] + m["tail_ratio"]
    m["beta_excluded_meeting"] = 0.5 - m["eps_lambda"] * (m["T_f"] ** 2 + 0.25)
    m["beta_excluded_need"] = 0.5 - m["eps_b"]
    j = int(np.argmin(np.abs(TS - m["T_f"]))); m["T_control"] = float(TS[j]); m["rank_control"] = j + 1; m["dT"] = m["T_f"] - m["T_control"]

note("Q3 nettoyage mutuel : RMS du résidu normalisé (u ≥ log 10³) après extraction successive puis après nettoyage ; contrôle ON idem",
     f"ζ {float(np.sqrt(np.mean(res_final[SEL] ** 2))):.5f} → {float(np.sqrt(np.mean(res_clean[SEL] ** 2))):.5f} ; "
     f"ON {float(np.sqrt(np.mean(resS[SEL] ** 2))):.5f} → {float(np.sqrt(np.mean(resS_clean[SEL] ** 2))):.5f}")
check("Q3 : les vingt fréquences engendrées depuis les seuls premiers (canal J autour de li) sont des hauteurs de zêta (|ΔT| < 0,05), rangs distincts",
      all(abs(m["dT"]) < 0.05 for m in modes) and len({m["rank_control"] for m in modes}) == len(modes),
      "rangs " + ", ".join(str(m["rank_control"]) for m in modes) + f" ; |ΔT| max {max(abs(m['dT']) for m in modes):.4f}")
check("Q4 rencontres avec le fond : déplacement Δu des rencontres de chaque fréquence (zéros de la contribution bande-passée contre le modèle de ligne) égal à celui du contrôle ON (|Δu_ζ − Δu_ON| ≤ 3σ_ζ + 3σ_ON)",
      all(abs(m["log_lambda"] - m["syn_log_lambda"]) <= 3 * m["sig_log_lambda"] + 3 * m["syn_sig_log_lambda"] for m in modes),
      " ; ".join(f"k={m['k']}: ζ {m['log_lambda']:+.1e}±{m['sig_log_lambda']:.1e} / ON {m['syn_log_lambda']:+.1e}±{m['syn_sig_log_lambda']:.1e}" for m in modes))
check("Q4 : aucune fréquence engendrée n'a de rencontre déplacée au-delà de la résolution calibrée (|Δu_ζ| ≤ ε_λ) ; β exclue par la rencontre",
      all(abs(m["log_lambda"]) <= m["eps_lambda"] for m in modes),
      " ; ".join(f"k={m['k']}: Δu={m['log_lambda']:+.1e}, ε={m['eps_lambda']:.1e}, β ≤ {m['beta_excluded_meeting']:.5f} exclue" for m in modes))
check("Q4 décalage de phase de la rencontre au centre, ζ contre contrôle ON : |δφ_ζ − δφ_ON| ≤ 3σ_ζ + 3σ_ON à chaque fréquence ; β lue par inversion de la phase exacte (nan : décalage hors du domaine β ∈ ]0, 1[, lecture grossière en 1/T²)",
      all(abs(m["dphi"] - m["syn_dphi"]) <= 3 * m["sig_phi"] + 3 * m["syn_sig_phi"] for m in modes),
      " ; ".join(f"k={m['k']}: δφ ζ {m['dphi']:+.1e} / ON {m['syn_dphi']:+.1e} ; β_φ ζ {m['beta_phi_f']:.4f} / ON {m['syn_beta_phi']:.4f} (σ {m['sig_beta_phi']:.4f})" for m in modes))
check("Q5 amplitudes : pente du besoin b (dépendance radiale normalisée x^{β−1/2}) égale à celle du contrôle ON (|b_ζ − b_ON| ≤ 3σ_ζ + 3σ_ON + 0,003)",
      all(abs(m["b_f"] - m["syn_b"]) <= 3 * m["sig_b"] + 3 * m["syn_sig_b"] + 0.003 for m in modes),
      " ; ".join(f"k={m['k']}: b_ζ={m['b_f']:+.4f}±{m['sig_b']:.4f} / b_ON={m['syn_b']:+.4f}" for m in modes))
check("Q4/Q5 verrou du couple : |β_φ − β_d| ≤ 3σ_φ + 3σ_b + biais ON aux fréquences où la rencontre est inversible (la rencontre lit β avec une sensibilité en 1/T², le besoin en 1 : la rencontre est la lecture grossière)",
      all(math.isnan(m["beta_phi_f"]) or abs(m["beta_phi_f"] - (0.5 + m["b_f"])) <= 3 * m["sig_beta_phi"] + 3 * m["sig_b"] + abs(m["syn_beta_phi"] - 0.5) + abs(m["syn_b"]) for m in modes),
      " ; ".join(f"k={m['k']}: {abs(m['beta_phi_f'] - 0.5 - m['b_f']):.4f}" for m in modes))
check("Q6 un seul signal par fréquence : paquet à paire miroir libre (grille) sans gain de résidu (< 0,3 %) et d̂ égal au contrôle ON à 0,03 près (le paquet est pair en d : plat près de 1/2)",
      all(m["pair_gain"] < 0.003 and abs(m["pair_d"] - m["syn_pair_d"]) <= 0.03 for m in modes),
      " ; ".join(f"k={m['k']}: d̂={m['pair_d']:.3f}, gain {100 * m['pair_gain']:+.2f}% (ON d̂={m['syn_pair_d']:.3f})" for m in modes))
note("Q4/Q5 résolution calibrée par fréquence : β EXCLUE par la rencontre (≤ 1/2 − ε_λ(T² + 1/4)) et par le besoin (≤ 1/2 − ε_b) ; rien au-dessus",
     " ; ".join(f"k={m['k']}: rencontre β ≤ {m['beta_excluded_meeting']:.5f}, besoin β ≤ {m['beta_excluded_need']:.5f}" for m in modes))

# ================= Q6 : résidus de reconstruction, ajout successif des fréquences au fond
def successive_rms(sig, mlist):
    out = [float(np.sqrt(np.mean(sig[SEL] ** 2)))]; acc = np.zeros_like(sig)
    for m in mlist:
        acc = acc + fitted(u, m); out.append(float(np.sqrt(np.mean((sig - acc)[SEL] ** 2))))
    return out


rms_z = successive_rms(Dn, modes); rms_s = successive_rms(RS, modesS)
# même quantité avec les contributions EXACTES du contrôle (sans extraction) : ce qui reste = zéros au-delà de N
rms_exact = [float(np.sqrt(np.mean((RS - sum(mode_exact(u, float(Tj), 0.5) for Tj in TS[:N]))[SEL] ** 2))) if N else rms_s[0]
             for N in range(0, K_MODES + 1)]
note("Q6 résidu de reconstruction (RMS normalisé, u ≥ log 10³) après ajout successif des N fréquences au fond li : ζ / contrôle ON (même pipeline) / contrôle ON (termes exacts)",
     " ; ".join(f"N={N}: {rms_z[N]:.4f} / {rms_s[N]:.4f} / {rms_exact[N]:.4f}" for N in range(0, K_MODES + 1)))
ratio = [rms_z[N] / rms_s[N] for N in range(0, K_MODES + 1)]
note(f"Q6 rapport des résidus ζ / contrôle ON après N fréquences (la part de ζ absente du contrôle : zéros au-delà du {N_CTRL}e, RMS {float(np.sqrt(np.mean(DELTA_TAIL[SEL] ** 2))):.4f})",
     " ; ".join(f"N={N}: {ratio[N]:.3f}" for N in range(0, K_MODES + 1)))
BGRID = np.arange(0.30, 0.7001, 0.005)
profiles = {}
for m in modes[:6]:
    tot = sum(fitted(u, mm) for mm in modes if mm is not m)
    profiles[m["k"]] = single_profile(Dn - tot, u, m["T_f"], BGRID)
profilesS = {}
for m in modes[:6]:
    ms = modesS[m["ctrl"]]
    tot = sum(fitted(u, mm) for mm in modesS if mm is not ms)
    profilesS[m["k"]] = single_profile(RS - tot, u, ms["T_f"], BGRID)
prof_rows = []
for m in modes[:6]:
    pz, ps = profiles[m["k"]], profilesS[m["k"]]
    bmin_z = float(BGRID[int(np.argmin(pz))]); bmin_s = float(BGRID[int(np.argmin(ps))])
    i_half = int(np.argmin(np.abs(BGRID - 0.5)))
    # contraste : surcroît de résidu (en quadrature, rapporté au plancher) imposé par un changement de la position radiale de cette seule fréquence
    def contrast(prof, beta):
        i = int(np.argmin(np.abs(BGRID - beta))); return float(math.sqrt(max(prof[i] ** 2 - prof.min() ** 2, 0.0)) / prof.min())
    prof_rows.append(dict(k=m["k"], T=m["T_f"], beta_min_zeta=bmin_z, beta_min_on=bmin_s, rms_half_zeta=float(pz[i_half]),
                          rms_half_on=float(ps[i_half]), c040=contrast(pz, 0.40), c045=contrast(pz, 0.45), c055=contrast(pz, 0.55),
                          c060=contrast(pz, 0.60), c040_on=contrast(ps, 0.40), c060_on=contrast(ps, 0.60)))
note("Q6 profil du résidu quand UNE fréquence change sa position radiale (autres fixées, m libre) : β du minimum ζ / ON ; surcroît de résidu (quadrature, relatif au plancher) à β = 0,40 / 0,45 / 0,55 / 0,60 (ζ) et à 0,40 / 0,60 (ON)",
     " ; ".join(f"k={r['k']}: min {r['beta_min_zeta']:.3f} / {r['beta_min_on']:.3f} ; {r['c040']:.3f} / {r['c045']:.3f} / {r['c055']:.3f} / {r['c060']:.3f} (ON {r['c040_on']:.3f} / {r['c060_on']:.3f})"
                for r in prof_rows))
check("Q6 : pour les six premières fréquences le minimum du résidu de reconstruction est à la même position radiale que sur le contrôle ON (|β_min(ζ) − β_min(ON)| ≤ 0,01) et à 1/2 à 0,02 près",
      all(abs(r["beta_min_zeta"] - r["beta_min_on"]) <= 0.0101 and abs(r["beta_min_zeta"] - 0.5) <= 0.0201 for r in prof_rows), "")

# ================= témoin ζ(s−δ)ζ(s+δ) sur le canal J
DELTA = 0.1
FW = expi((1 + DELTA) * u) + expi((1 - DELTA) * u) - 2 * math.log(2)
DWn = cell_avg_counting(u, pp, wJ * (pp ** DELTA + pp ** (-DELTA)), NORMF) - FW * NORM
modesW, _ = extract(DWn, u, "témoin δ=0,1", K_CTRL, verbose=False)
mutual_cleaning(DWn, u, modesW, "témoin", verbose=False)
for m in modesW:
    tot = sum(fitted(u, mm) for mm in modesW if mm is not m)
    bp, mp, gain, rms_half, rms_best = fit_pair_grid(DWn - tot, u, m["T_f"])
    m.update(pair_beta=bp, pair_d=abs(bp - 0.5), pair_m=mp, pair_gain=gain)
check("Q6 témoin ζ(s−δ)ζ(s+δ), δ = 0,1, canal J : deux signaux par fréquence lus (d̂ ≥ 0,05 à chaque fréquence, gain ≥ 0,3 % aux deux premières) et besoin lu b > 0,05",
      all(m["pair_d"] >= 0.05 and m["b_f"] > 0.05 for m in modesW) and all(m["pair_gain"] >= 0.003 for m in modesW[:2]),
      " ; ".join(f"T={m['T_f']:.3f}: d̂={m['pair_d']:.3f}, gain {100 * m['pair_gain']:+.1f}%, b={m['b_f']:+.3f}" for m in modesW))

# ================= Q7 : limite de la reconstruction collective
# la limite est D = J − F : différentiable hors des puissances de premiers (J' = 0), dérivée −1/log x + 1/(x(x²−1) log x), sauts 1/m en p^m
def S_N(xx, N):
    uu = math.log(xx); return sum(-2 * np.real(expi(complex(0.5, float(Tj)) * uu)) for Tj in TS[:N])


def S_N_prime(xx, N):
    uu = math.log(xx); return sum(-2 * np.real(xx ** complex(-0.5, float(Tj))) / uu for Tj in TS[:N])  # d/dx[−2 Re li(x^ρ)] = −2 Re(x^{ρ−1})/log x


def D_at(xx):
    return float(counting_sum(np.array([xx]), pp, wJ)[0] - (expi(math.log(xx)) - math.log(2) + tail_integral(np.array([math.log(xx)]))[0]))


def D_prime(xx):
    return -1 / math.log(xx) + 1 / (xx * (xx * xx - 1) * math.log(xx))


q7 = []
for xx in (1000.5, 10000.5, 100000.5):
    rows = []
    cum = 0.0
    partial_derivs = []
    for N in (10, 100, 1000, 5000):
        sN = S_N(xx, N); dN = S_N_prime(xx, N)
        rows.append((N, sN - D_at(xx), dN - D_prime(xx)))
    # moyenne de Cesàro de S_n′ jusqu'à 5000 (incrémentale)
    uu = math.log(xx)
    terms = np.array([-2 * np.real(xx ** complex(-0.5, float(Tj))) / uu for Tj in TS[:5000]])
    parts = np.cumsum(terms); cesaro_d = float(np.mean(parts))
    terms_s = np.array([-2 * np.real(expi(complex(0.5, float(Tj)) * uu)) for Tj in TS[:5000]])
    parts_s = np.cumsum(terms_s); cesaro_s = float(np.mean(parts_s[1000:]))
    q7.append(dict(x=xx, rows=rows, cesaro_s=cesaro_s - D_at(xx), cesaro_d=cesaro_d - D_prime(xx), term_mod=2 * xx ** -0.5 / uu,
                   dmax=float(np.max(np.abs(parts[100:] - D_prime(xx)))), dmin=float(np.min(np.abs(parts[100:] - D_prime(xx))))))
note("Q7 limite : en un point de continuité x, écart S_N(x) − D(x) (série) et S_N′(x) − D′(x) (série dérivée terme à terme) pour N = 10, 100, 1000, 5000 ; "
     "Cesàro de S_n (1000 < n ≤ 5000) − D ; module constant des termes dérivés 2x^{−1/2}/log x ; Cesàro de S_n′ − D′ ; max / min de |S_n′ − D′| pour 100 < n ≤ 5000",
     " || ".join(f"x={q['x']:.1f}: " + " ; ".join(f"N={N}: {a:+.4f} / {b:+.3f}" for N, a, b in q["rows"]) +
                 f" ; Cesàro S {q['cesaro_s']:+.4f} ; |terme′| {q['term_mod']:.4f} ; Cesàro S′ {q['cesaro_d']:+.4f} ; |S′−D′| ∈ [{q['dmin']:.3f}, {q['dmax']:.3f}]"
                 for q in q7))
check("Q7 : la série S_N(x) converge (au sens de Cesàro, 1000 < n ≤ 5000) vers la limite D(x) = J(x) − F(x) en des points de continuité (|Cesàro − D| < 0,05 aux trois abscisses ; la convergence simple est lente, écarts à N = 5000 affichés)",
      all(abs(q["cesaro_s"]) < 0.05 for q in q7), "")
check("Q7 : la série dérivée terme à terme ne converge pas (ses termes ont le module constant 2x^{−1/2}/log x, ils ne tendent pas vers 0) alors que la limite est dérivable en ces points : |S_n′ − D′| oscille sans tendre vers 0 (max sur 100 < n ≤ 5000 supérieur à 5 fois le module d'un terme aux trois abscisses)",
      all(q["dmax"] > 5 * q["term_mod"] for q in q7), "")
# pente maximale de S_N au voisinage du premier 1009 (Gibbs) : croît avec N ; la limite y a un saut de 1 et une pente −1/log x ailleurs
xs = np.linspace(1008.0, 1010.0, 2001)
gibbs = []
for N in (10, 100, 1000, 5000):
    vals = sum(-2 * np.real(expi(complex(0.5, float(Tj)) * np.log(xs))) for Tj in TS[:N])
    gibbs.append((N, float(np.max(np.abs(np.gradient(vals, xs)))), float(TS[N - 1] / (math.pi * 1009))))
note("Q7 pente maximale |S_N′| sur [1008, 1010] (premier 1009 : saut 1 de la limite) pour N = 10, 100, 1000, 5000, contre la prédiction de Landau au premier "
     "S_N′(p) ≈ T_N/(πp) (Σ_{γ≤T} p^ρ ≈ −(T/2π) log p) ; pente de la limite hors du saut −1/log x ≈ " f"{-1 / math.log(1009):.3f}",
     " ; ".join(f"N={N}: {g:.3f} (Landau {l:.3f})" for N, g, l in gibbs))
check("Q7 : la pente maximale des sommes partielles au voisinage d'un premier croît avec N (les sommes partielles tendent vers un saut, la limite n'est pas nulle part dérivable : elle est dérivable hors des puissances de premiers)",
      all(gibbs[i + 1][1] > gibbs[i][1] for i in range(len(gibbs) - 1)), "")
check("Q7 : à N = 5000 la pente au premier 1009 est celle de Landau à 25 % près (croissance linéaire en T_N : la limite y a un saut, pas une non-dérivabilité diffuse)",
      abs(gibbs[-1][1] - gibbs[-1][2]) <= 0.25 * gibbs[-1][2], f"{gibbs[-1][1]:.3f} contre {gibbs[-1][2]:.3f}")

# ================= sorties
with open(os.path.join(HERE, "e322_modes.csv"), "w", newline="") as f:
    keys = ["k", "T_f", "sig_T_f", "b_f", "sig_b", "phi_f", "sig_phi", "beta_phi_f", "sig_beta_phi", "log_lambda", "sig_log_lambda", "tail_ratio", "pair_beta",
            "pair_d", "pair_gain", "amp", "rms_after", "T_control", "rank_control", "dT", "syn_T", "syn_log_lambda", "syn_sig_log_lambda",
            "syn_b", "syn_sig_b", "syn_beta_phi", "syn_pair_d", "eps_lambda", "eps_b", "beta_excluded_meeting", "beta_excluded_need"]
    w = csv.DictWriter(f, fieldnames=keys, extrasaction="ignore"); w.writeheader()
    for m in modes:
        w.writerow({k: m.get(k) for k in keys})
with open(os.path.join(HERE, "e322_profiles.csv"), "w", newline="") as f:
    w = csv.writer(f); w.writerow(["beta"] + [f"zeta_k{r['k']}" for r in prof_rows] + [f"on_k{r['k']}" for r in prof_rows])
    for i, b in enumerate(BGRID):
        w.writerow([f"{b:.3f}"] + [f"{profiles[r['k']][i]:.6f}" for r in prof_rows] + [f"{profilesS[r['k']][i]:.6f}" for r in prof_rows])
with open(os.path.join(HERE, "e322_metrics.json"), "w") as f:
    json.dump(dict(X=XMAX, K=K_MODES, seconds=time.time() - T0, modes=modes, control_on=modesS, witness=modesW, rms_successive=dict(zeta=rms_z, on=rms_s, on_exact=rms_exact),
                   profiles=prof_rows, limit=q7, gibbs=gibbs), f, indent=1,
              default=lambda o: float(o) if not isinstance(o, complex) else [o.real, o.imag])

# figures
# 1. reconstruction autour de li : J, F, F + Σ b_j pour N = 1, 3, 20 sur [100, 160] ; rencontres de la première fréquence avec li
fig, ax = plt.subplots(1, 2, figsize=(14, 4.8))
sel = (x >= 1000) & (x <= 1600)
ax[0].step(x[sel], J[sel], where="post", color="k", lw=1.2, label="J(x) (premiers, 1/m aux puissances)")
ax[0].plot(x[sel], F[sel], color="gray", lw=1, label="fond li(x) − log 2 + ∫")
acc = np.zeros_like(u)
for N, col in ((1, PAL[0]), (3, PAL[1]), (20, PAL[2])):
    acc = sum(fitted(u, m) for m in modes[:N]) / NORM
    ax[0].plot(x[sel], (F + acc)[sel], color=col, lw=1, label=f"fond + {N} fréquence(s) lue(s) sur les premiers")
b1 = fitted(u, modes[0]) / NORM
zc = np.nonzero(np.diff(np.sign(b1[sel])))[0]
ax[0].plot(x[sel][zc], F[sel][zc], "o", color=PAL[0], ms=4, label="rencontres de la 1ʳᵉ fréquence avec le fond")
ax[0].set_xlabel("x"); ax[0].set_ylabel("comptage"); ax[0].legend(fontsize=7); ax[0].set_title("Reconstruction du comptage autour de li(x)")
ax[1].plot(range(0, K_MODES + 1), rms_z, "o-", color=PAL[0], label="ζ (premiers seuls)")
ax[1].plot(range(0, K_MODES + 1), rms_s, "s-", color=PAL[1], label="contrôle ON, même pipeline")
ax[1].plot(range(0, K_MODES + 1), rms_exact, "x--", color=PAL[2], label="contrôle ON, termes exacts")
ax[1].set_xlabel("N fréquences ajoutées au fond"); ax[1].set_ylabel("RMS du résidu normalisé"); ax[1].legend(fontsize=8)
ax[1].set_title("Résidu de reconstruction après N fréquences")
plt.tight_layout(); plt.savefig(os.path.join(HERE, "e322_reconstruction.png"), dpi=130); plt.close()

# 2. déplacements des rencontres le long de u (modes 1–3), ζ et contrôle ON ; lectures de β par fréquence
fig, ax = plt.subplots(1, 3, figsize=(16, 4.6))
for i in range(3):
    m = modes[i]; ms = modesS[m["ctrl"]]
    ax[0].plot(CENTERS, m["du_meet"], "-", color=PAL[i], lw=1, label=f"ζ T={m['T_f']:.2f}")
    ax[0].plot(CENTERS, ms["du_meet"], "--", color=PAL[i], lw=1, label=f"ON T={ms['T_f']:.2f}")
ax[0].axhline(0, color="gray", lw=1); ax[0].set_xlabel("u = log x (centre de fenêtre)"); ax[0].set_ylabel("Δu de la rencontre (ligne = 0)")
ax[0].legend(fontsize=7); ax[0].set_title("Déplacement des rencontres avec le fond")
ks = [m["k"] for m in modes]
ax[1].errorbar(ks, [m["beta_phi_f"] for m in modes], yerr=[3 * m["sig_beta_phi"] for m in modes], fmt="o", color=PAL[0], label="β lue sur la rencontre")
ax[1].errorbar(ks, [0.5 + m["b_f"] for m in modes], yerr=[3 * m["sig_b"] for m in modes], fmt="s", color=PAL[1], label="β lue sur le besoin (x^{β−1/2})")
ax[1].plot(ks, [m["pair_beta"] for m in modes], "^", color=PAL[2], label="β̂ du paquet miroir libre")
ax[1].axhline(0.5, color="gray", lw=1); ax[1].set_ylim(0.3, 0.7); ax[1].set_xlabel("fréquence engendrée (rang)"); ax[1].set_ylabel("β")
ax[1].legend(fontsize=8); ax[1].set_title("Lectures de β, canal J")
for i, r in enumerate(prof_rows):
    ax[2].plot(BGRID, profiles[r["k"]], "-", color=PAL[i], lw=1.2, label=f"ζ T={r['T']:.2f}")
    ax[2].plot(BGRID, profilesS[r["k"]], "--", color=PAL[i], lw=0.8)
ax[2].axvline(0.5, color="gray", lw=1); ax[2].set_xlabel("β de la fréquence (autres fixées)"); ax[2].set_ylabel("RMS du résidu")
ax[2].legend(fontsize=7); ax[2].set_title("Résidu quand une fréquence change sa position radiale (— ζ, -- ON)")
plt.tight_layout(); plt.savefig(os.path.join(HERE, "e322_meetings_profiles.png"), dpi=130); plt.close()

with open(os.path.join(HERE, "e322_output.md"), "w") as f:
    f.write(f"# E322 — reconstruction du comptage autour de li(x)\n\nX = {XMAX:.0e}, K = {K_MODES}, {time.time() - T0:.0f} s. "
            "Sens unique : premiers ⟶ J − fond ⟶ fréquences ⟶ rencontres avec le fond ⟶ β. Aucun zéro fabriqué ; canal J non formalisé en Lean.\n\n")
    f.write("| k | T (premiers seuls) ± σ | b (besoin) ± σ | b (ON) | β_φ (rencontre) ± σ | β_φ (ON) | Δu rencontre ± σ (ζ) | Δu (ON) | d̂ paire | gain paire | T publié (rang) | β exclue : rencontre / besoin |\n|---|---|---|---|---|---|---|---|---|---|---|---|\n")
    for m in modes:
        f.write(f"| {m['k']} | {m['T_f']:.4f} ± {m['sig_T_f']:.4f} | {m['b_f']:+.4f} ± {m['sig_b']:.4f} | {m['syn_b']:+.4f} | {m['beta_phi_f']:.4f} ± {m['sig_beta_phi']:.4f} | "
                f"{m['syn_beta_phi']:.4f} | {m['log_lambda']:+.1e} ± {m['sig_log_lambda']:.1e} | {m['syn_log_lambda']:+.1e} | {m['pair_d']:.3f} | {100 * m['pair_gain']:+.2f}% | "
                f"{m['T_control']:.4f} ({m['rank_control']}) | ≤ {m['beta_excluded_meeting']:.5f} / ≤ {m['beta_excluded_need']:.5f} |\n")
    f.write("\n## Contrôles et mesures\n\n" + "\n".join(LOG) + "\n")
print(f"terminé {time.time() - T0:.0f}s", flush=True)
