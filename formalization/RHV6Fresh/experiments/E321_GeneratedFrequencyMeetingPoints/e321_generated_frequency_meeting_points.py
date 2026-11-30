#!/usr/bin/env python3
"""E321 — des écarts exacts vers les fréquences engendrées et leurs points de rencontre (auteur, 2026-10-16 : « la seule flèche
manquante est celle des écarts exacts vers les fréquences engendrées et leurs points de rencontre (aucune en dessous d'une demi) ;
écrire, côté premiers, que les écarts exacts n'engendrent aucune fréquence à rencontre sous une demi » ; validé après proposition).

Sens unique : écarts exacts ⟶ fréquences engendrées ⟶ point de rencontre de chacune ⟶ position radiale forcée.
Aucun zéro fabriqué, aucun OFF à une hauteur de zêta, aucune hauteur publiée n'entre avant la validation finale.

Protocole déclaré avant exécution
P1  Entrée : crible seul, X = 1e8 ; canal lissé démontré en Lean R(x) = Σ_{n<x} Λ(n)(1 − n/x) − x/2 + log 2π, lu en u = log x.
P2  Engendrement des fréquences, TROIS paramètres libres par mode (fréquence T, pente d'amplitude b, phase θ) : pic du spectre de
    Hann du résidu courant ⟹ T̂ ; pente de log|profil fenêtré| ⟹ b ; coefficient complexe ĉ par moindres carrés ⟹ θ̂ = −arg ĉ
    (mode 2|ĉ| e^{bu} cos(Tu + arg ĉ)) ; raffinement non linéaire (T, b, c) ; retrait ; K = 20 modes.
P2b NETTOYAGE MUTUEL (deux passes) : chaque mode est relu, par la même progression de phase locale et le même profil
    d'enveloppe, sur la courbe moins tous les AUTRES modes (paramètres de la passe précédente) : lève le biais des voisins proches
    (résolution de la fenêtre L = 4 ≈ 1,6 en T) sans ajustement global (un ajustement conjoint à 80 paramètres, essayé, est biaisé
    par les modes non modélisés : il déplace T de 7e−4 et toutes les phases du même décalage ; retiré). Les erreurs types sont celles
    de la progression de phase (dispersion empirique des phases locales) et du jackknife par décade de l'enveloppe.
P3  Point de rencontre de chaque fréquence (rigidités renversées) : la phase du canal lissé d'un signal (β, T) est
    θ_s(β, T) = arctan(T/β) + arctan(T/(β+1)) (terme −x^ρ/(ρ(ρ+1))) ; rencontres (extrema du signal réel) à u_k = (θ_s + kπ)/T ;
    positions de la ligne θ_s(1/2, T). Deux lectures de β depuis la courbe seule :
      (a) position de la rencontre : β̂_φ = θ_s^{−1}(θ̂) (inversion numérique, monotone en β) ;
      (b) besoin (enveloppe) : β̂_d = b̂.
    Verrou du couple : |β̂_φ − β̂_d| petit ; translation lue log λ̂ = (θ̂ − θ_s(1/2, T̂))/T̂, attendue 0.
P4  Un seul signal par fréquence : à chaque T̂, ajustement (sur le résidu avant retrait) du paquet AUTHENTIQUE à paire miroir
    −2m Re[x^ρ/(ρ(ρ+1)) + x^{ρ*}/(ρ*(ρ*+1))], ρ = β + iT, ρ* = 1 − β + iT, paramètres (T, β, m) libres, contre le même modèle à
    β = 1/2 (un seul signal, m/2) ; β̂_pair, gain relatif de résidu ; témoin ζ(s−δ)ζ(s+δ), δ = 0,1 : β̂_pair ≈ 0,6 attendu.
P5  Ce qui, dans les écarts, porte le point de rencontre : les termes de R aux premiers sont répartis par classe de l'écart
    sortant g = p' − p (mod 6 : 0, 2, 4), par magnitude a = ⌊g/6⌋ et par transition d'état (p mod 6 : 1 = A, 5 = B ; AA/AB/BA/BB) ;
    chaque canal est projeté (linéairement) sur le mode (T̂, b̂) de chaque fréquence : coefficient complexe par canal, somme = total
    (identité) ; part d'amplitude et écart de phase de chaque canal. Contrôles CÔTÉ PREMIERS SEULEMENT (identification du porteur,
    aucune inférence sur zêta) : (i) rangs seuls : chaque écart remplacé par le plancher de sa classe (6, 2, 4) ; (ii) tailles
    permutées dans chaque classe (suite des classes, transitions et alternance conservées, magnitudes mélangées) ; (iii) tailles
    permutées par blocs de 1000 (multiensemble conservé, ordre détruit) ; même pipeline, six modes ; survie des fréquences de zêta
    (|ΔT| < 0,05 avec les six premières lues sur les vrais premiers) et de leurs points de rencontre.
P6  Résolution : les erreurs types statistiques (progression de phase, jackknife) ne contiennent pas l'erreur de MÉTHODE (modes non
    extraits au-delà du vingtième, horizon fini, fenêtre) ; elle est CALIBRÉE sur un signal de contrôle ON : les termes lissés exacts des
    300 zéros publiés à β = 1/2 exact, même pipeline (E311 P4a ; contrôle de méthode, pas un zéro fabriqué : aucun OFF, hauteurs de
    zêta). Par mode : biais de méthode = valeur lue sur le contrôle ; erreur totale ε = |biais| + 3σ ; résolution = plus petite
    translation exclue ε_λ, convertie en β par la borne compilée (β exclue ≤ 1/2 − ε_λ(T² + 1/4), `meeting_shift_detects`), et plus
    petite pente exclue par le besoin ; ce que l'horizon fini laisse.
P7  Validation APRÈS extraction : T̂ contre les zéros publiés ; β̂ contre 1/2.
Portée : mesures finies ; la forme quantifiée de la règle a la force de RH (compilé) ; rien n'est démontré ici.
"""
import csv, json, math, os, time
import numpy as np
from scipy.optimize import least_squares, brentq
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
XMAX = 10 ** 8
K_MODES = 20
K_CTRL = 6
LOG = []
PAL = ["#2a78d6", "#eb6834", "#1baf7a", "#eda100", "#e87ba4", "#008300", "#6a51a3", "#8c564b"]


def check(label, cond, detail=""):
    s = f"- {label} : {'PASS' if cond else 'FAIL'} — {detail}"; LOG.append(s); print(s, flush=True)


def note(label, detail):
    s = f"- {label} : MESURE — {detail}"; LOG.append(s); print(s, flush=True)


# ---------------- P1 crible, Λ, canal lissé
sieve = np.ones(XMAX + 1, dtype=bool); sieve[:2] = False
for i in range(2, int(XMAX ** 0.5) + 1):
    if sieve[i]:
        sieve[i * i::i] = False
primes = np.nonzero(sieve)[0]; del sieve
NP = len(primes)


def build_support(pr):
    """support (premiers + puissances) et poids Λ pour une suite de 'premiers' donnée (les puissances suivent la suite)."""
    pp, lam = [pr.astype(np.float64)], [np.log(pr.astype(np.float64))]
    for p in pr[pr <= int(XMAX ** 0.5)]:
        q = int(p) * int(p)
        while q <= XMAX:
            pp.append(np.array([q], float)); lam.append(np.array([math.log(p)])); q *= int(p)
    pp = np.concatenate(pp); lam = np.concatenate(lam)
    o = np.argsort(pp)
    return pp[o], lam[o]


pp, lam = build_support(primes)
print(f"crible {NP} premiers, {len(pp)} puissances, {time.time() - T0:.1f}s", flush=True)


def smoothed_remainder(x, support, weights, background):
    c0 = np.cumsum(weights); c1 = np.cumsum(weights * support)
    k = np.searchsorted(support, x, side="left")
    s0 = np.where(k > 0, c0[np.maximum(k - 1, 0)], 0.0)
    s1 = np.where(k > 0, c1[np.maximum(k - 1, 0)], 0.0)
    return s0 - s1 / x - background(x)


U0, U1, DU = math.log(1e2), math.log(XMAX), 2e-4
u = np.arange(U0, U1, DU); x = np.exp(u)
BG = lambda t: t / 2 - math.log(2 * math.pi)
R = smoothed_remainder(x, pp, lam, BG)
DELTA = 0.1
wW = lam * (pp ** DELTA + pp ** (-DELTA))
RW = smoothed_remainder(x, pp, wW, lambda t: t ** (1 + DELTA) / ((1 + DELTA) * (2 + DELTA))
                        + t ** (1 - DELTA) / ((1 - DELTA) * (2 - DELTA)) - 2 * math.log(2 * math.pi))

# ---------------- outils d'extraction (E311, étendus à la phase)
SUB = 5
Tgrid = np.arange(5.0, 100.0, 0.01)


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


def amplitude_profile(sig, uu, T, centers, L):
    half = int(round(L / 2 / DU))
    s = np.arange(-half, half + 1) * DU
    h = 0.5 * (1 + np.cos(math.pi * s / (L / 2)))
    hn = np.trapezoid(h, s)
    out = np.empty(len(centers), complex)
    for j, c in enumerate(centers):
        k = int(round((c - uu[0]) / DU))
        seg = sig[k - half:k + half + 1]
        out[j] = np.trapezoid(seg * h * np.exp(-1j * T * (c + s)), s) / hn
    return out


def slope_with_jackknife(cc, y, width=math.log(10)):
    b, k = np.polyfit(cc, y, 1)
    blocks = np.floor((cc - cc[0]) / width).astype(int)
    ids = np.unique(blocks)
    bs = np.array([np.polyfit(cc[blocks != bid], y[blocks != bid], 1)[0] for bid in ids]); n = len(ids)
    se = math.sqrt((n - 1) / n * np.sum((bs - bs.mean()) ** 2)) if n > 1 else float("nan")
    return float(b), float(k), float(se)


def fit_complex_amplitude(sig, uu, T, beta):
    wgt = np.exp(-beta * uu); e = np.exp(beta * uu)
    A = np.stack([2 * e * np.cos(T * uu), -2 * e * np.sin(T * uu)], axis=1) * wgt[:, None]
    sol, *_ = np.linalg.lstsq(A, sig * wgt, rcond=None)
    return complex(sol[0], sol[1])


def mode(uu, c, T, beta):
    return 2 * np.real(c * np.exp((beta + 1j * T) * uu))


def local_phase_reading(prof, centers, T_hat):
    """phase locale ψ(u₀) = arg prof(u₀) = arg ĉ + (T_vrai − T̂)u₀ ; ajustement linéaire ⟹ correction de fréquence ΔT et
    phase au centre ; renvoie (T_corr, φ0 = constante de phase du mode cos(T_corr u + φ0), σ_φ0, σ_ΔT, φ_c, u_c, σ_φc)."""
    psi = np.unwrap(np.angle(prof))
    uc = float(centers.mean())
    A = np.stack([np.ones_like(centers), centers - uc], 1)
    sol, res, *_ = np.linalg.lstsq(A, psi, rcond=None)
    phi_c, dT = float(sol[0]), float(sol[1])
    r = psi - A @ sol
    s2 = float(np.sum(r ** 2) / max(len(psi) - 2, 1))
    cov = np.linalg.inv(A.T @ A) * s2
    sig_phic, sig_dT = math.sqrt(cov[0, 0]), math.sqrt(cov[1, 1])
    T_corr = T_hat + dT
    phi0 = phi_c - dT * uc
    sig_phi0 = math.sqrt(sig_phic ** 2 + (uc * sig_dT) ** 2)
    return T_corr, phi0, sig_phi0, sig_dT, phi_c, uc, sig_phic


def nls_refine(sig, uu, T, beta, c):
    wgt = np.exp(-beta * uu)

    def resid(p):
        return (sig - mode(uu, complex(p[2], p[3]), p[0], p[1])) * wgt
    r = least_squares(resid, x0=[T, beta, c.real, c.imag], method="lm", max_nfev=400)
    J = r.jac; dof = max(len(sig) - 4, 1)
    s2 = np.sum(r.fun ** 2) / dof
    try:
        cov = np.linalg.inv(J.T @ J) * s2
        sig_p = np.sqrt(np.maximum(np.diag(cov), 0))
    except np.linalg.LinAlgError:
        sig_p = np.full(4, float("nan"))
    c_ref = complex(r.x[2], r.x[3])
    # θ : mode = 2|c| e^{bu} cos(Tu + arg c) ⟹ θ̂ = −arg c ; erreur de phase ≈ |δc|/|c|
    sig_theta = math.hypot(sig_p[2], sig_p[3]) / max(abs(c_ref), 1e-300)
    return float(r.x[0]), float(r.x[1]), c_ref, float(sig_p[0]), float(sig_p[1]), float(sig_theta)


# ---------------- P3 : phase du canal lissé et inversion
def theta_s(beta, T):
    return math.atan2(T, beta) + math.atan2(T, beta + 1)


def wrap_to(th, ref):
    """ramène th dans ]ref − π/2, ref + π/2] (le signe du mode est libre : cos(φ) = −cos(φ + π))."""
    k = round((th - ref) / math.pi)
    return th - k * math.pi


def beta_from_theta(th, T):
    ref = theta_s(0.5, T)
    thw = wrap_to(th, ref)
    f = lambda b: theta_s(b, T) - thw
    lo, hi = 1e-6, 1 - 1e-6
    if f(lo) * f(hi) > 0:
        return float("nan")
    return float(brentq(f, lo, hi))


def dtheta_dbeta(beta, T):
    return -T / (beta ** 2 + T ** 2) - T / ((beta + 1) ** 2 + T ** 2)


# ---------------- P4 : paquet authentique à paire miroir (canal lissé)
def pair_packet(uu, T, beta, m):
    rho = complex(beta, T); rhs = complex(1 - beta, T)
    z1 = np.exp(rho * uu) / (rho * (rho + 1)); z2 = np.exp(rhs * uu) / (rhs * (rhs + 1))
    return -2 * m * np.real(z1 + z2)


def fit_pair_grid(sig, uu, T):
    """paquet authentique à paire miroir, T fixé (lu sur les premiers), β sur une grille 0,30…0,70 (le paquet est pair en
    β − 1/2 : d̂ = |β̂ − 1/2|), m par moindres carrés linéaires à l'échelle de la ligne ; renvoie β̂, m̂, gain de résidu."""
    wgt = np.exp(-uu / 2)
    best = None; rms_half = None
    for beta in np.arange(0.30, 0.7001, 0.005):
        base = pair_packet(uu, T, beta, 1.0) * wgt
        m = float(np.dot(base, sig * wgt) / np.dot(base, base))
        rms = float(np.sqrt(np.mean((sig * wgt - m * base) ** 2)))
        if abs(beta - 0.5) < 1e-9:
            rms_half = rms
        if best is None or rms < best[2]:
            best = (float(beta), m, rms)
    gain = (rms_half - best[2]) / rms_half if rms_half else float("nan")
    return best[0], best[1], gain, rms_half, best[2]


def extract(sig, uu, label, K, L=4.0, pair_test=False, verbose=True):
    u0, u1 = uu[0], uu[-1]
    centers = np.arange(math.log(1e3) + L / 2, u1 - L / 2, 0.05)
    res = sig.copy(); modes = []
    for k in range(1, K + 1):
        spec = spectrum(res, uu, u0, u1)
        T_hat, peak = pick_peak(spec, [m["T_hat"] for m in modes])
        prof = amplitude_profile(res, uu, T_hat, centers, L)
        b, _, se = slope_with_jackknife(centers, np.log(np.abs(prof)))
        c = fit_complex_amplitude(res, uu, T_hat, b)
        # point de rencontre : progression de phase locale ⟹ fréquence corrigée et constante de phase
        T_corr, phi0, sig_phi0, sig_dT, phi_c, uc, sig_phic = local_phase_reading(prof, centers, T_hat)
        c = fit_complex_amplitude(res, uu, T_corr, b)
        T_nls, b_nls, c_nls, sT, sb, sth = nls_refine(res, uu, T_corr, b, c)
        # mode 2|ĉ|e^{bu}cos(T u + φ0) ; signal lissé ON : cos(T u − θ_s(1/2,T) + π) ⟹ φ_ligne = π − θ_s
        th_line = theta_s(0.5, T_corr)
        phi_line = math.pi - th_line
        dphi = wrap_to(phi0 - phi_line, 0.0)            # φ̂ − φ_ligne mod π (signe du mode libre)
        theta_hat = th_line - dphi                       # θ̂ = π − φ̂ ramené près de θ_ligne
        log_lambda = -dphi / T_corr                      # rencontres u_k = (−φ̂ + kπ)/T ⟹ log λ = (φ_ligne − φ̂)/T
        sig_log_lambda = sig_phi0 / T_corr
        beta_phi = beta_from_theta(theta_hat, T_corr)
        sig_beta_phi = sig_phi0 / abs(dtheta_dbeta(0.5, T_corr))
        m = dict(k=k, T_hat=T_hat, T_corr=T_corr, sig_dT=sig_dT, b=b, se=se, T_nls=T_nls, b_nls=b_nls, sig_T=sT, sig_b=sb,
                 theta=theta_hat, theta_line=th_line, sig_theta=sig_phi0, beta_phi=beta_phi, sig_beta_phi=sig_beta_phi,
                 log_lambda=log_lambda, sig_log_lambda=sig_log_lambda, amp=abs(c_nls), peak=peak, c_nls=c_nls)
        if pair_test:
            bp, mp, gain, rms_half, rms_best = fit_pair_grid(res, uu, T_corr)
            m.update(pair_beta=bp, pair_d=abs(bp - 0.5), pair_m=mp, pair_gain=gain, single_rms=rms_half, pair_rms=rms_best)
        res = res - mode(uu, c_nls, T_nls, b_nls)
        m["rms_after"] = float(np.sqrt(np.mean((res * np.exp(-uu / 2)) ** 2)))
        modes.append(m)
        if verbose:
            extra = f"  paire d̂={m['pair_d']:.3f} gain={m['pair_gain']:+.4f}" if pair_test else ""
            print(f"[{label}] mode {k}: T={T_corr:.4f}±{sig_dT:.4f} b={b_nls:.4f}±{sb:.4f} θ̂−θ_ligne={-dphi:+.4f}±{sig_phi0:.4f} "
                  f"β_φ={beta_phi:.3f}±{sig_beta_phi:.3f} logλ={log_lambda:+.2e}±{sig_log_lambda:.1e}{extra}  {time.time() - T0:.0f}s",
                  flush=True)
    return modes, res


# ================= P2–P4 : ζ
modes, res_final = extract(R, u, "ζ", K_MODES, pair_test=False)

UC = float(u.mean())


def joint_model(params, uu, K):
    out = np.zeros_like(uu)
    for k in range(K):
        T, b, A, ph = params[4 * k:4 * k + 4]
        out += 2 * A * np.exp(b * (uu - UC)) * np.cos(T * (uu - UC) + ph)
    return out


def joint_refine(sig, uu, modes):
    """ajustement conjoint de tous les modes ; renvoie parametres, ecarts types (covariance fois s2) et residu."""
    K = len(modes); wgt = np.exp(-uu / 2)
    x0 = []
    for m in modes:
        c = m["c_nls"]; A = abs(c) * math.exp(m["b_nls"] * UC); ph = math.atan2(c.imag, c.real) + m["T_nls"] * UC
        x0 += [m["T_nls"], m["b_nls"], A, ph]
    r = least_squares(lambda p: (sig - joint_model(p, uu, K)) * wgt, x0=np.array(x0), method="lm", max_nfev=200)
    J = r.jac; s2 = float(np.sum(r.fun ** 2) / max(len(sig) - len(x0), 1))
    cov = np.linalg.pinv(J.T @ J) * s2
    return r.x, np.sqrt(np.maximum(np.diag(cov), 0)), sig - joint_model(r.x, uu, K)


def reread_mode(sig_clean, uu, m, L=4.0, pair_test=False):
    """relecture d'un mode sur la courbe nettoyée des autres : même profil, même progression de phase."""
    centers = np.arange(math.log(1e3) + L / 2, uu[-1] - L / 2, 0.05)
    prof = amplitude_profile(sig_clean, uu, m["T_corr"], centers, L)
    b, _, se = slope_with_jackknife(centers, np.log(np.abs(prof)))
    T_corr, phi0, sig_phi0, sig_dT, phi_c, uc, sig_phic = local_phase_reading(prof, centers, m["T_corr"])
    c = fit_complex_amplitude(sig_clean, uu, T_corr, b)
    T_nls, b_nls, c_nls, sT, sb, sth = nls_refine(sig_clean, uu, T_corr, b, c)
    th_line = theta_s(0.5, T_corr); phi_line = math.pi - th_line
    dphi = wrap_to(phi0 - phi_line, 0.0)
    m.update(T_corr=T_corr, sig_dT=sig_dT, b=b, se=se, T_nls=T_nls, b_nls=b_nls, sig_b=max(sb, se), theta=th_line - dphi,
             theta_line=th_line, sig_theta=sig_phi0, log_lambda=-dphi / T_corr, sig_log_lambda=sig_phi0 / T_corr,
             beta_phi=beta_from_theta(th_line - dphi, T_corr), sig_beta_phi=sig_phi0 / abs(dtheta_dbeta(0.5, T_corr)),
             amp=abs(c_nls), c_nls=c_nls)
    if pair_test:
        bp, mp, gain, rms_half, rms_best = fit_pair_grid(sig_clean, uu, T_corr)
        m.update(pair_beta=bp, pair_d=abs(bp - 0.5), pair_m=mp, pair_gain=gain, single_rms=rms_half, pair_rms=rms_best)
    return m


def mutual_cleaning(sig, uu, modes, label, passes=2):
    for it in range(passes):
        total = sum(mode(uu, m["c_nls"], m["T_nls"], m["b_nls"]) for m in modes)
        for m in modes:
            own = mode(uu, m["c_nls"], m["T_nls"], m["b_nls"])
            reread_mode(sig - (total - own), uu, m, pair_test=(it == passes - 1))
        if it == passes - 1:
            for m in modes:
                print(f"[{label} nettoyé] mode {m['k']}: T={m['T_corr']:.4f}±{m['sig_dT']:.4f} b={m['b_nls']:.4f}±{m['sig_b']:.4f} "
                      f"θ̂−θ_ligne={m['theta'] - m['theta_line']:+.4f}±{m['sig_theta']:.4f} β_φ={m['beta_phi']:.3f}±{m['sig_beta_phi']:.3f} "
                      f"logλ={m['log_lambda']:+.1e}±{m['sig_log_lambda']:.1e} paire d̂={m['pair_d']:.3f} gain={m['pair_gain']:+.4f}",
                      flush=True)
    total = sum(mode(uu, m["c_nls"], m["T_nls"], m["b_nls"]) for m in modes)
    return sig - total


print("nettoyage mutuel des vingt modes (deux passes)…", flush=True)
res_clean = mutual_cleaning(R, u, modes, "ζ")
# ================= P6 : calibration de la méthode sur le contrôle ON (300 zéros publiés, β = 1/2 exact)
TS = np.loadtxt(os.path.join(os.path.dirname(HERE), "data", "odlyzko_zeros1_first5000.txt"))
RS = np.zeros_like(u)
for Tj in TS[:300]:
    rho = complex(0.5, Tj)
    RS += -2 * np.real(np.exp(rho * u) / (rho * (rho + 1)))
modesS, resS = extract(RS, u, "contrôle ON", K_MODES, pair_test=False, verbose=False)
mutual_cleaning(RS, u, modesS, "contrôle ON")
for m in modes:
    j = int(np.argmin([abs(ms["T_corr"] - m["T_corr"]) for ms in modesS])); ms = modesS[j]
    m["syn_T"] = ms["T_corr"]; m["syn_log_lambda"] = ms["log_lambda"]; m["syn_b"] = ms["b_nls"]
    m["syn_pair_d"] = ms["pair_d"]
    m["eps_lambda"] = abs(m["syn_log_lambda"]) + 3 * m["sig_log_lambda"] + 3 * ms["sig_log_lambda"]
    m["eps_b"] = abs(ms["b_nls"] - 0.5) + 3 * m["sig_b"] + 3 * ms["sig_b"]
    m["beta_excluded_phase"] = 0.5 - m["eps_lambda"] * (m["T_corr"] ** 2 + 0.25)   # borne compilée meeting_shift_detects
    m["beta_excluded_need"] = 0.5 - m["eps_b"]
note("P2b nettoyage mutuel : RMS résiduel à l'échelle de la ligne après extraction successive puis après nettoyage",
     f"{float(np.sqrt(np.mean((res_final * np.exp(-u / 2)) ** 2))):.5f} → {float(np.sqrt(np.mean((res_clean * np.exp(-u / 2)) ** 2))):.5f}")

# ================= P7 validation après extraction
for m in modes:
    j = int(np.argmin(np.abs(TS - m["T_corr"]))); m["T_control"] = float(TS[j]); m["rank_control"] = j + 1
    m["dT"] = m["T_corr"] - m["T_control"]
    m["d_excl_need"] = 0.5 - (m["b_nls"] - 3 * m["sig_b"])
    m["d_excl_phase"] = 3 * m["sig_beta_phi"]
    m["readings_gap"] = abs(m["beta_phi"] - m["b_nls"])

good = [m for m in modes if abs(m["dT"]) < 0.05]
check("P2/P7 : les vingt fréquences engendrées depuis les seuls premiers sont des hauteurs de zêta (|ΔT| < 0,05), rangs distincts",
      len(good) == len(modes) and len({m["rank_control"] for m in modes}) == len(modes),
      "rangs " + ", ".join(str(m["rank_control"]) for m in modes) + f" ; |ΔT| max {max(abs(m['dT']) for m in modes):.4f}")
check("P3(a) : point de rencontre de chaque fréquence — translation lue sur zêta égale à celle du contrôle ON (|log λ̂_ζ − log λ̂_ON| ≤ 3σ_ζ + 3σ_ON)",
      all(abs(m["log_lambda"] - m["syn_log_lambda"]) <= 3 * m["sig_log_lambda"] + 3 * ms_sig for m, ms_sig in
          zip(modes, [modesS[int(np.argmin([abs(ms["T_corr"] - m["T_corr"]) for ms in modesS]))]["sig_log_lambda"] for m in modes])),
      " ; ".join(f"k={m['k']}: ζ {m['log_lambda']:+.1e}±{m['sig_log_lambda']:.1e} / ON {m['syn_log_lambda']:+.1e}" for m in modes))
check("P3(b) : besoin — pente d'amplitude lue sur zêta égale à celle du contrôle ON (|b_ζ − b_ON| ≤ 3σ + 0,003)",
      all(abs(m["b_nls"] - m["syn_b"]) <= 3 * m["sig_b"] + 0.003 for m in modes),
      " ; ".join(f"k={m['k']}: b={m['b_nls']:.4f}±{m['sig_b']:.4f}" for m in modes))
check("P3 verrou du couple : les deux lectures de β (rencontre, besoin) concordent à l'erreur calibrée près, |β_φ − β_d| ≤ ε_λ(T² + 1/4) + ε_b, aux fréquences où la phase s'inverse",
      all(math.isnan(m["beta_phi"]) or m["readings_gap"] <= m["eps_lambda"] * (m["T_corr"] ** 2 + 0.25) + m["eps_b"] for m in modes),
      " ; ".join(f"k={m['k']}: {m['readings_gap']:.4f}" for m in modes))
check("P3 : aucune fréquence engendrée n'a de point de rencontre sous une demi à la résolution calibrée (|log λ̂_ζ| ≤ ε_λ) ; β exclue par la phase",
      all(abs(m["log_lambda"]) <= m["eps_lambda"] for m in modes),
      " ; ".join(f"k={m['k']}: logλ={m['log_lambda']:+.1e}, ε_λ={m['eps_lambda']:.1e}, β ≤ {m['beta_excluded_phase']:.3f} exclue" for m in modes))
check("P4 : un seul signal par fréquence — paquet miroir sur grille : d̂ = |β̂ − 1/2| ≤ 0,03 et gain de résidu < 0,3 % sur chaque fréquence",
      all(m["pair_d"] <= 0.03 and m["pair_gain"] < 0.003 for m in modes),
      " ; ".join(f"k={m['k']}: d̂={m['pair_d']:.3f}, gain {100 * m['pair_gain']:+.2f}%" for m in modes))
note("P6 résolution calibrée par fréquence : positions radiales EXCLUES par la rencontre (β ≤ 1/2 − ε_λ(T² + 1/4)) et par le besoin (β ≤ 1/2 − ε_b) ; rien au-dessus",
     " ; ".join(f"k={m['k']}: rencontre β ≤ {m['beta_excluded_phase']:.3f}, besoin β ≤ {m['beta_excluded_need']:.4f}" for m in modes))
note("P6 contrôle ON (300 zéros publiés, β = 1/2 exact, même pipeline) : T, log λ̂, b, d̂ par mode (erreur de méthode)",
     " ; ".join(f"k={m['k']}: T={m['syn_T']:.4f}, logλ={m['syn_log_lambda']:+.1e}, b={m['syn_b']:.4f}, d̂={m['syn_pair_d']:.3f}" for m in modes))
note("P2 : norme résiduelle à l'échelle de la ligne après chaque retrait",
     " → ".join(f"{m['rms_after']:.4f}" for m in modes))

# ================= témoin
modesW, _ = extract(RW, u, "témoin δ=0,1", K_CTRL, pair_test=False)
mutual_cleaning(RW, u, modesW, "témoin")
check("P4 témoin ζ(s−δ)ζ(s+δ), δ = 0,1 : deux signaux par fréquence lus (d̂ ≥ 0,05, gain ≥ 0,3 %) et besoin lu > 0,55",
      all(m["pair_d"] >= 0.05 and m["pair_gain"] >= 0.003 and m["b_nls"] > 0.55 for m in modesW),
      " ; ".join(f"T={m['T_corr']:.3f}: d̂={m['pair_d']:.3f}, gain {100 * m['pair_gain']:+.1f}%, b={m['b_nls']:.3f}"
                 for m in modesW))

# ================= P5 : ce qui porte le point de rencontre
gaps = np.diff(primes)
cls = np.mod(gaps, 6)                              # 0, 2, 4 pour p ≥ 5 (écart 1 et 2 → classes 1, 2 pour 2 et 3)
mag = gaps // 6
state = np.mod(primes[:-1], 6)                      # 1 = A, 5 = B
state_next = np.mod(primes[1:], 6)
trans = np.array([f"{'A' if s == 1 else 'B' if s == 5 else 'x'}{'A' if t == 1 else 'B' if t == 5 else 'x'}"
                  for s, t in zip(state, state_next)])
# un canal = sous-ensemble des premiers (le dernier premier et les puissances vont au canal "autre")
def channel_remainder(mask_primes):
    sel = primes[:-1][mask_primes].astype(float)
    c0 = np.cumsum(np.log(sel)); c1 = np.cumsum(np.log(sel) * sel)
    k = np.searchsorted(sel, x, side="left")
    s0 = np.where(k > 0, c0[np.maximum(k - 1, 0)], 0.0)
    s1 = np.where(k > 0, c1[np.maximum(k - 1, 0)], 0.0)
    return s0 - s1 / x


def detrend(sig):
    """retire un fond lisse x·(a0 + a1 u + a2 u² + a3 u³) + c (linéaire : la somme des canaux détendus = total détendu)."""
    A = np.stack([x, x * u, x * u ** 2, x * u ** 3, np.ones_like(x)], 1)
    sol, *_ = np.linalg.lstsq(A, sig, rcond=None)
    return sig - A @ sol


U_PROJ = u >= math.log(1e3)


PROJ_CENTERS = np.arange(math.log(1e3) + 2.0, U1 - 2.0, 0.05)


def project(sig, uu, T, beta, L=4.0):
    """coefficient complexe c du mode 2Re(c e^{(b+iT)u}) dans le signal detendu : profil fenetre de Hann (le fond lisse est
    supprime par la fenetre), ramene par e^{-b u0}/K(b), moyenne sur les centres (lineaire en sig)."""
    prof = amplitude_profile(detrend(sig), uu, T, PROJ_CENTERS, L)
    half = int(round(L / 2 / DU)); sgrid = np.arange(-half, half + 1) * DU
    h = 0.5 * (1 + np.cos(math.pi * sgrid / (L / 2)))
    Kb = np.trapezoid(h * np.exp(beta * sgrid), sgrid) / np.trapezoid(h, sgrid)
    return complex(np.mean(prof * np.exp(-beta * PROJ_CENTERS)) / Kb)


channels = {}
for c in (0, 2, 4):
    channels[f"classe {c}"] = cls == c
for a in (0, 1, 2, 3):
    channels[f"magnitude {a}"] = (mag == a) & (cls != 1) & (cls != 2) | ((mag == a) & (primes[:-1] > 3))
channels["magnitude ≥4"] = (mag >= 4)
for t in ("AA", "AB", "BA", "BB"):
    channels[f"transition {t}"] = trans == t
chan_sig = {name: channel_remainder(mk) for name, mk in channels.items()}
chan_rows = []
NSEL = 6
R_prime_only = channel_remainder(np.ones(len(primes) - 1, bool))
tot_coeffs = [project(R_prime_only, u, m["T_corr"], m["b_nls"]) for m in modes[:NSEL]]
tot_exact = [project(R, u, m["T_corr"], m["b_nls"]) for m in modes[:NSEL]]
note("P5 normalisation : coefficient du mode lu sur la courbe des premiers détendue contre la courbe exacte (rapport des modules)",
     " ; ".join(f"k={modes[i]['k']}: {abs(tot_coeffs[i]) / abs(tot_exact[i]):.3f}" for i in range(NSEL)))
for name, sig in chan_sig.items():
    row = dict(canal=name, n_premiers=int(channels[name].sum()))
    for i, m in enumerate(modes[:NSEL]):
        cc = project(sig, u, m["T_corr"], m["b_nls"]); tot = tot_coeffs[i]
        row[f"part_k{m['k']}"] = abs(cc) / abs(tot)
        row[f"proj_k{m['k']}"] = (cc * tot.conjugate()).real / abs(tot) ** 2
        row[f"dphase_k{m['k']}"] = math.atan2((cc * tot.conjugate()).imag, (cc * tot.conjugate()).real)
    chan_rows.append(row)
# identité de somme : classes 0+2+4 (premiers ≥ 5) + reste = total ; on vérifie sur les classes seulement contre la projection
# du canal "premiers ≥ 5 sans puissances"
mask_ge5 = primes[:-1] > 3
R_ge5 = channel_remainder(mask_ge5)
sum_classes = sum(chan_sig[f"classe {c}"] for c in (0, 2, 4))
check("P5 identité : la somme des canaux de classe (premiers > 3) reproduit exactement leur courbe (linéarité)",
      float(np.max(np.abs(sum_classes - R_ge5))) < 1e-6 * float(np.max(np.abs(R_ge5))),
      f"écart relatif max {float(np.max(np.abs(sum_classes - R_ge5))) / float(np.max(np.abs(R_ge5))):.1e}")
sum_coeff_classes = [sum(project(chan_sig[f"classe {c}"], u, m["T_corr"], m["b_nls"]) for c in (0, 2, 4)) for m in modes[:NSEL]]
ge5_coeff = [project(R_ge5, u, m["T_corr"], m["b_nls"]) for m in modes[:NSEL]]
check("P5 linéarité des projections : somme des coefficients des trois classes = coefficient de leur courbe (écart < 1e−5 relatif)",
      all(abs(sum_coeff_classes[i] - ge5_coeff[i]) < 1e-5 * abs(ge5_coeff[i]) for i in range(NSEL)),
      " ; ".join(f"{abs(sum_coeff_classes[i] - ge5_coeff[i]) / abs(ge5_coeff[i]):.1e}" for i in range(NSEL)))
note("P5 parts SIGNÉES (projection sur le total, somme 1) par classe d'écart (0 / 2 / 4), six premières fréquences",
     " ; ".join(f"k={modes[i]['k']}: " + "/".join(f"{chan_rows[j][f'proj_k{modes[i]['k']}']:+.2f}" for j in range(3))
                for i in range(NSEL)))
note("P5 parts d'amplitude par classe d'écart (0 / 2 / 4) sur les six premières fréquences",
     " ; ".join(f"k={modes[i]['k']}: " + "/".join(f"{chan_rows[j][f'part_k{modes[i]['k']}']:.2f}" for j in range(3))
                for i in range(NSEL)))
note("P5 écarts de phase des classes au total (rad), six premières fréquences",
     " ; ".join(f"k={modes[i]['k']}: " + "/".join(f"{chan_rows[j][f'dphase_k{modes[i]['k']}']:+.2f}" for j in range(3))
                for i in range(NSEL)))
note("P5 parts d'amplitude par transition (AA / AB / BA / BB), six premières fréquences",
     " ; ".join(f"k={modes[i]['k']}: " + "/".join(f"{r[f'part_k{modes[i]['k']}']:.2f}" for r in chan_rows if r['canal'].startswith('transition'))
                for i in range(NSEL)))

# contrôles côté premiers : quel ordre engendre les fréquences et leurs rencontres
rng = np.random.default_rng(321)
def primes_from_gaps(g):
    return np.concatenate([[2], 2 + np.cumsum(g)]).astype(np.int64)


def control_world(label, g):
    pr = primes_from_gaps(g); pr = pr[pr <= XMAX]
    sp = pr.astype(float); lw = np.log(sp)                 # poids log p des points du monde ; aucune puissance
    # fond lisse x·poly₃(u) + c ajusté (le fond de ce monde n'est pas celui de zêta) ; fréquences et phases n'en dépendent pas
    Rc = detrend(smoothed_remainder(x, sp, lw, lambda t: 0 * t))
    mc, _ = extract(Rc, u, label, K_CTRL, pair_test=False, verbose=True)
    return mc


ctrl = {}
g_floor = np.where(cls == 0, 6, np.where(cls == 2, 2, np.where(cls == 4, 4, gaps)))
ctrl["rangs seuls (planchers 6/2/4)"] = control_world("rangs seuls", g_floor)
g_cls = gaps.copy()
for c in (0, 2, 4):
    idx = np.nonzero(cls == c)[0]; g_cls[idx] = gaps[rng.permutation(idx)]
ctrl["tailles permutées dans chaque classe"] = control_world("perm. classe", g_cls)
g_blk = gaps.copy()
for s in range(0, len(gaps), 1000):
    seg = gaps[s:s + 1000]; g_blk[s:s + 1000] = seg[rng.permutation(len(seg))]
ctrl["tailles permutées par blocs de 1000"] = control_world("perm. blocs 1000", g_blk)
ref_T = [m["T_corr"] for m in modes[:K_CTRL]]
for name, mc in ctrl.items():
    surv = sum(1 for m in mc if min(abs(m["T_corr"] - t) for t in ref_T) < 0.05)
    note(f"P5 contrôle « {name} » : fréquences de zêta retrouvées parmi six / b / log λ̂",
         f"{surv}/6 ; " + " ; ".join(f"T={m['T_corr']:.3f}, b={m['b_nls']:.3f}, logλ={m['log_lambda']:+.1e}" for m in mc))
check("P5 porteur : les fréquences de zêta et leurs points de rencontre ne survivent dans aucun monde où les tailles exactes "
      "ou leur ordre sont modifiés (≤ 1 survivante sur six par monde)",
      all(sum(1 for m in mc if min(abs(m["T_corr"] - t) for t in ref_T) < 0.05) <= 1 for mc in ctrl.values()), "")

# ================= sorties
with open(os.path.join(HERE, "e321_modes.csv"), "w", newline="") as f:
    keys = ["k", "T_corr", "sig_dT", "T_nls", "b_nls", "sig_b", "theta", "theta_line", "sig_theta", "beta_phi", "sig_beta_phi",
            "log_lambda", "sig_log_lambda", "readings_gap", "pair_beta", "pair_d", "pair_gain", "pair_m", "amp", "rms_after",
            "T_control", "rank_control", "dT", "syn_log_lambda", "syn_b", "eps_lambda", "eps_b", "beta_excluded_phase",
            "beta_excluded_need"]
    w = csv.DictWriter(f, fieldnames=keys, extrasaction="ignore"); w.writeheader()
    for m in modes:
        w.writerow({k: m.get(k) for k in keys})
with open(os.path.join(HERE, "e321_channels.csv"), "w", newline="") as f:
    w = csv.DictWriter(f, fieldnames=list(chan_rows[0].keys())); w.writeheader(); w.writerows(chan_rows)
with open(os.path.join(HERE, "e321_metrics.json"), "w") as f:
    json.dump(dict(X=XMAX, K=K_MODES, seconds=time.time() - T0, modes=modes, witness=modesW, control_on=modesS,
                   controls={k: v for k, v in ctrl.items()}, channels=chan_rows), f, indent=1,
              default=lambda o: float(o) if not isinstance(o, complex) else [o.real, o.imag])

# figures
fig, ax = plt.subplots(1, 3, figsize=(16, 4.6))
ks = [m["k"] for m in modes]
ax[0].errorbar(ks, [m["beta_phi"] for m in modes], yerr=[3 * m["sig_beta_phi"] for m in modes], fmt="o", color=PAL[0],
               label="β lue sur le point de rencontre (phase)")
ax[0].errorbar(ks, [m["b_nls"] for m in modes], yerr=[3 * m["sig_b"] for m in modes], fmt="s", color=PAL[1],
               label="β lue sur le besoin (enveloppe)")
ax[0].plot(ks, [m["pair_beta"] for m in modes], "^", color=PAL[2], label="β̂ du paquet miroir libre")
ax[0].axhline(0.5, color="gray", lw=1); ax[0].set_xlabel("fréquence engendrée (rang d'extraction)"); ax[0].set_ylabel("β")
ax[0].set_ylim(0.3, 0.7); ax[0].legend(fontsize=8); ax[0].set_title("Deux lectures de β depuis les seuls premiers")
ax[1].bar(ks, [m["log_lambda"] * m["T_corr"] for m in modes], color=PAL[0])
ax[1].errorbar(ks, [m["log_lambda"] * m["T_corr"] for m in modes], yerr=[3 * m["sig_theta"] for m in modes], fmt="none", color="k")
ax[1].set_xlabel("fréquence engendrée"); ax[1].set_ylabel("θ̂ − θ_ligne (rad)"); ax[1].set_title("Translation du point de rencontre")
ax[2].plot(ks, [m["T_corr"] for m in modes], "o", color=PAL[0], label="fréquence engendrée")
ax[2].plot(ks, [m["T_control"] for m in modes], "x", color=PAL[1], label="hauteur publiée (validation après coup)")
ax[2].set_xlabel("rang d'extraction"); ax[2].set_ylabel("T"); ax[2].legend(fontsize=8); ax[2].set_title("Fréquences engendrées")
plt.tight_layout(); plt.savefig(os.path.join(HERE, "e321_meeting_points.png"), dpi=130); plt.close()

fig, ax = plt.subplots(1, 2, figsize=(13, 4.6))
names = [r["canal"] for r in chan_rows]
for i, m in enumerate(modes[:NSEL]):
    ax[0].plot(range(len(names)), [r[f"part_k{m['k']}"] for r in chan_rows], "o-", color=PAL[i], label=f"T={m['T_corr']:.2f}", lw=1)
ax[0].set_xticks(range(len(names))); ax[0].set_xticklabels(names, rotation=60, ha="right", fontsize=7); ax[0].set_ylabel("part d'amplitude")
ax[0].legend(fontsize=7); ax[0].set_title("Part de chaque canal d'écarts dans le signal de la fréquence")
for i, m in enumerate(modes[:NSEL]):
    ax[1].plot(range(len(names)), [r[f"dphase_k{m['k']}"] for r in chan_rows], "o-", color=PAL[i], lw=1)
ax[1].set_xticks(range(len(names))); ax[1].set_xticklabels(names, rotation=60, ha="right", fontsize=7); ax[1].set_ylabel("écart de phase (rad)")
ax[1].set_title("Phase du canal relative au total"); plt.tight_layout(); plt.savefig(os.path.join(HERE, "e321_channels.png"), dpi=130); plt.close()

with open(os.path.join(HERE, "e321_output.md"), "w") as f:
    f.write(f"# E321 — des écarts exacts vers les fréquences engendrées et leurs points de rencontre\n\nX = {XMAX:.0e}, K = {K_MODES}, "
            f"{time.time() - T0:.0f} s. Sens unique : premiers ⟶ fréquences ⟶ rencontres ⟶ β. Aucun zéro fabriqué.\n\n")
    f.write("| k | T (premiers seuls) ± σ | b ± σ | log λ̂ ± σ (ζ) | log λ̂ (contrôle ON) | β_φ ± σ | d̂ paire | gain paire | T publié (rang) | β exclue : rencontre / besoin |\n|---|---|---|---|---|---|---|---|---|---|\n")
    for m in modes:
        f.write(f"| {m['k']} | {m['T_corr']:.4f} ± {m['sig_dT']:.4f} | {m['b_nls']:.4f} ± {m['sig_b']:.4f} | {m['log_lambda']:+.1e} ± {m['sig_log_lambda']:.1e} | "
                f"{m['syn_log_lambda']:+.1e} | {m['beta_phi']:.3f} ± {m['sig_beta_phi']:.3f} | {m['pair_d']:.3f} | {100 * m['pair_gain']:+.2f}% | "
                f"{m['T_control']:.4f} ({m['rank_control']}) | ≤ {m['beta_excluded_phase']:.3f} / ≤ {m['beta_excluded_need']:.4f} |\n")
    f.write("\n## Contrôles et mesures\n\n" + "\n".join(LOG) + "\n")
print(f"terminé {time.time() - T0:.0f}s", flush=True)
