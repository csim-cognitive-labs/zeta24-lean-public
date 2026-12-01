#!/usr/bin/env python3
"""
E115 -- Couplage inter-Tours : separation VERTICALE (ON, deux hauteurs distinctes) contre
separation LATERALE (OFF, meme hauteur, deux beta miroirs), instancie sur les DEUX PREMIERS
zeros publies reels (Odlyzko) T1=14,134725142, T2=21,022039639.

Remplace visuellement E88/E93/E101 (ni modifies ni rejoues, CLAUDE.md §5) par une representation
commune Inter-Tower unique, batie EXCLUSIVEMENT sur des objets deja compiles :
  * phase/pivot du contact                         (Direct/PivotCell.lean, repris litteralement)
  * mirror_translation_lt                           (Terminal/TranslationVsProgression.lean)
  * phase_increment_eq_pi_span                      (Terminal/MirrorFrequency.lean)
  * primeGap_ge_one / primeGap_ge_two_of_two_lt      (Terminal/ContinuousProgression.lean, session 2026-09-28)
  * phase_increment_ge_height_mul_log_one_add_{inv,two_div}  (plancher mobile, meme fichier)
  * l'identite triviale D_n = (T_{n+1}-T_n)*r_{n+1}  (verifiee numeriquement ici, PAS un theoreme Lean,
    composition algebrique immediate de ce qui precede -- cible Lean candidate, non formalisee ce tour)

Nouvelle theorie de l'auteur (2026-09-28), reformulee honnetement (le maitre mathematicien consulte
objecte a raison contre la métaphore "aimants qui s'attirent/se repoussent" prise comme fait demontre) :
  ON  : Delta*beta = 0,  Delta*T  > 0   (separation spectrale VERTICALE, deux vrais zeros distincts)
  OFF : Delta*beta != 0, Delta*T  = 0   (confinement miroir LATERAL a hauteur constante, O(1/T))
Ce script ne demontre AUCUNE dynamique "attractive" (le maitre le souligne : une attraction exige un
GRADIENT oriente qui reduit une distance quand elle varie -- ceci n'est teste nulle part ici). Il rend
seulement VISIBLE et MESURABLE, a l'echelle reelle, l'asymetrie verticale/laterale deja compilee, plus
deux normalisations EXPERIMENTALES (D_V, D_H, jamais declarees canoniques -- §9 de la note de l'auteur)
proposees comme sondes pour un futur E116/E117, jamais comme un theoreme.

Aucun zero OFF reel n'est utilise ni fabrique (CLAUDE.md §4) : beta=0,4/0,6 restent des FORMULES
EVALUEES a une hauteur T reelle publiee, etiquetees SYNTHETIQUE partout. Aucun sorry/admit/axiome :
ceci est un script Python de visualisation, aucun fichier Lean n'est touche ce tour.

Statut : NOUVELLE experience (aucun script E075-E114 rejoue ni modifie).
"""
import math, os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.gridspec as gridspec
from mpl_toolkits.axes_grid1.inset_locator import inset_axes
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
pub = [float(l) for l in open(os.path.join(HERE, "data", "odlyzko_zeros1_first300.txt")) if l.strip()]
T1, T2 = pub[0], pub[1]           # deux premiers zeros ON publies reels, JAMAIS synthetiques

def primes_upto(n):
    s = bytearray([1]) * (n + 1); s[0] = s[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n + 1) if s[i]]
PR = primes_upto(1000)
def p(i): return PR[i - 1]        # 1-based, p(1)=2

# -- fonctions canoniques, recopiees telles quelles depuis Direct/PivotCell.lean / MirrorFrequency.lean
def phi(b, T):        return math.atan(T / b)
def ray(b, T, k):     return math.exp((phi(b, T) + k * math.pi) / T)
def coord(b, T, q):   return math.ceil((T * math.log(q) - phi(b, T)) / math.pi) - 1
def towerPos(b, T, q):return (T * math.log(q) - phi(b, T)) / math.pi

def spiral(b, T, qmax, n=3000):
    qs = np.linspace(1.01, qmax, n)
    rho = complex(b, T)
    return np.array([q**rho / rho for q in qs])

def contact_point(b, T, k):
    rho = complex(b, T)
    q = ray(b, T, k)
    return q, (q ** rho) / rho

out = []
def P(s=""):
    out.append(s); print(s, flush=True)

# ==================================================================================================
# 0. Convention (E081/E085/E086, reprise) : zero de rang n -> Occ=p(n), p_min=p(n+1)
# ==================================================================================================
n1, n2 = 1, 2
Occ1, pmin1 = p(n1), p(n1 + 1)     # Occ(z1)=2=p_n,   pmin(z1)=3=p_(n+1)  -- edge de z1
Occ2, pmin2 = p(n2), p(n2 + 1)     # Occ(z2)=3=p_(n+1)=pmin1 (RACCORD), pmin(z2)=5=p_(n+2) -- edge de z2

g1 = pmin1 - Occ1                   # g_n = 3-2 = 1       (edge de z1, plancher universel)
g2 = pmin2 - Occ2                   # g_(n+1) = 5-3 = 2   (edge de z2, Occ2=3>2 -> plancher FORT applicable)
r1 = math.log(pmin1 / Occ1)         # r_n = log(p_(n+1)/p_n)     -- edge de z1
r2 = math.log(pmin2 / Occ2)         # r_(n+1) = log(p_(n+2)/p_(n+1)) -- edge de z2, au RACCORD partage
dTheta1 = T1 * r1
dTheta2 = T2 * r2

P("# E115 -- Couplage inter-Tours, deux premiers zeros ON reels publies (Odlyzko) : "
  "ON=separation VERTICALE (ΔT), OFF=separation LATERALE (Δβ, meme T)")
P()
P(f"z1 : rang n={n1}, T1={T1:.9f}, Occ(z1)={Occ1}, p_min(z1)={pmin1}, g_n={g1} (=g_1, apres le premier "
  f"premier '2' -- plancher universel g≥1 seul applicable ici, `primeGap_ge_one`)")
P(f"z2 : rang n={n2}, T2={T2:.9f}, Occ(z2)={Occ2}, p_min(z2)={pmin2} — le raccord partage "
  f"p_min(z1)=Occ(z2)={pmin1} EST le pivot commun p_(n+1) de la note de l'auteur")
P(f"edge de z2 (Occ(z2)={Occ2} -> p_min(z2)={pmin2}) : g_(n+1)={g2}, et Occ(z2)={Occ2}>2 -> "
  f"le plancher FORT (`primeGap_ge_two_of_two_lt`) s'applique deja a ce cran, pas seulement le "
  f"plancher universel (`primeGap_ge_one`).")
P()

# ==================================================================================================
# 1. Objets ON (verticaux) — ΔT, densification (S_n type Montgomery), D_V
# ==================================================================================================
dT = T2 - T1
mean_spacing_1 = 2 * math.pi / math.log(T1 / (2 * math.pi))
S1 = dT * math.log(T1 / (2 * math.pi)) / (2 * math.pi)   # = dT / mean_spacing_1
D_V = dT / mean_spacing_1

P("## A. Separation ON (verticale) — z1, z2, deux vrais zeros distincts")
P()
P(f"- ΔT = T2 − T1 = {dT:.9f}")
P(f"- espacement moyen local (asymptotique classique, Riemann–von Mangoldt, PAS un theoreme "
  f"de ce depot) 2π/log(T1/2π) = {mean_spacing_1:.9f}")
P(f"- S_1 = ΔT·log(T1/2π)/(2π) = {S1:.9f} (normalisation type Montgomery, deja mesuree E114 sur "
  f"5000 zeros, stable ~1 — coherent ici sur ce seul couple)")
P(f"- D_V := ΔT / (2π/log(T1/2π)) = {D_V:.9f}  (= S_1, memes deux nombres, ecrit deux fois "
  f"pour matcher la notation de l'auteur — PAS un theoreme, un observable experimental)")
P()

# ==================================================================================================
# 2. Objets OFF (lateraux) — controle synthetique (beta,T1) vs (1-beta,T1), meme T, meme q pivot
# ==================================================================================================
BETA_OFF = 0.4
dphi_actual = phi(BETA_OFF, T1) - phi(1 - BETA_OFF, T1)     # = delta_mirror EXACT (radians), tout q
dphi_bound = (1 - 2 * BETA_OFF) / T1                          # borne compilee (mirror_translation_lt)
pas_de_tour = math.pi / T1
D_H = dphi_actual / pas_de_tour

P("## B. Separation OFF (laterale) — controle synthetique meme T1, beta=0,4 / 0,6")
P()
P(f"- δ_mirror(β,T1) = φ(β,T1) − φ(1−β,T1) = {dphi_actual:.9f} rad "
  f"(VALEUR EXACTE, `phase_identity` ; independant de q)")
P(f"- borne compilee `mirror_translation_lt` : 0 < δ_mirror < (1−2β)/T1 = {dphi_bound:.9f} "
  f"({'OK' if 0 < dphi_actual < dphi_bound else 'ECHEC'} — controle de coherence)")
P(f"- pas de Tour (increment de phase par anneau) = π/T1 = {pas_de_tour:.9f}")
P(f"- D_H := δ_mirror / (π/T1) = {D_H:.9f}  (normalisation EXPERIMENTALE proposee par l'auteur, "
  f"jamais declaree canonique — §9/§10 de sa note)")
P()
D2_ON = D_V ** 2 + 0.0
D2_OFF = 0.0 + D_H ** 2
P(f"- D² := D_V²+D_H² : ON = {D2_ON:.9f} (D_H=0, β1=β2=0,5 exactement) ; "
  f"OFF = {D2_OFF:.9f} (D_V=0, meme T par construction du miroir) — deux axes orthogonaux, "
  f"PAS une metrique demontree imposee par les equations.")
P()

# ==================================================================================================
# 3. Identite triviale D_n = (T_{n+1}-T_n)*r_{n+1}, plancher mobile, E_n^inter
# ==================================================================================================
dTheta_sum = dTheta1 + dTheta2
telescoped = T1 * math.log(pmin2 / Occ1)          # T1 · log(p_(n+2)/p_n), somme telescopee des DEUX edges
D_n = dTheta_sum - telescoped
E_inter = dT * r2
floor_universal = T2 * math.log(1 + 1 / Occ2)      # plancher universel : T·log(1+1/p_n), p_n = Occ(z2)
floor_strong = T2 * math.log(1 + 2 / Occ2) if Occ2 > 2 else None   # plancher FORT : Occ(z2)>2 requis

P("## C. Identite triviale (composition, PAS un theoreme Lean ce tour) et plancher mobile")
P()
P(f"- ΔΘ_1 = T1·r_1 = {dTheta1:.9f} (edge {Occ1}->{pmin1}) ; ΔΘ_2 = T2·r_2 = {dTheta2:.9f} "
  f"(edge {Occ2}->{pmin2}, au RACCORD partage)")
P(f"- somme telescopee attendue T1·log(p_min(z2)/Occ(z1)) = T1·log({pmin2}/{Occ1}) = {telescoped:.9f}")
P(f"- D_n := ΔΘ_1+ΔΘ_2 − T1·log(p_min(z2)/Occ(z1)) = {D_n:.9f}")
P(f"- (T2−T1)·r_2 = {E_inter:.9f}  -> identite verifiee a {abs(D_n - E_inter):.2e} pres "
  f"({'OK' if abs(D_n - E_inter) < 1e-9 else 'ECHEC'})")
P(f"- E_n^inter := δT_n·r_(n+1) = {E_inter:.9f} > 0 (ON, δT>0 mesure directement, aucune circularite "
  f"evitee ici — c'est exactement la limite que l'auteur souligne §5 de sa note : cette forme UTILISE "
  f"encore ΔT>0, elle n'etablit rien de nouveau seule)")
P(f"- pour OFF (δT=0 par construction du miroir) : E_n^inter^OFF = 0 necessairement")
P(f"- plancher mobile compile sur l'edge de z2 (Occ(z2)={Occ2}>2 -> `primeGap_ge_two_of_two_lt` "
  f"applicable) : ΔΘ_2 ≥ T2·log(1+2/Occ(z2)) = {floor_strong:.9f} ; mesure reelle ΔΘ_2={dTheta2:.9f} "
  f"({'OK, borne tenue (egalite exacte : r_n=log(1+g_n/p_n) est une identite, pas seulement une borne)' if abs(dTheta2 - floor_strong) < 1e-9 else 'OK, borne stricte tenue' if dTheta2 >= floor_strong - 1e-12 else 'ECHEC'})")
P()

# ==================================================================================================
# FIGURE A -- vue analytique reelle (beta,T), echelles numeriques explicites, ON vertical / OFF lateral
# ==================================================================================================
figA, (axFull, axZoom) = plt.subplots(1, 2, figsize=(13.5, 6.2), dpi=130,
                                       gridspec_kw=dict(width_ratios=[1.3, 1]))

axFull.plot([0.5, 0.5], [T1, T2], "-", color="#1a1a1a", lw=2.2, zorder=2)
axFull.plot([0.5], [T1], "o", color="#0b7d2b", ms=11, zorder=4, label="z1 (ON, T1)")
axFull.plot([0.5], [T2], "o", color="#8e44ad", ms=11, zorder=4, label="z2 (ON, T2)")
axFull.annotate(f"ΔT={dT:.4f}", (0.5, (T1 + T2) / 2), textcoords="offset points", xytext=(12, 0),
                 fontsize=9, color="#1a1a1a", weight="bold")

axFull.plot([BETA_OFF, 1 - BETA_OFF], [T1, T1], "-", color="#c0392b", lw=2.2, zorder=2)
axFull.plot([BETA_OFF], [T1], "s", color="#c0392b", ms=10, zorder=4, label="(β,T1) SYNTHETIQUE")
axFull.plot([1 - BETA_OFF], [T1], "s", color="#e67e22", ms=10, zorder=4, label="(1−β,T1) SYNTHETIQUE")
axFull.annotate(f"δβ={1-2*BETA_OFF:.2f}\n(δ_mirror={dphi_actual:.4f} rad)", (0.5, T1),
                 textcoords="offset points", xytext=(0, -26), fontsize=8, color="#c0392b", ha="center")

axFull.axvline(0.5, color="#999999", lw=0.6, ls=":", zorder=0)
axFull.set_xlim(-0.02, 1.02); axFull.set_ylim(T1 - 2, T2 + 2)
axFull.set_xlabel("β (unite reelle)"); axFull.set_ylabel("T (unite reelle, meme echelle que β×1)")
axFull.set_title("Vue analytique reelle (β,T) — echelles NUMERIQUES explicites\n"
                  "(1 unite β = 1 unite T sur cet axe : ON domine visuellement)", fontsize=9.5)
axFull.legend(fontsize=7, loc="center left")
axFull.grid(alpha=0.25)

# zoom honnete sur le segment OFF (trop petit pour etre vu a l'echelle ON)
axZoom.plot([BETA_OFF, 1 - BETA_OFF], [T1, T1], "-", color="#c0392b", lw=2.5, zorder=2)
axZoom.plot([BETA_OFF], [T1], "s", color="#c0392b", ms=13, zorder=4)
axZoom.plot([1 - BETA_OFF], [T1], "s", color="#e67e22", ms=13, zorder=4)
axZoom.plot([0.5], [T1], "x", color="#1a1a1a", ms=10, zorder=5, label="β=0,5 (repere ON)")
axZoom.set_xlim(BETA_OFF - 0.05, 1 - BETA_OFF + 0.05)
axZoom.set_ylim(T1 - 0.15, T1 + 0.15)
axZoom.set_xlabel("β"); axZoom.set_ylabel("T")
axZoom.set_title(f"ZOOM etiquete sur le segment OFF, meme T1={T1:.4f}\n"
                  f"(echelle T ici : ±0,15 -- a comparer aux ±2 du panneau de gauche)", fontsize=9)
axZoom.legend(fontsize=7)
axZoom.grid(alpha=0.3)
figA.suptitle("FIGURE A — E115 : ON=segment VERTICAL (β fixe, T varie) contre OFF=segment LATERAL "
              "(T fixe, β varie), deux premiers zeros reels", fontsize=11)
figA.tight_layout(rect=[0, 0, 1, 0.91])
outA = os.path.join(HERE, "e115_figA_analytic_plane_scaled.png")
figA.savefig(outA); plt.close(figA)

# ==================================================================================================
# FIGURE B -- vue Tour logarithmique : z1, z2 (ON), raccord partage pmin1=Occ2 ; OFF a T1 en overlay
# ==================================================================================================
figB = plt.figure(figsize=(16.5, 6.6), dpi=130)
gsB = gridspec.GridSpec(1, 3, wspace=0.30)

def draw_tower_labeled(ax, b, T, entry_q, exit_q, k, title, occ_label=None, occ_q=None,
                        shared_label=None, shared_q=None):
    qmax = ray(b, T, k + 2) * 1.15
    pts = spiral(b, T, qmax)
    ax.plot(pts.real, pts.imag, color="#3060a0", lw=1.1, zorder=1)
    ax.axhline(0, color="black", lw=0.5); ax.axvline(0, color="black", lw=0.35)
    qe, pe = contact_point(b, T, k)
    ql, pl = contact_point(b, T, k + 1)
    ax.plot([0, pe.real], [0, pe.imag], color="#0b7d2b", lw=1.0, zorder=2)
    ax.plot(pe.real, pe.imag, "s", color="#0b7d2b", ms=8, zorder=4)
    ax.annotate(f"C⁻={qe:.3f}", (pe.real, pe.imag), textcoords="offset points", xytext=(0, -20),
                fontsize=7.5, color="#0b7d2b", ha="center", weight="bold")
    ax.plot([0, pl.real], [0, pl.imag], color="#c0392b", lw=1.0, zorder=2)
    ax.plot(pl.real, pl.imag, "^", color="#c0392b", ms=8, zorder=4)
    ax.annotate(f"C⁺={ql:.3f}", (pl.real, pl.imag), textcoords="offset points", xytext=(0, 16),
                fontsize=7.5, color="#c0392b", ha="center", weight="bold")
    rho = complex(b, T)
    p_piv = (exit_q ** rho) / rho
    ax.plot(p_piv.real, p_piv.imag, "*", color="#8e44ad", ms=16, zorder=5)
    ax.annotate(f"p_min={exit_q}", (p_piv.real, p_piv.imag), textcoords="offset points",
                xytext=(8, 10), fontsize=8, color="#8e44ad", weight="bold")
    if occ_q is not None:
        p_occ = (occ_q ** rho) / rho
        ax.plot(p_occ.real, p_occ.imag, "D", color="#e67e22", ms=7, zorder=4)
        ax.annotate(occ_label, (p_occ.real, p_occ.imag), textcoords="offset points",
                    xytext=(-10, -30), fontsize=7.5, color="#e67e22")
    ax.set_aspect("equal", adjustable="datalim")
    ax.grid(alpha=0.25)
    ax.set_title(title, fontsize=9)
    ax.text(0.02, 0.02, f"β={b}  T={T:.6f}", transform=ax.transAxes, fontsize=7, va="bottom",
            bbox=dict(boxstyle="round", fc="white", ec="#888888", alpha=0.85))

k1 = coord(0.5, T1, pmin1)
k2 = coord(0.5, T2, pmin2)
axZ1 = figB.add_subplot(gsB[0, 0])
draw_tower_labeled(axZ1, 0.5, T1, Occ1, pmin1, k1,
                    f"Tour z1 (ON) — T1={T1:.4f}\np_min(z1)={pmin1} = RACCORD PARTAGE",
                    occ_label=f"Occ(z1)={Occ1}", occ_q=Occ1)
axZ2 = figB.add_subplot(gsB[0, 1])
draw_tower_labeled(axZ2, 0.5, T2, Occ2, pmin2, k2,
                    f"Tour z2 (ON) — T2={T2:.4f}\nOcc(z2)={Occ2} = RACCORD PARTAGE = p_min(z1)",
                    occ_label=f"Occ(z2)={Occ2}", occ_q=Occ2)

axOff = figB.add_subplot(gsB[0, 2])
axOff.axhline(0, color="black", lw=0.5); axOff.axvline(0, color="black", lw=0.35)
k_off1 = coord(BETA_OFF, T1, pmin1)
k_off2 = coord(1 - BETA_OFF, T1, pmin1)
for b, lbl, col, kk in [(BETA_OFF, f"SYNTH β={BETA_OFF}", "#c0392b", k_off1),
                        (1 - BETA_OFF, f"SYNTH β={1-BETA_OFF}", "#e67e22", k_off2)]:
    qmax = ray(b, T1, max(k_off1, k_off2) + 2) * 1.1
    pts = spiral(b, T1, qmax)
    axOff.plot(pts.real, pts.imag, color=col, lw=1.1, ls="--", zorder=1, label=lbl)
    qe, pe = contact_point(b, T1, kk)
    ql, pl = contact_point(b, T1, kk + 1)
    axOff.plot(pe.real, pe.imag, "s", color=col, ms=7, zorder=4)
    axOff.plot(pl.real, pl.imag, "^", color=col, ms=7, zorder=4)
axOff.set_aspect("equal", adjustable="datalim")
axOff.grid(alpha=0.25)
axOff.legend(fontsize=7, loc="lower right")
axOff.set_title(f"Controle OFF synthetique, MEME T1={T1:.4f}\nanneau ancre q=p_min(z1)={pmin1} — "
                 f"deux Tours presque superposees (δ_mirror={dphi_actual:.4f} rad, petit)", fontsize=9)

figB.suptitle("FIGURE B — Vue Tour logarithmique : ON (deux Tours, hauteurs distinctes, raccord premier "
              f"partage p_min(z1)=Occ(z2)={pmin1}) contre OFF (deux Tours, meme hauteur, quasi-superposees)",
              fontsize=11)
figB.tight_layout(rect=[0, 0, 1, 0.90])
outB = os.path.join(HERE, "e115_figB_tower_log_view.png")
figB.savefig(outB); plt.close(figB)

# ==================================================================================================
# FIGURE C -- vue normalisee : D_V, D_H, D^2 -- ON vs OFF, deux axes orthogonaux
# ==================================================================================================
figC, (axBar, axScatter) = plt.subplots(1, 2, figsize=(12.5, 5.6), dpi=130)

labels = ["D_V (vertical)", "D_H (lateral)", "D² = D_V²+D_H²"]
on_vals = [D_V, 0.0, D2_ON]
off_vals = [0.0, D_H, D2_OFF]
xpos = np.arange(len(labels))
w = 0.35
axBar.bar(xpos - w/2, on_vals, width=w, color="#0b7d2b", label="ON (z1,z2 reels)")
axBar.bar(xpos + w/2, off_vals, width=w, color="#c0392b", label="OFF (synthetique, meme T1)")
axBar.set_xticks(xpos); axBar.set_xticklabels(labels, fontsize=8)
axBar.set_ylabel("valeur (normalisation experimentale, PAS canonique)")
axBar.set_title("Separations normalisees D_V / D_H / D² — ON vs OFF", fontsize=10)
axBar.legend(fontsize=8); axBar.grid(alpha=0.3, axis="y")
for i, v in enumerate(on_vals):
    axBar.annotate(f"{v:.4f}", (xpos[i]-w/2, v), textcoords="offset points", xytext=(0,3),
                    fontsize=7, ha="center")
for i, v in enumerate(off_vals):
    axBar.annotate(f"{v:.4f}", (xpos[i]+w/2, v), textcoords="offset points", xytext=(0,3),
                    fontsize=7, ha="center")

axScatter.plot([0], [D_V], "o", color="#0b7d2b", ms=14, label="ON : (D_H=0, D_V>0)")
axScatter.plot([D_H], [0], "o", color="#c0392b", ms=14, label="OFF : (D_V=0, D_H>0)")
axScatter.axhline(0, color="black", lw=0.6); axScatter.axvline(0, color="black", lw=0.6)
axScatter.set_xlabel("D_H (lateral, normalise)"); axScatter.set_ylabel("D_V (vertical, normalise)")
axScatter.set_title("Deux axes orthogonaux (observation, PAS une preuve\nqu'aucune autre direction "
                     "n'existe)", fontsize=9.5)
axScatter.legend(fontsize=8); axScatter.grid(alpha=0.3)
axScatter.set_xlim(-0.1, max(D_H, D_V) * 1.3); axScatter.set_ylim(-0.1, max(D_H, D_V) * 1.3)

figC.suptitle("FIGURE C — Vue normalisee experimentale : ON occupe l'axe vertical, OFF l'axe lateral, "
              "sur ce seul couple de zeros reels", fontsize=10.5)
figC.tight_layout(rect=[0, 0, 1, 0.90])
outC = os.path.join(HERE, "e115_figC_normalized_axes.png")
figC.savefig(outC); plt.close(figC)

# ==================================================================================================
# Sortie texte finale
# ==================================================================================================
P("## D. Figures produites")
P(f"- `{os.path.basename(outA)}` : plan analytique (β,T) reel, ON=segment vertical, OFF=segment "
  f"lateral (zoom etiquete a droite, echelle honnete).")
P(f"- `{os.path.basename(outB)}` : vue Tour logarithmique, z1/z2 (ON, raccord premier partage "
  f"p_min(z1)=Occ(z2)={pmin1}) contre paire OFF synthetique a T1 (quasi-superposees).")
P(f"- `{os.path.basename(outC)}` : D_V/D_H/D² normalises, ON vs OFF, deux axes distincts sur ce couple.")
P()
P("## E. Verdict honnete (correction explicite du vocabulaire, suite a la relecture demandee par l'auteur)")
P("Ce script NE DEMONTRE PAS que les Tours OFF « s'attirent » au sens d'une dynamique (le mot exige un "
  "gradient oriente qui REDUIT une distance quand elle varie — non teste ici). Ce qui est etabli, "
  "compile et maintenant visualise a l'echelle reelle :")
P(f"- ON (z1,z2 reels) : Δβ=0 (β=0,5 exactement pour les deux), ΔT={dT:.6f}>0, D_V={D_V:.4f} — "
  f"separation VERTICALE, aucune separation laterale.")
P(f"- OFF (synthetique, meme T1) : ΔT=0 par construction du miroir, δ_mirror={dphi_actual:.6f} rad>0, "
  f"D_H={D_H:.4f} — separation LATERALE seule, borne `mirror_translation_lt` verifiee "
  f"({dphi_actual:.6f} < {dphi_bound:.6f}).")
P(f"- L'identite D_n=(T2−T1)·r_2 tient exactement ({abs(D_n-E_inter):.2e} d'ecart) — composition "
  f"triviale de faits deja compiles, PAS un nouveau theoreme Lean ce tour ; E_n^inter UTILISE encore "
  f"ΔT>0 dans sa definition (l'auteur le souligne lui-meme §5) — ne prouve donc rien de circulaire-libre.")
P(f"- Plancher mobile (`primeGap_ge_two_of_two_lt`, deja compile) verifie sur ΔΘ_2 : "
  f"{dTheta2:.6f} ≥ {floor_strong:.6f}.")
P("- D_V/D_H/D² restent des normalisations EXPERIMENTALES proposees par l'auteur (§9/§10 de sa note), "
  "PAS des metriques demontrees imposees par les equations — aucune declaration de canonicite n'est "
  "faite ici, conformement a l'exigence explicite.")
P("- Metaphore corrigee, suivant l'avis du maitre mathematicien consulte : ON = separation spectrale "
  "verticale (motivee par Montgomery/GUE, jamais importee comme premisse) ; OFF = confinement miroir "
  "LATERAL a hauteur constante, O(1/T) — pas encore une force attractive demontree.")
P()
P("BORNÉ : D_H << D_V sur ce seul couple de zeros reels (0,063 vs 0,888) ; aucune extrapolation "
  "asymptotique faite ici (contrairement a la note de l'auteur §4, dont la limite T→∞ n'est PAS testee "
  "par ce script — candidate pour un futur E116 sur 5000 zeros).")
P("NON DÉMONTRÉ : toute dynamique attractive/repulsive orientee ; toute metrique D canonique ; tout "
  "lien entre D_V/D_H et une contradiction OFF/ON.")
P("SÉLECTIONS : Terminal/TranslationVsProgression.lean (`mirror_translation_lt`), "
  "Terminal/MirrorFrequency.lean (`phase_increment_eq_pi_span`), Terminal/ContinuousProgression.lean "
  "(`primeGap_ge_one`, `primeGap_ge_two_of_two_lt`, plancher mobile), E114 (S_n, cite). RH_FOUND=FALSE.")

with open(os.path.join(HERE, "e115_inter_tower_coupling_published_output.md"), "w") as f:
    f.write("\n".join(out) + "\n")
