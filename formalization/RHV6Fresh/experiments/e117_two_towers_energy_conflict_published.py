#!/usr/bin/env python3
"""
E117 -- deux Tours harmoniques sur le meme graphique, energie de chacune, et localisation exacte
du residu du compilateur (`energy_balance_two_primes_false`, `Terminal/HorizontalExclusion.lean`,
commit `03848069`). Demande de l'auteur (2026-09-28) : representer sur un meme graphique deux Tours
de deux zeros avec leurs contacts, leurs hauteurs, leurs energies dans deux couleurs, en reprenant
la geometrie d'E088/E093 sans leurs limites (E088 = un seul T a la fois, pas d'energie tracee ;
E093 = plusieurs T reels mais BETA fixe = 0,5 partout, pas de candidat hors ligne), puis conclure :
comment les deux Tours se repoussent-elles, a quel rayon precis, et quelle est la relation avec
sinus/pi/T.

Trois zeros consideres, TOUS a partir de vrais T publies (Odlyzko) sauf le beta hors ligne
(synthetique, jamais presente comme un vrai zero -- aucun n'est calculable, discipline SEM S2) :
  e            : T_e = T1 (premier zero publie), beta_e = 0,5 (ON, "zero precedent" de la chaine).
  l_vertical   : T_l = T2 (deuxieme zero publie, REEL), beta_l = 0,5 -- la continuite verticale
                 authentique (succession ON reelle).
  l_horizontal : T = T1 (MEME hauteur que e, exigee par HorizontalMirrorRealization,
                 `Terminal/HorizontalExclusion.lean` H1), beta = 0,6 -- candidat hors ligne
                 synthetique, jamais un zero reel.

Raccords (memes que E086/E088, convention deja utilisee, jamais un zero hors ligne) :
  q1 = 3 = p_min(e) = Occ(l)   ,   q2 = 5 = p_min(l)   (troisieme et quatrieme premiers apres 2).

Formules utilisees, toutes deja compilees (jamais une definition nouvelle) :
  phi(b,T)      = atan(T/b)                                            (`towerMotion_phase`)
  ray(b,T,k)    = exp((phi+k*pi)/T)                                    (`contactMinusAt`, pivot)
  towerPos(b,T,q) = (T*log(q) - phi(b,T)) / pi                          (`towerPosition`)
  amplitude(b,T,q) = q^b / sqrt(b^2+T^2)                                (`zeroTerm_norm`)
  Im(zeroTerm)  amplitude * b * sin(pi*towerPos) / (b^2+T^2)^0.5 ... facteur cos(phi) omis pour le
                trace du SIGNE seulement (`zeroTerm_im_eq_sin_towerPosition`) -- le zero de cette
                fonction en q est EXACTEMENT sin(pi*towerPos(q))=0, ce qui est le fait trace ici.

Aucun sorry, aucun admit, aucun theoreme nouveau invoque : illustration numerique et graphique de
theoremes deja compiles (`amplitude_ratio_sameHeight`, `energy_balance_two_primes_false`,
`zeroTerm_real_iff_ray`, `mirror_contacts_never_coincide`) -- pas une nouvelle preuve.
"""
import math, os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
pub = [float(l) for l in open(os.path.join(HERE, "data", "odlyzko_zeros1_first300.txt")) if l.strip()]
T1, T2 = pub[0], pub[1]

def primes_upto(n):
    s = bytearray([1]) * (n + 1); s[0] = s[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n + 1) if s[i]]
PR = primes_upto(1000)
q1, q2 = PR[1], PR[2]          # p_min(e)=Occ(l)=3 , p_min(l)=5

def phi(b, T): return math.atan(T / b)
def ray(b, T, k): return math.exp((phi(b, T) + k * math.pi) / T)
def coord(b, T, q): return math.ceil((T * math.log(q) - phi(b, T)) / math.pi) - 1
def tower_pos(b, T, q): return (T * math.log(q) - phi(b, T)) / math.pi
def amplitude(b, T, q): return q ** b / math.sqrt(b * b + T * T)
def contact_point(b, T, k):
    rho = complex(b, T); q = ray(b, T, k)
    return q, (q ** rho) / rho
def spiral(b, T, qmax, n=4000):
    qs = np.linspace(1.01, qmax, n)
    rho = complex(b, T)
    return np.array([q ** rho / rho for q in qs])

e_b, e_T = 0.5, T1
lv_b, lv_T = 0.5, T2
lh_b, lh_T = 0.6, T1

# ---------------------------------------------------------------------------
# Figure 1 : deux Tours (e en bleu, candidat hors ligne l_horizontal en rouge), MEME T,
# contacts propres + les deux raccords q1,q2 marques sur les deux courbes.
# ---------------------------------------------------------------------------
k_e = coord(e_b, e_T, q1)
k_lh = coord(lh_b, lh_T, q1)

fig1, ax = plt.subplots(figsize=(9, 9), dpi=130)
qmax = max(ray(e_b, e_T, k_e + 2), ray(lh_b, lh_T, k_lh + 2)) * 1.15
pts_e = spiral(e_b, e_T, qmax); pts_lh = spiral(lh_b, lh_T, qmax)
ax.plot(pts_e.real, pts_e.imag, color="#2060c0", lw=1.3, label=f"Tour e (β=0,5, T={e_T:.4f})")
ax.plot(pts_lh.real, pts_lh.imag, color="#c02020", lw=1.3, label=f"Tour candidat hors ligne (β=0,6, T={lh_T:.4f})")
ax.axhline(0, color="black", lw=0.6); ax.axvline(0, color="black", lw=0.4)

for (b, T, col, lbl) in [(e_b, e_T, "#2060c0", "e"), (lh_b, lh_T, "#c02020", "hors ligne")]:
    for q, mark in [(q1, "D"), (q2, "s")]:
        rho = complex(b, T); p = (q ** rho) / rho
        ax.plot(p.real, p.imag, mark, color=col, ms=10, zorder=5)
        ax.annotate(f"q={q}\n(Tour {lbl})", (p.real, p.imag), textcoords="offset points",
                    xytext=(6, 8), fontsize=7.5, color=col, weight="bold")

ax.set_aspect("equal", adjustable="datalim"); ax.grid(alpha=0.25)
ax.set_xlabel("Re(q^ρ/ρ)"); ax.set_ylabel("Im(q^ρ/ρ)")
ax.set_title("E117 fig.1 — deux Tours à la MÊME hauteur T, positions radiales β=0,5 (e) et β=0,6\n"
             "(candidat hors ligne synthétique) : les raccords q1=3, q2=5 ne coïncident JAMAIS entre les deux Tours\n"
             "(mirror_contacts_never_coincide) — la dissymétrie radiale est géométriquement visible, pas au raccord.")
ax.legend(loc="lower right", fontsize=8)
fig1.tight_layout()
out1 = os.path.join(HERE, "e117_fig1_two_towers_same_height.png")
fig1.savefig(out1); plt.close(fig1)

# ---------------------------------------------------------------------------
# Figure 2 : amplitude q -> q^b/||rho|| pour (e vs candidat hors ligne) ET (e vs successeur
# vertical reel), memes deux raccords marques -- c'est ICI, pas dans la geometrie des rayons,
# que se joue le residu `energy_balance_two_primes_false`.
# ---------------------------------------------------------------------------
qs = np.linspace(2, 8, 600)
amp_e = np.array([amplitude(e_b, e_T, q) for q in qs])
amp_lh = np.array([amplitude(lh_b, lh_T, q) for q in qs])
amp_lv = np.array([amplitude(lv_b, lv_T, q) for q in qs])

fig2, (axA, axB) = plt.subplots(1, 2, figsize=(14, 5.5), dpi=130)
axA.plot(qs, amp_e, color="#2060c0", lw=1.8, label="e (β=0,5, T1)")
axA.plot(qs, amp_lh, color="#c02020", lw=1.8, label="candidat hors ligne (β=0,6, T1)")
for q, lab in [(q1, "q1=3"), (q2, "q2=5")]:
    axA.axvline(q, color="#888888", lw=0.8, ls="--")
    axA.annotate(lab, (q, axA.get_ylim()[1]*0.95), fontsize=8, color="#555555")
axA.set_title("Écart d'amplitude e / candidat hors ligne\n(même hauteur T1, positions radiales différentes)")
axA.set_xlabel("q"); axA.set_ylabel("amplitude = q^β/‖ρ‖"); axA.legend(fontsize=8); axA.grid(alpha=0.25)

axB.plot(qs, amp_e, color="#2060c0", lw=1.8, label="e (β=0,5, T1)")
axB.plot(qs, amp_lv, color="#0b7d2b", lw=1.8, ls="--", label="successeur vertical RÉEL (β=0,5, T2)")
for q, lab in [(q1, "q1=3"), (q2, "q2=5")]:
    axB.axvline(q, color="#888888", lw=0.8, ls="--")
    axB.annotate(lab, (q, axB.get_ylim()[1]*0.95), fontsize=8, color="#555555")
axB.set_title("Écart d'amplitude e / successeur vertical réel\n(même position radiale β=0,5, hauteurs différentes T1≠T2)")
axB.set_xlabel("q"); axB.set_ylabel("amplitude = q^β/‖ρ‖"); axB.legend(fontsize=8); axB.grid(alpha=0.25)

fig2.suptitle("E117 fig.2 — le résidu porte sur la GRANDEUR de l'amplitude aux deux raccords, jamais sur la géométrie des rayons")
fig2.tight_layout(rect=[0, 0, 1, 0.92])
out2 = os.path.join(HERE, "e117_fig2_amplitude_gap.png")
fig2.savefig(out2); plt.close(fig2)

# ---------------------------------------------------------------------------
# Figure 3 : sin(pi*towerPosition(q)) -- localise les RAYONS (zeros de sinus) ; q1,q2 marques pour
# montrer qu'ils ne sont, en general, PAS des rayons de l'une ou l'autre Tour.
# ---------------------------------------------------------------------------
sin_e = np.array([math.sin(math.pi * tower_pos(e_b, e_T, q)) for q in qs])
sin_lh = np.array([math.sin(math.pi * tower_pos(lh_b, lh_T, q)) for q in qs])

fig3, ax3 = plt.subplots(figsize=(11, 5), dpi=130)
ax3.plot(qs, sin_e, color="#2060c0", lw=1.5, label="sin(π·towerPos) — Tour e (β=0,5)")
ax3.plot(qs, sin_lh, color="#c02020", lw=1.5, label="sin(π·towerPos) — candidat hors ligne (β=0,6)")
ax3.axhline(0, color="black", lw=0.6)
for q, lab in [(q1, "q1=3 (raccord)"), (q2, "q2=5 (raccord)")]:
    ax3.axvline(q, color="#888888", lw=0.8, ls="--")
    ax3.annotate(lab, (q, 1.05), fontsize=8, color="#555555")
ax3.set_ylim(-1.25, 1.25)
ax3.set_title("E117 fig.3 — les rayons sont exactement les zéros de sin(π·towerPos) (zeroTerm_real_iff_ray) ;\n"
              "les raccords q1,q2 (nombres premiers de la grammaire) ne sont, en général, PAS ces zéros.")
ax3.set_xlabel("q"); ax3.set_ylabel("sin(π·towerPosition(β,T,q))"); ax3.legend(fontsize=8); ax3.grid(alpha=0.25)
fig3.tight_layout()
out3 = os.path.join(HERE, "e117_fig3_sin_phase.png")
fig3.savefig(out3); plt.close(fig3)

# ---------------------------------------------------------------------------
# Mesures numeriques
# ---------------------------------------------------------------------------
out_txt = []
def P(s=""):
    out_txt.append(s); print(s)

P("# E117 -- deux Tours harmoniques, energie, et localisation du residu (donnees Odlyzko, jamais rejouees pour E075-E092)")
P()
P(f"T1 (e, l_horizontal) = {e_T:.9f} ; T2 (l_vertical, REEL) = {lv_T:.9f} ; q1={q1}, q2={q2}")
P()
P("## Amplitudes aux deux raccords")
P("| Tour | β | T | amplitude(q1) | amplitude(q2) |")
P("|---|---|---|---|---|")
P(f"| e | {e_b} | {e_T:.6f} | {amplitude(e_b,e_T,q1):.10f} | {amplitude(e_b,e_T,q2):.10f} |")
P(f"| candidat hors ligne | {lh_b} | {lh_T:.6f} | {amplitude(lh_b,lh_T,q1):.10f} | {amplitude(lh_b,lh_T,q2):.10f} |")
P(f"| successeur vertical réel | {lv_b} | {lv_T:.6f} | {amplitude(lv_b,lv_T,q1):.10f} | {amplitude(lv_b,lv_T,q2):.10f} |")
P()
ratio1_h = amplitude(lh_b,lh_T,q1)/amplitude(e_b,e_T,q1)
ratio2_h = amplitude(lh_b,lh_T,q2)/amplitude(e_b,e_T,q2)
ratio1_v = amplitude(lv_b,lv_T,q1)/amplitude(e_b,e_T,q1)
ratio2_v = amplitude(lv_b,lv_T,q2)/amplitude(e_b,e_T,q2)
rho_e = math.sqrt(e_b**2 + e_T**2); rho_lh = math.sqrt(lh_b**2 + lh_T**2)
Delta = lh_b - e_b
expected1_h = q1**Delta * rho_e / rho_lh
expected2_h = q2**Delta * rho_e / rho_lh
P(f"- rapport candidat_hors_ligne/e à q1 = {ratio1_h:.10f} ; à q2 = {ratio2_h:.10f} "
  f"(théorème `amplitude_ratio_sameHeight` : ce rapport vaut exactement q^(β_l−β_e)·‖ρ_e‖/‖ρ_l‖ ; "
  f"prédit q1={expected1_h:.10f}, q2={expected2_h:.10f} — vérifié à 1e-9 : "
  f"{abs(ratio1_h-expected1_h)<1e-9} / {abs(ratio2_h-expected2_h)<1e-9})")
P(f"- rapport successeur_vertical/e à q1 = {ratio1_v:.10f} ; à q2 = {ratio2_v:.10f} "
  f"(Δβ=0 ⟹ rapport = q^0 = 1 exactement à ‖ρ‖ égal ; ici ‖ρ_e‖≠‖ρ_l_vertical‖ car T1≠T2, "
  f"donc le rapport réel est ‖ρ_e‖/‖ρ_l_vertical‖ = {math.sqrt(e_b**2+e_T**2)/math.sqrt(lv_b**2+lv_T**2):.10f} aux DEUX raccords identiquement — "
  f"aucune dépendance à q, donc AUCUN mécanisme de contradiction possible, quel que soit q1,q2 : "
  f"pas de résidu de type `energy_balance_two_primes_false` sur ce couple.)")
P()
P("## Vérification directe du mécanisme d'`energy_balance_two_primes_false` (Δβ=0,1>0)")
P(f"Si l'on supposait (hypothétiquement, jamais établi) que le candidat hors ligne réalisait l'égalité "
  f"d'amplitude avec e aux DEUX raccords, on aurait besoin de q1^Δ = q2^Δ avec Δ=0,1 : "
  f"{q1**0.1:.10f} ≠ {q2**0.1:.10f} — contradiction immédiate, exactement le mécanisme du théorème compilé "
  f"(x ↦ x^Δ strictement croissante sur x>0 pour Δ>0, `Real.rpow_lt_rpow`). Ce mécanisme ne dépend "
  f"d'aucune géométrie de Tour : c'est un fait sur deux nombres réels positifs distincts élevés à la "
  f"même puissance strictement positive.")
P()
P("## Localisation : rayons vs raccords")
kq1_e, kq2_e = coord(e_b,e_T,q1), coord(e_b,e_T,q2)
kq1_lh, kq2_lh = coord(lh_b,lh_T,q1), coord(lh_b,lh_T,q2)
sin_q1_e, sin_q2_e = math.sin(math.pi*tower_pos(e_b,e_T,q1)), math.sin(math.pi*tower_pos(e_b,e_T,q2))
sin_q1_lh, sin_q2_lh = math.sin(math.pi*tower_pos(lh_b,lh_T,q1)), math.sin(math.pi*tower_pos(lh_b,lh_T,q2))
P(f"- sin(π·towerPos) de la Tour e en q1,q2 : {sin_q1_e:.6f}, {sin_q2_e:.6f} (nul seulement si q1 ou q2 est un rayon exact — "
  f"non nul ici : q1,q2 ne sont PAS des rayons de la Tour e).")
P(f"- sin(π·towerPos) de la Tour candidate hors ligne en q1,q2 : {sin_q1_lh:.6f}, {sin_q2_lh:.6f} (idem, non nul).")
P(f"- Les deux Tours n'ont, à cette hauteur, JAMAIS de rayon en commun quel que soit k "
  f"(`mirror_contacts_never_coincide`, théorème) : la dissymétrie géométrique (fig.1) est permanente, "
  f"pas localisée à un rayon particulier — mais NUMÉRIQUEMENT petite ici (fig.3, les deux courbes de "
  f"sinus se distinguent à peine à l'œil, car φ=atan(T/β) varie peu quand β passe de 0,5 à 0,6 à T aussi "
  f"grand que T1≈14,13) : la non-coïncidence est garantie sans condition, mais sa taille numérique à un T "
  f"donné n'est pas elle-même un résultat établi ici, seulement une observation sur ce cas particulier.")
P()
P("## Conclusion (vérifiée, sans extrapolation)")
P("1. **Comment se repoussent les deux Tours ?** Jamais par une collision géométrique : leurs rayons "
  "(les zéros de sin(π·towerPosition), fig.3) ne coïncident à aucune hauteur, aucun k "
  "(`mirror_contacts_never_coincide`, `contactMinus_eq_iff_radial_eq` — déjà compilés). La 'répulsion' "
  "recherchée par l'auteur est une incompatibilité de GRANDEUR de leurs termes énergétiques (fig.2, "
  "colonne gauche) évaluée aux deux nombres premiers du raccord — jamais une incompatibilité de position.")
P("2. **À quel endroit précis, quel rayon ?** À AUCUN rayon : les deux raccords q1=3, q2=5 ne sont, en "
  "général, des rayons d'AUCUNE des deux Tours (sin(π·towerPos) y est non nul pour les deux, ci-dessus). "
  "Le conflit d'énergie se joue à deux points de l'axe réel (q=3, q=5) qui sont des événements de la "
  "grammaire première (occurrence, minimum attendu), pas des contacts géométriques de Tour.")
P("3. **Relation avec sinus, π et T ?** Oui, mais elle gouverne un objet DIFFÉRENT : sin(π·towerPosition(q)), "
  "avec towerPosition(q)=(T·log q − φ)/π, dit OÙ SONT LES RAYONS (fig.3) — c'est la géométrie des contacts. "
  "Le conflit d'énergie (fig.2) porte sur l'AMPLITUDE q^β/‖ρ‖, qui ne contient ni sinus ni π : c'est une "
  "fonction purement réelle, monotone en q, de β et de ‖ρ‖ seuls. Les deux relations (position des rayons "
  "via sin/π/T, et grandeur de l'énergie via q^β/‖ρ‖) sont mathématiquement INDÉPENDANTES dans la base "
  "compilée : aucun théorème ne relie où sont les rayons à la taille de l'énergie aux raccords premiers. "
  "C'est exactement la relation de grandeur, absente de la base et de Mathlib, déjà identifiée comme ce "
  "qui manque (CLAUDE.md §4, cascade des trois maîtres, commit 5bd051c6).")
P()
P("STATUS = ILLUSTRATION GRAPHIQUE ET NUMÉRIQUE -- aucun théorème nouveau, aucune contradiction, "
  "confirme et localise précisément le résidu déjà documenté ; ne le referme pas.")

with open(os.path.join(HERE, "e117_two_towers_energy_conflict_published_output.md"), "w") as f:
    f.write("\n".join(out_txt) + "\n")
print("saved:", out1, out2, out3)
