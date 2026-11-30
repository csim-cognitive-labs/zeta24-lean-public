#!/usr/bin/env python3
"""
E106 -- ce qui force la frontiere "dernier rayon de z_n / entree dans la Tour de z_{n+1}" :
intrinseque ou injecte de l'exterieur ? Suite directe d'E088 (schema 1 : premier zero publie,
T1=14.134725142, C_5(z1)=3.386956682... ~ 3.387, confirme ici a l'identique).

Origine (auteur, verbatim, 2026-09-27), a partir du graphique 1 d'E088 : "Apres le dernier rayon
authentique de z1, C5(z1)~3.387, la trajectoire de z1 pourrait continuer C6(z1), C7(z1),... Mais la
grammaire dit : ce n'est plus cela que nous suivons. [...] QU'EST-CE QUI OBLIGE A QUITTER LA
TRAJECTOIRE DE z_n AU DERNIER RAYON ET A PASSER A LA TOUR DE z_{n+1} ? Si cette decision est
intrinseque a l'evenement/Tour et ne depend pas d'un rang premier injecte de l'exterieur, alors nous
tenons potentiellement exactement le mecanisme que nous cherchions. [...] la paire OFF a meme hauteur
devient particulierement interessante : elle demande deux Tours authentiques distinctes et
successives alors que l'evenement de hauteur ne progresse pas."

Ce script CONFIRME le detail graphique (E088, non rejoue -- recalcule ici a l'identique pour
verification) et repond a la question posee en la decomposant en DEUX questions distinctes deja
compilees separement, jamais melangees avant ce script :

(Q1) RIEN n'oblige la trajectoire de z_n a s'arreter -- la suite des rayons C_k(b,T) est une suite
     geometrique infinie (`ray(b,T,k) = exp((phi+k*pi)/T)`), definie pour tout k. Verifie ci-dessous :
     C_6(z1), C_7(z1), C_8(z1) existent et sont calcules explicitement (Figure 1). Ce qui est "quitte"
     n'est donc PAS un arret physique de la trajectoire -- c'est le choix de LAQUELLE de ces rayons
     compte comme le contact significatif (celui utilise pour le comptage de von Mangoldt). ce choix
     EST deja un theoreme compile et rigide : `pivotCoordinate_isLeast` (`Direct/PivotCell.lean`,
     cascade `TOWER_CONTACT_UNIQUENESS`, auteur 2026-09-27) -- le plus petit k tel que
     q <= C_{k+1}(b,T), q = p_min(z_n). MAIS ce choix depend de q = p_min(z_n), qui n'est PAS derivable
     de (beta,T) seuls -- c'est une reference EXTERNE, injectee par le rang de z_n dans l'enumeration
     des premiers (deja demontre negativement par E088 schema 3, "controle du collage" : forcer deux
     zeros distincts a partager (beta,T) ne force PAS Occ/p_min identiques -- la rigidite tangentielle
     ne porte que sur (beta,T), jamais sur le pivot). Reponse a la premiere moitie de la question de
     l'auteur : NON, ce n'est PAS intrinseque a la seule geometrie (beta,T) de la Tour -- c'est deja
     su et deja compile, pas un mecanisme nouveau.

(Q2) Pour la paire OFF a MEME T (E095, "paire miroir forcee") : z et z* ont des ρ = β+iT DIFFERENTS
     (β != 1-β des que β != 1/2) -- ce sont donc, DES LE DEPART, deux courbes distinctes dans le plan
     complexe (spirales differentes), jamais une seule trajectoire qui se "scinderait". Il n'y a donc
     rien a "quitter" au sens d'une trajectoire partagee. Ce qui reste une vraie question a meme T est
     l'ORDRE entre les deux membres (qui est "z_n", qui est "z_{n+1}" dans l'enumeration) : ceci EST
     deja compile, et EST intrinseque (fonction de (T,beta) du membre SEUL, aucun rang premier
     injecte) -- `PZeroMemberPrecedes`/`thm_zeroMemberPrecedes_iff_height_radial_lex`
     (`RHV3Lean/Objects/ZeroGapGrammar.lean`) : ordre lexicographique, hauteur T d'abord, position
     radiale beta ensuite (a T egal, le plus petit beta precede). C'est exactement le DEUXIEME des
     trois points d'entree de beta deja identifies (CLAUDE.md, 2026-09-27, "beta entre par TROIS
     points"). Verifie numeriquement ci-dessous sur le cas concret (T fixe, beta=0.4 vs beta=0.6).

Verdict honnete, avant tout chiffre : la question de l'auteur avait raison de pointer qu'un mecanisme
existe et qu'il est plus fondamental qu'un simple "infinite de rayons" -- mais ce mecanisme, une fois
decompose, est EXACTEMENT deux faits DEJA compiles et rigides (`pivotCoordinate_isLeast` + p_min
externe ; `thm_zeroMemberPrecedes_iff_height_radial_lex` + intrinseque), deja integres dans la
taxonomie des trois points d'entree de beta et dans TOWER_CONTACT_UNIQUENESS. Ce n'est PAS un
quatrieme canal ni un nouveau levier ouvert : rien ici ne touche C_lecture, rien n'est plus
discriminant que la grammaire mod 6 (qui, elle, est aveugle a beta par construction -- ce mecanisme-ci
EST beta-visible, mais par la route deja connue, phase/tie-break, jamais un ajout).

Statut : NOUVELLE experience (visualisation + verification numerique), aucune reexecution d'E075-E105,
E088 recalcule a l'identique pour confirmation (jamais importe comme fichier, jamais modifie).
"""
import math, os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
pub = [float(l) for l in open(os.path.join(HERE, "data", "odlyzko_zeros1_first300.txt")) if l.strip()]
T1, T2 = pub[0], pub[1]   # deux premiers zeros ON reels publies, jamais rejoues au-dela d'une lecture

def primes_upto(n):
    s = bytearray([1]) * (n + 1); s[0] = s[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n + 1) if s[i]]
PR = primes_upto(60000)
pmin_z1, pmin_z2 = PR[1], PR[2]   # 3, 5 -- substitut de consecutivite (E086/E088)

def phi(b, T): return math.atan(T / b)
def ray(b, T, k): return math.exp((phi(b, T) + k * math.pi) / T)
def coord(b, T, q): return math.ceil((T * math.log(q) - phi(b, T)) / math.pi) - 1
def contact(b, T, k):
    rho = complex(b, T)
    q = ray(b, T, k)
    return q, (q ** rho) / rho
def spiral(b, T, qmax, n=4000):
    qs = np.linspace(1.01, qmax, n)
    rho = complex(b, T)
    return np.array([q**rho / rho for q in qs])

out = []
def P(s=""):
    out.append(s); print(s)

P("# E106 -- frontiere dernier rayon / Tour suivante : intrinseque ou injecte de l'exterieur ?")
P()
P("## Confirmation du detail graphique (E088, schema 1, jamais rejoue -- recalcule ici a l'identique)")
b_on = 0.5
k1 = coord(b_on, T1, pmin_z1)
q_k1, _ = contact(b_on, T1, k1)
q_k1p1, _ = contact(b_on, T1, k1 + 1)
P(f"- T1 (premier zero ON publie) = {T1}")
P(f"- k = pivotCoordinate(0.5, T1, p_min(z1)={pmin_z1}) = {k1}")
P(f"- C_k = C_{k1} = {q_k1:.9f} ; C_(k+1) = C_{k1+1} = {q_k1p1:.9f} (~ 3.387, tel que rapporte)")
match_claim = abs(q_k1p1 - 3.386956682168439) < 1e-9
P(f"- correspond exactement a la valeur citee (3.387) : {'OUI' if match_claim else 'NON'}")
P()

# ---------------------------------------------------------------------------------------------
# (Q1) la trajectoire continue-t-elle reellement au-dela du "dernier rayon" ?
# ---------------------------------------------------------------------------------------------
P("## Q1 -- la trajectoire de z1 s'arrete-t-elle physiquement au dernier rayon (comptage) ?")
extra_ks = [k1 + 2, k1 + 3, k1 + 4]
for kk in extra_ks:
    qkk, _ = contact(b_on, T1, kk)
    P(f"- C_{kk}(z1) = {qkk:.9f} -- EXISTE, calcule explicitement (la suite geometrique ne s'arrete pas)")
P("Reponse : NON. `ray(b,T,k) = exp((phi+k*pi)/T)` est definie pour tout k -- rien n'empeche de "
  "calculer C_6, C_7, C_8. Ce qui est choisi n'est PAS un arret physique, c'est LEQUEL de ces "
  "contacts compte comme reference de comptage -- deja un theoreme compile, rigide, "
  "`pivotCoordinate_isLeast` (`Direct/PivotCell.lean`) : le plus petit k tel que q <= C_(k+1)(b,T), "
  "avec q = p_min(z1) -- q est une donnee EXTERNE (rang de z1 dans l'enumeration des premiers), "
  "jamais derivable de (beta,T) seuls. Deja demontre negativement par E088 schema 3 (controle du "
  "collage) : forcer deux zeros distincts a partager (beta,T) ne force PAS Occ/p_min identiques -- "
  "la rigidite tangentielle ne porte que sur (beta,T), jamais sur le pivot p_min lui-meme.")
P()
P("Consequence sur la Tour SUIVANTE (z2, T2 reel publie != T1) : ce n'est PAS une continuation de la "
  "meme courbe -- rho = beta+iT differe (T change), donc la spirale elle-meme est un objet "
  "geometrique entierement distinct des le depart (Figure 1). Il n'y a rien a 'quitter' au sens "
  "d'une trajectoire partagee entre z1 et z2 : chaque zero a SA PROPRE courbe.")
P()

# ---------------------------------------------------------------------------------------------
# (Q2) paire OFF a MEME T -- deux courbes distinctes des le depart ; l'ordre est intrinseque
# ---------------------------------------------------------------------------------------------
P("## Q2 -- paire OFF a MEME T (E095) : deux Tours authentiques sans progression de hauteur")
T_pair = T1
b_lo, b_hi = 0.4, 0.6   # SYNTHETIQUE, jamais un zero reel (aucun zero OFF connu, CLAUDE.md §4)
rho_lo, rho_hi = complex(b_lo, T_pair), complex(b_hi, T_pair)
P(f"- meme T = {T_pair} pour les deux membres synthetiques etiquetes (beta=0.4 SYNTHETIQUE, "
  f"beta=0.6 SYNTHETIQUE -- jamais un zero reel)")
P(f"- rho(beta=0.4) = {rho_lo} != rho(beta=0.6) = {rho_hi} : deux courbes DIFFERENTES des le depart, "
  f"jamais une seule trajectoire qui se scinderait")
P()
P("### Ordre entre les deux membres a T egal : intrinseque (fonction de (T,beta) SEUL), deja compile")
P("`fnZeroOrderKey(z) := (T(z), beta(z))` (ordre lexicographique) ; "
  "`thm_zeroMemberPrecedes_iff_height_radial_lex` (`RHV3Lean/Objects/ZeroGapGrammar.lean`) : "
  "z precede z' ssi T(z) < T(z'), OU T(z)=T(z') ET beta(z) < beta(z'). A T egal, AUCUN rang "
  "premier n'intervient -- l'ordre ne depend que de (T,beta) du membre lui-meme.")
order_key_lo = (T_pair, b_lo)
order_key_hi = (T_pair, b_hi)
precedes = order_key_lo < order_key_hi
P(f"- clef d'ordre (T,beta=0.4) = {order_key_lo} ; (T,beta=0.6) = {order_key_hi}")
P(f"- (T,0.4) < (T,0.6) au sens lexicographique : {'OUI' if precedes else 'NON'} -- donc le membre a "
  f"beta=0.4 PRECEDE (compile, intrinseque) celui a beta=0.6, meme si T ne progresse pas entre eux.")
P()
P("C'est exactement le DEUXIEME des trois points d'entree de beta (CLAUDE.md, 2026-09-27, "
  "correction 'beta entre par TROIS points, pas deux') : le tie-break lexicographique. "
  "Contrairement au pivot (Q1), CETTE decision-la EST intrinseque -- mais elle est deja connue, "
  "deja nommee, deja comptee comme point d'entree #2 de beta ; ce n'est pas un mecanisme nouveau.")
P()

P("## Verdict")
P("L'intuition de l'auteur etait juste sur le fond (il existe bien un mecanisme, plus fondamental "
  "que le simple fait qu'il y ait une infinite de rayons) -- mais decompose precisement, ce "
  "mecanisme se resout en DEUX faits DEJA compiles, deja rigides, jamais un troisieme canal :")
P("1. Quel rayon compte comme contact (le 'dernier rayon' de comptage) : `pivotCoordinate_isLeast`, "
  "theoreme rigide, mais PAS intrinseque a la seule geometrie (beta,T) -- exige p_min(z), une "
  "reference externe (rang dans l'enumeration des premiers). Deja demontre (E088 schema 3).")
P("2. Quel membre precede l'autre quand T ne progresse pas : `thm_zeroMemberPrecedes_iff_height_"
  "radial_lex`, theoreme rigide, INTRINSEQUE (fonction de (T,beta) du membre seul). C'est le point "
  "d'entree #2 de beta, deja identifie.")
P("Aucun des deux n'est un canal beta-visible NOUVEAU : le premier est deja range dans la question "
  "ouverte (rang/p_min, R1-R4, aucune n'atteint C_lecture) ; le second est deja l'un des trois "
  "points d'entree recences. Rien ici n'est 'plus discriminant que les ecarts modulo 6' au sens ou "
  "cela ouvrirait une contradiction OFF/ON : les deux faits coexistent deja sans contact demontre "
  "avec C_lecture. Aucune contradiction, RH_FOUND=FALSE.")

with open(os.path.join(HERE, "e106_tower_boundary_intrinsic_vs_injected_published_output.md"), "w") as f:
    f.write("\n".join(out) + "\n")

# ================================================================================================
# Figure 1 -- z1 : extension visible au-dela du "dernier rayon" (C6,C7,C8), puis z2 = courbe separee
# ================================================================================================
fig1, (axL, axR) = plt.subplots(1, 2, figsize=(15.5, 7.8), dpi=130)

qmax1 = ray(b_on, T1, k1 + 5) * 1.1
pts1 = spiral(b_on, T1, qmax1)
axL.plot(pts1.real, pts1.imag, color="#3060a0", lw=1.1, zorder=1)
axL.axhline(0, color="black", lw=0.6); axL.axvline(0, color="black", lw=0.4)
for kk, col, mk, lab in [(k1, "#0b7d2b", "s", "C_k (entree)"), (k1 + 1, "#c0392b", "^",
                          "C_(k+1) (dernier rayon -- comptage)"), (k1 + 2, "#7f7f7f", "o", "C_(k+2)"),
                         (k1 + 3, "#7f7f7f", "o", "C_(k+3)"), (k1 + 4, "#7f7f7f", "o", "C_(k+4)")]:
    q, p = contact(b_on, T1, kk)
    axL.plot([0, p.real], [0, p.imag], color=col, lw=0.9, ls="--" if col == "#7f7f7f" else "-")
    axL.plot(p.real, p.imag, mk, color=col, ms=10 if col != "#7f7f7f" else 6)
    axL.annotate(f"C_{kk}\nq={q:.3f}", (p.real, p.imag), textcoords="offset points",
                 xytext=(6, 8), fontsize=7, color=col)
axL.set_title("z1 (T1={:.6f}) : C_(k+2), C_(k+3), C_(k+4) EXISTENT reellement --\n"
              "rien ne stoppe la trajectoire, seul C_(k+1) est CHOISI comme comptage".format(T1),
              fontsize=9.5)
axL.set_xlabel("Re(q^rho/rho)"); axL.set_ylabel("Im(q^rho/rho)")
axL.set_aspect("equal", adjustable="datalim"); axL.grid(alpha=0.25)

k2 = coord(b_on, T2, pmin_z2)
qmax2 = ray(b_on, T2, k2 + 2) * 1.15
pts2 = spiral(b_on, T2, qmax2)
axR.plot(pts1.real, pts1.imag, color="#3060a0", lw=0.8, alpha=0.35, label=f"z1 (T1={T1:.3f})", zorder=1)
axR.plot(pts2.real, pts2.imag, color="#c0392b", lw=1.2, label=f"z2 (T2={T2:.3f})", zorder=2)
axR.axhline(0, color="black", lw=0.6); axR.axvline(0, color="black", lw=0.4)
q2, p2 = contact(b_on, T2, k2 + 1)
axR.plot(p2.real, p2.imag, "^", color="#c0392b", ms=10)
axR.annotate(f"C_(k+1)(z2)\nq={q2:.3f}", (p2.real, p2.imag), textcoords="offset points",
             xytext=(6, 10), fontsize=8, color="#c0392b")
axR.set_title("z2 (T2 != T1) : courbe ENTIEREMENT SEPAREE des le depart --\n"
              "jamais une continuation de la courbe de z1", fontsize=9.5)
axR.set_xlabel("Re(q^rho/rho)"); axR.set_ylabel("Im(q^rho/rho)")
axR.set_aspect("equal", adjustable="datalim"); axR.grid(alpha=0.25); axR.legend(fontsize=8)

fig1.suptitle("E106 fig1 — Q1 : la frontiere z1→z2 n'est jamais un arret de trajectoire partagee",
              fontsize=11)
fig1.tight_layout(rect=[0, 0, 1, 0.92])
fig1.savefig(os.path.join(HERE, "e106_fig1_no_shared_trajectory_stop.png"))
plt.close(fig1)

# ================================================================================================
# Figure 2 -- paire OFF a meme T : deux courbes distinctes, ordre lexicographique intrinseque
# ================================================================================================
fig2, ax2 = plt.subplots(figsize=(8.5, 8.5), dpi=130)
qmax_pair = max(ray(b_lo, T_pair, coord(b_lo, T_pair, pmin_z1) + 3),
                ray(b_hi, T_pair, coord(b_hi, T_pair, pmin_z1) + 3)) * 1.1
pts_lo = spiral(b_lo, T_pair, qmax_pair)
pts_hi = spiral(b_hi, T_pair, qmax_pair)
ax2.plot(pts_lo.real, pts_lo.imag, color="#1f77b4", lw=1.3,
         label=f"beta=0.4 SYNTHETIQUE (precede, lex)")
ax2.plot(pts_hi.real, pts_hi.imag, color="#c0392b", lw=1.3, ls="--",
         label=f"beta=0.6 SYNTHETIQUE (suit, lex)")
ax2.axhline(0, color="black", lw=0.6); ax2.axvline(0, color="black", lw=0.4)
ax2.set_aspect("equal", adjustable="datalim"); ax2.grid(alpha=0.25)
ax2.set_title(f"E106 fig2 — Q2 : paire OFF a T identique ({T_pair:.6f}) — deux courbes distinctes\n"
              f"des le depart ; ordre = tie-break lexicographique intrinseque (beta seul decide)",
              fontsize=10)
ax2.set_xlabel("Re(q^rho/rho)"); ax2.set_ylabel("Im(q^rho/rho)")
ax2.legend(fontsize=9)
fig2.tight_layout()
fig2.savefig(os.path.join(HERE, "e106_fig2_same_T_pair_lex_order.png"))
plt.close(fig2)

print("OK", match_claim, precedes)
