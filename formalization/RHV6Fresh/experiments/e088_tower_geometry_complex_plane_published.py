#!/usr/bin/env python3
"""
E088 — représentation géométrique dans le plan complexe de la Tour d'un zéro (premier zéro publié
Odlyzko, hauteur T ≈ 14,134725142) : (1) sur la droite critique β = 0,5 ; (2) les deux constructions
hors ligne sur le même événement, mêmes contacts géométriques, `firstTowerOf (mirrorMember z)` et
`secondTowerOf z` — étiquettes de rôle échangées, PAS un nouvel objet (`secondTower_ring_eq_mirror_firstTower`,
preuve `rfl`, `Direct/PairTowers.lean`).

Terme tracé : q ↦ q^ρ/ρ (ρ = β + iT), c'est le terme de la formule explicite dont la Tour est la trace ;
un « rayon » (contact) est le point où ce terme touche l'axe réel : T·ln(q) − φ(β,T) = kπ, avec
φ(β,T) = atan(T/β) = arg(ρ). C'est exactement la formule du pivot compilée (`Direct/PivotCell.lean`,
`ray(b,T,k) = exp((φ+kπ)/T)`, `coord(b,T,q) = ⌈(T·log(q) − φ)/π⌉ − 1`), reprise littéralement d'E085/E086.

Consécutivité substitut (E086) : Occ(z) = p_0 = 2, p_min(z) = p_1 = 3, p_min(z*) = p_2 = 5, sur la
hauteur T du premier zéro publié. Aucun zéro hors ligne n'est utilisé : β hors ligne = 0,4/0,6 (valeurs
ordonnées par l'auteur, E085/E086), jamais présenté comme un zéro réel.

Aucun `sorry`, aucun `admit`, aucun axiome. Ceci est une illustration géométrique des formules et objets
déjà compilés — pas une nouvelle expérience numérique de comptage ; elle ne réfute et ne prouve rien de
plus que ce que E085/E086 établissent déjà (voir leur statut BORNÉ).

Schéma 3 (ajouté, objection de l'auteur 2026-09-26, « collage de deux zéros ») : contrôle honnête de
l'analogie proposée entre (a) forcer deux VRAIS zéros ON distincts (T1, T2 publiés Odlyzko) à partager le
MÊME (β, T) — ce qui casse la rigidité tangentielle, T_rec/β_rec le confirment — et (b) la paire hors ligne
(z, z*) où `firstTowerOf(mirror z)` et `secondTowerOf(z)` partagent (β*, T). La différence structurelle :
(a) invente une coïncidence sur DEUX coordonnées (β ET T) pour deux objets qui n'en ont réellement aucune ;
(b) partage T par définition du membre miroir et utilise le MÊME β* dans les deux constructions (E088
schéma 2 le montre déjà : les deux panneaux tracent b_off=0.6 dans les deux cas) — ce n'est pas un collage,
c'est un seul objet géométrique relu à rebours (`secondTower_ring_eq_mirror_firstTower`, `rfl`). Le schéma 3
rend ce contraste visible avec de vraies coordonnées (T1, T2 publiés) ; il ne prouve ni ne réfute rien de
plus que E085/E086/le schéma 2 — question C_lecture toujours ouverte, sans contradiction inconditionnelle.

Alignement vérifié (auteur, 2026-09-27, audit demandé explicitement) avec les faits établis depuis :
- `expectedMinimumPrime_injective` (`Grammar/ExpectedMinimum.lean`, commit `1a286033`) : chaque pivot
  tracé ici (l'étoile violette) est le point d'UN SEUL zéro — deux zéros distincts ne partagent jamais
  le même pivot p_min. Rien dans les trois schémas ne suppose ni ne montre le contraire (schéma 3 le
  confirme même négativement : forcer deux zéros à partager (β,T) casse la rigidité tangentielle,
  T_rec/β_rec identiques ne rendent PAS Occ/p_min identiques).
- `eventIndex_succ_of_passage` / `expectedMinimumPrime_succ_of_passage` (mêmes fichier, commit
  `f28df3c8`, sens de progression général) : ces trois schémas sont des instantanés À HAUTEUR T FIXÉE
  (un ou deux zéros à la fois) — la progression est un fait sur la SÉQUENCE des zéros (indexée par n),
  invisible dans une seule image de Tour prise isolément. Aucune contradiction : rien ici ne prétend
  représenter la progression, et rien n'en contredit l'énoncé.
- E092 (`inverted_second_tower_reach_published.py`, contacts inversés) : le schéma 2 (panneau droit,
  `secondTowerOf(z)`) EST la vérification visuelle directe des chiffres 300/300 (i)/(ii) et 0/300 (iii)
  d'E092 — mêmes deux points, mêmes deux rayons, étiquettes d'entrée/dernier-rayon échangées ; le rayon
  du bas (dernier rayon inversé) est visuellement le même point que le rayon du bas du panneau gauche
  (entrée propre), toujours strictement sous le pivot (`entry_lt_pivot`) — c'est exactement pourquoi
  E092(iii) donne 0/300 : le graphique le montre, il ne le contredit pas.
Verdict : les trois schémas restent alignés sans modification des images (aucun pixel ne contredit
l'injectivité, la progression ou E092) ; seule cette note d'alignement était manquante, ajoutée ici.
"""
import math, os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
pub = [float(l) for l in open(os.path.join(HERE, "data", "odlyzko_zeros1_first300.txt")) if l.strip()]
T1 = pub[0]
T2 = pub[1]   # deuxieme zero publie reel, utilise au schema 3 (jamais rejoue, lu une fois ici)

def primes_upto(n):
    s = bytearray([1]) * (n + 1); s[0] = s[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n + 1) if s[i]]
PR = primes_upto(60000)
Occ_z, pmin_z, pmin_zstar = PR[0], PR[1], PR[2]   # 2, 3, 5

def phi(b, T): return math.atan(T / b)
def ray(b, T, k): return math.exp((phi(b, T) + k * math.pi) / T)
def coord(b, T, q): return math.ceil((T * math.log(q) - phi(b, T)) / math.pi) - 1

def spiral(b, T, qmax, n=4000):
    qs = np.linspace(1.01, qmax, n)
    rho = complex(b, T)
    pts = np.array([q**rho / rho for q in qs])
    return qs, pts

def contact_point(b, T, k):
    rho = complex(b, T)
    q = ray(b, T, k)
    return q, (q ** rho) / rho

def draw_tower(ax, b, T, q_pivot, k, title, entry_k, lastray_k, entry_label, lastray_label,
               extra_markers=()):
    qmax = ray(b, T, k + 2) * 1.15
    qs, pts = spiral(b, T, qmax)
    ax.plot(pts.real, pts.imag, color="#3060a0", lw=1.2, zorder=1)
    ax.axhline(0, color="black", lw=0.6, zorder=0)
    ax.axvline(0, color="black", lw=0.4, zorder=0)

    for i, kk in enumerate((k - 1, k, k + 1, k + 2)):
        if kk in (entry_k, lastray_k):
            continue
        q, p = contact_point(b, T, kk)
        ax.plot([0, p.real], [0, p.imag], color="#999999", lw=0.7, ls="--", zorder=1)
        ax.plot(p.real, p.imag, "o", color="#444444", ms=4, zorder=3)
        dy = 9 if i % 2 == 0 else -18
        ax.annotate(f"C_{kk}\nq={q:.3f}", (p.real, p.imag),
                    textcoords="offset points", xytext=(4, dy), fontsize=7, color="#444444")

    qe, pe = contact_point(b, T, entry_k)
    ql, pl = contact_point(b, T, lastray_k)
    ax.plot([0, pe.real], [0, pe.imag], color="#0b7d2b", lw=1.0, zorder=2)
    ax.plot(pe.real, pe.imag, "s", color="#0b7d2b", ms=9, zorder=4)
    ax.annotate(f"{entry_label}\nq={qe:.3f}", (pe.real, pe.imag), textcoords="offset points",
                xytext=(0, -32), fontsize=8, color="#0b7d2b", weight="bold", ha="center")
    ax.plot([0, pl.real], [0, pl.imag], color="#c0392b", lw=1.0, zorder=2)
    ax.plot(pl.real, pl.imag, "^", color="#c0392b", ms=10, zorder=4)
    ax.annotate(f"{lastray_label}\nq={ql:.3f}", (pl.real, pl.imag), textcoords="offset points",
                xytext=(0, 26), fontsize=8, color="#c0392b", weight="bold", ha="center")

    rho = complex(b, T)
    p_piv = (q_pivot ** rho) / rho
    ax.plot(p_piv.real, p_piv.imag, "*", color="#8e44ad", ms=15, zorder=5)
    ax.annotate(f"pivot q={q_pivot}", (p_piv.real, p_piv.imag), textcoords="offset points",
                xytext=(8, -14), fontsize=8, color="#8e44ad", weight="bold")

    for q_extra, label, color in extra_markers:
        p_extra = (q_extra ** rho) / rho
        ax.plot(p_extra.real, p_extra.imag, "D", color=color, ms=7, zorder=4)
        ax.annotate(label, (p_extra.real, p_extra.imag), textcoords="offset points",
                    xytext=(28, 22), fontsize=8, color=color, weight="bold",
                    arrowprops=dict(arrowstyle="-", color=color, lw=0.6))

    ax.set_title(title, fontsize=10)
    ax.set_xlabel("Re(q^ρ/ρ)"); ax.set_ylabel("Im(q^ρ/ρ)")
    ax.set_aspect("equal", adjustable="datalim")
    ax.grid(alpha=0.25)
    phi_deg = math.degrees(phi(b, T))
    ax.text(0.02, 0.02, f"β={b}  T={T:.6f}\nφ=atan(T/β)={phi_deg:.2f}°",
            transform=ax.transAxes, fontsize=7, va="bottom",
            bbox=dict(boxstyle="round", fc="white", ec="#888888", alpha=0.85))

# ---------------------------------------------------------------------------
# Schéma 1 : Tour du premier zéro publié sur la droite critique (β = 0,5)
# ---------------------------------------------------------------------------
b_on = 0.5
k_on = coord(b_on, T1, pmin_z)
fig1, ax1 = plt.subplots(figsize=(7.5, 7.5), dpi=130)
draw_tower(ax1, b_on, T1, pmin_z, k_on,
           f"Schéma 1 — Tour de z sur la droite critique (β=0,5), premier zéro publié T={T1:.6f}\n"
           f"pivot p_min(z)={pmin_z} : entrée C⁻=C_{k_on} < {pmin_z} ≤ C⁺=C_{k_on+1} (dernier rayon, comptage)",
           entry_k=k_on, lastray_k=k_on + 1,
           entry_label="C⁻ = entrée (C_k)", lastray_label="C⁺ = dernier rayon (C_{k+1}) — comptage",
           extra_markers=[(Occ_z, f"Occ(z)={Occ_z}", "#e67e22")])
fig1.tight_layout()
out1 = os.path.join(HERE, "e088_schema1_on_line_tower.png")
fig1.savefig(out1)
plt.close(fig1)

# ---------------------------------------------------------------------------
# Schéma 2 : les deux constructions hors ligne sur le MÊME événement (β*=0,6, T1)
#   même cellule géométrique (C_k, C_{k+1}) — étiquettes échangées, pas un nouvel objet.
# ---------------------------------------------------------------------------
b_off = 0.6   # β(z*) = 1 − β(z), z hors ligne à β(z)=0.4 (ordonné E085/E086)
k_off = coord(b_off, T1, pmin_zstar)

fig2, (axL, axR) = plt.subplots(1, 2, figsize=(15.5, 7.8), dpi=130)

draw_tower(axL, b_off, T1, pmin_zstar, k_off,
           f"firstTowerOf(mirrorMember z) — pivot avant sur p_min(z*)={pmin_zstar}\n"
           f"entrée C⁻=C_{k_off} < {pmin_zstar} ≤ C⁺=C_{k_off+1} (comptage = dernier rayon = rayon du HAUT)",
           entry_k=k_off, lastray_k=k_off + 1,
           entry_label="C⁻ = entrée (C_k)", lastray_label="C⁺ = dernier rayon — comptage (haut)",
           extra_markers=[(pmin_z, f"Occ(z*)=p_min(z)={pmin_z}", "#e67e22")])

draw_tower(axR, b_off, T1, pmin_zstar, k_off,
           f"secondTowerOf(z) = invertedPivotPair — MÊME cellule, contacts échangés (rfl)\n"
           f"C_{k_off} < {pmin_zstar} ≤ C_{k_off+1} : ici C⁺=C_{k_off} (bas, comptage), C⁻=C_{k_off+1} (haut)",
           entry_k=k_off + 1, lastray_k=k_off,
           entry_label="C⁻ = entrée (C_{k+1}, haut)", lastray_label="C⁺ = dernier rayon — comptage (bas)",
           extra_markers=[(pmin_z, f"Occ(z*)=p_min(z)={pmin_z}", "#e67e22")])

fig2.suptitle(f"Schéma 2 — les deux Tours hors ligne sur le même événement (β={b_off}/{1-b_off}, T={T1:.6f})\n"
              "même courbe, même cellule (invertedPivotPair_lastRayContact/entryContact := rfl) — inversion = échange de rôle des contacts, pas déplacement",
              fontsize=11)
fig2.tight_layout(rect=[0, 0, 1, 0.90])
out2 = os.path.join(HERE, "e088_schema2_off_line_two_towers.png")
fig2.savefig(out2)
plt.close(fig2)

# ---------------------------------------------------------------------------
# Schéma 3 : contrôle du "collage" (objection de l'auteur) — Z1 et Z2 réels distincts
# vs. Z2 forcé sur T1 (β=0,5 dans les trois cas) ; contrôle tangentiel T_rec/β_rec.
# ---------------------------------------------------------------------------
def tangential_recover(C_minus, C_plus, b_hint):
    T_rec = math.pi / math.log(C_plus / C_minus)
    beta_rec = T_rec / math.tan(T_rec * math.log(C_minus))
    return T_rec, beta_rec

pmin_Z2 = PR[2]          # p_min(Z2) = 5, deuxieme evenement reel de la substitution E086
Occ_Z2 = PR[1]           # Occ(Z2) = p_min(Z1) = 3, consecutivite substitut

b_glue = 0.5
k_Z1 = coord(b_glue, T1, pmin_z)
k_Z2 = coord(b_glue, T2, pmin_Z2)
k_Z2_glued = coord(b_glue, T1, pmin_Z2)   # meme T1, meme beta que Z1 : collage force

Cm_Z1, Cp_Z1 = ray(b_glue, T1, k_Z1), ray(b_glue, T1, k_Z1 + 1)
Cm_Z2g, Cp_Z2g = ray(b_glue, T1, k_Z2_glued), ray(b_glue, T1, k_Z2_glued + 1)
Trec1, brec1 = tangential_recover(Cm_Z1, Cp_Z1, b_glue)
Trec2, brec2 = tangential_recover(Cm_Z2g, Cp_Z2g, b_glue)

fig3, (axA, axB) = plt.subplots(1, 2, figsize=(15.5, 8.6), dpi=130)
draw_tower(axA, b_glue, T1, pmin_z, k_Z1,
           f"Z1 réel — pivot p_min(Z1)={pmin_z}, T={T1:.6f}\n"
           f"recouvrement tangentiel : (β,T)_rec=({brec1:.9f}, {Trec1:.9f})",
           entry_k=k_Z1, lastray_k=k_Z1 + 1,
           entry_label="C⁻ = entrée (C_k)", lastray_label="C⁺ = dernier rayon (C_{k+1})",
           extra_markers=[(Occ_z, f"Occ(Z1)={Occ_z}", "#e67e22")])
draw_tower(axB, b_glue, T1, pmin_Z2, k_Z2_glued,
           f"Z2 COLLÉ sur T1 (collage forcé, T2 réel={T2:.6f} ignoré) — pivot p_min(Z2)={pmin_Z2}\n"
           f"recouvrement tangentiel : (β,T)_rec=({brec2:.9f}, {Trec2:.9f}) — IDENTIQUE à Z1 !",
           entry_k=k_Z2_glued, lastray_k=k_Z2_glued + 1,
           entry_label="C⁻ = entrée (C_k)", lastray_label="C⁺ = dernier rayon (C_{k+1})",
           extra_markers=[(Occ_Z2, f"Occ(Z2)={Occ_Z2}", "#e67e22")])
fig3.suptitle(
    "Schéma 3 — contrôle du collage (objection auteur, 2026-09-26) : Z1 réel et \"Z2 collé sur T1\"\n"
    f"même (β,T)_rec ⟹ rigidité tangentielle exige z1=z2 ⟹ même Occ, même p_min — "
    f"or Occ/p_min réels diffèrent (2,3) vs (3,5) : le collage EST illégitime, comme attendu.\n"
    "Différence avec le schéma 2 (paire OFF) : ici on force β ET T à coïncider pour deux zéros qui ne\n"
    f"partagent RIEN réellement (T2 réel={T2:.6f} ≠ T1). La paire OFF partage T par définition du membre\n"
    "miroir et utilise le MÊME β* dans les deux constructions du schéma 2 : pas un collage, un seul objet\n"
    "relu à rebours (rfl).",
    fontsize=9.5, y=0.99)
fig3.tight_layout(rect=[0, 0, 1, 0.83])
fig3.subplots_adjust(top=0.83)
out3 = os.path.join(HERE, "e088_schema3_collage_control.png")
fig3.savefig(out3)
plt.close(fig3)

print("T1 =", T1)
print("Occ(z)=", Occ_z, "p_min(z)=", pmin_z, "p_min(z*)=", pmin_zstar)
print("k_on =", k_on, "C_k=", ray(b_on, T1, k_on), "C_k+1=", ray(b_on, T1, k_on+1))
print("k_off =", k_off, "C_k=", ray(b_off, T1, k_off), "C_k+1=", ray(b_off, T1, k_off+1))
print("--- schema 3 (controle collage) ---")
print("T2 (reel, Z2) =", T2)
print("Z1: k=", k_Z1, "C-=", Cm_Z1, "C+=", Cp_Z1, "(beta,T)_rec=", brec1, Trec1)
print("Z2 reel: k=", k_Z2, "C-=", ray(b_glue,T2,k_Z2), "C+=", ray(b_glue,T2,k_Z2+1))
print("Z2 colle sur T1: k=", k_Z2_glued, "C-=", Cm_Z2g, "C+=", Cp_Z2g, "(beta,T)_rec=", brec2, Trec2)
print("saved:", out1)
print("saved:", out2)
print("saved:", out3)
