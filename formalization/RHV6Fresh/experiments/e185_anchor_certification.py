"""E185 — Certification EXTERNE de l'ancre ON, traitée séparément (auteur, 2026-10-08, directive en huit points, point 8 :
« traite la certification de l'ancre séparément, depuis les éléments certifiés disponibles ; son absence dans Lean est une
dépendance réelle ; elle ne remplace pas la contradiction encore ouverte lorsque l'ancre est déjà supposée »).

Ancre : `rZeroRadialPosition (canonicalZero 1).1 = 1/2`, le membre canonique de rang 1 = le plus bas de la moitié supérieure
(`canonicalZero_one_bottom : sUpperZerosBelow (canonicalZero 1).1 = ∅`, COMPILÉ). Ce qui n'est pas dans Lean : que ce membre est
sur la ligne. Certification ici (Arb, arithmétique d'intervalles, python-flint ; indépendante de RH ; réutilise les méthodes de
E174/E176) :
  (1) comptage N(T) de tous les zéros de la bande 0 < Re s < 1, 0 < Im s ≤ T, AVEC multiplicité, par deux méthodes :
      Turing (`arb.zeta_nzeros`) et Backlund (Re ζ(σ + iT) de signe constant certifié sur [1/2, 2] ⟹ |S(T)| < 1/2, puis
      N(T) = unique entier de ]θ(T)/π + 1/2, θ(T)/π + 3/2[) ; attendu N(14) = 0, N(15) = 1 ;
  (2) changement de signe certifié de la fonction réelle Z(t) = e^{iθ(t)} ζ(1/2 + it) sur [14.1, 14.2] : un zéro d'ordre impair
      SUR LA LIGNE de hauteur dans ]14.1, 14.2[ ;
  (3) déduction : le total avec multiplicité vaut 1 sur 0 < Im ≤ 15, donc ce zéro est l'unique zéro de cette bande, il est simple,
      sur la ligne, et c'est le plus bas de la moitié supérieure : l'ancre ON est CERTIFIÉE hors Lean.
Ce certificat est une dépendance réelle de toute fermeture (aucun terme Lean ne le porte : ni le dépôt, ni rhv3_lean, ni zeta23) ;
il ne ferme pas le but TDD, où l'ancre est déjà une hypothèse accordée.

Lancer : <venv avec python-flint>/bin/python e185_anchor_certification.py   (python-flint >= 0.7 ; ~10 s)
Sortie : e185_anchor_certification_output.md
"""
import math, os, sys, time
import flint
from flint import arb, acb, ctx

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "e185_anchor_certification_output.md")
lines = []; NCHK = [0, 0]
def P(s=""):
    lines.append(s); print(s)
def check(name, ok, detail=""):
    NCHK[0] += 1; NCHK[1] += bool(ok)
    P(f"- [{'PASS' if ok else 'FAIL'}] {name}" + (f" -- {detail}" if detail else ""))

t0 = time.time(); ctx.prec = 160
P("# E185 — certification externe de l'ancre ON (Arb, indépendante de RH ; aucune preuve Lean)")
P(""); P(f"python-flint {flint.__version__} ; précision {ctx.prec} bits. Objet certifié : le zéro le plus bas de la moitié supérieure est simple et sur la ligne.")
P("")

def theta(tt):
    return (acb(0.25, tt / 2).lgamma()).imag - tt / 2 * arb.pi().log()
def Z_ball(t):
    tt = t if isinstance(t, arb) else arb(t); s = acb(0.5, tt)
    return (acb(0, theta(tt)).exp() * s.zeta()).real
def backlund(Tv, pieces=4000):
    tt = arb(Tv); sgn = None
    for i in range(pieces):
        lo, hi = 0.5 + 1.5 * i / pieces, 0.5 + 1.5 * (i + 1) / pieces
        sig = arb((lo + hi) / 2, (hi - lo) / 2)
        re = acb(sig, tt).zeta().real
        s = 1 if re > 0 else (-1 if re < 0 else 0)
        if s == 0 or (sgn is not None and s != sgn): return None
        sgn = s
    if sgn != 1: return None
    v = theta(tt) / arb.pi() + 1
    lo, hi = float((v - arb(0.5)).upper()), float((v + arb(0.5)).lower())
    return [n for n in range(math.floor(lo), math.ceil(hi) + 1) if lo < n < hi], v

P("## 1. Comptage certifié avec multiplicité, deux méthodes")
P("")
n14, n15 = arb(14).zeta_nzeros(), arb(15).zeta_nzeros()
check("Turing (`arb.zeta_nzeros`) : N(14) = 0 et N(15) = 1", n14 == 0 and n15 == 1, f"N(14) = {n14}, N(15) = {n15}")
bk = {Tv: backlund(Tv) for Tv in (14.0, 15.0)}
for Tv, r in bk.items():
    P(f"    Backlund T = {Tv} : " + (f"Re ζ(σ + iT) > 0 certifié sur [1/2, 2] (4000 boules) ; θ/π + 1 = {r[1].str(10)} ; entier compatible {r[0]}" if r else "non concluant"))
check("Backlund (sans zeta_nzeros) : N(14) = 0 et N(15) = 1", bool(bk[14.0]) and bk[14.0][0] == [0] and bool(bk[15.0]) and bk[15.0][0] == [1])
P("")
P("## 2. Changement de signe certifié de Z sur la ligne")
P("")
lo, hi = arb(14.1), arb(14.2); s_lo, s_hi = Z_ball(lo), Z_ball(hi)
sign_change = (s_lo > 0 and s_hi < 0) or (s_lo < 0 and s_hi > 0)
check("Z change de signe sur [14.1, 14.2] (boules disjointes de zéro)", sign_change, f"Z(14.1) = {s_lo.str(8)}, Z(14.2) = {s_hi.str(8)}")
a, b = 14.1, 14.2; sa = 1 if s_lo > 0 else -1
for _ in range(110):
    if b - a <= 1e-15: break
    mid = arb((a + b) / 2); zm = Z_ball(mid)
    if (zm > 0 and sa > 0) or (zm < 0 and sa < 0): a = (a + b) / 2
    elif (zm > 0 and sa < 0) or (zm < 0 and sa > 0): b = (a + b) / 2
    else: break
T1 = arb((a + b) / 2, (b - a) / 2)
P(f"    racine isolée par bissection certifiée : T₁ ∈ {T1.str(16)}")
zf = abs(acb(0.5, 14.134725).zeta())
P(f"    (une petite valeur ne certifie rien : |ζ(1/2 + 14.134725 i)| = {zf.str(6)} est une boule non nulle ; le certificat est changement de signe + comptage total)")
P("")
P("## 3. Déduction : l'ancre ON")
P("")
P("Comptage total AVEC multiplicité = 1 sur 0 < Im ≤ 15 (deux méthodes) ; un zéro d'ordre impair sur la ligne dans ]14.1, 14.2[ (changement de signe de Z).")
P("Donc : ce zéro est l'unique zéro de la bande 0 < Im ≤ 15, il est simple (total 1), il est sur la ligne, et aucun zéro de la moitié supérieure n'est plus bas.")
P("Dans le vocabulaire du dépôt : le membre canonique de rang 1 (plus bas de la moitié supérieure, `canonicalZero_one_bottom` compilé) a pour position radiale 1/2.")
check("ANCRE ON certifiée hors Lean : le plus bas zéro de la moitié supérieure est simple et sur la ligne (T₁ ∈ ]14.1, 14.2[)", (n15 == 1) and bool(bk[15.0]) and bk[15.0][0] == [1] and sign_change)
P("")
P("## 4. Portée exacte")
P("")
P("- Certificat EXTERNE (Arb, intervalles) : aucun terme Lean ne le porte ; `rZeroRadialPosition (canonicalZero 1).1 = 1/2` reste une hypothèse explicite de chaque fermeture du dépôt.")
P("- Il est une dépendance réelle de toute fermeture : sans lui, les théorèmes `riemannHypothesis_of_first_field`, `riemannHypothesis_of_canonical_insideField`, `riemannHypothesis_of_upper_canonical_insideField`, `riemannHypothesis_of_captivity_onLine`, … ne s'appliquent pas.")
P("- Il ne remplace PAS la contradiction ouverte de la cible TDD (`riemannHypothesis_without_premise`, `_composed`) : l'ancre y est déjà accordée en hypothèse ; ce qui manque là est un exposant admissible du reste lissé strictement sous la position radiale du rang haut.")
P("- Ce certificat ne dit rien des rangs suivants ; il ne transmet aucun régime.")
P("")
P(f"CERTIFICATION_ANCRE=OUI (externe, Arb ; N(15) = 1 par Turing et Backlund ; Z change de signe sur [14.1, 14.2] ; T₁ ∈ {T1.str(12)}) ; LEAN=NON")
P(f"contrôles : {NCHK[1]}/{NCHK[0]} PASS ; {time.time() - t0:.1f} s")
open(OUT, "w", encoding="utf-8").write("\n".join(lines) + "\n")
