#!/usr/bin/env python3
"""E163 — canal antisymétrique d'une paire miroir et côté arithmétique (auteur, 2026-10-03).

Question : la symétrie fonctionnelle fournit-elle deux expressions arithmétiques du même objet dont la différence
isole le canal antisymétrique (Tour croissante − Tour décroissante d'une paire miroir) ?

Compilé (`Terminal/MirrorAntisymmetry.lean`) : sur toute famille stable par la réflexion, expression originale =
expression miroir pour tout poids ; un poids holomorphe impair par la réflexion est nul ; la différence « originale −
boucle » est un nouveau poids qui lit les membres en ligne ; toute paire hors ligne a un canal collectif nul et un canal
de Tour non nul.

Contrôles numériques, avec assertions (style E088) :
  1. trajectoires : rayon ramené à √x constant (ON), croissant / décroissant (paire OFF de W_0,1), vitesse angulaire
  2. réindexation miroir : Σ H(σ) − Σ H(σ*) pour plusieurs poids, ζ et W_δ (δ = 0,1 et 0,4)
  3. canal orienté Σ sgn(β − 1/2) H(σ) : nul dans ζ, non nul dans W_δ — mais il dépend d'un choix d'étiquette :
     dans W_δ ce canal a un correspondant arithmétique (deux produits d'Euler), vérifié côté premier
  4. différence originale − boucle côté premier dans ζ (tous les membres en ligne) : non nulle, reproduite par le
     poids 1/ρ − 1/(1 − ρ) sur les zéros publiés → elle lit les membres en ligne, ce n'est pas le canal antisymétrique
Zéros : Odlyzko (5000 premiers). Durée ≈ 1 s.
"""
import os, time, math
import numpy as np

t0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "e163_mirror_antisymmetric_channel_output.md")
G = np.array([float(l) for l in open(os.path.join(HERE, "data", "odlyzko_zeros1_first5000.txt")) if l.strip()])
out = []; P = lambda s="": out.append(s)
reflect = lambda s: 1 - np.conj(s)
EG = 0.5772156649015329

def family(delta):
    """membres de la moitié supérieure et inférieure : ζ (delta = 0) ou W_delta"""
    up = np.concatenate([0.5 + delta + 1j * G, 0.5 - delta + 1j * G]) if delta else 0.5 + 1j * G
    return np.concatenate([up, np.conj(up)])

P("# E163 — canal antisymétrique d'une paire miroir et côté arithmétique")
P()
# ---------------------------------------------------------------- 1. trajectoires
P("## 1. Trajectoire d'une Tour, ramenée à √x (T = T_1, u = log x ∈ [0, 6])")
P()
u = np.linspace(0, 6, 6001)
T1 = G[0]
P("| membre | rayon(u=0)·|ρ| | rayon(u=6)·|ρ| | rapport | prédit e^{6d} | vitesse angulaire mesurée | T |")
P("|---|---|---|---|---|---|---|")
for lab, rho in (("ON 1/2 + iT_1", 0.5 + 1j * T1), ("OFF+ 0,6 + iT_1", 0.6 + 1j * T1), ("OFF− 0,4 + iT_1", 0.4 + 1j * T1)):
    g = np.exp(u * (rho - 0.5)) / rho
    r = np.abs(g) * abs(rho)
    w = np.gradient(np.unwrap(np.angle(g)), u)
    pred = math.exp(6 * (rho.real - 0.5))
    assert abs(r[-1] / r[0] - pred) < 1e-9 and np.max(np.abs(w - T1)) < 1e-6
    P(f"| {lab} | {r[0]:.6f} | {r[-1]:.6f} | {r[-1]/r[0]:.6f} | {pred:.6f} | {w.mean():.6f} | {T1:.6f} |")
A = np.exp(u * (0.1 + 1j * T1)) / (0.6 + 1j * T1) - np.exp(u * (-0.1 + 1j * T1)) / (0.4 + 1j * T1)
P()
P(f"Canal antisymétrique de la paire OFF (Tour+ − Tour−) : |A|·|ρ| à u = 0 : {abs(A[0])*abs(0.6+1j*T1):.4e}, "
  f"à u = 6 : {abs(A[-1])*abs(0.6+1j*T1):.4f} ; nul en ligne par construction ; change de signe par échange.")
P()
# ---------------------------------------------------------------- 2. réindexation miroir
P("## 2. Expression originale − expression miroir, Σ_S H(σ) − Σ_S H(σ*), sur 5000 hauteurs (et conjuguées)")
P()
weights = {
    "1/s": lambda s: 1 / s,
    "1/(1−s)": lambda s: 1 / (1 - s),
    "x^{s−1/2}/s, x = 100,5": lambda s: np.exp(math.log(100.5) * (s - 0.5)) / s,
    "x^{s−1/2}/(s(s+1)), x = 10⁴+0,5": lambda s: np.exp(math.log(1e4 + 0.5) * (s - 0.5)) / (s * (s + 1)),
    "e^{(s−1/2)²/100}/s²": lambda s: np.exp((s - 0.5) ** 2 / 100) / s ** 2,
}
P("| poids H | monde | Σ H(σ) | |Σ H(σ) − Σ H(σ*)| | |Σ sgn(β−1/2)·H(σ)| (canal orienté) |")
P("|---|---|---|---|---|")
for hn, H in weights.items():
    for wl, dl in (("ζ", 0), ("W_0,1", 0.1), ("W_0,4", 0.4)):
        S = family(dl)
        tot = np.sum(H(S)); mir = np.sum(H(reflect(S)))
        sgn = np.sign(np.round(S.real - 0.5, 12))
        ori = np.sum(sgn * H(S))
        defect = abs(tot - mir) / max(1.0, abs(tot))
        assert defect < 1e-12, (hn, wl, defect)
        if dl == 0: assert abs(ori) == 0
        else: assert abs(ori) > 1e-6
        P(f"| {hn} | {wl} | {tot.real:+.6e}{tot.imag:+.1e}i | {defect:.1e} | {abs(ori):.4e} |")
P()
P("Le canal orienté Σ sgn(β − 1/2)·H(σ) est un poids non holomorphe (signe de la profondeur) : aucune expression")
P("du côté arithmétique de ζ ne le produit (compilé : un poids holomorphe impair par la réflexion est nul). Dans W_δ,")
P("il a un correspondant arithmétique, parce que W_δ se factorise en deux produits d'Euler : membres + = zéros de")
P("ζ(s−δ) (poids Λ(n)n^δ), membres − = zéros de ζ(s+δ) (poids Λ(n)n^{−δ}). Contrôle, H = x^{s−1/2}/s :")
P()
import mpmath
nmax = 10 ** 5
lam = np.zeros(nmax + 1)
sv = np.ones(nmax + 1, bool); sv[:2] = False
for i in range(2, int(nmax ** .5) + 1):
    if sv[i]: sv[i * i::i] = False
for p in np.nonzero(sv)[0]:
    pk = p
    while pk <= nmax:
        lam[pk] = math.log(p); pk *= p
n = np.arange(nmax + 1, dtype=float); n[0] = 1
P("| δ | x | canal orienté, zéros (5000) | même canal, côté premier (deux produits d'Euler) | écart |")
P("|---|---|---|---|---|")
for dl in (0.1, 0.4):
    psp = np.cumsum(lam * n ** dl); psm = np.cumsum(lam * n ** (-dl))
    cp = float(mpmath.zeta(-dl, derivative=1) / mpmath.zeta(-dl)); cm = float(mpmath.zeta(dl, derivative=1) / mpmath.zeta(dl))
    for x in (100.5, 10000.5):
        k = int(x); L = math.log(x)
        zp = 2 * np.sum((np.exp(L * (dl + 1j * G)) / (0.5 + dl + 1j * G)).real)
        zm = 2 * np.sum((np.exp(L * (-dl + 1j * G)) / (0.5 - dl + 1j * G)).real)
        # ψ_± (x) = x^{1±δ}/(1±δ) − Σ x^{ρ±δ}/(ρ±δ) − ζ'/ζ(∓δ) − Σ_k x^{−2k±δ}/(−2k±δ)
        tp = sum(x ** (-2 * j + dl) / (-2 * j + dl) for j in range(1, 60))
        tm = sum(x ** (-2 * j - dl) / (-2 * j - dl) for j in range(1, 60))
        ap = (x ** (1 + dl) / (1 + dl) - psp[k] - cp - tp) / math.sqrt(x)
        am = (x ** (1 - dl) / (1 - dl) - psm[k] - cm - tm) / math.sqrt(x)
        P(f"| {dl} | {x} | {zp - zm:+.4f} | {ap - am:+.4f} | {abs(zp - zm - ap + am):.4f} |")
        assert abs(zp - zm - ap + am) < 0.2 * max(1, abs(zp - zm))
P()
P("Écart = troncature à 5000 zéros (il croît comme x^δ, monde W_0,4 à x = 10⁴ : 5 %).")
P()
P("Dans W_δ le canal orienté est donc lu par l'arithmétique (deux histoires premières distinctes), et tous ses membres")
P("sont hors ligne : disposer du canal ne force pas la fusion ; dans ζ, une seule histoire, aucun canal orienté, et")
P("l'absence ne force pas la fusion non plus (compilé : toute paire hors ligne a un canal collectif nul).")
P()
# ---------------------------------------------------------------- 3. différence originale − boucle côté premier, ζ
P("## 3. Différence originale − boucle, côté premier, dans ζ (tous les membres en ligne)")
P()
P("Originale F(x) = (x − ψ(x))/√x ; boucle G(x) = √x·(Σ_{n≤x} Λ(n)/n − log x + γ). Côté zéros, F − G = Σ_ρ x^{ρ−1/2}")
P("(1/ρ − 1/(1−ρ)) aux termes triviaux près ; poids sur un membre en ligne : −2iT/(1/4 + T²) ≠ 0.")
P()
P("| x | F premier | G premier | F − G premier | F − G zéros (5000) | écart |")
P("|---|---|---|---|---|---|")
psi = np.cumsum(lam); sl = np.cumsum(lam / n)
rho = 0.5 + 1j * G
for x in (30.5, 100.5, 1000.5, 10000.5, 99000.5):
    k = int(x)
    F = (x - psi[k]) / math.sqrt(x)
    Gl = math.sqrt(x) * (sl[k] - math.log(x) + EG)
    triv_F = (math.log(2 * math.pi) + 0.5 * math.log(1 - x ** -2)) / math.sqrt(x)
    triv_G = math.sqrt(x) * sum(x ** (-2 * j - 1) / (2 * j + 1) for j in range(1, 40))  # zéros triviaux
    zF = 2 * np.sum((np.exp(math.log(x) * (rho - .5)) / rho).real)
    zG = 2 * np.sum((np.exp(math.log(x) * (rho - .5)) / (1 - rho)).real)
    zD = zF + triv_F - zG - triv_G
    P(f"| {x} | {F:+.4f} | {Gl:+.4f} | {F-Gl:+.4f} | {zD:+.4f} | {abs(F-Gl-zD):.4f} |")
    assert abs(F - Gl - zD) < 0.15
P()
P("La différence est non nulle dans un monde dont tous les membres sont en ligne : elle lit les membres en ligne avec le")
P("poids 1/ρ − 1/(1−ρ). Elle n'isole pas le canal antisymétrique, qui y est identiquement nul.")
P()
P("## Verdict")
P()
P("- Le canal antisymétrique existe au niveau des Tours (nul en ligne, orienté hors ligne).")
P("- Le côté arithmétique de ζ (une seule histoire première) n'en porte aucun : originale = miroir pour tout poids (défaut ≤ 1e−12, ζ et W_δ) ; la")
P("  différence de deux expressions distinctes est un nouveau poids, non nul sur la ligne.")
P("- L'absence d'observable n'annule pas l'objet (compilé) ; sa présence ne force rien non plus : W_δ porte le canal")
P("  orienté côté premier et a tous ses membres hors ligne. Route close à son premier test logique.")
P()
P(f"Durée : {time.time()-t0:.1f} s. Toutes les assertions passent.")
open(OUT, "w").write("\n".join(out) + "\n")
print("\n".join(out))
