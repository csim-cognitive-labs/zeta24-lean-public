#!/usr/bin/env python3
"""E123 — hypothèses de la force verticale (PLAN_VERTICAL_FORCE_HYPOTHESES_20260929.md), F1a-F1d, F2a-F2c, F4.
ATTENTION : aucun zéro hors ligne n'existe. Pour chaque hauteur T des 300 zéros publiés (Odlyzko), on ÉVALUE des
formules à un β SYNTHÉTIQUE ∈ {0.4, 0.2, 0.05} (z = β+iT, miroir z* = (1-β)+iT, même hauteur). Ce sont des calculs
sur les définitions, jamais des observations de zéros OFF, jamais des preuves. Seule la partie ON (β=1/2) porte
sur de vrais zéros. Définitions (E121) : φ=arctan(T/β), C_k=exp((φ+kπ)/T), pivot k=⌈(T log q-φ)/π⌉-1
(plus petit k avec q ≤ C_{k+1}), p_min(zéro j)=p_j (p_0=2), Occ=p_{j-1}. Pas de réseau."""
import math, os, bisect
from fractions import Fraction
HERE = os.path.dirname(os.path.abspath(__file__))
T = [float(l) for l in open(os.path.join(HERE, "data", "odlyzko_zeros1_first300.txt")) if l.strip()]
N = len(T)
def sieve(n):
    s = bytearray([1]) * (n + 1); s[0] = s[1] = 0
    for i in range(2, int(n ** .5) + 1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n + 1) if s[i]]
PR = sieve(5000)
pmin = [PR[j] for j in range(1, N + 1)]       # p_min du zéro j (1-indexé) = p_j
occ = [PR[j - 1] for j in range(1, N + 1)]    # Occ = p_{j-1}
pmin_star = [PR[j + 1] for j in range(1, N + 1)]  # modèle de rang : le miroir consomme le rang suivant
BETAS = (0.4, 0.2, 0.05)
phase = lambda b, t: math.atan(t / b)
norm = lambda b, t: math.hypot(b, t)
logC = lambda b, t, k: (phase(b, t) + k * math.pi) / t
pivot = lambda b, t, q: math.ceil((t * math.log(q) - phase(b, t)) / math.pi) - 1
out = []
def P(s=""): print(s); out.append(s)
def mm(x): return f"min {min(x):.6g}, max {max(x):.6g}"
V = lambda b, t: 0.5 * math.log(((1 - b) ** 2 + t * t) / (b * b + t * t))

P("# E123 — hypothèses de la force verticale : F1a-F1d, F2a-F2c, F4 (300 hauteurs Odlyzko, β synthétique)\n")
P("**AVERTISSEMENT (en tête).** Aucun zéro hors ligne n'existe (son existence nierait RH). Pour chacune des 300 hauteurs T "
  "de zéros publiés (ON, β=1/2), on ÉVALUE des formules à un β SYNTHÉTIQUE ∈ {0.4, 0.2, 0.05} ; le miroir z* est (1-β)+iT, "
  "à la même hauteur. Chaque mesure hors ligne est une formule évaluée, pas un zéro observé ; rien ici n'est une preuve, "
  "aucune contradiction n'en sort, `RH_FOUND` inchangé. Seule la partie F1d (β=1/2) porte sur de vrais zéros.\n")

# ---------------- F1a, F1b, F1c
P("## F1a — résultante horizontale δ+δ* (attendu 0 exactement)")
for b in BETAS:
    s = [(b - .5) + ((1 - b) - .5) for _ in T]
    ex = Fraction(str(b)) - Fraction(1, 2) + (1 - Fraction(str(b))) - Fraction(1, 2)
    P(f"- β={b} : flottant {sum(x == 0.0 for x in s)}/{N} égaux à 0 exactement (|δ+δ*| max {max(abs(x) for x in s):.3g}) ; rationnel exact : {ex} (=0 : {ex == 0})")
P("\n## F1b — tension 2δ² (δ²+δ*²)")
for b in BETAS:
    d, ds = b - .5, (1 - b) - .5
    P(f"- β={b} : δ²+δ*² = {d*d+ds*ds:.6g} ; 2δ² = {2*d*d:.6g} ; écart {abs(d*d+ds*ds-2*d*d):.2g} ; identique sur {N}/{N} hauteurs (indépendant de T) ; >0 : {d*d+ds*ds>0}")
P("- ON (β=1/2) : δ=0, 2δ²=0.")
P("\n## F1c — V(z,z*) = ½ log(((1-β)²+T²)/(β²+T²)) ; rapport V/(1-2β) vs log 2")
l2 = math.log(2); f1c_ok = True
for b in BETAS:
    v = [V(b, t) for t in T]; r = [x / (1 - 2 * b) for x in v]; mg = [l2 - x for x in r]
    pos = sum(x > 0 for x in v); under = sum(x < l2 for x in r); f1c_ok &= (pos == N and under == N)
    P(f"- β={b} : V>0 : {pos}/{N} ({mm(v)}) ; V/(1-2β) : {mm(r)} ; V/(1-2β)<log 2 : {under}/{N}, marge min log2-V/Δβ = {min(mg):.6f}")
P(f"- β=1/2 : V = {V(.5, T[0])} (=0 exactement : {V(.5, T[0]) == 0.0}) ; V=0 ⟺ β=1/2.")

# ---------------- F1d
P("\n## F1d — passages ON consécutifs (β=1/2, vrais zéros) : H=0, V>0, poussée ‖zt_l q‖<‖zt_e q‖")
n = N - 1; rho = [norm(.5, t) for t in T]
Vs = [math.log(rho[i + 1] / rho[i]) for i in range(n)]
P(f"- H = (β_l-β_e)·log q = 0 pour tout q : {n}/{n} (β_l=β_e=1/2)")
P(f"- V = log(‖ρ_l‖/‖ρ_e‖) > 0 : {sum(v > 0 for v in Vs)}/{n} ({mm(Vs)})")
for nm, ql in (("q=2", [2] * n), ("q=Occ(e)", occ[:n]), ("q=p_min(e)", pmin[:n]), ("q=p_min(l)", pmin[1:])):
    P(f"- ‖zt_l q‖<‖zt_e q‖ à {nm} : {sum(ql[i]**.5/rho[i+1] < ql[i]**.5/rho[i] for i in range(n))}/{n}")
F1d_ok = all(v > 0 for v in Vs)

# ---------------- F2a
P("\n## F2a — injectivité (phase, ‖ρ‖) : 300 ON + 300 z synthétiques + 300 miroirs z*")
F2a_ok = True
for b in BETAS:
    pts = [(.5, t) for t in T] + [(b, t) for t in T] + [(1 - b, t) for t in T]
    key = [(phase(x, t), norm(x, t)) for x, t in pts]
    dist = len(set(key)); err = 0.0
    for (x, t), (ph, nr) in zip(pts, key):     # reconstruction ρ = ‖ρ‖(cos φ, sin φ) avec φ=arctan(T/β)
        err = max(err, abs(nr * math.cos(ph) - x), abs(nr * math.sin(ph) - t))
    sep = min(math.hypot(key[i][0] - key[j][0], (key[i][1] - key[j][1]) / key[j][1])
              for i in range(len(key)) for j in range(i))
    F2a_ok &= dist == len(pts)
    P(f"- β={b} : paires (phase,norme) distinctes : {dist}/{len(pts)} ; ρ reconstruit depuis (phase,norme), erreur max {err:.2e} ; séparation minimale (φ, ‖ρ‖ relatif) {sep:.3e}")

# ---------------- F2b
P("\n## F2b — entrelacement : C_k(z*) ∈ ]C_{k-1}(z), C_k(z)[ pour k=pivot-3..pivot+3")
F2b_ok = True
for b in BETAS:
    tot = ins = 0; fr = []; piv_ok = 0
    for j, t in enumerate(T):
        kp = pivot(b, t, pmin[j]); good_piv = False
        for k in range(kp - 3, kp + 4):
            lo, hi, x = logC(b, t, k - 1), logC(b, t, k), logC(1 - b, t, k)
            tot += 1
            if lo < x < hi:
                ins += 1; fr.append((x - lo) / (hi - lo))
                if k == kp: good_piv = True
        piv_ok += good_piv
    F2b_ok &= (ins == tot)
    P(f"- β={b} : contacts de z* strictement dans une cellule de z : {ins}/{tot} (7 contacts × {N} hauteurs) ; au pivot k : {piv_ok}/{N} ; position relative dans la cellule : {mm(fr)}")
P("\nMême test, deux ON consécutifs de hauteurs différentes (β=1/2, vrais zéros) : nombre de contacts de l dans chaque cellule ]C_{k'}(e), C_{k'+1}(e)] de e, k'=pivot(e)-3..pivot(e)+2 (6 cellules) :")
hist = {}; allone = 0; cells = 0
for i in range(n):
    e, l = T[i], T[i + 1]; kp = pivot(.5, e, pmin[i]); pl, pe = phase(.5, l), phase(.5, e); a1 = 0
    for kk in range(kp - 3, kp + 3):
        lo, hi = logC(.5, e, kk), logC(.5, e, kk + 1)
        cnt = sum(1 for m in range(-2000, 2000) if lo < (pl + m * math.pi) / l <= hi) if False else \
              max(0, math.floor((hi * l - pl) / math.pi) - math.floor((lo * l - pl) / math.pi))
        hist[cnt] = hist.get(cnt, 0) + 1; cells += 1; a1 += (cnt == 1)
    allone += (a1 == 6)
P("- répartition (contacts de l par cellule de e) : " + ", ".join(f"{c} contact(s) : {v}/{cells}" for c, v in sorted(hist.items())))
P(f"- passages où les 6 cellules autour du pivot ont exactement 1 contact de l : {allone}/{n}")
P("- Un zéro ON voisin insère donc lui aussi ses contacts DANS les cellules de e (1 ou 2 par cellule ici) : l'insertion est universelle, pas une signature OFF.")

# ---------------- F2c
P("\n## F2c — p_min(z*) ≠ p_min(z) (rang suivant) ; cellule de la Tour de z où tombe p_min(z*)")
F2c_neq = sum(pmin_star[j] != pmin[j] for j in range(N))
P(f"- p_min(z*)=p_{{j+1}} ≠ p_min(z)=p_j : {F2c_neq}/{N} (indépendant de β ; Occ(z*)=p_min(z) (rang j+1 : Occ=p_j) : {sum(PR[j]==pmin[j-1] for j in range(2,N+1))+1}/{N} par le modèle de rang)")
for b in BETAS:
    same = 0; dk = {}
    for j, t in enumerate(T):
        d = pivot(b, t, pmin_star[j]) - pivot(b, t, pmin[j]); dk[d] = dk.get(d, 0) + 1; same += (d == 0)
    P(f"- β={b} : p_min(z*) dans la MÊME cellule de la Tour de z que p_min(z) : {same}/{N} ; cellule différente : {N-same}/{N} ; écart de pivot {dict(sorted(dk.items()))}")
P("- Deux zéros ↔ deux pointeurs premiers distincts (injectivité), mais leurs primes peuvent partager une cellule de la Tour de z : l'exclusion vit dans le pointeur, pas dans la géométrie des cellules.")

# ---------------- F4
P("\n## F4 — H(z,z*,q) = (1-2β)·log q > V(z,z*) aux premiers q = 2, Occ, p_min")
F4_ok = True
for b in BETAS:
    dl = 1 - 2 * b; row = []
    for nm, qs in (("q=2", [2] * N), ("q=Occ", occ), ("q=p_min", pmin)):
        m = [dl * math.log(q) - V(b, t) for q, t in zip(qs, T)]
        c = sum(x > 0 for x in m); F4_ok &= (c == N); row.append(f"{nm} : {c}/{N} (H-V {mm(m)})")
    th = [math.exp(V(b, t) / dl) for t in T]
    P(f"- β={b} : " + " ; ".join(row) + f" ; seuil exp(V/Δβ) : {mm(th)} (<2 : {sum(x<2 for x in th)}/{N})")

# ---------------- Lecture
P("\n## Lecture (verdicts sur les définitions ; PAS des preuves)")
P("Rappel : β synthétique, aucun zéro OFF observé ; un verdict « VRAI partout » ci-dessous signifie « vrai pour la formule évaluée sur les 300 hauteurs », pas « vrai d'un zéro hors ligne ».")
P(f"- **F1a** (résultante δ+δ*=0) : VRAIE partout (identité algébrique, tous β). NON-signature : ON et OFF donnent 0, elle ne sépare rien.")
P(f"- **F1b** (tension 2δ²) : VRAIE partout (identité) ; nulle ⟺ β=1/2. Distingue la ligne mais est une fonction de β seul, indépendante de T et de toute Tour : ce n'est pas un test sur un zéro observé.")
P(f"- **F1c** (V(z,z*)>0 hors ligne, =0 sur la ligne ; V/Δβ<log 2) : {'VRAIE partout' if f1c_ok else 'FAUSSE quelque part'} sur les 300 hauteurs ; V/Δβ ≈ 1/(2‖ρ‖²) très inférieur à log 2. Signature ON/OFF au sens de la formule seulement (V=0 ⟺ β=1/2), petite hors ligne.")
P(f"- **F1d** (passages ON : H=0, V>0, poussée verticale) : {'VRAIE' if F1d_ok else 'FAUSSE'} sur les 299 passages réels ; c'est le trait ON, pas une preuve pour tout passage.")
P(f"- **F2a** (injectivité polaire) : {'VRAIE partout' if F2a_ok else 'FAUSSE'} (900/900 paires distinctes, ρ reconstruit). NON-signature : vraie pour ON et OFF.")
P(f"- **F2b** (aucun contact d'un autre zéro dans une cellule) : {'FAUSSE (RÉFUTÉE) : entrelacement strict partout' if F2b_ok else 'non uniforme'} ; les ON voisins insèrent aussi leurs contacts. NON-signature OFF : l'insertion est universelle.")
P(f"- **F2c** (p_min(z*)≠p_min(z)) : VRAIE {F2c_neq}/{N} sous le modèle de rang (injectivité du pointeur) ; la cellule de la Tour de z n'est en revanche PAS un discriminant (mêmes/différentes cellules, voir les comptes). NON-signature ON/OFF : le modèle de rang est indépendant de β.")
P(f"- **F4** (H>V aux premiers q≥2) : {'VRAIE partout' if F4_ok else 'FAUSSE quelque part'} (seuil exp(V/Δβ) ≈ 1+O(1/T²) < 2). Ceci décrit le miroir OFF de même hauteur ; cela ne dit rien d'un passage entre zéros de hauteurs différentes.")
P("- **Bilan** : seules F1b/F1c sont des signatures ON/OFF, et elles ne dépendent que de β (formule) ; F1a, F2a, F2c, F4 sont vraies des deux côtés ou par construction ; F2b est fausse. Le calcul confirme le plan (F1∧F2∧F3 n'impliquent pas la force verticale ; la force verticale sur tout passage ⟺ RH, compilé) sans aucune prémisse nouvelle. Ce ne sont pas des preuves ; `RH_FOUND` inchangé.")
open(os.path.join(HERE, "e123_vertical_force_hypotheses_published_output.md"), "w").write("\n".join(out) + "\n")
