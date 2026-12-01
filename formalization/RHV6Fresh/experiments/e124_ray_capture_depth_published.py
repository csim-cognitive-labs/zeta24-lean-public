"""E124 — profondeur d'insertion D(z) = (φ − φ*)/π (Terminal/RayCapture.lean), contrôle numérique.

Hauteurs : 300 zéros publiés d'Odlyzko ; β SYNTHÉTIQUE (aucun zéro hors ligne n'est connu).
Contrôles : R1b (position relative = 1 − D, recalculée depuis les contacts), R2 (signe, |D| < 1/2),
R3 (dichotomie : superposé ssi β = 1/2, sinon strictement entrelacé), R4 (0 ≤ D ≤ (1−2β)/(πT)).
"""
import math, os
HERE = os.path.dirname(os.path.abspath(__file__))
T = [float(l) for l in open(os.path.join(HERE, "data", "odlyzko_zeros1_first300.txt")) if l.strip()]
out = []
def P(s=""): print(s); out.append(s)
def C(t, b, k): return math.exp((math.atan(t / b) + k * math.pi) / t)
def D(t, b): return (math.atan(t / b) - math.atan(t / (1 - b))) / math.pi

P("# E124 — profondeur d'insertion du miroir (capture des rayons)"); P()
P("β synthétique ; T = 300 zéros publiés ; k ∈ {−3..3}."); P()
for b in [0.5, 0.45, 0.3, 0.1, 0.01, 0.55, 0.9]:
    okR1 = okR3 = okR4 = 0; n = 0; Ds = []; pos = []
    for t in T:
        d = D(t, b); Ds.append(d)
        for k in range(-3, 4):
            n += 1
            rel = (math.log(C(t, 1 - b, k)) - math.log(C(t, b, k - 1))) / (math.pi / t)
            pos.append(rel)
            okR1 += abs(rel - (1 - d)) < 1e-9
            cz, cm = C(t, b, k), C(t, 1 - b, k)
            sup = abs(cm - cz) <= 1e-12 * cz
            inter = (C(t, b, k - 1) < cm < cz) or (cz < cm < C(t, b, k + 1))
            okR3 += (sup and not inter and b == 0.5) or (inter and not sup and b != 0.5)
        if b <= 0.5:
            okR4 += (-1e-15 <= d <= (1 - 2 * b) / (math.pi * t) + 1e-15)
    P(f"β={b}: R1b {okR1}/{n} ; R3 {okR3}/{n} ; |D|<1/2 {sum(abs(x) < 0.5 for x in Ds)}/300 ; "
      f"D ∈ [{min(Ds):.3e}, {max(Ds):.3e}] ; position relative ∈ [{min(pos):.6f}, {max(pos):.6f}]"
      + (f" ; R4 {okR4}/300" if b <= 0.5 else ""))
P()
P("Lecture : hors ligne la position relative reste strictement < 1 (β < 1/2) ou > 1 (β > 1/2) ;")
P("le défaut D décroît comme 1/T (R4) sans jamais s'annuler : presque-capture, jamais capture.")
open(os.path.join(HERE, "e124_ray_capture_depth_published_output.md"), "w").write("\n".join(out) + "\n")
