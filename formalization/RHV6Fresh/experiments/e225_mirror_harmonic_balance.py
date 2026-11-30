#!/usr/bin/env python3
"""E225 — paire miroir et équilibre collectif (mission E224–E230, 2026-10-13).

Paire HYPOTHÉTIQUE rho± = 1/2 ± d + iT (jamais des zéros de zeta). Exponentielles normalisées v± = e^{±dt}e^{iTt} :
v+ + v− = 2cosh(dt)e^{iTt}, v+ − v− = 2sinh(dt)e^{iTt} (Lean : mirrorMode_add, mirrorMode_sub, FERMÉS).
Les vraies Tours portent les dénominateurs 1/rho± (DIFFÉRENTS) : u±(x)/√x = e^{±dt}e^{iTt}/rho±. On étudie séparément :
signal complexe, parties réelle / imaginaire, amplitudes, énergies, terme croisé, t → +∞, t → −∞ (x → 0⁺).
Puis la compensation : le complément collectif (300 vrais zéros, coefficients libres) peut-il annuler la croissance cosh sur
une fenêtre ? (E221 l'a mesuré en canal J ; ici canal psi normalisé, ajustement sur fenêtre, lecture hors fenêtre.)
"""
import os, json, math, time
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "e225_mirror_harmonic_balance"); os.makedirs(OUT, exist_ok=True)
TS = np.loadtxt(os.path.join(HERE, "data", "odlyzko_zeros1_first5000.txt"))
PAL = ["#2a78d6", "#eb6834", "#1baf7a", "#eda100", "#e87ba4", "#008300"]
LOG = []


def check(label, cond, detail=""):
    LOG.append(f"- {label} : {'PASS' if cond else 'FAIL'} — {detail}")
    assert cond, label


t = np.linspace(-12, 12, 4001)
T = 0.5 * (TS[9] + TS[10])
worst = 0.0
for d in (0.05, 0.1, 0.25):
    vp = np.exp((d + 1j * T) * t); vm = np.exp((-d + 1j * T) * t)
    worst = max(worst, np.max(np.abs(vp + vm - 2 * np.cosh(d * t) * np.exp(1j * T * t)) / np.cosh(d * t)),
                np.max(np.abs(vp - vm - 2 * np.sinh(d * t) * np.exp(1j * T * t)) / np.cosh(d * t)))
check("identités cosh / sinh (exponentielles normalisées)", worst < 1e-12, f"{worst:.1e}")

d = 0.1
rp, rm = complex(.5 + d, T), complex(.5 - d, T)
up = np.exp((d + 1j * T) * t) / rp; um = np.exp((-d + 1j * T) * t) / rm
pair = up + um
# terme croisé et module réel avec dénominateurs
cross = 2 * np.real(up * np.conj(um))
check("|paire|² = |u+|² + |u−|² + 2 Re(u+ conj u−) (dénominateurs exacts)",
      np.max(np.abs(np.abs(pair) ** 2 - (np.abs(up) ** 2 + np.abs(um) ** 2 + cross))) < 1e-12)
# Re(u+ conj u−) = Re(1/(rp conj rm)) constant en t (même fréquence) : la phase relative est figée
crossconst = 2 * np.real(1 / (rp * np.conj(rm)))
check("terme croisé constant en t, = 2 Re(1/(ρ+ conj ρ−)) > 0 : aucune compensation INTERNE à la paire",
      np.max(np.abs(cross - crossconst)) < 1e-12 and crossconst > 0, f"{crossconst:.3e}")
ratio_plus = np.abs(pair[-1]) / (np.cosh(d * t[-1]) * 2 / abs(complex(.5, T)))
ratio_minus = np.abs(pair[0]) / (np.cosh(d * t[0]) * 2 / abs(complex(.5, T)))
check("t → ±∞ : |paire| ~ cosh(dt)·2/|ρ| des DEUX côtés (le membre bas domine en x → 0⁺)",
      abs(ratio_plus - 1) < 0.05 and abs(ratio_minus - 1) < 0.05, f"rapports {ratio_plus:.4f}, {ratio_minus:.4f}")
re_env = np.max(np.abs(np.real(pair[-200:]))) / np.max(np.abs(pair[-200:]))
check("parties réelle et imaginaire : même enveloppe que le module (oscillation à la fréquence T)", re_env > 0.95,
      f"{re_env:.4f}")

# compensation collective : canal psi normalisé, 300 vrais zéros à coefficients libres
uu = np.linspace(math.log(10), math.log(10 ** 7), 6000)
target = -2 * np.real(np.exp((d + 1j * T) * uu) / rp + np.exp((-d + 1j * T) * uu) / rm)  # contribution hypothétique
basis = []
for g in TS[:300]:
    r = complex(.5, g)
    e = np.exp(1j * g * uu) / r
    basis += [np.real(e), np.imag(e)]
B = np.array(basis).T
res = {}
T10 = TS[9]
rp10, rm10 = complex(.5 + d, T10), complex(.5 - d, T10)
target_R = (-2 * np.real(np.exp((d + 1j * T10) * uu) / rp10 + np.exp((-d + 1j * T10) * uu) / rm10)
            + 2 * np.real(np.exp(1j * T10 * uu) / complex(.5, T10)))  # remplacement du zéro 10 par la paire (défaut)
for cas, tgt in (("insertion à T'", target), ("remplacement du zéro 10", target_R)):
    for (a, b) in ((math.log(10), math.log(10 ** 4)), (math.log(10 ** 3), math.log(10 ** 6))):
        m = (uu >= a) & (uu <= b)
        c, *_ = np.linalg.lstsq(B[m], -tgt[m], rcond=None)
        resid = tgt + B @ c
        inside = np.sqrt(np.mean(resid[m] ** 2)) / np.sqrt(np.mean(tgt[m] ** 2))
        outside = np.sqrt(np.mean(resid[~m] ** 2)) / np.sqrt(np.mean(tgt[~m] ** 2))
        res[f"{cas}, u ∈ [{a:.1f},{b:.1f}]"] = dict(dedans=inside, dehors=outside)
LOG.append("- compensation libre (300 modes ON, coefficients réels libres, 600 paramètres), paire d = 0,1 : " +
           "; ".join(f"{k} : résidu relatif dedans {v['dedans']:.3f}, dehors {v['dehors']:.3f}" for k, v in res.items()))
ins = [v for k, v in res.items() if k.startswith("insertion")]
rep = [v for k, v in res.items() if k.startswith("remplacement")]
check("insertion à une fréquence nouvelle : non compensée par les modes ON de fréquences fixées (résidu dedans > 0,9 ; "
      "séparation des fréquences = unicité spectrale, déjà compilée)", all(v["dedans"] > 0.9 for v in ins))
check("remplacement à la même hauteur : défaut d'ordre d² largement absorbé sur la fenêtre (dedans < 0,5), "
      "dégradé hors de la fenêtre (dehors > dedans) : compensation locale ni exclue ni transportée",
      all(v["dedans"] < 0.5 and v["dehors"] > v["dedans"] for v in rep))

fig, ax = plt.subplots(1, 2, figsize=(14, 5))
ax[0].plot(t, np.abs(up), color=PAL[1], lw=1.5, label="|u₊|/√x (amplifié)")
ax[0].plot(t, np.abs(um), color=PAL[2], lw=1.5, label="|u₋|/√x (amorti)")
ax[0].plot(t, np.abs(pair), color=PAL[0], lw=2, label="|u₊ + u₋|/√x (paire)")
ax[0].plot(t, 2 * np.cosh(d * t) / abs(complex(.5, T)), color=PAL[3], ls="--", lw=1.5, label="2cosh(dt)/|ρ|")
ax[0].axhline(2 / abs(complex(.5, T)), color="#888", lw=1, ls=":", label="double ON 2/|ρ|")
ax[0].set_xlabel("t = log x (t < 0 : x < 1)"); ax[0].set_ylabel("amplitude normalisée")
ax[0].set_title(f"Paire miroir hypothétique d = {d}, T = {T:.2f} : croissance cosh des deux côtés")
ax[0].legend(fontsize=8); ax[0].grid(alpha=.25)
lab = list(res.keys()); xs = np.arange(len(lab))
ax[1].bar(xs - 0.2, [res[k]["dedans"] for k in lab], 0.4, color=PAL[0], label="dans la fenêtre d'ajustement")
ax[1].bar(xs + 0.2, [res[k]["dehors"] for k in lab], 0.4, color=PAL[1], label="hors de la fenêtre")
ax[1].set_xticks(xs); ax[1].set_xticklabels(lab, fontsize=7, rotation=12); ax[1].legend(fontsize=8)
ax[1].axhline(1, color="#888", lw=1, ls=":")
ax[1].set_ylabel("résidu relatif"); ax[1].set_title("Compensation libre par 300 modes ON (coefficients réels libres)")
ax[1].grid(alpha=.25, axis="y")
fig.tight_layout()
for ext in ("png", "svg"):
    fig.savefig(os.path.join(OUT, f"e225_fig_mirror.{ext}"), dpi=120)
plt.close(fig)
metrics = dict(duree_s=round(time.time() - T0, 1), pass_=sum(": PASS" in l for l in LOG), fail=sum(": FAIL" in l for l in LOG),
               cross=crossconst, compensation=res)
json.dump(metrics, open(os.path.join(OUT, "e225_metrics.json"), "w"), indent=1)
open(os.path.join(OUT, "e225_output.md"), "w").write("# E225 — sortie\n\n" + "\n".join(LOG) + "\n")
print("\n".join(LOG)); print(metrics["pass_"], metrics["fail"], metrics["duree_s"])
