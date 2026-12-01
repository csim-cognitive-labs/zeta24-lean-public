"""Outils communs de la mission E231–E238 (2026-10-13) : fenêtres de deux écarts, paires miroirs HYPOTHÉTIQUES.

Conventions (identiques à E204/E219/E229) :
* contribution de Chebyshev d'un zéro ρ (avec son conjugué) : u_ρ(x) = −2 Re(x^ρ/ρ) ; incrément sur [a, b] :
  −2 Re((b^ρ − a^ρ)/ρ) = −2 Re ∫_a^b t^{ρ−1} dt (Lean : signatureGap_eq_integral) ;
* contribution de comptage : b_ρ(x) = −2 Re Ei(ρ log x) (branche principale, E204) ;
* contribution lissée : −m x^ρ/(ρ(ρ+1)) (canal smoothedRemainder, Lean) ;
* paire miroir hypothétique à la hauteur T : ρ± = 1/2 ± d + iT ; JAMAIS des zéros de ζ.
"""
import os, json, time
import numpy as np
from scipy.special import exp1

HERE = os.path.dirname(os.path.abspath(__file__))
TS = np.loadtxt(os.path.join(HERE, "data", "odlyzko_zeros1_first5000.txt"))
PAL = ["#2a78d6", "#eb6834", "#1baf7a", "#eda100", "#e87ba4", "#008300", "#7a5bd6", "#5a5a5a"]


class Log:
    def __init__(self):
        self.lines = []

    def check(self, label, cond, detail=""):
        self.lines.append(f"- {label} : {'PASS' if cond else 'FAIL'} — {detail}")
        assert cond, label

    def note(self, s):
        self.lines.append(f"- {s}")

    def counts(self):
        return sum(": PASS" in l for l in self.lines), sum(": FAIL" in l for l in self.lines)


def primes_upto(N):
    s = np.ones(N + 1, dtype=bool); s[:2] = False
    for i in range(2, int(N ** .5) + 1):
        if s[i]:
            s[i * i::i] = False
    return np.nonzero(s)[0]


def vonmangoldt_upto(N):
    lam = np.zeros(N + 1)
    for p in primes_upto(N):
        pk = p
        while pk <= N:
            lam[pk] = np.log(p); pk *= p
    return lam


def ei(z):
    return -exp1(-z) + 1j * np.pi * np.sign(np.imag(z))


def gap_delta(rho, a, b):
    """(b^ρ − a^ρ)/ρ, vectorisé."""
    return (np.power(b, rho) - np.power(a, rho)) / rho


def cheb_incr(rho, a, b, m=1.0):
    return -2.0 * m * np.real(gap_delta(rho, a, b))


def count_contrib(rho, x):
    return -2.0 * np.real(ei(rho * np.log(x)))


def smoothed_term(rho, x, m=1.0):
    """−2 m Re(x^ρ/(ρ(ρ+1))) : contribution lissée du zéro et de son conjugué."""
    return -2.0 * m * np.real(np.power(x, rho) / (rho * (rho + 1)))


def save(out, name, log, metrics, t0):
    metrics = dict(metrics)
    metrics["duree_s"] = round(time.time() - t0, 1)
    metrics["pass_"], metrics["fail"] = log.counts()
    json.dump(metrics, open(os.path.join(out, f"{name}_metrics.json"), "w"), indent=1, default=float)
    open(os.path.join(out, f"{name}_output.md"), "w").write(f"# {name.upper()} — sortie\n\n" + "\n".join(log.lines) + "\n")
    print("\n".join(log.lines)); print(metrics["pass_"], metrics["fail"], metrics["duree_s"])
