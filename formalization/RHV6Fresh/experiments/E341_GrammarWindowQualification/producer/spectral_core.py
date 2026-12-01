"""E341 — noyau commun (aucune donnée de zéro).

Fonctionnelle de test dans le PLAN DU COMPTAGE.  Pour g à support compact dans (1, ∞),
    ∫ g d(J0 − F) = − Σ_ρ ∫ g(x) x^{ρ−1} / log x dx          (formule explicite de Riemann,
forme distributionnelle ; somme absolument convergente pour g lisse).  Avec
    g_ω(x) = x^{−1/2} · w(log x) · e^{−iω log x} · log x,
w = sin^{2K}(π(u−a)/L) sur [a, b] = [log x_a, log x_b], L = b − a :
    côté premiers  P(ω) = Σ_{n=p^k ∈ (x_a,x_b)} log p · n^{−1/2} w(log n) e^{−iω log n}
                          − ∫_a^b w(u) e^{−iωu} [e^{u/2} − e^{−u/2}/(e^{2u} − 1)] du
    côté zéros     P(ω) = − Σ_ρ m_ρ Ŵ(ρ − 1/2 − iω),   Ŵ(z) = ∫_a^b w(u) e^{zu} du.
Le fond F (pôle + zéros triviaux) est le seul terme analytique ; il ne contient aucune
information sur les zéros non triviaux.  Les atomes J0 ont le poids 1/k ; le facteur log x de
g_ω les convertit en Λ(n) (aucun poids libre).
"""
import math
from math import comb

import numpy as np


def sieve(n):
    b = bytearray([1]) * (n + 1)
    b[0] = b[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if b[i]:
            b[i * i::i] = bytearray(len(b[i * i::i]))
    return np.nonzero(np.frombuffer(bytes(b), dtype=np.uint8))[0]


def prime_power_atoms(xmax):
    """(n, k, log p) pour toutes les puissances premières n = p^k <= xmax."""
    out = []
    for p in sieve(xmax):
        p = int(p)
        q, k = p, 1
        while q <= xmax:
            out.append((q, k, math.log(p)))
            q *= p
            k += 1
    out.sort()
    return np.array(out, dtype=float)


class Window:
    def __init__(self, xa, xb, K):
        self.xa, self.xb, self.K = xa, xb, K
        self.a, self.b = math.log(xa), math.log(xb)
        self.L = self.b - self.a
        j = np.arange(2 * K + 1)
        self.nu = (2 * j - 2 * K) * np.pi / self.L
        self.c = np.array([comb(2 * K, int(jj)) * (-1) ** int(jj) for jj in j], dtype=float) / (-4.0) ** K

    def w(self, u):
        t = np.clip((u - self.a) / self.L, 0.0, 1.0)
        return np.sin(np.pi * t) ** (2 * self.K)

    def w_deriv_l1(self, m, npts=200_001):
        """||w^{(m)}||_1, par l'expansion exponentielle exacte, intégrée sur grille fine."""
        u = np.linspace(self.a, self.b, npts)
        val = np.zeros_like(u, dtype=complex)
        for cj, nu in zip(self.c, self.nu):
            val += cj * (1j * nu) ** m * np.exp(1j * nu * (u - self.a))
        y = np.abs(val.real)
        return float(np.trapezoid(y, u))

    def W_hat(self, z):
        """Ŵ(z) = ∫_a^b w(u) e^{zu} du, forme fermée (somme de 2K+1 exponentielles)."""
        z = np.asarray(z, dtype=complex)
        out = np.zeros(z.shape, dtype=complex)
        for cj, nu in zip(self.c, self.nu):
            s = z + 1j * nu
            small = np.abs(s) < 1e-9
            ss = np.where(small, 1.0, s)
            t = (np.exp(s * self.b) - np.exp(s * self.a)) / ss
            t = np.where(small, self.L * np.exp(s * self.a), t)
            out += cj * np.exp(-1j * nu * self.a) * t
        return out

    def dW_hat(self, z):
        """dŴ/dz = ∫ u w(u) e^{zu} du (quadrature de Gauss–Legendre, intégrande lisse)."""
        z = np.asarray(z, dtype=complex)
        x, wg = np.polynomial.legendre.leggauss(400)
        u = self.L / 2 * x + (self.a + self.b) / 2
        wg = wg * self.L / 2
        return (u * self.w(u) * wg)[None, :].__mul__(np.exp(np.outer(z.ravel(), u))).sum(1).reshape(z.shape)

    def prime_side(self, atoms, omega):
        n = atoms[:, 0]
        sel = (n > self.xa) & (n < self.xb)
        n, lam = n[sel], atoms[sel, 2]
        u = np.log(n)
        amp = lam * n ** -0.5 * self.w(u)
        S = np.zeros(len(omega), dtype=complex)
        for i0 in range(0, len(u), 4000):           # par blocs (mémoire)
            S += np.exp(-1j * np.outer(omega, u[i0:i0 + 4000])) @ amp[i0:i0 + 4000]
        x, wg = np.polynomial.legendre.leggauss(1500)
        ug = self.L / 2 * x + (self.a + self.b) / 2
        wg = wg * self.L / 2
        dens = self.w(ug) * (np.exp(ug / 2) - np.exp(-ug / 2) / np.expm1(2 * ug)) * wg
        bg = np.exp(-1j * np.outer(omega, ug)) @ dens
        return S - bg, int(sel.sum())

    def mode(self, T, beta, omega, m=1):
        """Contribution canonique d'un zéro ρ = β + iT ET de son conjugué : −m[Ŵ(ρ−½−iω) + Ŵ(ρ̄−½−iω)]."""
        d = beta - 0.5
        return -m * (self.W_hat(d + 1j * (T - omega)) + self.W_hat(d - 1j * (T + omega)))


# ---- Borne du complément (contrat C) -------------------------------------------------
# Entrées analytiques EXTERNES (déclarées, sans position de zéro) :
#  (E1) bande : 0 < β < 1 pour tout zéro non trivial (|β − 1/2| < 1/2) ;
#  (E2) Trudgian (J. Number Theory 134, 2014, Cor. 1) : pour T >= e,
#       |N(T) − (T/2π) log(T/2πe) − 7/8| <= 0.112 log T + 0.278 log log T + 2.510 + 0.2/T.
# Ni (E1) ni (E2) n'est compilé dans RHV6Fresh avec constantes explicites
# (`zeta_local_zero_count` a une constante existentielle).

def trudgian_err(T):
    return 0.112 * np.log(T) + 0.278 * np.log(np.log(T)) + 2.510 + 0.2 / T


def N_main(T):
    return T / (2 * np.pi) * np.log(T / (2 * np.pi * np.e)) + 7 / 8


def N_up(T):
    return N_main(T) + trudgian_err(T)


def N_lo(T):
    return np.maximum(N_main(T) - trudgian_err(T), 0.0)


def complement_bound(win, omega, T_cut, d_max=0.5, n_cut_exact=None, mmax=None):
    """Borne B(ω) >= |Σ_{zéros ρ non modélisés} Ŵ(ρ − 1/2 − iω)|, pour les zéros de hauteur
    γ > T_cut (et TOUS les conjugués de hauteur −γ < −T_cut).  Pour z = d + iΔ :
       |Ŵ(z)| <= min_m e^{d_max b} ||w^{(m)}||_1 / |Δ|^m   (intégrations par parties, m <= 2K),
    puis Σ_{γ>T_c} Φ(γ−ω) <= −Φ(T_c−ω) N(T_c) + ∫_{T_c}^∞ N_up(t) |Φ'(t−ω)| dt (Φ décroissante).
    n_cut_exact : valeur exacte de N(T_c) si un certificat de comptage est utilisé, sinon N_lo."""
    K = win.K
    mmax = 2 * K if mmax is None else mmax
    norms = np.array([win.w_deriv_l1(m) for m in range(mmax + 1)])
    amp = math.exp(d_max * win.b)

    def Phi(D):
        D = np.asarray(D, dtype=float)
        with np.errstate(divide="ignore"):
            vals = np.array([norms[m] / np.where(D > 0, D, np.inf) ** m if m else np.full_like(D, norms[0])
                             for m in range(mmax + 1)])
        return amp * vals.min(axis=0)

    tgrid = np.concatenate([np.linspace(T_cut, T_cut + 200, 40001), np.geomspace(T_cut + 200, 1e7, 20001)[1:]])
    Nu = N_up(tgrid)
    Nc = N_lo(T_cut) if n_cut_exact is None else n_cut_exact
    out = np.empty(len(omega))
    for i, om in enumerate(omega):
        tot = 0.0
        for sgn in (-1.0, +1.0):          # sgn = −1 : zéros γ > T_c ; sgn = +1 : leurs conjugués
            D = tgrid + sgn * om if sgn > 0 else tgrid - om
            ph = Phi(D)
            # Φ est décroissante en t (D croissant) dès que D > 0
            dph = -np.diff(ph)
            # majoration : N croissante, donc N <= N_up(t_{i+1}) sur [t_i, t_{i+1}]
            # queue t > 1e7 : Φ <= A t^{-m}, N_up(t) <= t log t ⟹ ∫ N_up |Φ'| <= 15 Φ(1e7) N_up(1e7) (m >= 2, N_up >= t log t / 2π)
            tail = 15.0 * Phi(np.array([1e7 + (om if sgn > 0 else -om)]))[0] * N_up(1e7)
            tot += -ph[0] * Nc + float(np.sum(Nu[1:] * np.maximum(dph, 0))) + tail
        out[i] = max(tot, 0.0)
    return out, norms
