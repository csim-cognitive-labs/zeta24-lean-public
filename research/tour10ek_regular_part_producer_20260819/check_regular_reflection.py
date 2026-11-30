#!/usr/bin/env python3
"""Numerical diagnostics only for the Tour 10EK reflection laws."""
import mpmath as mp

mp.mp.dps = 60

def arch(s): return mp.log(mp.pi) / 2 - mp.digamma(s / 2) / 2
def arch_jet(s): return -mp.polygamma(1, s / 2) / 4
def regular_value(rho):
    return -mp.diff(mp.zeta, rho, 2) / (2 * mp.diff(mp.zeta, rho, 1))
def regular_jet(rho):
    z1, z2, z3 = (mp.diff(mp.zeta, rho, k) for k in (1, 2, 3))
    return -z3 / (3 * z1) + z2**2 / (4 * z1**2)
def neg_log_deriv(s): return -mp.diff(mp.zeta, s) / mp.zeta(s)

for index in (1, 2, 3):
    rho = mp.zetazero(index)
    reflected = 1 - rho
    rv = regular_value(reflected) + regular_value(rho) + arch(rho) + arch(reflected)
    rj = regular_jet(reflected) - regular_jet(rho) - arch_jet(rho) + arch_jet(reflected)
    print(index, "zero-value", mp.nstr(abs(rv), 8), "zero-jet", mp.nstr(abs(rj), 8))

for sigma in (mp.mpf("0.37"), mp.mpf("0.63")):
    s = sigma + mp.im(mp.zetazero(1)) * 1j
    rv = neg_log_deriv(1-s) + neg_log_deriv(s) + arch(s) + arch(1-s)
    rj = mp.diff(neg_log_deriv, 1-s) - mp.diff(neg_log_deriv, s) - arch_jet(s) + arch_jet(1-s)
    print(mp.nstr(sigma, 3), "generic-value", mp.nstr(abs(rv), 8),
          "generic-jet", mp.nstr(abs(rj), 8))
