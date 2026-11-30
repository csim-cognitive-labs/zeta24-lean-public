#!/usr/bin/env python3
"""
X30 — same OFF-quartet contact logic experiment.

Repository-only reproducible control.  The points beta=.4/.6 at the first
nontrivial ordinate are SYNTHETIC OFF CONTROLS, not zeta zeros.

The experiment keeps the same quartet and varies only the E44 stage m.
It tests which contact quantities carry height and which carry radial position.
"""
import json
import mpmath as mp
from pathlib import Path

mp.mp.dps = 100
GAMMA = mp.mpf("14.134725141734693790457251983562470270784257115699")
BETAS = [mp.mpf("0.4"), mp.mpf("0.5"), mp.mpf("0.6")]

def xi(s):
    return mp.mpf("0.5") * s * (s - 1) * mp.power(mp.pi, -s/2) * mp.gamma(s/2) * mp.zeta(s)

def contacts(beta, gamma, m):
    q = gamma / (m * mp.pi)
    delta = 1 / q
    theta = mp.atan(gamma / beta)
    logL = theta / (mp.pi * q)
    L = mp.e ** logL
    R = L * mp.e ** delta
    return q, delta, theta, L, R

def s(x, n=60):
    return mp.nstr(x, n)

base = {str(b): contacts(b, GAMMA, 1) for b in BETAS}
rows = []
for m in range(1, 11):
    c04 = contacts(BETAS[0], GAMMA, m)
    c05 = contacts(BETAS[1], GAMMA, m)
    c06 = contacts(BETAS[2], GAMMA, m)
    q, delta = c05[0], c05[1]
    th04, th05, th06 = c04[2], c05[2], c06[2]

    u04 = GAMMA / mp.tan(th04)
    u05 = GAMMA / mp.tan(th05)
    u06 = GAMMA / mp.tan(th06)

    center = (u04 + u06) / 2
    x = (u06 - u04) / 2
    y = x*x

    theta_center = mp.atan(GAMMA / center)
    L_center = mp.e ** (theta_center / (mp.pi*q))
    R_center = L_center * mp.e ** delta

    rows.append({
        "m": m,
        "q": s(q),
        "delta": s(delta),
        "L_0_4": s(c04[3]), "R_0_4": s(c04[4]),
        "L_0_5": s(c05[3]), "R_0_5": s(c05[4]),
        "L_0_6": s(c06[3]), "R_0_6": s(c06[4]),
        "theta_0_4": s(th04), "theta_0_5": s(th05), "theta_0_6": s(th06),
        "decoded_center": s(center),
        "decoded_x": s(x),
        "decoded_y": s(y),
        "quartet_radial_second_moment": s(4*y),
        "center_L_reconstruction_error": s(L_center-c05[3], 20),
        "center_R_reconstruction_error": s(R_center-c05[4], 20),
        "raw_geometric_mean_L_error": s(mp.sqrt(c04[3]*c06[3])-c05[3], 20),
        "raw_geometric_mean_R_error": s(mp.sqrt(c04[4]*c06[4])-c05[4], 20),
        "L_stage_power_error": s(max(abs(c04[3]-base["0.4"][3]**m),
                                     abs(c05[3]-base["0.5"][3]**m),
                                     abs(c06[3]-base["0.6"][3]**m)), 20),
        "R_stage_power_error": s(max(abs(c04[4]-base["0.4"][4]**m),
                                     abs(c05[4]-base["0.5"][4]**m),
                                     abs(c06[4]-base["0.6"][4]**m)), 20),
    })

analytic = {}
for beta in BETAS:
    z = mp.zeta(mp.mpc(beta, GAMMA))
    X = xi(mp.mpc(beta, GAMMA))
    x = beta - mp.mpf("0.5")
    analytic[str(beta)] = {
        "abs_zeta": s(abs(z)),
        "A": s(mp.re(X)),
        "G": None if x == 0 else s(mp.im(X)/x),
    }

out = {
    "experiment": "X30_SAME_OFF_QUARTET_CONTACT_LOGIC",
    "object_status": "SYNTHETIC_OFF_QUARTET_CONTROL_NOT_ZETA_ZEROS",
    "gamma": s(GAMMA, 70),
    "betas": ["0.4", "0.5", "0.6"],
    "exact_relations": {
        "q_m": "gamma/(m*pi)",
        "delta_m": "m*pi/gamma",
        "theta": "pi*q_m*log(L_m)",
        "beta": "gamma*cot(theta)",
        "mirror_center": "gamma*(cot(theta_0.4)+cot(theta_0.6))/2 = 1/2",
        "mirror_offset": "gamma*(cot(theta_0.6)-cot(theta_0.4))/2 = 0.1",
        "mirror_y": "offset^2 = 0.01",
        "stage_branch0": "L_m=L_1^m, R_m=R_1^m"
    },
    "rows": rows,
    "analytic_control": analytic,
    "status": {
        "contact_width_encodes_height": "EXACT_ALGEBRA",
        "contact_phase_encodes_radial_coordinate": "EXACT_ALGEBRA",
        "stage_invariant_radial_trace": "EXACT_ALGEBRA",
        "raw_contact_averaging": "NOT_CANONICAL",
        "contact_geometry_implies_zerohood": "NOT_ESTABLISHED",
        "rh_proved": False
    }
}
path = Path("CONTACT_MIRROR_QUARTET_RESULTS.json")
path.write_text(json.dumps(out, indent=2), encoding="utf-8")
print(json.dumps(out, indent=2))
