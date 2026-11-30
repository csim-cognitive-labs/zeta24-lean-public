from __future__ import annotations

import json
from pathlib import Path
import mpmath as mp
import numpy as np

OUT = Path(__file__).with_name("RESULTS.json")
mp.mp.dps = 45


def xi(s):
    return mp.mpf("0.5") * s * (s - 1) * mp.power(mp.pi, -s / 2) * mp.gamma(s / 2) * mp.zeta(s)


def A(y, t):
    x = mp.sqrt(y)
    return mp.re(xi(mp.mpf("0.5") + x + 1j * t))


def G(y, t):
    x = mp.sqrt(y)
    if x == 0:
        h = lambda tt: mp.re(xi(mp.mpf("0.5") + 1j * tt))
        return -mp.diff(h, t)
    return mp.im(xi(mp.mpf("0.5") + x + 1j * t)) / x


def h(t):
    return mp.re(xi(mp.mpf("0.5") + 1j * t))


def winding(points):
    zz = np.asarray([complex(a, g) for a, g in points] + [complex(*points[0])])
    angles = np.unwrap(np.angle(zz))
    return float((angles[-1] - angles[0]) / (2 * np.pi)), float(np.min(np.abs(zz[:-1])))


def degree_box(y0, y1, t0, t1, n=50):
    pts = []
    for y in np.linspace(y0, y1, n, endpoint=False): pts.append((float(A(y, t0)), float(G(y, t0))))
    for t in np.linspace(t0, t1, n, endpoint=False): pts.append((float(A(y1, t)), float(G(y1, t))))
    for y in np.linspace(y1, y0, n, endpoint=False): pts.append((float(A(y, t1)), float(G(y, t1))))
    for t in np.linspace(t1, t0, n, endpoint=False): pts.append((float(A(y0, t)), float(G(y0, t))))
    return winding(pts)


def main():
    gammas = [mp.im(mp.zetazero(n)) for n in range(1, 31)]

    # E1: transformed Cauchy-Riemann equations.
    cr_max_1 = mp.mpf(0)
    cr_max_2 = mp.mpf(0)
    for t in gammas[:15]:
        for x in map(mp.mpf, ["0.05", "0.15", "0.25", "0.35", "0.45"]):
            y = x*x
            Ay = mp.diff(lambda yy: A(yy, t), y)
            Gt = mp.diff(lambda tt: G(y, tt), t)
            At = mp.diff(lambda tt: A(y, tt), t)
            Gy = mp.diff(lambda yy: G(yy, t), y)
            cr_max_1 = max(cr_max_1, abs(2*Ay-Gt))
            cr_max_2 = max(cr_max_2, abs(At+G(y,t)+2*y*Gy))

    # E2: topological degree in 15 off-centre boxes.
    bounds = [mp.mpf("0.1")] + [(gammas[i]+gammas[i+1])/2 for i in range(14)]
    bounds += [gammas[14] + (gammas[14]-gammas[13])/2]
    boxes = []
    for i in range(15):
        w, mn = degree_box(1e-5, 0.249, float(bounds[i]), float(bounds[i+1]))
        boxes.append({"box":i+1,"t_low":float(bounds[i]),"t_high":float(bounds[i+1]),"winding":w,"min_boundary_norm":mn})

    # E3: sign of the odd quotient G at the first 30 real zero ordinates.
    xgrid = [mp.mpf("0.005") + mp.mpf(i)*mp.mpf("0.01") for i in range(50)]
    grows = []
    for n,t in enumerate(gammas,1):
        vals = [G(x*x,t) for x in xgrid]
        signs = sorted(set(int(mp.sign(v)) for v in vals if v != 0))
        grows.append({"n":n,"gamma":mp.nstr(t,20),"signs":signs,"min_abs_G":mp.nstr(min(abs(v) for v in vals),12)})

    # E4/TDD: central-jet reconstruction of G, train 1..15, holdout 16..30.
    xs = [mp.mpf(i)/20 for i in range(1,10)]
    derivatives = {i:[mp.diff(h,t,2*j+1) for j in range(3)] for i,t in enumerate(gammas)}
    tdd = []
    for N in (0,1,2):
        bad_train = bad_hold = 0
        max_train = max_hold = 0.0
        for i,t in enumerate(gammas):
            for x in xs:
                y=x*x
                gj = mp.fsum([(-1)**(j+1)*derivatives[i][j]*y**j/mp.factorial(2*j+1) for j in range(N+1)])
                ge = G(y,t)
                bad = int(mp.sign(ge) != mp.sign(gj))
                rel = float(abs(gj-ge)/(abs(ge)+mp.mpf("1e-40")))
                if i < 15:
                    bad_train += bad; max_train=max(max_train,rel)
                else:
                    bad_hold += bad; max_hold=max(max_hold,rel)
        tdd.append({"N":N,"train_sign_errors":bad_train,"holdout_sign_errors":bad_hold,"train_max_relative_error":max_train,"holdout_max_relative_error":max_hold})

    result = {
      "experiment":"XI_E44_CONSTRAINT_ROUND_20260826",
      "basis":{"no_web":True,"centered_coordinate":"x=beta-1/2, y=x^2","F":"xi(1/2+x+i*t)=A(y,t)+i*x*G(y,t)"},
      "paper_deductions":{
        "reflection_parity":"F(-x,t)=conj(F(x,t))",
        "cauchy_riemann_pde":["2*A_y=G_t","A_t=-(G+2*y*G_y)"],
        "offline_zero":"x!=0 and A=0 and G=0",
        "common_zero_jacobian":"2*A_y^2+2*y*G_y^2 = |xi'|^2/(2*y) at an OFF common zero",
        "degree_route":"zero boundary degree plus positive local degrees excludes OFF common zeros"
      },
      "E1_CR":{"points":75,"max_residual_1":mp.nstr(cr_max_1,12),"max_residual_2":mp.nstr(cr_max_2,12)},
      "E2_degree":{"boxes":boxes,"nonzero_winding_boxes":sum(abs(b["winding"])>.25 for b in boxes)},
      "E3_G_sign":{"rows":grows,"all_30_single_sign":all(len(r["signs"])==1 for r in grows)},
      "E4_TDD":{"train":"1..15","holdout":"16..30","x_grid":".05..45 step .05","results":tdd},
      "status":{"exact_A_G_reduction":"PAPER_PROVED","universal_no_common_zero":"OPEN","rh_proved":False}
    }
    OUT.write_text(json.dumps(result,indent=2),encoding="utf-8")
    print(json.dumps(result["status"],indent=2))


if __name__ == "__main__":
    main()
