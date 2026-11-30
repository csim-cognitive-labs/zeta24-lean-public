"""E6c — le bord horizontal decroit-il en T ? et a quel prix en nombre de zeros captures ?"""
import json, math
import mpmath as mp
mp.mp.dps = 15
def nld(s): return -mp.zeta(s, derivative=1)/mp.zeta(s)
SL, SR = mp.mpf("0.2"), mp.mpf("1.5")
x = mp.mpf(1000)
rows=[]
for T in (20, 50, 100, 200, 400):
    T = mp.mpf(T)+mp.mpf("0.37")           # hauteur generique, loin d'un zero
    f = lambda s: nld(s)*x**s/(s*(s+1))
    horiz = abs(mp.quad(lambda u: f(mp.mpc(u, T)), [SL, SR]))/(2*mp.pi)
    nzeros = float(T/(2*mp.pi)*mp.log(T/(2*mp.pi)) - T/(2*mp.pi))  # Riemann-von Mangoldt
    rows.append({"T": float(T), "abs_horizontal_edge": float(horiz),
                 "x_half": float(x**mp.mpf("0.5")),
                 "N_zeros_below_T": nzeros})
    print(rows[-1], flush=True)
a,b = rows[0], rows[-1]
exp_T = (math.log(b["abs_horizontal_edge"])-math.log(a["abs_horizontal_edge"]))/(math.log(b["T"])-math.log(a["T"]))
print("exposant empirique en T du bord horizontal :", round(exp_T,4))
json.dump({"rows":rows,"empirical_T_exponent":exp_T,"x":float(x),
           "sigma_L":float(SL),"sigma_R":float(SR)},
          open("e6c_height_scaling.out.json","w"), indent=2)
