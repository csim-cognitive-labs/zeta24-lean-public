#!/usr/bin/env python3
"""E191 : generateur du certificat Euler-Maclaurin N = 10, T = 15 (Lean : Terminal/EulerMaclaurinTenCertificate.lean).

Usage : python3 e191_em10_certificate_generator.py [--check]   (ecrit le fichier Lean sauf avec --check)

Toutes les constantes sont des rationnels decimaux calcules ici (mpmath pour les valeurs reelles, Fractions pour les
verifications exactes) puis RE-VERIFIEES par Lean (norm_num / linarith) : rien n'est admis.
"""
import sys, os
from fractions import Fraction as F
import mpmath as mp

mp.mp.dps = 80
HERE = os.path.dirname(os.path.abspath(__file__))
STATIC = os.path.join(HERE, "e191_em10_static_lemmas.lean.in")
OUT = os.path.join(HERE, "..", "RHV6Fresh", "Terminal", "EulerMaclaurinTenCertificate.lean")

PI_LO = F("3.14159265358979323846")
PI_HI = F("3.14159265358979323847")
EPS0 = F(2, 10**7)          # erreur sur chaque E_n (Lean : trig_n)


def lit(x):
    """litteral Lean d'un rationnel decimal"""
    x = F(x)
    d = 0
    while (x * 10**d).denominator != 1:
        d += 1
        assert d < 60, x
    n = x * 10**d
    if d == 0:
        s = str(abs(int(n)))
    else:
        i = abs(int(n))
        t = str(i).rjust(d + 1, "0")
        s = t[:-d] + "." + t[-d:]
    return ("(-%s)" % s) if x < 0 else s


def fl(x, d):
    x = F(x)
    return F((x * 10**d).__floor__(), 10**d)


def ce(x, d):
    x = F(x)
    return F(-((-x * 10**d).__floor__()), 10**d)


def mpf2F(v):
    return F(str(mp.nstr(v, 60, min_fixed=-100, max_fixed=100)))


def trunc0(x, d):
    x = F(x)
    return fl(x, d) if x >= 0 else ce(x, d)


# ---------------------------------------------------------------- logarithmes
L2 = (F("0.6931471803"), F("0.6931471808"))


def abs_log_S(xn, xd, nterms):
    x = F(xn, xd)
    S = sum(x ** (i + 1) / (i + 1) for i in range(nterms))
    B = x ** (nterms + 1) / (1 - x)
    return S, B


# log 3 : S + log 2 - log 3 in [-B, B]  => log3 in [log2 + S - B, log2 + S + B]
S3, B3 = abs_log_S(1, 3, 20)
L3 = (fl(L2[0] + S3 - B3, 12), ce(L2[1] + S3 + B3, 12))
# log 5 : x = 1/5 : S + log(4/5) ; log(4/5) = 2 log2 - log5 => log5 in [2log2 + S - B, 2log2 + S + B]
S5, B5 = abs_log_S(1, 5, 13)
L5 = (fl(2 * L2[0] + S5 - B5, 12), ce(2 * L2[1] + S5 + B5, 12))
# log 7 : x = 1/8 : S + log(7/8); log(7/8) = log7 - 3log2 => log7 in [3log2 - S - B, 3log2 - S + B]
S7, B7 = abs_log_S(1, 8, 10)
L7 = (fl(3 * L2[0] - S7 - B7, 12), ce(3 * L2[1] - S7 + B7, 12))

LOGS = {
    2: L2,
    3: L3,
    4: (2 * L2[0], 2 * L2[1]),
    5: L5,
    6: (L2[0] + L3[0], L2[1] + L3[1]),
    7: L7,
    8: (3 * L2[0], 3 * L2[1]),
    9: (2 * L3[0], 2 * L3[1]),
    10: (L2[0] + L5[0], L2[1] + L5[1]),
}
LOGS = {n: (fl(a, 12), ce(b, 12)) for n, (a, b) in LOGS.items()}
for n in (2, 3, 5, 7):
    assert LOGS[n][0] < mpf2F(mp.log(n)) < LOGS[n][1]

# ---------------------------------------------------------------- trig
def tC1(u):
    return 1 - u**2 / 2 + u**4 / 24 - u**6 / 720 + u**8 / 40320 - u**10 / 3628800


def tS1(u):
    return u - u**3 / 6 + u**5 / 120 - u**7 / 5040 + u**9 / 362880 - u**11 / 39916800


TRIG = {}
for n in range(2, 11):
    lo, hi = LOGS[n]
    mid = (lo + hi) / 2
    k = int(mp.nint(15 * mp.log(n) / (2 * mp.pi)))
    ymid = 2 * k * mpf2F(mp.pi) - 15 * mid
    y0 = F(round(ymid * 10**7), 10**7)
    assert abs(y0) <= 4
    need_hi = 2 * k * PI_HI - 15 * lo - y0
    need_lo = y0 - (2 * k * PI_LO - 15 * hi)
    eta = ce(max(need_hi, need_lo), 11)
    u = y0 / 4
    c1, s1 = tC1(u), tS1(u)
    c4 = c1**4 - 6 * c1**2 * s1**2 + s1**4
    s4 = 4 * c1**3 * s1 - 4 * c1 * s1**3
    w1 = F(round(c4 * 10**13), 10**13)
    w2 = F(round(s4 * 10**13), 10**13)
    assert abs(c4 - w1) <= F(1, 10**12) and abs(s4 - w2) <= F(1, 10**12)
    assert eta + F(1, 10**7) + F(2, 10**12) <= EPS0
    # controle numerique independant
    ref = mp.exp(-1j * 15 * mp.log(n))
    assert abs(ref - mp.mpc(float(w1), float(w2))) < 5e-7, (n, ref, w1, w2)
    TRIG[n] = dict(k=k, y0=y0, eta=eta, w1=w1, w2=w2, lo=lo, hi=hi)

# ---------------------------------------------------------------- puissances n^(-p/32)
PW = {}
for n in range(2, 11):
    for p in range(16, 33):
        v = mpf2F(mp.mpf(n) ** (-mp.mpf(p) / 32))
        Lw = fl(v, 8)
        Uw = ce(v, 8)
        assert Lw**32 * n**p <= 1 <= Uw**32 * n**p, (n, p)
        PW[(n, p)] = (Lw, Uw)


# ---------------------------------------------------------------- sous-intervalles
def EM_val(sigma, t=15):
    s = mp.mpc(sigma, t)
    tot = mp.mpf(0)
    for n in range(1, 10):
        tot += mp.mpf(n) ** (-s)
    tot += mp.mpf(10) ** (-s) / 2
    tot -= mp.mpf(10) ** (1 - s) / (1 - s)
    return tot


NSUB = 16
SUBS = []
worst = None
for j in range(NSUB):
    pa, pb = 16 + j, 17 + j
    a, b = F(pa, 32), F(pb, 32)
    phi = mp.arg(EM_val(mp.mpf((pa + pb)) / 64))
    r1 = trunc0(mpf2F(mp.cos(phi)), 5)
    r2 = trunc0(mpf2F(-mp.sin(phi)), 5)
    assert r1**2 + r2**2 <= 1
    xl = {n: PW[(n, pb)][0] for n in range(2, 11)}
    xu = {n: PW[(n, pa)][1] for n in range(2, 11)}
    cl, m = {}, {}
    for n in range(2, 11):
        w1, w2 = TRIG[n]["w1"], TRIG[n]["w2"]
        cl[n] = r1 * w1 - r2 * w2 - EPS0
        if n < 10:
            m[n] = fl(min(xl[n] * cl[n], xu[n] * cl[n]), 10)
        else:
            m[n] = fl(min(xl[n] / 2 * cl[n], xu[n] / 2 * cl[n]), 10)
    ph = r1 * TRIG[10]["w1"] - r2 * TRIG[10]["w2"]
    qh = r1 * TRIG[10]["w2"] + r2 * TRIG[10]["w1"]
    tl, tu = 1 - b, 1 - a
    gu0 = max(tl * ph, tu * ph) + tu * EPS0 - 15 * (qh - EPS0)
    gu = ce(max(gu0, F(0)), 10)
    Au = 10 * xu[10]
    Tu = ce(Au * gu / 225, 10)
    Kq = (b**2 + 225) * ((b + 1) ** 2 + 225)
    K = ce(mpf2F(mp.sqrt(mp.mpf(Kq.numerator) / Kq.denominator)), 4)
    assert K**2 >= Kq
    Eu = ce(K / 12 * (xu[10] / 100 + xu[10] / 10 / (a + 1)), 10)
    lower = r1 + sum(m.values()) - Tu
    margin = lower - Eu
    # controle numerique : valeur vraie
    true_re = (mp.mpc(float(r1), float(r2)) * EM_val(mp.mpf(pa + pb) / 64)).real
    SUBS.append(dict(j=j, pa=pa, pb=pb, a=a, b=b, r1=r1, r2=r2, xl=xl, xu=xu, m=m, gu=gu, Tu=Tu, K=K, Eu=Eu,
                     margin=margin, tl=tl, tu=tu, ph=ph, qh=qh))
    if worst is None or margin < worst:
        worst = margin
    print("j=%2d margin=%.5f  (|EM(mid)|=%.4f, LHS-bound Eu=%.4f)" % (j, float(margin), float(abs(EM_val(mp.mpf(pa + pb) / 64))), float(Eu)))
    assert margin > 0
print("worst margin", float(worst))
if "--check" in sys.argv:
    sys.exit(0)

# ---------------------------------------------------------------- emission Lean
out = []
w = out.append
w(open(STATIC).read())

# logs
w("""
lemma log2_bd : (0.6931471803:ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ 0.6931471808 :=
  ⟨Real.log_two_gt_d9.le, Real.log_two_lt_d9.le⟩
""")


def log_lemma(name, p, x_str, x_expr, nterms, rel, lo, hi):
    return f"""
lemma {name} : {lit(lo)} ≤ Real.log {p} ∧ Real.log {p} ≤ {lit(hi)} := by
  have h := Real.abs_log_sub_add_sum_range_le (x := ({x_str}:ℝ)) (by rw [abs_of_pos (by norm_num)]; norm_num) {nterms}
  have e : (1:ℝ) - {x_str} = {x_expr} := by norm_num
  rw [e, Real.log_div (by norm_num) (by norm_num), abs_le] at h
  have l2a := Real.log_two_gt_d9
  have l2b := Real.log_two_lt_d9
{rel}
  obtain ⟨h1, h2⟩ := h
  norm_num [Finset.sum_range_succ] at h1 h2
  constructor <;> linarith
"""


w(log_lemma("log3_bd", 3, "1/3", "2/3", 20, "", L3[0], L3[1]))
w("""
lemma log5_aux : Real.log (4/5) = 2 * Real.log 2 - Real.log 5 := by
  rw [Real.log_div (by norm_num) (by norm_num), show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
lemma log7_aux : Real.log (7/8) = Real.log 7 - 3 * Real.log 2 := by
  rw [Real.log_div (by norm_num) (by norm_num), show (8:ℝ) = 2^3 by norm_num, Real.log_pow]; norm_num
""")
w(f"""
lemma log5_bd : {lit(L5[0])} ≤ Real.log 5 ∧ Real.log 5 ≤ {lit(L5[1])} := by
  have h := Real.abs_log_sub_add_sum_range_le (x := ((1:ℝ)/5)) (by rw [abs_of_pos (by norm_num)]; norm_num) 13
  have e : (1:ℝ) - 1/5 = 4/5 := by norm_num
  rw [e, log5_aux, abs_le] at h
  have l2a := Real.log_two_gt_d9
  have l2b := Real.log_two_lt_d9
  obtain ⟨h1, h2⟩ := h
  norm_num [Finset.sum_range_succ] at h1 h2
  constructor <;> linarith

lemma log7_bd : {lit(L7[0])} ≤ Real.log 7 ∧ Real.log 7 ≤ {lit(L7[1])} := by
  have h := Real.abs_log_sub_add_sum_range_le (x := ((1:ℝ)/8)) (by rw [abs_of_pos (by norm_num)]; norm_num) 10
  have e : (1:ℝ) - 1/8 = 7/8 := by norm_num
  rw [e, log7_aux, abs_le] at h
  have l2a := Real.log_two_gt_d9
  have l2b := Real.log_two_lt_d9
  obtain ⟨h1, h2⟩ := h
  norm_num [Finset.sum_range_succ] at h1 h2
  constructor <;> linarith
""")

# log n bounds
LOGEQ = {
    4: "have e : Real.log 4 = 2 * Real.log 2 := by rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num",
    6: "have e : Real.log 6 = Real.log 2 + Real.log 3 := by rw [show (6:ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]",
    8: "have e : Real.log 8 = 3 * Real.log 2 := by rw [show (8:ℝ) = 2^3 by norm_num, Real.log_pow]; norm_num",
    9: "have e : Real.log 9 = 2 * Real.log 3 := by rw [show (9:ℝ) = 3^2 by norm_num, Real.log_pow]; norm_num",
    10: "have e : Real.log 10 = Real.log 2 + Real.log 5 := by rw [show (10:ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]",
}
for n in range(2, 11):
    T = TRIG[n]
    pre = ""
    if n in LOGEQ:
        pre = "  " + LOGEQ[n] + "\n"
    facts = "  have h2 := log2_bd\n  have h3 := log3_bd\n  have h5 := log5_bd\n  have h7 := log7_bd\n"
    w(f"""
lemma trig_{n} : ‖Eθ {n} - (({lit(T['w1'])}:ℝ) + ({lit(T['w2'])}:ℝ) * I)‖ ≤ 2/10^7 := by
{facts}{pre}  have hl : {lit(T['lo'])} ≤ Real.log (({n}:ℕ):ℝ) ∧ Real.log (({n}:ℕ):ℝ) ≤ {lit(T['hi'])} := by
    rw [Nat.cast_ofNat]
    constructor <;> {"linarith [e]" if n in LOGEQ else "linarith"}
  have := exp_neg_log_approx (Real.log (({n}:ℕ):ℝ)) {lit(T['lo'])} {lit(T['hi'])} hl.1 hl.2 {T['k']} {lit(T['y0'])} {lit(T['eta'])} {lit(T['w1'])} {lit(T['w2'])}
    (by norm_num [abs_le]) (by norm_num) (by norm_num) (by norm_num [tC1, tS1, abs_le]) (by norm_num [tC1, tS1, abs_le])
  unfold Eθ
  refine this.trans ?_
  norm_num
""")

# puissances
for n in range(2, 11):
    for p in range(17, 33):
        Lw = PW[(n, p)][0]
        w(f"""lemma xlo_{n}_{p} (σ : ℝ) (h : σ ≤ {p}/32) : {lit(Lw)} ≤ ({n}:ℝ) ^ (-σ) :=
  pw_lo {n} σ ({p}/32) (by norm_num) h {p} rfl _ (by norm_num) (by norm_num)
""")
    for p in range(16, 32):
        Uw = PW[(n, p)][1]
        w(f"""lemma xhi_{n}_{p} (σ : ℝ) (h : {p}/32 ≤ σ) : ({n}:ℝ) ^ (-σ) ≤ {lit(Uw)} :=
  pw_hi {n} σ ({p}/32) (by norm_num) h {p} rfl _ (by norm_num) (by norm_num)
""")

# sous-intervalles
for S in SUBS:
    j, pa, pb = S["j"], S["pa"], S["pb"]
    r1, r2 = S["r1"], S["r2"]
    L = []
    A = L.append
    A(f"lemma sub_{j} (σ : ℝ) (h1 : ({pa}:ℝ)/32 ≤ σ) (h2 : σ ≤ ({pb}:ℝ)/32) (hσ1 : σ < 1) :")
    A("    ‖(σ : ℂ) + (15 : ℝ) * I‖ * ‖(σ : ℂ) + (15 : ℝ) * I + 1‖ / 12 *")
    A("        ((10 : ℝ) ^ (-σ - 2) + (10 : ℝ) ^ (-σ - 1) / (σ + 1)) <")
    A("      ‖eulerMaclaurinMain 10 ((σ : ℂ) + (15 : ℝ) * I)‖ := by")
    A(f"  have hr : ({lit(r1)}:ℝ)^2 + ({lit(r2)}:ℝ)^2 ≤ 1 := by norm_num")
    A(f"  have hrn := norm_ri_le_one ({lit(r1)}:ℝ) ({lit(r2)}:ℝ) hr")
    A(f"  have hre := re_EM σ hσ1 (({lit(r1)}:ℝ) + ({lit(r2)}:ℝ) * I)")
    A(f"  have hle := re_le_norm_of ((({lit(r1)}:ℝ):ℂ) + (({lit(r2)}:ℝ):ℂ) * I) (eulerMaclaurinMain 10 ((σ : ℂ) + (15 : ℝ) * I)) hrn")
    A(f"  rw [hre] at hle")
    for n in range(2, 11):
        T = TRIG[n]
        A(f"  have hb{n} := rot_bounds ({lit(r1)}) ({lit(r2)}) ({lit(T['w1'])}) ({lit(T['w2'])}) (2/10^7) (Eθ {n}) hr (trig_{n})")
        A(f"  have hxl{n} := xlo_{n}_{pb} σ (by exact_mod_cast h2)")
        A(f"  have hxu{n} := xhi_{n}_{pa} σ (by exact_mod_cast h1)")
    A(f"  have hrr : ((({lit(r1)}:ℝ):ℂ) + (({lit(r2)}:ℝ):ℂ) * I).re = {lit(r1)} := by simp")
    A("  rw [hrr] at hle")
    for n in range(2, 10):
        A(f"  have hm{n} := mul_lb (({n}:ℝ)^(-σ)) _ _ _ _ ({lit(S['m'][n])}) (by positivity) hxl{n} hxu{n} hb{n}.1 (by norm_num) (by norm_num)")
    A(f"  have hm10 := mul_lb (((10:ℝ)^(-σ))/2) _ _ ({lit(S['xl'][10])}/2) ({lit(S['xu'][10])}/2) ({lit(S['m'][10])}) (by positivity) (by linarith) (by linarith) hb10.1 (by norm_num) (by norm_num)")
    A(f"  have ht0 : (0:ℝ) ≤ 1 - σ := by linarith")
    A(f"  have hg := g_bound (1 - σ) _ _ (1 - {pb}/32) (1 - {pa}/32) ({lit(r1)} * {lit(TRIG[10]['w1'])} - {lit(r2)} * {lit(TRIG[10]['w2'])}) ({lit(r1)} * {lit(TRIG[10]['w2'])} + {lit(r2)} * {lit(TRIG[10]['w1'])}) (2/10^7) {lit(S['gu'])} (by linarith) (by linarith) ht0 (by norm_num) hb10.2.1 hb10.2.2.1 (by norm_num) (by norm_num)")
    A(f"  have hD : (225:ℝ) ≤ (1 - σ)^2 + 225 := le_add_of_nonneg_left (sq_nonneg _)")
    A(f"  have ht := tail_bound (10 * (10:ℝ)^(-σ)) _ ((1 - σ)^2 + 225) (10 * {lit(S['xu'][10])}) {lit(S['gu'])} 225 (by positivity) (by linarith) hg (by norm_num) hD (by norm_num)")
    A(f"  have hE := lhs_bound σ ({pa}/32) ({pb}/32) {lit(S['K'])} {lit(S['xu'][10])} (by norm_num) h1 h2 (by norm_num) (by norm_num) hxu10")
    A(f"  have hEu : ({lit(S['K'])}:ℝ) / 12 * ({lit(S['xu'][10])} / 100 + {lit(S['xu'][10])} / 10 / ({pa}/32 + 1)) ≤ {lit(S['Eu'])} := by norm_num")
    A(f"  have hTu : (10:ℝ) * {lit(S['xu'][10])} * {lit(S['gu'])} / 225 ≤ {lit(S['Tu'])} := by norm_num")
    A(f"  linarith")
    w("\n".join(L) + "\n")

# theorem final
w("""
end EM10

theorem em10_fifteen_certificate : ∀ σ : ℝ, 1 / 2 ≤ σ → σ < 1 →
    ‖(σ : ℂ) + (15 : ℝ) * I‖ * ‖(σ : ℂ) + (15 : ℝ) * I + 1‖ / 12 *
        ((10 : ℝ) ^ (-σ - 2) + (10 : ℝ) ^ (-σ - 1) / (σ + 1)) <
      ‖eulerMaclaurinMain 10 ((σ : ℂ) + (15 : ℝ) * I)‖ := by
  intro σ h1 h2""")
for j in range(NSUB - 1):
    pb = 17 + j
    w(f"  by_cases c{j} : σ ≤ ({pb}:ℝ)/32\n  · exact EM10.sub_{j} σ (by norm_num; linarith) c{j} h2")
w(f"  exact EM10.sub_{NSUB-1} σ (by have := not_le.mp c{NSUB-2}; linarith) (by norm_num; linarith) h2")
w("""
end RHV6Fresh

#print axioms RHV6Fresh.em10_fifteen_certificate
""")
open(OUT, "w").write("\n".join(out))
print("ecrit", OUT)
