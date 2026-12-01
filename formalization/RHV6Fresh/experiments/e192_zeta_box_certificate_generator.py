#!/usr/bin/env python3
"""E192 : generateur du certificat (V2) de zeta sur les bords de B1 = [1/4,2]x[-1,15] et B2 = [3/4,2]x[-1,15].

Usage : python3 e192_zeta_box_certificate_generator.py [--check]

Methode (Lean : Terminal/ZetaBoxGeneric.lean, Terminal/ZetaBoxNumeric.lean) : chaque cote est decoupe en morceaux ; sur un
morceau [a,b], Re(v zeta(s)) > 0 avec v = I^z (quart de tour) est certifie par deux valeurs ponctuelles de la partie
principale d'Euler-Maclaurin aux extremites (interpolation, la derivee s'elimine), la constante de reste et l'erreur fine
d'Euler-Maclaurin. Le facteur (1 - s) est traite analytiquement (I^w (1 - s) dans Re > 0). Les etiquettes entieres z, w
suivent l'argument ; l'integrale de bord vaut (somme des raccords) * (pi/2) i.
Toutes les constantes sont des rationnels decimaux calcules ici en arithmetique exacte (Fraction) puis RE-VERIFIES par
Lean (norm_num / linarith / decide) : rien n'est admis.
"""
import sys, os, math
from fractions import Fraction as F
import mpmath as mp

mp.mp.dps = 50
HERE = os.path.dirname(os.path.abspath(__file__))
OUTDIR = os.path.join(HERE, "..", "RHV6Fresh", "Terminal", "ZetaBox")

PI_LO = F("3.14159265358979323846")
PI_HI = F("3.14159265358979323847")
L2 = (F("0.6931471803"), F("0.6931471808"))
TAYLOR_ERR = F(1, 10**7) + F(2, 10**12)


def lit(x):
    x = F(x)
    d = 0
    while (x * 10**d).denominator != 1:
        d += 1
        assert d < 80, x
    n = x * 10**d
    i = abs(int(n))
    if d == 0:
        s = str(i)
    else:
        t = str(i).rjust(d + 1, "0")
        s = t[:-d] + "." + t[-d:]
    return ("(-%s)" % s) if x < 0 else s


def fl(x, d):
    x = F(x)
    return F((x * 10**d).__floor__(), 10**d)


def ce(x, d):
    x = F(x)
    return F(-((-x * 10**d).__floor__()), 10**d)


def mpF(v):
    return F(str(mp.nstr(v, 45, min_fixed=-100, max_fixed=100)))


# ------------------------------------------------------------------ logarithmes
def primes_upto(n):
    return [p for p in range(2, n + 1) if all(p % q for q in range(2, int(p**0.5) + 1))]


LOG = {1: (F(0), F(0))}
LOGPROOF = {}


def factor(n):
    for p in range(2, n):
        if n % p == 0:
            return p, n // p
    return None


def build_logs(NMAX):
    LOG[2] = L2
    LOGPROOF[2] = ("prime2", None)
    for n in range(3, NMAX + 1):
        f = factor(n)
        if f is None:
            p = n
            x = F(1, p)
            m = 4
            while x ** (m + 1) / (1 - x) > F(1, 10**16):
                m += 1
            S = sum(x ** (i + 1) / (i + 1) for i in range(m))
            B = x ** (m + 1) / (1 - x)
            lo0, hi0 = LOG[p - 1]
            LOG[p] = (fl(lo0 + S - B, 15), ce(hi0 + S + B, 15))
            LOGPROOF[p] = ("prime", m)
        else:
            a, b = f
            LOG[n] = (LOG[a][0] + LOG[b][0], LOG[a][1] + LOG[b][1])
            LOGPROOF[n] = ("comp", (a, b))
    for n in range(2, NMAX + 1):
        assert LOG[n][0] < mpF(mp.log(n)) < LOG[n][1], n


def emit_logs(NMAX):
    out = []
    out.append("""
lemma lg_1 : (0:ℝ) ≤ Real.log ((1:ℕ):ℝ) ∧ Real.log ((1:ℕ):ℝ) ≤ 0 := by simp
lemma lg_2 : (0.6931471803:ℝ) ≤ Real.log ((2:ℕ):ℝ) ∧ Real.log ((2:ℕ):ℝ) ≤ 0.6931471808 := by
  rw [Nat.cast_ofNat]; exact ⟨Real.log_two_gt_d9.le, Real.log_two_lt_d9.le⟩
""")
    for n in range(3, NMAX + 1):
        lo, hi = LOG[n]
        kind, data = LOGPROOF[n]
        if kind == "prime":
            p, m = n, data
            out.append(f"""
lemma lg_{p} : ({lit(lo)}:ℝ) ≤ Real.log (({p}:ℕ):ℝ) ∧ Real.log (({p}:ℕ):ℝ) ≤ {lit(hi)} := by
  have h := Real.abs_log_sub_add_sum_range_le (x := ((1:ℝ)/{p})) (by rw [abs_of_pos (by norm_num)]; norm_num) {m}
  have e : (1:ℝ) - 1/{p} = (({p - 1}:ℕ):ℝ) / (({p}:ℕ):ℝ) := by norm_num
  rw [e, Real.log_div (by norm_num) (by norm_num), abs_le] at h
  have hq := lg_{p - 1}
  obtain ⟨h1, h2⟩ := h
  norm_num [Finset.sum_range_succ] at h1 h2
  constructor <;> linarith [hq.1, hq.2]
""")
        else:
            a, b = data
            out.append(f"""
lemma lg_{n} : ({lit(lo)}:ℝ) ≤ Real.log (({n}:ℕ):ℝ) ∧ Real.log (({n}:ℕ):ℝ) ≤ {lit(hi)} := by
  have ha := lg_{a}
  have hb := lg_{b}
  have e : Real.log (({n}:ℕ):ℝ) = Real.log (({a}:ℕ):ℝ) + Real.log (({b}:ℕ):ℝ) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  rw [e]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
""")
    return "".join(out)


# ------------------------------------------------------------------ trigonometrie
def tC1(u):
    return 1 - u**2 / 2 + u**4 / 24 - u**6 / 720 + u**8 / 40320 - u**10 / 3628800


def tS1(u):
    return u - u**3 / 6 + u**5 / 120 - u**7 / 5040 + u**9 / 362880 - u**11 / 39916800


TRIG = {}


def trig(t, n):
    """e^{-i t log n} ~ w1 + w2 i a eps pres (t Fraction)."""
    key = (t, n)
    if key in TRIG:
        return TRIG[key]
    if n == 1:
        TRIG[key] = dict(w1=F(1), w2=F(0), eps=F(0), one=True)
        return TRIG[key]
    lo, hi = LOG[n]
    Q1, Q2 = (t * lo, t * hi) if t >= 0 else (t * hi, t * lo)
    mid = (Q1 + Q2) / 2
    k = int(mp.nint(mp.mpf(mid.numerator) / mid.denominator / (2 * mp.pi)))
    P1, P2 = (2 * k * PI_LO, 2 * k * PI_HI) if k >= 0 else (2 * k * PI_HI, 2 * k * PI_LO)
    yv = 2 * k * mpF(mp.pi) - mid
    y0 = F(round(yv * 10**7), 10**7)
    assert abs(y0) <= 4
    eta = ce(max(P2 - Q1 - y0, y0 - (P1 - Q2)), 11)
    u = y0 / 4
    c1, s1 = tC1(u), tS1(u)
    c4 = c1**4 - 6 * c1**2 * s1**2 + s1**4
    s4 = 4 * c1**3 * s1 - 4 * c1 * s1**3
    w1 = F(round(c4 * 10**13), 10**13)
    w2 = F(round(s4 * 10**13), 10**13)
    assert abs(c4 - w1) <= F(1, 10**12) and abs(s4 - w2) <= F(1, 10**12)
    eps = ce(eta + TAYLOR_ERR, 11)
    ref = mp.exp(-1j * mp.mpf(t.numerator) / t.denominator * mp.log(n))
    assert abs(ref - mp.mpc(float(w1), float(w2))) < float(eps) + 1e-12, (t, n)
    TRIG[key] = dict(w1=w1, w2=w2, eps=eps, k=k, P1=P1, P2=P2, Q1=Q1, Q2=Q2, y0=y0, eta=eta, one=False)
    return TRIG[key]


# ------------------------------------------------------------------ puissances n^{-p/q}
POW = {}


def nthroot_bounds(n, p, q, d=13):
    """L <= n^{-p/q} <= U, rationnels a d decimales, verifies exactement."""
    key = (n, p, q)
    if key in POW:
        return POW[key]
    if n == 1:
        POW[key] = (F(1), F(1))
        return POW[key]
    v = mp.mpf(n) ** (-mp.mpf(p) / q)
    L = fl(mpF(v), d)
    U = ce(mpF(v), d)
    while not (L**q * n**p <= 1):
        L -= F(1, 10**d)
    while not (U**q * n**p >= 1):
        U += F(1, 10**d)
    POW[key] = (L, U)
    return POW[key]


# ------------------------------------------------------------------ valeurs certifiees
class Sigma:
    """partie reelle exacte p/q et son litteral Lean"""

    def __init__(self, p, q, litstr):
        self.p, self.q, self.lit = p, q, litstr
        self.val = F(p, q)


def term_bounds(n, sig, t, r1, r2):
    """borne inferieure l de Re((r1 + r2 i) n^{-s}) et donnees"""
    a_lo, a_hi = nthroot_bounds(n, sig.p, sig.q)
    T = trig(t, n)
    cr = r1 * T["w1"] - r2 * T["w2"] - T["eps"]
    l = fl(min(a_lo * cr, a_hi * cr), 14)
    return l, a_lo, a_hi, T


def tail_bounds(N, sig, t, r1, r2):
    a_lo, a_hi = nthroot_bounds(N, sig.p, sig.q)
    T = trig(t, N)
    s = sig.val
    D = (1 - s) ** 2 + t**2
    A = N * (1 - s) / D + F(1, 2)
    Bt = N * t / D
    G0 = (r1 * T["w1"] - r2 * T["w2"]) * A - (r1 * T["w2"] + r2 * T["w1"]) * Bt + T["eps"] * (abs(A) + abs(Bt))
    Gu = ce(G0, 14)
    U = ce(max(a_lo * Gu, a_hi * Gu), 14)
    return dict(a_lo=a_lo, a_hi=a_hi, T=T, D=D, Gu=Gu, U=U)


BV = {}


def bv_value(N, sig, t, z):
    """minorant certifie de Re(I^z main_N(sig + it))"""
    key = (N, sig.lit, t, z % 4)
    if key in BV:
        return BV[key]
    r1, r2 = ROT[z % 4]
    terms = [term_bounds(n, sig, t, r1, r2) for n in range(1, N + 1)]
    tb = tail_bounds(N, sig, t, r1, r2)
    q = fl(sum(x[0] for x in terms) - tb["U"], 12)
    BV[key] = dict(q=q, terms=terms, tail=tb, r=(r1, r2))
    return BV[key]


ROT = {0: (F(1), F(0)), 1: (F(0), F(1)), 2: (F(-1), F(0)), 3: (F(0), F(-1))}


def rem_const(N, sig, W):
    """majorant certifie de mainRemConst N sig W"""
    bs = []
    for n in range(1, N + 1):
        a_lo, a_hi = nthroot_bounds(n, sig.p, sig.q)
        lh = LOG[n][1]
        bs.append(ce(a_hi * lh**2, 14))
    S = sum(bs)
    a_lo, a_hi = nthroot_bounds(N, sig.p, sig.q)
    lh = LOG[N][1]
    B = ce(S + a_hi * lh**2 / 2 + N * a_hi * ((lh**2 + 1 / W**2 + lh / W) / W), 8)
    return B, bs


def sqrt_up(x, d=6):
    v = ce(mpF(mp.sqrt(mp.mpf(x.numerator) / x.denominator)), d)
    while v * v < x:
        v += F(1, 10**d)
    return v


def sqrt_down(x, d=6):
    if x <= 0:
        return F(0)
    v = fl(mpF(mp.sqrt(mp.mpf(x.numerator) / x.denominator)), d)
    while v * v > x:
        v -= F(1, 10**d)
    return v


# ------------------------------------------------------------------ cotes et morceaux
NLIST = (5, 10, 15, 20, 30, 40, 50)


class Side:
    """kind 'V' : Re s = c fixe, parametre = Im s ; kind 'H' : Im s = c fixe, parametre = Re s.
    Parcours du contour de start vers end (start > end possible)."""

    def __init__(self, name, kind, c, clit, csig, start, end, den, w):
        self.name, self.kind, self.c, self.clit, self.csig = name, kind, c, clit, csig
        self.start, self.end, self.den, self.w = start, end, den, w

    def point(self, u):
        return mp.mpc(float(self.c), float(u)) if self.kind == "V" else mp.mpc(float(u), float(self.c))


def zeta_arg_path(sides, steps=4000):
    """argument continu de zeta le long du contour (flottant)"""
    pts = []
    for sd in sides:
        for i in range(steps + 1):
            u = sd.start + (sd.end - sd.start) * F(i, steps)
            pts.append((sd.name, u, sd.point(u)))
    th = []
    prev = None
    for (nm, u, s) in pts:
        a = float(mp.arg(mp.zeta(s)))
        if prev is not None:
            while a - prev > math.pi:
                a -= 2 * math.pi
            while a - prev < -math.pi:
                a += 2 * math.pi
        th.append((nm, u, a))
        prev = a
    return th


def theta_at(th, nm, u):
    best = None
    for (n2, u2, a) in th:
        if n2 == nm:
            d = abs(u2 - u)
            if best is None or d < best[0]:
                best = (d, a)
    return best[1]


def sigma_of(sd, u):
    """partie reelle comme Sigma (pour les puissances) et parametre t"""
    if sd.kind == "V":
        return sd.csig, u
    j = u * sd.den
    assert j.denominator == 1
    j = int(j)
    return Sigma(j, sd.den, "(((%d:ℤ):ℝ)/%d)" % (j, sd.den)), sd.c


def certify(sd, ua, ub, N, z):
    """certifie Re(I^z zeta) > 0 sur le morceau [ua, ub] (ua < ub, ordre Lean) ; renvoie donnees ou None"""
    L = ub - ua
    lN = LOG[N][1]
    if L * lN > 1:
        return None
    if sd.kind == "V":
        c = sd.c
        m = F(0) if (ua <= 0 <= ub) else min(abs(ua), abs(ub))
        W = sqrt_down((1 - c) ** 2 + m**2)
        if W <= 0:
            return None
        sig = sd.csig
        Y = max(abs(ua), abs(ub))
        S = sqrt_up(c**2 + Y**2)
        S1 = sqrt_up((c + 1) ** 2 + Y**2)
        cmin = c
    else:
        c = sd.c
        m = None
        W = abs(c)
        sig, _ = sigma_of(sd, ua)
        S = sqrt_up(ub**2 + c**2)
        S1 = sqrt_up((ub + 1) ** 2 + c**2)
        cmin = ua
    B, bs = rem_const(N, sig, W)
    A = nthroot_bounds(N, sig.p, sig.q)[1]
    E = S * S1 / 12 * (A / N**2 + A / (N * (cmin + 1)))
    lhs = B * L**2 / 4 + E
    sa, ta = sigma_of(sd, ua)
    sb, tb = sigma_of(sd, ub)
    qa = bv_value(N, sa, ta, z)["q"]
    if qa <= lhs:
        return None
    qb = bv_value(N, sb, tb, z)["q"]
    if qb <= lhs:
        return None
    return dict(ua=ua, ub=ub, N=N, z=z, W=W, m=m, B=B, A=A, S=S, S1=S1, qa=qa, qb=qb, lhs=lhs, sig=sig, bs=bs)


def float_ok(sd, ua, ub, N, z):
    """pre-filtre flottant"""
    L = float(ub - ua)
    if L * math.log(N) > 1:
        return False
    v = mp.mpc(0, 1) ** z
    sa, sb = sd.point(ua), sd.point(ub)
    fa = float((v * mp.zeta(sa)).real)
    fb = float((v * mp.zeta(sb)).real)
    return min(fa, fb) > 0


def plan_side(sd, th):
    """morceaux dans l'ordre du contour, certifies exactement"""
    pieces = []
    u = sd.start
    sgn = 1 if sd.end > sd.start else -1
    step = F(1, sd.den)
    while u != sd.end:
        Lmax = min(F(1), abs(sd.end - u))
        L = Lmax
        found = None
        while found is None:
            Lg = (L * sd.den).__floor__() * step
            if Lg <= 0:
                raise RuntimeError("echec %s en %s" % (sd.name, u))
            u2 = u + sgn * Lg
            ua, ub = min(u, u2), max(u, u2)
            mid = (ua + ub) / 2
            thm = theta_at(th, sd.name, mid)
            zc = round(-thm / (math.pi / 2))
            for N in NLIST:
                if not float_ok(sd, ua, ub, N, zc):
                    continue
                r = certify(sd, ua, ub, N, zc)
                if r:
                    found = r
                    break
            if found is None:
                L = Lg * F(3, 4)
        pieces.append(found)
        u = u + sgn * (found["ub"] - found["ua"])
    return pieces


# ------------------------------------------------------------------ emission Lean
HEADER = """import RHV6Fresh.Terminal.ZetaBoxNumeric
{imports}
/-!
# Certificat (V2), {title}

Fichier GENERE par `experiments/e192_zeta_box_certificate_generator.py` : constantes rationnelles calculees en
arithmetique exacte puis verifiees par Lean (`norm_num`, `linarith`, `decide`). Aucune preuve admise, aucun axiome ajoute.
-/

set_option maxHeartbeats 4000000
set_option linter.style.longLine false

namespace RHV6Fresh
namespace ZB
namespace Cert

open Complex Set
"""
FOOTER = """
end Cert
end ZB
end RHV6Fresh
"""


def ident(x):
    """fragment d'identifiant pour un rationnel"""
    x = F(x)
    s = lit(x).replace("(", "").replace(")", "").replace("-", "m").replace(".", "p")
    return s


def tlit_v(t):
    j = t * 1000
    assert j.denominator == 1
    return "(((%d:ℤ):ℝ)/1000)" % int(j)


def tname(t):
    return ident(t)


USED_POW = set()


def pw_names(n, sig):
    if n == 1:
        return "pw1_lo", "pw1_hi"
    USED_POW.add((n, sig.p, sig.q))
    return "pwl_%d_%d_%d" % (n, sig.p, sig.q), "pwh_%d_%d_%d" % (n, sig.p, sig.q)


def pw_use(n, sig, which):
    lo, hi = pw_names(n, sig)
    if n == 1:
        return "(%s %s)" % (lo if which == "lo" else hi, sig.lit)
    return "(%s %s (by norm_num))" % (lo if which == "lo" else hi, sig.lit)


def emit_pows():
    out = []
    for (n, p, q) in sorted(USED_POW):
        L, U = nthroot_bounds(n, p, q)
        out.append(f"""
lemma pwl_{n}_{p}_{q} (σ : ℝ) (h : σ ≤ ({p}:ℕ) / ({q}:ℕ)) : ({lit(L)}:ℝ) ≤ (({n}:ℕ):ℝ) ^ (-σ) :=
  pwq_lo _ σ {q} {p} (by norm_num) (by norm_num) h _ (by norm_num) (by norm_num)
lemma pwh_{n}_{p}_{q} (σ : ℝ) (h : ({p}:ℕ) / ({q}:ℕ) ≤ σ) : (({n}:ℕ):ℝ) ^ (-σ) ≤ {lit(U)} :=
  pwq_hi _ σ {q} {p} (by norm_num) (by norm_num) h _ (by norm_num) (by norm_num)
""")
    return "".join(out)


USED_TRIG = {}   # (tlit, n) -> (name, t)


def cs_name(tl, t, n):
    if n == 1:
        return "(cs_one %s)" % tl
    key = (tl, n)
    if key not in USED_TRIG:
        USED_TRIG[key] = (("cs_h%s_%d" % (tname(t), n)) if tl in HTL else ("cs_%s_v%s_%d" % (CUR_TAG[0], tname(t), n)), t)
    return USED_TRIG[key][0]


def emit_trig(keys):
    out = []
    for key in keys:
        tl, n = key
        name, t = USED_TRIG[key]
        T = trig(t, n)
        out.append(f"""
lemma {name} : ‖exp (-((({tl} * Real.log (({n}:ℕ):ℝ) : ℝ) : ℂ) * I)) - ((({lit(T['w1'])}:ℝ):ℂ) + (({lit(T['w2'])}:ℝ):ℂ) * I)‖ ≤ {lit(T['eps'])} := by
  have hl := lg_{n}
  refine (ecis_approx ({tl} * Real.log (({n}:ℕ):ℝ)) ({T['k']}) {lit(T['P1'])} {lit(T['P2'])} {lit(T['Q1'])} {lit(T['Q2'])} {lit(T['y0'])} {lit(T['eta'])} {lit(T['w1'])} {lit(T['w2'])} ?_ ?_ (by norm_num) (by norm_num) (by norm_num [abs_le]) (by norm_num [EM10.tC1, EM10.tS1, abs_le]) (by norm_num [EM10.tC1, EM10.tS1, abs_le])).trans (by norm_num)
  · have hp1 := Real.pi_gt_d20
    have hp2 := Real.pi_lt_d20
    push_cast
    constructor <;> nlinarith
  · constructor <;> nlinarith [hl.1, hl.2]
""")
    return "".join(out)


def emit_bv(name, N, sig, sl, tl, t, z):
    """minorant de Re(I^z main_N(s)) en s = sl + tl i ; renvoie (texte, q)"""
    d = bv_value(N, sig, t, z)
    r1, r2 = d["r"]
    R1, R2 = "(%s:ℝ)" % lit(r1), "(%s:ℝ)" % lit(r2)
    V = "(((%s:ℝ):ℂ) + ((%s:ℝ):ℂ) * I)" % (lit(r1), lit(r2))
    S = "((((%s:ℝ)):ℂ) + (((%s:ℝ)):ℂ) * I)" % (sl, tl)
    L = []
    A = L.append
    A(f"lemma {name} : ({lit(d['q'])}:ℝ) ≤ ({V} * eulerMaclaurinMain {N} {S}).re := by")
    A(f"  rw [re_main_split {N} (by norm_num) _ _ (by intro h; have := congrArg Complex.re h; norm_num at this)]")
    A(f"  have c0 : (0:ℝ) ≤ ∑ k ∈ Finset.range 0, (fun n : ℕ => ({V} * ez (Real.log ((n + 1 : ℕ) : ℝ)) {S}).re) k := by simp")
    prev = "c0"
    for i, (l, alo, ahi, T) in enumerate(d["terms"]):
        n = i + 1
        cs = cs_name(tl, t, n)
        A(f"  have c{n} := sum_lb_step {prev} (term_lb {n} (by norm_num) {sl} {tl} {R1} {R2} (by norm_num) {lit(alo)} {lit(ahi)} {pw_use(n, sig, 'lo')} {pw_use(n, sig, 'hi')} {lit(T['w1'])} {lit(T['w2'])} {lit(T['eps'])} {cs} {lit(l)} (by norm_num) (by norm_num))")
        prev = "c%d" % n
    tb = d["tail"]
    T = tb["T"]
    cs = cs_name(tl, t, N)
    A(f"  have ht := tail_ub {N} (by norm_num) {sl} {tl} {R1} {R2} (by norm_num) {lit(tb['a_lo'])} {lit(tb['a_hi'])} {pw_use(N, sig, 'lo')} {pw_use(N, sig, 'hi')} {lit(T['w1'])} {lit(T['w2'])} {lit(T['eps'])} {cs} {lit(tb['D'])} (by norm_num) (by norm_num) {lit(tb['Gu'])} {lit(tb['U'])} (by norm_num [abs_of_nonneg, abs_of_nonpos]) (by norm_num) (by norm_num)")
    total = sum(x[0] for x in d["terms"])
    A(f"  have cN : ({lit(total)}:ℝ) ≤ ∑ n ∈ Finset.range {N}, ({V} * ez (Real.log ((n + 1 : ℕ) : ℝ)) {S}).re :=")
    A(f"    le_trans (by norm_num) {prev}")
    A(f"  linarith [cN, ht]")
    return "\n".join(L) + "\n", d["q"]


def emit_rb(name, N, sig, W):
    B, bs = rem_const(N, sig, W)
    L = []
    A = L.append
    A(f"lemma {name} : mainRemConst {N} {sig.lit} {lit(W)} ≤ {lit(B)} := by")
    A(f"  have c0 : ∑ k ∈ Finset.range 0, (fun n : ℕ => Real.exp (-(Real.log ((n + 1 : ℕ) : ℝ) * {sig.lit})) * Real.log ((n + 1 : ℕ) : ℝ) ^ 2) k ≤ 0 := by simp")
    prev = "c0"
    for i, b in enumerate(bs):
        n = i + 1
        _, ahi = nthroot_bounds(n, sig.p, sig.q)
        lh = LOG[n][1]
        A(f"  have c{n} := sum_ub_step {prev} (remTerm_ub {n} (by norm_num) {sig.lit} {lit(ahi)} {lit(lh)} {pw_use(n, sig, 'hi')} (lg_{n}).2 {lit(b)} (by norm_num))")
        prev = "c%d" % n
    _, ahiN = nthroot_bounds(N, sig.p, sig.q)
    A(f"  exact mainRemConst_le {N} (by norm_num) {sig.lit} {lit(W)} (by norm_num) _ {lit(ahiN)} {lit(LOG[N][1])} {lit(B)} {prev} {pw_use(N, sig, 'hi')} (lg_{N}).2 (by norm_num)")
    return "\n".join(L) + "\n"


def rotlemma(z):
    q, r = divmod(z, 4)
    return "(by rw [I_zpow_eq ({z}) ({q}) {r} (by norm_num), rot{r}])".format(z=z, q=q, r=r)


def emit_side(sd, pieces, tag):
    """emet le fichier d'un cote ; pieces dans l'ordre du contour"""
    P = sorted(pieces, key=lambda p: p["ua"])
    m = len(P) - 1
    den = sd.den
    pts = [P[0]["ua"]] + [p["ub"] for p in P]
    out = []
    bvdone = {}
    pieces_txt = []
    for k, p in enumerate(P):
        N, z = p["N"], p["z"]
        r1, r2 = ROT[z % 4]
        # valeurs aux extremites
        names = []
        for u in (p["ua"], p["ub"]):
            sig, t = sigma_of(sd, u)
            if sd.kind == "V":
                sl, tl = sd.clit, tlit_v(u)
            else:
                sl, tl = sig.lit, sd.clit
            key = (N, u, z % 4)
            if key not in bvdone:
                nm = "bv_%s_%s_%d_%d" % (tag, ident(u), z % 4, N)
                txt, q = emit_bv(nm, N, sig, sl, tl, t, z)
                out.append(txt)
                bvdone[key] = nm
            names.append(bvdone[key])
        rbn = "rb_%s_%d" % (tag, k)
        out.append(emit_rb(rbn, N, p["sig"], p["W"]))
        Z = "I ^ (({z}):ℤ)".format(z=z)
        if sd.kind == "V":
            YA, YB = tlit_v(p["ua"]), tlit_v(p["ub"])
            hm = "(fun y hy => by nlinarith [hy.1, hy.2])"
            hS = "(fun y hy => by nlinarith [hy.1, hy.2, mul_nonneg (sub_nonneg.2 hy.1) (sub_nonneg.2 hy.2)])"
            pc = f"""lemma pc_{tag}_{k} : ∀ y ∈ Set.Icc {YA} {YB}, 0 < ({Z} * riemannZeta (({sd.clit}:ℂ) + (y:ℂ) * I)).re := by
  have hrot : {Z} = (({lit(r1)}:ℝ):ℂ) + (({lit(r2)}:ℝ):ℂ) * I := {rotlemma(z)}
  refine vertical_piece {N} (by norm_num) {sd.clit} {YA} {YB} ({Z}) (norm_I_zpow _).le (by norm_num) (by norm_num) (by norm_num) {lit(LOG[N][1])} (lg_{N}).2 (by norm_num) {lit(p['W'])} {lit(p['m'])} (by norm_num) (by norm_num) {hm} {lit(p['B'])} {rbn} {lit(p['A'])} {lit(p['S'])} {lit(p['S1'])} {pw_use(N, p['sig'], 'hi')} (by norm_num) (by norm_num) {hS} {hS} {lit(p['qa'])} {lit(p['qb'])} (by rw [hrot]; exact {names[0]}) (by rw [hrot]; exact {names[1]}) (by rw [lt_min_iff]; constructor <;> norm_num)
"""
        else:
            XA, XB = sigma_of(sd, p["ua"])[0].lit, sigma_of(sd, p["ub"])[0].lit
            pc = f"""lemma pc_{tag}_{k} : ∀ x ∈ Set.Icc {XA} {XB}, 0 < ({Z} * riemannZeta ((x:ℂ) + ({sd.clit}:ℂ) * I)).re := by
  have hrot : {Z} = (({lit(r1)}:ℝ):ℂ) + (({lit(r2)}:ℝ):ℂ) * I := {rotlemma(z)}
  refine horizontal_piece {N} (by norm_num) {sd.clit} {XA} {XB} ({Z}) (norm_I_zpow _).le (by norm_num) (by norm_num) (by norm_num) {lit(LOG[N][1])} (lg_{N}).2 (by norm_num) {lit(p['W'])} (by norm_num) (by norm_num) {lit(p['B'])} {rbn} {lit(p['A'])} {lit(p['S'])} {lit(p['S1'])} {pw_use(N, p['sig'], 'hi')} (by norm_num) (by norm_num) (by norm_num) (by norm_num) {lit(p['qa'])} {lit(p['qb'])} (by rw [hrot]; exact {names[0]}) (by rw [hrot]; exact {names[1]}) (by rw [lt_min_iff]; constructor <;> norm_num)
"""
        out.append(pc)
    # listes et cote
    ints = [int(u * den) for u in pts]
    zs = [p["z"] for p in P]
    var = "y" if sd.kind == "V" else "x"
    out.append(f"""
def {var}L_{tag} : List ℤ := [{", ".join(str(i) for i in ints)}]
def zL_{tag} : List ℤ := [{", ".join(str(i) for i in zs)}]
noncomputable def {var}F_{tag} (k : ℕ) : ℝ := (({var}L_{tag}.getD k 0 : ℤ) : ℝ) / {den}
def zF_{tag} (k : ℕ) : ℤ := zL_{tag}.getD k 0
""")
    lo_lit, hi_lit = SIDE_ENDS[tag]
    w = sd.w
    z0, z1 = zs[0], zs[-1]
    mono = f"(list_mono {var}L_{tag} {den} (by norm_num) {m + 1} (by decide))"
    zst = "(by decide)"
    pcs = ", ".join("pc_%s_%d" % (tag, k) for k in range(m + 1))
    if sd.kind == "V":
        u1 = {"right": "(fun t _ => u1_right t)", "left": "(fun t _ => u1_left _ t (by norm_num))"}[SIDE_ROLE[tag]]
        out.append(f"""
theorem side_{tag} : I * ∫ t in ({lo_lit}:ℝ)..({hi_lit}:ℝ), logDeriv zetaFactor (({sd.clit}:ℂ) + (t:ℂ) * I) =
    log (I ^ (({w}):ℤ) * I ^ (({z1}):ℤ) * zetaFactor (({sd.clit}:ℂ) + ((({hi_lit}:ℝ)):ℂ) * I)) -
      log (I ^ (({w}):ℤ) * I ^ (({z0}):ℤ) * zetaFactor (({sd.clit}:ℂ) + ((({lo_lit}:ℝ)):ℂ) * I)) -
      (((({z1}) - ({z0}) : ℤ)) : ℂ) * ((Real.pi / 2 : ℝ) * I) := by
  have h := vertical_side {sd.clit} (by norm_num) {var}F_{tag} zF_{tag} ({w}) {m} {mono} {zst} {u1}
    (fun k hk => by interval_cases k; exacts [{pcs}])
  have e0 : {var}F_{tag} 0 = {lo_lit} := by norm_num [{var}F_{tag}, {var}L_{tag}]
  have e1 : {var}F_{tag} ({m} + 1) = {hi_lit} := by norm_num [{var}F_{tag}, {var}L_{tag}]
  have f0 : zF_{tag} 0 = {z0} := rfl
  have f1 : zF_{tag} {m} = {z1} := rfl
  rw [e0, e1, f0, f1] at h
  exact h

theorem nz_{tag} : ∀ t ∈ Set.Icc ({lo_lit}:ℝ) ({hi_lit}:ℝ), riemannZeta (({sd.clit}:ℂ) + (t:ℂ) * I) ≠ 0 := by
  have h := cover {var}F_{tag} (fun t => riemannZeta (({sd.clit}:ℂ) + (t:ℂ) * I) ≠ 0) {m} {mono}
    (fun k hk t ht => by interval_cases k; exacts [{", ".join("zeta_ne_of_re_pos (pc_%s_%d t ht)" % (tag, k) for k in range(m + 1))}])
  have e0 : {var}F_{tag} 0 = {lo_lit} := by norm_num [{var}F_{tag}, {var}L_{tag}]
  have e1 : {var}F_{tag} ({m} + 1) = {hi_lit} := by norm_num [{var}F_{tag}, {var}L_{tag}]
  rw [e0, e1] at h
  exact h
""")
    else:
        u1 = {"bottom": "(fun t _ => u1_bottom t)", "top": "(fun t _ => u1_top t)"}[SIDE_ROLE[tag]]
        out.append(f"""
theorem side_{tag} : ∫ t in ({lo_lit}:ℝ)..({hi_lit}:ℝ), logDeriv zetaFactor ((t:ℂ) + ({sd.clit}:ℂ) * I) =
    log (I ^ (({w}):ℤ) * I ^ (({z1}):ℤ) * zetaFactor (((({hi_lit}:ℝ)):ℂ) + ({sd.clit}:ℂ) * I)) -
      log (I ^ (({w}):ℤ) * I ^ (({z0}):ℤ) * zetaFactor (((({lo_lit}:ℝ)):ℂ) + ({sd.clit}:ℂ) * I)) -
      (((({z1}) - ({z0}) : ℤ)) : ℂ) * ((Real.pi / 2 : ℝ) * I) := by
  have h := horizontal_side {sd.clit} (by norm_num) {var}F_{tag} zF_{tag} ({w}) {m} {mono} {zst} {u1}
    (fun k hk => by interval_cases k; exacts [{pcs}])
  have e0 : {var}F_{tag} 0 = {lo_lit} := by norm_num [{var}F_{tag}, {var}L_{tag}]
  have e1 : {var}F_{tag} ({m} + 1) = {hi_lit} := by norm_num [{var}F_{tag}, {var}L_{tag}]
  have f0 : zF_{tag} 0 = {z0} := rfl
  have f1 : zF_{tag} {m} = {z1} := rfl
  rw [e0, e1, f0, f1] at h
  exact h

theorem nz_{tag} : ∀ t ∈ Set.Icc ({lo_lit}:ℝ) ({hi_lit}:ℝ), riemannZeta ((t:ℂ) + ({sd.clit}:ℂ) * I) ≠ 0 := by
  have h := cover {var}F_{tag} (fun t => riemannZeta ((t:ℂ) + ({sd.clit}:ℂ) * I) ≠ 0) {m} {mono}
    (fun k hk t ht => by interval_cases k; exacts [{", ".join("zeta_ne_of_re_pos (pc_%s_%d t ht)" % (tag, k) for k in range(m + 1))}])
  have e0 : {var}F_{tag} 0 = {lo_lit} := by norm_num [{var}F_{tag}, {var}L_{tag}]
  have e1 : {var}F_{tag} ({m} + 1) = {hi_lit} := by norm_num [{var}F_{tag}, {var}L_{tag}]
  rw [e0, e1] at h
  exact h
""")
    return "".join(out), dict(z0=z0, z1=z1, P=P)


SIDE_ENDS = {}
SIDE_ROLE = {}


def make_sides(s0, s0lit, s0sig, tag):
    return [Side(tag + "bottom", "H", F(-1), "(-1:ℝ)", None, s0, F(2), 32, -1),
            Side("right", "V", F(2), "(2:ℝ)", Sigma(8, 4, "(2:ℝ)"), F(-1), F(15), 1000, -2),
            Side(tag + "top", "H", F(15), "(15:ℝ)", None, F(2), s0, 32, -3),
            Side(tag + "left", "V", s0, s0lit, s0sig, F(15), F(-1), 1000, -4)]


CUR_TAG = [""]


def write_side_file(sd, pieces, tag, title):
    CUR_TAG[0] = tag
    for k in [k for k in USED_TRIG if k[0] not in HTL]:
        del USED_TRIG[k]
    before = set(USED_TRIG.keys())
    body, info = emit_side(sd, pieces, tag)
    new = [k for k in USED_TRIG.keys() if k not in before and k[0] not in HTL]
    txt = HEADER.format(imports="import RHV6Fresh.Terminal.ZetaBox.Base", title=title) + emit_trig(new) + body + FOOTER
    open(os.path.join(OUTDIR, "Side_%s.lean" % tag), "w").write(txt)
    return info


HTL = ("(-1:ℝ)", "(15:ℝ)")


def write_base():
    hk = [k for k in USED_TRIG.keys() if k[0] in HTL]
    txt = HEADER.format(imports="", title="logarithmes et puissances") + emit_logs(NMAX) + emit_pows() + emit_trig(hk) + FOOTER
    open(os.path.join(OUTDIR, "Base.lean"), "w").write(txt)


NMAX = 50

if __name__ == "__main__" and "--test-bottom" in sys.argv:
    os.makedirs(OUTDIR, exist_ok=True)
    build_logs(NMAX)
    sides = make_sides(F(1, 4), "(1/4:ℝ)", Sigma(1, 4, "(1/4:ℝ)"), "b1")
    th = zeta_arg_path(sides, steps=800)
    sd = sides[0]
    SIDE_ENDS["b1bottom"] = ("1/4", "2")
    SIDE_ROLE["b1bottom"] = "bottom"
    P = plan_side(sd, th)
    write_side_file(sd, P, "b1bottom", "côté bas de B1")
    write_base()
    print("ok", len(P))


def emit_box(tag, s0lit, infos, expect):
    """assemblage d'un rectangle ; infos[role] = dict(z0, z1, P)"""
    B, R, T, L = infos["bottom"], infos["right"], infos["top"], infos["left"]
    zB0, zB1 = B["z0"], B["z1"]
    zR0, zR1 = R["z0"], R["z1"]
    zT0, zT1 = T["z0"], T["z1"]
    zL0, zL1 = L["z0"], L["z1"]
    for a, b in ((zB1, zR0), (zR1, zT1), (zT0, zL1)):
        assert abs(a - b) <= 1, (tag, a, b)
    j = round((zL0 - zB0) / 4)
    zB0s = zB0 + 4 * j
    assert abs(zL0 - zB0s) <= 1
    K = 4 - 4 * j
    assert K == expect, (tag, K)
    nB, nR, nT, nL = len(B["P"]) - 1, len(R["P"]) - 1, len(T["P"]) - 1, len(L["P"]) - 1
    P1 = "(((2:ℝ):ℂ) + ((-1:ℝ):ℂ) * I)"
    P2 = "(((2:ℝ):ℂ) + ((15:ℝ):ℂ) * I)"
    P3 = "((({s}:ℝ):ℂ) + ((15:ℝ):ℂ) * I)".format(s=s0lit)
    P4 = "((({s}:ℝ):ℂ) + ((-1:ℝ):ℂ) * I)".format(s=s0lit)
    Zl = lambda z: "(({z}):ℤ)".format(z=z)
    t = f"""
theorem box_{tag}_integral :
    rectBoundaryIntegral (logDeriv (fun s => (1 - s) * riemannZeta s)) ((({s0lit}:ℝ):ℂ) + ((-1:ℝ):ℂ) * I)
      (((2:ℝ):ℂ) + ((15:ℝ):ℂ) * I) = ((({K}):ℤ):ℂ) * ((Real.pi / 2 : ℝ) * I) := by
  have hF : (fun s => (1 - s) * riemannZeta s) = zetaFactor := rfl
  rw [hF]
  unfold rectBoundaryIntegral
  have r1 : ((({s0lit}:ℝ):ℂ) + ((-1:ℝ):ℂ) * I).re = ({s0lit}:ℝ) := by simp
  have r2 : ((({s0lit}:ℝ):ℂ) + ((-1:ℝ):ℂ) * I).im = (-1:ℝ) := by simp
  have r3 : (((2:ℝ):ℂ) + ((15:ℝ):ℂ) * I).re = (2:ℝ) := by simp
  have r4 : (((2:ℝ):ℂ) + ((15:ℝ):ℂ) * I).im = (15:ℝ) := by simp
  rw [r1, r2, r3, r4, side_{tag}bottom, side_{tag}top, side_right, side_{tag}left]
  have J1 := point_junction (-1) (-2) {Zl(zB1)} {Zl(zR0)} {P1} (by decide) (by decide) (u1_bottom 2)
    (pc_{tag}bottom_{nB} 2 ⟨by norm_num, by norm_num⟩) (u1_right (-1)) (pc_right_0 (-1) ⟨by norm_num, by norm_num⟩)
  have J2 := point_junction (-2) (-3) {Zl(zR1)} {Zl(zT1)} {P2} (by decide) (by decide) (u1_right 15)
    (pc_right_{nR} 15 ⟨by norm_num, by norm_num⟩) (u1_top 2) (pc_{tag}top_{nT} 2 ⟨by norm_num, by norm_num⟩)
  have J3 := point_junction (-3) (-4) {Zl(zT0)} {Zl(zL1)} {P3} (by decide) (by decide) (u1_top _)
    (pc_{tag}top_0 _ ⟨by norm_num, by norm_num⟩) (u1_left _ 15 (by norm_num)) (pc_{tag}left_{nL} 15 ⟨by norm_num, by norm_num⟩)
  have hz4 : I ^ {Zl(zB0s)} = I ^ {Zl(zB0)} := I_zpow_congr _ _ ({j}) (by norm_num)
  have J4 := point_junction (-4) (-5) {Zl(zL0)} {Zl(zB0s)} {P4} (by decide) (by decide) (u1_left _ (-1) (by norm_num))
    (pc_{tag}left_0 (-1) ⟨by norm_num, by norm_num⟩) (u1_bottom' _)
    (by rw [hz4]; exact pc_{tag}bottom_0 _ ⟨by norm_num, by norm_num⟩)
  have e4 : I ^ (-5:ℤ) * I ^ {Zl(zB0s)} = I ^ (-1:ℤ) * I ^ {Zl(zB0)} := by
    rw [hz4, I_zpow_congr (-5) (-1) (-1) (by norm_num)]
  rw [e4] at J4
  push_cast at J1 J2 J3 J4 ⊢
  linear_combination J1 + J2 + J3 + J4

theorem box_{tag}_nonvanishing :
    ∀ s ∈ rectBoundary ((({s0lit}:ℝ):ℂ) + ((-1:ℝ):ℂ) * I) (((2:ℝ):ℂ) + ((15:ℝ):ℂ) * I), riemannZeta s ≠ 0 := by
  intro s hs
  have r1 : ((({s0lit}:ℝ):ℂ) + ((-1:ℝ):ℂ) * I).re = ({s0lit}:ℝ) := by simp
  have r2 : ((({s0lit}:ℝ):ℂ) + ((-1:ℝ):ℂ) * I).im = (-1:ℝ) := by simp
  have r3 : (((2:ℝ):ℂ) + ((15:ℝ):ℂ) * I).re = (2:ℝ) := by simp
  have r4 : (((2:ℝ):ℂ) + ((15:ℝ):ℂ) * I).im = (15:ℝ) := by simp
  unfold rectBoundary at hs
  rw [r1, r2, r3, r4] at hs
  rcases hs with ⟨h | h, hre⟩ | ⟨h | h, him⟩
  · have e : s = ((s.re:ℝ):ℂ) + ((-1:ℝ):ℂ) * I := by apply Complex.ext <;> simp [h]
    rw [e]; exact nz_{tag}bottom s.re hre
  · have e : s = ((s.re:ℝ):ℂ) + ((15:ℝ):ℂ) * I := by apply Complex.ext <;> simp [h]
    rw [e]; exact nz_{tag}top s.re hre
  · have e : s = ((({s0lit}:ℝ)):ℂ) + ((s.im:ℝ):ℂ) * I := by apply Complex.ext <;> simp [h]
    rw [e]; exact nz_{tag}left s.im him
  · have e : s = ((2:ℝ):ℂ) + ((s.im:ℝ):ℂ) * I := by apply Complex.ext <;> simp [h]
    rw [e]; exact nz_right s.im him
"""
    return t


def main():
    os.makedirs(OUTDIR, exist_ok=True)
    build_logs(NMAX)
    boxes = [("b1", F(1, 4), "1/4", Sigma(1, 4, "(1/4:ℝ)"), 4),
             ("b2", F(3, 4), "1 - 1/4", Sigma(3, 4, "(1 - 1/4:ℝ)"), 0)]
    allinfo = {}
    right_done = None
    finals = []
    for tag, s0, s0lit, s0sig, expect in boxes:
        sides = make_sides(s0, "(%s:ℝ)" % s0lit, s0sig, tag)
        th = zeta_arg_path(sides, steps=800)
        info = {}
        for sd, role in zip(sides, ("bottom", "right", "top", "left")):
            t = sd.name
            SIDE_ROLE[t] = role
            if role in ("bottom", "top"):
                SIDE_ENDS[t] = (s0lit, "2")
            else:
                SIDE_ENDS[t] = ("-1", "15")
            if role == "right" and right_done is not None:
                info[role] = right_done
                continue
            P = plan_side(sd, th)
            print(tag, role, len(P), "N max", max(p["N"] for p in P), flush=True)
            inf = write_side_file(sd, P, t, "côté %s (%s)" % (t, tag))
            info[role] = inf
            if role == "right":
                right_done = inf
        finals.append(emit_box(tag, s0lit, info, expect))
    write_base()
    imports = "\n".join("import RHV6Fresh.Terminal.ZetaBox.Side_%s" % t for t in
                        ("b1bottom", "right", "b1top", "b1left", "b2bottom", "b2top", "b2left"))
    txt = HEADER.format(imports=imports, title="assemblage des deux rectangles") + "".join(finals) + """
/-- **Certificat (V2)** : non-annulation de `ζ` sur les bords de `B₁ = [1/4, 2] × [−1, 15]` et `B₂ = [3/4, 2] × [−1, 15]`,
enroulement un de `(1 − s)ζ(s)` autour de `B₁`, zéro autour de `B₂`. -/
theorem zeta_box_certificate :
    (∀ s ∈ rectBoundary (((1 / 4 : ℝ) : ℂ) + ((-1 : ℝ) : ℂ) * I) (((2 : ℝ) : ℂ) + ((15 : ℝ) : ℂ) * I),
        riemannZeta s ≠ 0) ∧
    (∀ s ∈ rectBoundary (((1 - 1 / 4 : ℝ) : ℂ) + ((-1 : ℝ) : ℂ) * I) (((2 : ℝ) : ℂ) + ((15 : ℝ) : ℂ) * I),
        riemannZeta s ≠ 0) ∧
    (2 * (Real.pi : ℂ) * I)⁻¹ * rectBoundaryIntegral (logDeriv (fun s => (1 - s) * riemannZeta s))
        (((1 / 4 : ℝ) : ℂ) + ((-1 : ℝ) : ℂ) * I) (((2 : ℝ) : ℂ) + ((15 : ℝ) : ℂ) * I) = 1 ∧
    rectBoundaryIntegral (logDeriv (fun s => (1 - s) * riemannZeta s))
        (((1 - 1 / 4 : ℝ) : ℂ) + ((-1 : ℝ) : ℂ) * I) (((2 : ℝ) : ℂ) + ((15 : ℝ) : ℂ) * I) = 0 := by
  refine ⟨box_b1_nonvanishing, box_b2_nonvanishing, ?_, ?_⟩
  · rw [box_b1_integral]
    have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
    push_cast
    ring
  · rw [box_b2_integral]; simp
""" + FOOTER + "\n#print axioms RHV6Fresh.ZB.Cert.zeta_box_certificate\n"
    open(os.path.join(OUTDIR, "Final.lean"), "w").write(txt)
    print("ecrit", OUTDIR)


if __name__ == "__main__" and "--test-bottom" not in sys.argv:
    main()
