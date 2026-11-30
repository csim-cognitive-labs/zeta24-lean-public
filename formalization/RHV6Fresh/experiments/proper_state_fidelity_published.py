#!/usr/bin/env python3
"""
Fidelity test of the L1 representation (ProperTower: entry incidence + last ray,
tangent law + rotation law) on PUBLISHED zeros (Odlyzko table `zeros1`,
https://www-users.cse.umn.edu/~odlyzko/zeta_tables/zeros1, first 300 ordinates
stored in experiments/data/odlyzko_zeros1_first300.txt) and on the 15 historical
contact pairs of the E071 table (maître mathématique RHV6 §5.g).

Status: VERIFICATION, never DEFINITION.  The historical pairs were located from a
pivot prime (forbidden input); the test only checks that the representation
ACCEPTS them as states (both laws hold) and READS k = k_hist and m = 1.
No producer of the state is tested here, because none is defined (maître §5.f).

Usage: python3 proper_state_fidelity_published.py [path to zeros file]
"""
import math, sys, os

path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(
    os.path.dirname(__file__), "data", "odlyzko_zeros1_first300.txt")
pub = [float(l) for l in open(path) if l.strip()]

# E071 table: (zero index, k_hist, pivot, C-, C+)  — historical contacts, beta = 1/2
E071 = [
    (1, 4, 3, 2.711958785357, 3.386956682246),
    (2, 10, 5, 4.797132274455, 5.570367919385),
    (3, 14, 7, 6.175152195952, 7.001627926974),
    (4, 22, 11, 10.203703046818, 11.313628568043),
    (5, 26, 13, 12.519750118410, 13.772789780756),
    (6, 33, 17, 16.439726768932, 17.872880198571),
    (7, 37, 19, 17.793212164201, 19.213121613095),
    (8, 42, 23, 21.787932306575, 23.426433450072),
    (9, 50, 29, 27.238888230768, 29.081100356062),
    (10, 53, 31, 29.270397379051, 31.177417414409),
    (11, 60, 37, 36.161272714734, 38.370820037842),
    (12, 66, 41, 40.487406789284, 42.804675692522),
    (13, 70, 43, 41.755998180273, 44.025942761549),
    (14, 74, 47, 46.868149741354, 49.352196508088),
    (15, 81, 53, 51.016414041189, 53.538235430116),
]
beta = 0.5
print("source: Odlyzko zeros1 (published), beta = 1/2, phi = atan(T/beta)")
print("zero   T(Odlyzko)        k_hist  k_read          m_read        |tangent law|  |rotation law|  T_inv-T    beta_inv-beta")
worst = dict(tan=0.0, rot=0.0, k=0.0, m=0.0, T=0.0, b=0.0)
for n, kh, p, cm, cp in E071:
    T = pub[n - 1]
    phi = math.atan(T / beta)
    tan_law = abs(math.sin(T * math.log(cm) - phi))
    rot_law = abs(math.sin(T * (math.log(cp) - math.log(cm))))
    k = (T * math.log(cm) - phi) / math.pi
    m = T * (math.log(cp) - math.log(cm)) / math.pi
    m_int = round(m)
    T_inv = m_int * math.pi / math.log(cp / cm)
    b_inv = T / math.tan(T * math.log(cm))
    worst["tan"] = max(worst["tan"], tan_law); worst["rot"] = max(worst["rot"], rot_law)
    worst["k"] = max(worst["k"], abs(k - kh)); worst["m"] = max(worst["m"], abs(m - 1))
    worst["T"] = max(worst["T"], abs(T_inv - T)); worst["b"] = max(worst["b"], abs(b_inv - beta))
    print(f"Z{n:<4d} {T:<17.9f} {kh:<7d} {k:<15.9f} {m:<13.9f} {tan_law:<14.1e} {rot_law:<15.1e} {T_inv-T:<10.1e} {b_inv-beta:.1e}")
print()
print("worst over the 15 published zeros:")
for key, label in (("tan", "|sin(T log C- - phi)|"), ("rot", "|sin(T (log C+ - log C-))|"),
                   ("k", "|k_read - k_hist|"), ("m", "|m_read - 1|"),
                   ("T", "|T_inv - T|"), ("b", "|beta_inv - 1/2|")):
    print(f"  {label:<28s} = {worst[key]:.2e}")
# published ordinates carry 9 decimals: a residual of order 1e-9 on the laws is the rounding of T
ok = worst["k"] < 1e-6 and worst["m"] < 1e-6 and worst["tan"] < 1e-8 and worst["rot"] < 1e-8
print()
print("FIDELITY_15_PUBLISHED =", "PASS (VERIFICATION only)" if ok else "FAIL")
print("Note: k=0 principal branch C+ = exp((phi+pi)/T) < 2 for every zero here:",
      all(math.exp((math.atan(pub[n-1]/beta) + math.pi) / pub[n-1]) < 2 for n, *_ in E071))
