"""Reproduce the historical E44/E45/E60 contacts with the Lean formulas
(rTowerIncidence z k = exp((arctan(T/beta) + k*pi)/T), countingAddress = ceil(x)-1)."""
import json, sys
import mpmath as mp
mp.mp.dps = 80
REPO = '/opt/NeuroSymbolicModel'
e44 = json.load(open(f'{REPO}/research/e44_full_quartet_15_heights_20260825/RESULTS.json'))
sys.path.insert(0, f'{REPO}/research/e60_singleton_center_off_collision_20260902')
import run_experiment as e60  # ROWS = (idx, T, pivot, k)

def lean_incidence(beta, T, k):          # rTowerIncidence (Lean, arctan)
    return mp.exp((mp.atan(T / beta) + k * mp.pi) / T)
def lean_countingAddress(beta, T, q):    # countingAddress (Lean)
    return int(mp.ceil((T * mp.log(q) - mp.atan(T / beta)) / mp.pi)) - 1
def hist_branch(beta, T, p):             # E45 private_branch_containing_pivot
    return int(mp.floor((T * mp.log(p) - mp.atan2(T, beta)) / mp.pi))
def hist_forward(beta, gamma, stage, branch):   # E44 forward_contacts (atan2, signed gamma)
    phase = mp.atan2(gamma, beta)
    return (mp.exp(stage * (phase + branch * mp.pi) / gamma),
            mp.exp(stage * (phase + (branch + 1) * mp.pi) / gamma))
def primes_in(a, b):
    return [n for n in range(int(mp.floor(a)) + 1, int(mp.floor(b)) + 1) if e60.is_prime(n)]
def pi_count(x):  # nEdgePrimeRank
    return sum(1 for n in range(2, int(mp.floor(x)) + 1) if e60.is_prime(n))
def oriented_reading(beta, T, k):        # orientedReading (Lean)
    delta = (mp.atan(T / (1 - beta)) - mp.atan(T / beta)) / T
    cm, cp = lean_incidence(beta, T, k), lean_incidence(beta, T, k + 1)
    if delta > 0:
        return min(pi_count(cm) + 1, pi_count(cp))
    return pi_count(cp)

max_err_e44 = mp.mpf(0); swap_err = mp.mpf(0)
k_floor_eq_ceil = 0; contains = 0; singleton = 0; origin_prime_free = 0
mirror_trans_err = mp.mpf(0); delta_bound_ok = 0; reading_le = 0; distinct_pivot_reads_differ = 0
for row, (idx, T_s, pivot, k_hist) in zip(e44['rows'], e60.ROWS):
    T = mp.mpf(T_s)
    # (a) E44 stage-1 branch-0 contacts == Lean incidences 0,1 for beta in {1/2, 3/5, 2/5}
    for key, beta in (('upper', mp.mpf(1)/2),):
        A, B = mp.mpf(row['on_critical'][key]['A']), mp.mpf(row['on_critical'][key]['B'])
        max_err_e44 = max(max_err_e44, abs(A - lean_incidence(beta, T, 0)), abs(B - lean_incidence(beta, T, 1)))
    for key, beta in (('rho', mp.mpf(3)/5), ('one_minus_conj_rho', mp.mpf(2)/5)):
        A, B = mp.mpf(row['off_quartet_counterfactual'][key]['A']), mp.mpf(row['off_quartet_counterfactual'][key]['B'])
        max_err_e44 = max(max_err_e44, abs(A - lean_incidence(beta, T, 0)), abs(B - lean_incidence(beta, T, 1)))
    # (b) conjugation swap: forward(beta, -T, 1, -k-1) = (C+, C-) at branch k  (for several k)
    for beta in (mp.mpf(3)/5, mp.mpf(2)/5, mp.mpf(1)/2):
        for k in (0, 5, k_hist):
            a, b = hist_forward(beta, -T, 1, -k - 1)
            swap_err = max(swap_err, abs(a - lean_incidence(beta, T, k + 1)), abs(b - lean_incidence(beta, T, k)))
    # (c) historical branch == Lean canonicalAddress; the cell contains the pivot; singleton
    beta = mp.mpf(1)/2
    kf, kc = hist_branch(beta, T, pivot), lean_countingAddress(beta, T, pivot)
    k_floor_eq_ceil += (kf == kc == k_hist)
    lo, hi = lean_incidence(beta, T, kc), lean_incidence(beta, T, kc + 1)
    contains += (lo < pivot <= hi); singleton += (primes_in(lo, hi) == [pivot])
    # (d) origin branch 0 is prime-free
    origin_prime_free += (primes_in(lean_incidence(beta, T, 0), lean_incidence(beta, T, 1)) == [])
    # (e) mirror = log translation by Delta = (atan(T/(1-b)) - atan(T/b))/T, |Delta| < 1/T^2 ; NOT a swap
    for b0 in (mp.mpf('0.40'), mp.mpf('0.25'), mp.mpf('0.10')):
        delta = (mp.atan(T / (1 - b0)) - mp.atan(T / b0)) / T
        for k in (0, k_hist):
            mirror_trans_err = max(mirror_trans_err,
                abs(mp.log(lean_incidence(1 - b0, T, k)) - mp.log(lean_incidence(b0, T, k)) - delta))
        delta_bound_ok += (abs(delta) < 1 / T**2)
        # (f) oriented reading at common stage: later member (1-b0 > 1/2, Z+ order) reads <= earlier (b0)
        for j in range(k_hist - 1, k_hist + 1):
            reading_le += (oriented_reading(1 - b0, T, j) <= oriented_reading(b0, T, k_hist))
        # (g) with distinct MZ occurrences p_n (member) and p_{n+1} (mirror), canonical cells read distinct primes
        pn = pivot; pn1 = e60.ROWS[idx][2] if idx < 15 else 59
        ka, kb = lean_countingAddress(b0, T, pn), lean_countingAddress(1 - b0, T, pn1)
        ra = pi_count(lean_incidence(b0, T, ka + 1)); rb = pi_count(lean_incidence(1 - b0, T, kb + 1))
        distinct_pivot_reads_differ += (ra != rb)
print('E44_CONTACTS_VS_LEAN_INCIDENCE_MAX_ERR =', mp.nstr(max_err_e44, 5))
print('CONJUGATION_SWAP_MAX_ERR            =', mp.nstr(swap_err, 5))
print('E45_BRANCH_floor==ceil-1==E60_k     =', k_floor_eq_ceil, '/ 15')
print('CANONICAL_CELL_CONTAINS_PIVOT       =', contains, '/ 15   SINGLETON =', singleton, '/ 15')
print('ORIGIN_BRANCH0_PRIME_FREE           =', origin_prime_free, '/ 15')
print('MIRROR_IS_LOG_TRANSLATION_MAX_ERR   =', mp.nstr(mirror_trans_err, 5), ' |Delta|<1/T^2 :', delta_bound_ok, '/ 45')
print('ORIENTED_READING_LATER_LE_EARLIER   =', reading_le, '/ 90')
print('DISTINCT_MZ_OCC_CELLS_READ_DIFFERENT=', distinct_pivot_reads_differ, '/ 45')
