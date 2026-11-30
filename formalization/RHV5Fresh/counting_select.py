"""Sélection de cellule par COMPTAGE des premiers au contact C+ (le plus grand).

Lecture A (comptage cumulé, cellule où le comptage à C+ atteint n) :
    k*(n) = min{k : π(C+_k) ≥ n}   ⟺   C-_k < p_n ≤ C+_k
    place pointée y(n) = π(C+_{k*}) ; z(n) = p(y), y ≥ n.
Lecture B (comptage repris depuis le C+ du membre précédent) :
    q_1 = 2 ; q_{n+1} = premier premier > C+(n) ; k*(n) = cellule contenant q_n ;
    y(n) = π(C+(n)).
Pour chaque lecture : sortie de cellule C+(n) < C-(n+1), place y(n), y(n) ≥ n, y(n+1) > y(n).
"""
import mpmath as mp
from sympy import prime, primepi, nextprime
mp.mp.dps = 25
beta = mp.mpf(1) / 2
N = 200

def tower(n):
    T = mp.im(mp.zetazero(n)); phi = mp.atan(T / beta)
    return T, phi

def cell_containing(T, phi, p, strict_upper=True):
    # k tel que C-_k < p ≤ C+_k  (lecture A : atteinte du comptage à C+)
    x = (T * mp.log(p) - phi) / mp.pi
    k = int(mp.ceil(x)) - 1
    Cm = mp.exp((phi + k * mp.pi) / T); Cp = mp.exp((phi + (k + 1) * mp.pi) / T)
    assert Cm < p <= Cp
    return k, Cm, Cp

def run(label, anchor_rule):
    print(f"\n=== {label} ===")
    print("n    T_n        q_n    k*    C-(n)        C+(n)        y=π(C+)  y≥n  exit(n-1→n)  y>y_prev")
    fails_exit = 0; fails_y = 0; fails_mono = 0
    prev = None; q = 2
    for n in range(1, N + 1):
        T, phi = tower(n)
        if n > 1:
            q = anchor_rule(n, prev)
        k, Cm, Cp = cell_containing(T, phi, q)
        y = int(primepi(int(mp.floor(Cp))))
        ok_y = y >= n
        ok_exit = None if prev is None else (prev[2] < Cm)
        ok_mono = None if prev is None else (y > prev[3])
        if not ok_y: fails_y += 1
        if ok_exit is False: fails_exit += 1
        if ok_mono is False: fails_mono += 1
        if n <= 15 or (ok_exit is False and fails_exit <= 6) or (not ok_y and fails_y <= 6):
            print(f"{n:<4} {float(T):<10.4f} {q:<6} {k:<5} {float(Cm):<12.4f} {float(Cp):<12.4f} {y:<8} {str(ok_y):<5} {str(ok_exit):<12} {ok_mono}")
        prev = (q, Cm, Cp, y)
    print(f"y(n) ≥ n échoue : {fails_y}/{N}")
    print(f"sortie C+(n) < C-(n+1) échoue : {fails_exit}/{N-1}")
    print(f"y strictement croissante échoue : {fails_mono}/{N-1}")

run("Lecture A : cellule où π(C+) atteint n (contient p_n)", lambda n, prev: prime(n))
run("Lecture B : comptage repris après C+ du membre précédent", lambda n, prev: int(nextprime(int(mp.floor(prev[2])))))
