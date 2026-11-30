"""E392 : le terme d'un zéro seul rencontre-t-il (contribution réelle) aux fins d'écarts premiers ?
Fraction de pas (T·log p − θ)/π modulo 1 ; 0 ou 1 = rencontre exacte. Premier zéro réel (Odlyzko) ;
jumeau déterministe : fréquence choisie pour rencontrer exactement en 3 (contrôle de la mesure)."""
import math
T = 14.134725141734693
primes = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]
def phase(b, t): return math.atan(t / b) + math.atan(t / (b + 1))
th = phase(0.5, T)
print("REEL premier zero, calage", round(th, 4))
for p in primes:
    f = (T * math.log(p) - th) / math.pi
    print("fin d'ecart", p, "fraction de pas", round(f - math.floor(f), 3))
Tt = (th + 2 * math.pi) / math.log(3)
f = (Tt * math.log(3) - phase(0.5, Tt)) / math.pi
print("JUMEAU frequence", round(Tt, 4), "fraction de pas en 3", round(f - math.floor(f), 3))
