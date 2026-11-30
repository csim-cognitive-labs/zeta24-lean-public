#!/usr/bin/env python3
"""E118 — la réalisation de M (raccords Occ=p_{j-1}, pmin=p_j) fixe-t-elle la phase de la grille ?
Test : pour chaque hauteur publiée T_j, grilles de même pas π/T, phases φ(β) et φ(1-β) (β synthétique,
formule évaluée, aucun zéro OFF réel). Les deux réalisent-elles LES MÊMES cellules pour les deux raccords ?"""
import math,os
HERE=os.path.dirname(os.path.abspath(__file__))
pub=[float(l) for l in open(os.path.join(HERE,"data","odlyzko_zeros1_first300.txt")) if l.strip()]
def sieve(n):
    s=bytearray([1])*(n+1); s[0]=s[1]=0
    for i in range(2,int(n**.5)+1):
        if s[i]: s[i*i::i]=bytearray(len(s[i*i::i]))
    return [i for i in range(n+1) if s[i]]
PR=sieve(60000)
k=lambda b,T,q: math.ceil((T*math.log(q)-math.atan(T/b))/math.pi)-1
for b in (0.4,0.2,0.05):
    same=sum(1 for j,T in enumerate(pub,1) if k(b,T,PR[j])==k(1-b,T,PR[j]) and k(b,T,PR[j-1])==k(1-b,T,PR[j-1]))
    w=max(abs(math.atan(T/b)-math.atan(T/(1-b))) for T in pub)
    print(f"β={b}/{1-b}: mêmes cellules pour les deux raccords : {same}/300 ; max|Δφ|={w:.3f}")
print("phases distinctes (Δφ≠0), grilles distinctes, M identique réalisée par les deux quand 300/300.")
