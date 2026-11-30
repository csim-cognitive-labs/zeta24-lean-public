#!/usr/bin/env python3
"""TOUR 10Q — audit H4 (prescription de sommation, frontieres) et H5 (consequence hors ligne).

AUTORITE SEMANTIQUE LUE = true
PREFLIGHT P1-P12 = PASS

H4 teste la prescription de sommation : la representation par la constellation n'a de sens
que si les membres sont apparies avec leur conjugue. Le test compare la somme appariee et la
somme non appariee dans l'ordre des hauteurs croissantes.

H5 teste la direction :
    presence d'un membre hors de la ligne critique
    -> existence d'un indice n
    -> violation de la loi globale du cote de la constellation complete.

Le membre hors ligne utilise ici est FABRIQUE. Il sert de controle negatif uniquement.
Il n'est jamais presente comme un zero de zeta et ne valide aucune formule explicite.
Il respecte les quatre symetries : rho, conj(rho), 1 - rho, 1 - conj(rho).
"""

from __future__ import annotations

import hashlib
import json
import time
from pathlib import Path

from mpmath import mp, mpf, mpc, log, sqrt

HERE = Path(__file__).resolve().parent
DPS = 40
mp.dps = DPS

import sys
sys.path.insert(0, str(HERE))
from li_h1_double_representation import load_zeros, lambda_from_derivatives  # noqa: E402

NMAX = 6
NZEROS = 100
NMAX_OFFLINE = 1200


def contribution(rho, n):
    return 1 - (1 - 1 / rho) ** n


def lambda_sequence(members, nmax):
    """lambda_n pour n = 1..nmax, par iteration multiplicative des puissances.

    Chaque membre entre avec son conjugue : c'est la prescription symetrique.
    Aucune moitie n'est selectionnee, aucun membre n'est compte deux fois.
    """
    ws = []
    for rho in members:
        ws.append(1 - 1 / rho)
        ws.append(1 - 1 / rho.conjugate())
    cur = [mpc(1) for _ in ws]
    seq = []
    for _ in range(nmax):
        total = mpf(0)
        for i, w in enumerate(ws):
            cur[i] = cur[i] * w
            total += (1 - cur[i]).real
        seq.append(total)
    return seq


def modulus_one_minus_inv(rho):
    return abs(1 - 1 / rho)


def paired_sum(members, n):
    """Somme appariee : chaque membre entre avec son conjugue, multiplicites incluses."""
    total = mpc(0)
    for rho in members:
        total += contribution(rho, n) + contribution(rho.conjugate(), n)
    return total.real


def unpaired_sum(members, n):
    """Somme non appariee : seulement les membres de partie imaginaire positive."""
    total = mpc(0)
    for rho in members:
        total += contribution(rho, n)
    return total.real


def main():
    t0 = time.time()
    report = {"tour": "10Q", "precision_mpmath_dps": DPS}

    heights = load_zeros(NZEROS)
    online = [mpc(mpf(1) / 2, t) for t in heights]

    print("== H4.a module exact |1 - 1/rho| ==", flush=True)
    rows = []
    for label, rho in [
        ("ligne critique t=14.13", online[0]),
        ("ligne critique t=21.02", online[1]),
        ("hors ligne re=0.60 t=14.13", mpc(mpf("0.6"), online[0].imag)),
        ("hors ligne re=0.40 t=14.13", mpc(mpf("0.4"), online[0].imag)),
    ]:
        m = modulus_one_minus_inv(rho)
        rows.append((label, mp.nstr(m, 25)))
        print(f"  {label:<32} |1 - 1/rho| = {mp.nstr(m, 25)}", flush=True)
    report["H4a_modulus"] = rows

    print("\n== H4.b prescription de sommation : appariee vs non appariee ==", flush=True)
    lamA, _ = lambda_from_derivatives(6)
    h4b = {}
    for n in (1, 2, 3, 4, 5, 6):
        p = paired_sum(online, n)
        u = unpaired_sum(online, n)
        h4b[str(n)] = {"appariee": mp.nstr(p, 15), "non_appariee": mp.nstr(u, 15),
                       "reference_derivees": mp.nstr(lamA[n], 15)}
        print(f"  n={n}  appariee={mp.nstr(p,12):>16}  non_appariee={mp.nstr(u,12):>16}  "
              f"reference={mp.nstr(lamA[n],12):>16}", flush=True)
    report["H4b_summation_prescription"] = h4b

    print("\n== H4.c queue exacte de la constellation (100 membres) ==", flush=True)
    tail = {}
    for n in (1, 2, 3, 4):
        deficit = lamA[n] - paired_sum(online, n)
        T = heights[-1]
        predicted = mpf(n) ** 2 * log(T / (2 * mp.pi)) / (2 * mp.pi * T)
        tail[str(n)] = {"deficit_observe": mp.nstr(deficit, 10),
                        "queue_predite_n2_logT_sur_2piT": mp.nstr(predicted, 10),
                        "rapport": mp.nstr(deficit / predicted, 8)}
        print(f"  n={n}  deficit={mp.nstr(deficit,10)}  queue predite={mp.nstr(predicted,10)}  "
              f"rapport={mp.nstr(deficit/predicted,6)}", flush=True)
    report["H4c_tail"] = tail

    print("\n== H5. controle negatif fabrique : quadruplet complet hors ligne ==", flush=True)
    print("   (membres FABRIQUES, controle uniquement, jamais des zeros de zeta)", flush=True)
    h5 = {}

    def first_negative(seq):
        for i, v in enumerate(seq, start=1):
            if v < 0:
                return i
        return None

    print("\n   controle de specificite : constellation reelle seule, aucun membre hors ligne",
          flush=True)
    seq_on = lambda_sequence(online, NMAX_OFFLINE)
    fn_on = first_negative(seq_on)
    print(f"     premier n avec violation = {fn_on} (aucune violation attendue : "
          f"chaque paire sur la ligne critique contribue 2(1 - cos n theta) >= 0)", flush=True)
    h5["controle_membres_reels_seuls"] = {
        "nmax": NMAX_OFFLINE,
        "premier_indice_negatif": fn_on,
        "min_lambda_n": mp.nstr(min(seq_on), 12),
    }

    for delta_s, t_s in [("0.30", "5.0"), ("0.20", "5.0"), ("0.30", "14.134725")]:
        delta, t = mpf(delta_s), mpf(t_s)
        rho = mpc(mpf(1) / 2 + delta, t)
        rho_reflect = 1 - rho.conjugate()   # partie reelle 1/2 - delta, meme hauteur
        # constellation complete = tous les vrais membres + le quadruplet fabrique complet
        # {rho, conj(rho), 1 - rho, 1 - conj(rho)}, toutes compensations incluses
        members = list(online) + [rho, rho_reflect]
        seq = lambda_sequence(members, NMAX_OFFLINE)
        fn = first_negative(seq)
        r_out = modulus_one_minus_inv(rho_reflect)
        h5[f"delta={delta_s},t={t_s}"] = {
            "nmax": NMAX_OFFLINE,
            "modulus_membre_amplifiant": mp.nstr(r_out, 20),
            "premier_indice_negatif": fn,
            "min_lambda_n": mp.nstr(min(seq), 12),
            "lambda_n_echantillon": {str(k): mp.nstr(seq[k - 1], 12)
                                     for k in (1, 10, 100, 400, 800, NMAX_OFFLINE)},
        }
        print(f"     delta={delta_s} t={t_s}: |1-1/rho'|={mp.nstr(r_out,15)} "
              f"premier n avec violation = {fn}  min lambda_n = {mp.nstr(min(seq),8)}", flush=True)
    report["H5_offline_control"] = h5

    report["wall_clock_seconds"] = time.time() - t0
    out = HERE / "li_h4_h5_prescription_and_offline.json"
    out.write_text(json.dumps(report, indent=2))
    print(f"\nARTEFACT = {out}")
    print(f"ARTEFACT_SHA256 = {hashlib.sha256(out.read_bytes()).hexdigest()}")
    print(f"SCRIPT_SHA256 = {hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}")
    print(f"WALL_CLOCK_SECONDS = {report['wall_clock_seconds']:.1f}")


if __name__ == "__main__":
    main()
