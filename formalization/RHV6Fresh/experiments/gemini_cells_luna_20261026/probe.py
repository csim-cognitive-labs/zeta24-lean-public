"""Sondes paramétriques, jamais des zéros OFF authentiques ni une preuve de RH."""
import json
from pathlib import Path
import mpmath as mp

mp.mp.dps = 80
rows = []
for beta in map(mp.mpf, ['0.1', '0.25', '0.49']):
    for T in map(mp.mpf, ['29', '100', '1000']):
        phi = mp.atan(T / beta)
        mirror_phi = mp.atan(T / (1 - beta))
        delta = (phi - mirror_phi) / mp.pi
        for label, f in [('same', mp.mpf('0.25')),
                         ('adjacent', 1 - delta / 2)]:
            x = 10 + f
            log_s = (phi + x * mp.pi) / T
            k = int(mp.floor(x))
            km = int(mp.floor(x + delta))
            log_upper = (phi + (k + 1) * mp.pi) / T
            log_mirror_upper = (mirror_phi + (km + 1) * mp.pi) / T
            assert km - k == (0 if label == 'same' else 1)
            assert (log_mirror_upper < log_upper) == (label == 'same')
            assert log_s < log_upper <= log_s + mp.pi / T
            rows.append({'beta': str(beta), 'T': str(T), 'case': label,
                         'index_jump': km - k, 'phase_shift_in_cells': str(delta)})

# Certificat de taille non automatique pour une transition première donnée.
# Ces T sont libres : le test n'affirme aucun raccord rang/hauteur authentique.
gaps = []
for p, q, T in [(101, 103, 29), (101, 103, 1000), (3, 5, 29)]:
    r = mp.log(mp.mpf(q) / p)
    width = mp.pi / T
    gaps.append({'p': p, 'next_prime': q, 'T_free': T,
                 'r': str(r), 'width': str(width), 'gap_exceeds_width': bool(r > width)})

# Contre-exemple EXACT à l'implication stricte générique proposée :
# phi=pi/4, T=5pi/(4log 2), k=0, S=2^(1/5), p_min=2.
# Alors x=0, C-=S, C+=S exp(pi/T)=2. Calcul flottant illustratif seulement.
T = 5 * mp.pi / (4 * mp.log(2))
result = {'precision_digits': mp.mp.dps, 'parametric_cases': rows,
          'prime_gap_probes': gaps,
          'exact_boundary_counterexample': {
              'phi': 'pi/4', 'beta': 'T', 'T': '5*pi/(4*log(2))',
              'S': '2^(1/5)', 'k': 0, 'C_plus': 2, 'p_min': 2,
              'scope': 'generic floor-cell statement; not a TrueZero'},
          'status': 'observations and algebraic boundary example, not RH proof'}
Path(__file__).with_name('results.json').write_text(json.dumps(result, indent=2) + '\n')
print(f'{len(rows)} mirror configurations checked; 3 prime-gap probes; results.json written')
