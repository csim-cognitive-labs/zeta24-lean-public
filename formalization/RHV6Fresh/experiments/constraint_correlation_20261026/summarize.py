"""Construit catalogue et arêtes depuis les constantes Lean effectivement exportées."""
import csv
import gzip
import hashlib
import json
from pathlib import Path
import re

OUT = Path(__file__).parent
NEW_MODULE = 'RHV6Fresh.Terminal.ConstraintCorrelation'
NEW_PREFIX = 'RHV6Fresh.ConstraintCorrelation.'

def read_jsonl(path):
    text = gzip.decompress(path.read_bytes()).decode() if path.suffix == '.gz' else path.read_text()
    return [json.loads(line) for line in text.splitlines() if line]

def exports(pattern):
    paths = list(OUT.glob(pattern)) + list(OUT.glob(pattern + '.gz'))
    return sorted(p for p in paths if p.suffix != '.gz' or not p.with_suffix('').exists())

nodes = {}
for path in exports('kernel_edges_*.jsonl'):
    plain = path.with_suffix('') if path.suffix == '.gz' else path
    assert 'Exported ' in plain.with_suffix('.log').read_text(), f'Export incomplete: {path}'
    for row in read_jsonl(path):
        key = (row['module'], row['name'])
        assert key not in nodes or nodes[key] == row, key
        nodes[key] = row

metadata = {}
for path in exports('round_*.jsonl'):
    if '_defs' in path.name:
        continue
    for row in read_jsonl(path):
        metadata[(row['module'], row['full_name'])] = row

# Normaliser les listes de dépendances détaillées à partir du dernier export
# exact des corps. Les anciennes captures de métadonnées ne font pas autorité
# sur les corps opaques. Les lignes du nouveau module sont actualisées.
source_new = Path('RHV6Fresh/Terminal/ConstraintCorrelation.lean').read_text().splitlines()
for key, meta in metadata.items():
    if key in nodes:
        meta['deps_proof'] = [d['name'] for d in nodes[key]['body_dependencies']
                              if d['module'].startswith('RHV6Fresh')]
        meta['deps_type'] = [d['name'] for d in nodes[key]['type_dependencies']
                             if d['module'].startswith('RHV6Fresh')]
    if key[0] == NEW_MODULE:
        short = key[1].removeprefix(NEW_PREFIX)
        meta['line'] = next((i for i, line in enumerate(source_new, 1)
                             if line.startswith('theorem ' + short + ' ')), meta.get('line'))
with (OUT / 'theorems.jsonl').open('w') as f:
    for meta in metadata.values():
        f.write(json.dumps(meta, ensure_ascii=False) + '\n')

new = {name.removeprefix(NEW_PREFIX): row for (module, name), row in nodes.items()
       if module == NEW_MODULE and row['kind'] == 'theorem'
       and name.startswith(NEW_PREFIX) and '._' not in name and '_proof_' not in name}
expected = {
    'dwell_character_variation': ['weighted_dwell_balance', 'weighted_character_channel',
                                  'weighted_orientation_abs_le'],
    'prime_orientation_mass_bound': ['weighted_orientation_eq_abel',
                                   'AstraGrammarG4.weighted_orientation_log_mul_sub_bound'],
    'prime_dwell_character_mass_bound': ['ConstraintCorrelation.prime_orientation_mass_bound',
                                       'weighted_dwell_balance', 'weighted_character_channel'],
    'passage_magnitude_radial_ledger': ['expectedMinimumPrime_eq_laterOccurrence',
                                      'passage_ledger_radial', 'primeGapLogRatio_eq_log_one_add'],
    'occurrence_expected_cells_separated': ['coordinate_lt_of_gap_ge_pi'],
    'cell_separation_with_exact_synchronization': [
        'ConstraintCorrelation.occurrence_expected_cells_separated', 'localSynchronization'],
    'chain_states_match': ['ZeroChain.occurrence_eq'],
    'spectral_dwell_character_variation': ['ConstraintCorrelation.dwell_character_variation'],
}
checks = []
for name, required in expected.items():
    assert name in new, f'Missing compiled theorem: {name}'
    used = {d['name'] for d in new[name]['body_dependencies']}
    missing = {'RHV6Fresh.' + d for d in required} - used
    assert not missing, (name, missing)
    checks.append({'theorem': name, 'required_proof_dependencies': required,
                   'verified': True, 'actual_body_dependencies': new[name]['body_dependencies']})
(OUT / 'composition_checks.json').write_text(json.dumps(checks, ensure_ascii=False, indent=2) + '\n')

edge_counts = {'type': 0, 'body': 0}
with (OUT / 'edges.tsv').open('w') as f:
    w = csv.writer(f, delimiter='\t')
    w.writerow(['from_module', 'from_constant', 'to_module', 'to_constant', 'dependency'])
    for (module, name), row in sorted(nodes.items()):
        for category, field in [('type', 'type_dependencies'), ('body', 'body_dependencies')]:
            for dep in row[field]:
                w.writerow([dep['module'], dep['name'], module, name, category])
                edge_counts[category] += 1

with (OUT / 'catalogue.tsv').open('w') as f:
    w = csv.writer(f, delimiter='\t')
    w.writerow(['module', 'constant', 'kind', 'source', 'line', 'axioms_if_exported',
                'statement_if_exported', 'type_dependency_count', 'body_dependency_count'])
    for key, row in sorted(nodes.items()):
        meta = metadata.get(key, {})
        w.writerow([key[0], key[1], row['kind'], key[0].replace('.', '/') + '.lean',
                    meta.get('line', ''), ','.join(meta.get('axioms', [])), meta.get('type', ''),
                    len(row['type_dependencies']), len(row['body_dependencies'])])

by_name = {}
for module, name in nodes:
    by_name.setdefault(name, set()).add(module)
collisions = {n: sorted(ms) for n, ms in by_name.items() if len(ms) > 1}
(OUT / 'name_collisions.json').write_text(json.dumps(collisions, ensure_ascii=False, indent=2) + '\n')

source_modules = {str(p.with_suffix('')).replace('/', '.') for p in Path('RHV6Fresh').rglob('*.lean')}
requested = set((OUT / 'round_1.modules.txt').read_text().splitlines())
for prefix in json.loads((OUT / 'scope.json').read_text())['successful_rounds']:
    requested.update(Path(prefix).with_suffix('.modules.txt').read_text().splitlines())
assert source_modules - requested == {'RHV6Fresh.Terminal.DemonstrationChain'}
assert not any(m == 'RHV6Fresh.Terminal.DemonstrationChain' for m, _ in nodes)

build = Path('/tmp/constraint_correlation_build.log').read_bytes()
build_text = build.decode()
errors = re.findall(r'^error: (.*\.lean:\d+:\d+:.*)$', build_text, re.M)
assert len(errors) == 1 and 'DemonstrationChain.lean:856:39:' in errors[0], errors
axiom_reports = re.findall(r"'RHV6Fresh\.ConstraintCorrelation\.([^']+)' depends on axioms: \[([^]]*)\]",
                          build_text, re.S)
assert len(axiom_reports) == 8, axiom_reports
for name, axioms in axiom_reports:
    assert set(axioms.replace('\n', '').split(','))  # nonempty report
    assert {a.strip() for a in axioms.split(',')} <= {'propext', 'Classical.choice', 'Quot.sound'}
(OUT / 'build.log.gz').write_bytes(gzip.compress(build, mtime=0))
(OUT / 'new_theorems_axioms.json').write_text(json.dumps(dict(axiom_reports), indent=2) + '\n')

counts = {'source_modules': len(source_modules), 'requested_compiled_modules': len(requested),
          'modules_with_exported_declarations': len({m for m, _ in nodes}),
          'declarations': len(nodes), 'theorems_including_generated': sum(r['kind'] == 'theorem' for r in nodes.values()),
          'metadata_records': len(metadata), 'edges': edge_counts, 'duplicate_names_across_modules': len(collisions),
          'verified_compositions': len(checks), 'new_theorems_standard_axioms': len(axiom_reports),
          'terminal_errors': errors, 'build_sha256': hashlib.sha256(build).hexdigest()}
(OUT / 'counts.json').write_text(json.dumps(counts, indent=2) + '\n')
summary = f'''# Résultats de l'audit — 2026-10-26

- Modules source : **{counts['source_modules']}** ; modules compilés couverts : **{len(requested)}**.
- Exclusion explicite : `Terminal/DemonstrationChain`, dont le but terminal est ouvert.
- Constantes exportées : **{len(nodes)}**, dont **{counts['theorems_including_generated']} théorèmes** (déclarations générées incluses).
- Arêtes de corps de preuve/définition : **{edge_counts['body']}** ; arêtes de type : **{edge_counts['type']}**.
- Types lisibles et axiomes dans l'export détaillé : **{len(metadata)}** enregistrements ; le graphe brut conserve aussi les déclarations auxiliaires.
- Noms présents dans plusieurs modules : **{len(collisions)}**, distingués par `(module, nom)`.
- **8 compositions** contrôlées par présence effective de leurs causes dans les termes de preuve.
- **8 théorèmes nouveaux**, tous limités à `propext`, `Classical.choice`, `Quot.sound`.
- Build unique : **EXIT=1**, seule erreur `DemonstrationChain.lean:856:39`, but `False`.

Le catalogue ne constitue pas une preuve que l'ensemble des contraintes entraîne déjà la contradiction. Le modèle sémantique précise quelles jointures sont démontrées et lesquelles restent ouvertes.

## Fichiers

- [Modèle et graphe](MODELE.md)
- [Catalogue de toutes les constantes exportées, gzip](catalogue.tsv.gz)
- [Arêtes orientées, cause vers utilisateur, gzip](edges.tsv.gz)
- [Contrôle des huit compositions](composition_checks.json)
- [Axiomes des nouveaux théorèmes](new_theorems_axioms.json)
- [Collisions de noms](name_collisions.json)
- [Périmètre et incidents](scope.json)
- [Build complet compressé](build.log.gz)

`deps_type` n'est pas une utilisation de preuve. `body_dependencies` est extrait du terme Lean avec `allowOpaque=true`, ce qui inclut effectivement le corps des théorèmes. Les arêtes portent aussi le module de chaque extrémité pour empêcher la fusion de déclarations homonymes.
'''
(OUT / 'SUMMARY.md').write_text(summary)
# Les preuves numériques génèrent beaucoup de constantes : préserver les
# données exhaustives dans des archives compactes, sans tronquer le graphe.
for path in list(OUT.glob('*.jsonl')) + [OUT / 'catalogue.tsv', OUT / 'edges.tsv']:
    packed = path.with_suffix(path.suffix + '.gz')
    packed.write_bytes(gzip.compress(path.read_bytes(), mtime=0))
    path.unlink()
print(json.dumps(counts, indent=2))
