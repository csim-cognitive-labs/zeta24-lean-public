"""Export des termes compilés, en environnements séparés en cas de collision.

Exécuter depuis formalization/RHV6Fresh. Ne compile aucune preuve alternative.
Le but terminal ouvert est explicitement exclu de l'export des .olean.
"""
import json
from pathlib import Path
import re
import subprocess

OUT = Path(__file__).parent
modules = {str(p.with_suffix('')).replace('/', '.'): p
           for p in Path('RHV6Fresh').rglob('*.lean')}
imports = {m: re.findall(r'^import\s+(\S+)', p.read_text(), re.M)
           for m, p in modules.items()}

def importers(blocked):
    blocked = set(blocked)
    while True:
        more = blocked | {m for m, ds in imports.items() if set(ds) & blocked}
        if more == blocked:
            return blocked
        blocked = more

excluded = importers({'RHV6Fresh.Terminal.DemonstrationChain'})
safe = {m for m in modules if m not in excluded and
        Path('.lake/build/lib/lean/' + m.replace('.', '/') + '.olean').exists()}
colliding = importers({'RHV6Fresh.Terminal.SpectralWindowProjection'}) & safe
pending = [sorted(safe - colliding), sorted(colliding)]
outputs, incidents = [], [{'kind': 'initial_import_collision',
    'module': 'RHV6Fresh.Terminal.SpectralWindowProjection',
    'constant': 'RHV6Fresh.windowProjection',
    'other_module': 'RHV6Fresh.Terminal.GapTranslationInvariance'}]
round_no = 0
while pending:
    group = pending.pop(0)
    if not group:
        continue
    round_no += 1
    prefix = OUT / f'round_{round_no}'
    modfile = prefix.with_suffix('.modules.txt')
    modfile.write_text('\n'.join(group) + '\n')
    with prefix.with_suffix('.log').open('w') as log:
        result = subprocess.run(['lake', 'env', 'lean', '--run',
            str(OUT / 'DumpConstraints.lean'), 'RHV6Fresh', 'RHV3Lean',
            str(prefix), str(modfile)], stdout=log, stderr=log)
    logtext = prefix.with_suffix('.log').read_text()
    if result.returncode:
        match = re.search(r'import (\S+) failed, environment already contains', logtext)
        if not match:
            raise RuntimeError(logtext[-3000:])
        bad = set(group) & importers({match[1]})
        if not bad or len(bad) == len(group):
            raise RuntimeError('Unsplit import conflict: ' + logtext[-1000:])
        incidents.append({'kind': 'import_collision', 'round': round_no,
                          'error': logtext[-1000:], 'moved': sorted(bad)})
        pending[:0] = [sorted(set(group) - bad), sorted(bad)]
        continue
    outputs.append(prefix)
    print(f'round {round_no}: {len(group)} modules exported', flush=True)

for suffix in ['.jsonl', '_defs.jsonl']:
    with (OUT / ('theorems' + suffix)).open('w') as dest:
        for prefix in outputs:
            dest.write(Path(str(prefix) + suffix).read_text())
scope = {'source_modules': len(modules), 'included_modules': len(safe),
         'excluded_chain_dependents': sorted(excluded),
         'missing_olean': sorted(set(modules) - safe - excluded),
         'successful_rounds': [str(p) for p in outputs], 'incidents': incidents,
         'edge_semantics': 'deps_type = constants in statement; deps_proof = constants in proof term'}
(OUT / 'scope.json').write_text(json.dumps(scope, indent=2) + '\n')
print(json.dumps(scope, indent=2), flush=True)

# Export rapide du graphe complet, y compris les constantes auxiliaires et les
# corps des définitions. Les identités de nœud portent toujours leur module.
for number, prefix in enumerate(outputs, 1):
    edge_prefix = OUT / f'kernel_edges_{number}'
    with edge_prefix.with_suffix('.log').open('w') as log:
        subprocess.run(['lake', 'env', 'lean', '--run', str(OUT / 'DumpEdges.lean'),
            str(prefix.with_suffix('.modules.txt')), str(edge_prefix.with_suffix('.jsonl'))],
            stdout=log, stderr=log, check=True)
