# E037 — Tour 10BJ — signal, densité et rigidité de rang des fibres de hauteur

```text
EXPERIMENT_ONLY = true
LEAN_PREMISE = false
RH_CLAIM = false
DISCOVERY = zeros 1..1000
HOLDOUT = zeros 1001..2000
```

## Résultats exacts / falsifications

- Densité-phase : `tau=theta(gamma)/pi=q+r`, `e=q-(k-2)`. Même support à six arêtes sur discovery et holdout ; règle `e=+1 => r<1/2`, `e=-1 => r>1/2` avec 0 violation sur 2000. Ancienne règle `1/4,3/4` réfutée sur holdout (3 violations). Statut : fini, non universel.
- Compensation : avec `D_k=k-3/2-tau_k`, identité exacte `Delta tau + Delta D = 1`.
- Signal critique canonique : `c=-1/(rho(rho+1))`, `S(u)=2 Re(c exp(rho u))`. À `u=0`, `S(0)>0` et `S'(0)<0` par formes fermées ; après normalisation `exp(-u/2)`, quarter/half/full wave = `i,-1,1` exactement.
- Scale-four : `Lambda4=exp((rho-1/2)log4)=exp((beta-1/2)log4)(-1)^q4 exp(i pi r4)`. Phase et rayon sont conservés ; réflexion donne le rayon réciproque.
- Signature bi-première de passage : `Xi_p(rho,sigma)=exp((sigma-rho)log p)`. Les échelles 2 et 3 reconstruisent `DeltaBeta,DeltaGamma` sans perte numérique ; le théorème membre correspondant `voiceScaleCharacter_two_prime_scales_injective` est déjà compilé dans 10AM.
- Contrôle négatif : chaque transition première locale `00,01,10,11` rencontre les quatre transitions de signe du signal. Toute identification locale brute transition-première ↔ phase/signe est rejetée.
- Loi de rang de fibre : pour `delta=beta-1/2`, deux échelles `p!=q` donnent
  `det M = exp(i gamma(log p+log q))*((p/q)^delta-(q/p)^delta)`.
  Donc rang 1 exactement à `beta=1/2`, rang 2 pour la paire réfléchie hors ligne. Le Gram-déterminant vaut `|det M|^2`, nul sur la ligne et strictement positif hors ligne, sans hypothèse PSD collective.
- Déterminant multiplicatif du bloc démultiplexé : `E(1)E(pq)-E(p)E(q)=ab(p^delta-p^-delta)(q^delta-q^-delta)`, nul sur la ligne, non nul hors ligne.

## Changement de stratégie expérimental

Le squelette binaire / quatre transformations reste une projection candidate mais n'est plus supposé fondamental. Le porteur actif devient la fibre de hauteur avec sa masse/densité, son action d'échelle et sa matrice de caractères à deux échelles premières.

```text
STRONGEST_ACTIVE_OBJECT = HEIGHT_FIBER + DENSITY_PHASE + TWO_PRIME_CHARACTER_MATRIX
NEXT_EXACT_LOCK = PRIME_FORCED_HEIGHT_FIBER_RANK_ONE_LAW_OR_EQUIVALENT_NONCIRCULAR_SCALE_COMPATIBILITY
DIRECT_LOCAL_PRIME_TRANSITION_COUPLING = false
RH_CLAIM = false
```

Artefacts :

```text
research/tour10bj_signal_density_lifted_rigidity_20260812/run_experiment.py
research/tour10bj_signal_density_lifted_rigidity_20260812/generate_heights.py
research/tour10bj_signal_density_lifted_rigidity_20260812/RESULTS.json
research/tour10bj_signal_density_lifted_rigidity_20260812/REPORT.md
research/tour10bj_signal_density_lifted_rigidity_20260812/SPARSE_ODLYZKO_CHECKS.json
```
