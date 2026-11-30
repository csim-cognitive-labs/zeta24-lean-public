# Tour 10CP — certification avant compilation Codex

## Statut

Ce rapport clôt la production assistant avant exécution Lean repository-local.

```text
RIEMANN_HYPOTHESIS_PROVED = false
THIRD_ROUTE_ALLOWED = false
ACTIVE_LOCKS = LOCK-H, LOCK-Q
```

## Architecture consolidée

### Axe vertical

```text
gamma = Im(rho)
```

La hauteur est une fréquence sur `u=log x`. `beta=Re(rho)` n'est pas la grammaire verticale.

### Grammaire première transformée

```text
état 1/5 mod6 = chi_3
Hadamard -> commun/zeta + différentiel/L(chi_3)
Möbius -> tour harmonique gamma/m
```

Les quatre transformations sont préservées par changement de base ; les gaps/patterns/familles numériques ne sont pas copiés littéralement.

### Grammaire verticale

```text
c_n = occupation totale Gram
d_n = c_n-1
D_(n+1)=D_n+d_n
```

Le quotient modulo 2 donne la couche à quatre transitions ; une paire hors ligne ajoute `+2` au lift sans modifier la parité.

### Lift d'argument

Aux points de Gram :

```text
S_n=N(g_n)-n-1
S_(n+1)-S_n=c_n-1
```

Donc le walk vertical est le lift discret de l'argument à constante près.

Pour la ligne :

```text
S_total-S_line=N-N0=2W.
```

`W` est entier naturel, monotone et sans cancellation. Une première paire hors ligne crée un décalage `+2` permanent. L'aire `2 sum W` ne peut pas se compenser. Supposer cette aire bornée ou supposer des resets cofinaux est target-strength et interdit.

### Canal Q

```text
b_n in {+1,-1}
w_n=(b_(n+1)-b_n)/2
q_n=b_n b_(n+1)=1-2w_n^2
C-Q=2V
V=sum w_n^2 p_n^-s.
```

`V` est exactement la mesure pondérée des places de changement. Alternance+bords ne déterminent pas `V` : contre-modèle exact E065.

## Production Lean livrée sur main

```text
Round26CHTwoLockAlgebra.lean
Round26CIGrammarQAdapter.lean
```

CH formalise l'algèbre `Q`, le lift total/ligne et le lift d'argument discret abstrait.
CI relie `grammarWeight²` à l'indicateur exact de famille de changement.

Aucune hypothèse terminale n'est présente par conception.

## Verrou final exact

Il ne reste que deux possibilités admissibles :

### LOCK-H

Dériver depuis une identité zêta/premier indépendante une contrainte non locale sur
`S_total-S_line`, typiquement via principe de l'argument, Turing/Rosser, produit/intégrale ou
objet Hardy-Z global. Une candidate doit être rejetée si elle équivaut déjà à `W=0`.

### LOCK-Q

Dériver une loi prime-spécifique sur le support/ordre/multi-échelle des places de changement
`V` relativement au canal commun `C`. Une propriété abstraite du chemin binaire est insuffisante.

## Compilation

Non exécutée par l'assistant : environnement Lean local indisponible dans cette session.
Le prompt strict Codex est livré à :

```text
research/tour10cp_final_two_lock_certification_20260812/CODEX_COMPILE_PROMPT.md
```

Aucun statut `COMPILED` nouveau ne doit être déclaré avant ce run.
