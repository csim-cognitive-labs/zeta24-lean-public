# Phase B — atome local premier-puissance

Pour `ρ=1/2+d+iγ`, `q(p,ρ)=p^{-(ρ-1/2)}` et `Λ(p^m)=log p`, l'identité exacte est

```text
A(p,m,ρ) = Λ(p^m) (p^m)^(-ρ)
          = log(p) p^(-m/2) q(p,ρ)^m.
```

Ainsi

```text
log|q_direct|    = -d log p
log|q_reflected| = +d log p
log|A_direct|    = log(log p) - m(1/2+d)log p
log|A_reflected| = log(log p) - m(1/2-d)log p
phase_direct     = phase_reflected = -m γ log p (mod 2π).
```

Le replay `run_campaign.py` utilise 100 décimales, cinq hauteurs de zéros déjà présentes dans le projet,
les 19 valeurs de `d` pré-enregistrées, les neuf étages demandés et les premiers
`2,3,5,7,11,29,101,1009`. Les 6 840 lignes sont dans `PHASE_B_LOCAL_ATOMS.json`.
L'erreur relative maximale de l'identité entre les deux expressions complexes est
`5.99407447964187049184484477217957747845829e-95`.

Chaque ligne conserve séparément les logarithmes de modules, phases, atomes direct/réfléchi,
somme et différence ordonnées, contrôle double-ON et excès symétrique relatif. Il n'y a ni moyenne,
ni ajustement statistique, ni inférence de zérohood à partir des valeurs synthétiques de `d`.

Verdict : identité dérivée exactement et vérifiée numériquement; aucune contradiction revendiquée.
