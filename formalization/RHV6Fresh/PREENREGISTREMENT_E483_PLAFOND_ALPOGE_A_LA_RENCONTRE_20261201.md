# Pré-enregistrement E483 : la somme et le plafond d'Alpöge et Claude ramenés à nos rencontres (ordre de l'auteur, 2026-12-01)

Écrit avant compilation. Ordre de l'auteur : « la somme et la limite doivent impérativement se retrouver sur notre
démarche locale ». Correction d'une conclusion fausse des bilans E480 à E482 : j'y écrivais qu'aucun plafond n'est
disponible à la rencontre. C'est faux pour leur somme : leur plafond vaut pour tout `x` assez grand, donc à toute
rencontre `M_n = p_{n+1}` de rang assez grand. Ce travail n'avait pas été fait.

Lieu : paquet `formalization/RHClosure` (Lean v4.35.0), fichier `Bridge/StepE.lean`, importe `Bridge.StepD`.
La preuve externe (`lsernau/grh-lean`, commit `72fead10`, Apache 2.0) reste une dépendance.

| # | Énoncé visé | Source | Réussite |
|---|---|---|---|
| E1 forme de la somme | `x · (lambdaSum 0 − lambdaSum 1) = Σ_{ν ≤ x} λ(ν)(x/ν − 1)` : leur somme a le noyau `x/ν − 1` de notre `chebyshevSum` (E480), avec leurs poids `λ` | nous, sur leurs définitions | compilé |
| E2 plafond aux rencontres | pour chaque premier `d` de la classe : pour tout rang `n` assez grand, `primeError d N₀ (M_n) ≤ M_n^{8ε−1/2}` | leur plafond, spécialisé par `M_n → ∞` | compilé, sans RH |
| E3 plafond de la somme aux rencontres | même énoncé écrit sur la somme de E1 : `Σ λ(ν)(M_n/ν − 1) ≤ M_n (log M_n/φ(N₀) + c) + M_n^{8ε+1/2}` | E1 et E2 | compilé, sans RH |
| E4 dépassement après le premier partagé | un porteur OFF donne un premier `d` de la classe tel que la somme **entière** dépasse `x^{8ε−1/2}` en des `x ≥ M_n` (premier partagé du porteur) arbitrairement grands | contraposée de leur critère, notre porteur | compilé |
| E5 collision locale | pour tout porteur OFF : un `x` au-delà de son premier partagé où plafond et dépassement portent sur la même somme ; donc aucun porteur OFF | E2 à E4 | compilé, trois axiomes standard |
| E6 indépendance | E2, E3, E5 ne dépendent ni de `New.grh`, ni de `riemannHypothesis`, ni de `RiemannHypothesis` | contrôle sur la fermeture des constantes | passé |

Règles de lecture, écrites d'avance :

* Le plafond et le critère sont **leurs** théorèmes. Notre part : la spécialisation aux rencontres, l'identité de
  forme E1, le porteur, la localisation après le premier partagé.
* E4 remplace, pour leur somme, l'énoncé manquant d'E481 (« réintégration de tous les zéros ») : E481 ne donnait le
  dépassement que pour le terme du miroir seul.
* Les poids restent les leurs (`λ(ν) = Λ(ν)(1 − (ν/d))` pour `ν ≡ 1 mod N₀`), non nos poids `Λ(ν)` sur tous les
  premiers. Si tout compile, il reste à démontrer le plafond pour notre `G` (poids `Λ`) ; ce point n'est pas visé ici.
* Le dépassement est localisé « en des `x ≥ M_n` », non exactement en un point de rencontre.
* Au plus deux essais de compilation. Tout échec est consigné avec ses erreurs exactes.
