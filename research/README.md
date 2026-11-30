# research/

Expériences de recherche numérique antérieures au build RHV6Fresh : 192 entrées, chacune un dossier
daté (le suffixe `_AAAAMMJJ` ou `_YYYYMMDD` indique la date de l'expérience). Les résultats sont des
observations numériques ; aucune n'est une preuve de RH.

## Séries principales

- **`e44_*`** : séries E44 (base de données, quartet à 15 hauteurs, grammaire et von Mangoldt, inverse
  indépendant, verrou d'inverse membre par membre), par exemple `e44_database_20260826`.
- **`e069_*`, `e070_*`, `e071_*`** : séries E069 à E071 (par exemple `e069_multi_off_pi_over_t_20260913`, `e071_authentic_contact_formula_audit_20260920`).
- **`tour10*`** : 84 dossiers de la série « tour10 » (tours de zéros, canal critique, cadre positif).
  Quelques-uns ont un `README.md` propre (par exemple `tour10i_corrected_critical_channel_20260803`).
- **`five_zero_*`**, `increment_separation_order_sensitivity_20260802`, `causal_rupture_20260824`, etc.

## Rapport avec le reste du dépôt

- Ces expériences précèdent `formalization/RHV6Fresh/experiments/` (107 sous-dossiers, numérotation
  `e*` et `E*`), qui contient les expériences postérieures au build actif.
- Ce dossier ne contient pas de lien vers les scripts qui les ont produites ; chercher dans `scripts/`
  et `src/` avec le nom de l'expérience.
- Les entrées ne sont pas renumérotées : l'ordre chronologique se lit dans les dates des noms.

Pour l'historique des décisions, préférer `git log` et [docs/README.md](../docs/README.md).
