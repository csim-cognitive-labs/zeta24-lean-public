# Phase A — provenance exacte

## Chaîne auditée

1. `nontrivialZeroResidueTerm` (`ZetaNontrivialZeroResidueSeriesP4_5.lean`) a le type
   `(x : ℝ) → {ρ : ℂ // IsNontrivialZetaZero ρ} → ℂ` et vaut
   `-(zetaZeroMultiplicity ρ : ℂ) * Perron.f x ρ`.
2. `reflectedRowCoeff` (`Round26AVReflectedDifferenceClosedForm.lean`) garde le même sous-type et vaut
   `-(zetaZeroMultiplicity ρ : ℂ) / ((ρ : ℂ) * ((ρ : ℂ) + 1))`.
   `nontrivialZeroResidueTerm_eq_coeff_mul_cpow` identifie exactement le terme au coefficient multiplié par `x^(ρ+1)`.
3. `centeredTrueZeroRow` (`Round26EDTrueZeroFullRigidityIntegration.lean`) conserve explicitement le coefficient source; `centeredTrueZeroRow_eq` donne la forme centrée.
4. `trueZeroReturnTransport` est le quotient de deux lignes centrées. Dans
   `trueZeroReturnTransport_eq`, le coefficient se simplifie et le résultat est
   `towerCharacter (pN / pM) ρ`.
5. `towerCharacter P ρ = P ^ (-(ρ - 1/2))` (`Round26DHTowerSpectralCharacter.lean`).

## Réponses exigées

- Première entrée de `IsNontrivialZetaZero ρ` : le domaine sous-typé de
  `nontrivialZeroResidueTerm`; la multiplicité et les lemmes de non-nullité consomment ensuite cette preuve.
- Première annulation de `C_ρ` : le quotient dans `trueZeroReturnTransport`, rendue explicite par
  `trueZeroReturnTransport_eq`.
- Première carte rejouable sur un complexe arbitraire : la formule obtenue après cette annulation,
  `towerCharacter P z`. Les identités algébriques de transport ne testent plus `IsNontrivialZetaZero z`.
- Champs distinguant encore un vrai zéro d'un faux point ayant la même valeur complexe : aucun dans
  la valeur du caractère ou du transport quotienté. Seule la provenance typée extérieure
  `{ρ // IsNontrivialZetaZero ρ}` conservée en parallèle fait la distinction.

`trueZeroLevelReturn`, `centeredTrueZeroRow_primePow`,
`trueZeroPrimePowerIntervalWeld`, `vonMangoldt_p_pow` et
`primePowerWeight_p_pow` raccordent les niveaux premiers, mais ne restaurent pas le coefficient annulé.

Verdict : `ZEROHOOD_FIRST_ENTRY=nontrivialZeroResidueTerm`; `ZEROHOOD_FIRST_LOSS=trueZeroReturnTransport_eq`.
