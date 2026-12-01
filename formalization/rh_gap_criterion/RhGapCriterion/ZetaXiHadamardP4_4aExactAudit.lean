/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
P4.4a axioms audit for the exact Riemann xi / Hadamard port.
-/
import RhGapCriterion.P4Port.Analysis.SpecialFunctions.CompletedXi
import RhGapCriterion.P4Port.Analysis.Complex.HadamardFactorization.Order
import RhGapCriterion.P4Port.NumberTheory.LSeries.RiemannZetaHadamard
import RhGapCriterion.P4Port.Analysis.SpecialFunctions.Gamma.DigammaSeries
import RhGapCriterion.P4Port.IEANTN.HadamardLogDerivative

#print axioms Complex.riemannXi_eq_mul_completedRiemannZeta
#print axioms riemannXi_entireOfOrderAtMost_one
#print axioms summable_riemannXi_divisorZeroIndex₀_norm_inv_sq
#print axioms summable_riemannXi_logDerivTerms_divisorZeroIndex₀
#print axioms logDeriv_riemannXi_divisorCanonicalProduct_one_eq_tsum
#print axioms logDeriv_riemannXi_eq_polynomial_derivative_add_tsum
#print axioms riemannXi_hadamard_factorization
#print axioms riemannXi_hadamard_factorization_no_monomial
#print axioms existsUnique_riemannXi_hadamard_polynomial_derivative_eval_zero
#print axioms exists_riemannXi_logDeriv_eq_polynomial_derivative_add_tsum
#print axioms Complex.hasSum_digamma
#print axioms Complex.digamma_eq_tsum
#print axioms Kadiri.neg_zeta_logDeriv_eq_neg_completedZeta_logDeriv
#print axioms Kadiri.neg_zeta_logDeriv_eq_of_genusOne_hadamard
