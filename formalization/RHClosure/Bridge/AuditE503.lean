import Bridge.StepZ
import Bridge.StepAK

/-!
# E503 : mesure des dépendances externes du reste exact à deux échelles et des maillons voisins

Pré-enregistrement : `RHV6Fresh/PREENREGISTREMENT_E503_MESURE_DU_RESTE_EXACT_A_DEUX_ECHELLES_20261204.md`.
Aucun énoncé. Les constantes auditées sont de Levent Alpöge avec Claude (paquet externe GRH, Apache 2.0).
-/

audit_external Data.remainder_eq
audit_external re_logDerivMean_one
audit_external primeError_eq_sum
audit_external exists_data
audit_external Data.heightPerRow_le
audit_external star_inequality
audit_external exists_entireL_quadTwist_ne_zero
