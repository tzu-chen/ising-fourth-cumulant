module

public import HigherVoa.Ising.Radii
public import HigherVoa.Ising.Transport

/-!
# Axioms used by the formalized claims

This file lists representative declarations for each part of the proof
in this repository. Run `lake build HigherVoa.Ising.Axioms` in the Lean
project. The expected axiom list is `propext`, `Classical.choice` and
`Quot.sound`.
-/

open HigherVoa.Ising

#print axioms abs_corr_le_one
#print axioms spinSum_eq_htSum
#print axioms corr_nonneg
#print axioms htSum_mul_htSum
#print axioms dcInner_switch
#print axioms corr_mul_le
#print axioms exists_bdry_pair_iff
#print axioms dcMean_visit
#print axioms J4_eq_dcMean
#print axioms J4_nonneg
#print axioms J4_repeat
#print axioms pair_simon
#print axioms corr_mono_coupling
#print axioms corr_mono_region
#print axioms tendsto_corr
#print axioms corrInf_mul_le
#print axioms J4Inf_nonneg
#print axioms J4Inf_repeat
#print axioms J_nonneg
#print axioms one_le_X
#print axioms corrInf_map
#print axioms G_add_right
#print axioms pair_le_sum_shell
#print axioms chi_lt_top_of_sphereSum_lt_one
#print axioms X_ge_of_chi_eq_top
#print axioms exists_record_or_scale
#print axioms radii_unbounded
#print axioms fourthCumulantStatement_iff
#print axioms exists_src_eq_iff
#print axioms sum_colourings_switch
#print axioms sum_colourings_meetInd
#print axioms sum_colourings_meet
#print axioms sum_prod_psi_nonneg
#print axioms sum_ow_ncol_nonneg
#print axioms sum_ow_ncol
#print axioms sq_lineCount_le
#print axioms meetCount_swap
#print axioms meetCount_rotate
#print axioms pairCount_sum_sub
#print axioms sum_pairCount_sub_mul_le
#print axioms pairCount_mul_le
#print axioms connCount_switch
#print axioms transport_fixed_total
