/-
  AuditAxioms.lean
  Axiom audit for all 38 substantive theorems across SemiInfiniteCMICore and MPSParitySeparation.
  Verifies zero sorryAx, zero Lean.ofReduceBool, zero Lean.trustCompiler.
-/
import SemiInfiniteCMICore
import MPSParitySeparation

open SemiInfiniteCMI

-- Pillar 1: Semi-Infinite Cancellation, Two-Site Averaging, SSA & GHZ (11 theorems)
#print axioms semi_infinite_pure_cmi_identity
#print axioms two_site_odd_width_exact_cancellation
#print axioms two_site_even_width_unaveraged_bias
#print axioms two_site_even_width_averaged_exact
#print axioms cmi_step_eq_marginal
#print axioms cmi_antitone_of_monotone_block_entropy
#print axioms cmi_discrete_convex_of_ssa
#print axioms cmi_telescoping_sum
#print axioms symmetric_cat_state_cmi_obstruction
#print axioms ghz_exact_cmi_floor
#print axioms acmi_fidelity_threshold_bridge

-- Pillar 3: Multi-Mode Ratio Monotonicity & Half-Shifted Richardson (10 theorems)
#print axioms twoMode_pos
#print axioms twoMode_turan_identity
#print axioms twoMode_ratio_strictly_increasing
#print axioms twoMode_ratio_bracket
#print axioms threeMode_turan_identity
#print axioms naive_rate_overestimates_asymptotic
#print axioms halfShiftedRichardson_exact_decomposition
#print axioms artanh_bracket_strict_descent
#print axioms halfShiftedRichardson_strictly_conservative
#print axioms halfShiftedRichardson_cubic_error_bound

-- Pillar 2 & 4: MPS Quadratic Law, Parity Separation & TFIM Algebra (17 theorems)
#print axioms d2_chi2_even_eq_odd_product
#print axioms d2_chi2_cauchy_schwarz_gap
#print axioms d2_chi2_left_fixed_point
#print axioms boundary_xstate_trace_and_marginals
#print axioms general_xstate_kms_chi2_cancellation
#print axioms bell_eigenvalues_sum_one
#print axioms bell_eigenvalues_stochastic_step
#print axioms bell_eigenvalues_nonneg
#print axioms bell_chi2_exact_identity
#print axioms bell_parity_projections
#print axioms universal_quadratic_cmi_sandwich
#print axioms bell_chi2_turan_log_convex
#print axioms witness_regimeA_odd_dominated
#print axioms witness_regimeB_tfim_coincidence
#print axioms witness_regimeC_even_dominated
#print axioms witness_zero_even_sector_nonzero_cmi
#print axioms tfim_large_h_toeplitz_w1_w2_algebra
