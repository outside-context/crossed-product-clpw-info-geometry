import Lean
import CLPWInfoGeom

/-!
# Compile-Time Axiom Audit for `CLPWInfoGeom`

Verifies via `#print axioms` and a compile-time `Lean.collectAxioms` metaprogram that all
65 public theorem declarations across the five modules of `CLPWInfoGeom` depend strictly
on Lean's three standard axioms `[propext, Classical.choice, Quot.sound]`, with no placeholders,
no unchecked reflection, and no custom axioms.
-/

-- FiniteHierarchy (15 theorems)
#print axioms CLPWInfoGeom.FiniteDichotomy.geomMean_lt_logMean
#print axioms CLPWInfoGeom.FiniteDichotomy.logMean_lt_arithMean
#print axioms CLPWInfoGeom.FiniteDichotomy.arithMean_lt_max
#print axioms CLPWInfoGeom.FiniteDichotomy.logMean_lt_max
#print axioms CLPWInfoGeom.FiniteDichotomy.kernel_strict_hierarchy
#print axioms CLPWInfoGeom.FiniteDichotomy.kernel_hierarchy_le
#print axioms CLPWInfoGeom.FiniteDichotomy.ratio_eq_to_bkm_formula
#print axioms CLPWInfoGeom.FiniteDichotomy.suppressionFactor_strictAntiOn
#print axioms CLPWInfoGeom.FiniteDichotomy.equilibrium_hessian_le_sld_le_bkm
#print axioms CLPWInfoGeom.FiniteDichotomy.equilibrium_hessian_lt_sld_lt_bkm_strict
#print axioms CLPWInfoGeom.FiniteDichotomy.equilibrium_hessian_eq_bkm_iff
#print axioms CLPWInfoGeom.FiniteDichotomy.wExp_properties
#print axioms CLPWInfoGeom.FiniteDichotomy.harmonic_concavity_bound
#print axioms CLPWInfoGeom.FiniteDichotomy.spectral_hierarchy_all_s
#print axioms CLPWInfoGeom.FiniteDichotomy.harmonic_deficit_and_hellinger_bound

-- MeasureTransfer (12 theorems)
#print axioms CLPWInfoGeom.SpectralTransfer.cOmega_pos_of_ne_zero
#print axioms CLPWInfoGeom.SpectralTransfer.cOmega_le_sq_div_four
#print axioms CLPWInfoGeom.SpectralTransfer.K_pointwise_strict
#print axioms CLPWInfoGeom.SpectralTransfer.K_pointwise_le
#print axioms CLPWInfoGeom.SpectralTransfer.integrable_kernels_of_kms_finite
#print axioms CLPWInfoGeom.SpectralTransfer.spectral_measure_domination
#print axioms CLPWInfoGeom.SpectralTransfer.spectral_measure_strict_domination
#print axioms CLPWInfoGeom.SpectralTransfer.spectral_measure_eq_bkm_iff_centralizer
#print axioms CLPWInfoGeom.SpectralTransfer.spectral_measure_deficit_lower_bound
#print axioms CLPWInfoGeom.SpectralTransfer.spectral_measure_cutoff_deficit_bound
#print axioms CLPWInfoGeom.SpectralTransfer.cutoff_constant_pos
#print axioms CLPWInfoGeom.SpectralTransfer.spectral_measure_minimax_balance

-- CorrelatedDuality (11 theorems)
#print axioms CLPWInfoGeom.CorrelatedBridge.schur_complement_minimization
#print axioms CLPWInfoGeom.CorrelatedBridge.schur_complement_strict_lt_iff
#print axioms CLPWInfoGeom.CorrelatedBridge.block_3x3_clock_decoupling
#print axioms CLPWInfoGeom.CorrelatedBridge.young_chernoff_lower_bound
#print axioms CLPWInfoGeom.CorrelatedBridge.young_chernoff_upper_bound
#print axioms CLPWInfoGeom.CorrelatedBridge.K_eq_opt_ordering_chain
#print axioms CLPWInfoGeom.CorrelatedBridge.K_eq_duality_product_and_kms
#print axioms CLPWInfoGeom.CorrelatedBridge.Bhat_pos_and_lt_quarter
#print axioms CLPWInfoGeom.CorrelatedBridge.entanglement_bandwidth_obstruction_pointwise
#print axioms CLPWInfoGeom.CorrelatedBridge.measure_ratio_deficit_ge_harmonic
#print axioms CLPWInfoGeom.CorrelatedBridge.measure_opt_minimax_balance

-- UnboundedClosure (9 theorems)
#print axioms CLPWInfoGeom.CorrelatedBridge.abs_pow_mul_K_BKM_le
#print axioms CLPWInfoGeom.CorrelatedBridge.bkm_moment_integrable_of_kms
#print axioms CLPWInfoGeom.CorrelatedBridge.bkm_closure_contraction
#print axioms CLPWInfoGeom.CorrelatedBridge.tanh_abs_le_abs
#print axioms CLPWInfoGeom.CorrelatedBridge.tanh_sub_id_abs_le_sq
#print axioms CLPWInfoGeom.CorrelatedBridge.hessian_sandwich_limit
#print axioms CLPWInfoGeom.CorrelatedBridge.scalar_chi2_bkm_bound
#print axioms CLPWInfoGeom.CorrelatedBridge.unitary_bkm_kernel_identity
#print axioms CLPWInfoGeom.CorrelatedBridge.gamma3_unconditional_ratio_bound

-- CLPWEntropyFrontier (18 theorems)
#print axioms CLPWInfoGeom.CLPWFrontier.kl_gibbs_nonneg
#print axioms CLPWInfoGeom.CLPWFrontier.phi_nonneg_and_strictMonoOn
#print axioms CLPWInfoGeom.CLPWFrontier.kl_gibbs_auto_finite_mean_bound
#print axioms CLPWInfoGeom.CLPWFrontier.kl_gibbs_ge_phi_mean
#print axioms CLPWInfoGeom.CLPWFrontier.elem_lambert_energy_ceiling
#print axioms CLPWInfoGeom.CLPWFrontier.binary_kl_pinsker
#print axioms CLPWInfoGeom.CLPWFrontier.logMean_tail_pinning_scalar
#print axioms CLPWInfoGeom.CLPWFrontier.logMean_tail_pinning_measure
#print axioms CLPWInfoGeom.CLPWFrontier.pinsker_tail_pinning_scalar
#print axioms CLPWInfoGeom.CLPWFrontier.scalar_frontier_fixed_budget_ineq
#print axioms CLPWInfoGeom.CLPWFrontier.scalar_frontier_target_log_shift_ineq
#print axioms CLPWInfoGeom.CLPWFrontier.measure_frontier_integrated_ineq
#print axioms CLPWInfoGeom.CLPWFrontier.scalar_constructive_log_shift_upper
#print axioms CLPWInfoGeom.CLPWFrontier.fisher_density_jointly_convex
#print axioms CLPWInfoGeom.CLPWFrontier.harmonic_divergence_jointly_convex
#print axioms CLPWInfoGeom.CLPWFrontier.hellinger_sq_jointly_convex
#print axioms CLPWInfoGeom.CLPWFrontier.chernoff_gap_jointly_convex
#print axioms CLPWInfoGeom.CLPWFrontier.mixture_optimal_lifting_tail_bound

open Lean in
#eval show MetaM Unit from do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let targets : List Name := [
    -- FiniteHierarchy (15)
    `CLPWInfoGeom.FiniteDichotomy.geomMean_lt_logMean,
    `CLPWInfoGeom.FiniteDichotomy.logMean_lt_arithMean,
    `CLPWInfoGeom.FiniteDichotomy.arithMean_lt_max,
    `CLPWInfoGeom.FiniteDichotomy.logMean_lt_max,
    `CLPWInfoGeom.FiniteDichotomy.kernel_strict_hierarchy,
    `CLPWInfoGeom.FiniteDichotomy.kernel_hierarchy_le,
    `CLPWInfoGeom.FiniteDichotomy.ratio_eq_to_bkm_formula,
    `CLPWInfoGeom.FiniteDichotomy.suppressionFactor_strictAntiOn,
    `CLPWInfoGeom.FiniteDichotomy.equilibrium_hessian_le_sld_le_bkm,
    `CLPWInfoGeom.FiniteDichotomy.equilibrium_hessian_lt_sld_lt_bkm_strict,
    `CLPWInfoGeom.FiniteDichotomy.equilibrium_hessian_eq_bkm_iff,
    `CLPWInfoGeom.FiniteDichotomy.wExp_properties,
    `CLPWInfoGeom.FiniteDichotomy.harmonic_concavity_bound,
    `CLPWInfoGeom.FiniteDichotomy.spectral_hierarchy_all_s,
    `CLPWInfoGeom.FiniteDichotomy.harmonic_deficit_and_hellinger_bound,
    -- MeasureTransfer (12)
    `CLPWInfoGeom.SpectralTransfer.cOmega_pos_of_ne_zero,
    `CLPWInfoGeom.SpectralTransfer.cOmega_le_sq_div_four,
    `CLPWInfoGeom.SpectralTransfer.K_pointwise_strict,
    `CLPWInfoGeom.SpectralTransfer.K_pointwise_le,
    `CLPWInfoGeom.SpectralTransfer.integrable_kernels_of_kms_finite,
    `CLPWInfoGeom.SpectralTransfer.spectral_measure_domination,
    `CLPWInfoGeom.SpectralTransfer.spectral_measure_strict_domination,
    `CLPWInfoGeom.SpectralTransfer.spectral_measure_eq_bkm_iff_centralizer,
    `CLPWInfoGeom.SpectralTransfer.spectral_measure_deficit_lower_bound,
    `CLPWInfoGeom.SpectralTransfer.spectral_measure_cutoff_deficit_bound,
    `CLPWInfoGeom.SpectralTransfer.cutoff_constant_pos,
    `CLPWInfoGeom.SpectralTransfer.spectral_measure_minimax_balance,
    -- CorrelatedDuality (11)
    `CLPWInfoGeom.CorrelatedBridge.schur_complement_minimization,
    `CLPWInfoGeom.CorrelatedBridge.schur_complement_strict_lt_iff,
    `CLPWInfoGeom.CorrelatedBridge.block_3x3_clock_decoupling,
    `CLPWInfoGeom.CorrelatedBridge.young_chernoff_lower_bound,
    `CLPWInfoGeom.CorrelatedBridge.young_chernoff_upper_bound,
    `CLPWInfoGeom.CorrelatedBridge.K_eq_opt_ordering_chain,
    `CLPWInfoGeom.CorrelatedBridge.K_eq_duality_product_and_kms,
    `CLPWInfoGeom.CorrelatedBridge.Bhat_pos_and_lt_quarter,
    `CLPWInfoGeom.CorrelatedBridge.entanglement_bandwidth_obstruction_pointwise,
    `CLPWInfoGeom.CorrelatedBridge.measure_ratio_deficit_ge_harmonic,
    `CLPWInfoGeom.CorrelatedBridge.measure_opt_minimax_balance,
    -- UnboundedClosure (9)
    `CLPWInfoGeom.CorrelatedBridge.abs_pow_mul_K_BKM_le,
    `CLPWInfoGeom.CorrelatedBridge.bkm_moment_integrable_of_kms,
    `CLPWInfoGeom.CorrelatedBridge.bkm_closure_contraction,
    `CLPWInfoGeom.CorrelatedBridge.tanh_abs_le_abs,
    `CLPWInfoGeom.CorrelatedBridge.tanh_sub_id_abs_le_sq,
    `CLPWInfoGeom.CorrelatedBridge.hessian_sandwich_limit,
    `CLPWInfoGeom.CorrelatedBridge.scalar_chi2_bkm_bound,
    `CLPWInfoGeom.CorrelatedBridge.unitary_bkm_kernel_identity,
    `CLPWInfoGeom.CorrelatedBridge.gamma3_unconditional_ratio_bound,
    -- CLPWEntropyFrontier (18)
    `CLPWInfoGeom.CLPWFrontier.kl_gibbs_nonneg,
    `CLPWInfoGeom.CLPWFrontier.phi_nonneg_and_strictMonoOn,
    `CLPWInfoGeom.CLPWFrontier.kl_gibbs_auto_finite_mean_bound,
    `CLPWInfoGeom.CLPWFrontier.kl_gibbs_ge_phi_mean,
    `CLPWInfoGeom.CLPWFrontier.elem_lambert_energy_ceiling,
    `CLPWInfoGeom.CLPWFrontier.binary_kl_pinsker,
    `CLPWInfoGeom.CLPWFrontier.logMean_tail_pinning_scalar,
    `CLPWInfoGeom.CLPWFrontier.logMean_tail_pinning_measure,
    `CLPWInfoGeom.CLPWFrontier.pinsker_tail_pinning_scalar,
    `CLPWInfoGeom.CLPWFrontier.scalar_frontier_fixed_budget_ineq,
    `CLPWInfoGeom.CLPWFrontier.scalar_frontier_target_log_shift_ineq,
    `CLPWInfoGeom.CLPWFrontier.measure_frontier_integrated_ineq,
    `CLPWInfoGeom.CLPWFrontier.scalar_constructive_log_shift_upper,
    `CLPWInfoGeom.CLPWFrontier.fisher_density_jointly_convex,
    `CLPWInfoGeom.CLPWFrontier.harmonic_divergence_jointly_convex,
    `CLPWInfoGeom.CLPWFrontier.hellinger_sq_jointly_convex,
    `CLPWInfoGeom.CLPWFrontier.chernoff_gap_jointly_convex,
    `CLPWInfoGeom.CLPWFrontier.mixture_optimal_lifting_tail_bound
  ]
  for n in targets do
    let axioms ← collectAxioms n
    for ax in axioms do
      unless allowed.contains ax do
        throwError "DISALLOWED AXIOM {ax} in {n}"
  IO.println s!"AXIOM AUDIT PASS: all {targets.length} theorems strictly in [propext, Classical.choice, Quot.sound]."
