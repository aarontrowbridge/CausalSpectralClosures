import CausalSpectralClosures

/-!
Axiom audit for `CausalSpectralClosures`: run `lake env lean Audit.lean`.
Expected output for all 28 theorems: strictly standard Lean/Mathlib axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorryAx`.
-/

open CausalSpectralClosures

-- 1. HerglotzCone (5 theorems)
#print axioms oehme_zimmermann_positivity_impossible
#print axioms herglotz_window_integrable_iff
#print axioms herglotz_interpolated_spectral_integrable_iff
#print axioms gravitational_positivity_c2_convergent_iff
#print axioms spectral_dimension_uv_to_ir_reduction

-- 2. Pseudomodes (7 theorems)
#print axioms cq_spectral_schur_tradeoff
#print axioms cq_bhattacharyya_visibility_bound
#print axioms pseudomode_zero_complex_ghosts
#print axioms quadratic_derivative_truncation_has_ghost
#print axioms spectral_frg_integrating_factor_nonneg
#print axioms cq_pointwise_frequency_schur_tradeoff
#print axioms herglotz_covariant_action_coercive_and_ghost_free

-- 3. Contraction (5 theorems)
#print axioms constructive_banach_cone_fixed_point
#print axioms continuum_limit_herglotz_uv_tail_bound
#print axioms continuum_spectral_nonlinearity_global_lipschitz
#print axioms coupled_rg_relevant_shooting_contraction
#print axioms dmft_frg_banach_iteration_complexity

-- 4. ComplexityDuality (3 theorems)
#print axioms herglotz_impurity_spectral_isomorphism_and_bqp_rank
#print axioms herglotz_cliff_complexity_divergence_and_dark_u1_cure
#print axioms remnant_hilbert_dimension_and_pythons_lunch_dichotomy

-- 5. ReflectionPositivity (8 theorems)
#print axioms herglotz_os_reflection_positivity_and_idg_stelle_violation
#print axioms os_n_point_gram_positivity_hierarchy
#print axioms interacting_herglotz_all_n_os_positivity_and_stability
#print axioms constructive_lve_resolvent_bound_herglotz_vs_ghost
#print axioms interacting_herglotz_nontrivial_s4_connected
#print axioms weak_limit_os_positivity_and_sdiff_inheritance
#print axioms concrete_mathlib_gaussian_measure_os_and_exponential_integrability
#print axioms infinite_dim_mathlib_interacting_gaussian_sobolev_os_measure
