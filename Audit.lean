import CausalSpectralClosures

/-!
Axiom check for `CausalSpectralClosures`: run `lake env lean Audit.lean`.
Expected output: each of the 38 theorems depends on no axioms other than `propext`,
`Classical.choice` and `Quot.sound` (in particular not on `sorryAx`).

This shows that the proofs are complete. It says nothing about what the statements mean; for that
see `docs/WHAT_IS_PROVED.md`.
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

-- 6. SectorialBridge (2 theorems)
#print axioms sub_ohmic_kms_l1_cancellation_and_ir_splitting_bound
#print axioms herglotz_comb_norm_vs_l2_amplification_dichotomy

-- 7. VolterraStability (2 theorems)
#print axioms herglotz_damped_volterra_uniform_in_time_dmft_frg_contraction
#print axioms dmft_spinodal_bifurcation_and_mott_coexistence_threshold

-- 8. RicciAndOSCore (2 theorems)
#print axioms tri_domain_ricci_curvature_ir_fate_trichotomy
#print axioms universal_m_channel_schur_os_rp_and_completed_hilbert_core

-- 9. YMImpurityBridge (2 theorems)
#print axioms ym_colored_oehme_zimmermann_cptp_nogo_and_gapped_physical_superexp_tails
#print axioms ym_large_nc_narrow_glueball_bqp_threshold_and_tri_domain_complexity_trichotomy

-- 10. FourFoldTetrahedron (2 theorems)
#print axioms four_fold_spectral_cone_ricci_complexity_master_theorem
#print axioms qg_ym_impurity_unified_hilbert_and_volterra_duality
