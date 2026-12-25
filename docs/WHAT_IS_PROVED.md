# What is proved

This file says in plain words what each of the 38 theorems of `CausalSpectralClosures` states. It was
written on 25 December 2026 by reading every statement with its hypotheses, not the names or comments.
The reading was done by an AI system (Claude), not by an outside expert. Five theorems are marked as
not reviewed. If this file and the Lean code disagree, the Lean code is right.

All 38 theorems compile without `sorry` and use only the standard axioms `propext`,
`Classical.choice` and `Quot.sound` ([`Audit.lean`](../Audit.lean)). This means that the proofs are
complete. It does not mean that a theorem says what its name suggests.

**In general.** No statement in this library contains a gauge field, a space-time metric, a lattice
action or a field equation. Words such as *gravity*, *Yang–Mills*, *Ricci*, *DMFT*, *RG* or *duality*
in the names describe the intended application, often by analogy. The names were kept because other
repositories use them.

## Classes

| Class | Meaning | Theorems |
|:---:|---|---:|
| A | A real statement about a mathematical object that is written out in the statement: a spectral integral, a finite sum over modes, a measurement, a Gaussian measure, a Hilbert space | 10 |
| B | A true inequality or lemma from analysis or linear algebra; the physical meaning is only in the name or comment | 18 |
| C | Arithmetic, a tautology, or a short calculation from a definition | 3 |
| D | Conditional: the main content is in the hypotheses, which are named | 2 |
| – | Not reviewed | 5 |

A and B are close. A was used when the object that the name speaks about occurs in the statement, B
when it does not. Where a theorem joins several statements, the class is that of the main one. The
reviewed statements are standard or elementary; no claim of new mathematics is made.

## List

Line numbers refer to the line with the word `theorem`.

### [`HerglotzCone`](../CausalSpectralClosures/HerglotzCone.lean)

| No. | Theorem | Line | What is proved | Class |
|---:|---|---:|---|:---:|
| 1 | `oehme_zimmermann_positivity_impossible` | 38 | If ρ is integrable on (0, ∞), then s · ∫ ρ(μ)/(μ + s) dμ tends to ∫ ρ as s → ∞, so it does not tend to 0 when ∫ ρ > 0. | A |
| 2 | `herglotz_window_integrable_iff` | 88 | For s > 0, the function x^(−1 + η/2)/(x + s) is integrable on (1, ∞) exactly when η < 2. | A |
| 3 | `herglotz_interpolated_spectral_integrable_iff` | 134 | For s > 0, the function (1 + x)^(−1 + η/2)/(x + s) is integrable on (0, ∞) exactly when η < 2. | A |
| 4 | `gravitational_positivity_c2_convergent_iff` | 238 | The power s^(−2 + η₂/2) is integrable on (1, ∞) exactly when η₂ < 2. | B |
| 5 | `spectral_dimension_uv_to_ir_reduction` | 247 | For a given power law P(σ) = C σ^(−d/α), the number −2σP′(σ)/P(σ) is 2d/α; for d = 4 this is 4 if α = 2 and 2 if α = 4. | C |

### [`Pseudomodes`](../CausalSpectralClosures/Pseudomodes.lean)

| No. | Theorem | Line | What is proved | Class |
|---:|---|---:|---|:---:|
| 6 | `cq_spectral_schur_tradeoff` | 52 | If the quadratic-form bound D2 ≥ ¼ C·D0_inv·C† holds (hypothesis `hCP`), the same bound holds after multiplying by any matrix V on the left and V† on the right. | B |
| 7 | `cq_bhattacharyya_visibility_bound` | 89 | For finitely many matrices with ∑ K†K = 1 and two unit vectors, the absolute value of the overlap of the vectors is at most ∑ √(p₀p₁) for the two outcome distributions, and the squared Hellinger distance (with factor ½) is at most 1 minus that absolute value. | A |
| 8 | `pseudomode_zero_complex_ghosts` | 174 | For finitely many modes with weights w ≥ 0 and real positions μ, the function m² − z − c₀ − ∑ w/(μ − z) has imaginary part −Im z · (1 + ∑ w/abs(μ − z)²), so it has no zero off the real axis. | A |
| 9 | `quadratic_derivative_truncation_has_ghost` | 210 | For a₀, a₁, a₂ > 0, the polynomial a₀ − a₁z − a₂z² has a negative real root at which its derivative is positive. | B |
| 10 | `spectral_frg_integrating_factor_nonneg` | 242 | For η < 2, g2 ≥ 0, x > 0 and B ≥ 0 on (0, x), the expression ((2 − η)/2) · g2 · x^(−(1 − η/2)) · ∫₀ˣ y^(−η/2) B(y) dy is nonnegative. | B |
| 11 | `cq_pointwise_frequency_schur_tradeoff` | 258 | If the Hermitian form on ℂ² with diagonal D, Γ and off-diagonal entry (i/2)χ is nonnegative (hypothesis `hPSD`), then ¼ abs(χ)² ≤ D·Γ. | B |
| 12 | `herglotz_covariant_action_coercive_and_ghost_free` | 350 | Three separate facts: for finitely many weights w ≥ 0, not all zero, 0 ≤ ∑ w λ/(λ + μ²) ≤ ∑ w for λ ≥ 0; H(z) = ∑ w z/(μ² − z) and −1/H(z) have positive imaginary part for Im z > 0; and (p²/(p² + s)) s^(−η/2) is integrable on (0, ∞) exactly when 0 < η < 2. | A |

### [`Contraction`](../CausalSpectralClosures/Contraction.lean)

| No. | Theorem | Line | What is proved | Class |
|---:|---|---:|---|:---:|
| 13 | `constructive_banach_cone_fixed_point` | 37 | Banach's fixed point theorem on any complete metric space, with the usual error bound (collected from Mathlib). | B |
| 14 | `continuum_limit_herglotz_uv_tail_bound` | 55 | For η₂ < 2, C ≥ 0 and Λ > 0, the integral of C s^(−2 + η₂/2) over (Λ, ∞) equals C/(1 − η₂/2) · Λ^(−(1 − η₂/2)), which is nonnegative. | B |
| 15 | `continuum_spectral_nonlinearity_global_lipschitz` | 80 | For a > 0, the function σ/(a² + σ²) on σ ≥ 0 lies between 0 and 1/(2a) and is Lipschitz with constant 1/a². | B |
| 16 | `coupled_rg_relevant_shooting_contraction` | 128 | If two numbers obey two coupled linear step inequalities (assumed) with small enough coefficients, their maximum shrinks by a factor q < 1, and d₀ qᴶ → 0. | B |
| 17 | `dmft_frg_banach_iteration_complexity` | 174 | If 0 < q < 1 and n ≥ log(d₀/((1 − q)ε))/log(1/q), then d₀ qⁿ/(1 − q) ≤ ε. | B |

### [`ComplexityDuality`](../CausalSpectralClosures/ComplexityDuality.lean)

| No. | Theorem | Line | What is proved | Class |
|---:|---|---:|---|:---:|
| 18 | `herglotz_impurity_spectral_isomorphism_and_bqp_rank` | 21 | The name mentions complexity classes; no such class is defined in the statement; not reviewed here. | – |
| 19 | `herglotz_cliff_complexity_divergence_and_dark_u1_cure` | 43 | The name mentions complexity classes; no such class is defined in the statement; not reviewed here. | – |
| 20 | `remnant_hilbert_dimension_and_pythons_lunch_dichotomy` | 82 | The name refers to computational complexity; no complexity class is defined in the statement; not reviewed here. | – |

### [`ReflectionPositivity`](../CausalSpectralClosures/ReflectionPositivity.lean)

| No. | Theorem | Line | What is proved | Class |
|---:|---|---:|---|:---:|
| 21 | `herglotz_os_reflection_positivity_and_idg_stelle_violation` | 49 | For S(τ) = ∑ w e^(−ωτ) with finitely many weights w ≥ 0, ∑ cₐ c_b S(τₐ + τ_b) ≥ 0; also 1 − 4/3 < 0 (class C); and the Gaussian e^(−cτ²) fails the matching 2 × 2 determinant condition for τ₁ ≠ τ₂. | A |
| 22 | `os_n_point_gram_positivity_hierarchy` | 110 | In a given real inner product space, ∑ cₐ c_b ⟨vₐ, v_b⟩ = ⟨∑ cₐvₐ, ∑ c_bv_b⟩ ≥ 0. | B |
| 23 | `interacting_herglotz_all_n_os_positivity_and_stability` | 133 | For a finite probability vector p, V ≥ 0 and λ ≥ 0, e^(−λ∑pV) ≤ ∑ p e^(−λV) ≤ 1 (Jensen); also a nonnegative sum of squares, unrelated to p and V, stays nonnegative after division by this number. | B |
| 24 | `constructive_lve_resolvent_bound_herglotz_vs_ghost` | 184 | For real a, the complex number (1 − i√λ a)⁻¹ and its powers have absolute value at most 1; also the real equation 1 + √(λc) σ = 0 has a solution. | B |
| 25 | `interacting_herglotz_nontrivial_s4_connected` | 214 | If three real functions Z, M₂, M₄ have the prescribed values and derivatives at 0, then M₄/Z − 3(M₂/Z)² is 0 at 0 and has derivative −24σ⁸ < 0 there. **Assumed:** `hZ0`, `hM20`, `hM40`, `hZ'`, `hM2'`, `hM4'` (values and derivatives of the three functions). | D |
| 26 | `weak_limit_os_positivity_and_sdiff_inheritance` | 265 | A limit of nonnegative real numbers is nonnegative, and two real sequences whose difference tends to 0 have the same limit; the last conclusion repeats a hypothesis. | B |
| 27 | `concrete_mathlib_gaussian_measure_os_and_exponential_integrability` | 297 | For a centred real Gaussian of variance v, ∫ e^(α abs(h)) ≤ 2e^(α²v/2); and for independent centred Gaussians Z₀, Z₊, Z₋, the last two with equal variance, the expectation of F(Z₀ + Z₊)F(Z₀ + Z₋) is nonnegative if it exists. | A |
| 28 | `infinite_dim_mathlib_interacting_gaussian_sobolev_os_measure` | 403 | For the product Gaussian measure on ℕ → ℝ: ∑ wₙxₙ² is finite almost everywhere if ∑ wₙvₙ < ∞; reweighting by e^(−V) with measurable V ≥ 0 gives a probability measure with 0 < Z ≤ 1; and a bounded reflected product is nonnegative in the mean when the two halves are coupled only through a common boundary variable. | A |

### [`SectorialBridge`](../CausalSpectralClosures/SectorialBridge.lean)

| No. | Theorem | Line | What is proved | Class |
|---:|---|---:|---|:---:|
| 29 | `sub_ohmic_kms_l1_cancellation_and_ir_splitting_bound` | 39 | abs(e^(βx) − 1) ≤ abs(e^(β(x − iγ)) − 1); for 0 < r < 1, ∫₀^∞ ω^(r−1) min(t, 1/ω) dω = t^(1−r)/(r(1 − r)); the exact tail integral of ω^(r−2); and 0 < η < 2 ⇔ 0 < 1 − η/2 < 1 (class C, for an η that occurs nowhere else). | B |
| 30 | `herglotz_comb_norm_vs_l2_amplification_dichotomy` | 164 | N numbers of size at most Ctε/N add up to at most Ctε; 2ᴺδ ≤ ε ⇔ δ ≤ ε/2ᴺ; and 2ᴺδ → ∞ for δ > 0. | C |

### [`VolterraStability`](../CausalSpectralClosures/VolterraStability.lean)

| No. | Theorem | Line | What is proved | Class |
|---:|---|---:|---|:---:|
| 31 | `herglotz_damped_volterra_uniform_in_time_dmft_frg_contraction` | 38 | A measurable kernel K with abs(K(s)) ≤ Ce^(−γs) has ∫₀ᵗ abs(K) ≤ C/γ for every t ≥ 0; for q = C/γ < 1, the geometric series of q converges to 1/(1 − q), and e(n + 1) ≤ q·e(n) + δ implies e(n) ≤ qⁿe(0) + δ/(1 − q). | B |
| 32 | `dmft_spinodal_bifurcation_and_mott_coexistence_threshold` | 131 | A map of ℝ with Lipschitz constant below 1 has at most one fixed point; the map (1 + α)x − x³ has the single fixed point 0 for α ≤ 0 and exactly −√α, 0, √α for α > 0. | B |

### [`RicciAndOSCore`](../CausalSpectralClosures/RicciAndOSCore.lean)

| No. | Theorem | Line | What is proved | Class |
|---:|---|---:|---|:---:|
| 33 | `tri_domain_ricci_curvature_ir_fate_trichotomy` | 299 | If 0 < κ < m then m²/κ² > 1; if α₀, c > 0 then α₀/(1 + ck) → 0 as k → ∞; e⁰ = 1; if h ≥ 2 and x ≥ 0 then h/12 ≥ 1/6 and e^(−hx/12) ≤ 1. | C |
| 34 | `universal_m_channel_schur_os_rp_and_completed_hilbert_core` | 339 | On a finite set, the kernel exp(∑ αₘ aₘ(i) aₘ(j)) with αₘ ≥ 0 is positive semidefinite; and for a symmetric positive semidefinite bilinear form B on a real vector space, the completed quotient by the null vectors is a complete inner product space in which the image of v has squared norm B(v, v). | A |

### [`YMImpurityBridge`](../CausalSpectralClosures/YMImpurityBridge.lean)

| No. | Theorem | Line | What is proved | Class |
|---:|---|---:|---|:---:|
| 35 | `ym_colored_oehme_zimmermann_cptp_nogo_and_gapped_physical_superexp_tails` | 122 | A continuous function on [0, Λ] with integral zero (assumed) that is not identically zero is negative somewhere; (K/e)ᴷ ≤ K!, and hence (g/Δ)ᴷ/K! ≤ exp(−K log(ΔK/(eg))) for positive real numbers Δ, g; and the Hilbert space statement of `RicciAndOSCore` again. | B |
| 36 | `ym_large_nc_narrow_glueball_bqp_threshold_and_tri_domain_complexity_trichotomy` | 191 | The name mentions complexity classes; no such class is defined in the statement; not reviewed here. | – |

### [`FourFoldTetrahedron`](../CausalSpectralClosures/FourFoldTetrahedron.lean)

| No. | Theorem | Line | What is proved | Class |
|---:|---|---:|---|:---:|
| 37 | `four_fold_spectral_cone_ricci_complexity_master_theorem` | 36 | The name mentions complexity classes; no such class is defined in the statement; not reviewed here. | – |
| 38 | `qg_ym_impurity_unified_hilbert_and_volterra_duality` | 266 | If a family of maps T(t) leaves the component along a unit vector Ω alone and shrinks every vector orthogonal to Ω by e^(−Δt), then ⟨φ, T(t)ψ⟩ approaches ⟨φ, Ω⟩⟨Ω, ψ⟩ at rate e^(−Δt); the other parts give an orthonormal pair and repeat statements of other modules. **Assumed:** `hT_gap` (the spectral gap itself), `hT_decomp`, `hgram_lt`, `hq_lt`, and `hZ0` to `hM4'` as in 25. | D |

## The most useful parts

These are clean statements that can be used without any physical interpretation.

- **Hilbert space from a positive semidefinite form** (34, with the definitions `gnsNullSubmodule`,
  `GNSPreHilbert`, `gnsMk`, `gnsInner`, `gnsInnerCore`, `GNSCompletion` and the lemma
  `bilinform_cauchy_schwarz`). Mathlib has a similar route through `SeparationQuotient`.
- **Positive exponential kernels** (34, second part). The related Schur product theorem is in Mathlib
  as `Matrix.PosSemidef.hadamard`.
- **Gaussian measures on sequences** (28): almost sure finiteness of a weighted square sum, reweighting
  by `exp(-V)`, and positivity of a reflected product.
- **No zeros off the real axis** for a finite positive sum over modes (8).
- **Large-s limit and convergence of spectral integrals** (1, 2, 3, and the third part of 12).
- **Overlap of two states and of their outcome distributions** (7).

## Where the name says more than the statement

Most serious first.

- **38** `qg_ym_impurity_unified_hilbert_and_volterra_duality`. The decay is deduced from `hT_gap`, which
  is the spectral gap itself. `T` is an arbitrary family of maps, not the time evolution of a gauge
  theory. No gap is proved and no duality is stated. The blocks labelled YM, QG and impurity share no
  dynamics.
- **33** `tri_domain_ricci_curvature_ir_fate_trichotomy`. There is no manifold and no curvature. The
  statement is a list of facts about real numbers.
- **35** `ym_colored_…_nogo_and_gapped_physical_superexp_tails`. There is no gluon and no quantum channel.
  The sum rule `∫ ρ = 0` is assumed, and `Δ` is any positive number, not a mass gap that was derived.
- **7** `cq_bhattacharyya_visibility_bound`. Because ∑ K†K = 1, the "coherence" in the statement is the
  overlap of the two input states and does not depend on the measurement. The theorem is correct, but
  it does not bound a loss of visibility.
- **12** `herglotz_covariant_action_coercive_and_ghost_free`. There is no action. Coercivity is not
  proved, only `0 ≤ F ≤ ∑ w`.
- **25** `interacting_herglotz_nontrivial_s4_connected`. The moments and their derivatives are assumed.
  There is no interacting field theory.
- **22, 23** `os_n_point_gram_…`, `interacting_herglotz_all_n_…`. There are no n-point functions. The
  first is the positivity of a Gram matrix, the second is Jensen's inequality for a finite sum.
- **30** `herglotz_comb_norm_vs_l2_amplification_dichotomy`. Neither norm is defined.
- **26** `weak_limit_os_positivity_…`. There are no measures and no weak limits, only real sequences.
- **24** `constructive_lve_resolvent_bound_…`. There is no operator and no loop vertex expansion. It is a
  bound for one complex number.
- **31, 32** `herglotz_damped_volterra_…`, `dmft_spinodal_…`. There is no Volterra or DMFT equation. The
  cubic in 32 is the normal form of a pitchfork bifurcation, whereas a spinodal is usually a fold.
- **10, 13, 15, 16, 17**. There is no flow equation, no cone of spectral functions, and no concrete map
  that is shown to be a contraction. In 10, that the expression solves a flow equation is not stated.
- **8** `pseudomode_zero_complex_ghosts`. It covers finitely many modes. Real zeros are not excluded.
- **9** `quadratic_derivative_truncation_has_ghost`. It covers one quadratic with fixed signs, not every
  derivative expansion.
- **1** `oehme_zimmermann_positivity_impossible`. Positivity of ρ is not used. The step to a particular
  theory of gravity is not in the statement.
- **2, 4, 5**. The lower end of the "window" is not in 2, no scattering amplitude is in 4, and no heat
  kernel or flow is in 5.
- **21**. The gravity models in the name are not defined; the second part is `1 − 4/3 < 0`.
- **28**. The weights are arbitrary, so "Sobolev" is one possible reading. `V = 0` is allowed, so the
  measure is not shown to be non-Gaussian.

The comments in the Lean files were corrected at the same time. Earlier versions of these comments, and
of the README, claimed more than the theorems say.
