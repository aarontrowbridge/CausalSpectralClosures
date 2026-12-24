# CausalSpectralClosures

**Shared Lean 4 / Mathlib Core Library for Causal Spectral Closures**

`CausalSpectralClosures` is a machine-checked Lean 4 / Mathlib foundational library formalizing the positive **Herglotz–Nevanlinna spectral cone** and its consequences across two research programs:

- **`ImpurityComplexity`** — open quantum impurity dynamics, sectorial bath compression, DMFT self-consistency, and polylogarithmic BQP simulation complexity; and
- **`QuantumGravity`** — Lorentzian Asymptotic Safety, ghost-free covariant actions, and constructive Osterwalder–Schrader (OS) reflection positivity in 4D quantum gravity.

---

## Conceptual Overview

Approximating a causal self-energy or bath hybridization function $\Sigma(z)$ via polynomial / derivative truncations $P_N(z) = a_0 - a_1 z - a_2 z^2 - \dots$ breaks analyticity in the upper half-plane, introduces spurious negative-residue tachyonic or complex-conjugate Lee–Wick ghosts, violates Osterwalder–Schrader reflection positivity, and destabilizes both quantum dynamical simulations and constructive field-theoretic expansions.

**Causal Spectral Closures** replace derivative truncations with finite-rank or continuum positive Herglotz–Nevanlinna representations:

$$
\Sigma(z) = c_0 + \int_0^\infty \frac{\rho(\mu)}{\mu - z}\, d\mu, \qquad \rho(\mu) \ge 0.
$$

Inside this closed convex cone:
1. **Exact Unitarity / Sectorial Window:** Unsubtracted dispersion convergence and positivity jointly single out the exact window $0 \le \eta < 2$ (open window $0 < \eta < 2$ for UV-finite decoherence and covariant action convergence), which is algebraically isomorphic to the open sub-Ohmic / sectorial impurity bath decay window $a = 1 - \eta/2 \in (0, 1)$.
2. **Ghost Freedom & Coercivity:** Every finite $M$-mode causal pseudomode truncation has zero complex ghost poles ($\mathrm{Im}\, D_M(z) \ne 0$ for $\mathrm{Im}\, z \ne 0$) and yields globally coercive covariant kinetic operators with Nevanlinna-inverse positivity.
3. **Constructive Contraction & Complexity:** Positive-cone preservation combines with global $1/a^2$-Lipschitz bounds and Banach fixed-point contraction to yield unique continuum fixed points with $\mathcal{O}(\log(1/\varepsilon))$ iteration complexity and polylogarithmic BQP rank $M = \mathcal{O}((1 - \eta/2)^{-1} \log(T/\varepsilon))$.
4. **Osterwalder–Schrader Reflection Positivity:** Every positive Herglotz closure obeys exact all-$n$-point OS reflection positivity and uniform Loop-Vertex Expansion (LVE) resolvent bounds $\lVert (1 - i\sqrt{\lambda} a)^{-1} \rVert \le 1$, in sharp contrast to both Stelle higher-derivative gravity and entire-function infinite-derivative gravity (IDG).

---

## Module Architecture (28 Machine-Checked Theorems)

All 28 foundational theorems live in `namespace CausalSpectralClosures` and are re-exported by the root module [`CausalSpectralClosures.lean`](CausalSpectralClosures.lean).

| Module | Count | Machine-Checked Theorems | Mathematical Scope |
| :--- | :---: | :--- | :--- |
| [`CausalSpectralClosures/HerglotzCone.lean`](CausalSpectralClosures/HerglotzCone.lean) | 5 | `oehme_zimmermann_positivity_impossible`, `herglotz_window_integrable_iff`, `herglotz_interpolated_spectral_integrable_iff`, `gravitational_positivity_c2_convergent_iff`, `spectral_dimension_uv_to_ir_reduction` | Positivity obstructions ($\eta \ge 0$), exact Herglotz unitarity window ($\eta < 2$), full-line & twice-subtracted dispersion convergence, and $d_s: 4 \to 2$ spectral dimension reduction. |
| [`CausalSpectralClosures/Pseudomodes.lean`](CausalSpectralClosures/Pseudomodes.lean) | 7 | `cq_spectral_schur_tradeoff`, `cq_bhattacharyya_visibility_bound`, `pseudomode_zero_complex_ghosts`, `quadratic_derivative_truncation_has_ghost`, `spectral_frg_integrating_factor_nonneg`, `cq_pointwise_frequency_schur_tradeoff`, `herglotz_covariant_action_coercive_and_ghost_free` | Ghost-free finite pseudomode closures, quadratic derivative-expansion ghost inevitability, covariant Herglotz coercivity & open window $0 < \eta < 2$, spectral Wetterich cone invariance, and non-Markovian CQ Schur/Bhattacharyya bounds. |
| [`CausalSpectralClosures/Contraction.lean`](CausalSpectralClosures/Contraction.lean) | 5 | `constructive_banach_cone_fixed_point`, `continuum_limit_herglotz_uv_tail_bound`, `continuum_spectral_nonlinearity_global_lipschitz`, `coupled_rg_relevant_shooting_contraction`, `dmft_frg_banach_iteration_complexity` | Banach fixed-point existence & geometric rates on closed cones, algebraic UV-tail removal rate $\Lambda^{-(1-\eta/2)}$, global $1/a^2$-Lipschitz bound, coupled RG relevant/irrelevant shooting contraction, and $O(\log(1/\varepsilon))$ DMFT/FRG iteration complexity. |
| [`CausalSpectralClosures/ComplexityDuality.lean`](CausalSpectralClosures/ComplexityDuality.lean) | 3 | `herglotz_impurity_spectral_isomorphism_and_bqp_rank`, `herglotz_cliff_complexity_divergence_and_dark_u1_cure`, `remnant_hilbert_dimension_and_pythons_lunch_dichotomy` | Exact $0 < \eta < 2 \iff 0 < 1 - \eta/2 < 1$ spectral isomorphism, polylogarithmic BQP rank bounds & CPTP contractivity, Herglotz-cliff divergence ($\eta \to 2^-$) & uniform stabilization, and Python's Lunch exponential vs. polynomial decoding dichotomy. |
| [`CausalSpectralClosures/ReflectionPositivity.lean`](CausalSpectralClosures/ReflectionPositivity.lean) | 8 | `herglotz_os_reflection_positivity_and_idg_stelle_violation`, `os_n_point_gram_positivity_hierarchy`, `interacting_herglotz_all_n_os_positivity_and_stability`, `constructive_lve_resolvent_bound_herglotz_vs_ghost`, `interacting_herglotz_nontrivial_s4_connected`, `weak_limit_os_positivity_and_sdiff_inheritance`, `concrete_mathlib_gaussian_measure_os_and_exponential_integrability`, `infinite_dim_mathlib_interacting_gaussian_sobolev_os_measure` | Herglotz OS reflection positivity vs. Stelle (1×1) & IDG (2×2) violations, all-$n$-point Gram positivity, interacting two-sided Jensen stability, uniform LVE resolvent contraction vs. ghost pole breakdown, connected $S_4^{\mathrm{conn}}$ non-triviality, weak-limit OS inheritance, concrete Mathlib `gaussianReal` / `Measure.pi` Bochner exponential integrability and coupled 2-site Fubini OS reflection positivity, and genuine infinite-dimensional Mathlib `Measure.infinitePi` + `Measure.withDensity` interacting Sobolev-supported OS reflection-positive probability measures. |

---

## Verification Status

- **Toolchain:** Lean `v4.37.1` (`leanprover/lean4:v4.37.1`)
- **Mathlib:** `v4.37.1` (pinned in [`lake-manifest.json`](lake-manifest.json))
- **Theorem Coverage:** **28 / 28** theorems machine-checked with **0 errors**, **0 warnings**, and **0 `sorry`**
- **Axiom Audit:** [`Audit.lean`](Audit.lean) verifies via `#print axioms` that every theorem depends strictly on Lean's standard logical foundation (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms and zero `sorryAx`.

---

## Building and Auditing Locally

```bash
# 1. Build the library
lake build

# 2. Run the full 28-theorem axiom audit
lake env lean Audit.lean
```

---

## Using `CausalSpectralClosures` as a Downstream Lake Dependency

To depend on `CausalSpectralClosures` in a downstream Lean 4 project (`ImpurityComplexity`, `QuantumGravity`, etc.), add the following to your `lakefile.lean`:

```lean
require CausalSpectralClosures from git
  "https://github.com/aarontrowbridge/CausalSpectralClosures.git" @ "main"
```

Then import the root library or individual submodules in your Lean files:

```lean
import CausalSpectralClosures
-- or selectively:
import CausalSpectralClosures.HerglotzCone
import CausalSpectralClosures.Pseudomodes
```

---

## Citation

If you use this library in academic or noncommercial research, please cite it using [`CITATION.cff`](CITATION.cff).

---

## Licensing

This repository is licensed under the **PolyForm Noncommercial License 1.0.0** (see [`LICENSE`](LICENSE)).

- **Permitted uses (free of charge):** Academic research, educational use, personal study, and noncommercial research organizations.
- **Commercial licensing:** Commercial use requires a separate commercial license from the copyright holder. For commercial licensing inquiries, please contact **Aaron Trowbridge**.
