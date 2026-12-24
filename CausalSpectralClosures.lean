module

public import CausalSpectralClosures.HerglotzCone
public import CausalSpectralClosures.Pseudomodes
public import CausalSpectralClosures.Contraction
public import CausalSpectralClosures.ComplexityDuality
public import CausalSpectralClosures.ReflectionPositivity

/-!
# Causal Spectral Closures: Shared Lean 4 / Mathlib Core

Root module re-exporting all 28 machine-checked foundational theorems of the
`CausalSpectralClosures` framework across five submodules:

1. `CausalSpectralClosures.HerglotzCone` — Positivity obstructions, exact Herglotz unitarity
   windows (`0 ≤ η < 2` / `0 < η < 2`), dispersion convergence, and dynamical dimensional reduction.
2. `CausalSpectralClosures.Pseudomodes` — Ghost-free causal pseudomode closures, derivative-expansion
   ghost inevitability, covariant action coercivity, and non-Markovian CQ Schur/visibility bounds.
3. `CausalSpectralClosures.Contraction` — Constructive Banach fixed points on closed cones, UV-tail
   removal rates, continuum global Lipschitz bounds, coupled RG shooting, and `O(log(1/ε))` iteration complexity.
4. `CausalSpectralClosures.ComplexityDuality` — Herglotz–impurity spectral isomorphism, BQP polylogarithmic
   rank bounds, Herglotz-cliff divergence & stabilization, and Python's Lunch complexity dichotomy.
5. `CausalSpectralClosures.ReflectionPositivity` — Osterwalder–Schrader reflection positivity vs.
   Stelle/IDG violations, all-`n`-point Gram positivity, interacting stability, constructive LVE resolvent
   bounds, connected 4-point non-triviality, weak-limit OS inheritance, and concrete finite- and
   infinite-dimensional Mathlib `gaussianReal` / `Measure.infinitePi` / `Measure.withDensity`
   Sobolev and coupled Fubini OS reflection positivity measures.
-/
