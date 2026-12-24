module

public import CausalSpectralClosures.HerglotzCone
public import CausalSpectralClosures.Pseudomodes
public import CausalSpectralClosures.Contraction
public import CausalSpectralClosures.ComplexityDuality
public import CausalSpectralClosures.ReflectionPositivity
public import CausalSpectralClosures.SectorialBridge
public import CausalSpectralClosures.VolterraStability
public import CausalSpectralClosures.RicciAndOSCore
public import CausalSpectralClosures.YMImpurityBridge
public import CausalSpectralClosures.FourFoldTetrahedron

/-!
# Causal Spectral Closures: Shared Lean 4 / Mathlib Core

Root module re-exporting all 38 machine-checked foundational theorems of the
`CausalSpectralClosures` framework across ten submodules:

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
6. `CausalSpectralClosures.SectorialBridge` — β-independent KMS denominator cancellation, exact
   sub-Ohmic mixed-kernel splitting and IR/UV polaron decay, equivalence with `0 < η_h < 2`, and
   causal comb-norm stability vs. `2^N` bare `L²` Schmidt amplification.
7. `CausalSpectralClosures.VolterraStability` — Uniform-in-time Herglotz-damped Volterra `L¹` and
   Neumann resolvent contraction bounds, discrete recurrence stability, and DMFT Mott spinodal
   bifurcation / coexistence thresholds.
8. `CausalSpectralClosures.RicciAndOSCore` — Tri-domain Ricci curvature IR-fate trichotomy
   (`Ric < 0`, `Ric = 0`, `Ric > 0`), universal `M`-channel Schur-product OS reflection positivity,
   and canonical completed Mathlib Hilbert space GNS reconstruction `UniformSpace.Completion (V ⧸ N)`.
9. `CausalSpectralClosures.YMImpurityBridge` — Colored single-gluon Oehme–Zimmermann CPTP no-go,
   confined physical mass-gap superexponential excitation tails `e^{-Ω(K ln K)}`, large-`N_c`
   narrow-glueball `prop:boson_hard(c)` smoothness-breaking threshold, and tri-domain complexity
   trichotomy unifying 4D QG, 4D YM, and quantum impurity models.
10. `CausalSpectralClosures.FourFoldTetrahedron` — Four-fold tetrahedron capstone unifying
    positive Herglotz spectral cones, Ricci-curvature IR-fate & complexity trichotomy, zero-cusp
    Brownian pseudomode bridge (`O(ω⁻³)`), and the shared completed Mathlib OS GNS Hilbert space
    with Volterra contraction and Mott spinodal duality across YM, QG, and DMFT.
-/
