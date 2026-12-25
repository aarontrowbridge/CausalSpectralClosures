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
# CausalSpectralClosures

A small library of lemmas about positive spectral representations and related inequalities. This
file imports the ten modules:

1. `HerglotzCone`: spectral integrals with power-law densities.
2. `Pseudomodes`: finite positive sums over modes; matrix inequalities.
3. `Contraction`: Banach's fixed point theorem and elementary convergence rates.
4. `ComplexityDuality`: the names mention complexity classes; no such class is defined in the
   statements; not reviewed here.
5. `ReflectionPositivity`: positivity of two-point sums; Gaussian measures on `ℝ` and `ℕ → ℝ`.
6. `SectorialBridge`: integrals for a power-law bath; sums of equal errors.
7. `VolterraStability`: exponentially damped kernels; fixed points of a cubic map.
8. `RicciAndOSCore`: exponential kernels; the Hilbert space of a positive semidefinite form.
9. `YMImpurityBridge`: a function with zero integral takes negative values; factorial bounds.
10. `FourFoldTetrahedron`: two theorems that mostly collect statements of the other modules.

The library does not prove anything about quantum gravity or about the Yang–Mills mass gap. Theorem
names use words from physics for the intended application; the statements are about the numbers,
functions, matrices and measures that appear in them. `docs/WHAT_IS_PROVED.md` lists every theorem
in plain words.
-/
