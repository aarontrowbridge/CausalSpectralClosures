# CausalSpectralClosures

A small Lean 4 / Mathlib library about positive spectral representations and related inequalities:
sums and integrals of the form

$$
\Sigma(z) = c_0 + \int_0^\infty \frac{\rho(\mu)}{\mu - z} d\mu , \qquad \rho \ge 0 ,
$$

finite versions of them, positive kernels, Gaussian measures, and the Hilbert space that belongs to a
positive semidefinite form.

It contains 38 theorems in ten modules. All compile without `sorry` and use only the standard axioms.
What each of them states, in plain words, is listed in
[`docs/WHAT_IS_PROVED.md`](docs/WHAT_IS_PROVED.md). Please read that list before you rely on a theorem
name.

## What it does not do

- It does not prove anything about quantum gravity or about the Yang–Mills mass gap by itself. No
  gauge field, space-time metric or lattice action is defined here.
- Many theorem names use words from physics, such as *gravity*, *Yang–Mills*, *Ricci* or *duality*.
  They describe the intended application, often by analogy. The statements are about the real
  functions, matrices, sums and measures that appear in them. The names are kept because other code
  uses them.
- Two theorems have their main content in their hypotheses. One of them,
  `qg_ym_impurity_unified_hilbert_and_volterra_duality`, assumes a spectral gap (`hT_gap`); it does
  not prove one.
- Many of the lemmas are elementary, and some restate results of Mathlib in the form needed
  elsewhere.
- The library has not been refereed.

## Modules

| Module | Theorems | Content |
|---|:---:|---|
| [`HerglotzCone`](CausalSpectralClosures/HerglotzCone.lean) | 5 | Large-s limit of ∫ ρ(μ)/(μ + s) dμ; when integrals with power-law densities converge |
| [`Pseudomodes`](CausalSpectralClosures/Pseudomodes.lean) | 7 | Finite positive sums over modes have no zeros off the real axis; inequalities for positive matrices and for measurement outcomes |
| [`Contraction`](CausalSpectralClosures/Contraction.lean) | 5 | Banach's fixed point theorem, elementary Lipschitz and convergence bounds |
| [`ComplexityDuality`](CausalSpectralClosures/ComplexityDuality.lean) | 3 | The names mention complexity classes; no such class is defined in the statements; not reviewed here |
| [`ReflectionPositivity`](CausalSpectralClosures/ReflectionPositivity.lean) | 8 | Positivity of two-point sums; Gaussian measures on ℝ and on sequences, reweighting and reflected products |
| [`SectorialBridge`](CausalSpectralClosures/SectorialBridge.lean) | 2 | Exact integrals of power functions; sums of equal errors |
| [`VolterraStability`](CausalSpectralClosures/VolterraStability.lean) | 2 | Bounds for exponentially damped kernels; fixed points of a cubic map |
| [`RicciAndOSCore`](CausalSpectralClosures/RicciAndOSCore.lean) | 2 | Positive exponential kernels; construction of a Hilbert space from a positive semidefinite form; a list of elementary inequalities |
| [`YMImpurityBridge`](CausalSpectralClosures/YMImpurityBridge.lean) | 2 | A continuous function with integral zero takes negative values; factorial bounds. One theorem not reviewed |
| [`FourFoldTetrahedron`](CausalSpectralClosures/FourFoldTetrahedron.lean) | 2 | Mostly collects statements of the other modules; one conditional theorem. One theorem not reviewed |

## Build and check the axioms

The toolchain is Lean `v4.37.1` with the matching Mathlib.

```bash
lake exe cache get        # download compiled Mathlib files
lake build
lake env lean Audit.lean  # print the axioms of every theorem
```

Each theorem should list no axioms other than `propext`, `Classical.choice` and `Quot.sound`. This
shows that the proofs are complete. It says nothing about what the statements mean.

## Use it in another project

In `lakefile.lean`:

```lean
require CausalSpectralClosures from git
  "https://github.com/aarontrowbridge/CausalSpectralClosures.git" @ "main"
```

For work that has to stay reproducible, replace `"main"` by a commit hash. Then

```lean
import CausalSpectralClosures
```

and open the namespace `CausalSpectralClosures`. The project must use the same Mathlib version.

## AI note

The author is Aaron Trowbridge. The derivations and the Lean code were written with Gemini 4 Neon
(Google) in Antigravity. The review of the statements, the comments in the Lean files, the list in
`docs/` and this README were written with Claude (Anthropic). Lean checks the proofs. It does not
check the interpretation; errors there are possible, and corrections are welcome.

## Citation and licence

See [`CITATION.cff`](CITATION.cff). The licence is the
[PolyForm Noncommercial License 1.0.0](LICENSE): free for noncommercial use, including research and
teaching. Commercial use needs a separate licence.
