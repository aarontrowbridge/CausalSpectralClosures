# CausalSpectralClosures

**Shared Lean 4 / Mathlib Core for Positive Herglotz–Nevanlinna Spectral Closures**

[![Lean 4](https://img.shields.io/badge/Lean%204-38%2F38%20Verified-1B365D.svg)](#modules-namespace-causalspectralclosures)
[![Sorry](https://img.shields.io/badge/sorry-0-0F766E.svg)](#verify-locally)
[![Toolchain](https://img.shields.io/badge/Toolchain-v4.37.1-475569.svg)](lean-toolchain)
[![License](https://img.shields.io/badge/Code-PolyForm%20NC%201.0.0-6D3B8E.svg)](LICENSE)

`38 / 38` Lean 4 theorems verified · `0` errors · `0` warnings · `0` `sorry` · axioms: `[propext, Classical.choice, Quot.sound]`

**Author:** Aaron Trowbridge (Independent Researcher, Brooklyn, NY) · **Suite:** [`ImpurityComplexity`](https://github.com/aarontrowbridge/ImpurityComplexity) ([arXiv:2612.39674](https://arxiv.org/abs/2612.39674)) · [`QuantumGravity`](https://github.com/aarontrowbridge/QuantumGravity) · [`YangMills`](https://github.com/aarontrowbridge/YangMills)

**AI Note:** Built collaboratively with **Gemini 4 Neon** in **Antigravity** across derivations and Lean 4 formalization — every theorem is independently machine-checked by Lean 4 (`0 sorry`).

---

## Core Principle

Finite derivative expansions exit the positive Herglotz–Nevanlinna cone, manufacturing negative-residue ghosts in ultraviolet gravity and breaking complete positivity in non-Markovian baths. Closing the self-energy inside the positive cone restores both simultaneously:

$$
\Sigma(z) = c_0 + \int_0^\infty \frac{\rho(\mu)}{\mu - z} d\mu, \qquad \rho(\mu) \ge 0.
$$

- **Exact window:** For a continuum with UV anomalous dimension $\eta$ ($`G(p^2) \sim (p^2)^{-1 + \eta/2}`$), $`0 < \eta < 2 \iff 0 < a \equiv 1 - \eta/2 < 1`$ (unitarity, UV-finite decoherence, and polylogarithmic BQP pseudomode rank $`M = \mathcal{O}(a^{-1}\log(T/\varepsilon))`$).
- **Ghost freedom:** $`\mathrm{Im} D_M(z) \ne 0`$ for $`\mathrm{Im} z \ne 0`$ across every finite $M$-mode closure.
- **Constructive closure:** global $1/a^2$-Lipschitz Banach contraction, $n$-point Osterwalder–Schrader (OS) reflection positivity for all $n$, uniform LVE resolvent bounds $`\lVert (1 - i\sqrt{\lambda} a)^{-1} \rVert \le 1`$, and infinite-dimensional Mathlib `Measure.infinitePi` + `withDensity` interacting measures.

---

## Modules (`namespace CausalSpectralClosures`)

| Module | Proofs | Scope |
| :--- | :---: | :--- |
| [`HerglotzCone.lean`](CausalSpectralClosures/HerglotzCone.lean) | 5 | Positivity obstructions ($\eta \ge 0$), exact window ($\eta < 2$), dispersion convergence, $d_s: 4 \to 2$ flow. |
| [`Pseudomodes.lean`](CausalSpectralClosures/Pseudomodes.lean) | 7 | Zero-ghost pseudomodes, derivative-truncation ghost no-go, covariant coercivity, Wetterich cone invariance, CQ Schur/Bhattacharyya bounds. |
| [`Contraction.lean`](CausalSpectralClosures/Contraction.lean) | 5 | Cone Banach fixed points, UV-tail rate $`\Lambda^{-(1-\eta/2)}`$, global $1/a^2$-Lipschitz bound, coupled RG shooting, $`\mathcal{O}(\log(1/\varepsilon))`$ DMFT/FRG complexity. |
| [`ComplexityDuality.lean`](CausalSpectralClosures/ComplexityDuality.lean) | 3 | Gravity–Impurity isomorphism ($`0 < \eta < 2 \iff 0 < a < 1`$), BQP rank & CPTP contractivity, Herglotz-cliff cure, Python's Lunch dichotomy. |
| [`ReflectionPositivity.lean`](CausalSpectralClosures/ReflectionPositivity.lean) | 8 | Herglotz OS RP vs. Stelle & IDG violations, $n$-point Gram positivity for all $n$, LVE contraction, $S_4^{\mathrm{conn}} \ne 0$, Mathlib `gaussianReal`/`Measure.pi`/`Measure.infinitePi` + `withDensity` Sobolev measures. |
| [`SectorialBridge.lean`](CausalSpectralClosures/SectorialBridge.lean) | 2 | $\beta$-independent KMS denominator cancellation, sub-Ohmic $`t^{1-r}`$ mixed-kernel integral & IR/UV polaron splitting, QG $`0 < \eta_h < 2 \iff 0 < 1 - \eta_h/2 < 1`$ bridge, causal comb-norm vs. $`L^2`$ amplification dichotomy. |
| [`VolterraStability.lean`](CausalSpectralClosures/VolterraStability.lean) | 2 | Volterra $`L^1`$ / Neumann resolvent contraction uniform in $t$ (eliminating $`\exp(O(t_*^2 t^2))`$ blowup), sharp contraction uniqueness vs. Mott spinodal bifurcation & coexistence normal form. |
| [`RicciAndOSCore.lean`](CausalSpectralClosures/RicciAndOSCore.lean) | 2 | Unified $`\mathrm{Ric} < 0 / = 0 / > 0`$ IR-fate trichotomy (4D QG, $U(1)$, 4D YM), reusable $M$-channel Schur-product OS RP induction, and completed Mathlib `UniformSpace.Completion` GNS Hilbert space core. |
| [`YMImpurityBridge.lean`](CausalSpectralClosures/YMImpurityBridge.lean) | 2 | Colored gluon Oehme–Zimmermann CPTP no-go, confined mass-gap superexponential excitation tails ($`e^{-\Omega(K\ln K)}`$), large $`N_c`$ narrow-glueball `prop:boson_hard(c)` BQP threshold ($`\gamma \sim 1/N_c^2`$), and tri-domain complexity trichotomy. |
| [`FourFoldTetrahedron.lean`](CausalSpectralClosures/FourFoldTetrahedron.lean) | 2 | Capstone `#37` (`four_fold_spectral_cone_ricci_complexity_master_theorem`) & `#38` (`qg_ym_impurity_unified_hilbert_and_volterra_duality`): unifies Herglotz → OS RP Gram factorization, `Ric > 0 / < 0 / = 0` complexity trichotomy, zero-cusp Brownian pseudomodes (`J_B(0) = 0`, `O(ω⁻³)`), completed OS GNS Hilbert core, and Herglotz-damped Volterra stability across Condensed Matter, QG, QFT, and Complexity. |

Root re-export: [`CausalSpectralClosures.lean`](CausalSpectralClosures.lean) · Automated axiom audit: [`Audit.lean`](Audit.lean).

---

## Verify Locally

```bash
lake build && lake env lean Audit.lean
```

### Downstream Dependency (`lakefile.lean`)

```lean
require CausalSpectralClosures from git
  "https://github.com/aarontrowbridge/CausalSpectralClosures.git" @ "main"
```

```lean
import CausalSpectralClosures
```

---

## Citation & License

- **Cite:** [`CITATION.cff`](CITATION.cff)
- **License:** **PolyForm Noncommercial License 1.0.0** ([`LICENSE`](LICENSE)) — free for academic, educational, and noncommercial research; commercial use requires a separate license.
