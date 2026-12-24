# CausalSpectralClosures

**Machine-checked Lean 4 / Mathlib core for positive Herglotz–Nevanlinna spectral closures.**

`28 / 28` theorems verified · Lean `v4.37.1` · `0` errors · `0` warnings · `0` `sorry` · axioms: `[propext, Classical.choice, Quot.sound]`

Shared formal core powering [`ImpurityComplexity`](https://github.com/aarontrowbridge/ImpurityComplexity) (open quantum impurity dynamics & BQP complexity), [`QuantumGravity`](https://github.com/aarontrowbridge/QuantumGravity) (4D Lorentzian Asymptotic Safety & constructive OS reflection positivity), and the companion [`YangMills`](https://github.com/aarontrowbridge/YangMills) program.

---

## Core Principle

Finite derivative expansions exit the positive Herglotz–Nevanlinna cone, manufacturing negative-residue ghosts in ultraviolet gravity and breaking complete positivity in non-Markovian baths. Closing the self-energy inside the positive cone restores both simultaneously:

$$
\Sigma(z) = c_0 + \int_0^\infty \frac{\rho(\mu)}{\mu - z}\, d\mu, \qquad \rho(\mu) \ge 0.
$$

- **Exact window:** $0 < \eta < 2 \iff 0 < a \equiv 1 - \eta/2 < 1$ (unitarity, UV-finite decoherence, and polylogarithmic BQP pseudomode rank $M = \mathcal{O}(a^{-1}\log(T/\varepsilon))$).
- **Ghost freedom:** $\mathrm{Im}\, D_M(z) \ne 0$ for $\mathrm{Im}\, z \ne 0$ across every finite $M$-mode closure.
- **Constructive closure:** global $1/a^2$-Lipschitz Banach contraction, all-$n$-point Osterwalder–Schrader (OS) reflection positivity, uniform LVE resolvent bounds $\lVert (1 - i\sqrt{\lambda} a)^{-1} \rVert \le 1$, and infinite-dimensional Mathlib `Measure.infinitePi` + `withDensity` interacting measures.

---

## Modules (`namespace CausalSpectralClosures`)

| Module | Proofs | Scope |
| :--- | :---: | :--- |
| [`HerglotzCone.lean`](CausalSpectralClosures/HerglotzCone.lean) | 5 | Positivity obstructions ($\eta \ge 0$), exact window ($\eta < 2$), dispersion convergence, $d_s: 4 \to 2$ flow. |
| [`Pseudomodes.lean`](CausalSpectralClosures/Pseudomodes.lean) | 7 | Zero-ghost pseudomodes, derivative-truncation ghost no-go, covariant coercivity, Wetterich cone invariance, CQ Schur/Bhattacharyya bounds. |
| [`Contraction.lean`](CausalSpectralClosures/Contraction.lean) | 5 | Cone Banach fixed points, UV-tail rate $\Lambda^{-(1-\eta/2)}$, global $1/a^2$-Lipschitz bound, coupled RG shooting, $\mathcal{O}(\log(1/\varepsilon))$ DMFT/FRG complexity. |
| [`ComplexityDuality.lean`](CausalSpectralClosures/ComplexityDuality.lean) | 3 | Gravity–Impurity isomorphism ($0 < \eta < 2 \iff 0 < a < 1$), BQP rank & CPTP contractivity, Herglotz-cliff cure, Python's Lunch dichotomy. |
| [`ReflectionPositivity.lean`](CausalSpectralClosures/ReflectionPositivity.lean) | 8 | Herglotz OS RP vs. Stelle & IDG violations, all-$n$ Gram positivity, LVE contraction, $S_4^{\mathrm{conn}} \ne 0$, Mathlib `gaussianReal`/`Measure.pi`/`Measure.infinitePi` + `withDensity` Sobolev measures. |

Root re-export: [`CausalSpectralClosures.lean`](CausalSpectralClosures.lean) · Automated axiom audit: [`Audit.lean`](Audit.lean).

---

## Verify Locally

```bash
lake build && lake env lean Audit.lean
```

## Downstream Dependency (`lakefile.lean`)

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
- **License:** **PolyForm Noncommercial License 1.0.0** ([`LICENSE`](LICENSE)) — free for academic, educational, and noncommercial research; commercial use requires a separate license from Aaron Trowbridge.
