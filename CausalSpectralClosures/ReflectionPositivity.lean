module

public import Mathlib

set_option autoImplicit false

/-!
# Osterwalder–Schrader Reflection Positivity & Constructive LVE Bounds

Foundational theorems governing Euclidean Osterwalder–Schrader reflection positivity,
Hilbert-space reconstruction, interacting non-perturbative stability, and Loop-Vertex
Expansion (LVE) resolvent control for positive Herglotz closures:
1. `herglotz_os_reflection_positivity_and_idg_stelle_violation`: Exact OS positivity for
   every finite Herglotz closure vs. strict 1×1 Stelle and 2×2 entire-IDG violations.
2. `os_n_point_gram_positivity_hierarchy`: All-`n`-point reflection Gram positivity
   `∑ c_a c_b ⟪v_a, v_b⟫ = ‖∑ c_a v_a‖² ≥ 0`.
3. `interacting_herglotz_all_n_os_positivity_and_stability`: Two-sided Jensen stability
   `0 < exp(-λ E[V]) ≤ Z(λ) ≤ 1` and all-`n` interacting OS positivity.
4. `constructive_lve_resolvent_bound_herglotz_vs_ghost`: Uniform LVE resolvent contraction
   `‖(1 - i √λ a)⁻¹‖ ≤ 1` for Herglotz vs. real-axis ghost pole breakdown.
5. `interacting_herglotz_nontrivial_s4_connected`: Non-triviality `u₄'(0) = -24 σ⁸ < 0`
   of the connected 4-point Schwinger function.
6. `weak_limit_os_positivity_and_sdiff_inheritance`: Weak-limit closure of OS positivity
   and invariance inheritance across asymptotically equivalent measures.
7. `concrete_mathlib_gaussian_measure_os_and_exponential_integrability`: Concrete Mathlib
   `ProbabilityTheory.gaussianReal` / `MeasureTheory.Measure.pi` Bochner exponential
   integrability (`∫ exp(α|h|) dμ ≤ 2 exp(α² v/2)`) and coupled 2-site Fubini OS
   reflection positivity (`0 ≤ ∫ F(Z₀ + Z₊) F(Z₀ + Z₋) d(μ₀ ⊗ μ₁ ⊗ μ₁)`).
8. `infinite_dim_mathlib_interacting_gaussian_sobolev_os_measure`: Genuine infinite-dimensional
   Borel probability measures on `ℕ → ℝ` via Mathlib's `Measure.infinitePi` and
   `Measure.withDensity`, with a.e. weighted Sobolev `H^{-s}` support via Tonelli,
   unconditional interacting partition function bounds `0 < Z ≤ 1 < ⊤`, and interacting
   infinite-dimensional coupled Fubini OS reflection positivity.
-/

@[expose] public section

namespace CausalSpectralClosures

open Complex BigOperators Filter Topology

/-- **Constructive Osterwalder–Schrader Reflection Positivity & Violation by Stelle & IDG:**
    1. Every finite-rank causal Herglotz closure `S₂(τ) = ∑ w_k e^{-ω_k τ}` (`w_k ≥ 0`) satisfies
       exact Osterwalder–Schrader reflection positivity `∑_{a,b} c_a c_b S₂(τ_a + τ_b) ≥ 0`
       for arbitrary test vectors `c_a` and Euclidean times `τ_a`.
    2. Stelle higher-derivative gravity (`e^{-ω₀ τ} - (4/3) e^{-ω_g τ}`) violates 1×1 OS positivity.
    3. Entire-function non-local IDG (`e^{-c τ²}`) violates the 2×2 OS reflection determinant
       strictly for every pair of distinct Euclidean times `τ₁ ≠ τ₂`. -/
theorem herglotz_os_reflection_positivity_and_idg_stelle_violation
    {M N : ℕ} (w ω : Fin M → ℝ) (hw : ∀ k, 0 ≤ w k)
    (c τ : Fin N → ℝ)
    {ω0 ωg : ℝ}
    {c_idg τ1 τ2 : ℝ} (hc : 0 < c_idg) (hτ_ne : τ1 ≠ τ2) :
    0 ≤ ∑ a : Fin N, ∑ b : Fin N, c a * c b * (∑ k : Fin M, w k * Real.exp (-(ω k * (τ a + τ b)))) ∧
    Real.exp (-(ω0 * 0)) - (4 / 3 : ℝ) * Real.exp (-(ωg * 0)) < 0 ∧
    Real.exp (-(c_idg * (2 * τ1) ^ 2)) * Real.exp (-(c_idg * (2 * τ2) ^ 2)) -
      (Real.exp (-(c_idg * (τ1 + τ2) ^ 2))) ^ 2 < 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have hrew :
        (∑ a : Fin N, ∑ b : Fin N, c a * c b * (∑ k : Fin M, w k * Real.exp (-(ω k * (τ a + τ b))))) =
        ∑ k : Fin M, w k * (∑ a : Fin N, c a * Real.exp (-(ω k * τ a))) ^ 2 := by
      calc
        ∑ a : Fin N, ∑ b : Fin N, c a * c b * (∑ k : Fin M, w k * Real.exp (-(ω k * (τ a + τ b))))
            = ∑ a : Fin N, ∑ b : Fin N, ∑ k : Fin M,
                c a * c b * (w k * Real.exp (-(ω k * (τ a + τ b)))) := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.mul_sum]
        _ = ∑ a : Fin N, ∑ k : Fin M, ∑ b : Fin N,
                c a * c b * (w k * Real.exp (-(ω k * (τ a + τ b)))) := by
              refine Finset.sum_congr rfl fun a _ => ?_
              exact Finset.sum_comm
        _ = ∑ k : Fin M, ∑ a : Fin N, ∑ b : Fin N,
                c a * c b * (w k * Real.exp (-(ω k * (τ a + τ b)))) := by
              exact Finset.sum_comm
        _ = ∑ k : Fin M, w k * (∑ a : Fin N, c a * Real.exp (-(ω k * τ a))) ^ 2 := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [sq, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ => ?_
              have hexp : Real.exp (-(ω k * (τ a + τ b))) =
                  Real.exp (-(ω k * τ a)) * Real.exp (-(ω k * τ b)) := by
                rw [← Real.exp_add]
                congr 1; ring
              rw [hexp]; ring
    rw [hrew]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hw k) (sq_nonneg _)
  · simp; norm_num
  · have h1 : Real.exp (-(c_idg * (2 * τ1) ^ 2)) * Real.exp (-(c_idg * (2 * τ2) ^ 2)) =
        Real.exp (-(4 * c_idg * (τ1 ^ 2 + τ2 ^ 2))) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : (Real.exp (-(c_idg * (τ1 + τ2) ^ 2))) ^ 2 =
        Real.exp (-(2 * c_idg * (τ1 + τ2) ^ 2)) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [h1, h2]
    have hdiff_ne : τ1 - τ2 ≠ 0 := sub_ne_zero.mpr hτ_ne
    have hsq_pos : 0 < (τ1 - τ2) ^ 2 := sq_pos_of_ne_zero hdiff_ne
    have hexp_lt : -(4 * c_idg * (τ1 ^ 2 + τ2 ^ 2)) < -(2 * c_idg * (τ1 + τ2) ^ 2) := by
      have hid : -(2 * c_idg * (τ1 + τ2) ^ 2) - -(4 * c_idg * (τ1 ^ 2 + τ2 ^ 2)) =
          2 * c_idg * (τ1 - τ2) ^ 2 := by ring
      have hpos : 0 < 2 * c_idg * (τ1 - τ2) ^ 2 := by positivity
      linarith
    have hlt := Real.exp_lt_exp.mpr hexp_lt
    linarith

/-- **All-`n`-Point Osterwalder–Schrader Reflection Gram Positivity:**
    In any real inner-product / Hilbert space `H` reconstructed from OS reflection positivity,
    the `2n`-point reflection form `∑_{a,b} c_a c_b ⟪v_a, v_b⟫` equals `‖∑_a c_a • v_a‖² ≥ 0`
    for arbitrary `n`-point time-ordered states `v_a ∈ H` and test amplitudes `c_a ∈ ℝ`. -/
theorem os_n_point_gram_positivity_hierarchy
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {N : ℕ} (v : Fin N → H) (c : Fin N → ℝ) :
    (∑ a : Fin N, ∑ b : Fin N, c a * c b * @inner ℝ H _ (v a) (v b)) =
      @inner ℝ H _ (∑ a : Fin N, c a • v a) (∑ b : Fin N, c b • v b) ∧
    0 ≤ ∑ a : Fin N, ∑ b : Fin N, c a * c b * @inner ℝ H _ (v a) (v b) := by
  have heq : (∑ a : Fin N, ∑ b : Fin N, c a * c b * @inner ℝ H _ (v a) (v b)) =
      @inner ℝ H _ (∑ a : Fin N, c a • v a) (∑ b : Fin N, c b • v b) := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [inner_smul_left, inner_smul_right]
    simp [mul_assoc]
  refine ⟨heq, ?_⟩
  rw [heq]
  exact real_inner_self_nonneg

/-- **Glimm–Jaffe Interacting OS Reflection Positivity & Non-Perturbative Stability:**
    For any normalized OS-positive probability weights `p_i ≥ 0` (`∑ p_i = 1`), non-negative
    local interaction `V_i ≥ 0`, and coupling `λ ≥ 0`, the non-perturbative partition function
    `Z(λ) = ∑ p_i exp(-λ V_i)` obeys the exact two-sided Jensen stability bound
    `0 < exp(-λ E[V]) ≤ Z(λ) ≤ 1`, and the normalized interacting `τ = 0`-factorized
    OS expectation `(∑ w_k (A F)_k²) / Z(λ) ≥ 0` holds to all orders `n ≥ 1`. -/
theorem interacting_herglotz_all_n_os_positivity_and_stability
    {N : ℕ} (p V : Fin N → ℝ) (hp : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin N, p i = 1)
    (hV : ∀ i, 0 ≤ V i) {lam : ℝ} (hlam : 0 ≤ lam)
    {M : ℕ} (w : Fin M → ℝ) (hw : ∀ k, 0 ≤ w k) (AF : Fin M → ℝ) :
    let Z : ℝ := ∑ i : Fin N, p i * Real.exp (-(lam * V i))
    0 < Real.exp (-(lam * ∑ i : Fin N, p i * V i)) ∧
    Real.exp (-(lam * ∑ i : Fin N, p i * V i)) ≤ Z ∧
    Z ≤ 1 ∧
    0 ≤ (∑ k : Fin M, w k * (AF k) ^ 2) / Z := by
  intro Z
  have hexp_pos : 0 < Real.exp (-(lam * ∑ i : Fin N, p i * V i)) := Real.exp_pos _
  have hjensen : Real.exp (-(lam * ∑ i : Fin N, p i * V i)) ≤ Z := by
    let μ : ℝ := -(lam * ∑ i : Fin N, p i * V i)
    have hsum_step : ∑ i : Fin N, p i * (1 + (-(lam * V i) - μ)) ≤
        ∑ i : Fin N, p i * Real.exp (-(lam * V i) - μ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h1 := Real.add_one_le_exp (-(lam * V i) - μ)
      exact mul_le_mul_of_nonneg_left (by linarith) (hp i)
    have hlhs : ∑ i : Fin N, p i * (1 + (-(lam * V i) - μ)) = 1 := by
      calc ∑ i : Fin N, p i * (1 + (-(lam * V i) - μ))
          = (∑ i : Fin N, p i) - lam * (∑ i : Fin N, p i * V i) - μ * (∑ i : Fin N, p i) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            ring
        _ = 1 - lam * (∑ i : Fin N, p i * V i) - μ * 1 := by rw [hp_sum]
        _ = 1 := by dsimp only [μ]; ring
    have hrhs : ∑ i : Fin N, p i * Real.exp (-(lam * V i) - μ) = Z / Real.exp μ := by
      dsimp only [Z]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.exp_sub, mul_div_assoc]
    rw [hlhs, hrhs, one_le_div (Real.exp_pos μ)] at hsum_step
    exact hsum_step
  have hZ_le_one : Z ≤ 1 := by
    dsimp only [Z]
    calc ∑ i : Fin N, p i * Real.exp (-(lam * V i))
        ≤ ∑ i : Fin N, p i * 1 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hle1 : Real.exp (-(lam * V i)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [hV i])
          exact mul_le_mul_of_nonneg_left hle1 (hp i)
      _ = 1 := by simp [hp_sum]
  have hZ_pos : 0 < Z := lt_of_lt_of_le hexp_pos hjensen
  have hos : 0 ≤ (∑ k : Fin M, w k * (AF k) ^ 2) / Z :=
    div_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (hw k) (sq_nonneg _)) hZ_pos.le
  exact ⟨hexp_pos, hjensen, hZ_le_one, hos⟩

/-- **Constructive Loop-Vertex Expansion (LVE) Resolvent Bound vs. Ghost Breakdown:**
    1. For any positive Herglotz covariance (`a ∈ ℝ`), the Rivasseau LVE resolvent
       `(1 - i √λ a)⁻¹` satisfies `‖(1 - i √λ a)⁻¹‖ ≤ 1` and `‖((1 - i √λ a)⁻¹)^n‖ ≤ 1`
       uniformly for all `λ > 0`, `a ∈ ℝ`, `n ∈ ℕ`.
    2. For a negative-eigenvalue Stelle ghost (`c_ghost > 0`), the LVE denominator
       `1 + √(λ c_ghost) σ` vanishes at the real auxiliary field `σ_* = -1 / √(λ c_ghost)`. -/
theorem constructive_lve_resolvent_bound_herglotz_vs_ghost
    {lam a c_ghost : ℝ} (hlam : 0 < lam) (hc : 0 < c_ghost) (n : ℕ) :
    ‖((1 : ℂ) - Complex.I * ((Real.sqrt lam * a : ℝ) : ℂ))⁻¹‖ ≤ 1 ∧
    ‖(((1 : ℂ) - Complex.I * ((Real.sqrt lam * a : ℝ) : ℂ))⁻¹) ^ n‖ ≤ 1 ∧
    ∃ σ_star : ℝ, 1 + Real.sqrt (lam * c_ghost) * σ_star = 0 := by
  let z : ℂ := (1 : ℂ) - Complex.I * ((Real.sqrt lam * a : ℝ) : ℂ)
  have hre : z.re = 1 := by
    dsimp only [z]
    simp
  have hnorm_ge : 1 ≤ ‖z‖ := by
    have h1 := Complex.abs_re_le_norm z
    rw [hre, abs_one] at h1
    exact h1
  have hinv_le : ‖z⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ hnorm_ge
  have hpow_le : ‖(z⁻¹) ^ n‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hinv_le
  refine ⟨hinv_le, hpow_le, -(1 / Real.sqrt (lam * c_ghost)), ?_⟩
  have hrad : 0 < Real.sqrt (lam * c_ghost) := Real.sqrt_pos.mpr (mul_pos hlam hc)
  have hne : Real.sqrt (lam * c_ghost) ≠ 0 := ne_of_gt hrad
  field_simp [hne]
  ring

/-- **Non-Triviality of the Interacting Herglotz 4-Point Connected Schwinger Function:**
    For any smooth family of interacting moments `Z(λ), M₂(λ), M₄(λ)` matching Gaussian moments
    at `λ = 0` (`Z(0) = 1, M₂(0) = σ², M₄(0) = 3 σ⁴`) with exact quartic derivatives
    `Z'(0) = -3 σ⁴`, `M₂'(0) = -15 σ⁶`, `M₄'(0) = -105 σ⁸`, the connected 4-point Schwinger
    function `u₄(λ) = M₄(λ)/Z(λ) - 3 (M₂(λ)/Z(λ))²` satisfies `u₄(0) = 0` and exact tree-level
    derivative `u₄'(0) = -24 σ⁸ < 0` for every `σ > 0`. -/
theorem interacting_herglotz_nontrivial_s4_connected
    {σ : ℝ} (hσ : 0 < σ)
    (Z M2 M4 : ℝ → ℝ)
    (hZ0 : Z 0 = 1) (hM20 : M2 0 = σ ^ 2) (hM40 : M4 0 = 3 * σ ^ 4)
    (hZ' : HasDerivAt Z (-3 * σ ^ 4) 0)
    (hM2' : HasDerivAt M2 (-15 * σ ^ 6) 0)
    (hM4' : HasDerivAt M4 (-105 * σ ^ 8) 0) :
    let u4 : ℝ → ℝ := fun l => M4 l / Z l - 3 * (M2 l / Z l) ^ 2
    u4 0 = 0 ∧ HasDerivAt u4 (-24 * σ ^ 8) 0 ∧ (-24 * σ ^ 8 < 0) := by
  intro u4
  have hu0 : u4 0 = 0 := by
    dsimp only [u4]
    rw [hZ0, hM20, hM40]
    ring
  have hZne : Z 0 ≠ 0 := by rw [hZ0]; norm_num
  have hq4 : HasDerivAt (fun l => M4 l / Z l) (-96 * σ ^ 8) 0 := by
    have h := hM4'.div hZ' hZne
    have hs : (-105 * σ ^ 8 * Z 0 - M4 0 * (-3 * σ ^ 4)) / Z 0 ^ 2 = -96 * σ ^ 8 := by
      rw [hZ0, hM40]; ring
    rw [hs] at h; exact h
  have hq2 : HasDerivAt (fun l => M2 l / Z l) (-12 * σ ^ 6) 0 := by
    have h := hM2'.div hZ' hZne
    have hs : (-15 * σ ^ 6 * Z 0 - M2 0 * (-3 * σ ^ 4)) / Z 0 ^ 2 = -12 * σ ^ 6 := by
      rw [hZ0, hM20]; ring
    rw [hs] at h; exact h
  have hq2_sq : HasDerivAt (fun l => (M2 l / Z l) ^ 2) (-24 * σ ^ 8) 0 := by
    have h : HasDerivAt (fun l => (M2 l / Z l) ^ 2) (2 * (M2 0 / Z 0) ^ (2 - 1) * (-12 * σ ^ 6)) 0 :=
      hq2.pow 2
    have hs : 2 * (M2 0 / Z 0) ^ (2 - 1) * (-12 * σ ^ 6) = -24 * σ ^ 8 := by
      rw [hZ0, hM20]; norm_num; ring
    rw [hs] at h; exact h
  have h3q2 : HasDerivAt (fun l => 3 * (M2 l / Z l) ^ 2) (-72 * σ ^ 8) 0 := by
    have h := hq2_sq.const_mul 3
    have hs : 3 * (-24 * σ ^ 8) = -72 * σ ^ 8 := by ring
    rw [hs] at h; exact h
  have hdu4 : HasDerivAt u4 (-24 * σ ^ 8) 0 := by
    have h := hq4.sub h3q2
    have hs : -96 * σ ^ 8 - (-72 * σ ^ 8) = -24 * σ ^ 8 := by ring
    rw [hs] at h; exact h
  have hneg : -24 * σ ^ 8 < 0 := by
    have h8 : 0 < σ ^ 8 := pow_pos hσ 8
    linarith
  exact ⟨hu0, hdu4, hneg⟩

/-- **Weak-Limit OS Reflection Positivity & Symmetry Inheritance:**
    1. Weak-limit closure of Osterwalder–Schrader reflection positivity: any convergent sequence
       `R_J → R_∞` with `R_J ≥ 0` at every scale `J` satisfies `R_∞ ≥ 0`.
    2. Simultaneous OS + invariance inheritance across asymptotically equivalent measures:
       if `E_HC J ≥ 0`, `E_HC J → E_inf`, `|E_FMR J - E_HC J| → 0`, and `Δ_mSTI J → 0`, then
       `E_FMR J → E_inf`, `0 ≤ E_inf`, and `Δ_mSTI J → 0`. -/
theorem weak_limit_os_positivity_and_sdiff_inheritance
    (R_J E_HC E_FMR Δ_mSTI : ℕ → ℝ) (R_inf E_inf : ℝ)
    (hR_nn : ∀ J : ℕ, 0 ≤ R_J J)
    (hR_tend : Filter.Tendsto R_J Filter.atTop (nhds R_inf))
    (hHC_nn : ∀ J : ℕ, 0 ≤ E_HC J)
    (hHC_tend : Filter.Tendsto E_HC Filter.atTop (nhds E_inf))
    (hequiv : Filter.Tendsto (fun J : ℕ => |E_FMR J - E_HC J|) Filter.atTop (nhds 0))
    (hmsti : Filter.Tendsto Δ_mSTI Filter.atTop (nhds 0)) :
    0 ≤ R_inf ∧
    (Filter.Tendsto E_FMR Filter.atTop (nhds E_inf) ∧
      0 ≤ E_inf ∧
      Filter.Tendsto Δ_mSTI Filter.atTop (nhds 0)) := by
  have hR_inf : 0 ≤ R_inf := ge_of_tendsto hR_tend (Filter.Eventually.of_forall hR_nn)
  have hE_inf : 0 ≤ E_inf := ge_of_tendsto hHC_tend (Filter.Eventually.of_forall hHC_nn)
  have hdiff : Filter.Tendsto (fun J : ℕ => E_FMR J - E_HC J) Filter.atTop (nhds 0) :=
    squeeze_zero_norm (fun J => by rw [Real.norm_eq_abs]) hequiv
  have hFMR : Filter.Tendsto E_FMR Filter.atTop (nhds E_inf) := by
    have hsum := hdiff.add hHC_tend
    simpa [sub_add_cancel, zero_add] using hsum
  exact ⟨hR_inf, hFMR, hE_inf, hmsti⟩

open MeasureTheory in
/-- Concrete Mathlib `MeasureTheory.Measure` instantiation on `ProbabilityTheory.gaussianReal`
    and `MeasureTheory.Measure.pi`:
    1. `IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 v)` for all `v : NNReal`.
    2. Bochner exponential integrability:
       `∫ h, exp (α * |h|) ∂(gaussianReal 0 v) ≤ 2 * exp (α² * v / 2)`.
    3. Coupled 2-site Lebesgue–Bochner Osterwalder–Schrader reflection positivity:
       for coupled positive- and negative-time Gaussian fields `(h₊, h₋) = (Z₀ + Z₊, Z₀ + Z₋)` with
       non-negative Herglotz cross-covariance `Cov(h₊, h₋) = v₀ ≥ 0` and variance `v₀ + v₁`,
       `0 ≤ ∫ F(Z₀ + Z₊) * F(Z₀ + Z₋) ∂(μ₀ × (μ₁ × μ₁))` by Fubini factorization.
    4. Concrete `N`-site cylinder product probability measure `Measure.pi`. -/
theorem concrete_mathlib_gaussian_measure_os_and_exponential_integrability :
    (∀ v : NNReal, MeasureTheory.IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 v)) ∧
    (∀ (v : NNReal) (α : ℝ),
      MeasureTheory.Integrable (fun h : ℝ => Real.exp (α * |h|))
        (ProbabilityTheory.gaussianReal 0 v) ∧
      (∫ h : ℝ, Real.exp (α * |h|) ∂(ProbabilityTheory.gaussianReal 0 v)) ≤
        2 * Real.exp (α ^ 2 * (v : ℝ) / 2)) ∧
    (∀ (v₀ v₁ : NNReal) (F : ℝ → ℝ),
      MeasureTheory.Integrable
        (fun p : ℝ × (ℝ × ℝ) => F (p.1 + p.2.1) * F (p.1 + p.2.2))
        ((ProbabilityTheory.gaussianReal 0 v₀).prod
          ((ProbabilityTheory.gaussianReal 0 v₁).prod (ProbabilityTheory.gaussianReal 0 v₁))) →
      0 ≤ ∫ p : ℝ × (ℝ × ℝ), F (p.1 + p.2.1) * F (p.1 + p.2.2)
            ∂((ProbabilityTheory.gaussianReal 0 v₀).prod
              ((ProbabilityTheory.gaussianReal 0 v₁).prod
                (ProbabilityTheory.gaussianReal 0 v₁)))) ∧
    (∀ (v : NNReal) (N : ℕ),
      MeasureTheory.IsProbabilityMeasure
        (MeasureTheory.Measure.pi (fun _ : Fin N => ProbabilityTheory.gaussianReal 0 v))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v
    infer_instance
  · intro v α
    have h_pos : MeasureTheory.Integrable (fun h : ℝ => Real.exp (α * h))
        (ProbabilityTheory.gaussianReal 0 v) :=
      ProbabilityTheory.integrable_exp_mul_gaussianReal α
    have h_neg : MeasureTheory.Integrable (fun h : ℝ => Real.exp (-α * h))
        (ProbabilityTheory.gaussianReal 0 v) :=
      ProbabilityTheory.integrable_exp_mul_gaussianReal (-α)
    have h_sum : MeasureTheory.Integrable (fun h : ℝ => Real.exp (α * h) + Real.exp (-α * h))
        (ProbabilityTheory.gaussianReal 0 v) :=
      h_pos.add h_neg
    have h_le : ∀ h : ℝ, Real.exp (α * |h|) ≤ Real.exp (α * h) + Real.exp (-α * h) := by
      intro h
      rcases le_or_gt 0 h with hh | hh
      · rw [abs_of_nonneg hh]
        linarith [Real.exp_pos (-α * h)]
      · rw [abs_of_neg hh]
        have harg : α * -h = -α * h := by ring
        rw [harg]
        linarith [Real.exp_pos (α * h)]
    have h_abs_int : MeasureTheory.Integrable (fun h : ℝ => Real.exp (α * |h|))
        (ProbabilityTheory.gaussianReal 0 v) := by
      refine h_sum.mono'
        (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun h => ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact h_le h
    have hint_pos :
        (∫ h : ℝ, Real.exp (α * h) ∂(ProbabilityTheory.gaussianReal 0 v)) =
          Real.exp (α ^ 2 * (v : ℝ) / 2) := by
      have hmgf := congrFun (ProbabilityTheory.mgf_fun_id_gaussianReal (μ := (0 : ℝ)) (v := v)) α
      simp only [ProbabilityTheory.mgf] at hmgf
      rw [hmgf]
      congr 1
      ring
    have hint_neg :
        (∫ h : ℝ, Real.exp (-α * h) ∂(ProbabilityTheory.gaussianReal 0 v)) =
          Real.exp (α ^ 2 * (v : ℝ) / 2) := by
      have hmgf := congrFun (ProbabilityTheory.mgf_fun_id_gaussianReal (μ := (0 : ℝ)) (v := v)) (-α)
      simp only [ProbabilityTheory.mgf] at hmgf
      rw [hmgf]
      congr 1
      ring
    refine ⟨h_abs_int, ?_⟩
    calc (∫ h : ℝ, Real.exp (α * |h|) ∂(ProbabilityTheory.gaussianReal 0 v))
        ≤ ∫ h : ℝ, (Real.exp (α * h) + Real.exp (-α * h))
            ∂(ProbabilityTheory.gaussianReal 0 v) :=
          MeasureTheory.integral_mono h_abs_int h_sum h_le
      _ = (∫ h : ℝ, Real.exp (α * h) ∂(ProbabilityTheory.gaussianReal 0 v)) +
            (∫ h : ℝ, Real.exp (-α * h) ∂(ProbabilityTheory.gaussianReal 0 v)) :=
          MeasureTheory.integral_add h_pos h_neg
      _ = 2 * Real.exp (α ^ 2 * (v : ℝ) / 2) := by
          rw [hint_pos, hint_neg]
          ring
  · intro v₀ v₁ F hInt
    rw [MeasureTheory.integral_prod _ hInt]
    refine MeasureTheory.integral_nonneg (fun z₀ => ?_)
    have hmul :
        (∫ q : ℝ × ℝ, F (z₀ + q.1) * F (z₀ + q.2)
          ∂((ProbabilityTheory.gaussianReal 0 v₁).prod (ProbabilityTheory.gaussianReal 0 v₁))) =
        (∫ z₁ : ℝ, F (z₀ + z₁) ∂(ProbabilityTheory.gaussianReal 0 v₁)) *
        (∫ z₂ : ℝ, F (z₀ + z₂) ∂(ProbabilityTheory.gaussianReal 0 v₁)) :=
      MeasureTheory.integral_prod_mul (fun z₁ => F (z₀ + z₁)) (fun z₂ => F (z₀ + z₂))
    rw [hmul]
    exact mul_self_nonneg _
  · intro v N
    infer_instance

open MeasureTheory in
/-- **Infinite-Dimensional Mathlib Interacting Gaussian Sobolev & OS Measure**:
Constructs genuine infinite-dimensional Borel probability measures on `ℕ → ℝ` using Mathlib's
`MeasureTheory.Measure.infinitePi` and `MeasureTheory.Measure.withDensity`:
1. **Concrete infinite-dimensional Gaussian probability measure**: For any mode-variance sequence
   `v : ℕ → NNReal`, `μG := Measure.infinitePi (fun n => gaussianReal 0 (v n))` is a Borel
   probability measure on `ℕ → ℝ`.
2. **Almost-everywhere 4D Sobolev `H^{-s}` support via Tonelli (`lintegral_tsum`)**: For any
   non-negative Sobolev weights `w : ℕ → ℝ` with `∑' n, ENNReal.ofReal (w n * v n) < ⊤`,
   the Sobolev squared-norm `x ↦ ∑' n, ENNReal.ofReal (w n * (x n)^2)` has finite `μG`-expectation
   and is therefore finite `μG`-almost everywhere.
3. **Concrete interacting non-Gaussian Borel probability measure (`Measure.withDensity`)**: For
   any measurable non-negative interaction `V : (ℕ → ℝ) → ℝ`, the Boltzmann weight
   `wV x := ENNReal.ofReal (Real.exp (-V x))` has strictly positive finite partition function
   `0 < Z ≤ 1 < ⊤` unconditionally, `μ_int := Z⁻¹ • μG.withDensity wV` is a Borel probability
   measure on `ℕ → ℝ`, and `μ_int` inherits `μ_int`-a.e. Sobolev finiteness via `μ_int ≪ μG`.
4. **Interacting infinite-dimensional coupled Fubini OS Reflection Positivity**: On the product
   space `(ℕ → ℝ) × ((ℕ → ℝ) × (ℕ → ℝ))` equipped with `μ₀.prod (μ₁.prod μ₁)` (boundary-slice
   and positive- and negative-time half-space infinite-dimensional Gaussian fields), any bounded
   measurable observable `F` and non-negative measurable boundary and half-space interactions
   `V₀, V₊` satisfy exact reflection positivity
   `0 ≤ ∫ (F p.1 p.2.1 * F p.1 p.2.2) * exp(-(V₀ p.1 + V₊ p.1 p.2.1 + V₊ p.1 p.2.2))`. -/
theorem infinite_dim_mathlib_interacting_gaussian_sobolev_os_measure :
    (∀ (v : ℕ → NNReal),
      MeasureTheory.IsProbabilityMeasure
        (MeasureTheory.Measure.infinitePi
          (fun n : ℕ => ProbabilityTheory.gaussianReal 0 (v n)))) ∧
    (∀ (v : ℕ → NNReal) (w : ℕ → ℝ),
      (∀ n : ℕ, 0 ≤ w n) →
      (∑' n : ℕ, ENNReal.ofReal (w n * (v n : ℝ))) < ⊤ →
      let μG : MeasureTheory.Measure (ℕ → ℝ) :=
        MeasureTheory.Measure.infinitePi (fun n : ℕ => ProbabilityTheory.gaussianReal 0 (v n))
      (∫⁻ x : ℕ → ℝ, (∑' n : ℕ, ENNReal.ofReal (w n * (x n) ^ 2)) ∂μG) < ⊤ ∧
      (∀ᵐ x ∂μG, (∑' n : ℕ, ENNReal.ofReal (w n * (x n) ^ 2)) < ⊤)) ∧
    (∀ (v : ℕ → NNReal) (w : ℕ → ℝ) (V : (ℕ → ℝ) → ℝ),
      (∀ n : ℕ, 0 ≤ w n) →
      (∑' n : ℕ, ENNReal.ofReal (w n * (v n : ℝ))) < ⊤ →
      Measurable V →
      (∀ x : ℕ → ℝ, 0 ≤ V x) →
      let μG : MeasureTheory.Measure (ℕ → ℝ) :=
        MeasureTheory.Measure.infinitePi (fun n : ℕ => ProbabilityTheory.gaussianReal 0 (v n))
      let wV : (ℕ → ℝ) → ENNReal := fun x => ENNReal.ofReal (Real.exp (-V x))
      let Z : ENNReal := ∫⁻ x, wV x ∂μG
      let μ_int : MeasureTheory.Measure (ℕ → ℝ) := Z⁻¹ • μG.withDensity wV
      0 < Z ∧ Z ≤ 1 ∧ Z < ⊤ ∧
      MeasureTheory.IsProbabilityMeasure μ_int ∧
      (∀ᵐ x ∂μ_int, (∑' n : ℕ, ENNReal.ofReal (w n * (x n) ^ 2)) < ⊤)) ∧
    (∀ (v₀ v₁ : ℕ → NNReal)
      (F : (ℕ → ℝ) → (ℕ → ℝ) → ℝ) (C_F : ℝ)
      (V₀ : (ℕ → ℝ) → ℝ) (Vpos : (ℕ → ℝ) → (ℕ → ℝ) → ℝ),
      0 ≤ C_F →
      Measurable (Function.uncurry F) →
      (∀ z₀ z₁, |F z₀ z₁| ≤ C_F) →
      Measurable V₀ →
      (∀ z₀, 0 ≤ V₀ z₀) →
      Measurable (Function.uncurry Vpos) →
      (∀ z₀ z₁, 0 ≤ Vpos z₀ z₁) →
      let μ₀ : MeasureTheory.Measure (ℕ → ℝ) :=
        MeasureTheory.Measure.infinitePi (fun n : ℕ => ProbabilityTheory.gaussianReal 0 (v₀ n))
      let μ₁ : MeasureTheory.Measure (ℕ → ℝ) :=
        MeasureTheory.Measure.infinitePi (fun n : ℕ => ProbabilityTheory.gaussianReal 0 (v₁ n))
      0 ≤ ∫ p : (ℕ → ℝ) × ((ℕ → ℝ) × (ℕ → ℝ)),
            (F p.1 p.2.1 * F p.1 p.2.2) *
            Real.exp (-(V₀ p.1 + Vpos p.1 p.2.1 + Vpos p.1 p.2.2))
          ∂(μ₀.prod (μ₁.prod μ₁))) := by
  have h_sobolev :
      ∀ (v : ℕ → NNReal) (w : ℕ → ℝ),
        (∀ n : ℕ, 0 ≤ w n) →
        (∑' n : ℕ, ENNReal.ofReal (w n * (v n : ℝ))) < ⊤ →
        let μG : MeasureTheory.Measure (ℕ → ℝ) :=
          MeasureTheory.Measure.infinitePi (fun n : ℕ => ProbabilityTheory.gaussianReal 0 (v n))
        (∫⁻ x : ℕ → ℝ, (∑' n : ℕ, ENNReal.ofReal (w n * (x n) ^ 2)) ∂μG) < ⊤ ∧
        (∀ᵐ x ∂μG, (∑' n : ℕ, ENNReal.ofReal (w n * (x n) ^ 2)) < ⊤) := by
    intro v w hw hsum
    dsimp only
    set μG : MeasureTheory.Measure (ℕ → ℝ) :=
      MeasureTheory.Measure.infinitePi (fun n : ℕ => ProbabilityTheory.gaussianReal 0 (v n))
    have hmeas_term : ∀ n : ℕ,
        Measurable (fun x : ℕ → ℝ => ENNReal.ofReal (w n * (x n) ^ 2)) := by
      intro n
      have heval : Measurable (fun x : ℕ → ℝ => x n) := measurable_pi_apply n
      exact ENNReal.measurable_ofReal.comp (measurable_const.mul (heval.pow_const 2))
    have hlint_term : ∀ n : ℕ,
        (∫⁻ x : ℕ → ℝ, ENNReal.ofReal (w n * (x n) ^ 2) ∂μG) =
          ENNReal.ofReal (w n * (v n : ℝ)) := by
      intro n
      have hfactor :
          (fun x : ℕ → ℝ => ENNReal.ofReal (w n * (x n) ^ 2)) =
            fun x => ENNReal.ofReal (w n) * ENNReal.ofReal ((x n) ^ 2) := by
        ext x
        exact ENNReal.ofReal_mul (hw n)
      have hsq_meas : Measurable (fun x : ℕ → ℝ => ENNReal.ofReal ((x n) ^ 2)) :=
        ENNReal.measurable_ofReal.comp ((measurable_pi_apply n).pow_const 2)
      rw [hfactor, MeasureTheory.lintegral_const_mul (ENNReal.ofReal (w n)) hsq_meas]
      have hmp := measurePreserving_eval_infinitePi
        (fun k : ℕ => ProbabilityTheory.gaussianReal 0 (v k)) n
      have hcomp :
          (∫⁻ x : ℕ → ℝ, ENNReal.ofReal ((x n) ^ 2) ∂μG) =
            ∫⁻ t : ℝ, ENNReal.ofReal (t ^ 2) ∂(ProbabilityTheory.gaussianReal 0 (v n)) := by
        simpa [μG, Function.comp_def] using
          hmp.lintegral_comp (ENNReal.measurable_ofReal.comp (measurable_id.pow_const 2))
      rw [hcomp]
      have hint_sq : MeasureTheory.Integrable (fun t : ℝ => t ^ 2)
          (ProbabilityTheory.gaussianReal 0 (v n)) := by
        simpa using (ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := v n) 2).integrable_sq
      have h_int_val :
          (∫ t : ℝ, t ^ 2 ∂(ProbabilityTheory.gaussianReal 0 (v n))) = (v n : ℝ) := by
        have hv := ProbabilityTheory.variance_id_gaussianReal (μ := 0) (v := v n)
        rw [ProbabilityTheory.variance_eq_integral measurable_id.aemeasurable] at hv
        simpa [ProbabilityTheory.integral_id_gaussianReal] using hv
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_sq
        (Filter.Eventually.of_forall fun t => sq_nonneg t), h_int_val,
        ← ENNReal.ofReal_mul (hw n)]
    have h_eq :
        (∫⁻ x : ℕ → ℝ, (∑' n : ℕ, ENNReal.ofReal (w n * (x n) ^ 2)) ∂μG) =
          ∑' n : ℕ, ENNReal.ofReal (w n * (v n : ℝ)) := by
      rw [MeasureTheory.lintegral_tsum (fun n => (hmeas_term n).aemeasurable)]
      congr 1
      ext n
      exact hlint_term n
    have hlt : (∫⁻ x : ℕ → ℝ, (∑' n : ℕ, ENNReal.ofReal (w n * (x n) ^ 2)) ∂μG) < ⊤ := by
      rw [h_eq]
      exact hsum
    refine ⟨hlt, ?_⟩
    exact MeasureTheory.ae_lt_top (Measurable.tsum hmeas_term) hlt.ne
  refine ⟨?_, h_sobolev, ?_, ?_⟩
  · intro v
    infer_instance
  · intro v w V hw hsum hVm hVnn
    dsimp only
    set μG : MeasureTheory.Measure (ℕ → ℝ) :=
      MeasureTheory.Measure.infinitePi (fun n : ℕ => ProbabilityTheory.gaussianReal 0 (v n))
    set wV : (ℕ → ℝ) → ENNReal := fun x => ENNReal.ofReal (Real.exp (-V x))
    set Z : ENNReal := ∫⁻ x, wV x ∂μG
    set μ_int : MeasureTheory.Measure (ℕ → ℝ) := Z⁻¹ • μG.withDensity wV
    have hwV_meas : Measurable wV :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp hVm.neg)
    have hZ_pos : 0 < Z := by
      rw [MeasureTheory.lintegral_pos_iff_support hwV_meas]
      have hsupp : Function.support wV = Set.univ := by
        ext x
        simp only [Function.mem_support, Set.mem_univ, iff_true, wV]
        exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
      rw [hsupp, MeasureTheory.measure_univ]
      exact zero_lt_one
    have hZ_le : Z ≤ 1 := by
      calc Z = ∫⁻ x, wV x ∂μG := rfl
        _ ≤ ∫⁻ _ : ℕ → ℝ, (1 : ENNReal) ∂μG := by
            refine MeasureTheory.lintegral_mono (fun x => ?_)
            have hexp : Real.exp (-V x) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hVnn x))
            simpa [wV] using ENNReal.ofReal_le_ofReal hexp
        _ = 1 := by simp [MeasureTheory.lintegral_const, MeasureTheory.measure_univ]
    have hZ_lt_top : Z < ⊤ := lt_of_le_of_lt hZ_le ENNReal.one_lt_top
    have hProb_int : MeasureTheory.IsProbabilityMeasure μ_int := by
      refine ⟨?_⟩
      change (Z⁻¹ • μG.withDensity wV) Set.univ = 1
      rw [smul_apply, smul_eq_mul,
        MeasureTheory.withDensity_apply _ MeasurableSet.univ,
        MeasureTheory.Measure.restrict_univ]
      exact ENNReal.inv_mul_cancel hZ_pos.ne' hZ_lt_top.ne
    have h_ac : μ_int ≪ μG := by
      refine MeasureTheory.Measure.AbsolutelyContinuous.mk (fun s _ hs => ?_)
      have hwd : (μG.withDensity wV) s = 0 :=
        MeasureTheory.withDensity_absolutelyContinuous μG wV hs
      simp [μ_int, hwd]
    have h_ae_G : ∀ᵐ x ∂μG, (∑' n : ℕ, ENNReal.ofReal (w n * (x n) ^ 2)) < ⊤ :=
      (h_sobolev v w hw hsum).2
    have h_ae_int : ∀ᵐ x ∂μ_int, (∑' n : ℕ, ENNReal.ofReal (w n * (x n) ^ 2)) < ⊤ :=
      h_ac.ae_le h_ae_G
    exact ⟨hZ_pos, hZ_le, hZ_lt_top, hProb_int, h_ae_int⟩
  · intro v₀ v₁ F C_F V₀ Vpos hCF hFm hFbd hV₀m hV₀nn hVpos_m hVpos_nn
    dsimp only
    set μ₀ : MeasureTheory.Measure (ℕ → ℝ) :=
      MeasureTheory.Measure.infinitePi (fun n : ℕ => ProbabilityTheory.gaussianReal 0 (v₀ n))
    set μ₁ : MeasureTheory.Measure (ℕ → ℝ) :=
      MeasureTheory.Measure.infinitePi (fun n : ℕ => ProbabilityTheory.gaussianReal 0 (v₁ n))
    let G : (ℕ → ℝ) × ((ℕ → ℝ) × (ℕ → ℝ)) → ℝ := fun p =>
      (F p.1 p.2.1 * F p.1 p.2.2) *
        Real.exp (-(V₀ p.1 + Vpos p.1 p.2.1 + Vpos p.1 p.2.2))
    have hproj1 : Measurable (fun p : (ℕ → ℝ) × ((ℕ → ℝ) × (ℕ → ℝ)) => (p.1, p.2.1)) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    have hproj2 : Measurable (fun p : (ℕ → ℝ) × ((ℕ → ℝ) × (ℕ → ℝ)) => (p.1, p.2.2)) :=
      measurable_fst.prodMk (measurable_snd.comp measurable_snd)
    have hG_meas : Measurable G := by
      have hF1 : Measurable (fun p : (ℕ → ℝ) × ((ℕ → ℝ) × (ℕ → ℝ)) => F p.1 p.2.1) :=
        hFm.comp hproj1
      have hF2 : Measurable (fun p : (ℕ → ℝ) × ((ℕ → ℝ) × (ℕ → ℝ)) => F p.1 p.2.2) :=
        hFm.comp hproj2
      have hV0 : Measurable (fun p : (ℕ → ℝ) × ((ℕ → ℝ) × (ℕ → ℝ)) => V₀ p.1) :=
        hV₀m.comp measurable_fst
      have hVp1 : Measurable (fun p : (ℕ → ℝ) × ((ℕ → ℝ) × (ℕ → ℝ)) => Vpos p.1 p.2.1) :=
        hVpos_m.comp hproj1
      have hVp2 : Measurable (fun p : (ℕ → ℝ) × ((ℕ → ℝ) × (ℕ → ℝ)) => Vpos p.1 p.2.2) :=
        hVpos_m.comp hproj2
      exact (hF1.mul hF2).mul (Real.continuous_exp.measurable.comp ((hV0.add hVp1).add hVp2).neg)
    have hG_int : MeasureTheory.Integrable G (μ₀.prod (μ₁.prod μ₁)) := by
      refine (MeasureTheory.integrable_const (C_F ^ 2)).mono' hG_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => ?_)
      have hexp_le : Real.exp (-(V₀ p.1 + Vpos p.1 p.2.1 + Vpos p.1 p.2.2)) ≤ 1 := by
        apply Real.exp_le_one_iff.mpr
        linarith [hV₀nn p.1, hVpos_nn p.1 p.2.1, hVpos_nn p.1 p.2.2]
      have hnorm : ‖G p‖ =
          |F p.1 p.2.1| * |F p.1 p.2.2| *
            Real.exp (-(V₀ p.1 + Vpos p.1 p.2.1 + Vpos p.1 p.2.2)) := by
        simp only [G, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      rw [hnorm]
      have h1 : |F p.1 p.2.1| * |F p.1 p.2.2| ≤ C_F * C_F :=
        mul_le_mul (hFbd p.1 p.2.1) (hFbd p.1 p.2.2) (abs_nonneg _) hCF
      calc |F p.1 p.2.1| * |F p.1 p.2.2| *
              Real.exp (-(V₀ p.1 + Vpos p.1 p.2.1 + Vpos p.1 p.2.2))
          ≤ (C_F * C_F) * 1 :=
            mul_le_mul h1 hexp_le (Real.exp_pos _).le (mul_nonneg hCF hCF)
        _ = C_F ^ 2 := by ring
    change 0 ≤ ∫ p, G p ∂(μ₀.prod (μ₁.prod μ₁))
    rw [MeasureTheory.integral_prod _ hG_int]
    refine MeasureTheory.integral_nonneg (fun z₀ => ?_)
    have hsplit :
        (fun q : (ℕ → ℝ) × (ℕ → ℝ) => G (z₀, q)) =
          fun q => Real.exp (-V₀ z₀) *
            ((F z₀ q.1 * Real.exp (-Vpos z₀ q.1)) * (F z₀ q.2 * Real.exp (-Vpos z₀ q.2))) := by
      ext q
      simp only [G]
      have hexp :
          Real.exp (-(V₀ z₀ + Vpos z₀ q.1 + Vpos z₀ q.2)) =
            Real.exp (-V₀ z₀) * Real.exp (-Vpos z₀ q.1) * Real.exp (-Vpos z₀ q.2) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      rw [hexp]
      ring
    rw [hsplit, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_prod_mul
        (fun z₁ => F z₀ z₁ * Real.exp (-Vpos z₀ z₁))
        (fun z₂ => F z₀ z₂ * Real.exp (-Vpos z₀ z₂))]
    exact mul_nonneg (Real.exp_pos _).le (mul_self_nonneg _)

end CausalSpectralClosures

end
