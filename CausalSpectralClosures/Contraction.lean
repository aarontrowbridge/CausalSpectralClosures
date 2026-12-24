module

public import Mathlib

set_option autoImplicit false

/-!
# Constructive Cone Contraction, UV-Tail Rates & Iteration Complexity

Foundational fixed-point and continuum contraction theorems shared across DMFT
self-consistency loops and Lorentzian spectral FRG flows:
1. `constructive_banach_cone_fixed_point`: Unique fixed point and explicit geometric
   convergence rate on any complete metric cone.
2. `continuum_limit_herglotz_uv_tail_bound`: Exact closed-form algebraic UV-tail removal
   rate `(C / (1 - η₂/2)) Λ^{-(1 - η₂/2)}` inside `η₂ < 2`.
3. `continuum_spectral_nonlinearity_global_lipschitz`: Exact global `1/a²`-Lipschitz bound
   for the continuum spectral nonlinearity `φ_a(σ) = σ / (a² + σ²)`.
4. `coupled_rg_relevant_shooting_contraction`: Coupled relevant/irrelevant RG shooting
   contraction in the joint sup-norm.
5. `dmft_frg_banach_iteration_complexity`: Unified `O(log(1/ε))` Banach iteration complexity
   guaranteeing a posteriori fixed-point accuracy `≤ ε`.
-/

@[expose] public section

namespace CausalSpectralClosures

open Filter Topology MeasureTheory

/-- **Constructive Banach Fixed-Point Theorem on Closed Metric Cones:**
    For any contraction `T : α → α` with Lipschitz constant `K < 1` on a nonempty complete
    metric space `α` (instantiated on the closed positive Herglotz cone `𝒞₊`), there exists
    a unique fixed point `x_* ∈ α` with explicit constructive geometric error bound
    `dist (T^[n] x₀) x_* ≤ dist x₀ (T x₀) * K^n / (1 - K)` for every `n : ℕ`. -/
theorem constructive_banach_cone_fixed_point
    {α : Type*} [MetricSpace α] [CompleteSpace α]
    {K : NNReal} {T : α → α} (hT : ContractingWith K T) (x₀ : α) :
    ∃ x_star : α,
      T x_star = x_star ∧
      (∀ y : α, T y = y → y = x_star) ∧
      ∀ n : ℕ, dist (T^[n] x₀) x_star ≤ dist x₀ (T x₀) * (K : ℝ) ^ n / (1 - (K : ℝ)) := by
  have : Nonempty α := ⟨x₀⟩
  let x_star := hT.fixedPoint T
  refine ⟨x_star, hT.fixedPoint_isFixedPt, ?_, ?_⟩
  · intro y hy
    exact hT.fixedPoint_unique hy
  · intro n
    exact hT.apriori_dist_iterate_fixedPoint_le x₀ n

/-- **Exact Continuum-Limit UV-Tail Removal Integral (`Λ → ∞`):**
    Inside the Herglotz window `η₂ < 2`, truncating the spectral continuum above any UV cutoff
    `Λ > 0` incurs the exact closed-form Lebesgue tail error
    `∫_{s > Λ} C s^(-2 + η₂/2) ds = (C / (1 - η₂/2)) Λ^(-(1 - η₂/2)) ≥ 0`,
    which decays algebraically to `0` as `Λ → ∞` with positive exponent `1 - η₂/2 > 0`. -/
theorem continuum_limit_herglotz_uv_tail_bound
    {η₂ C Λ : ℝ} (hη : η₂ < 2) (hC : 0 ≤ C) (hΛ : 0 < Λ) :
    (∫ s in Set.Ioi Λ, C * s ^ (-(2 : ℝ) + η₂ / 2)) =
      C / (1 - η₂ / 2) * Λ ^ (-(1 - η₂ / 2)) ∧
    0 ≤ C / (1 - η₂ / 2) * Λ ^ (-(1 - η₂ / 2)) := by
  have hlt : -(2 : ℝ) + η₂ / 2 < -1 := by linarith
  have h1 : (∫ s in Set.Ioi Λ, C * s ^ (-(2 : ℝ) + η₂ / 2)) =
      C * ∫ s in Set.Ioi Λ, s ^ (-(2 : ℝ) + η₂ / 2) :=
    MeasureTheory.integral_const_mul C _
  rw [h1, integral_Ioi_rpow_of_lt hlt hΛ]
  have hexp : -(2 : ℝ) + η₂ / 2 + 1 = -(1 - η₂ / 2) := by ring
  rw [hexp]
  have hden : 0 < 1 - η₂ / 2 := by linarith
  have hden_ne : 1 - η₂ / 2 ≠ 0 := ne_of_gt hden
  have heq : C * (-Λ ^ (-(1 - η₂ / 2)) / -(1 - η₂ / 2)) =
      C / (1 - η₂ / 2) * Λ ^ (-(1 - η₂ / 2)) := by
    field_simp [hden_ne]
  rw [heq]
  refine ⟨rfl, ?_⟩
  have hpow_nonneg : 0 ≤ Λ ^ (-(1 - η₂ / 2)) := Real.rpow_nonneg hΛ.le _
  exact mul_nonneg (div_nonneg hC hden.le) hpow_nonneg

/-- **Global `1/a²`-Lipschitz Bound on the Continuum Wetterich Spectral Nonlinearity:**
    Without any finite-`M` discretization, the continuum spectral nonlinearity
    `φ_a(σ) = σ / (a² + σ²)` satisfies `0 ≤ φ_a(σ) ≤ 1 / (2 a)` and the exact global
    Lipschitz bound `|φ_a(σ₁) - φ_a(σ₂)| ≤ (1 / a²) |σ₁ - σ₂|` for all `σ₁, σ₂ ≥ 0`
    and `a > 0`, driving infinite-dimensional continuum Banach contraction (`q_∞ < 1`). -/
theorem continuum_spectral_nonlinearity_global_lipschitz
    {a σ₁ σ₂ : ℝ} (ha : 0 < a) (h1 : 0 ≤ σ₁) (h2 : 0 ≤ σ₂) :
    0 ≤ σ₁ / (a ^ 2 + σ₁ ^ 2) ∧
    σ₁ / (a ^ 2 + σ₁ ^ 2) ≤ 1 / (2 * a) ∧
    |σ₁ / (a ^ 2 + σ₁ ^ 2) - σ₂ / (a ^ 2 + σ₂ ^ 2)| ≤ (1 / a ^ 2) * |σ₁ - σ₂| := by
  have hd1 : 0 < a ^ 2 + σ₁ ^ 2 := by positivity
  have hd2 : 0 < a ^ 2 + σ₂ ^ 2 := by positivity
  have hd1_ne : a ^ 2 + σ₁ ^ 2 ≠ 0 := ne_of_gt hd1
  have hd2_ne : a ^ 2 + σ₂ ^ 2 ≠ 0 := ne_of_gt hd2
  have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
  have hnonneg : 0 ≤ σ₁ / (a ^ 2 + σ₁ ^ 2) := div_nonneg h1 hd1.le
  have hupper : σ₁ / (a ^ 2 + σ₁ ^ 2) ≤ 1 / (2 * a) := by
    rw [div_le_div_iff₀ hd1 (by positivity)]
    nlinarith [sq_nonneg (a - σ₁)]
  have hdiff_eq : σ₁ / (a ^ 2 + σ₁ ^ 2) - σ₂ / (a ^ 2 + σ₂ ^ 2) =
      (σ₁ - σ₂) * (a ^ 2 - σ₁ * σ₂) / ((a ^ 2 + σ₁ ^ 2) * (a ^ 2 + σ₂ ^ 2)) := by
    field_simp [hd1_ne, hd2_ne]
    ring
  have hlips : |σ₁ / (a ^ 2 + σ₁ ^ 2) - σ₂ / (a ^ 2 + σ₂ ^ 2)| ≤ (1 / a ^ 2) * |σ₁ - σ₂| := by
    rw [hdiff_eq, abs_div, abs_mul, abs_of_pos (mul_pos hd1 hd2)]
    have hnum_le : |a ^ 2 - σ₁ * σ₂| * a ^ 2 ≤ (a ^ 2 + σ₁ ^ 2) * (a ^ 2 + σ₂ ^ 2) := by
      have hprod : 0 ≤ σ₁ * σ₂ := mul_nonneg h1 h2
      have hsq : 0 ≤ (σ₁ - σ₂) ^ 2 := sq_nonneg (σ₁ - σ₂)
      have hprod_sq : 0 ≤ σ₁ ^ 2 * σ₂ ^ 2 := by positivity
      by_cases hcmp : σ₁ * σ₂ ≤ a ^ 2
      · rw [abs_of_nonneg (by linarith)]
        nlinarith [show (a ^ 2 + σ₁ ^ 2) * (a ^ 2 + σ₂ ^ 2) =
            a ^ 4 + a ^ 2 * (σ₁ ^ 2 + σ₂ ^ 2) + σ₁ ^ 2 * σ₂ ^ 2 by ring]
      · rw [abs_of_neg (by linarith)]
        nlinarith [show (a ^ 2 + σ₁ ^ 2) * (a ^ 2 + σ₂ ^ 2) =
            a ^ 4 + a ^ 2 * (σ₁ ^ 2 + σ₂ ^ 2) + σ₁ ^ 2 * σ₂ ^ 2 by ring]
    have hfrac : |a ^ 2 - σ₁ * σ₂| / ((a ^ 2 + σ₁ ^ 2) * (a ^ 2 + σ₂ ^ 2)) ≤ 1 / a ^ 2 := by
      rw [div_le_div_iff₀ (mul_pos hd1 hd2) ha2]
      linarith
    calc |σ₁ - σ₂| * |a ^ 2 - σ₁ * σ₂| / ((a ^ 2 + σ₁ ^ 2) * (a ^ 2 + σ₂ ^ 2))
        = |σ₁ - σ₂| * (|a ^ 2 - σ₁ * σ₂| / ((a ^ 2 + σ₁ ^ 2) * (a ^ 2 + σ₂ ^ 2))) := by ring
      _ ≤ |σ₁ - σ₂| * (1 / a ^ 2) := mul_le_mul_of_nonneg_left hfrac (abs_nonneg _)
      _ = (1 / a ^ 2) * |σ₁ - σ₂| := by ring
  exact ⟨hnonneg, hupper, hlips⟩

/-- **Coupled Relevant/Irrelevant RG Shooting Contraction:**
    For a coupled relevant–irrelevant RG map with relevant expansion `λ_rel > 1`, irrelevant
    contraction `L_irr ≥ 0`, and cross-mixing `ε_mix ≥ 0` satisfying `λ_rel⁻¹ + ε_mix < 1`
    and `L_irr + ε_mix < 1`:
    1. The coupled shooting rate `q := max (λ_rel⁻¹ + ε_mix) (L_irr + ε_mix)` obeys `0 ≤ q < 1`.
    2. For any initial distance `d₀ ≥ 0`, `d₀ * q ^ J → 0` as `J → ∞`.
    3. Any coupled step `(|x_r'| ≤ λ_rel⁻¹ |x_r| + ε_mix |x_i|, |x_i'| ≤ L_irr |x_i| + ε_mix |x_r|)`
       strictly contracts the joint sup-norm: `max |x_r'| |x_i'| ≤ q * max |x_r| |x_i|`. -/
theorem coupled_rg_relevant_shooting_contraction
    (lam_rel L_irr ε_mix : ℝ)
    (hlam : 1 < lam_rel) (hL : 0 ≤ L_irr) (hε : 0 ≤ ε_mix)
    (hrel : lam_rel⁻¹ + ε_mix < 1) (hirr : L_irr + ε_mix < 1) :
    let q : ℝ := max (lam_rel⁻¹ + ε_mix) (L_irr + ε_mix)
    (0 ≤ q ∧ q < 1) ∧
    (∀ d₀ : ℝ, 0 ≤ d₀ → Filter.Tendsto (fun J : ℕ => d₀ * q ^ J) Filter.atTop (nhds 0)) ∧
    (∀ x_r x_i x_r' x_i' : ℝ,
      |x_r'| ≤ lam_rel⁻¹ * |x_r| + ε_mix * |x_i| →
      |x_i'| ≤ L_irr * |x_i| + ε_mix * |x_r| →
      max |x_r'| |x_i'| ≤ q * max |x_r| |x_i|) := by
  dsimp only
  set q : ℝ := max (lam_rel⁻¹ + ε_mix) (L_irr + ε_mix)
  have hlaminv_nn : 0 ≤ lam_rel⁻¹ := inv_nonneg.mpr (by linarith)
  have hq_nn : 0 ≤ q := le_trans (add_nonneg hL hε) (le_max_right _ _)
  have hq_lt1 : q < 1 := max_lt hrel hirr
  refine ⟨⟨hq_nn, hq_lt1⟩, ?_, ?_⟩
  · intro d₀ _
    simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt1).const_mul d₀
  · intro x_r x_i x_r' x_i' hxr hxi
    set M : ℝ := max |x_r| |x_i|
    have hM_nn : 0 ≤ M := le_trans (abs_nonneg x_r) (le_max_left _ _)
    have hr_le : |x_r| ≤ M := le_max_left _ _
    have hi_le : |x_i| ≤ M := le_max_right _ _
    have h1 : |x_r'| ≤ q * M := by
      calc |x_r'|
          ≤ lam_rel⁻¹ * |x_r| + ε_mix * |x_i| := hxr
        _ ≤ lam_rel⁻¹ * M + ε_mix * M :=
            add_le_add (mul_le_mul_of_nonneg_left hr_le hlaminv_nn)
              (mul_le_mul_of_nonneg_left hi_le hε)
        _ = (lam_rel⁻¹ + ε_mix) * M := by ring
        _ ≤ q * M := mul_le_mul_of_nonneg_right (le_max_left _ _) hM_nn
    have h2 : |x_i'| ≤ q * M := by
      calc |x_i'|
          ≤ L_irr * |x_i| + ε_mix * |x_r| := hxi
        _ ≤ L_irr * M + ε_mix * M :=
            add_le_add (mul_le_mul_of_nonneg_left hi_le hL)
              (mul_le_mul_of_nonneg_left hr_le hε)
        _ = (L_irr + ε_mix) * M := by ring
        _ ≤ q * M := mul_le_mul_of_nonneg_right (le_max_right _ _) hM_nn
    exact max_le h1 h2

/-- **Unified DMFT / Spectral-FRG Banach Iteration Complexity `O(log(1/ε))`:**
    For any contraction factor `q ∈ (0, 1)`, initial residual `d₀ > 0`, and target precision `ε > 0`,
    every iteration count `n : ℕ` satisfying `n ≥ log(d₀ / ((1 - q) ε)) / log(1 / q)` achieves
    the a posteriori Banach fixed-point error bound `d₀ * q ^ n / (1 - q) ≤ ε`. -/
theorem dmft_frg_banach_iteration_complexity
    (q d₀ ε : ℝ) (n : ℕ)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hd₀ : 0 < d₀) (hε : 0 < ε)
    (hn : Real.log (d₀ / ((1 - q) * ε)) / Real.log (1 / q) ≤ (n : ℝ)) :
    d₀ * q ^ n / (1 - q) ≤ ε := by
  have h1mq : 0 < 1 - q := by linarith [hq.2]
  have hinv_gt1 : 1 < 1 / q := (one_lt_div hq.1).mpr hq.2
  have hlog_pos : 0 < Real.log (1 / q) := Real.log_pos hinv_gt1
  have hmul : Real.log (d₀ / ((1 - q) * ε)) ≤ (n : ℝ) * Real.log (1 / q) :=
    (div_le_iff₀ hlog_pos).mp hn
  have hlog_pow : (n : ℝ) * Real.log (1 / q) = Real.log ((1 / q) ^ n) :=
    (Real.log_pow (1 / q) n).symm
  rw [hlog_pow] at hmul
  have hexp := Real.exp_le_exp.mpr hmul
  have harg1 : 0 < d₀ / ((1 - q) * ε) := by positivity
  have harg2 : 0 < (1 / q) ^ n := by positivity
  rw [Real.exp_log harg1, Real.exp_log harg2] at hexp
  have hpow_inv : (1 / q) ^ n = (q ^ n)⁻¹ := by rw [one_div, inv_pow]
  rw [hpow_inv] at hexp
  have hqn_pos : 0 < q ^ n := pow_pos hq.1 n
  have hstep : d₀ / ((1 - q) * ε) * q ^ n ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hexp hqn_pos.le
    rwa [inv_mul_cancel₀ (ne_of_gt hqn_pos)] at this
  have hrew : d₀ / ((1 - q) * ε) * q ^ n = (d₀ * q ^ n / (1 - q)) / ε := by
    field_simp [ne_of_gt h1mq, ne_of_gt hε]
  rw [hrew] at hstep
  exact (div_le_one hε).mp hstep

end CausalSpectralClosures

end
