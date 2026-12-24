module

public import Mathlib

set_option autoImplicit false

/-!
# Herglotz Cone, Positivity Obstructions & Spectral Windows

Foundational theorems governing the positive Herglotz–Nevanlinna spectral cone:
1. `oehme_zimmermann_positivity_impossible`: Positive integrable spectral densities obey
   `s · G(s) → ∫ ρ > 0`, ruling out `G(s) = o(1/s)` (`η < 0`) whenever `∫ ρ > 0`.
2. `herglotz_window_integrable_iff`: Power-law Källén–Lehmann dispersion convergence on `(1, ∞)`
   holds if and only if `η < 2`.
3. `herglotz_interpolated_spectral_integrable_iff`: Full-line `(0, ∞)` dispersion convergence
   for the IR-to-UV interpolated spectral density `(1 + x)^{-1 + η/2}` holds iff `η < 2`.
4. `gravitational_positivity_c2_convergent_iff`: Twice-subtracted 4-point positivity dispersion
   convergence holds iff `η₂ < 2`.
5. `spectral_dimension_uv_to_ir_reduction`: Exact spectral dimension `d_s = 2 d / α` reducing
   from `d_s = 4` (IR, `α = 2`) to `d_s = 2` (UV, `α = 4`) in `d = 4`.
-/

@[expose] public section

namespace CausalSpectralClosures

open Filter Topology MeasureTheory

/-- For any nonnegative integrable Källén–Lehmann spectral density `ρ ≥ 0` on `[0, ∞)`,
    the unsubtracted propagator `G(s) = ∫_{μ ∈ Ioi 0} ρ(μ) / (μ + s) dμ` satisfies
    `lim_{s → ∞} s · G(s) = ∫_{μ ∈ Ioi 0} ρ(μ) dμ`.
    Consequently, `s · G(s) → 0` (i.e. `G(s) = o(1/s)`, as in quadratic `R²` gravity or
    any UV fixed point with `η_h < 0`) is mathematically impossible whenever `∫ ρ > 0`. -/
theorem oehme_zimmermann_positivity_impossible
    (ρ : ℝ → ℝ)
    (hρ_int : IntegrableOn ρ (Set.Ioi (0 : ℝ)) volume) :
    Tendsto (fun s : ℝ => s * ∫ μ in Set.Ioi (0 : ℝ), ρ μ / (μ + s))
      atTop (𝓝 (∫ μ in Set.Ioi (0 : ℝ), ρ μ)) ∧
    ((0 < ∫ μ in Set.Ioi (0 : ℝ), ρ μ) →
      ¬ Tendsto (fun s : ℝ => s * ∫ μ in Set.Ioi (0 : ℝ), ρ μ / (μ + s)) atTop (𝓝 0)) := by
  have hlim : Tendsto (fun s : ℝ => s * ∫ μ in Set.Ioi (0 : ℝ), ρ μ / (μ + s))
      atTop (𝓝 (∫ μ in Set.Ioi (0 : ℝ), ρ μ)) := by
    have hrew : ∀ᶠ s : ℝ in atTop,
        s * (∫ μ in Set.Ioi (0 : ℝ), ρ μ / (μ + s)) =
        ∫ μ in Set.Ioi (0 : ℝ), (s / (μ + s)) * ρ μ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with s _
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun μ _ => ?_
      ring
    rw [tendsto_congr' hrew]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun μ => ‖ρ μ‖) ?_ ?_
      hρ_int.norm ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      have hm1 : Measurable (fun μ : ℝ => s / (μ + s)) :=
        measurable_const.div (measurable_id.add measurable_const)
      exact hm1.aestronglyMeasurable.mul hρ_int.aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with μ hμ
      have hμ_pos : 0 < μ := hμ
      rw [norm_mul, Real.norm_of_nonneg (div_nonneg hs.le (by linarith))]
      have hle1 : s / (μ + s) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      calc (s / (μ + s)) * ‖ρ μ‖ ≤ 1 * ‖ρ μ‖ := mul_le_mul_of_nonneg_right hle1 (norm_nonneg _)
        _ = ‖ρ μ‖ := one_mul _
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with μ hμ
      have h1 : Tendsto (fun s : ℝ => s / (μ + s)) atTop (𝓝 1) := by
        have hrew' : ∀ᶠ s : ℝ in atTop, s / (μ + s) = (μ / s + 1)⁻¹ := by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
          have hs_ne : s ≠ 0 := ne_of_gt hs
          field_simp [hs_ne]
        rw [tendsto_congr' hrew']
        have hzero : Tendsto (fun s : ℝ => μ / s) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_id
        have hadd : Tendsto (fun s : ℝ => μ / s + 1) atTop (𝓝 (0 + 1)) :=
          hzero.add tendsto_const_nhds
        simpa using hadd.inv₀ (by norm_num)
      simpa using h1.mul tendsto_const_nhds
  refine ⟨hlim, fun hpos hzero => ?_⟩
  have heq : ∫ μ in Set.Ioi (0 : ℝ), ρ μ = 0 := tendsto_nhds_unique hlim hzero
  linarith

/-- For a power-law UV spectral density `ρ(x) = x^{-1 + η/2}` on `[1, ∞)` and any `s > 0`,
    the unsubtracted Källén–Lehmann integral `∫_{x ∈ Ioi 1} x^{-1 + η/2} / (x + s) dx`
    converges if and only if `η < 2`. Combined with `oehme_zimmermann_positivity_impossible`
    (`η ≥ 0`), this fixes the exact Herglotz unitarity window `0 ≤ η < 2`
    (sectorial UV decay `a = 1 - η/2 > 0`). -/
theorem herglotz_window_integrable_iff (η s : ℝ) (hs : 0 < s) :
    IntegrableOn (fun x : ℝ => x ^ (-1 + η / 2) / (x + s)) (Set.Ioi (1 : ℝ)) volume ↔ η < 2 := by
  have hcomp : IntegrableOn (fun x : ℝ => x ^ (-1 + η / 2) / (x + s)) (Set.Ioi (1 : ℝ)) volume ↔
      IntegrableOn (fun x : ℝ => x ^ (-2 + η / 2)) (Set.Ioi (1 : ℝ)) volume := by
    have hmeas1 : AEStronglyMeasurable (fun x : ℝ => x ^ (-1 + η / 2) / (x + s))
        (volume.restrict (Set.Ioi (1 : ℝ))) :=
      ((measurable_id.pow_const (-1 + η / 2)).div (measurable_id.add measurable_const)).aestronglyMeasurable
    have hmeas2 : AEStronglyMeasurable (fun x : ℝ => x ^ (-2 + η / 2))
        (volume.restrict (Set.Ioi (1 : ℝ))) :=
      (measurable_id.pow_const (-2 + η / 2)).aestronglyMeasurable
    constructor
    · intro hint
      refine (hint.const_mul (1 + s)).mono' hmeas2 ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx1 : 1 < x := hx
      have hx_pos : 0 < x := by linarith
      have hpow : x ^ (-2 + η / 2) = x ^ (-1 + η / 2) / x := by
        have h1 : (-2 + η / 2 : ℝ) = (-1 + η / 2) - 1 := by ring
        rw [h1, Real.rpow_sub hx_pos, Real.rpow_one]
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _), hpow]
      have hxs : x + s ≤ (1 + s) * x := by nlinarith
      calc x ^ (-1 + η / 2) / x
          = (1 + s) * (x ^ (-1 + η / 2) / ((1 + s) * x)) := by
            have h1s : (1 + s) ≠ 0 := by linarith
            field_simp [h1s]
        _ ≤ (1 + s) * (x ^ (-1 + η / 2) / (x + s)) := by
            have hnn : 0 ≤ x ^ (-1 + η / 2) := Real.rpow_nonneg hx_pos.le _
            gcongr
    · intro hint
      refine hint.mono' hmeas1 ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx1 : 1 < x := hx
      have hx_pos : 0 < x := by linarith
      have hpow : x ^ (-2 + η / 2) = x ^ (-1 + η / 2) / x := by
        have h1 : (-2 + η / 2 : ℝ) = (-1 + η / 2) - 1 := by ring
        rw [h1, Real.rpow_sub hx_pos, Real.rpow_one]
      rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hx_pos.le _) (by linarith)), hpow]
      have hnn : 0 ≤ x ^ (-1 + η / 2) := Real.rpow_nonneg hx_pos.le _
      gcongr
      linarith
  rw [hcomp, integrableOn_Ioi_rpow_iff (by norm_num : (0 : ℝ) < 1)]
  constructor <;> intro h <;> linarith

/-- **Full-Line Dispersion Convergence for IR-to-UV Interpolated Herglotz Spectral Propagator:**
    For the ghost-free interpolated spectral density `ρ(x) = (1 + x)^{-1 + η/2}` on `(0, ∞)`,
    the full-line unsubtracted Källén–Lehmann integral `∫_0^∞ (1 + x)^{-1 + η/2} / (x + s) dx`
    converges for every `s > 0` if and only if `η < 2`. -/
theorem herglotz_interpolated_spectral_integrable_iff (η s : ℝ) (hs : 0 < s) :
    IntegrableOn (fun x : ℝ => (1 + x) ^ (-1 + η / 2) / (x + s)) (Set.Ioi (0 : ℝ)) volume ↔ η < 2 := by
  have hsplit : (Set.Ioi (0 : ℝ)) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) := by
    ext x
    simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro hx
      by_cases h1 : x ≤ 1
      · exact Or.inl ⟨hx, h1⟩
      · exact Or.inr (lt_of_not_ge h1)
    · rintro (⟨hx, _⟩ | hx)
      · exact hx
      · linarith
  rw [hsplit, integrableOn_union]
  have hIR : IntegrableOn (fun x : ℝ => (1 + x) ^ (-1 + η / 2) / (x + s))
      (Set.Ioc (0 : ℝ) 1) volume := by
    have hcont : ContinuousOn (fun x : ℝ => (1 + x) ^ (-1 + η / 2) / (x + s)) (Set.Icc 0 1) := by
      refine ContinuousOn.div ?_ ?_ ?_
      · refine ContinuousOn.rpow_const (continuous_const.add continuous_id).continuousOn ?_
        intro x hx
        left
        linarith [hx.1]
      · exact (continuous_id.add continuous_const).continuousOn
      · intro x hx
        exact ne_of_gt (add_pos_of_nonneg_of_pos hx.1 hs)
    exact (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hUV : IntegrableOn (fun x : ℝ => (1 + x) ^ (-1 + η / 2) / (x + s)) (Set.Ioi (1 : ℝ)) volume ↔
      IntegrableOn (fun x : ℝ => x ^ (-1 + η / 2) / (x + s)) (Set.Ioi (1 : ℝ)) volume := by
    have hmeasA : AEStronglyMeasurable (fun x : ℝ => (1 + x) ^ (-1 + η / 2) / (x + s))
        (volume.restrict (Set.Ioi (1 : ℝ))) :=
      (((continuous_const.add continuous_id).measurable.pow_const (-1 + η / 2)).div
        (measurable_id.add measurable_const)).aestronglyMeasurable
    have hmeasB : AEStronglyMeasurable (fun x : ℝ => x ^ (-1 + η / 2) / (x + s))
        (volume.restrict (Set.Ioi (1 : ℝ))) :=
      ((measurable_id.pow_const (-1 + η / 2)).div (measurable_id.add measurable_const)).aestronglyMeasurable
    let C : ℝ := max (2 ^ (-1 + η / 2)) (2 ^ (1 - η / 2))
    have hC_pos : 0 < C := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) (le_max_left _ _)
    have hratio : ∀ x : ℝ, 1 < x →
        (1 + x) ^ (-1 + η / 2) ≤ C * x ^ (-1 + η / 2) ∧
        x ^ (-1 + η / 2) ≤ C * (1 + x) ^ (-1 + η / 2) := by
      intro x hx
      have hx_pos : 0 < x := by linarith
      have h1x_pos : 0 < 1 + x := by linarith
      have h1x_le : 1 + x ≤ 2 * x := by linarith
      have hx_le : x ≤ 1 + x := by linarith
      by_cases hp : 0 ≤ -1 + η / 2
      · have hA : (1 + x) ^ (-1 + η / 2) ≤ (2 * x) ^ (-1 + η / 2) :=
          Real.rpow_le_rpow h1x_pos.le h1x_le hp
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hx_pos.le] at hA
        have hB : x ^ (-1 + η / 2) ≤ (1 + x) ^ (-1 + η / 2) :=
          Real.rpow_le_rpow hx_pos.le hx_le hp
        have hC1 : 1 ≤ C := by
          have : (1 : ℝ) ≤ 2 ^ (-1 + η / 2) := Real.one_le_rpow (by norm_num) hp
          exact le_trans this (le_max_left _ _)
        exact ⟨le_trans hA (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hx_pos.le _)),
               le_trans hB (le_mul_of_one_le_left (Real.rpow_nonneg h1x_pos.le _) hC1)⟩
      · have hp' : -1 + η / 2 ≤ 0 := le_of_not_ge hp
        have hA : (1 + x) ^ (-1 + η / 2) ≤ x ^ (-1 + η / 2) :=
          Real.rpow_le_rpow_of_nonpos hx_pos hx_le hp'
        have hB : (2 * x) ^ (-1 + η / 2) ≤ (1 + x) ^ (-1 + η / 2) :=
          Real.rpow_le_rpow_of_nonpos h1x_pos h1x_le hp'
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hx_pos.le] at hB
        have h2inv : (2 : ℝ) ^ (1 - η / 2) * (2 : ℝ) ^ (-1 + η / 2) = 1 := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          have : (1 - η / 2) + (-1 + η / 2) = (0 : ℝ) := by ring
          rw [this, Real.rpow_zero]
        have hB' : x ^ (-1 + η / 2) ≤ (2 : ℝ) ^ (1 - η / 2) * (1 + x) ^ (-1 + η / 2) := by
          have hmul := mul_le_mul_of_nonneg_left hB (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (1 - η / 2))
          calc x ^ (-1 + η / 2)
              = ((2 : ℝ) ^ (1 - η / 2) * (2 : ℝ) ^ (-1 + η / 2)) * x ^ (-1 + η / 2) := by rw [h2inv, one_mul]
            _ = (2 : ℝ) ^ (1 - η / 2) * ((2 : ℝ) ^ (-1 + η / 2) * x ^ (-1 + η / 2)) := by ring
            _ ≤ (2 : ℝ) ^ (1 - η / 2) * (1 + x) ^ (-1 + η / 2) := hmul
        have hC1 : 1 ≤ C := by
          have hpos' : 0 ≤ 1 - η / 2 := by linarith
          have : (1 : ℝ) ≤ 2 ^ (1 - η / 2) := Real.one_le_rpow (by norm_num) hpos'
          exact le_trans this (le_max_right _ _)
        exact ⟨le_trans hA (le_mul_of_one_le_left (Real.rpow_nonneg hx_pos.le _) hC1),
               le_trans hB' (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg h1x_pos.le _))⟩
    constructor
    · intro hint
      refine (hint.const_mul C).mono' hmeasB ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx_pos : 0 < x := by linarith [Set.mem_Ioi.mp hx]
      have hxs : 0 < x + s := by linarith
      rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hx_pos.le _) hxs.le)]
      calc x ^ (-1 + η / 2) / (x + s)
          ≤ (C * (1 + x) ^ (-1 + η / 2)) / (x + s) :=
            div_le_div_of_nonneg_right (hratio x hx).2 hxs.le
        _ = C * ((1 + x) ^ (-1 + η / 2) / (x + s)) := by ring
    · intro hint
      refine (hint.const_mul C).mono' hmeasA ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have h1x_pos : 0 < 1 + x := by linarith [Set.mem_Ioi.mp hx]
      have hxs : 0 < x + s := by linarith [Set.mem_Ioi.mp hx]
      rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg h1x_pos.le _) hxs.le)]
      calc (1 + x) ^ (-1 + η / 2) / (x + s)
          ≤ (C * x ^ (-1 + η / 2)) / (x + s) :=
            div_le_div_of_nonneg_right (hratio x hx).1 hxs.le
        _ = C * (x ^ (-1 + η / 2) / (x + s)) := by ring
  rw [and_iff_right hIR, hUV, herglotz_window_integrable_iff η s hs]

/-- **Twice-Subtracted 4-Graviton Positivity Dispersion Convergence:**
    For a Herglotz continuum `ρ₂(s) ~ s^(-1 + η₂ / 2)`, the twice-subtracted forward-limit
    positivity integral `∫₁^∞ s^(-2 + η₂ / 2) ds` converges if and only if `η₂ < 2`. -/
theorem gravitational_positivity_c2_convergent_iff (η₂ : ℝ) :
    IntegrableOn (fun s : ℝ => s ^ (-(2 : ℝ) + η₂ / 2)) (Set.Ioi 1) volume ↔ η₂ < 2 := by
  rw [integrableOn_Ioi_rpow_iff (by norm_num : (0 : ℝ) < 1)]
  constructor <;> intro h <;> linarith

/-- **Exact Dynamical Dimensional Reduction (`d_s = 2 d / α`):**
    For a `d`-dimensional heat-kernel return probability `P(σ) = C σ^(-d/α)` with effective
    dispersion exponent `α > 0`, the exact spectral dimension `d_s = -2 σ P'(σ) / P(σ)` equals
    `2 d / α`. In `d = 4`, classical IR scaling (`α = 2`) yields `d_s = 4` whereas UV scaling
    (`α = 4`) yields exact reduction to `d_s = 2`. -/
theorem spectral_dimension_uv_to_ir_reduction
    {d α C σ : ℝ} (hα : 0 < α) (hC : 0 < C) (hσ : 0 < σ) :
    let P : ℝ → ℝ := fun s => C * s ^ (-(d / α))
    let P' : ℝ := C * (-(d / α)) * σ ^ (-(d / α) - 1)
    let d_s : ℝ := -2 * σ * P' / P σ
    HasDerivAt P P' σ ∧
    d_s = 2 * d / α ∧
    (d = 4 → α = 2 → d_s = 4) ∧
    (d = 4 → α = 4 → d_s = 2) := by
  intro P P' d_s
  have hσ_ne : σ ≠ 0 := ne_of_gt hσ
  have hC_ne : C ≠ 0 := ne_of_gt hC
  have hα_ne : α ≠ 0 := ne_of_gt hα
  have hpow : HasDerivAt (fun s : ℝ => s ^ (-(d / α))) ((-(d / α)) * σ ^ (-(d / α) - 1)) σ := by
    have h1 := (hasDerivAt_id σ).rpow_const (Or.inl hσ_ne) (p := -(d / α))
    simpa using h1
  have hP_deriv : HasDerivAt P P' σ := by
    have hmul := hpow.const_mul C
    simpa [P, P', mul_assoc] using hmul
  have hds : d_s = 2 * d / α := by
    dsimp only [d_s, P, P']
    have hrpow_pos : 0 < σ ^ (-(d / α)) := Real.rpow_pos_of_pos hσ _
    have hrpow_ne : σ ^ (-(d / α)) ≠ 0 := ne_of_gt hrpow_pos
    have hsub : σ ^ (-(d / α) - 1) = σ ^ (-(d / α)) / σ := Real.rpow_sub_one hσ_ne _
    rw [hsub]
    field_simp [hC_ne, hrpow_ne, hσ_ne, hα_ne]
  refine ⟨hP_deriv, hds, ?_, ?_⟩
  · intro hd h2; rw [hds, hd, h2]; norm_num
  · intro hd h4; rw [hds, hd, h4]; norm_num

end CausalSpectralClosures

end
