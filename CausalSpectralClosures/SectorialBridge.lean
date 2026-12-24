module

public import Mathlib

set_option autoImplicit false

/-!
# Sectorial Bridge: Sub-Ohmic KMS Cancellation, IR Splitting & Comb-Norm Stability

Foundational theorems connecting open-quantum-system sub-Ohmic impurity baths to the
gravitational Herglotz unitarity window `0 < η_h < 2` (`r = 1 - η_h / 2 ∈ (0, 1)`):
1. `sub_ohmic_kms_l1_cancellation_and_ir_splitting_bound`: β-independent KMS denominator
   lower bound, exact sub-Ohmic mixed-kernel integral `(1 / (r (1 - r))) t^{1 - r}`,
   exact IR/UV polaron tail decay `ω_*^{-(1 - r)} / (1 - r) → 0`, and equivalence with
   the gravitational Herglotz window `0 < η_h < 2`.
2. `herglotz_comb_norm_vs_l2_amplification_dichotomy`: Uniform-in-`N_step` causal
   comb-norm telescoping stability versus exponential `2^N` bare `L²` Schmidt error
   amplification.
-/

@[expose] public section

namespace CausalSpectralClosures

open Complex Filter Topology MeasureTheory

/-- **Sub-Ohmic KMS `L¹` Cancellation & Exact IR/UV Polaron Splitting Bound:**
    1. Exact β-independent KMS denominator lower bound: for all `β, x, γ : ℝ`,
       `|exp(β x) - 1| ≤ ‖exp(β (x - γ I)) - 1‖`.
    2. Exact sub-Ohmic mixed-kernel integral: for `r ∈ (0, 1)` and `t > 0`,
       `∫₀^∞ ω^(r - 1) min(t, ω⁻¹) dω` splits exactly at `t⁻¹` into
       `∫₀^{t⁻¹} t ω^(r - 1) dω + ∫_{t⁻¹}^∞ ω^(r - 2) dω = (1 / (r (1 - r))) t^(1 - r)`.
    3. Exact IR/UV polaron tail bound: for any cutoff `ω_* > 0`,
       `∫_{ω > ω_*} ω^(r - 2) dω = ω_*^(-(1 - r)) / (1 - r)`, strictly decreasing in `ω_*`
       and tending to `0` as `ω_* → +∞`.
    4. Exact spectral-window equivalence with the gravitational Herglotz window:
       `(0 < η_h ∧ η_h < 2) ↔ (0 < 1 - η_h / 2 ∧ 1 - η_h / 2 < 1)`. -/
theorem sub_ohmic_kms_l1_cancellation_and_ir_splitting_bound
    (β x γ r t ω_star η_h : ℝ)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (ht : 0 < t) (hωs : 0 < ω_star) :
    (|Real.exp (β * x) - 1| ≤
        ‖Complex.exp ((β : ℂ) * ((x : ℂ) - (γ : ℂ) * Complex.I)) - 1‖) ∧
    ((∫ ω in Set.Ioi (0 : ℝ), ω ^ (r - 1) * min t ω⁻¹) =
        (∫ ω in Set.Ioc (0 : ℝ) t⁻¹, t * ω ^ (r - 1)) +
        (∫ ω in Set.Ioi t⁻¹, ω ^ (r - 2)) ∧
      (∫ ω in Set.Ioi (0 : ℝ), ω ^ (r - 1) * min t ω⁻¹) =
        (1 / (r * (1 - r))) * t ^ (1 - r)) ∧
    ((∫ ω in Set.Ioi ω_star, ω ^ (r - 2)) = ω_star ^ (-(1 - r)) / (1 - r) ∧
      (∀ ω₁ ω₂ : ℝ, 0 < ω₁ → ω₁ < ω₂ →
        ω₂ ^ (-(1 - r)) / (1 - r) < ω₁ ^ (-(1 - r)) / (1 - r)) ∧
      Filter.Tendsto (fun s : ℝ => s ^ (-(1 - r)) / (1 - r)) Filter.atTop (nhds 0)) ∧
    ((0 < η_h ∧ η_h < 2) ↔ (0 < 1 - η_h / 2 ∧ 1 - η_h / 2 < 1)) := by
  have hr0 : 0 < r := hr.1
  have hr1 : r < 1 := hr.2
  have h1mr : 0 < 1 - r := by linarith
  have htinv : 0 < t⁻¹ := inv_pos.mpr ht
  have hrm1_gt : -1 < r - 1 := by linarith
  have hrm2_lt : r - 2 < -1 := by linarith
  -- Part 1: β-independent KMS denominator lower bound
  have hkms : |Real.exp (β * x) - 1| ≤
      ‖Complex.exp ((β : ℂ) * ((x : ℂ) - (γ : ℂ) * Complex.I)) - 1‖ := by
    have hre : ((β : ℂ) * ((x : ℂ) - (γ : ℂ) * Complex.I)).re = β * x := by
      simp [Complex.mul_re, Complex.sub_re]
    have hnorm_exp : ‖Complex.exp ((β : ℂ) * ((x : ℂ) - (γ : ℂ) * Complex.I))‖ =
        Real.exp (β * x) := by
      rw [Complex.norm_exp, hre]
    have hrev := abs_norm_sub_norm_le
      (Complex.exp ((β : ℂ) * ((x : ℂ) - (γ : ℂ) * Complex.I))) (1 : ℂ)
    simpa [hnorm_exp] using hrev
  -- Integrability helpers for Part 2
  have hint_low_base : IntegrableOn (fun ω : ℝ => ω ^ (r - 1)) (Set.Ioc (0 : ℝ) t⁻¹) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le htinv.le]
    exact intervalIntegral.intervalIntegrable_rpow' hrm1_gt
  have hint_low : IntegrableOn (fun ω : ℝ => t * ω ^ (r - 1)) (Set.Ioc (0 : ℝ) t⁻¹) :=
    hint_low_base.const_mul t
  have hint_high : IntegrableOn (fun ω : ℝ => ω ^ (r - 2)) (Set.Ioi t⁻¹) :=
    integrableOn_Ioi_rpow_of_lt hrm2_lt htinv
  have heq_low : Set.EqOn (fun ω : ℝ => ω ^ (r - 1) * min t ω⁻¹)
      (fun ω : ℝ => t * ω ^ (r - 1)) (Set.Ioc (0 : ℝ) t⁻¹) := by
    intro ω hω
    have ht_le : t ≤ ω⁻¹ := by
      exact (le_inv_comm₀ hω.1 ht).mp hω.2
    simp [min_eq_left ht_le, mul_comm]
  have heq_high : Set.EqOn (fun ω : ℝ => ω ^ (r - 1) * min t ω⁻¹)
      (fun ω : ℝ => ω ^ (r - 2)) (Set.Ioi t⁻¹) := by
    intro ω hω
    have hω_pos : 0 < ω := lt_trans htinv hω
    have hinv_le : ω⁻¹ ≤ t := by
      exact ((inv_lt_comm₀ hω_pos ht).mpr hω).le
    simp only [min_eq_right hinv_le]
    rw [show ω⁻¹ = ω ^ (-(1 : ℝ)) from (Real.rpow_neg_one ω).symm]
    rw [← Real.rpow_add hω_pos]
    congr 1; ring
  have hpart_low : IntegrableOn (fun ω : ℝ => ω ^ (r - 1) * min t ω⁻¹) (Set.Ioc (0 : ℝ) t⁻¹) :=
    hint_low.congr_fun heq_low.symm measurableSet_Ioc
  have hpart_high : IntegrableOn (fun ω : ℝ => ω ^ (r - 1) * min t ω⁻¹) (Set.Ioi t⁻¹) :=
    hint_high.congr_fun heq_high.symm measurableSet_Ioi
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) t⁻¹ ∪ Set.Ioi t⁻¹ :=
    (Set.Ioc_union_Ioi_eq_Ioi htinv.le).symm
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) t⁻¹) (Set.Ioi t⁻¹) :=
    Set.Ioc_disjoint_Ioi_same
  have hsplit : (∫ ω in Set.Ioi (0 : ℝ), ω ^ (r - 1) * min t ω⁻¹) =
      (∫ ω in Set.Ioc (0 : ℝ) t⁻¹, t * ω ^ (r - 1)) +
      (∫ ω in Set.Ioi t⁻¹, ω ^ (r - 2)) := by
    rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi hpart_low hpart_high]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc heq_low,
        MeasureTheory.setIntegral_congr_fun measurableSet_Ioi heq_high]
  -- Evaluate the low integral
  have hval_low : (∫ ω in Set.Ioc (0 : ℝ) t⁻¹, t * ω ^ (r - 1)) = (1 / r) * t ^ (1 - r) := by
    rw [MeasureTheory.integral_const_mul]
    rw [← intervalIntegral.integral_of_le htinv.le]
    rw [integral_rpow (Or.inl hrm1_gt)]
    have hexp : r - 1 + 1 = r := by ring
    rw [hexp, Real.zero_rpow (ne_of_gt hr0), sub_zero]
    rw [Real.inv_rpow ht.le, ← Real.rpow_neg ht.le]
    have hpow : t * t ^ (-r) = t ^ (1 - r) := by
      calc t * t ^ (-r)
          = t ^ (1 : ℝ) * t ^ (-r) := by rw [Real.rpow_one]
        _ = t ^ (1 + -r) := (Real.rpow_add ht 1 (-r)).symm
        _ = t ^ (1 - r) := by rw [sub_eq_add_neg]
    field_simp [ne_of_gt hr0]
    linarith [hpow]
  -- Evaluate the high integral (general helper for any cutoff c > 0)
  have hval_tail : ∀ c : ℝ, 0 < c →
      (∫ ω in Set.Ioi c, ω ^ (r - 2)) = c ^ (-(1 - r)) / (1 - r) := by
    intro c hc
    rw [integral_Ioi_rpow_of_lt hrm2_lt hc]
    have hexp : r - 2 + 1 = -(1 - r) := by ring
    rw [hexp]
    field_simp [ne_of_gt h1mr]
  have hval_high : (∫ ω in Set.Ioi t⁻¹, ω ^ (r - 2)) = (1 / (1 - r)) * t ^ (1 - r) := by
    rw [hval_tail t⁻¹ htinv]
    rw [Real.inv_rpow ht.le, ← Real.rpow_neg ht.le, neg_neg]
    ring
  have hval_sum : (∫ ω in Set.Ioi (0 : ℝ), ω ^ (r - 1) * min t ω⁻¹) =
      (1 / (r * (1 - r))) * t ^ (1 - r) := by
    rw [hsplit, hval_low, hval_high]
    field_simp [ne_of_gt hr0, ne_of_gt h1mr]
    ring
  -- Part 3: IR/UV polaron splitting decay
  have hstrict_decay : ∀ ω₁ ω₂ : ℝ, 0 < ω₁ → ω₁ < ω₂ →
      ω₂ ^ (-(1 - r)) / (1 - r) < ω₁ ^ (-(1 - r)) / (1 - r) := by
    intro ω₁ ω₂ hω₁ hlt
    have hpow_lt : ω₂ ^ (-(1 - r)) < ω₁ ^ (-(1 - r)) :=
      Real.rpow_lt_rpow_of_neg hω₁ hlt (by linarith)
    exact div_lt_div_of_pos_right hpow_lt h1mr
  have htend_zero : Filter.Tendsto (fun s : ℝ => s ^ (-(1 - r)) / (1 - r))
      Filter.atTop (nhds 0) := by
    have h0 := tendsto_rpow_neg_atTop h1mr
    simpa [zero_div] using h0.div_const (1 - r)
  -- Part 4: Equivalence with gravitational Herglotz window
  have hwin : (0 < η_h ∧ η_h < 2) ↔ (0 < 1 - η_h / 2 ∧ 1 - η_h / 2 < 1) := by
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  exact ⟨hkms, ⟨hsplit, hval_sum⟩, ⟨hval_tail ω_star hωs, hstrict_decay, htend_zero⟩, hwin⟩

/-- **Causal Comb-Norm Stability vs. Bare `L²` Schmidt Amplification Dichotomy:**
    1. Causal comb-norm stability: for any Lipschitz impurity sensitivity `C ≥ 0`, time `t ≥ 0`,
       comb-norm truncation error `ε_comb ≥ 0`, and step count `N_step ≥ 1`, telescoping
       `N_step` steps with step error bounded by `(C * t / N_step) * ε_comb` stays bounded by
       `C * t * ε_comb` uniformly in `N_step`.
    2. Bare `L²` Schmidt amplification trap: for any target accuracy `ε > 0` and bare `L²`
       error `ε_L2 > 0`, maintaining `2^N * ε_L2 ≤ ε` forces `ε_L2 ≤ ε / 2^N`, while any fixed
       `ε_L2 > 0` diverges exponentially (`2^N * ε_L2 → +∞` as `N → ∞`). -/
theorem herglotz_comb_norm_vs_l2_amplification_dichotomy
    (C t ε_comb ε ε_L2 : ℝ) (N_step : ℕ)
    (hC : 0 ≤ C) (ht : 0 ≤ t) (hεc : 0 ≤ ε_comb)
    (hN : 1 ≤ N_step) (_hε : 0 < ε) (hεL2 : 0 < ε_L2) :
    ((∑ _i : Fin N_step, (C * t / (N_step : ℝ)) * ε_comb) = C * t * ε_comb ∧
      0 ≤ C * t * ε_comb ∧
      ∀ e : Fin N_step → ℝ,
        (∀ i : Fin N_step, e i ≤ (C * t / (N_step : ℝ)) * ε_comb) →
        ∑ i : Fin N_step, e i ≤ C * t * ε_comb) ∧
    (∀ N : ℕ, (2 : ℝ) ^ N * ε_L2 ≤ ε ↔ ε_L2 ≤ ε / (2 : ℝ) ^ N) ∧
    Filter.Tendsto (fun N : ℕ => (2 : ℝ) ^ N * ε_L2) Filter.atTop Filter.atTop := by
  have hN_pos : (0 : ℝ) < (N_step : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hsum_eq : (∑ _i : Fin N_step, (C * t / (N_step : ℝ)) * ε_comb) = C * t * ε_comb := by
    simp [Finset.sum_const, nsmul_eq_mul]
    field_simp [ne_of_gt hN_pos]
  have hsum_le : ∀ e : Fin N_step → ℝ,
      (∀ i : Fin N_step, e i ≤ (C * t / (N_step : ℝ)) * ε_comb) →
      ∑ i : Fin N_step, e i ≤ C * t * ε_comb := by
    intro e he
    calc ∑ i : Fin N_step, e i
        ≤ ∑ _i : Fin N_step, (C * t / (N_step : ℝ)) * ε_comb := Finset.sum_le_sum fun i _ => he i
      _ = C * t * ε_comb := hsum_eq
  have hiff : ∀ N : ℕ, (2 : ℝ) ^ N * ε_L2 ≤ ε ↔ ε_L2 ≤ ε / (2 : ℝ) ^ N := by
    intro N
    have h2N : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    rw [le_div_iff₀ h2N, mul_comm]
  have htend : Filter.Tendsto (fun N : ℕ => (2 : ℝ) ^ N * ε_L2) Filter.atTop Filter.atTop := by
    have hpow : Filter.Tendsto (fun N : ℕ => (2 : ℝ) ^ N) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
    exact Filter.Tendsto.atTop_mul_const hεL2 hpow
  exact ⟨⟨hsum_eq, mul_nonneg (mul_nonneg hC ht) hεc, hsum_le⟩, hiff, htend⟩

end CausalSpectralClosures

end
