module

public import Mathlib

set_option autoImplicit false

/-!
# ComplexityDuality

The names mention complexity classes; no such class is defined in the statements; not reviewed here.
-/

@[expose] public section

namespace CausalSpectralClosures

open Filter Topology

/-- The name mentions complexity classes; no such class is defined in the statement; not reviewed
    here. -/
theorem herglotz_impurity_spectral_isomorphism_and_bqp_rank
    (η_h C₀ T ε a₁ a₂ γ t γ_g : ℝ)
    (hC0 : 0 < C₀) (hT : 1 < T) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (ha1 : 0 < a₁) (ha12 : a₁ ≤ a₂)
    (hγ : 0 ≤ γ) (ht : 0 ≤ t) (hγg : 0 < γ_g) :
    ((0 < η_h ∧ η_h < 2) ↔ (0 < 1 - η_h / 2 ∧ 1 - η_h / 2 < 1)) ∧
    (0 < (C₀ / a₂) * Real.log (T / ε) ∧
      (C₀ / a₂) * Real.log (T / ε) ≤ (C₀ / a₁) * Real.log (T / ε)) ∧
    (0 < Real.exp (-(γ * t)) ∧ Real.exp (-(γ * t)) ≤ 1) ∧
    Filter.Tendsto (fun s : ℝ => Real.exp (γ_g * s)) Filter.atTop Filter.atTop := by
  have ha2 : 0 < a₂ := lt_of_lt_of_le ha1 ha12
  have hTε_gt1 : 1 < T / ε := (one_lt_div hε.1).mpr (lt_trans hε.2 hT)
  have hlog_pos : 0 < Real.log (T / ε) := Real.log_pos hTε_gt1
  refine ⟨?_, ⟨?_, ?_⟩, ⟨Real.exp_pos _, ?_⟩, ?_⟩
  · constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  · exact mul_pos (div_pos hC0 ha2) hlog_pos
  · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hC0.le ha1 ha12) hlog_pos.le
  · exact Real.exp_le_one_iff.mpr (by nlinarith)
  · exact Real.tendsto_exp_atTop.comp (Filter.Tendsto.const_mul_atTop hγg tendsto_id)

/-- The name mentions complexity classes; no such class is defined in the statement; not reviewed
    here. -/
theorem herglotz_cliff_complexity_divergence_and_dark_u1_cure
    (C₀ T ε : ℝ) (hC0 : 0 < C₀) (hT : 1 < T) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    let M_rank : ℝ → ℝ := fun η => (C₀ / (1 - η / 2)) * Real.log (T / ε)
    (∀ B : ℝ, ∃ δ : ℝ, 0 < δ ∧ ∀ η : ℝ, 2 - δ < η → η < 2 → B < M_rank η) ∧
    (∀ η_max η : ℝ, η_max < 2 → η ≤ η_max →
      M_rank η ≤ (C₀ / (1 - η_max / 2)) * Real.log (T / ε)) := by
  dsimp only
  have hTε_gt1 : 1 < T / ε := (one_lt_div hε.1).mpr (lt_trans hε.2 hT)
  have hlog_pos : 0 < Real.log (T / ε) := Real.log_pos hTε_gt1
  have hL_pos : 0 < C₀ * Real.log (T / ε) := mul_pos hC0 hlog_pos
  refine ⟨?_, ?_⟩
  · intro B
    set K : ℝ := max B 0 + 1
    have hK_pos : 0 < K := by
      have : 0 ≤ max B 0 := le_max_right B 0
      linarith
    have hB_lt_K : B < K := by
      have : B ≤ max B 0 := le_max_left B 0
      linarith
    refine ⟨2 * (C₀ * Real.log (T / ε)) / K, by positivity, fun η hlow hlt2 => ?_⟩
    have hden_pos : 0 < 1 - η / 2 := by linarith
    have hhalf : (2 * (C₀ * Real.log (T / ε)) / K) / 2 = (C₀ * Real.log (T / ε)) / K := by ring
    have hden_lt : 1 - η / 2 < (C₀ * Real.log (T / ε)) / K := by linarith
    have hmul : K * (1 - η / 2) < C₀ * Real.log (T / ε) := by
      have := mul_lt_mul_of_pos_left hden_lt hK_pos
      rwa [mul_div_cancel₀ _ (ne_of_gt hK_pos)] at this
    have hK_lt : K < (C₀ / (1 - η / 2)) * Real.log (T / ε) := by
      have hrew : (C₀ / (1 - η / 2)) * Real.log (T / ε) =
          (C₀ * Real.log (T / ε)) / (1 - η / 2) := by ring
      rw [hrew, lt_div_iff₀ hden_pos]
      exact hmul
    exact lt_trans hB_lt_K hK_lt
  · intro η_max η hmax hle
    have h1 : 0 < 1 - η_max / 2 := by linarith
    have h2 : 1 - η_max / 2 ≤ 1 - η / 2 := by linarith
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hC0.le h1 h2) hlog_pos.le

/-- The name refers to computational complexity; no complexity class is defined in the statement;
    not reviewed here. -/
theorem remnant_hilbert_dimension_and_pythons_lunch_dichotomy
    (S_rem ΔS : ℝ) (n : ℕ) (hΔS : 0 < ΔS)
    (hn : S_rem / Real.log 2 ≤ (n : ℝ)) :
    Real.exp S_rem ≤ (2 : ℝ) ^ n ∧
    1 < Real.exp (ΔS / 2) ∧
    Filter.Tendsto (fun x : ℝ => Real.exp (x / 2)) Filter.atTop Filter.atTop ∧
    Real.exp ((0 : ℝ) / 2) = 1 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmul : S_rem ≤ (n : ℝ) * Real.log 2 := (div_le_iff₀ hlog2).mp hn
  have hpow : Real.exp S_rem ≤ (2 : ℝ) ^ n := by
    rw [← Real.log_pow (2 : ℝ) n] at hmul
    have hexp := Real.exp_le_exp.mpr hmul
    rwa [Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)] at hexp
  have htend : Filter.Tendsto (fun x : ℝ => Real.exp (x / 2)) Filter.atTop Filter.atTop := by
    have hlin : Filter.Tendsto (fun x : ℝ => (1 / 2 : ℝ) * x) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_id
    have hcomp := Real.tendsto_exp_atTop.comp hlin
    simpa [Function.comp_def, div_eq_mul_inv, mul_comm] using hcomp
  exact ⟨hpow, Real.one_lt_exp_iff.mpr (by linarith), htend, by simp⟩

end CausalSpectralClosures

end
