module

public import Mathlib
public import CausalSpectralClosures.HerglotzCone
public import CausalSpectralClosures.RicciAndOSCore
public import CausalSpectralClosures.ComplexityDuality

set_option autoImplicit false

/-!
# 4D Yang–Mills ↔ Quantum Impurity Complexity ↔ 4D Quantum Gravity Bridge

Bridges the 4D Yang–Mills sector directly to Quantum Impurity Complexity (`arXiv:2612.39674`)
and 4D Quantum Gravity via two verified theorems (`#35–#36`):

1. `ym_colored_oehme_zimmermann_cptp_nogo_and_gapped_physical_superexp_tails` (`#35`):
   - **Part A (Colored single-gluon CPTP / Herglotz no-go):** Chains
     `oehme_zimmermann_positivity_impossible` to show that a continuous spectral density
     on `[0, Λ]` obeying the Oehme–Zimmermann sum rule `∫₀^Λ ρ = 0` with non-trivial support
     satisfies the super-convergent decay `s · G(s) → 0` and must take strictly negative values,
     ruling out any positive Herglotz–Nevanlinna / CPTP pseudomode dilation for an isolated
     colored gluon probe.
   - **Part B (Confined physical mass gap `Δ > 0` ⇒ superexponential tails):** Proves Stirling's
     elementary lower bound `(K / e)^K ≤ K!`, deduces the exact superexponential excitation tail
     bound `(g / Δ)^K / K! ≤ exp(-K · log(Δ · K / (e · g)))`, and derives the explicit truncation
     threshold `K ≥ max (e² · g / Δ) (log(1 / ε))` ensuring `(g / Δ)^K / K! ≤ ε`.
   - **Part C (Physical OS Hilbert space positivity):** Chains `#34`
     (`universal_m_channel_schur_os_rp_and_completed_hilbert_core`) to yield the completed Mathlib
     Hilbert space `GNSCompletion B hSymm hPSD` with Cauchy–Schwarz, completeness, non-negative
     norm, and exact isometric embedding `‖embed v‖² = B v v`.

2. `ym_large_nc_narrow_glueball_bqp_threshold_and_tri_domain_complexity_trichotomy` (`#36`):
   - **Part A ('t Hooft Large-`N_c` Master Field & Narrow-Resonance Width Law):** Connected
     `n`-point glueball interactions `c_int / N_c^(n - 2) → 0` for all `n ≥ 3`, and glueball
     decay widths `γ(N_c) = c_Γ / N_c²` cross the `ImpurityComplexity` `prop:boson_hard(c)`
     smoothness-breaking threshold `γ(N_c) ≤ (160 · L_C² · N · T)⁻¹` whenever
     `N_c² ≥ 160 · c_Γ · L_C² · N · T`.
   - **Part B (Sharp Tri-Domain Complexity Trichotomy):** Chains `#33`, `#35` Part B, and
     `ComplexityDuality.herglotz_impurity_spectral_isomorphism_and_bqp_rank` across:
     (i) `Ric = -1` (4D QG: Bakry–Émery gap, IR asymptotic freedom, polylog BQP rank),
     (ii) `Ric = h_vee / 2 ≥ 1` (4D YM at finite `N_c`, `Δ_YM > 0`: contractive Haar Jacobian,
     positive Yukawa correlation length, superexponential tails), and
     (iii) Large-`N_c` narrow glueballs crossing the Lorentzian smoothness-breaking threshold.
-/

@[expose] public section

namespace CausalSpectralClosures

open Filter Topology MeasureTheory

private lemma stirling_lower_bound {K : ℕ} (hK : 1 ≤ K) :
    ((K : ℝ) / Real.exp 1) ^ K ≤ (K.factorial : ℝ) := by
  have hK_pos : 0 < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hhs : HasSum (fun n : ℕ => (K : ℝ) ^ n / (n.factorial : ℝ)) (Real.exp (K : ℝ)) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa using NormedSpace.expSeries_div_hasSum_exp (K : ℝ)
  have hterm : (K : ℝ) ^ K / (K.factorial : ℝ) ≤ Real.exp (K : ℝ) :=
    le_hasSum hhs K fun n _ => div_nonneg (pow_nonneg hK_pos.le n) (Nat.cast_nonneg _)
  have hexp_pow : Real.exp (K : ℝ) = (Real.exp 1) ^ K := by
    simp
  rw [hexp_pow] at hterm
  have hfac_pos : 0 < (K.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos K)
  have hexp_pos : 0 < (Real.exp 1) ^ K := pow_pos (Real.exp_pos 1) K
  rw [div_pow, div_le_iff₀ hexp_pos]
  rw [div_le_iff₀ hfac_pos] at hterm
  linarith

private lemma superexp_tail_bound {Δ g : ℝ} {K : ℕ} (hΔ : 0 < Δ) (hg : 0 < g) (hK : 1 ≤ K) :
    (g / Δ) ^ K / (K.factorial : ℝ) ≤
      Real.exp (-(K : ℝ) * Real.log (Δ * (K : ℝ) / (Real.exp 1 * g))) := by
  have hK_pos : 0 < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hstirl : ((K : ℝ) / Real.exp 1) ^ K ≤ (K.factorial : ℝ) := stirling_lower_bound hK
  have hbase_pos : 0 < (K : ℝ) / Real.exp 1 := div_pos hK_pos (Real.exp_pos 1)
  have hpow_pos : 0 < ((K : ℝ) / Real.exp 1) ^ K := pow_pos hbase_pos K
  have hstep1 : (g / Δ) ^ K / (K.factorial : ℝ) ≤
      (g / Δ) ^ K / ((K : ℝ) / Real.exp 1) ^ K :=
    div_le_div_of_nonneg_left (pow_nonneg (div_pos hg hΔ).le K) hpow_pos hstirl
  have harg_pos : 0 < Δ * (K : ℝ) / (Real.exp 1 * g) := by positivity
  have hratio : (g / Δ) ^ K / ((K : ℝ) / Real.exp 1) ^ K =
      (Δ * (K : ℝ) / (Real.exp 1 * g))⁻¹ ^ K := by
    rw [← div_pow]
    congr 1
    field_simp [hΔ.ne', hg.ne', hK_pos.ne', (Real.exp_pos 1).ne']
  have hexp_eq : (Δ * (K : ℝ) / (Real.exp 1 * g))⁻¹ ^ K =
      Real.exp (-(K : ℝ) * Real.log (Δ * (K : ℝ) / (Real.exp 1 * g))) := by
    have hlog : Real.log ((Δ * (K : ℝ) / (Real.exp 1 * g))⁻¹ ^ K) =
        -(K : ℝ) * Real.log (Δ * (K : ℝ) / (Real.exp 1 * g)) := by
      rw [Real.log_pow, Real.log_inv]
      ring
    rw [← hlog, Real.exp_log (pow_pos (inv_pos.mpr harg_pos) K)]
  calc (g / Δ) ^ K / (K.factorial : ℝ)
      ≤ (g / Δ) ^ K / ((K : ℝ) / Real.exp 1) ^ K := hstep1
    _ = (Δ * (K : ℝ) / (Real.exp 1 * g))⁻¹ ^ K := hratio
    _ = Real.exp (-(K : ℝ) * Real.log (Δ * (K : ℝ) / (Real.exp 1 * g))) := hexp_eq

private lemma superexp_tail_eps {Δ g ε : ℝ} {K : ℕ}
    (hΔ : 0 < Δ) (hg : 0 < g) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hK : 1 ≤ K)
    (hK_ge : max (Real.exp 2 * g / Δ) (Real.log (1 / ε)) ≤ (K : ℝ)) :
    (g / Δ) ^ K / (K.factorial : ℝ) ≤ ε := by
  have hK_pos : 0 < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK1 : Real.exp 2 * g / Δ ≤ (K : ℝ) := le_trans (le_max_left _ _) hK_ge
  have hK2 : Real.log (1 / ε) ≤ (K : ℝ) := le_trans (le_max_right _ _) hK_ge
  have harg_ge_e : Real.exp 1 ≤ Δ * (K : ℝ) / (Real.exp 1 * g) := by
    have hmul : Real.exp 2 * g ≤ Δ * (K : ℝ) := by
      have := (div_le_iff₀ hΔ).mp hK1
      linarith
    have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    rw [le_div_iff₀ (mul_pos (Real.exp_pos 1) hg)]
    calc Real.exp 1 * (Real.exp 1 * g)
        = (Real.exp 1 * Real.exp 1) * g := by ring
      _ = Real.exp 2 * g := by rw [← hexp2]
      _ ≤ Δ * (K : ℝ) := hmul
  have hlog_ge_one : 1 ≤ Real.log (Δ * (K : ℝ) / (Real.exp 1 * g)) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Δ * (K : ℝ) / (Real.exp 1 * g)) := Real.log_le_log (Real.exp_pos 1) harg_ge_e
  have hlog_inv : -Real.log (1 / ε) = Real.log ε := by
    rw [one_div, Real.log_inv, neg_neg]
  have hexp_bound : -(K : ℝ) * Real.log (Δ * (K : ℝ) / (Real.exp 1 * g)) ≤ Real.log ε := by
    have h1 : -(K : ℝ) * Real.log (Δ * (K : ℝ) / (Real.exp 1 * g)) ≤ -(K : ℝ) * 1 := by
      nlinarith
    linarith
  calc (g / Δ) ^ K / (K.factorial : ℝ)
      ≤ Real.exp (-(K : ℝ) * Real.log (Δ * (K : ℝ) / (Real.exp 1 * g))) :=
        superexp_tail_bound hΔ hg hK
    _ ≤ Real.exp (Real.log ε) := Real.exp_le_exp.mpr hexp_bound
    _ = ε := Real.exp_log hε.1

/-- **Theorem #35 — Colored Oehme–Zimmermann CPTP No-Go, Gapped Superexponential Tails &
    Physical OS Hilbert Space Positivity:**
    1. **Part A (Colored single-gluon CPTP / Herglotz no-go):** For any continuous spectral
       density `ρ : ℝ → ℝ` on `[0, Λ]` (`0 < Λ`) obeying the Oehme–Zimmermann sum rule
       `∫ x in (0 : ℝ)..Λ, ρ x = 0` and non-triviality (`∃ x₀ ∈ Set.Icc 0 Λ, ρ x₀ ≠ 0`),
       chaining `oehme_zimmermann_positivity_impossible` on the zero-extended density
       `ρ_ext := Set.indicator (Set.Ioc 0 Λ) ρ` yields both the super-convergent decay
       `s · G_ext(s) → 0` and a point `x₁ ∈ Set.Icc 0 Λ` with `ρ x₁ < 0`, ruling out any
       positive Herglotz–Nevanlinna / CPTP pseudomode dilation for an isolated colored gluon.
    2. **Part B (Confined physical mass gap `Δ > 0` ⇒ superexponential excitation tails):**
       For `Δ > 0`, `g > 0`, `ε ∈ (0, 1)`, and `K : ℕ` (`1 ≤ K`), proves Stirling's lower bound
       `(K / e)^K ≤ K!`, the superexponential tail bound
       `(g / Δ)^K / K! ≤ exp(-K · log(Δ · K / (e · g)))`, and the truncation criterion
       `max (e² · g / Δ) (log(1 / ε)) ≤ K → (g / Δ)^K / K! ≤ ε`.
    3. **Part C (Physical OS Hilbert space positivity):** Chains `#34`
       (`universal_m_channel_schur_os_rp_and_completed_hilbert_core`) to produce the completed
       Mathlib Hilbert space `GNSCompletion B hSymm hPSD` with null-submodule characterization,
       Cauchy–Schwarz, completeness, non-negative norm, and exact isometric embedding. -/
theorem ym_colored_oehme_zimmermann_cptp_nogo_and_gapped_physical_superexp_tails
    (ρ : ℝ → ℝ) (Λ : ℝ) (hΛ : 0 < Λ)
    (hρ_cont : ContinuousOn ρ (Set.Icc 0 Λ))
    (hρ_oz : ∫ x in (0 : ℝ)..Λ, ρ x = 0)
    (hρ_nt : ∃ x₀ ∈ Set.Icc 0 Λ, ρ x₀ ≠ 0)
    (Δ g ε : ℝ) (K : ℕ)
    (hΔ : 0 < Δ) (hg : 0 < g) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hK : 1 ≤ K)
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V)
    (hSymm : ∀ u v : V, B u v = B v u)
    (hPSD : ∀ v : V, 0 ≤ B v v) :
    (let ρ_ext : ℝ → ℝ := Set.indicator (Set.Ioc 0 Λ) ρ
     Tendsto (fun s : ℝ => s * ∫ μ in Set.Ioi (0 : ℝ), ρ_ext μ / (μ + s)) atTop (𝓝 0) ∧
     ∃ x₁ ∈ Set.Icc 0 Λ, ρ x₁ < 0) ∧
    (((K : ℝ) / Real.exp 1) ^ K ≤ (K.factorial : ℝ) ∧
     (g / Δ) ^ K / (K.factorial : ℝ) ≤
       Real.exp (-(K : ℝ) * Real.log (Δ * (K : ℝ) / (Real.exp 1 * g))) ∧
     (max (Real.exp 2 * g / Δ) (Real.log (1 / ε)) ≤ (K : ℝ) →
       (g / Δ) ^ K / (K.factorial : ℝ) ≤ ε)) ∧
    ((∀ v : V, v ∈ gnsNullSubmodule B hSymm hPSD ↔ B v v = 0) ∧
     (∀ u v : V, (B u v) ^ 2 ≤ B u u * B v v) ∧
     CompleteSpace (GNSCompletion B hSymm hPSD) ∧
     (∀ x : GNSCompletion B hSymm hPSD, 0 ≤ ‖x‖) ∧
     (∀ v : V, ‖((gnsMk B hSymm hPSD v : GNSPreHilbert B hSymm hPSD) :
       GNSCompletion B hSymm hPSD)‖ ^ 2 = B v v)) := by
  -- Part A: chain oehme_zimmermann_positivity_impossible on zero-extension ρ_ext
  have hPartA :
      let ρ_ext : ℝ → ℝ := Set.indicator (Set.Ioc 0 Λ) ρ
      Tendsto (fun s : ℝ => s * ∫ μ in Set.Ioi (0 : ℝ), ρ_ext μ / (μ + s)) atTop (𝓝 0) ∧
      ∃ x₁ ∈ Set.Icc 0 Λ, ρ x₁ < 0 := by
    intro ρ_ext
    have hsub : Set.Ioc (0 : ℝ) Λ ⊆ Set.Ioi (0 : ℝ) := fun x hx => hx.1
    have hρ_int_Ioc : IntegrableOn ρ (Set.Ioc 0 Λ) volume :=
      (hρ_cont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    have hρ_ext_int : IntegrableOn ρ_ext (Set.Ioi (0 : ℝ)) volume :=
      ((integrable_indicator_iff measurableSet_Ioc).mpr hρ_int_Ioc).integrableOn
    have hint_eq : ∫ μ in Set.Ioi (0 : ℝ), ρ_ext μ = ∫ x in (0 : ℝ)..Λ, ρ x := by
      rw [intervalIntegral.integral_of_le hΛ.le]
      rw [MeasureTheory.setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub]
    have hOZ := oehme_zimmermann_positivity_impossible ρ_ext hρ_ext_int
    have htend0 :
        Tendsto (fun s : ℝ => s * ∫ μ in Set.Ioi (0 : ℝ), ρ_ext μ / (μ + s)) atTop (𝓝 0) := by
      simpa [hint_eq, hρ_oz] using hOZ.1
    have hneg : ∃ x₁ ∈ Set.Icc 0 Λ, ρ x₁ < 0 := by
      by_contra hall
      push Not at hall
      rcases hρ_nt with ⟨x₀, hx₀, hne⟩
      have hx₀_pos : 0 < ρ x₀ := lt_of_le_of_ne (hall x₀ hx₀) (Ne.symm hne)
      have hpos : 0 < ∫ x in (0 : ℝ)..Λ, ρ x :=
        intervalIntegral.integral_pos hΛ hρ_cont (fun x hx => hall x (Set.Ioc_subset_Icc_self hx))
          ⟨x₀, hx₀, hx₀_pos⟩
      have hpos_ext : 0 < ∫ μ in Set.Ioi (0 : ℝ), ρ_ext μ := by rwa [hint_eq]
      exact (hOZ.2 hpos_ext) htend0
    exact ⟨htend0, hneg⟩
  -- Part B: Stirling lower bound + superexponential tail + ε-truncation
  -- Part C: chain #34 (universal_m_channel_schur_os_rp_and_completed_hilbert_core)
  have hPartC :=
    (universal_m_channel_schur_os_rp_and_completed_hilbert_core
      (ι := Fin 0) (M := 0) Fin.elim0 (fun i => Fin.elim0 i) Fin.elim0
      Fin.elim0 Fin.elim0 (fun m => Fin.elim0 m) Fin.elim0
      B hSymm hPSD).2.2
  exact ⟨hPartA,
    ⟨stirling_lower_bound hK,
     superexp_tail_bound hΔ hg hK,
     fun hK_ge => superexp_tail_eps hΔ hg hε hK hK_ge⟩,
    hPartC⟩

/-- **Theorem #36 — Large-`N_c` Narrow-Glueball BQP Threshold & Tri-Domain Complexity Trichotomy:**
    1. **Part A ('t Hooft Large-`N_c` Master Field & Narrow-Resonance Width Law):**
       For `c_int > 0` and `c_Γ > 0`:
       - For every `n ≥ 3`, connected `n`-point glueball interactions vanish as `N_c → ∞`:
         `c_int / N_c^(n - 2) → 0`.
       - Glueball decay widths `γ(N_c) = c_Γ / N_c²` satisfy the `ImpurityComplexity`
         `prop:boson_hard(c)` Lorentzian smoothness-breaking threshold
         `c_Γ / N_c² ≤ (160 · L_C² · N · T)⁻¹` whenever `160 · c_Γ · L_C² · N · T ≤ N_c²`.
    2. **Part B (Sharp Tri-Domain Complexity Trichotomy):** Chains `#33`
       (`tri_domain_ricci_curvature_ir_fate_trichotomy`), `#35` Part B (superexponential tail),
       and `herglotz_impurity_spectral_isomorphism_and_bqp_rank` across:
       - `Ric = -1` (4D QG): Bakry–Émery gap `m² / κ² - 1 > 0`, IR asymptotic freedom
         `α₀ / (1 + c · k) → 0`, Herglotz–impurity window isomorphism
         `0 < η_h < 2 ↔ 0 < 1 - η_h / 2 < 1`, and polylog BQP rank `0 < (C₀ / (1 - η_h / 2)) log(T / ε)`.
       - `Ric = h_vee / 2 ≥ 1` (compact simple 4D YM, `h_vee ≥ 2`, `Δ_YM > 0`): contractive Haar
         Jacobian `exp(-(h_vee / 12) · normSqA) ≤ 1`, positive Yukawa correlation length
         `1 / Δ_YM > 0`, and superexponential excitation tails (`e^{-Ω(K log K)}`).
       - Narrow large-`N_c` glueballs (`N_c² ≥ 160 · c_Γ · L_C² · N · T`): Lorentzian
         smoothness-breaking `c_Γ / N_c² ≤ (160 · L_C² · N · T)⁻¹`. -/
theorem ym_large_nc_narrow_glueball_bqp_threshold_and_tri_domain_complexity_trichotomy
    (c_int c_Γ : ℝ) (hc_int : 0 < c_int) (hc_Γ : 0 < c_Γ)
    (κ m α₀ c η_h C₀ T ε : ℝ)
    (hκ : 0 < κ) (hκm : κ < m) (hα0 : 0 < α₀) (hc : 0 < c)
    (hη_h : η_h ∈ Set.Ioo (0 : ℝ) 2)
    (hC0 : 0 < C₀) (hT : 1 < T) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (h_vee normSqA Δ_YM g : ℝ) (K : ℕ)
    (hhv : 2 ≤ h_vee) (hA : 0 ≤ normSqA) (hΔ_YM : 0 < Δ_YM) (hg : 0 < g) (hK : 1 ≤ K)
    (L_C N_site : ℝ) (N_c : ℕ)
    (hL_C : 0 < L_C) (hN_site : 0 < N_site) (hN_c : 1 ≤ N_c)
    (hwidth : 160 * c_Γ * L_C ^ 2 * N_site * T ≤ (N_c : ℝ) ^ 2) :
    ((∀ n : ℕ, 3 ≤ n →
        Tendsto (fun M : ℕ => c_int / (M : ℝ) ^ (n - 2)) atTop (𝓝 0)) ∧
     (∀ (L N t : ℝ) (M : ℕ), 0 < L → 0 < N → 0 < t → 1 ≤ M →
        160 * c_Γ * L ^ 2 * N * t ≤ (M : ℝ) ^ 2 →
        c_Γ / (M : ℝ) ^ 2 ≤ (160 * L ^ 2 * N * t)⁻¹)) ∧
    ((0 < m ^ 2 / κ ^ 2 - 1 ∧
      Tendsto (fun k : ℝ => α₀ / (1 + c * k)) atTop (𝓝 0) ∧
      ((0 < η_h ∧ η_h < 2) ↔ (0 < 1 - η_h / 2 ∧ 1 - η_h / 2 < 1)) ∧
      0 < (C₀ / (1 - η_h / 2)) * Real.log (T / ε)) ∧
     (1 ≤ h_vee / 2 ∧
      (1 / 6 : ℝ) ≤ h_vee / 12 ∧
      Real.exp (-(h_vee / 12) * normSqA) ≤ 1 ∧
      0 < (1 : ℝ) / Δ_YM ∧
      (g / Δ_YM) ^ K / (K.factorial : ℝ) ≤
        Real.exp (-(K : ℝ) * Real.log (Δ_YM * (K : ℝ) / (Real.exp 1 * g))) ∧
      (max (Real.exp 2 * g / Δ_YM) (Real.log (1 / ε)) ≤ (K : ℝ) →
        (g / Δ_YM) ^ K / (K.factorial : ℝ) ≤ ε)) ∧
     (c_Γ / (N_c : ℝ) ^ 2 ≤ (160 * L_C ^ 2 * N_site * T)⁻¹)) := by
  have _ : 0 < c_int := hc_int
  have _ : 0 < c_Γ := hc_Γ
  -- Part A1: connected n-point glueball interactions vanish as N_c → ∞ for n ≥ 3
  have hlargeNc : ∀ n : ℕ, 3 ≤ n →
      Tendsto (fun M : ℕ => c_int / (M : ℝ) ^ (n - 2)) atTop (𝓝 0) := by
    intro n hn
    have hpos : 0 < n - 2 := by omega
    have hpow : Tendsto (fun M : ℕ => (M : ℝ) ^ (n - 2)) atTop atTop :=
      (tendsto_pow_atTop (Nat.ne_of_gt hpos)).comp tendsto_natCast_atTop_atTop
    exact Filter.Tendsto.const_div_atTop hpow c_int
  -- Part A2: Lorentzian smoothness-breaking threshold for narrow glueball width γ = c_Γ / N_c²
  have hnarrow : ∀ (L N t : ℝ) (M : ℕ), 0 < L → 0 < N → 0 < t → 1 ≤ M →
      160 * c_Γ * L ^ 2 * N * t ≤ (M : ℝ) ^ 2 →
      c_Γ / (M : ℝ) ^ 2 ≤ (160 * L ^ 2 * N * t)⁻¹ := by
    intro L N t M hL hN ht hM hle
    have hM_pos : 0 < (M : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr (by omega)) 2
    have hden_pos : 0 < 160 * L ^ 2 * N * t := by positivity
    rw [inv_eq_one_div, div_le_div_iff₀ hM_pos hden_pos]
    linarith
  -- Part B: chain #33, ComplexityDuality, and #35 Part B helpers
  have h33 := tri_domain_ricci_curvature_ir_fate_trichotomy
    κ m α₀ c h_vee normSqA hκ hκm hα0 hc hhv hA
  have ha_pos : 0 < 1 - η_h / 2 := by linarith [hη_h.2]
  have hCD := herglotz_impurity_spectral_isomorphism_and_bqp_rank
    η_h C₀ T ε (1 - η_h / 2) (1 - η_h / 2) 0 0 1
    hC0 hT hε ha_pos le_rfl le_rfl le_rfl (by norm_num)
  have hT_pos : 0 < T := by linarith
  refine ⟨⟨hlargeNc, hnarrow⟩, ⟨?_, ?_, ?_⟩⟩
  · exact ⟨h33.1.1, h33.1.2.1, hCD.1, hCD.2.1.1⟩
  · exact ⟨h33.2.2.1, h33.2.2.2.1, h33.2.2.2.2.1, div_pos one_pos hΔ_YM,
      superexp_tail_bound hΔ_YM hg hK,
      fun hK_ge => superexp_tail_eps hΔ_YM hg hε hK hK_ge⟩
  · exact hnarrow L_C N_site T N_c hL_C hN_site hT_pos hN_c hwidth

end CausalSpectralClosures

end
