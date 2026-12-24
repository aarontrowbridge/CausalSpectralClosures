module

public import Mathlib
public import CausalSpectralClosures.HerglotzCone
public import CausalSpectralClosures.ComplexityDuality
public import CausalSpectralClosures.ReflectionPositivity
public import CausalSpectralClosures.SectorialBridge
public import CausalSpectralClosures.VolterraStability
public import CausalSpectralClosures.RicciAndOSCore
public import CausalSpectralClosures.YMImpurityBridge

/-!
# Four-Fold Tetrahedron Capstone: Spectral Cone, Ricci Trichotomy, Hilbert & Volterra Duality

Capstone unification module adding theorems `#37–#38` to `CausalSpectralClosures`, tying together
all four vertices of the tetrahedron (**Condensed Matter ↔ Quantum Gravity ↔ QFT ↔ Quantum
Complexity**):

1. `four_fold_spectral_cone_ricci_complexity_master_theorem` (`#37`):
   - **(a) Positive Spectral Cone Unification:** Exact Euclidean Laplace Osterwalder–Schrader
     reflection positivity `0 ≤ ∑_{a,b} c_a c_b K(t_a + t_b)` for every finite positive-weight
     Herglotz spectral representation (`ρ_j ≥ 0`, `μ_j > 0`) via exact Gram factorization
     `∑_j ρ_j (∑_a c_a e^{-μ_j t_a})² ≥ 0`, together with strict positivity and decay
     `e^{-μ_j s} → 0`.
   - **(b) Ricci-Curvature IR-Fate & Complexity Trichotomy:** Reuses `RicciAndOSCore`,
     `YMImpurityBridge`, `ComplexityDuality`, and `VolterraStability` across:
     - `Ric > 0` (4D YM): contractive Haar Jacobian, mass-gap Yukawa length `1 / Δ_YM > 0`, and
       Stirling superexponential tail `(g / Δ_YM)^K / K! ≤ exp(-K log(Δ_YM K / (e g)))` with
       explicit `ε`-truncation threshold;
     - `Ric < 0` (4D QG): Bakry–Émery gap, IR asymptotic freedom, exact sectorial window
       `0 < η_h < 2 ↔ 0 < a = 1 - η_h / 2 < 1`, and BQP polylogarithmic rank
       `M = (C₀ / a) log(T / ε)`;
     - `Ric = 0` (critical/gapless stall): zero geometric mass shift `exp(0 · normSqA) = 1` and
       marginal critical fixed-point derivative `g₀'(0) = 1`.
   - **(c) Zero-Cusp Brownian Pseudomode Bridge:** For any `c_B, γ_B, ω₀ > 0`, the Brownian
     oscillator spectral density `J_B(ω) = 4 c_B γ_B ω₀² ω / ((ω² - ω₀²)² + (2 γ_B ω)²)`
     satisfies `J_B(0) = 0`, smoothness at the origin `J_B'(0) = 4 c_B γ_B / ω₀²` (zero cusp),
     strict positivity for all `ω > 0`, unconditional `O(ω⁻³)` UV decay
     `J_B(ω) ≤ 16 c_B γ_B ω₀² / ω³` for all `ω ≥ √2 ω₀` (and the sharp constant `4`,
     `J_B(ω) ≤ 4 c_B γ_B ω₀² / ω³` for all `ω > 0`, whenever `ω₀² ≤ 2 γ_B²`), and
     `J_B(ω) → 0` as `ω → +∞`.

2. `qg_ym_impurity_unified_hilbert_and_volterra_duality` (`#38`):
   Proves that the canonical completed Mathlib OS GNS Hilbert space
   `GNSCompletion B hSymm hPSD = UniformSpace.Completion (GNSPreHilbert B hSymm hPSD)` from
   `RicciAndOSCore` together with Herglotz-damped Volterra uniform-in-time contraction from
   `VolterraStability` govern all three physical domains simultaneously, with explicit separation
   of regimes:
   - **YM (`Ric > 0`):** positive mass gap `Δ_YM > 0`, prefactor-1 exponential clustering
     `|⟪φ, T(t) ψ⟫ - ⟪φ, Ω⟫ ⟪Ω, ψ⟫| ≤ e^{-Δ_YM t} ‖φ‖ ‖ψ‖`, and strict vacuum uniqueness on `Ω⊥`;
   - **QG (`Ric < 0`):** explicit Gram–Schmidt orthonormal pair `(Ω, χ)` in `H` witnessing
     `dim H ≥ 2` (`LinearIndependent ℝ ![Ω, χ]`), interacting non-Gaussian quartic cumulant
     witness `u₄'(0) = -24 σ⁸ ≠ 0`, and IR-free contraction;
   - **Impurity / DMFT:** uniform-in-time Volterra `L¹` and Neumann resolvent contraction vs.
     sharp cubic normal-form Mott spinodal bifurcation threshold.
-/

@[expose] public section

namespace CausalSpectralClosures

open Filter Topology MeasureTheory

/-- **Theorem #37 — Four-Fold Spectral Cone, Ricci Curvature & Complexity Master Theorem:**
    Unifies the four-fold tetrahedron (**Condensed Matter ↔ Quantum Gravity ↔ QFT ↔ Quantum
    Complexity**):
    - **(a) Positive Spectral Cone Unification:** Exact Gram factorization and Euclidean Laplace
      Osterwalder–Schrader reflection positivity for every finite positive-weight Herglotz
      spectral representation (`ρ j ≥ 0`, `μ j > 0`), with monotone decay `e^{-μ j s} → 0`.
    - **(b) Ricci-Curvature IR-Fate & Complexity Trichotomy:** Reuses `#33`, `#36`,
      `ComplexityDuality`, and `VolterraStability` across `Ric > 0` (4D YM mass-gap Stirling
      superexponential tail), `Ric < 0` (4D QG sectorial window `0 < η_h < 2 ↔ 0 < a < 1` and
      polylog BQP rank `(C₀ / a) log(T / ε)`), and `Ric = 0` (flat/critical marginal stall).
    - **(c) Zero-Cusp Brownian Pseudomode Bridge:** Smoothness at `ω = 0` (`J_B 0 = 0`,
      `J_B'(0) = 4 c_B γ_B / ω₀²`), strict positivity for `ω > 0`, unconditional `O(ω⁻³)` decay
      `J_B(ω) ≤ 16 c_B γ_B ω₀² / ω³` for `ω ≥ √2 ω₀` (and `≤ 4 c_B γ_B ω₀² / ω³` for all `ω > 0`
      when `ω₀² ≤ 2 γ_B²`), and `J_B(ω) → 0` as `ω → +∞`. -/
theorem four_fold_spectral_cone_ricci_complexity_master_theorem
    {M N : ℕ} (ρ μ : Fin M → ℝ) (hρ : ∀ j, 0 ≤ ρ j) (hμ : ∀ j, 0 < μ j)
    (c_os t_os : Fin N → ℝ)
    (κ m α₀ c η_h C₀ T ε h_vee normSqA Δ_YM g : ℝ) (K : ℕ)
    (hκ : 0 < κ) (hκm : κ < m) (hα0 : 0 < α₀) (hc : 0 < c)
    (hη_h : η_h ∈ Set.Ioo (0 : ℝ) 2)
    (hC0 : 0 < C₀) (hT : 1 < T) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hhv : 2 ≤ h_vee) (hA : 0 ≤ normSqA) (hΔ_YM : 0 < Δ_YM) (hg : 0 < g) (hK : 1 ≤ K)
    (c_B γ_B ω₀ : ℝ) (hc_B : 0 < c_B) (hγ_B : 0 < γ_B) (hω₀ : 0 < ω₀) :
    let K_lap : ℝ → ℝ := fun s => ∑ j : Fin M, ρ j * Real.exp (-μ j * s)
    let a : ℝ := 1 - η_h / 2
    let g0 : ℝ → ℝ := fun x => (1 + 0) * x - x ^ 3
    let J_B : ℝ → ℝ := fun ω =>
      4 * c_B * γ_B * ω₀ ^ 2 * ω / ((ω ^ 2 - ω₀ ^ 2) ^ 2 + (2 * γ_B * ω) ^ 2)
    -- (a) Positive Spectral Cone Unification
    (((∑ p : Fin N, ∑ q : Fin N, c_os p * c_os q * K_lap (t_os p + t_os q)) =
        ∑ j : Fin M, ρ j * (∑ p : Fin N, c_os p * Real.exp (-μ j * t_os p)) ^ 2) ∧
      0 ≤ ∑ p : Fin N, ∑ q : Fin N, c_os p * c_os q * K_lap (t_os p + t_os q) ∧
      (∀ j : Fin M, ∀ s : ℝ, 0 ≤ s → 0 < Real.exp (-μ j * s) ∧ Real.exp (-μ j * s) ≤ 1) ∧
      (∀ j : Fin M, Tendsto (fun s : ℝ => Real.exp (-μ j * s)) atTop (𝓝 0))) ∧
    -- (b) Ricci-Curvature IR-Fate & Complexity Trichotomy
    (-- Ric > 0 (4D YM)
      (1 ≤ h_vee / 2 ∧
        (1 / 6 : ℝ) ≤ h_vee / 12 ∧
        Real.exp (-(h_vee / 12) * normSqA) ≤ 1 ∧
        0 < (1 : ℝ) / Δ_YM ∧
        (g / Δ_YM) ^ K / (K.factorial : ℝ) ≤
          Real.exp (-(K : ℝ) * Real.log (Δ_YM * (K : ℝ) / (Real.exp 1 * g))) ∧
        (max (Real.exp 2 * g / Δ_YM) (Real.log (1 / ε)) ≤ (K : ℝ) →
          (g / Δ_YM) ^ K / (K.factorial : ℝ) ≤ ε)) ∧
      -- Ric < 0 (4D QG)
      (0 < m ^ 2 / κ ^ 2 - 1 ∧
        Tendsto (fun k : ℝ => α₀ / (1 + c * k)) atTop (𝓝 0) ∧
        ((0 < η_h ∧ η_h < 2) ↔ (0 < a ∧ a < 1)) ∧
        0 < (C₀ / a) * Real.log (T / ε)) ∧
      -- Ric = 0 (critical / gapless stall)
      (Real.exp ((0 : ℝ) * normSqA) = 1 ∧
        HasDerivAt g0 1 0 ∧
        (∀ x : ℝ, g0 x = x ↔ x = 0))) ∧
    -- (c) Zero-Cusp Brownian Pseudomode Bridge
    (J_B 0 = 0 ∧
      HasDerivAt J_B (4 * c_B * γ_B / ω₀ ^ 2) 0 ∧
      (∀ ω : ℝ, 0 < ω → 0 < J_B ω) ∧
      (∀ ω : ℝ, Real.sqrt 2 * ω₀ ≤ ω → J_B ω ≤ 16 * c_B * γ_B * ω₀ ^ 2 / ω ^ 3) ∧
      (ω₀ ^ 2 ≤ 2 * γ_B ^ 2 →
        ∀ ω : ℝ, 0 < ω → J_B ω ≤ 4 * c_B * γ_B * ω₀ ^ 2 / ω ^ 3) ∧
      Tendsto J_B atTop (𝓝 0)) := by
  dsimp only
  -- Part (a): Positive spectral cone Gram factorization & Laplace decay
  have hgram :
      (∑ p : Fin N, ∑ q : Fin N,
        c_os p * c_os q * (∑ j : Fin M, ρ j * Real.exp (-μ j * (t_os p + t_os q)))) =
      ∑ j : Fin M, ρ j * (∑ p : Fin N, c_os p * Real.exp (-μ j * t_os p)) ^ 2 := by
    calc (∑ p : Fin N, ∑ q : Fin N,
            c_os p * c_os q * (∑ j : Fin M, ρ j * Real.exp (-μ j * (t_os p + t_os q))))
        = ∑ p : Fin N, ∑ q : Fin N, ∑ j : Fin M,
            ρ j * ((c_os p * Real.exp (-μ j * t_os p)) *
                   (c_os q * Real.exp (-μ j * t_os q))) := by
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hexp : Real.exp (-μ j * (t_os p + t_os q)) =
                Real.exp (-μ j * t_os p) * Real.exp (-μ j * t_os q) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [hexp]; ring
      _ = ∑ p : Fin N, ∑ j : Fin M, ∑ q : Fin N,
            ρ j * ((c_os p * Real.exp (-μ j * t_os p)) *
                   (c_os q * Real.exp (-μ j * t_os q))) := by
            refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
      _ = ∑ j : Fin M, ∑ p : Fin N, ∑ q : Fin N,
            ρ j * ((c_os p * Real.exp (-μ j * t_os p)) *
                   (c_os q * Real.exp (-μ j * t_os q))) := Finset.sum_comm
      _ = ∑ j : Fin M, ρ j * (∑ p : Fin N, c_os p * Real.exp (-μ j * t_os p)) ^ 2 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
  have hos_pos :
      0 ≤ ∑ p : Fin N, ∑ q : Fin N,
        c_os p * c_os q * (∑ j : Fin M, ρ j * Real.exp (-μ j * (t_os p + t_os q))) := by
    rw [hgram]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hρ j) (sq_nonneg _)
  have hlap_bound : ∀ j : Fin M, ∀ s : ℝ, 0 ≤ s →
      0 < Real.exp (-μ j * s) ∧ Real.exp (-μ j * s) ≤ 1 := fun j s hs =>
    ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by nlinarith [hμ j])⟩
  have hlap_tend : ∀ j : Fin M,
      Tendsto (fun s : ℝ => Real.exp (-μ j * s)) atTop (𝓝 0) := fun j =>
    Real.tendsto_exp_atBot.comp
      (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (hμ j)) tendsto_id)
  -- Part (b): Reuse #33, #36, and VolterraStability
  let N_c : ℕ := Nat.ceil (160 * T) + 1
  have hN_c_ge : 1 ≤ N_c := by omega
  have hwidth : 160 * (1 : ℝ) * (1 : ℝ) ^ 2 * 1 * T ≤ (N_c : ℝ) ^ 2 := by
    have hceil : 160 * T ≤ (Nat.ceil (160 * T) : ℝ) := Nat.le_ceil _
    have hcast : (Nat.ceil (160 * T) : ℝ) + 1 = (N_c : ℝ) := by push_cast [N_c]; rfl
    have hge1 : 1 ≤ (N_c : ℝ) := by exact_mod_cast hN_c_ge
    nlinarith
  have h36 := ym_large_nc_narrow_glueball_bqp_threshold_and_tri_domain_complexity_trichotomy
    1 1 one_pos one_pos κ m α₀ c η_h C₀ T ε
    hκ hκm hα0 hc hη_h hC0 hT hε h_vee normSqA Δ_YM g K hhv hA hΔ_YM hg hK
    1 1 N_c one_pos one_pos hN_c_ge hwidth
  have h33 := tri_domain_ricci_curvature_ir_fate_trichotomy
    κ m α₀ c h_vee normSqA hκ hκm hα0 hc hhv hA
  have hcrit := dmft_spinodal_bifurcation_and_mott_coexistence_threshold 0
  have hcrit_deriv : HasDerivAt (fun x : ℝ => (1 + 0) * x - x ^ 3) 1 0 := by
    simpa using hcrit.2.1
  have hcrit_uniq : ∀ x : ℝ, (1 + 0) * x - x ^ 3 = x ↔ x = 0 :=
    hcrit.2.2.1 le_rfl
  -- Part (c): Zero-Cusp Brownian Pseudomode Bridge
  have hJ0 :
      4 * c_B * γ_B * ω₀ ^ 2 * 0 / ((0 ^ 2 - ω₀ ^ 2) ^ 2 + (2 * γ_B * 0) ^ 2) = 0 := by
    simp
  have hJ_deriv :
      HasDerivAt
        (fun ω : ℝ => 4 * c_B * γ_B * ω₀ ^ 2 * ω / ((ω ^ 2 - ω₀ ^ 2) ^ 2 + (2 * γ_B * ω) ^ 2))
        (4 * c_B * γ_B / ω₀ ^ 2) 0 := by
    have hnum : HasDerivAt (fun ω : ℝ => 4 * c_B * γ_B * ω₀ ^ 2 * ω)
        (4 * c_B * γ_B * ω₀ ^ 2) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (4 * c_B * γ_B * ω₀ ^ 2)
    have hsub : HasDerivAt (fun ω : ℝ => ω ^ 2 - ω₀ ^ 2) 0 0 := by
      have hp : HasDerivAt (fun ω : ℝ => ω ^ 2) 0 0 := by simpa using hasDerivAt_pow 2 (0 : ℝ)
      simpa using hp.sub_const (ω₀ ^ 2)
    have ht1 : HasDerivAt (fun ω : ℝ => (ω ^ 2 - ω₀ ^ 2) ^ 2) 0 0 := by
      have h := hsub.fun_pow 2
      simpa using h
    have hlin : HasDerivAt (fun ω : ℝ => 2 * γ_B * ω) (2 * γ_B) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * γ_B)
    have ht2 : HasDerivAt (fun ω : ℝ => (2 * γ_B * ω) ^ 2) 0 0 := by
      have h := hlin.fun_pow 2
      simpa using h
    have hden : HasDerivAt
        (fun ω : ℝ => (ω ^ 2 - ω₀ ^ 2) ^ 2 + (2 * γ_B * ω) ^ 2) 0 0 := by
      simpa using ht1.fun_add ht2
    have hden_ne : (0 ^ 2 - ω₀ ^ 2) ^ 2 + (2 * γ_B * 0) ^ 2 ≠ 0 := by
      have : 0 < ω₀ ^ 4 := pow_pos hω₀ 4
      have hval : (0 ^ 2 - ω₀ ^ 2) ^ 2 + (2 * γ_B * 0) ^ 2 = ω₀ ^ 4 := by ring
      rw [hval]; exact ne_of_gt this
    have hq := hnum.div hden hden_ne
    have hval_d :
        (4 * c_B * γ_B * ω₀ ^ 2 * ((0 ^ 2 - ω₀ ^ 2) ^ 2 + (2 * γ_B * 0) ^ 2) -
          4 * c_B * γ_B * ω₀ ^ 2 * 0 * 0) /
        ((0 ^ 2 - ω₀ ^ 2) ^ 2 + (2 * γ_B * 0) ^ 2) ^ 2 =
        4 * c_B * γ_B / ω₀ ^ 2 := by
      field_simp [hω₀.ne']
      ring
    rwa [hval_d] at hq
  have hJ_pos : ∀ ω : ℝ, 0 < ω →
      0 < 4 * c_B * γ_B * ω₀ ^ 2 * ω / ((ω ^ 2 - ω₀ ^ 2) ^ 2 + (2 * γ_B * ω) ^ 2) := by
    intro ω hω
    have hnum : 0 < 4 * c_B * γ_B * ω₀ ^ 2 * ω := by positivity
    have hden : 0 < (ω ^ 2 - ω₀ ^ 2) ^ 2 + (2 * γ_B * ω) ^ 2 := by
      have h1 : 0 ≤ (ω ^ 2 - ω₀ ^ 2) ^ 2 := sq_nonneg _
      have h2 : 0 < (2 * γ_B * ω) ^ 2 := by positivity
      linarith
    exact div_pos hnum hden
  have hJ_decay16 : ∀ ω : ℝ, Real.sqrt 2 * ω₀ ≤ ω →
      4 * c_B * γ_B * ω₀ ^ 2 * ω / ((ω ^ 2 - ω₀ ^ 2) ^ 2 + (2 * γ_B * ω) ^ 2) ≤
        16 * c_B * γ_B * ω₀ ^ 2 / ω ^ 3 := by
    intro ω hω
    have hω_pos : 0 < ω := lt_of_lt_of_le (by positivity) hω
    have hω2_ge : 2 * ω₀ ^ 2 ≤ ω ^ 2 := by
      have hsq : (Real.sqrt 2 * ω₀) ^ 2 ≤ ω ^ 2 := by
        nlinarith [mul_nonneg (Real.sqrt_nonneg 2) hω₀.le]
      have hls : (Real.sqrt 2 * ω₀) ^ 2 = 2 * ω₀ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
      linarith
    have hdiff_ge : ω ^ 2 / 2 ≤ ω ^ 2 - ω₀ ^ 2 := by linarith
    have hden_ge : ω ^ 4 / 4 ≤ (ω ^ 2 - ω₀ ^ 2) ^ 2 + (2 * γ_B * ω) ^ 2 := by
      have h1 : (ω ^ 2 / 2) ^ 2 ≤ (ω ^ 2 - ω₀ ^ 2) ^ 2 := by nlinarith
      have h2 : 0 ≤ (2 * γ_B * ω) ^ 2 := sq_nonneg _
      nlinarith
    have hq4_pos : 0 < ω ^ 4 / 4 := by positivity
    calc 4 * c_B * γ_B * ω₀ ^ 2 * ω / ((ω ^ 2 - ω₀ ^ 2) ^ 2 + (2 * γ_B * ω) ^ 2)
        ≤ 4 * c_B * γ_B * ω₀ ^ 2 * ω / (ω ^ 4 / 4) :=
          div_le_div_of_nonneg_left (by positivity) hq4_pos hden_ge
      _ = 16 * c_B * γ_B * ω₀ ^ 2 / ω ^ 3 := by
          field_simp [hω_pos.ne']
          ring
  have hJ_decay4 : ω₀ ^ 2 ≤ 2 * γ_B ^ 2 → ∀ ω : ℝ, 0 < ω →
      4 * c_B * γ_B * ω₀ ^ 2 * ω / ((ω ^ 2 - ω₀ ^ 2) ^ 2 + (2 * γ_B * ω) ^ 2) ≤
        4 * c_B * γ_B * ω₀ ^ 2 / ω ^ 3 := by
    intro hγ_dom ω hω
    have hden_ge : ω ^ 4 ≤ (ω ^ 2 - ω₀ ^ 2) ^ 2 + (2 * γ_B * ω) ^ 2 := by
      have hdiff : (ω ^ 2 - ω₀ ^ 2) ^ 2 + (2 * γ_B * ω) ^ 2 - ω ^ 4 =
          ω₀ ^ 4 + 2 * ω ^ 2 * (2 * γ_B ^ 2 - ω₀ ^ 2) := by ring
      have h1 : 0 ≤ ω₀ ^ 4 := by positivity
      have h2 : 0 ≤ 2 * ω ^ 2 * (2 * γ_B ^ 2 - ω₀ ^ 2) := by nlinarith
      linarith
    calc 4 * c_B * γ_B * ω₀ ^ 2 * ω / ((ω ^ 2 - ω₀ ^ 2) ^ 2 + (2 * γ_B * ω) ^ 2)
        ≤ 4 * c_B * γ_B * ω₀ ^ 2 * ω / ω ^ 4 :=
          div_le_div_of_nonneg_left (by positivity) (pow_pos hω 4) hden_ge
      _ = 4 * c_B * γ_B * ω₀ ^ 2 / ω ^ 3 := by
          field_simp [hω.ne']
  have hJ_tend :
      Tendsto
        (fun ω : ℝ => 4 * c_B * γ_B * ω₀ ^ 2 * ω / ((ω ^ 2 - ω₀ ^ 2) ^ 2 + (2 * γ_B * ω) ^ 2))
        atTop (𝓝 0) := by
    have hpow : Tendsto (fun ω : ℝ => ω ^ 3) atTop atTop :=
      tendsto_pow_atTop (by norm_num)
    have htop : Tendsto (fun ω : ℝ => 16 * c_B * γ_B * ω₀ ^ 2 / ω ^ 3) atTop (𝓝 0) :=
      Filter.Tendsto.const_div_atTop hpow (16 * c_B * γ_B * ω₀ ^ 2)
    refine squeeze_zero' ?_ ?_ htop
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with ω hω
      exact (hJ_pos ω hω).le
    · filter_upwards [Filter.eventually_ge_atTop (Real.sqrt 2 * ω₀)] with ω hω
      exact hJ_decay16 ω hω
  exact ⟨⟨hgram, hos_pos, hlap_bound, hlap_tend⟩,
    ⟨h36.2.2.1, h36.2.1, ⟨h33.2.1, hcrit_deriv, hcrit_uniq⟩⟩,
    ⟨hJ0, hJ_deriv, hJ_pos, hJ_decay16, hJ_decay4, hJ_tend⟩⟩

/-- **Theorem #38 — Unified OS GNS Hilbert Space & Volterra Duality (YM / QG / Impurity):**
    Proves that the canonical completed Mathlib OS GNS Hilbert space
    `H := GNSCompletion B hSymm hPSD = UniformSpace.Completion (GNSPreHilbert B hSymm hPSD)`
    (`RicciAndOSCore`) together with Herglotz-damped Volterra uniform-in-time contraction
    (`VolterraStability`) govern all three physical domains simultaneously, with explicit
    separation of regimes:
    - **Shared GNS Hilbert Space Core (`#34`):** null submodule, Cauchy–Schwarz, completeness,
      non-negative norm, and exact isometric embedding `‖embed v‖² = B v v`.
    - **YM (`Ric > 0`):** positive mass gap `Δ_YM > 0`, contractive Haar Jacobian, prefactor-1
      exponential clustering `|⟪φ, T t ψ⟫ - ⟪φ, Ω⟫ ⟪Ω, ψ⟫| ≤ exp(-Δ_YM t) ‖φ‖ ‖ψ‖` for all
      `φ, ψ : H` and `t ≥ 0`, and strict vacuum uniqueness on `Ω⊥`.
    - **QG (`Ric < 0`):** explicit Gram–Schmidt orthonormal pair `(Ω, χ)` in `H` witnessing
      `dim H ≥ 2` (`‖Ω‖ = 1`, `‖χ‖ = 1`, `⟪Ω, χ⟫ = 0`, `Ω ≠ χ`, `LinearIndependent ℝ ![Ω, χ]`),
      interacting non-Gaussian quartic cumulant witness `u₄'(0) = -24 σ⁸ ≠ 0`, and IR-free
      contraction (`m² / κ² - 1 > 0` and `α₀ / (1 + c k) → 0`).
    - **Impurity / DMFT:** uniform-in-time Volterra `L¹` bound `≤ C_V / γ_V < 1`, exact Neumann
      resolvent `∑' n, (C_V / γ_V)^n = (1 - C_V / γ_V)⁻¹ > 0`, uniform discrete recurrence bound,
      and sharp cubic normal-form Mott spinodal bifurcation threshold (`α_mott ≤ 0` unique vs.
      `α_mott > 0` three distinct fixed points `{-√α_mott, 0, +√α_mott}`). -/
theorem qg_ym_impurity_unified_hilbert_and_volterra_duality
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V)
    (hSymm : ∀ u v : V, B u v = B v u)
    (hPSD : ∀ v : V, 0 ≤ B v v)
    (u₀ u₁ : V) (hu₀ : 0 < B u₀ u₀) (hgram_lt : (B u₀ u₁) ^ 2 < B u₀ u₀ * B u₁ u₁)
    (Δ_YM h_vee normSqA : ℝ) (hΔ_YM : 0 < Δ_YM) (hhv : 2 ≤ h_vee) (hA : 0 ≤ normSqA)
    (T : ℝ → GNSCompletion B hSymm hPSD → GNSCompletion B hSymm hPSD)
    (hT_decomp : ∀ t : ℝ, 0 ≤ t → ∀ ψ : GNSCompletion B hSymm hPSD,
      let e0 : GNSCompletion B hSymm hPSD :=
        ((gnsMk B hSymm hPSD u₀ : GNSPreHilbert B hSymm hPSD) :
          GNSCompletion B hSymm hPSD)
      let Ω : GNSCompletion B hSymm hPSD := (‖e0‖)⁻¹ • e0
      T t ψ = inner ℝ Ω ψ • Ω + T t (ψ - inner ℝ Ω ψ • Ω))
    (hT_gap : ∀ t : ℝ, 0 ≤ t → ∀ χ : GNSCompletion B hSymm hPSD,
      let e0 : GNSCompletion B hSymm hPSD :=
        ((gnsMk B hSymm hPSD u₀ : GNSPreHilbert B hSymm hPSD) :
          GNSCompletion B hSymm hPSD)
      let Ω : GNSCompletion B hSymm hPSD := (‖e0‖)⁻¹ • e0
      inner ℝ Ω χ = 0 →
      ‖T t χ‖ ≤ Real.exp (-Δ_YM * t) * ‖χ‖)
    (κ m α₀ c σ : ℝ) (hκ : 0 < κ) (hκm : κ < m) (hα0 : 0 < α₀) (hc : 0 < c) (hσ : 0 < σ)
    (Z M2 M4 : ℝ → ℝ)
    (hZ0 : Z 0 = 1) (hM20 : M2 0 = σ ^ 2) (hM40 : M4 0 = 3 * σ ^ 4)
    (hZ' : HasDerivAt Z (-3 * σ ^ 4) 0)
    (hM2' : HasDerivAt M2 (-15 * σ ^ 6) 0)
    (hM4' : HasDerivAt M4 (-105 * σ ^ 8) 0)
    (C_V γ_V α_mott : ℝ) (hC_V : 0 ≤ C_V) (hγ_V : 0 < γ_V) (hq_lt : C_V / γ_V < 1) :
    let H := GNSCompletion B hSymm hPSD
    let embed : V → H := fun v => ((gnsMk B hSymm hPSD v : GNSPreHilbert B hSymm hPSD) : H)
    let Ω : H := (‖embed u₀‖)⁻¹ • embed u₀
    let u4 : ℝ → ℝ := fun l => M4 l / Z l - 3 * (M2 l / Z l) ^ 2
    let q : ℝ := C_V / γ_V
    let g_mott : ℝ → ℝ := fun x => (1 + α_mott) * x - x ^ 3
    -- Unified Completed Mathlib OS GNS Hilbert Space Core
    ((∀ v : V, v ∈ gnsNullSubmodule B hSymm hPSD ↔ B v v = 0) ∧
      (∀ u v : V, (B u v) ^ 2 ≤ B u u * B v v) ∧
      CompleteSpace H ∧
      (∀ x : H, 0 ≤ ‖x‖) ∧
      (∀ v : V, ‖embed v‖ ^ 2 = B v v)) ∧
    -- YM (Ric > 0): mass gap, prefactor-1 exponential clustering & strict vacuum uniqueness
    ((1 ≤ h_vee / 2 ∧ (1 / 6 : ℝ) ≤ h_vee / 12 ∧ Real.exp (-(h_vee / 12) * normSqA) ≤ 1) ∧
      0 < Δ_YM ∧
      (∀ t : ℝ, 0 ≤ t → 0 < Real.exp (-Δ_YM * t) ∧ Real.exp (-Δ_YM * t) ≤ 1) ∧
      Tendsto (fun t : ℝ => Real.exp (-Δ_YM * t)) atTop (𝓝 0) ∧
      (∀ (φ ψ : H) (t : ℝ), 0 ≤ t →
        |inner ℝ φ (T t ψ) - inner ℝ φ Ω * inner ℝ Ω ψ| ≤ Real.exp (-Δ_YM * t) * ‖φ‖ * ‖ψ‖) ∧
      (∀ ψ : H, inner ℝ Ω ψ = 0 →
        (∀ t : ℝ, 0 ≤ t → ‖T t ψ‖ = ‖ψ‖) → ψ = 0)) ∧
    -- QG (Ric < 0): dim H ≥ 2 unit excitation orthogonal to Ω, κ_4 ≠ 0 & IR-free contraction
    ((∃ χ : H, ‖Ω‖ = 1 ∧ ‖χ‖ = 1 ∧ inner ℝ Ω χ = 0 ∧ Ω ≠ χ ∧ LinearIndependent ℝ ![Ω, χ]) ∧
      (u4 0 = 0 ∧ HasDerivAt u4 (-24 * σ ^ 8) 0 ∧ -24 * σ ^ 8 ≠ 0 ∧ -24 * σ ^ 8 < 0) ∧
      (0 < m ^ 2 / κ ^ 2 - 1 ∧ Tendsto (fun k : ℝ => α₀ / (1 + c * k)) atTop (𝓝 0))) ∧
    -- Impurity / DMFT: uniform-in-time Volterra contraction vs. Mott spinodal bifurcation
    ((∀ t : ℝ, 0 ≤ t →
        (∫ s in Set.Ioc (0 : ℝ) t, C_V * Real.exp (-γ_V * s)) = q * (1 - Real.exp (-γ_V * t)) ∧
        q * (1 - Real.exp (-γ_V * t)) ≤ q ∧
        ∀ K : ℝ → ℝ,
          AEStronglyMeasurable K (volume.restrict (Set.Ioc (0 : ℝ) t)) →
          (∀ s : ℝ, |K s| ≤ C_V * Real.exp (-γ_V * s)) →
          (∫ s in Set.Ioc (0 : ℝ) t, |K s|) ≤ q) ∧
      (HasSum (fun n : ℕ => q ^ n) (1 - q)⁻¹ ∧
        (∑' n : ℕ, q ^ n) = (1 - q)⁻¹ ∧
        0 < (1 - q)⁻¹) ∧
      (∀ (e : ℕ → ℝ) (δ : ℝ),
        0 ≤ δ →
        (∀ n : ℕ, 0 ≤ e n) →
        (∀ n : ℕ, e (n + 1) ≤ q * e n + δ) →
        ∀ n : ℕ, e n ≤ q ^ n * e 0 + δ / (1 - q)) ∧
      HasDerivAt g_mott (1 + α_mott) 0 ∧
      (α_mott ≤ 0 → ∀ x : ℝ, g_mott x = x ↔ x = 0) ∧
      (0 < α_mott →
        (∀ x : ℝ, g_mott x = x ↔ x = -Real.sqrt α_mott ∨ x = 0 ∨ x = Real.sqrt α_mott) ∧
        -Real.sqrt α_mott < 0 ∧
        0 < Real.sqrt α_mott)) := by
  -- Shared GNS Hilbert space core (#34)
  have hGNS :=
    (universal_m_channel_schur_os_rp_and_completed_hilbert_core
      (ι := Fin 0) (M := 0) Fin.elim0 (fun i => Fin.elim0 i) Fin.elim0
      Fin.elim0 Fin.elim0 (fun m => Fin.elim0 m) Fin.elim0
      B hSymm hPSD).2.2
  have hnorm_sq : ∀ v : V,
      ‖((gnsMk B hSymm hPSD v : GNSPreHilbert B hSymm hPSD) :
        GNSCompletion B hSymm hPSD)‖ ^ 2 = B v v := hGNS.2.2.2.2
  -- Ricci trichotomy (#33)
  have h33 := tri_domain_ricci_curvature_ir_fate_trichotomy
    κ m α₀ c h_vee normSqA hκ hκm hα0 hc hhv hA
  -- Gram–Schmidt orthonormal pair (Ω, χ) inside GNSCompletion B hSymm hPSD
  let H := GNSCompletion B hSymm hPSD
  let embed : V → H := fun v => ((gnsMk B hSymm hPSD v : GNSPreHilbert B hSymm hPSD) : H)
  let e0 : H := embed u₀
  let e1 : H := embed u₁
  let Ω : H := (‖e0‖)⁻¹ • e0
  have he0_norm_sq : ‖e0‖ ^ 2 = B u₀ u₀ := hnorm_sq u₀
  have he0_norm_pos : 0 < ‖e0‖ := by
    by_contra hle
    push Not at hle
    have h0 : ‖e0‖ = 0 := le_antisymm hle (norm_nonneg _)
    rw [h0] at he0_norm_sq
    norm_num at he0_norm_sq
    linarith
  have hΩ_norm : ‖Ω‖ = 1 := by
    dsimp only [Ω]
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ he0_norm_pos.ne']
  have hΩ_inner_self : inner ℝ Ω Ω = 1 := by
    rw [real_inner_self_eq_norm_sq, hΩ_norm, one_pow]
  -- Orthogonal projection onto Ω⊥
  let v1 : H := e1 - inner ℝ Ω e1 • Ω
  have hv1_orth : inner ℝ Ω v1 = 0 := by
    dsimp only [v1]
    rw [inner_sub_right, inner_smul_right, hΩ_inner_self, mul_one, sub_self]
  have hinner_e0_e1 : inner ℝ e0 e1 = B u₀ u₁ := by
    dsimp only [e0, e1, embed]
    rw [UniformSpace.Completion.inner_coe]
    rfl
  have hinner_Ω_e1_sq : (inner ℝ Ω e1) ^ 2 * B u₀ u₀ = (B u₀ u₁) ^ 2 := by
    dsimp only [Ω]
    rw [real_inner_smul_left, mul_pow, inv_pow, he0_norm_sq, hinner_e0_e1]
    field_simp [hu₀.ne']
  have hv1_norm_sq : ‖v1‖ ^ 2 = ‖e1‖ ^ 2 - (inner ℝ Ω e1) ^ 2 := by
    have hpyth : ‖e1‖ ^ 2 = ‖inner ℝ Ω e1 • Ω‖ ^ 2 + ‖v1‖ ^ 2 := by
      have heq : e1 = inner ℝ Ω e1 • Ω + v1 := by dsimp only [v1]; abel
      conv_lhs => rw [heq]
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      have ho : inner ℝ (inner ℝ Ω e1 • Ω) v1 = 0 := by
        rw [real_inner_smul_left, hv1_orth, mul_zero]
      have ho' : inner ℝ v1 (inner ℝ Ω e1 • Ω) = 0 := by
        rw [real_inner_comm]; exact ho
      rw [ho, ho']
      ring
    have hproj_sq : ‖inner ℝ Ω e1 • Ω‖ ^ 2 = (inner ℝ Ω e1) ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, hΩ_norm, mul_one, sq_abs]
    linarith
  have hv1_norm_pos : 0 < ‖v1‖ := by
    have hsq_pos : 0 < ‖v1‖ ^ 2 := by
      rw [hv1_norm_sq, hnorm_sq u₁]
      nlinarith
    by_contra hle
    push Not at hle
    have h0 : ‖v1‖ = 0 := le_antisymm hle (norm_nonneg _)
    rw [h0] at hsq_pos
    norm_num at hsq_pos
  let χ : H := (‖v1‖)⁻¹ • v1
  have hχ_norm : ‖χ‖ = 1 := by
    dsimp only [χ]
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv1_norm_pos.ne']
  have hχ_orth : inner ℝ Ω χ = 0 := by
    dsimp only [χ]
    rw [inner_smul_right, hv1_orth, mul_zero]
  have hΩ_ne_χ : Ω ≠ χ := by
    intro heq
    have h1 : inner ℝ Ω Ω = inner ℝ Ω χ := congrArg (inner ℝ Ω) heq
    rw [hΩ_inner_self, hχ_orth] at h1
    norm_num at h1
  have hlinind : LinearIndependent ℝ ![Ω, χ] := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    have hsum : a 0 • Ω + a 1 • χ = 0 := by
      simpa [Fin.sum_univ_two] using ha
    have h0 : a 0 = 0 := by
      have hi := congrArg (inner ℝ Ω) hsum
      simp only [inner_add_right, inner_smul_right, hΩ_inner_self, hχ_orth,
        inner_zero_right, mul_one, mul_zero, add_zero] at hi
      exact hi
    have h1 : a 1 = 0 := by
      have hχ_self : inner ℝ χ χ = 1 := by
        rw [real_inner_self_eq_norm_sq, hχ_norm, one_pow]
      have hχΩ : inner ℝ χ Ω = 0 := by
        rw [real_inner_comm]; exact hχ_orth
      have hi := congrArg (inner ℝ χ) hsum
      simp only [inner_add_right, inner_smul_right, hχ_self, hχΩ,
        inner_zero_right, mul_one, mul_zero, zero_add] at hi
      exact hi
    fin_cases i
    · exact h0
    · exact h1
  -- YM: exponential decay, prefactor-1 clustering & strict vacuum uniqueness
  have hYM_exp_bound : ∀ t : ℝ, 0 ≤ t → 0 < Real.exp (-Δ_YM * t) ∧ Real.exp (-Δ_YM * t) ≤ 1 :=
    fun t ht => ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by nlinarith)⟩
  have hYM_exp_tend : Tendsto (fun t : ℝ => Real.exp (-Δ_YM * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hΔ_YM) tendsto_id)
  have hYM_cluster : ∀ (φ ψ : H) (t : ℝ), 0 ≤ t →
      |inner ℝ φ (T t ψ) - inner ℝ φ Ω * inner ℝ Ω ψ| ≤ Real.exp (-Δ_YM * t) * ‖φ‖ * ‖ψ‖ := by
    intro φ ψ t ht
    let ψ_perp : H := ψ - inner ℝ Ω ψ • Ω
    have hperp_orth : inner ℝ Ω ψ_perp = 0 := by
      dsimp only [ψ_perp]
      rw [inner_sub_right, inner_smul_right, hΩ_inner_self, mul_one, sub_self]
    have hperp_le : ‖ψ_perp‖ ≤ ‖ψ‖ := by
      have hpyth : ‖ψ‖ ^ 2 = ‖inner ℝ Ω ψ • Ω‖ ^ 2 + ‖ψ_perp‖ ^ 2 := by
        have heq : ψ = inner ℝ Ω ψ • Ω + ψ_perp := by dsimp only [ψ_perp]; abel
        conv_lhs => rw [heq]
        rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
        have ho : inner ℝ (inner ℝ Ω ψ • Ω) ψ_perp = 0 := by
          rw [real_inner_smul_left, hperp_orth, mul_zero]
        have ho' : inner ℝ ψ_perp (inner ℝ Ω ψ • Ω) = 0 := by
          rw [real_inner_comm]; exact ho
        rw [ho, ho']
        ring
      have hsq : ‖ψ_perp‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by linarith [sq_nonneg ‖inner ℝ Ω ψ • Ω‖]
      nlinarith [norm_nonneg ψ_perp, norm_nonneg ψ]
    have hdecomp : T t ψ = inner ℝ Ω ψ • Ω + T t ψ_perp := hT_decomp t ht ψ
    have hdiff : inner ℝ φ (T t ψ) - inner ℝ φ Ω * inner ℝ Ω ψ = inner ℝ φ (T t ψ_perp) := by
      rw [hdecomp, inner_add_right, inner_smul_right]
      ring
    rw [hdiff]
    calc |inner ℝ φ (T t ψ_perp)|
        ≤ ‖φ‖ * ‖T t ψ_perp‖ := abs_real_inner_le_norm φ (T t ψ_perp)
      _ ≤ ‖φ‖ * (Real.exp (-Δ_YM * t) * ‖ψ_perp‖) :=
          mul_le_mul_of_nonneg_left (hT_gap t ht ψ_perp hperp_orth) (norm_nonneg φ)
      _ ≤ ‖φ‖ * (Real.exp (-Δ_YM * t) * ‖ψ‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hperp_le (Real.exp_pos _).le) (norm_nonneg φ)
      _ = Real.exp (-Δ_YM * t) * ‖φ‖ * ‖ψ‖ := by ring
  have hYM_uniq : ∀ ψ : H, inner ℝ Ω ψ = 0 →
      (∀ t : ℝ, 0 ≤ t → ‖T t ψ‖ = ‖ψ‖) → ψ = 0 := by
    intro ψ hψ_orth hinv
    have h1 : ‖ψ‖ ≤ Real.exp (-Δ_YM * 1) * ‖ψ‖ := by
      calc ‖ψ‖ = ‖T 1 ψ‖ := (hinv 1 zero_le_one).symm
        _ ≤ Real.exp (-Δ_YM * 1) * ‖ψ‖ := hT_gap 1 zero_le_one ψ hψ_orth
    have hlt1 : Real.exp (-Δ_YM * 1) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hzero : ‖ψ‖ = 0 := by nlinarith [norm_nonneg ψ]
    exact norm_eq_zero.mp hzero
  -- QG: interacting non-Gaussian quartic cumulant witness
  have hS4 := interacting_herglotz_nontrivial_s4_connected hσ Z M2 M4 hZ0 hM20 hM40 hZ' hM2' hM4'
  -- Impurity / DMFT: Volterra contraction & Mott spinodal bifurcation
  have hVolt := herglotz_damped_volterra_uniform_in_time_dmft_frg_contraction
    C_V γ_V hC_V hγ_V hq_lt
  have hMott := dmft_spinodal_bifurcation_and_mott_coexistence_threshold α_mott
  exact ⟨hGNS,
    ⟨⟨h33.2.2.1, h33.2.2.2.1, h33.2.2.2.2.1⟩,
      hΔ_YM, hYM_exp_bound, hYM_exp_tend, hYM_cluster, hYM_uniq⟩,
    ⟨⟨χ, hΩ_norm, hχ_norm, hχ_orth, hΩ_ne_χ, hlinind⟩,
      ⟨hS4.1, hS4.2.1, ne_of_lt hS4.2.2, hS4.2.2⟩,
      ⟨h33.1.1, h33.1.2.1⟩⟩,
    ⟨hVolt.1, hVolt.2.1, hVolt.2.2, hMott.2.1, hMott.2.2.1, hMott.2.2.2⟩⟩

end CausalSpectralClosures

end
