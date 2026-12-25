module

public import Mathlib

set_option autoImplicit false

/-!
# Exponentially damped kernels, and fixed points of a cubic map

1. `herglotz_damped_volterra_uniform_in_time_dmft_frg_contraction`: a kernel bounded by
   `C e^(-γ s)` has `∫₀^t |K| ≤ C / γ` for every `t ≥ 0`; the geometric series for `q = C / γ < 1`;
   and the bound for a sequence with `e (n + 1) ≤ q e n + δ`.
2. `dmft_spinodal_bifurcation_and_mott_coexistence_threshold`: uniqueness of the fixed point of a
   contraction of `ℝ`, and the fixed points of `x ↦ (1 + α) x - x³`.

These are ingredients for stability arguments. No Volterra equation, DMFT equation or flow equation
is defined here.

See `docs/WHAT_IS_PROVED.md` for a plain list of every statement.
-/

@[expose] public section

namespace CausalSpectralClosures

open Filter Topology MeasureTheory

/-- Let `C ≥ 0`, `γ > 0` and assume `q = C / γ < 1` (hypothesis `hq_lt`).
    1. For `t ≥ 0`, `∫_{(0, t]} C exp(-γ s) ds = q (1 - exp(-γ t)) ≤ q`, and every measurable `K`
       with `|K s| ≤ C exp(-γ s)` satisfies `∫_{(0, t]} |K s| ds ≤ q`. The bound does not depend on
       `t`.
    2. `∑ q^n = (1 - q)⁻¹ > 0` (geometric series of the number `q`).
    3. If `e n ≥ 0`, `δ ≥ 0` and `e (n + 1) ≤ q e n + δ` for all `n`, then
       `e n ≤ q^n e 0 + δ / (1 - q)`.

    These are the estimates one would use for a Volterra equation with kernel `K`. The equation, its
    resolvent operator and its solution do not appear in the statement. -/
theorem herglotz_damped_volterra_uniform_in_time_dmft_frg_contraction
    (C γ : ℝ) (hC : 0 ≤ C) (hγ : 0 < γ) (hq_lt : C / γ < 1) :
    let q : ℝ := C / γ
    (∀ t : ℝ, 0 ≤ t →
      (∫ s in Set.Ioc (0 : ℝ) t, C * Real.exp (-γ * s)) = q * (1 - Real.exp (-γ * t)) ∧
      q * (1 - Real.exp (-γ * t)) ≤ q ∧
      ∀ K : ℝ → ℝ,
        AEStronglyMeasurable K (volume.restrict (Set.Ioc (0 : ℝ) t)) →
        (∀ s : ℝ, |K s| ≤ C * Real.exp (-γ * s)) →
        (∫ s in Set.Ioc (0 : ℝ) t, |K s|) ≤ q) ∧
    (HasSum (fun n : ℕ => q ^ n) (1 - q)⁻¹ ∧
      (∑' n : ℕ, q ^ n) = (1 - q)⁻¹ ∧
      0 < (1 - q)⁻¹) ∧
    (∀ (e : ℕ → ℝ) (δ : ℝ),
      0 ≤ δ →
      (∀ n : ℕ, 0 ≤ e n) →
      (∀ n : ℕ, e (n + 1) ≤ q * e n + δ) →
      ∀ n : ℕ, e n ≤ q ^ n * e 0 + δ / (1 - q)) := by
  dsimp only
  set q : ℝ := C / γ
  have hq_nn : 0 ≤ q := div_nonneg hC hγ.le
  have h1mq_pos : 0 < 1 - q := by linarith
  have hγ_ne : γ ≠ 0 := ne_of_gt hγ
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun u : ℝ => -(q * Real.exp (-γ * u))) (C * Real.exp (-γ * s)) s := by
      intro s _
      have hlin : HasDerivAt (fun u : ℝ => -γ * u) (-γ) s := by
        simpa using (hasDerivAt_id s).const_mul (-γ)
      have hexp : HasDerivAt (fun u : ℝ => Real.exp (-γ * u)) (Real.exp (-γ * s) * (-γ)) s :=
        (Real.hasDerivAt_exp (-γ * s)).comp s hlin
      have hscaled := (hexp.const_mul q).neg
      have hcalc : -(q * (Real.exp (-γ * s) * -γ)) = C * Real.exp (-γ * s) := by
        calc -(q * (Real.exp (-γ * s) * -γ))
            = (q * γ) * Real.exp (-γ * s) := by ring
          _ = C * Real.exp (-γ * s) := by rw [div_mul_cancel₀ C hγ_ne]
      exact hcalc ▸ hscaled
    have hint_env_iv : IntervalIntegrable (fun s : ℝ => C * Real.exp (-γ * s)) volume 0 t :=
      (Continuous.intervalIntegrable (by fun_prop) 0 t)
    have hint_env : IntegrableOn (fun s : ℝ => C * Real.exp (-γ * s)) (Set.Ioc (0 : ℝ) t) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hint_env_iv
    have hval : (∫ s in Set.Ioc (0 : ℝ) t, C * Real.exp (-γ * s)) =
        q * (1 - Real.exp (-γ * t)) := by
      rw [← intervalIntegral.integral_of_le ht]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_env_iv]
      simp
      ring
    have hle_q : q * (1 - Real.exp (-γ * t)) ≤ q := by
      have hexp_nn : 0 ≤ Real.exp (-γ * t) := (Real.exp_pos _).le
      nlinarith
    have hK_le : ∀ K : ℝ → ℝ,
        AEStronglyMeasurable K (volume.restrict (Set.Ioc (0 : ℝ) t)) →
        (∀ s : ℝ, |K s| ≤ C * Real.exp (-γ * s)) →
        (∫ s in Set.Ioc (0 : ℝ) t, |K s|) ≤ q := by
      intro K hmeas hbound
      have hK_int : IntegrableOn (fun s : ℝ => |K s|) (Set.Ioc (0 : ℝ) t) := by
        refine hint_env.mono' hmeas.norm ?_
        filter_upwards with s
        simpa [Real.norm_eq_abs, abs_abs] using hbound s
      calc (∫ s in Set.Ioc (0 : ℝ) t, |K s|)
          ≤ ∫ s in Set.Ioc (0 : ℝ) t, C * Real.exp (-γ * s) :=
            MeasureTheory.setIntegral_mono_on hK_int hint_env measurableSet_Ioc
              (fun s _ => hbound s)
        _ = q * (1 - Real.exp (-γ * t)) := hval
        _ ≤ q := hle_q
    exact ⟨hval, hle_q, hK_le⟩
  · have hhas : HasSum (fun n : ℕ => q ^ n) (1 - q)⁻¹ :=
      hasSum_geometric_of_lt_one hq_nn hq_lt
    exact ⟨hhas, hhas.tsum_eq, inv_pos.mpr h1mq_pos⟩
  · intro e δ hδ he_nn hstep n
    induction n with
    | zero =>
      simp only [pow_zero, one_mul]
      linarith [div_nonneg hδ h1mq_pos.le]
    | succ k ih =>
      have hgeom : q * (δ / (1 - q)) + δ = δ / (1 - q) := by
        field_simp [ne_of_gt h1mq_pos]
        ring
      calc e (k + 1)
          ≤ q * e k + δ := hstep k
        _ ≤ q * (q ^ k * e 0 + δ / (1 - q)) + δ :=
            add_le_add (mul_le_mul_of_nonneg_left ih hq_nn) le_rfl
        _ = q ^ (k + 1) * e 0 + (q * (δ / (1 - q)) + δ) := by ring
        _ = q ^ (k + 1) * e 0 + δ / (1 - q) := by rw [hgeom]

/-- Two separate statements:
    1. A map `T : ℝ → ℝ` with Lipschitz constant `q < 1` has at most one fixed point.
    2. For `g(x) = (1 + α) x - x³`: `g'(0) = 1 + α`; if `α ≤ 0` the only fixed point is `0`; if
       `α > 0` the fixed points are exactly `-√α, 0, √α`.

    The cubic is the normal form of a pitchfork bifurcation, whereas a spinodal is usually a fold.
    No DMFT equation appears; the link to the Mott transition is an analogy. -/
theorem dmft_spinodal_bifurcation_and_mott_coexistence_threshold
    (α : ℝ) :
    let g : ℝ → ℝ := fun x => (1 + α) * x - x ^ 3
    (∀ (q : ℝ) (T : ℝ → ℝ), 0 ≤ q → q < 1 →
      (∀ x y : ℝ, |T x - T y| ≤ q * |x - y|) →
      ∀ x y : ℝ, T x = x → T y = y → x = y) ∧
    HasDerivAt g (1 + α) 0 ∧
    (α ≤ 0 → ∀ x : ℝ, g x = x ↔ x = 0) ∧
    (0 < α →
      (∀ x : ℝ, g x = x ↔ x = -Real.sqrt α ∨ x = 0 ∨ x = Real.sqrt α) ∧
      -Real.sqrt α < 0 ∧
      0 < Real.sqrt α) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q T _ hq_lt hlip x y hx hy
    have hle : |x - y| ≤ q * |x - y| := by
      have := hlip x y
      rwa [hx, hy] at this
    have hzero : |x - y| = 0 := by nlinarith [abs_nonneg (x - y)]
    exact sub_eq_zero.mp (abs_eq_zero.mp hzero)
  · have hlin : HasDerivAt (fun x : ℝ => (1 + α) * x) (1 + α) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (1 + α)
    have hcub : HasDerivAt (fun x : ℝ => x ^ 3) 0 0 := by
      have := hasDerivAt_pow 3 (0 : ℝ)
      simpa using this
    have hsub := hlin.sub hcub
    simp only [sub_zero] at hsub
    exact hsub
  · intro hα x
    constructor
    · intro hx
      have hfac : x * (α - x ^ 2) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with rfl | h2
      · rfl
      · have hx2 : x ^ 2 = α := by linarith
        nlinarith [sq_nonneg x]
    · intro hx; subst hx; ring
  · intro hα
    have hsqrt_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
    have hsq : (Real.sqrt α) ^ 2 = α := Real.sq_sqrt hα.le
    refine ⟨?_, neg_lt_zero.mpr hsqrt_pos, hsqrt_pos⟩
    intro x
    constructor
    · intro hx
      have hfac : x * (α - x ^ 2) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with rfl | h2
      · exact Or.inr (Or.inl rfl)
      · have hdiff : (x - Real.sqrt α) * (x + Real.sqrt α) = 0 := by nlinarith
        rcases mul_eq_zero.mp hdiff with hpos | hneg
        · exact Or.inr (Or.inr (sub_eq_zero.mp hpos))
        · exact Or.inl (by linarith)
    · rintro (rfl | rfl | rfl)
      · nlinarith
      · ring
      · nlinarith

end CausalSpectralClosures

end
