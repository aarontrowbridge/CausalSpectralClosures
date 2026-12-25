module

public import Mathlib

set_option autoImplicit false

/-!
# Finite positive sums over modes, and 2 × 2 and matrix inequalities

Seven lemmas about finite sums `∑ w_m / (μ_m - z)` with weights `w_m ≥ 0`, and about positive
quadratic forms. Everything is for finitely many modes or finite matrices.

1. `cq_spectral_schur_tradeoff`: a quadratic-form bound `D2 ≥ (1/4) C D0_inv Cᴴ`, taken as a
   hypothesis, is preserved when both sides are multiplied by `V` and `Vᴴ`.
2. `cq_bhattacharyya_visibility_bound`: the overlap of two pure states is at most the Bhattacharyya
   overlap of the outcome distributions of any finite Kraus family.
3. `pseudomode_zero_complex_ghosts`: `m² - z - c₀ - ∑ w_m / (μ_m - z)` has no zero off the real
   axis.
4. `quadratic_derivative_truncation_has_ghost`: `a₀ - a₁ z - a₂ z²` with positive coefficients has a
   negative root at which the derivative is positive.
5. `spectral_frg_integrating_factor_nonneg`: an explicit product of nonnegative factors is
   nonnegative.
6. `cq_pointwise_frequency_schur_tradeoff`: the determinant condition for a positive semidefinite
   Hermitian form on `ℂ²`.
7. `herglotz_covariant_action_coercive_and_ghost_free`: bounds for `∑ w_k λ / (λ + μ_k²)`, positive
   imaginary part of `∑ w_k z / (μ_k² - z)` in the upper half-plane, and a convergence condition
   for a separate power-law integral.

See `docs/WHAT_IS_PROVED.md` for a plain list of every statement.
-/

@[expose] public section

namespace CausalSpectralClosures

open Complex Matrix BigOperators Filter Topology MeasureTheory

/-- Helper: exact adjoint identity `⟨x, A y⟩ = ⟨Aᴴ x, y⟩` for complex matrices. -/
private lemma dot_mulVec_eq_conjTranspose {P M : Type*} [Fintype P] [Fintype M]
    (A : Matrix P M ℂ) (x : P → ℂ) (y : M → ℂ) :
    star x ⬝ᵥ (A *ᵥ y) = star (Aᴴ *ᵥ x) ⬝ᵥ y := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.conjTranspose_apply,
    Finset.mul_sum, Finset.sum_mul, star_sum, star_mul', star_star]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Congruence preserves a quadratic-form bound. Suppose `Re u†(D2)u ≥ (1/4) Re u†(C D0_inv Cᴴ)u`
    for all `u` (hypothesis `hCP`). Then, for any matrix `V`, the matrices `S_diff = V D2 Vᴴ` and
    `chi = V C` satisfy the same bound with the same constant `1/4`. The bound `hCP` is assumed, not
    derived from complete positivity, and `D0_inv` is an arbitrary matrix: it is not required to be
    the inverse of anything. -/
theorem cq_spectral_schur_tradeoff
    {M K P : Type*} [Fintype M] [Fintype K] [Fintype P]
    (D2 : Matrix M M ℂ) (C : Matrix M K ℂ) (D0_inv : Matrix K K ℂ) (V : Matrix P M ℂ)
    (hCP : ∀ u : M → ℂ,
      (1 / 4 : ℝ) * (star u ⬝ᵥ ((C * D0_inv * Cᴴ) *ᵥ u)).re ≤
        (star u ⬝ᵥ (D2 *ᵥ u)).re) :
    let S_diff : Matrix P P ℂ := V * D2 * Vᴴ
    let chi : Matrix P K ℂ := V * C
    ∀ w : P → ℂ,
      (1 / 4 : ℝ) * (star w ⬝ᵥ ((chi * D0_inv * chiᴴ) *ᵥ w)).re ≤
        (star w ⬝ᵥ (S_diff *ᵥ w)).re := by
  intro S_diff chi w
  let u : M → ℂ := Vᴴ *ᵥ w
  have h1 : star w ⬝ᵥ (S_diff *ᵥ w) = star u ⬝ᵥ (D2 *ᵥ u) := by
    calc star w ⬝ᵥ ((V * D2 * Vᴴ) *ᵥ w)
        = star w ⬝ᵥ (V *ᵥ (D2 *ᵥ (Vᴴ *ᵥ w))) := by
          simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = star u ⬝ᵥ (D2 *ᵥ u) := dot_mulVec_eq_conjTranspose V w (D2 *ᵥ u)
  have h2 : star w ⬝ᵥ ((chi * D0_inv * chiᴴ) *ᵥ w) =
      star u ⬝ᵥ ((C * D0_inv * Cᴴ) *ᵥ u) := by
    calc star w ⬝ᵥ (((V * C) * D0_inv * (V * C)ᴴ) *ᵥ w)
        = star w ⬝ᵥ (V *ᵥ ((C * D0_inv * Cᴴ) *ᵥ (Vᴴ *ᵥ w))) := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = star u ⬝ᵥ ((C * D0_inv * Cᴴ) *ᵥ u) :=
          dot_mulVec_eq_conjTranspose V w ((C * D0_inv * Cᴴ) *ᵥ u)
  rw [h1, h2]
  exact hCP u

/-- Let `K_φ` be finitely many matrices with `∑_φ K_φᴴ K_φ = 1`, let `ψ₀, ψ₁` be unit vectors, and
    let `p₀(φ) = ‖K_φ ψ₀‖²`, `p₁(φ) = ‖K_φ ψ₁‖²`. Then
    1. `‖∑_φ ⟨ψ₀ | K_φᴴ K_φ | ψ₁⟩‖ ≤ ∑_φ √(p₀(φ) p₁(φ))`;
    2. `(1/2) ∑_φ (√p₀(φ) - √p₁(φ))² ≤ 1 - ‖∑_φ ⟨ψ₀ | K_φᴴ K_φ | ψ₁⟩‖`.

    Because `∑_φ K_φᴴ K_φ = 1`, the sum `∑_φ ⟨ψ₀ | K_φᴴ K_φ | ψ₁⟩` is the overlap `⟨ψ₀ | ψ₁⟩` of the
    input states and does not depend on the `K_φ`. The theorem therefore compares the overlap of two
    pure states with the overlap of their outcome distributions. It does not bound a loss of
    visibility caused by the measurement. -/
theorem cq_bhattacharyya_visibility_bound
    {Φ H : Type*} [Fintype Φ] [Fintype H] [DecidableEq H]
    (K : Φ → Matrix H H ℂ)
    (hTP : ∑ φ, (K φ)ᴴ * K φ = 1)
    (ψ₀ ψ₁ : H → ℂ)
    (hψ₀ : ∑ i, ‖ψ₀ i‖ ^ 2 = 1)
    (hψ₁ : ∑ i, ‖ψ₁ i‖ ^ 2 = 1) :
    let p₀ : Φ → ℝ := fun φ => ∑ i, ‖((K φ) *ᵥ ψ₀) i‖ ^ 2
    let p₁ : Φ → ℝ := fun φ => ∑ i, ‖((K φ) *ᵥ ψ₁) i‖ ^ 2
    let coh : ℂ := ∑ φ, star ψ₀ ⬝ᵥ (((K φ)ᴴ * K φ) *ᵥ ψ₁)
    ‖coh‖ ≤ ∑ φ, Real.sqrt (p₀ φ * p₁ φ) ∧
    (1 / 2 : ℝ) * ∑ φ, (Real.sqrt (p₀ φ) - Real.sqrt (p₁ φ)) ^ 2 ≤ 1 - ‖coh‖ := by
  intro p₀ p₁ coh
  have hp₀_nn : ∀ φ, 0 ≤ p₀ φ := fun φ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hp₁_nn : ∀ φ, 0 ≤ p₁ φ := fun φ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hterm : ∀ φ, ‖star ψ₀ ⬝ᵥ (((K φ)ᴴ * K φ) *ᵥ ψ₁)‖ ≤ Real.sqrt (p₀ φ * p₁ φ) := by
    intro φ
    let u := (K φ) *ᵥ ψ₀
    let v := (K φ) *ᵥ ψ₁
    have hrew : star ψ₀ ⬝ᵥ (((K φ)ᴴ * K φ) *ᵥ ψ₁) = star u ⬝ᵥ v := by
      rw [← Matrix.mulVec_mulVec, dot_mulVec_eq_conjTranspose (K φ)ᴴ ψ₀ v,
          Matrix.conjTranspose_conjTranspose]
    rw [hrew]
    have htri : ‖star u ⬝ᵥ v‖ ≤ ∑ i, ‖u i‖ * ‖v i‖ := by
      rw [dotProduct]
      calc ‖∑ i, star u i * v i‖
          ≤ ∑ i, ‖star u i * v i‖ := norm_sum_le _ _
        _ = ∑ i, ‖u i‖ * ‖v i‖ := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Pi.star_apply, norm_mul, norm_star]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset H) (fun i => ‖u i‖) (fun i => ‖v i‖)
    have hsq : (∑ i, ‖u i‖ * ‖v i‖) ≤ Real.sqrt (p₀ φ * p₁ φ) := by
      rw [← Real.sqrt_sq (Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact Real.sqrt_le_sqrt hcs
    exact htri.trans hsq
  have h1 : ‖coh‖ ≤ ∑ φ, Real.sqrt (p₀ φ * p₁ φ) :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun φ _ => hterm φ)
  have hsum_p : ∀ (ψ : H → ℂ), (∑ i, ‖ψ i‖ ^ 2 = 1) →
      (∑ φ, ∑ i, ‖((K φ) *ᵥ ψ) i‖ ^ 2) = 1 := by
    intro ψ hψ
    have hstar_norm : ∀ (z : ℂ), star z * z = ((‖z‖ : ℂ) ^ 2) := fun z => by
      rw [RCLike.star_def, Complex.conj_mul']
    have hdot : ∀ φ, ((∑ i, ‖((K φ) *ᵥ ψ) i‖ ^ 2 : ℝ) : ℂ) =
        star ψ ⬝ᵥ (((K φ)ᴴ * K φ) *ᵥ ψ) := by
      intro φ
      let u := (K φ) *ᵥ ψ
      have hrew : star ψ ⬝ᵥ (((K φ)ᴴ * K φ) *ᵥ ψ) = star u ⬝ᵥ u := by
        rw [← Matrix.mulVec_mulVec, dot_mulVec_eq_conjTranspose (K φ)ᴴ ψ u,
            Matrix.conjTranspose_conjTranspose]
      rw [hrew, dotProduct]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.star_apply, hstar_norm]
    have hC : ((∑ φ, ∑ i, ‖((K φ) *ᵥ ψ) i‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [Complex.ofReal_sum]
      calc ∑ φ, ((∑ i, ‖((K φ) *ᵥ ψ) i‖ ^ 2 : ℝ) : ℂ)
          = ∑ φ, star ψ ⬝ᵥ (((K φ)ᴴ * K φ) *ᵥ ψ) := Finset.sum_congr rfl fun φ _ => hdot φ
        _ = star ψ ⬝ᵥ ((∑ φ, (K φ)ᴴ * K φ) *ᵥ ψ) := by
            rw [Matrix.sum_mulVec, dotProduct_sum]
        _ = star ψ ⬝ᵥ ψ := by rw [hTP, Matrix.one_mulVec]
        _ = ((∑ i, ‖ψ i‖ ^ 2 : ℝ) : ℂ) := by
            rw [dotProduct]; push_cast
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Pi.star_apply, hstar_norm]
        _ = 1 := by rw [hψ]; simp
    exact_mod_cast hC
  have hp₀_sum : ∑ φ, p₀ φ = 1 := hsum_p ψ₀ hψ₀
  have hp₁_sum : ∑ φ, p₁ φ = 1 := hsum_p ψ₁ hψ₁
  have hhell : (1 / 2 : ℝ) * ∑ φ, (Real.sqrt (p₀ φ) - Real.sqrt (p₁ φ)) ^ 2 =
      1 - ∑ φ, Real.sqrt (p₀ φ * p₁ φ) := by
    have hexp : ∀ φ, (Real.sqrt (p₀ φ) - Real.sqrt (p₁ φ)) ^ 2 =
        p₀ φ + p₁ φ - 2 * Real.sqrt (p₀ φ * p₁ φ) := by
      intro φ
      rw [sub_sq, Real.sq_sqrt (hp₀_nn φ), Real.sq_sqrt (hp₁_nn φ),
          Real.sqrt_mul (hp₀_nn φ)]
      ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      hp₀_sum, hp₁_sum]
    ring
  exact ⟨h1, by linarith⟩

/-- For real `m²`, `c₀`, `μ_m`, weights `w_m ≥ 0` and finitely many modes, the function
    `D_M(z) = m² - z - (c₀ + ∑_m w_m / (μ_m - z))` satisfies
    `Im D_M(z) = -Im z * (1 + ∑_m w_m / |μ_m - z|²)`. Hence `D_M(z) ≠ 0` whenever `Im z ≠ 0`. Zeros
    on the real axis are not excluded, and nothing is said about their position or residue. -/
theorem pseudomode_zero_complex_ghosts
    {M : Type*} [Fintype M]
    (m2 c0 : ℝ) (w μ : M → ℝ) (hw : ∀ i, 0 ≤ w i) (z : ℂ) (hz : z.im ≠ 0) :
    let D_M : ℂ := (m2 : ℂ) - z - ((c0 : ℂ) + ∑ i, (w i : ℂ) / ((μ i : ℂ) - z))
    D_M.im = -z.im * (1 + ∑ i, w i / Complex.normSq ((μ i : ℂ) - z)) ∧ D_M ≠ 0 := by
  intro D_M
  have him_term : ∀ i, ((w i : ℂ) / ((μ i : ℂ) - z)).im =
      w i * z.im / Complex.normSq ((μ i : ℂ) - z) := by
    intro i
    rw [Complex.div_im]
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im,
      zero_mul, zero_sub, mul_neg]
    ring
  have him : D_M.im = -z.im * (1 + ∑ i, w i / Complex.normSq ((μ i : ℂ) - z)) := by
    dsimp only [D_M]
    simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.im_sum, zero_sub]
    simp_rw [him_term]
    have hsum : ∑ i, w i * z.im / Complex.normSq ((μ i : ℂ) - z) =
        z.im * ∑ i, w i / Complex.normSq ((μ i : ℂ) - z) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsum]
    ring
  refine ⟨him, fun h0 => ?_⟩
  have him0 : D_M.im = 0 := by rw [h0]; simp
  rw [him] at him0
  have hpos_sum : 0 ≤ ∑ i, w i / Complex.normSq ((μ i : ℂ) - z) :=
    Finset.sum_nonneg fun i _ => div_nonneg (hw i) (Complex.normSq_nonneg _)
  have hfac : (1 + ∑ i, w i / Complex.normSq ((μ i : ℂ) - z)) ≠ 0 := by linarith
  have hneg : -z.im = 0 := (mul_eq_zero.mp him0).resolve_right hfac
  exact hz (neg_eq_zero.mp hneg)

/-- For `a₀, a₁, a₂ > 0` the quadratic polynomial `a₀ - a₁ z - a₂ z²` has a real root `z < 0` at
    which its derivative `-(a₁ + 2 a₂ z)` is positive. In the physical reading the polynomial is an
    inverse propagator truncated at second order, and such a root is a spacelike pole with a residue
    of the wrong sign. Only degree two and these signs of the coefficients are covered. -/
theorem quadratic_derivative_truncation_has_ghost
    {a0 a1 a2 : ℝ} (ha0 : 0 < a0) (ha1 : 0 < a1) (ha2 : 0 < a2) :
    ∃ z_ghost : ℝ,
      z_ghost < 0 ∧
      a0 - a1 * z_ghost - a2 * z_ghost ^ 2 = 0 ∧
      0 < -(a1 + 2 * a2 * z_ghost) := by
  let disc : ℝ := a1 ^ 2 + 4 * a0 * a2
  have hdisc_pos : a1 ^ 2 < disc := by dsimp only [disc]; nlinarith
  have hdisc_nn : 0 ≤ disc := by linarith [sq_nonneg a1]
  have hsqrt_gt : a1 < Real.sqrt disc := by
    rw [← Real.sqrt_sq ha1.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg a1) hdisc_pos
  let z_g : ℝ := (-a1 - Real.sqrt disc) / (2 * a2)
  refine ⟨z_g, ?_, ?_, ?_⟩
  · dsimp only [z_g]
    exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  · dsimp only [z_g]
    have ha2_ne : a2 ≠ 0 := ne_of_gt ha2
    have hsq : Real.sqrt disc ^ 2 = a1 ^ 2 + 4 * a0 * a2 := Real.sq_sqrt hdisc_nn
    field_simp [ha2_ne]
    nlinarith [hsq]
  · dsimp only [z_g]
    have ha2_ne : a2 ≠ 0 := ne_of_gt ha2
    have hrew : -(a1 + 2 * a2 * ((-a1 - Real.sqrt disc) / (2 * a2))) = Real.sqrt disc := by
      field_simp [ha2_ne]; ring
    rw [hrew]
    linarith

/-- If `η < 2`, `0 ≤ g2`, `0 < x` and `0 ≤ B` on `(0, x)`, then
    `((2 - η) / 2) * g2 * x^(-(1 - η/2)) * ∫_{(0, x)} y^(-η/2) B(y) dy` is nonnegative, because
    every factor is. In the intended application this expression solves a linear flow equation for a
    spectral function. That it does so is not part of the statement. -/
theorem spectral_frg_integrating_factor_nonneg
    {η g2 x : ℝ} (hη : η < 2) (hg2 : 0 ≤ g2) (hx : 0 < x)
    (B : ℝ → ℝ) (hB : ∀ y ∈ Set.Ioo (0 : ℝ) x, 0 ≤ B y) :
    0 ≤ ((2 - η) / 2) * g2 * x ^ (-(1 - η / 2)) *
      ∫ y in Set.Ioo (0 : ℝ) x, y ^ (-η / 2) * B y := by
  have h1 : 0 ≤ (2 - η) / 2 := by linarith
  have h2 : 0 ≤ x ^ (-(1 - η / 2)) := Real.rpow_nonneg hx.le _
  have hint_nn : 0 ≤ ∫ y in Set.Ioo (0 : ℝ) x, y ^ (-η / 2) * B y := by
    refine MeasureTheory.setIntegral_nonneg measurableSet_Ioo fun y hy => ?_
    exact mul_nonneg (Real.rpow_nonneg hy.1.le _) (hB y hy)
  exact mul_nonneg (mul_nonneg (mul_nonneg h1 hg2) h2) hint_nn

/-- If the Hermitian form with diagonal entries `D, Γ` and off-diagonal entry `(i/2) χ` is
    nonnegative on `ℂ²` (hypothesis `hPSD`), then `(1/4) ‖χ‖² ≤ D * Γ`. This is the determinant
    condition for a positive semidefinite `2 × 2` matrix. In the intended application the matrix is
    taken at one fixed frequency; no frequency appears in the statement. -/
theorem cq_pointwise_frequency_schur_tradeoff
    {D Γ : ℝ} (hD : 0 ≤ D) (hΓ : 0 ≤ Γ) (χ : ℂ)
    (hPSD : ∀ a b : ℂ,
      0 ≤ D * Complex.normSq a + Γ * Complex.normSq b
        + ((Complex.I / 2 * χ) * star a * b + (-(Complex.I / 2) * star χ) * star b * a).re) :
    (1 / 4 : ℝ) * Complex.normSq χ ≤ D * Γ := by
  by_cases hχ : χ = 0
  · subst hχ
    simp only [Complex.normSq_zero, mul_zero]
    exact mul_nonneg hD hΓ
  · have hχ_pos : 0 < Complex.normSq χ := Complex.normSq_pos.mpr hχ
    by_cases hD0 : D = 0
    · subst hD0
      have htest : ∀ t : ℝ, 0 ≤ Γ - t * Complex.normSq χ := by
        intro t
        have h := hPSD (-(t : ℂ) * (Complex.I * χ)) 1
        have hsimp :
            ((Complex.I / 2 * χ) * star (-(t : ℂ) * (Complex.I * χ)) * 1 +
             (-(Complex.I / 2) * star χ) * star (1 : ℂ) * (-(t : ℂ) * (Complex.I * χ))).re
            = -t * Complex.normSq χ := by
          simp only [star_mul', star_neg, Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
            map_one, mul_one]
          have hcomb :
              (Complex.I / 2 * χ) * (-(t : ℂ) * (-Complex.I * (starRingEnd ℂ) χ)) +
              (-(Complex.I / 2) * (starRingEnd ℂ) χ) * (-(t : ℂ) * (Complex.I * χ))
              = -(t : ℂ) * ((starRingEnd ℂ) χ * χ) := by
            ring_nf
            rw [Complex.I_sq]
            ring
          rw [hcomb]
          have hconj : (starRingEnd ℂ) χ * χ = (Complex.normSq χ : ℂ) := by
            rw [mul_comm, Complex.mul_conj]
          rw [hconj]
          simp
        rw [hsimp] at h
        simp only [zero_mul, zero_add, Complex.normSq_one, mul_one] at h
        linarith
      have hbad := htest ((Γ + 1) / Complex.normSq χ)
      have hne : Complex.normSq χ ≠ 0 := ne_of_gt hχ_pos
      have hcancel : (Γ + 1) / Complex.normSq χ * Complex.normSq χ = Γ + 1 :=
        div_mul_cancel₀ _ hne
      linarith
    · have hD_pos : 0 < D := lt_of_le_of_ne hD (Ne.symm hD0)
      have h := hPSD (-((Complex.I * χ) / (2 * (D : ℂ)))) 1
      have hD_ne : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hD_pos)
      have hnormA : Complex.normSq (-((Complex.I * χ) / (2 * (D : ℂ)))) =
          Complex.normSq χ / (4 * D ^ 2) := by
        rw [Complex.normSq_neg, Complex.normSq_div, Complex.normSq_mul, Complex.normSq_I, one_mul,
          Complex.normSq_mul, Complex.normSq_ofReal]
        norm_num
        ring
      have hcross :
          ((Complex.I / 2 * χ) * star (-((Complex.I * χ) / (2 * (D : ℂ)))) * 1 +
           (-(Complex.I / 2) * star χ) * star (1 : ℂ) * (-((Complex.I * χ) / (2 * (D : ℂ))))).re
          = -Complex.normSq χ / (2 * D) := by
        simp only [star_neg, star_div₀, star_mul', Complex.star_def, Complex.conj_ofReal,
          Complex.conj_I, map_ofNat, map_one, mul_one]
        have hcomb :
            (Complex.I / 2 * χ) * -(-Complex.I * (starRingEnd ℂ) χ / (2 * (D : ℂ))) +
            (-(Complex.I / 2) * (starRingEnd ℂ) χ) * -(Complex.I * χ / (2 * (D : ℂ)))
            = -((starRingEnd ℂ) χ * χ) / (2 * (D : ℂ)) := by
          field_simp [hD_ne]
          ring_nf
          rw [Complex.I_sq]
          ring
        rw [hcomb]
        have hconj : (starRingEnd ℂ) χ * χ = (Complex.normSq χ : ℂ) := by
          rw [mul_comm, Complex.mul_conj]
        rw [hconj]
        have hreal : -(Complex.normSq χ : ℂ) / (2 * (D : ℂ)) =
            ((-Complex.normSq χ / (2 * D) : ℝ) : ℂ) := by
          push_cast; ring
        rw [hreal, Complex.ofReal_re]
      rw [hnormA, hcross, Complex.normSq_one, mul_one] at h
      have hmul := mul_le_mul_of_nonneg_left h hD_pos.le
      have hD_r_ne : D ≠ 0 := ne_of_gt hD_pos
      have hsimp2 : D * (D * (Complex.normSq χ / (4 * D ^ 2)) + Γ + -Complex.normSq χ / (2 * D)) =
          D * Γ - (1 / 4 : ℝ) * Complex.normSq χ := by
        field_simp [hD_r_ne]
        ring
      linarith

/-- Three separate statements, for finitely many weights `w_k ≥ 0`, not all zero, and `μ2 k > 0`:
    1. `0 ≤ ∑ w_k λ / (λ + μ2 k) ≤ ∑ w_k` for every `λ ≥ 0`. This is positivity and boundedness.
       Coercivity in the usual sense, a lower bound that grows with `λ`, is not proved.
    2. `H(z) = ∑ w_k z / (μ2 k - z)` satisfies `Im H(z) > 0`, `H(z) ≠ 0` and `Im(-1 / H(z)) > 0`
       for every `z` with `Im z > 0`.
    3. For `p2 > 0` the function `(p2 / (p2 + s)) s^(-η/2)` is integrable on `(0, ∞)` iff
       `0 < η < 2`. This is about a different, continuous density; it is not linked to the finite
       sum in 1 and 2.

    No action functional or covariant operator is defined. -/
theorem herglotz_covariant_action_coercive_and_ghost_free
    {M : ℕ} (w μ2 : Fin M → ℝ)
    (hw : ∀ k, 0 ≤ w k) (hμ : ∀ k, 0 < μ2 k) (hpos : ∃ k₀, 0 < w k₀) :
    (∀ lam : ℝ, 0 ≤ lam →
      0 ≤ ∑ k : Fin M, w k * (lam / (lam + μ2 k)) ∧
      ∑ k : Fin M, w k * (lam / (lam + μ2 k)) ≤ ∑ k : Fin M, w k) ∧
    (∀ z : ℂ, 0 < z.im →
      let H : ℂ := ∑ k : Fin M, (w k : ℂ) * (z / ((μ2 k : ℂ) - z))
      0 < H.im ∧ H ≠ 0 ∧ 0 < (-(H⁻¹)).im) ∧
    (∀ p2 η : ℝ, 0 < p2 →
      (IntegrableOn (fun s : ℝ => (p2 / (p2 + s)) * s ^ (-η / 2)) (Set.Ioi 0) volume ↔
        0 < η ∧ η < 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro lam hlam
    constructor
    · refine Finset.sum_nonneg fun k _ => ?_
      have hden : 0 < lam + μ2 k := by linarith [hμ k]
      exact mul_nonneg (hw k) (div_nonneg hlam (le_of_lt hden))
    · refine Finset.sum_le_sum fun k _ => ?_
      have hden : 0 < lam + μ2 k := by linarith [hμ k]
      have hfrac : lam / (lam + μ2 k) ≤ 1 := (div_le_one hden).mpr (by linarith [hμ k])
      nlinarith [hw k]
  · intro z hz
    dsimp only
    set H : ℂ := ∑ k : Fin M, (w k : ℂ) * (z / ((μ2 k : ℂ) - z))
    have him_term : ∀ k : Fin M,
        ((w k : ℂ) * (z / ((μ2 k : ℂ) - z))).im =
          z.im * (w k * μ2 k / Complex.normSq ((μ2 k : ℂ) - z)) := by
      intro k
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.div_im]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, zero_sub]
      ring
    have hHim : H.im = z.im * ∑ k : Fin M, w k * μ2 k / Complex.normSq ((μ2 k : ℂ) - z) := by
      rw [show H.im = ∑ k : Fin M, ((w k : ℂ) * (z / ((μ2 k : ℂ) - z))).im from
        map_sum Complex.imAddGroupHom _ _]
      simp_rw [him_term, ← Finset.mul_sum]
    have hnorm_pos : ∀ k : Fin M, 0 < Complex.normSq ((μ2 k : ℂ) - z) := by
      intro k
      rw [Complex.normSq_pos]
      intro hzero
      have him0 := congr_arg Complex.im hzero
      simp only [Complex.sub_im, Complex.ofReal_im, Complex.zero_im, zero_sub] at him0
      linarith
    have hsum_pos : 0 < ∑ k : Fin M, w k * μ2 k / Complex.normSq ((μ2 k : ℂ) - z) := by
      rcases hpos with ⟨k₀, hk₀⟩
      have hterm_pos : 0 < w k₀ * μ2 k₀ / Complex.normSq ((μ2 k₀ : ℂ) - z) :=
        div_pos (mul_pos hk₀ (hμ k₀)) (hnorm_pos k₀)
      have hle : w k₀ * μ2 k₀ / Complex.normSq ((μ2 k₀ : ℂ) - z) ≤
          ∑ k : Fin M, w k * μ2 k / Complex.normSq ((μ2 k : ℂ) - z) :=
        Finset.single_le_sum
          (f := fun k => w k * μ2 k / Complex.normSq ((μ2 k : ℂ) - z))
          (fun k _ => div_nonneg (mul_nonneg (hw k) (le_of_lt (hμ k))) (le_of_lt (hnorm_pos k)))
          (Finset.mem_univ k₀)
      linarith
    have hHim_pos : 0 < H.im := by
      rw [hHim]
      exact mul_pos hz hsum_pos
    have hHne : H ≠ 0 := by
      intro h0
      rw [h0, Complex.zero_im] at hHim_pos
      linarith
    have hG_pos : 0 < (-(H⁻¹)).im := by
      rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
      exact div_pos hHim_pos (Complex.normSq_pos.mpr hHne)
    exact ⟨hHim_pos, hHne, hG_pos⟩
  · intro p2 η hp2
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 :=
      (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    rw [hunion, integrableOn_union]
    have hIoc : IntegrableOn (fun s : ℝ => (p2 / (p2 + s)) * s ^ (-η / 2)) (Set.Ioc 0 1) volume ↔
        η < 2 := by
      have h_rpow : IntegrableOn (fun s : ℝ => s ^ (-η / 2)) (Set.Ioc 0 1) volume ↔ η < 2 := by
        rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
        constructor
        · intro hInt
          by_contra hge
          have hge' : 2 ≤ η := not_lt.mp hge
          have hInt_Ioc : IntegrableOn (fun s : ℝ => s ^ (-η / 2)) (Set.Ioc 0 1) volume :=
            (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hInt
          have hinv_Ioc : IntegrableOn (fun s : ℝ => s⁻¹) (Set.Ioc 0 1) volume := by
            refine hInt_Ioc.mono'
              (ContinuousOn.aestronglyMeasurable
                (continuousOn_id.inv₀ fun s hs => ne_of_gt hs.1) measurableSet_Ioc) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
            have hs0 : 0 < s := hs.1
            have hs1 : s ≤ 1 := hs.2
            rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (le_of_lt hs0)), ← Real.rpow_neg_one]
            exact Real.rpow_le_rpow_of_exponent_ge hs0 hs1 (by linarith)
          have hinv_int : IntervalIntegrable (fun s : ℝ => s⁻¹) volume 0 1 :=
            (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hinv_Ioc
          rw [intervalIntegrable_inv_iff] at hinv_int
          rcases hinv_int with h01 | hnotmem
          · norm_num at h01
          · exact hnotmem (Set.left_mem_uIcc)
        · intro hlt
          exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
      rw [← h_rpow]
      have hmeas_frac : AEStronglyMeasurable (fun s : ℝ => p2 / (p2 + s))
          (volume.restrict (Set.Ioc 0 1)) := by
        refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
        exact continuousOn_const.div (continuousOn_const.add continuousOn_id)
          fun s hs => ne_of_gt (add_pos hp2 hs.1)
      have hmeas_rpow : AEStronglyMeasurable (fun s : ℝ => s ^ (-η / 2))
          (volume.restrict (Set.Ioc 0 1)) := by
        refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
        exact continuousOn_id.rpow_const fun s hs => Or.inl (ne_of_gt hs.1)
      constructor
      · intro hInt
        have hdom : IntegrableOn (fun s : ℝ => ((p2 + 1) / p2) * ((p2 / (p2 + s)) * s ^ (-η / 2)))
            (Set.Ioc 0 1) volume := hInt.const_mul _
        refine hdom.mono' hmeas_rpow ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have hs0 : 0 < s := hs.1
        have hs1 : s ≤ 1 := hs.2
        have hpow_nn : 0 ≤ s ^ (-η / 2) := Real.rpow_nonneg (le_of_lt hs0) _
        have hden : 0 < p2 + s := by linarith
        rw [Real.norm_eq_abs, abs_of_nonneg hpow_nn]
        have hcoef : 1 ≤ ((p2 + 1) / p2) * (p2 / (p2 + s)) := by
          have : ((p2 + 1) / p2) * (p2 / (p2 + s)) = (p2 + 1) / (p2 + s) := by field_simp
          rw [this, one_le_div hden]
          linarith
        nlinarith
      · intro hInt
        refine hInt.mono' (hmeas_frac.mul hmeas_rpow) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have hs0 : 0 < s := hs.1
        have hpow_nn : 0 ≤ s ^ (-η / 2) := Real.rpow_nonneg (le_of_lt hs0) _
        have hden : 0 < p2 + s := by linarith
        have hfrac_le : p2 / (p2 + s) ≤ 1 := (div_le_one hden).mpr (by linarith)
        have hfrac_nn : 0 ≤ p2 / (p2 + s) := div_nonneg (le_of_lt hp2) (le_of_lt hden)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hfrac_nn hpow_nn)]
        nlinarith
    have hIoi : IntegrableOn (fun s : ℝ => (p2 / (p2 + s)) * s ^ (-η / 2)) (Set.Ioi 1) volume ↔
        0 < η := by
      have h_rpow : IntegrableOn (fun s : ℝ => s ^ (-1 - η / 2)) (Set.Ioi 1) volume ↔ 0 < η := by
        rw [integrableOn_Ioi_rpow_iff zero_lt_one]
        constructor <;> intro h <;> linarith
      rw [← h_rpow]
      have hmeas_frac : AEStronglyMeasurable (fun s : ℝ => p2 / (p2 + s))
          (volume.restrict (Set.Ioi 1)) := by
        refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
        exact continuousOn_const.div (continuousOn_const.add continuousOn_id)
          fun s hs => ne_of_gt (add_pos hp2 (lt_trans zero_lt_one hs))
      have hmeas_rpow1 : AEStronglyMeasurable (fun s : ℝ => s ^ (-η / 2))
          (volume.restrict (Set.Ioi 1)) := by
        refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
        exact continuousOn_id.rpow_const fun s hs => Or.inl (ne_of_gt (lt_trans zero_lt_one hs))
      have hmeas_rpow2 : AEStronglyMeasurable (fun s : ℝ => s ^ (-1 - η / 2))
          (volume.restrict (Set.Ioi 1)) := by
        refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
        exact continuousOn_id.rpow_const fun s hs => Or.inl (ne_of_gt (lt_trans zero_lt_one hs))
      have hpow_split : ∀ s : ℝ, 0 < s → s ^ (-1 - η / 2) = s⁻¹ * s ^ (-η / 2) := by
        intro s hs
        rw [show (-1 - η / 2 : ℝ) = (-1 : ℝ) + (-η / 2) by ring, Real.rpow_add hs, Real.rpow_neg_one]
      constructor
      · intro hInt
        have hdom : IntegrableOn (fun s : ℝ => ((p2 + 1) / p2) * ((p2 / (p2 + s)) * s ^ (-η / 2)))
            (Set.Ioi 1) volume := hInt.const_mul _
        refine hdom.mono' hmeas_rpow2 ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        have hs1 : (1 : ℝ) < s := hs
        have hs0 : 0 < s := lt_trans zero_lt_one hs1
        have hpow_nn : 0 ≤ s ^ (-η / 2) := Real.rpow_nonneg (le_of_lt hs0) _
        have hpow2_nn : 0 ≤ s ^ (-1 - η / 2) := Real.rpow_nonneg (le_of_lt hs0) _
        have hden : 0 < p2 + s := by linarith
        rw [Real.norm_eq_abs, abs_of_nonneg hpow2_nn, hpow_split s hs0]
        have hcoef : s⁻¹ ≤ ((p2 + 1) / p2) * (p2 / (p2 + s)) := by
          have h1 : ((p2 + 1) / p2) * (p2 / (p2 + s)) = (p2 + 1) / (p2 + s) := by field_simp
          rw [h1, inv_eq_one_div, div_le_div_iff₀ hs0 hden]
          nlinarith
        nlinarith
      · intro hInt
        have hdom : IntegrableOn (fun s : ℝ => p2 * s ^ (-1 - η / 2)) (Set.Ioi 1) volume :=
          hInt.const_mul p2
        refine hdom.mono' (hmeas_frac.mul hmeas_rpow1) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        have hs1 : (1 : ℝ) < s := hs
        have hs0 : 0 < s := lt_trans zero_lt_one hs1
        have hpow_nn : 0 ≤ s ^ (-η / 2) := Real.rpow_nonneg (le_of_lt hs0) _
        have hden : 0 < p2 + s := by linarith
        have hfrac_nn : 0 ≤ p2 / (p2 + s) := div_nonneg (le_of_lt hp2) (le_of_lt hden)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hfrac_nn hpow_nn), hpow_split s hs0]
        have hcoef : p2 / (p2 + s) ≤ p2 * s⁻¹ := by
          rw [inv_eq_one_div, mul_one_div, div_le_div_iff₀ hden hs0]
          nlinarith
        nlinarith
    rw [hIoc, hIoi]
    tauto

end CausalSpectralClosures

end
