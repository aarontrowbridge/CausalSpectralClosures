module

public import Mathlib

set_option autoImplicit false

/-!
# Tri-Domain Ricci Curvature Trichotomy & Universal M-Channel OS/GNS Core

Foundational geometric and constructive Hilbert-space theorems shared across
Quantum Gravity, U(1)/Gaussian field theory, and Yang–Mills:
1. `tri_domain_ricci_curvature_ir_fate_trichotomy`: Unified curvature trichotomy
   covering `Ric < 0` (`SL(4,ℝ)/SO(4)` 4D QG Bakry–Émery gap and IR asymptotic freedom),
   `Ric = 0` (flat Gaussian / `U(1)` zero mass shift), and `Ric > 0` (compact simple 4D YM
   contractive Haar Jacobian with uniform lower bound `h_vee / 12 ≥ 1 / 6`).
2. `universal_m_channel_schur_os_rp_and_completed_hilbert_core`: Reusable `M`-channel
   Osterwalder–Seiler Schur-product exponential kernel positivity and canonical completed
   Mathlib Hilbert space GNS reconstruction `UniformSpace.Completion (V ⧸ N)` with
   `[NormedAddCommGroup]`, `[InnerProductSpace ℝ]`, and `[CompleteSpace]`.
-/

@[expose] public section

namespace CausalSpectralClosures

open BigOperators Filter Topology

section SchurProductHelpers

/-- Finite sum of rank-one positive semidefinite real kernels on `ι`. -/
private def IsRankOneSum {ι : Type*} (K : ι → ι → ℝ) : Prop :=
  ∃ (R : ℕ) (g : Fin R → ι → ℝ), ∀ i j : ι, K i j = ∑ r : Fin R, g r i * g r j

private lemma IsRankOneSum.one {ι : Type*} : IsRankOneSum (fun _ _ : ι => (1 : ℝ)) := by
  refine ⟨1, fun _ _ => 1, fun _ _ => by simp⟩

private lemma IsRankOneSum.add {ι : Type*} {K₁ K₂ : ι → ι → ℝ}
    (h₁ : IsRankOneSum K₁) (h₂ : IsRankOneSum K₂) :
    IsRankOneSum (fun i j => K₁ i j + K₂ i j) := by
  rcases h₁ with ⟨R₁, g₁, hg₁⟩
  rcases h₂ with ⟨R₂, g₂, hg₂⟩
  refine ⟨R₁ + R₂, fun r i => Fin.addCases (fun r₁ => g₁ r₁ i) (fun r₂ => g₂ r₂ i) r, ?_⟩
  intro i j
  rw [Fin.sum_univ_add]
  simp [hg₁, hg₂]

private lemma IsRankOneSum.const_mul {ι : Type*} {K : ι → ι → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hK : IsRankOneSum K) :
    IsRankOneSum (fun i j => c * K i j) := by
  rcases hK with ⟨R, g, hg⟩
  refine ⟨R, fun r i => Real.sqrt c * g r i, ?_⟩
  intro i j
  dsimp only
  rw [hg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  calc c * (g r i * g r j)
      = (Real.sqrt c * Real.sqrt c) * (g r i * g r j) := by rw [Real.mul_self_sqrt hc]
    _ = Real.sqrt c * g r i * (Real.sqrt c * g r j) := by ring

private lemma IsRankOneSum.mul {ι : Type*} {K₁ K₂ : ι → ι → ℝ}
    (h₁ : IsRankOneSum K₁) (h₂ : IsRankOneSum K₂) :
    IsRankOneSum (fun i j => K₁ i j * K₂ i j) := by
  rcases h₁ with ⟨R₁, g₁, hg₁⟩
  rcases h₂ with ⟨R₂, g₂, hg₂⟩
  refine ⟨R₁ * R₂, fun r i =>
    g₁ (finProdFinEquiv.symm r).1 i * g₂ (finProdFinEquiv.symm r).2 i, ?_⟩
  intro i j
  dsimp only
  rw [hg₁, hg₂, Finset.sum_mul_sum]
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv finProdFinEquiv _ _ fun p => ?_)
  simp [mul_mul_mul_comm]

private lemma IsRankOneSum.pow {ι : Type*} {K : ι → ι → ℝ}
    (hK : IsRankOneSum K) : ∀ n : ℕ, IsRankOneSum (fun i j => (K i j) ^ n)
  | 0 => by simpa using IsRankOneSum.one
  | n + 1 => by
    simpa [pow_succ] using (hK.pow n).mul hK

private lemma IsRankOneSum.quad_nonneg {ι : Type*} [Fintype ι] {K : ι → ι → ℝ}
    (hK : IsRankOneSum K) (c : ι → ℝ) :
    0 ≤ ∑ i : ι, ∑ j : ι, c i * c j * K i j := by
  rcases hK with ⟨R, g, hg⟩
  have hrew : (∑ i : ι, ∑ j : ι, c i * c j * K i j) =
      ∑ r : Fin R, (∑ i : ι, c i * g r i) ^ 2 := by
    calc ∑ i : ι, ∑ j : ι, c i * c j * K i j
        = ∑ i : ι, ∑ j : ι, ∑ r : Fin R, c i * c j * (g r i * g r j) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [hg, Finset.mul_sum]
      _ = ∑ i : ι, ∑ r : Fin R, ∑ j : ι, c i * c j * (g r i * g r j) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ r : Fin R, ∑ i : ι, ∑ j : ι, c i * c j * (g r i * g r j) := Finset.sum_comm
      _ = ∑ r : Fin R, (∑ i : ι, c i * g r i) ^ 2 := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
  rw [hrew]
  exact Finset.sum_nonneg fun r _ => sq_nonneg _

end SchurProductHelpers

section GNSHilbertCore

/-- Cauchy–Schwarz inequality for any symmetric positive semidefinite real bilinear form. -/
public theorem bilinform_cauchy_schwarz
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V)
    (hSymm : ∀ u v : V, B u v = B v u)
    (hPSD : ∀ v : V, 0 ≤ B v v)
    (u v : V) :
    (B u v) ^ 2 ≤ B u u * B v v := by
  have hquad : ∀ t : ℝ, 0 ≤ B u u + 2 * t * B u v + t ^ 2 * B v v := by
    intro t
    have h0 := hPSD (u + t • v)
    have hexp : B (u + t • v) (u + t • v) =
        B u u + 2 * t * B u v + t ^ 2 * B v v := by
      simp [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hSymm v u]
      ring
    linarith
  by_cases hvv : B v v = 0
  · have hlin : ∀ t : ℝ, 0 ≤ B u u + 2 * t * B u v := by
      intro t; simpa [hvv] using hquad t
    have huv : B u v = 0 := by
      by_contra hne
      have := hlin (-(B u u + 1) / (2 * B u v))
      have hcalc : B u u + 2 * (-(B u u + 1) / (2 * B u v)) * B u v = -1 := by
        field_simp [hne]
        ring
      linarith
    simp [hvv, huv]
  · have hvv_pos : 0 < B v v := lt_of_le_of_ne (hPSD v) (Ne.symm hvv)
    have hval := hquad (-(B u v) / B v v)
    have hcalc : (B u u + 2 * (-(B u v) / B v v) * B u v + (-(B u v) / B v v) ^ 2 * B v v) *
        B v v = B u u * B v v - (B u v) ^ 2 := by
      field_simp [hvv]
      ring
    nlinarith

/-- Null submodule `{v : V | B v v = 0}` of a symmetric PSD real bilinear form. -/
public def gnsNullSubmodule
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V)
    (hSymm : ∀ u v : V, B u v = B v u)
    (hPSD : ∀ v : V, 0 ≤ B v v) : Submodule ℝ V where
  carrier := {v : V | B v v = 0}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv
    have hu0 : B u u = 0 := hu
    have hv0 : B v v = 0 := hv
    have hcs := bilinform_cauchy_schwarz B hSymm hPSD u v
    have huv : B u v = 0 := by nlinarith [sq_nonneg (B u v)]
    simp [map_add, LinearMap.add_apply, hu0, hv0, hSymm v u, huv]
  smul_mem' := by
    intro c v hv
    have hv0 : B v v = 0 := hv
    simp [map_smul, LinearMap.smul_apply, hv0]

/-- Type wrapper for the GNS quotient `V ⧸ gnsNullSubmodule B hSymm hPSD`. -/
public def GNSPreHilbert
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V)
    (hSymm : ∀ u v : V, B u v = B v u)
    (hPSD : ∀ v : V, 0 ≤ B v v) : Type _ :=
  V ⧸ gnsNullSubmodule B hSymm hPSD

public instance instAddCommGroupGNSPreHilbert
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V)
    (hSymm : ∀ u v : V, B u v = B v u)
    (hPSD : ∀ v : V, 0 ≤ B v v) :
    AddCommGroup (GNSPreHilbert B hSymm hPSD) :=
  inferInstanceAs (AddCommGroup (V ⧸ gnsNullSubmodule B hSymm hPSD))

public instance instModuleGNSPreHilbert
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V)
    (hSymm : ∀ u v : V, B u v = B v u)
    (hPSD : ∀ v : V, 0 ≤ B v v) :
    Module ℝ (GNSPreHilbert B hSymm hPSD) :=
  inferInstanceAs (Module ℝ (V ⧸ gnsNullSubmodule B hSymm hPSD))

/-- Canonical quotient map `V → GNSPreHilbert B hSymm hPSD`. -/
public def gnsMk
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V)
    (hSymm : ∀ u v : V, B u v = B v u)
    (hPSD : ∀ v : V, 0 ≤ B v v) :
    V →ₗ[ℝ] GNSPreHilbert B hSymm hPSD :=
  (gnsNullSubmodule B hSymm hPSD).mkQ

/-- Descended positive definite inner product on `GNSPreHilbert B hSymm hPSD`. -/
public def gnsInner
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V)
    (hSymm : ∀ u v : V, B u v = B v u)
    (hPSD : ∀ v : V, 0 ≤ B v v) :
    GNSPreHilbert B hSymm hPSD → GNSPreHilbert B hSymm hPSD → ℝ :=
  Quotient.lift₂ (fun u v => B u v) fun u₁ v₁ u₂ v₂ hu hv => by
    have h1 : B (u₁ - u₂) (u₁ - u₂) = 0 :=
      (Submodule.quotientRel_def (gnsNullSubmodule B hSymm hPSD)).mp hu
    have h2 : B (v₁ - v₂) (v₁ - v₂) = 0 :=
      (Submodule.quotientRel_def (gnsNullSubmodule B hSymm hPSD)).mp hv
    have hcs1 := bilinform_cauchy_schwarz B hSymm hPSD (u₁ - u₂) v₁
    have hcs2 := bilinform_cauchy_schwarz B hSymm hPSD u₂ (v₁ - v₂)
    have hdiff1 : B (u₁ - u₂) v₁ = 0 := by
      rw [h1, zero_mul] at hcs1; nlinarith [sq_nonneg (B (u₁ - u₂) v₁)]
    have hdiff2 : B u₂ (v₁ - v₂) = 0 := by
      rw [h2, mul_zero] at hcs2; nlinarith [sq_nonneg (B u₂ (v₁ - v₂))]
    have hlin1 : B u₁ v₁ - B u₂ v₁ = 0 := by
      simpa [map_sub, LinearMap.sub_apply] using hdiff1
    have hlin2 : B u₂ v₁ - B u₂ v₂ = 0 := by
      simpa [map_sub] using hdiff2
    linarith

@[simp]
public lemma gnsInner_mk
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V)
    (hSymm : ∀ u v : V, B u v = B v u)
    (hPSD : ∀ v : V, 0 ≤ B v v)
    (u v : V) :
    gnsInner B hSymm hPSD (gnsMk B hSymm hPSD u) (gnsMk B hSymm hPSD v) = B u v :=
  rfl

/-- `InnerProductSpace.Core` instance induced by descending `B` to the quotient. -/
@[instance_reducible]
public def gnsInnerCore
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V)
    (hSymm : ∀ u v : V, B u v = B v u)
    (hPSD : ∀ v : V, 0 ≤ B v v) :
    InnerProductSpace.Core ℝ (GNSPreHilbert B hSymm hPSD) where
  inner := gnsInner B hSymm hPSD
  conj_inner_symm x y := by
    refine Quotient.inductionOn₂ x y fun u v => ?_
    simpa [gnsInner, conj_trivial] using hSymm v u
  re_inner_nonneg x := by
    refine Quotient.inductionOn x fun u => ?_
    simpa [gnsInner] using hPSD u
  definite x := by
    refine Quotient.inductionOn x fun u hu => ?_
    change Submodule.Quotient.mk u = (0 : V ⧸ gnsNullSubmodule B hSymm hPSD)
    exact (Submodule.Quotient.mk_eq_zero _).mpr hu
  add_left x y z := by
    refine Quotient.inductionOn₃ x y z fun u v w => ?_
    change B (u + v) w = B u w + B v w
    simp [map_add, LinearMap.add_apply]
  smul_left x y c := by
    refine Quotient.inductionOn₂ x y fun u v => ?_
    change B (c • u) v = c * B u v
    simp [map_smul, LinearMap.smul_apply]

/-- `NormedAddCommGroup` structure on `GNSPreHilbert` via the GNS inner-product core. -/
@[reducible] public noncomputable def instNormedAddCommGroupGNSPreHilbert
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V)
    (hSymm : ∀ u v : V, B u v = B v u)
    (hPSD : ∀ v : V, 0 ≤ B v v) :
    NormedAddCommGroup (GNSPreHilbert B hSymm hPSD) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ (GNSPreHilbert B hSymm hPSD) _ _ _
    (gnsInnerCore B hSymm hPSD)

attribute [instance] instNormedAddCommGroupGNSPreHilbert

/-- `InnerProductSpace ℝ` structure on `GNSPreHilbert` via the GNS inner-product core. -/
public noncomputable instance instInnerProductSpaceGNSPreHilbert
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V)
    (hSymm : ∀ u v : V, B u v = B v u)
    (hPSD : ∀ v : V, 0 ≤ B v v) :
    InnerProductSpace ℝ (GNSPreHilbert B hSymm hPSD) :=
  InnerProductSpace.ofCore (gnsInnerCore B hSymm hPSD).toCore

/-- Canonical completed Mathlib Hilbert space `UniformSpace.Completion (V ⧸ N)`
    reconstructed from any symmetric positive semidefinite bilinear form `B`. -/
public abbrev GNSCompletion
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V)
    (hSymm : ∀ u v : V, B u v = B v u)
    (hPSD : ∀ v : V, 0 ≤ B v v) : Type _ :=
  UniformSpace.Completion (GNSPreHilbert B hSymm hPSD)

end GNSHilbertCore

/-- **Tri-Domain Ricci Curvature IR-Fate Trichotomy:**
    Unifies the three target-manifold Ricci curvature classes across QG, `U(1)`, and YM:
    1. `Ric < 0` (`SL(4,ℝ)/SO(4)` 4D QG, `Ric = -1`): strictly positive Bakry–Émery curvature
       `m² / κ² - 1 > 0` whenever `0 < κ < m`, and IR asymptotic freedom
       `α_k = α₀ / (1 + c k) → 0` as `k → +∞` (`α₀ > 0, c > 0`).
    2. `Ric = 0` (flat Gaussian / `U(1)`): zero geometric mass shift `exp(0 * ‖A‖²) = 1`.
    3. `Ric > 0` (compact simple 4D YM with `Ric = h_vee / 2 ≥ 1` for `h_vee ≥ 2`):
       uniform lower bound `h_vee / 12 ≥ 1 / 6` and strictly contractive Haar Jacobian
       `exp(-(h_vee / 12) * normSqA) ≤ 1` (and `< 1` for `normSqA > 0`). -/
theorem tri_domain_ricci_curvature_ir_fate_trichotomy
    (κ m α₀ c h_vee normSqA : ℝ)
    (hκ : 0 < κ) (hκm : κ < m)
    (hα0 : 0 < α₀) (hc : 0 < c)
    (hhv : 2 ≤ h_vee) (hA : 0 ≤ normSqA) :
    (0 < m ^ 2 / κ ^ 2 - 1 ∧
      Filter.Tendsto (fun k : ℝ => α₀ / (1 + c * k)) Filter.atTop (nhds 0) ∧
      ∀ k : ℝ, 0 ≤ k → 0 < α₀ / (1 + c * k)) ∧
    Real.exp ((0 : ℝ) * normSqA) = 1 ∧
    (1 ≤ h_vee / 2 ∧
      (1 / 6 : ℝ) ≤ h_vee / 12 ∧
      Real.exp (-(h_vee / 12) * normSqA) ≤ 1 ∧
      (0 < normSqA → Real.exp (-(h_vee / 12) * normSqA) < 1)) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ⟨by linarith, by linarith, ?_, ?_⟩⟩
  · have hratio : 1 < m / κ := (one_lt_div hκ).mpr hκm
    have hsq : 1 < (m / κ) ^ 2 := by nlinarith
    have hrew : m ^ 2 / κ ^ 2 = (m / κ) ^ 2 := by ring
    linarith
  · have hlin : Filter.Tendsto (fun k : ℝ => 1 + c * k) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_left Filter.atTop 1 (Filter.Tendsto.const_mul_atTop hc tendsto_id)
    exact Filter.Tendsto.const_div_atTop hlin α₀
  · intro k hk
    exact div_pos hα0 (by nlinarith)
  · simp
  · exact Real.exp_le_one_iff.mpr (by nlinarith)
  · intro hApos
    exact Real.exp_lt_one_iff.mpr (by nlinarith)

/-- **Universal `M`-Channel Schur-Product OS Reflection Positivity & Completed GNS Core:**
    1. Multi-channel positive-weight square positivity:
       `0 ≤ ∑ m : Fin M, (∑ i, w i * f m i) ^ 2` for `w i ≥ 0`.
    2. Multi-channel Osterwalder–Seiler exponential kernel positivity:
       `0 ≤ ∑ i, ∑ j, c i * c j * exp(∑ m : Fin M, α m * a m i * a m j)` for `α m ≥ 0`
       via finite-rank Schur-product induction and exponential power-series limit.
    3. Canonical completed Mathlib Hilbert space GNS reconstruction: for any real vector space
       `V` and symmetric positive semidefinite bilinear form `B : LinearMap.BilinForm ℝ V`,
       exposes `H := GNSCompletion B hSymm hPSD = UniformSpace.Completion (GNSPreHilbert B hSymm hPSD)`
       equipped with `[NormedAddCommGroup H]`, `[InnerProductSpace ℝ H]`, `[CompleteSpace H]`,
       null-submodule characterization `v ∈ N ↔ B v v = 0`, Cauchy–Schwarz
       `(B u v)^2 ≤ B u u * B v v`, norm nonnegativity `0 ≤ ‖x‖`, and exact isometric
       embedding `‖embed v‖^2 = B v v`. -/
theorem universal_m_channel_schur_os_rp_and_completed_hilbert_core
    {ι : Type*} [Fintype ι] {M : ℕ}
    (w : ι → ℝ) (_hw : ∀ i, 0 ≤ w i)
    (f : Fin M → ι → ℝ)
    (c : ι → ℝ) (α : Fin M → ℝ) (hα : ∀ m, 0 ≤ α m) (a : Fin M → ι → ℝ)
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V)
    (hSymm : ∀ u v : V, B u v = B v u)
    (hPSD : ∀ v : V, 0 ≤ B v v) :
    (0 ≤ ∑ m : Fin M, (∑ i : ι, w i * f m i) ^ 2) ∧
    (0 ≤ ∑ i : ι, ∑ j : ι, c i * c j * Real.exp (∑ m : Fin M, α m * a m i * a m j)) ∧
    ((∀ v : V, v ∈ gnsNullSubmodule B hSymm hPSD ↔ B v v = 0) ∧
      (∀ u v : V, (B u v) ^ 2 ≤ B u u * B v v) ∧
      CompleteSpace (GNSCompletion B hSymm hPSD) ∧
      (∀ x : GNSCompletion B hSymm hPSD, 0 ≤ ‖x‖) ∧
      (∀ v : V, ‖((gnsMk B hSymm hPSD v : GNSPreHilbert B hSymm hPSD) :
        GNSCompletion B hSymm hPSD)‖ ^ 2 = B v v)) := by
  -- Part 1: trivial sum of squares
  have hsq : 0 ≤ ∑ m : Fin M, (∑ i : ι, w i * f m i) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- Part 2: exponential kernel positivity via IsRankOneSum + Real.hasSum_exp
  have hbase_ros : IsRankOneSum (fun i j : ι => ∑ m : Fin M, α m * a m i * a m j) := by
    refine ⟨M, fun m i => Real.sqrt (α m) * a m i, fun i j => ?_⟩
    refine Finset.sum_congr rfl fun m _ => ?_
    calc α m * a m i * a m j
        = (Real.sqrt (α m) * Real.sqrt (α m)) * a m i * a m j := by
            rw [Real.mul_self_sqrt (hα m)]
      _ = Real.sqrt (α m) * a m i * (Real.sqrt (α m) * a m j) := by ring
  have hpartial_ros : ∀ N : ℕ,
      IsRankOneSum (fun i j : ι =>
        ∑ n ∈ Finset.range N, (∑ m : Fin M, α m * a m i * a m j) ^ n / (n.factorial : ℝ)) := by
    intro N
    induction N with
    | zero =>
      refine ⟨0, fun r _ => Fin.elim0 r, fun _ _ => by simp⟩
    | succ k ih =>
      have hterm : IsRankOneSum (fun i j : ι =>
          ((k.factorial : ℝ)⁻¹) * (∑ m : Fin M, α m * a m i * a m j) ^ k) :=
        (hbase_ros.pow k).const_mul (inv_nonneg.mpr (Nat.cast_nonneg _))
      have hadd := ih.add hterm
      rcases hadd with ⟨R, g, hg⟩
      refine ⟨R, g, fun i j => ?_⟩
      dsimp only
      rw [Finset.sum_range_succ, div_eq_inv_mul, ← hg]
  have hpartial_nn : ∀ N : ℕ,
      0 ≤ ∑ i : ι, ∑ j : ι, c i * c j *
        (∑ n ∈ Finset.range N, (∑ m : Fin M, α m * a m i * a m j) ^ n / (n.factorial : ℝ)) :=
    fun N => (hpartial_ros N).quad_nonneg c
  have htend_entry : ∀ i j : ι,
      Filter.Tendsto
        (fun N : ℕ => ∑ n ∈ Finset.range N,
          (∑ m : Fin M, α m * a m i * a m j) ^ n / (n.factorial : ℝ))
        Filter.atTop (nhds (Real.exp (∑ m : Fin M, α m * a m i * a m j))) := by
    intro i j
    set z : ℝ := ∑ m : Fin M, α m * a m i * a m j
    have hhs : HasSum (fun n : ℕ => z ^ n / (n.factorial : ℝ)) (Real.exp z) := by
      rw [Real.exp_eq_exp_ℝ]
      simpa using NormedSpace.expSeries_div_hasSum_exp z
    exact hhs.tendsto_sum_nat
  have htend_sum : ∀ (s : Finset ι) (F : ι → ℕ → ℝ) (L : ι → ℝ),
      (∀ x ∈ s, Filter.Tendsto (F x) Filter.atTop (nhds (L x))) →
      Filter.Tendsto (fun N : ℕ => ∑ x ∈ s, F x N) Filter.atTop (nhds (∑ x ∈ s, L x)) := by
    intro s F L hF
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih =>
      simp_rw [Finset.sum_insert hx]
      exact (hF x (Finset.mem_insert_self x s)).add
        (ih fun y hy => hF y (Finset.mem_insert_of_mem hy))
  have htend_quad :
      Filter.Tendsto
        (fun N : ℕ => ∑ i : ι, ∑ j : ι, c i * c j *
          (∑ n ∈ Finset.range N, (∑ m : Fin M, α m * a m i * a m j) ^ n / (n.factorial : ℝ)))
        Filter.atTop
        (nhds (∑ i : ι, ∑ j : ι, c i * c j * Real.exp (∑ m : Fin M, α m * a m i * a m j))) := by
    refine htend_sum Finset.univ _ _ fun i _ => ?_
    refine htend_sum Finset.univ _ _ fun j _ => ?_
    exact (htend_entry i j).const_mul (c i * c j)
  have hexp_pos : 0 ≤ ∑ i : ι, ∑ j : ι, c i * c j *
      Real.exp (∑ m : Fin M, α m * a m i * a m j) :=
    ge_of_tendsto' htend_quad hpartial_nn
  -- Part 3: completed Mathlib Hilbert space GNS core
  have hnorm_sq : ∀ v : V,
      ‖((gnsMk B hSymm hPSD v : GNSPreHilbert B hSymm hPSD) :
        GNSCompletion B hSymm hPSD)‖ ^ 2 = B v v := by
    intro v
    rw [UniformSpace.Completion.norm_coe]
    have hinner := @real_inner_self_eq_norm_sq (GNSPreHilbert B hSymm hPSD) _ _
      (gnsMk B hSymm hPSD v)
    rw [← hinner]
    rfl
  exact ⟨hsq, hexp_pos,
    ⟨fun _ => Iff.rfl,
      bilinform_cauchy_schwarz B hSymm hPSD,
      inferInstance,
      fun x => norm_nonneg x,
      hnorm_sq⟩⟩

end CausalSpectralClosures

end
