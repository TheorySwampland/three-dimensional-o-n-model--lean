module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Window
import Mathlib.Analysis.Convex.Integral

/-! Centering, weighting and averaging over the design preserve
ordinary magnetic locality. Centering is a contraction in L². -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law

open Critical Scaling Scaling.Collision Scaling.FirstZero MeasureTheory Filter
open scoped Topology InnerProductSpace
open QFTInfra.Foundation

variable {μ : FieldLaw 2} {x : Point 2} {r : ℝ}

def constant (μ : FieldLaw 2) : Space μ :=
  (memLp_const (1 : ℝ) : MemLp _ 2 μ.toMeasure).toLp _

theorem constant_ae (μ : FieldLaw 2) :
    ∀ᵐ ω ∂μ.toMeasure, constant μ ω = 1 :=
  (memLp_const (1 : ℝ) : MemLp _ 2 μ.toMeasure).coeFn_toLp

theorem constant_mem (μ : FieldLaw 2) (x : Point 2) (r : ℝ) :
    constant μ ∈ localSpace μ x r := by
  refine Submodule.le_topologicalClosure _ (Submodule.subset_span ?_)
  refine ⟨0, Fin.elim0, fun i => Fin.elim0 i, ?_⟩
  filter_upwards [constant_ae μ] with ω hω
  simp [hω]

theorem inner_constant (Y : Space μ) : ⟪constant μ,Y⟫_ℝ = ∫ ω, Y ω ∂μ.toMeasure := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [constant_ae μ] with ω hω
  rw [hω, Real.inner_apply, one_mul]

theorem norm_constant (μ : FieldLaw 2) : ‖constant μ‖ = 1 := by
  have hs : ‖constant μ‖^2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_constant, integral_eq_const (constant_ae μ)]
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_one] using congrArg Real.sqrt hs

def center (Y : Space μ) : Space μ :=
  Y - ⟪constant μ,Y⟫_ℝ • constant μ

theorem center_mem {Y : Space μ} (hy : Y ∈ localSpace μ x r) :
    center Y ∈ localSpace μ x r :=
  (localSpace μ x r).sub_mem hy ((localSpace μ x r).smul_mem _ (constant_mem μ x r))

theorem center_ae (Y : Space μ) :
    ∀ᵐ ω ∂μ.toMeasure, center Y ω = Y ω - ∫ τ, Y τ ∂μ.toMeasure := by
  unfold center
  rw [inner_constant]
  let a := ∫ τ, Y τ ∂μ.toMeasure
  filter_upwards [Lp.coeFn_sub Y (a • constant μ), Lp.coeFn_smul a (constant μ),
    constant_ae μ] with ω hs hm hc
  rw [hs, Pi.sub_apply, hm, Pi.smul_apply, hc, smul_eq_mul, mul_one]

theorem center_zero (Y : Space μ) : (∫ ω, center Y ω ∂μ.toMeasure) = 0 := by
  rw [← inner_constant, center, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_constant, one_pow, mul_one, sub_self]

theorem center_norm (Y : Space μ) : ‖center Y‖ ≤ ‖Y‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [center, norm_sub_sq_real, real_inner_smul_right, norm_smul, norm_constant,
    mul_one, Real.norm_eq_abs, sq_abs, real_inner_comm Y]
  nlinarith only [sq_nonneg ⟪constant μ,Y⟫_ℝ]

theorem weighted {J : Type} (s : Finset J) (a : J → ℝ) {Y : J → Space μ} {C : J → ℝ}
    (hy : ∀ j ∈ s, Y j ∈ localSpace μ x r) (hb : ∀ j ∈ s, ‖Y j‖ ≤ C j) :
    (∑ j ∈ s, a j • Y j) ∈ localSpace μ x r ∧
      ‖∑ j ∈ s, a j • Y j‖ ≤ ∑ j ∈ s, |a j| * C j := by
  refine ⟨(localSpace μ x r).sum_mem (fun j hj => (localSpace μ x r).smul_mem _ (hy j hj)),
    (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)⟩
  intro j hj
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hb j hj) (abs_nonneg _)

theorem average {A : Type} [MeasurableSpace A] {P : Measure A} [IsProbabilityMeasure P]
    {Y : A → Space μ} {C : ℝ} (hm : AEStronglyMeasurable Y P)
    (hy : ∀ᵐ π ∂P, Y π ∈ localSpace μ x r) (hb : ∀ᵐ π ∂P, ‖Y π‖ ≤ C) :
    Integrable Y P ∧ (∫ π, Y π ∂P) ∈ localSpace μ x r ∧ ‖∫ π, Y π ∂P‖ ≤ C := by
  have hi : Integrable Y P := (integrable_const C).mono' hm hb
  have hs : IsClosed (localSpace μ x r : Set (Space μ)) := isClosed_closure
  refine ⟨hi, (localSpace μ x r).convex.integral_mem hs hy hi, ?_⟩
  simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
