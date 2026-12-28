module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive.Power

/-! Centering a diameter costs two magnetic dimensions. After moving
the common translation to the exterior word, its first and second
differences cost exactly one and two further powers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter Stress.Geometry Matrix
open scoped Topology RealInnerProductSpace

open MeasureTheory Scaling NonGaussian QFTInfra.Field.CorrelationFunction
open Insertion.Radial (Space Good Word state vector pairing inner_vector)

variable {K : Kernel 2} {Δ B h : ℝ} {μ : FieldLaw 2}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}


open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {r : ℝ}

theorem first_difference (hf : ContDiffAt ℝ ∞ f 0) :
    PowerBound (fun t => f t - f 0) 1 := by
  obtain ⟨C,hC⟩ := (hf.differentiableAt (by simp)).hasDerivAt.isBigO_sub.bound
  refine ⟨C, ?_⟩
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds hC] with t ht he
  simpa only [Real.rpow_one, sub_zero, Real.norm_of_nonneg (show 0 < t from ht).le] using he

theorem odd_difference (hf : ContDiffAt ℝ ∞ f 0) :
    PowerBound (fun t => f t - f (-t)) 1 := by
  have hs : ContDiffAt ℝ ∞ (fun t => f (-t)) 0 := by
    have h : ContDiffAt ℝ ∞ f (-(0 : ℝ)) := by simpa
    exact h.comp 0 (f := fun x => -x) (by fun_prop)
  apply ((first_difference hf).sub (first_difference hs)).congr
  exact Eventually.of_forall fun t => by simp only [neg_zero, sub_sub_sub_cancel_right]

theorem second_difference (hf : ContDiffAt ℝ ∞ f 0) : PowerBound (bend f) 2 := by
  obtain ⟨C,hC⟩ := even_difference hf
  refine ⟨C, ?_⟩
  filter_upwards [hC] with t ht
  rw [Real.rpow_two]
  exact ht

theorem centered_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (u : Direction) :
    PowerBound (fun t => centered K Δ t u) (2*Δ) := by
  apply PowerBound.of_norm_sq
  refine ⟨8 * (2 : ℝ) ^ (4 * Δ), ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with t ht
  rw [Real.norm_of_nonneg (sq_nonneg _), centered_norm_sq (magneticExtension_conformal hν hS h)
    (Inversion.empty_kernel h.moments) h.normalization ht.1 (by linarith [ht.2]),
    show (2:ℝ)*(2*Δ) = 4*Δ by ring]
  exact (shell_bound hν hS h ht.1 ht.2.le u).2

theorem centered_scale (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (u : Direction) (hr : 0 < r) :
    PowerBound (fun t => centered K Δ (t*r) u) (2*Δ) :=
  ((centered_bound hν hS h u).scale hr).congr
    (Eventually.of_forall fun t => by dsimp only; rw [mul_comm r])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive
end
