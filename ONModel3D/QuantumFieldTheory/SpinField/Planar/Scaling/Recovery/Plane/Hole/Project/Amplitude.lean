module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.Pattern

/-! A real finite-plane reading acts as multiplication on the
square-root probability vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Project

open MeasureTheory UniqueCFT.Entropy Finset
open Scaling.Equator.Loop.Time.Light.Wave (full)

variable {α : Type} [DecidableEq α] (μ : ProbabilityMeasure (α → Bool)) (D : Finset α)

def read (f : Pattern D → ℝ) : EuclideanSpace ℂ (Pattern D) :=
  WithLp.toLp 2 fun p => ((f p * Real.sqrt (weight μ p) : ℝ) : ℂ)

omit [DecidableEq α] in
theorem read_apply (f : Pattern D → ℝ) (p : Pattern D) :
    (read μ D f).ofLp p = ((f p * Real.sqrt (weight μ p) : ℝ) : ℂ) :=
  rfl

omit [DecidableEq α] in
theorem read_one : read μ D (fun _ => 1) = full μ D := by
  simp only [read, full, one_mul]

theorem norm_read_sq (f : Pattern D → ℝ) :
    ‖read μ D f‖^2 = ∑ p : Pattern D, weight μ p * (f p)^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine sum_congr rfl fun p _ => ?_
  rw [read_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    mul_pow, Real.sq_sqrt (weight_nonneg μ p), mul_comm]

omit [DecidableEq α] in
theorem read_sub (f g : Pattern D → ℝ) :
    read μ D f - read μ D g = read μ D (fun p => f p - g p) := by
  ext p
  change ((f p * Real.sqrt (weight μ p) : ℝ) : ℂ) -
    ((g p * Real.sqrt (weight μ p) : ℝ) : ℂ) =
      (((f p - g p) * Real.sqrt (weight μ p) : ℝ) : ℂ)
  rw [← Complex.ofReal_sub, sub_mul]

theorem norm_sub_read_sq (f g : Pattern D → ℝ) :
    ‖read μ D f - read μ D g‖^2 = ∑ p : Pattern D, weight μ p * (f p - g p)^2 := by
  rw [read_sub, norm_read_sq]

theorem norm_read_le_one {f : Pattern D → ℝ} (hf : ∀ p, |f p| ≤ 1) :
    ‖read μ D f‖ ≤ 1 := by
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [one_pow, norm_read_sq, ← sum_weight μ D]
  refine sum_le_sum fun p _ => mul_le_of_le_one_right (weight_nonneg μ p) ?_
  simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hf p) 2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Project
end
