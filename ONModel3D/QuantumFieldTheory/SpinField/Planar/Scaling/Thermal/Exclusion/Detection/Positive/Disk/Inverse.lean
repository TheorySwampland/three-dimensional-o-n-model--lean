module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Approximation

/-! A continuous bounded inverse for angular readouts. It works
for signed coefficients, including cells on which a coefficient
vanishes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Gibbs

def inverse (δ t : ℝ) := t / (t^2 + δ^2)

variable {δ : ℝ} (hd : 0 < δ)

theorem inverse_continuous (hd : 0 < δ) : Continuous (inverse δ) :=
  continuous_id.div ((continuous_id.pow 2).add continuous_const) fun t =>
    (add_pos_of_nonneg_of_pos (sq_nonneg t) (sq_pos_of_pos hd)).ne'

include hd

theorem inverse_bound (t : ℝ) : |inverse δ t| ≤ δ⁻¹ := by
  rw [inverse,abs_div,abs_of_pos (by positivity : 0 < t^2 + δ^2),← one_div,
    div_le_div_iff₀ (by positivity) hd]
  nlinarith only [sq_nonneg (|t|-δ),sq_nonneg δ,sq_nonneg t,sq_abs t]

theorem inverse_residual (t : ℝ) :
    |1 - inverse δ t * t| ≤ 1 ∧ |1 - inverse δ t * t| * |t| ≤ δ := by
  have ha : 0 < t^2 + δ^2 := by positivity
  have he : 1 - inverse δ t * t = δ^2 / (t^2 + δ^2) := by
    rw [inverse]
    field_simp
    ring
  rw [he,abs_of_nonneg (by positivity)]
  refine ⟨(div_le_iff₀ ha).mpr (by nlinarith [sq_nonneg t]),?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ ha,show δ^2 * |t| = δ * (|t| * δ) by ring]
  refine mul_le_mul_of_nonneg_left ?_ hd.le
  nlinarith only [sq_nonneg (|t|-δ),sq_nonneg δ,sq_nonneg t,sq_abs t]

def invert (hd : 0 < δ) (U : Exterior h) : Exterior h :=
  ⟨⟨fun σ => inverse δ (U.val σ),(inverse_continuous hd).comp U.val.continuous⟩,
    fun _ _ he => congrArg (inverse δ) (U.property he)⟩

theorem invert_bound (U : Exterior h) : ‖(invert hd U).val‖ ≤ δ⁻¹ :=
  (ContinuousMap.norm_le _ (by positivity)).mpr fun σ => by
    rw [Real.norm_eq_abs]
    exact inverse_bound hd _

end Gibbs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
