module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Fence.Condition

/-!
# Duality against continuous unit tests

The regularized sign preserves locality even when the function being
tested vanishes. All estimates hold before sending the regularization
parameter to zero.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist Filter
open MeasureTheory hiding average
open scoped Topology

namespace Fence

open Joint


def sign (ε x : ℝ) : ℝ := x / (|x| + ε)

variable {ε : ℝ}

theorem sign_cont (hε : 0 < ε) : Continuous (sign ε) :=
  continuous_id.div (continuous_abs.add continuous_const) (fun _ => by positivity)

theorem sign_bound (hε : 0 < ε) (x : ℝ) : |sign ε x| ≤ 1 := by
  rw [sign, abs_div, abs_of_pos (by positivity : 0 < |x| + ε), div_le_one (by positivity)]
  exact le_add_of_nonneg_right hε.le

theorem sign_le (hε : 0 < ε) (x : ℝ) : |x| - sign ε x * x ≤ ε := by
  rw [sub_le_comm, sign, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith [sq_abs x, sq_nonneg ε]

variable {I : Type} [Fintype I] [DecidableEq I] {S T O : Finset I}
    {V W F G H : Table I} {d : ℝ}

omit [DecidableEq I] in
theorem avg_sign (hw : Positive W) (hf : Continuous F) (hε : 0 < ε) :
    average W (fun z => |F z|) ≤ average W (fun z => sign ε (F z) * F z) + ε := by
  have hs : Continuous (fun z => sign ε (F z) * F z) := ((sign_cont hε).comp hf).fun_mul hf
  rw [← sub_le_iff_le_add', ← Delete.sub_average hw.cont hf.abs hs]
  have hh := Delete.avg_nonneg hw (F := fun z => ε - (|F z| - sign ε (F z) * F z))
    (fun z => sub_nonneg.mpr (sign_le hε (F z)))
  rw [Delete.average_sub hw (hf.abs.fun_sub hs)] at hh
  exact sub_nonneg.mp hh

theorem integral_sign {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Integrable f μ) (hε : 0 < ε) :
    (∫ z, |f z| ∂μ) ≤ (∫ z, sign ε (f z) * f z ∂μ) + ε := by
  have hs : Integrable (fun z => sign ε (f z) * f z) μ := by
    refine hf.abs.mono' (((sign_cont hε).comp_aestronglyMeasurable hf.aestronglyMeasurable).mul
      hf.aestronglyMeasurable) (.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (sign_bound hε _)
  have h := integral_mono (hf.abs.sub hs) (integrable_const ε)
    (fun z => sign_le hε (f z))
  rw [integral_sub' hf.abs hs, integral_const, probReal_univ, one_smul] at h
  linarith

end Fence

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
