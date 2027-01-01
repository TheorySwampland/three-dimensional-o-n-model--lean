module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Perturb.Pick.Grade
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Rescale diagonal samples to the full unit ball while keeping the derivative direction fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb.Pick

open Finset
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update.Power (Form extract weight weight_power)
open Word.Arm (Sampling)
open scoped Classical

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {D d i n N J k : ℕ}

theorem slope_homogeneous {P : E → F} (h : Form (n+1) P) (x ξ : E)
    {a : ℝ} (ha : a ≠ 0) :
    slope (n+1) P (a • x) ξ = a^n • slope (n+1) P x ξ := by
  have ht (t : ℝ) : P (a • x + t • a • ξ) = a^(n+1) • P (x+t • ξ) := by
    rw [← h.scale,smul_add,smul_comm t]
  have hs : slope (n+1) P (a • x) (a • ξ) = a^(n+1) • slope (n+1) P x ξ := by
    rw [slope,slope,funext ht,extract,extract,smul_sum]
    exact sum_congr rfl fun _ _ => smul_comm ..
  rw [slope_smul h,pow_succ',mul_smul] at hs
  simpa only [inv_smul_smul₀ ha] using congrArg (a⁻¹ • ·) hs

theorem full {P W : E → F} (hP : Form (n+1) P) (hW : Form n W) (x ξ : E) :
    (2:ℝ)^n • (slope (n+1) P (((1:ℝ)/2) • x) ξ - W (((1:ℝ)/2) • x)) =
      slope (n+1) P x ξ - W x := by
  rw [slope_homogeneous hP x ξ (by norm_num : (1:ℝ)/2 ≠ 0),hW.scale,← smul_sub,smul_smul,
    ← mul_pow]
  norm_num

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb.Pick
end
