module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Slit.Tube
import Mathlib.Tactic.Linarith

/-! Measurable retained windows and the two ends of the slit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Slit

open Set Filter MeasureTheory
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Opening.Guard (spot Flat)
open Stress.Fixed.Construction.Displacement.Report (Layer.cmi)

variable (f : Curve) {r : ℝ}

theorem Curve.line_top (hr : 0 < r) : f.line r r = 0 := by
  rw [line,div_self hr.ne',f.top,mul_zero]

theorem Curve.line_bottom (hr : 0 < r) : f.line r (-r) = 0 := by
  rw [line,neg_div,div_self hr.ne',f.bottom,mul_zero]

theorem Curve.line_end (hr : 0 < r) (y : ℝ) : |f.line r y| ≤ |(|y| - r)|/4 := by
  rcases le_total 0 y with hy|hy
  · simpa only [f.line_top hr,sub_zero,abs_of_nonneg hy] using f.line_lip hr y r
  have h := f.line_lip hr y (-r)
  rw [f.line_bottom hr,sub_zero] at h
  rw [abs_of_nonpos hy,show -y-r = -(y - -r) by linarith only,abs_neg]
  exact h

theorem Curve.continuous_offset : Continuous f.offset := by
  have h : LipschitzWith 1 f.offset := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul]
    linarith only [f.lip x y,abs_nonneg (x-y)]
  exact h.continuous

theorem Curve.continuous_line (r : ℝ) : Continuous (f.line r) :=
  continuous_const.mul (f.continuous_offset.comp (continuous_id.div_const _))

theorem window_keep (r e : ℝ) : Sweep.Window (keep f r e) := by
  refine ⟨(Arm.Slot.window_D r).measurable.inter ?_,
    (Arm.Slot.window_D r).bounded.subset inter_subset_left⟩
  exact (isClosed_le continuous_const
    (Complex.continuous_re.sub ((f.continuous_line r).comp Complex.continuous_im)).abs).measurableSet

theorem window_seam (r e : ℝ) : Sweep.Window (seam f r e) :=
  (Arm.Slot.window_D _).sdiff (window_keep ..)

theorem window_prior (r a e : ℝ) : Sweep.Window (prior f r a e) :=
  (window_keep ..).inter (Arm.Opening.window_ends ..)

end Slit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
