module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fundamental.Increment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Continuity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Differentiating a smoothed primitive in real log time -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time

open UniqueCFT.Selection UniqueCFT.Selection.Loop Filter Set MeasureTheory
open scoped Topology

variable {α : ℝ} {F G : ℝ → ℝ}

theorem smooth_primitive (hα : 0 < α) (hf : Measurable F) (hg : Measurable G)
    (hu : Weighted α F 0) (hv : Weighted α G 0)
    (h : ∀ a b, F b-F a = ∫ v in a..b, G v) (t : ℝ) :
    HasDerivAt (smooth α F) (smooth α G t) t := by
  have hc := continuous_smooth hα hg hv
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have he : smooth α F = fun u => (∫ v in (0:ℝ)..u, smooth α G v) + smooth α F 0 :=
    funext fun u => (sub_eq_iff_eq_add.mp (smooth_increment hα hf hg hu hv h 0 u))
  rw [he]
  exact hd.add_const _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time
