module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Power.Label.Table
import Mathlib.MeasureTheory.Integral.Prod

/-! Fubini for the infinite relative-angle integral and the common
label distribution. The logarithmic moment is taken before the
physical time is varied. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

namespace Power

variable {Ω : Type*} [MeasurableSpace Ω] {M : ℝ → ℝ → ℝ → ℝ} {B R b p z : ℝ}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {x y : Ω → ℝ}

namespace Label

theorem joint (h : Label M B μ x y R) (hp : 0 < p) (hb : b ∈ Ioc 0 B) (t : ℝ) :
    Integrable (fun w : Ω × ℝ => M (b * w.2) (t + x w.1) (t + y w.1)) (μ.prod (law p)) := by
  let _ := probability hp
  obtain ⟨C, hc, he⟩ := h.shifted t
  have hi := ((integrable_const (1 + |Real.log b|)).add (log_moment hp)).const_mul C
  have hm : Measurable (fun w : Ω × ℝ => M (b * w.2) (t + x w.1) (t + y w.1)) :=
    h.meas.comp (show Measurable (fun w : Ω × ℝ => ((t + x w.1, t + y w.1), b * w.2)) from
      ((measurable_const.add (h.left.comp measurable_fst)).prodMk
        (measurable_const.add (h.right.comp measurable_fst))).prodMk
          (measurable_const.mul measurable_snd))
  refine (hi.comp_snd μ).mono' hm.aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae he,
    Measure.quasiMeasurePreserving_snd.ae (Power.support p)] with w hw hz
  rw [Real.norm_eq_abs]
  have hbw : b * w.2 ∈ Ioc 0 B :=
    ⟨mul_pos hb.1 hz.1, (mul_le_of_le_one_right hb.1.le hz.2).trans hb.2⟩
  refine (hw _ hbw).trans (mul_le_mul_of_nonneg_left ?_ hc)
  rw [Pi.add_apply, Real.log_mul hb.1.ne' hz.1.ne', add_assoc 1]
  exact add_le_add le_rfl (abs_add_le _ _)

theorem swap (h : Label M B μ x y R) (hp : 0 < p) (hz : Real.exp z ≤ B) (t : ℝ) :
    table M p μ x y (t, z) = read p (raw M μ x y t) z := by
  let _ := probability hp
  exact integral_integral_swap (f := fun r u => M (Real.exp z * u) (t + x r) (t + y r))
    (h.joint hp ⟨Real.exp_pos _, hz⟩ t)

theorem average (h : Label M B μ x y R) (hp : 0 < p) (hz : Real.exp z ≤ B) :
    LabelAverage (mixture M (law p) ∘ opening z) (Window.table (table M p μ x y) z) μ x y R := by
  let _ := probability hp
  exact ⟨h.left, h.right, h.support, .of_forall fun k => .of_forall fun t =>
    ⟨(h.joint hp ((opening_valid hz).valid k) t).integral_prod_left, rfl⟩⟩

end Label

end Power

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
