module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Cap.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Turn
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Envelope

/-! The spherical volume of the smooth cap is positive and independent
of its center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere

open MeasureTheory
open QFTInfra.Foundation (Point)

def capMass (s : ℝ) : ℝ := ∫ x, weight 3 x * cap s 0 x

theorem capMass_eq (s : ℝ) (a : Point 2) :
    (∫ x, weight 3 x * cap s a x) = capMass s := by
  by_cases ha : a = 0
  · subst a
    rfl
  obtain ⟨b,hb,hba⟩ := turn_origin ha
  subst a
  unfold capMass
  rw [← integral_turn b (cap s (turn b 0))]
  refine integral_congr_ae ?_
  filter_upwards [(volume : Measure (Point 2)).ae_ne b] with x hx
  rw [cap_turn s hb.symm hx]

theorem capMass_pos {s : ℝ} (_hs : 0 < s) : 0 < capMass s := by
  let F (x : Point 2) := weight 3 x * cap s 0 x
  have hc : Continuous F := (smooth_weight 3).continuous.mul (smooth_cap s 0).continuous
  have hn (x : Point 2) : 0 ≤ F x := mul_nonneg (weight_pos 3 x).le (cap_mem s 0 x).1
  have hi : Integrable F := (weight_integrable (by norm_num : (3/2:ℝ) < 3)).mono'
    hc.aestronglyMeasurable (.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hn x)]
      exact mul_le_of_le_one_right (weight_pos 3 x).le (cap_mem s 0 x).2)
  refine integral_pos_of_integrable_nonneg_ne_zero (x := 0) hc hi hn ?_
  change weight 3 (0 : Point 2) * cap s 0 0 ≠ 0
  rw [cap_center, mul_one]
  exact (weight_pos 3 0).ne'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere
end
