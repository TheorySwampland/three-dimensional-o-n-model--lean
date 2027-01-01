module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Sensor.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Bound
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integrate the coupled kernels at a common sensor displacement.
All resulting constants are uniform on a family of regular tiles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Tile

open MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Source.Motion

def Joint (L H : ℝ) :=
  ∀ {P Q : Tile} {B : ℝ} {q : Point 2}, Aligned P Q →
    P.Regular B L q → Q.Regular B L q → ∀ z : Point 2, ‖z‖ ≤ 1 →
    ∀ w, |P.test z w - Q.test z w| ≤ H * size P Q

theorem joint (L : ℝ) : ∃ H ≥ (1:ℝ), Joint L H := by
  obtain ⟨C,hC,hf⟩ := uniform_form
  obtain ⟨D,hD,hw⟩ := uniform_weight
  let S := closedBall (0:Point 2) 768
  refine ⟨max 1 (charge C D L * volume.real S),le_max_left ..,?_⟩
  intro P Q B q h e f z hz w
  have he (R : Tile) (r : R.Regular B L q) : R.test z w = ∫ p in S, R.body z w p := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => ?_).symm
    exact r.body_zero (le_of_not_ge (by simpa only [S,mem_closedBall,dist_zero_right] using hp)) _ _
  rw [he P e,he Q f,← integral_sub (e.body_integrable hz w).integrableOn
    (f.body_integrable hz w).integrableOn,← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const
    (C := charge C D L * size P Q) measure_closedBall_lt_top ?_).trans ?_
  · intro p hp
    rw [Real.norm_eq_abs]
    exact h.body_diff e f (zero_le_one.trans hC) (zero_le_one.trans hD) hf hw hz w
      (by simpa only [S,mem_closedBall,dist_zero_right] using hp)
  exact le_trans (le_of_eq (by rw [mul_right_comm]))
    (mul_le_mul_of_nonneg_right (le_max_right ..) (size_pos e Q).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Tile
end
