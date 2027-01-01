module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Jacobian
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple.Lines
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! Distance in the output chart controls input distance times
the scale at either endpoint, including across different shells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Motion

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Sphere
open scoped Topology

variable {t s u : ℝ} {x y q z : Point 2}

theorem one_le_J (hs : 0 ≤ s) (hu : u ∈ Icc (0:ℝ) 1) (x : Point 2) :
    1 ≤ J s x u := by
  have hq := Q_nonneg hs x
  have hp := hu.1
  rw [J,le_div_iff₀ (by positivity),one_mul,D]
  exact add_le_add le_rfl (mul_le_of_le_one_left hq hu.2)

theorem J_mono (hs : 0 ≤ s) (hu : u ∈ Icc (0:ℝ) 1) (h : radius x ≤ radius y) :
    J s x u ≤ J s y u := by
  have hq := Q_nonneg hs x
  have hr := Q_nonneg hs y
  have hp := hu.1
  have he : Q s x ≤ Q s y := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (pow_le_pow_left₀
      ((norm_nonneg _).trans (Collision.norm_le_radius x)) h 2) (by norm_num)) hs
  rw [J,J,div_le_div_iff₀ (by positivity) (by positivity),D,D]
  linarith only [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hu.2)]

theorem J_distance_ordered (hs : 0 ≤ s) (hu : u ∈ Icc (0:ℝ) 1) (h : radius x ≤ radius y) :
    J s y u * ‖y-x‖ ≤ 3*‖J s y u • y - J s x u • x‖ := by
  have hm := J_mono hs hu h
  have hi := J_pos hs x hu.1
  have hj := J_pos hs y hu.1
  let z := J s y u • y - J s x u • x
  have he := Current.Multiple.radius_triangle z (J s x u • x)
  rw [show z + J s x u • x = J s y u • y from sub_add_cancel ..,
    Stress.Geometry.radius_smul hj.le,Stress.Geometry.radius_smul hi.le] at he
  have hd : (J s y u-J s x u)*‖x‖ ≤ 2*‖z‖ := by
    apply (mul_le_mul_of_nonneg_left (Collision.norm_le_radius x) (sub_nonneg.mpr hm)).trans
    apply le_trans _ (Collision.Ring.radius_le_two_norm z)
    change (J s y u-J s x u)*radius x ≤ radius z
    linarith only [he,mul_le_mul_of_nonneg_left h hj.le]
  have h₁ := norm_sub_le z ((J s y u-J s x u) • x)
  rw [show z-(J s y u-J s x u) • x = J s y u • (y-x) by
    rw [sub_smul,smul_sub]
    unfold z
    abel,norm_smul,norm_smul,Real.norm_of_nonneg hj.le,Real.norm_of_nonneg (sub_nonneg.mpr hm)] at h₁
  change J s y u * ‖y-x‖ ≤ 3*‖z‖
  linarith only [h₁,hd]

theorem J_distance (hs : 0 ≤ s) (hu : u ∈ Icc (0:ℝ) 1) (x y : Point 2) :
    J s x u * ‖x-y‖ ≤ 3*‖J s x u • x - J s y u • y‖ := by
  rcases le_total (radius y) (radius x) with h|h
  · exact J_distance_ordered hs hu h
  rw [norm_sub_rev x,norm_sub_rev (J s x u • x)]
  exact (mul_le_mul_of_nonneg_right (J_mono hs hu h) (norm_nonneg _)).trans
    (J_distance_ordered hs hu h)

theorem moving_distance (t : ℝ) (hs : 0 ≤ s) (hu : u ∈ Icc (0:ℝ) 1) (x y : Point 2) :
    exp t * J s x u * ‖x-y‖ ≤ 3*‖moving t s x u-moving t s y u‖ := by
  rw [moving,moving,← neg_mul,← neg_mul,← smul_smul,← smul_smul,← smul_sub,norm_smul,
    norm_neg,Real.norm_of_nonneg (exp_pos t).le]
  linarith only [mul_le_mul_of_nonneg_left (J_distance hs hu x y) (exp_pos t).le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Motion
end
