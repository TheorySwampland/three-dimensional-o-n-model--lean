module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Angle.Seam
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Parametrize the punctured continuation by a second open disk,
centered on the diagonal direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angle

open Complex Filter Set
open scoped Classical Topology

def parameter (z : ℂ) : ℂ := (1+I*z)/(1-I*z)

variable {z : ℂ}

theorem disk_ne (hz : z ∈ Metric.ball (0:ℂ) 1) :
    1+I*z ≠ 0 ∧ 1-I*z ≠ 0 := by
  have h : ‖I*z‖ < 1 := by
    simpa only [norm_mul,norm_I,one_mul,Metric.mem_ball,dist_zero_right] using hz
  constructor
  · intro he
    have hu : I*z = -1 := eq_neg_iff_add_eq_zero.mpr (by rwa [add_comm])
    simp [hu] at h
  · intro he
    simp [(sub_eq_zero.mp he).symm] at h

theorem weight_ne (hz : z ∈ Metric.ball (0:ℂ) 1) : 1+z^2 ≠ 0 := by
  have he : 1+z^2 = (1+I*z)*(1-I*z) := by
    rw [← sq_sub_sq,mul_pow,I_sq]
    ring
  rw [he]
  exact mul_ne_zero (disk_ne hz).1 (disk_ne hz).2

theorem parameter_analytic (hz : z ∈ Metric.ball (0:ℂ) 1) :
    AnalyticAt ℂ parameter z := by
  unfold parameter
  exact (analyticAt_const.add (analyticAt_const.mul analyticAt_id)).div
    (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) (disk_ne hz).2

theorem parameter_ne (hz : z ∈ Metric.ball (0:ℂ) 1) : parameter z ≠ 0 :=
  div_ne_zero (disk_ne hz).1 (disk_ne hz).2

theorem diagonal_ratio (hz : z ∈ Metric.ball (0:ℂ) 1)
    (hp : 1 + I*parameter z ≠ 0) :
    ratio (I*parameter z) = (1+z)/(1-z) := by
  have h₀ : 1-z ≠ 0 := by
    intro e
    simp [(sub_eq_zero.mp e).symm] at hz
  have h₁ := (disk_ne hz).2
  have he : I*parameter z = (I-z)/(1-I*z) := by
    rw [parameter,← mul_div_assoc,mul_add,mul_one,← mul_assoc,I_mul_I]
    ring
  rw [ratio,← mul_div_assoc,div_eq_div_iff hp h₀,mul_sub I _ _,mul_one,
    ← mul_assoc I I,I_mul_I,he,parameter]
  field_simp
  ring_nf
  rw [I_sq]
  ring

theorem parameter_zero : parameter 0 = 1 := by simp [parameter]

theorem parameter_I (x : ℝ) :
    parameter (I*x) = (((1-x)/(1+x) : ℝ) : ℂ) := by
  rw [parameter,← mul_assoc,I_mul_I]
  push_cast
  simp only [neg_mul,one_mul,sub_eq_add_neg,neg_neg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angle
end
