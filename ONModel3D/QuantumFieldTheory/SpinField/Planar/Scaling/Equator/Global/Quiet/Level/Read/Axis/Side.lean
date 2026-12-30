module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Axis.Cone
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Hinge.Center
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two signs of the curvature give opposite sides of
a circle tangent to the horizontal axis. For nonzero curvature
each marked point has a true circular neighbourhood. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Axis

open Set Metric Biarc
open Strong.Hinge (arc axial axial_score continuous_score)

variable {a d : ℝ} {z : ℂ}

def center (a : ℝ) : ℂ := ⟨0,-a⁻¹⟩

theorem form (f : Frame) (a : ℝ) (z : ℂ) :
    z ∈ arc (axial f) a ↔ 0 < a*‖z‖^2 + 2*z.im := by
  change 0 < (axial f).score a (stereo z) ↔ _
  rw [axial_score,div_pos_iff_of_pos_right (by positivity)]
  constructor <;> intro h <;> linarith only [h]

theorem frontier_height (f : Frame) (hz : z ∈ frontier (arc (axial f) a)) :
    z.im = height a ‖z‖ := by
  have h : 0 = (axial f).score a (stereo z) :=
    frontier_lt_subset_eq continuous_const (continuous_score _ _) hz
  have hd : 4+‖z‖^2 ≠ 0 := by positivity
  rw [axial_score,eq_div_iff hd,zero_mul] at h
  unfold height
  linarith only [h]

theorem quadratic (ha : a ≠ 0) (z : ℂ) :
    a * (dist z (center a)^2 - |a⁻¹|^2) = a*‖z‖^2 + 2*z.im := by
  rw [dist_eq_norm,Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply,
    Complex.sub_re,Complex.sub_im,sq_abs]
  unfold center
  dsimp
  field_simp
  ring

theorem circular (ha : a ≠ 0) (f : Frame) :
    arc (axial f) a = ball (center a) |a⁻¹| ∨
      arc (axial f) a = (closedBall (center a) |a⁻¹|)ᶜ := by
  rcases ha.lt_or_gt with hn|hp
  · left
    ext z
    rw [form,← quadratic ha,mem_ball,← sq_lt_sq₀ dist_nonneg (abs_nonneg _)]
    rw [show a * (dist z (center a)^2 - |a⁻¹|^2) =
      -a * (|a⁻¹|^2 - dist z (center a)^2) by ring,
      mul_pos_iff_of_pos_left (neg_pos.mpr hn),sub_pos]
  right
  ext z
  rw [form,← quadratic ha,mem_compl_iff,mem_closedBall,not_le,
    ← sq_lt_sq₀ (abs_nonneg _) dist_nonneg,mul_pos_iff_of_pos_left hp,sub_pos]

namespace Band

variable (h : Band a d)
include h

theorem mark_edge (ha : a ≠ 0) (hz : z ∈ points a (level d)) :
    dist z (center a) = |a⁻¹| := by
  have hv := (on_iff.mp hz).2
  have hr := h.radius hz
  rw [dist_zero_right] at hr
  have he : a * (dist z (center a)^2 - |a⁻¹|^2) = 0 := by
    rw [quadratic ha,hr,hv,height]
    ring
  exact (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).mp (sub_eq_zero.mp
    ((mul_eq_zero.mp he).resolve_left ha))

theorem round (ha : a ≠ 0) (f : Frame) (hz : z ∈ points a (level d)) :
    Cut.RoundAt (arc (axial f) a) z (100*(1/100000)*d) := by
  have hd : d ≤ |a⁻¹| := by
    rw [abs_inv,← one_div,le_div_iff₀ (abs_pos.mpr ha),mul_comm]
    exact h.product
  refine ⟨center a,|a⁻¹|,by linarith only [hd,h.size],h.mark_edge ha hz,?_⟩
  rcases circular ha f with he|he
  · exact Or.inl (congrArg (fun S => S ∩ ball z (100*(1/100000)*d)) he)
  exact Or.inr (congrArg (fun S => S ∩ ball z (100*(1/100000)*d)) he)

end Band

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Axis
end
