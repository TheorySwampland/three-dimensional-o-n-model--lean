module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile

/-! The offset cube has radius comparable to αu about v, to u about
the origin, and to one about the distant negative label. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap

open QFTInfra.Foundation

variable {y v w : Point 2} {u α Δ : ℝ} (h : Setting y v u α)
include h

theorem Setting.mul_pos : 0 < α * u := _root_.mul_pos h.radius h.pos

theorem Setting.ne_zero : v ≠ 0 := norm_pos_iff.mp (h.size.trans_gt h.pos)

theorem Setting.y_ne : y ≠ 0 := norm_pos_iff.mp (h.unit.trans_gt zero_lt_one)

theorem Setting.different : v ≠ y := by
  intro he
  have hv := h.size
  rw [he, h.unit] at hv
  linarith only [hv, h.small]

theorem Setting.dist_v (hw : w ∈ (patch Δ v u α).region) :
    α * u / 2 ≤ dist v w ∧ dist v w ≤ 2 * (α * u) := by
  have hs := Ring.shell_dist (e := (1 : Point 2)) norm_one h.mul_pos hw
  constructor <;> linarith only [hs.1, hs.2, h.mul_pos]

theorem Setting.norm_w (hw : w ∈ (patch Δ v u α).region) :
    u / 2 ≤ ‖w‖ ∧ ‖w‖ ≤ 2 * u := by
  have hd : dist v w ≤ u / 4 := (h.dist_v hw).2.trans (by
    linarith only [mul_le_mul_of_nonneg_right h.thin h.pos.le])
  have hh := abs_norm_sub_norm_le v w
  rw [← dist_eq_norm, h.size, abs_le] at hh
  constructor <;> linarith only [hh.1, hh.2, hd, h.pos]

theorem Setting.dist_y (hw : w ∈ (patch Δ v u α).region) :
    1 / 2 ≤ dist w y ∧ dist w y ≤ 2 := by
  have hh := norm_sub_norm_le y w
  rw [← dist_eq_norm, dist_comm] at hh
  constructor <;> linarith only [hh, dist_le_norm_add_norm w y, h.unit, (h.norm_w hw).2, h.small]

theorem Setting.shape_mul (hw : w ∈ (patch Δ v u α).region) :
    (patch Δ v u α).shape w * powerKernel Δ v w = 1 :=
  Ring.shell_shape_mul (e := (1 : Point 2)) norm_one h.mul_pos hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap
