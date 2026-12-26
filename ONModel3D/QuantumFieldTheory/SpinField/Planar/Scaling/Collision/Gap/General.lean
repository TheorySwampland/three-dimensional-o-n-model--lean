module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap.Geometry.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Gauge.Power

/-! The patch uses the inverse of the actual two-point function
even when the estimate charges a larger price for each leg. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap

open QFTInfra.Foundation

def patchAt (Γ : Ring.Gauge) (v : Point 2) (u α : ℝ) :=
  Γ.shell v (1 : Point 2) (α*u)

variable {y v w : Point 2} {Γ : Ring.Gauge} {u α : ℝ}

namespace Setting

variable (h : Setting y v u α)
include h

theorem dist_v_at (hw : w ∈ (patchAt Γ v u α).region) :
    α*u / 2 ≤ dist v w ∧ dist v w ≤ 2*(α*u) := h.dist_v (Δ := 0) hw

theorem norm_w_at (hw : w ∈ (patchAt Γ v u α).region) :
    u/2 ≤ ‖w‖ ∧ ‖w‖ ≤ 2*u := h.norm_w (Δ := 0) hw

theorem dist_y_at (hw : w ∈ (patchAt Γ v u α).region) :
    1/2 ≤ dist w y ∧ dist w y ≤ 2 := h.dist_y (Δ := 0) hw

theorem kernel_pos_at (hw : w ∈ (patchAt Γ v u α).region) : 0 < Γ.kernel v w :=
  Ring.Control.kernel_pos Γ (dist_pos.mp ((half_pos h.mul_pos).trans_le (h.dist_v_at hw).1))

theorem shape_mul_at (hw : w ∈ (patchAt Γ v u α).region) :
    (patchAt Γ v u α).shape w * Γ.kernel v w = 1 := inv_mul_cancel₀ (h.kernel_pos_at hw).ne'

end Setting
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap
end
