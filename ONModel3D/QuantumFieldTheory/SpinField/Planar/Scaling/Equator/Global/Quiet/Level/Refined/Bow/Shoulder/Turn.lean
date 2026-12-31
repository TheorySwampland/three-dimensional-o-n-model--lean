module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Shoulder.Order
import Mathlib.Tactic.Linarith

/-! The normal direction of the adjacent cap expressed in
the first frame. Its small positive rotation selects the active
member on the negative tangent side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Shoulder

open Biarc Real Set
open scoped RealInnerProductSpace

variable {f g : Frame}

theorem projection (hb : g.base = f.base) (y : Space) :
    ⟪g.normal,y⟫ = ⟪f.normal,g.normal⟫ * ⟪f.normal,y⟫ +
      ⟪g.normal,f.tangent⟫ * ⟪f.tangent,y⟫ := by
  have ha := f.coordinates (g.normal+y)
  have hc := f.coordinates g.normal
  have hd := f.coordinates y
  have hz : ⟪f.base,g.normal⟫ = 0 := by rw [← hb,g.bn]
  simp only [inner_add_left,inner_add_right,hz,real_inner_comm g.normal y] at ha
  rw [hz] at hc
  rw [real_inner_comm f.tangent g.normal]
  linarith only [ha,hc,hd]

theorem orientation (hb : g.base = f.base) (hs : 0 ≤ ⟪g.normal,f.tangent⟫)
    (hn : ‖g.normal-f.normal‖ ≤ 1/100) :
    ⟪f.normal,g.normal⟫ ∈ Icc (1/2:ℝ) 1 ∧
    1-⟪f.normal,g.normal⟫ ≤ ⟪g.normal,f.tangent⟫ := by
  obtain ⟨h₁,h₂⟩ := chord_bound f.norm_normal g.norm_normal hn
  have hc := f.coordinates g.normal
  rw [show ⟪f.base,g.normal⟫ = 0 by rw [← hb,g.bn],g.nn,real_inner_comm g.normal f.tangent] at hc
  have hp : 0 ≤ ⟪f.normal,g.normal⟫ := by linarith only [h₂]
  exact ⟨⟨by linarith only [h₂],by linarith only [h₁]⟩,
    (sq_le_sq₀ h₁ hs).mp (by linarith only [hc,mul_nonneg hp h₁])⟩

theorem switched (hb : g.base = f.base) (hs : 0 ≤ ⟪g.normal,f.tangent⟫)
    (hn : ‖g.normal-f.normal‖ ≤ 1/100) {a : ℝ} (ha : |a| ≤ 3)
    (y : Space) (hy : ‖y‖ = 1) (hr : ‖y-f.base‖ ≤ 1/100) :
    (0 < Terminal.profile f g a a y → 0 < f.score a y ∨ 0 < g.score a y) ∧
    (Terminal.profile f g a a y < 0 → f.score a y < 0 ∧ g.score a y < 0) := by
  unfold Terminal.profile
  constructor
  · split <;> intro he
    · exact .inr he
    exact .inl he
  have hc := orientation hb hs hn
  have hl := (chord_bound f.norm_base hy hr).1
  simp only [Frame.score_eq,hb]
  exact signs hc.1 hc.2 (zone f hy hr)
    (by rw [abs_mul,abs_of_nonneg hl]; exact mul_le_mul_of_nonneg_right ha hl)
    (projection hb y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Shoulder
end
