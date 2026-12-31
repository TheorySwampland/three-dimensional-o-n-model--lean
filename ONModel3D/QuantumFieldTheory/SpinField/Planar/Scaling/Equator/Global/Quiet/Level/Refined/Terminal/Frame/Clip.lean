module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Frame.Interior
import Mathlib.Tactic.Linarith

/-! Both chart orientations meet the hypotheses of the common two-pivot estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal

open Set Metric Filter Real Biarc
open scoped RealInnerProductSpace Topology

variable {f k : Frame} {h H C l a b L : ℝ} {z x : ℂ} {y : Space} {F E : Set ℂ}

theorem face_mono (e : Bool) (h : F ⊆ E) : face e F E ⊆ face e E F := by
  cases e
  · exact compl_subset_compl.mpr h
  exact h

theorem Shoulder.facing (g : Shoulder C h l a b z F E f k)
    (ha : |a| ≤ 10) (hb : |b| ≤ 10) (hc : 0 ≤ C*h)
    (hd : C*h ≤ H/10^10) (hs : C^4*h^2 ≤ H^2/10^16)
    (hh : 0 < H) (hu : 2*L ≤ 1/100) (hl : 2*L ≤ l)
    (hf : F ⊆ E) (e : Bool) :
    Facing f k a b H L e (f.disk (2*L) ∩ interior (face e F E))
      (f.disk (2*L) ∩ interior (face e E F)) := by
  refine ⟨(f.disk_open _).inter isOpen_interior,(f.disk_open _).inter isOpen_interior,
    inter_subset_inter_right _ (interior_mono (face_mono e hf)),inter_subset_left,?_,?_,?_,?_⟩
  · intro y hy h₁ h₂
    have h₃ : ‖stereo y-f.base‖ < 2*L := hy
    exact ⟨hy,g.interior_side ha hb hc (h₃.trans_le hl) (hd.trans_lt h₁)
      (h₃.le.trans hu) e h₂⟩
  · intro y hy h₁ h₂ hy'
    have h₃ : ‖stereo y-f.base‖ < 2*L := hy
    have h₄ := g.side (h₃.trans_le hl) (hd.trans_lt h₁) (!e) (by
      rw [sign_switch]; exact neg_pos.mpr h₂)
    rw [face_switch] at h₄
    exact h₄ (interior_subset hy'.2)
  · intro y hy h₁ h₂
    have h₃ : ‖stereo y-f.base‖ < 2*L := hy
    exact ⟨hy,g.inner_side ha hb hc hd hs (h₃.trans_le hl) h₁ hh e h₂⟩
  intro y hy h₁ h₂ hy'
  have h₃ : ‖stereo y-f.base‖ < 2*L := hy
  have h₄ := g.inner_side ha hb hc hd hs (h₃.trans_le hl) h₁ hh (!e) (by
    rw [sign_switch]; linarith only [h₂])
  rw [face_switch] at h₄
  exact (interior_subset h₄) (interior_subset hy'.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal
end
