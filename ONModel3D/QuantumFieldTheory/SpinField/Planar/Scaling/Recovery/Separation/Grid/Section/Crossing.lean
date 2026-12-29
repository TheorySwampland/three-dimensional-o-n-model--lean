module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Unit.Rectangle.Corner
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Box.Geometry

/-! The first change of a predicate along a word of positive mass
exhibits two physical points of that word at one mesh step. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Grid.Section

open Critical QFTInfra.Foundation
open NonGaussian.Bridge (ordinary ordinary_first ordinary_last_step freeGraph freeGraph_jump)
open NonGaussian.Threshold (betaChi_pos)

variable {a : Spacing} {Λ : Finset Site} {x y : ↥Λ} {w : List ↥Λ}
local notation "g" => freeGraph betaChi_pos.le Λ

theorem step {i j : ↥Λ} (a : Spacing) (h : (freeGraph betaChi_pos.le Λ).jump i j ≠ 0) :
    dist (location a i.val) (location a j.val) = a.val := by
  rw [Block.Unit.distance]
  obtain ⟨k,hk|hk⟩ := freeGraph_jump betaChi_pos.le Λ h
  · rw [norm_sub_rev,hk,add_sub_cancel_left,Pi.norm_single,norm_one,mul_one]
  rw [hk,add_sub_cancel_left,Pi.norm_single,norm_one,mul_one]

theorem crossing (P : Point 2 → Prop) (hx : P (location a x.val))
    (hy : ¬P (location a y.val)) (hw : ordinary g 1 x y w ≠ 0) :
    ∃ i ∈ w, ∃ j ∈ w, P (location a i.val) ∧ ¬P (location a j.val) ∧
      dist (location a i.val) (location a j.val) = a.val := by
  obtain ⟨u,j,v,rfl,hj,hu,_⟩ :=
    (ordinary_first (hit := fun z : ↥Λ => ¬P (location a z.val)) g 1 hw hy).split
  have hn : x ≠ j := by
    rintro rfl
    exact hj hx
  obtain ⟨i,hi,he⟩ := ordinary_last_step hn hw
  exact ⟨i,List.mem_append_left _ hi,j,by simp,not_not.mp (hu i hi),hj,step a he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Grid.Section
