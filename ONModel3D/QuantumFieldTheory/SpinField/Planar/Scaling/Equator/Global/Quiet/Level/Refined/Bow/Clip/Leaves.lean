module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Clip.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Seen

/-! The four regions of a defect use the same supporting
family and the same two windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Clip

open Set Real
open Bow.Fan (Chart)
open Latitude (widths belt)
open Loop.Ratio (radius)

variable {C β w l : ℝ} {g : Family} {X Y S : Region} {t : ℝ × ℝ → ℝ}

theorem All.left (h : All C β w l g X Y) : leaf C β w l g X Y X := by
  refine ⟨h,fun θ ht => ?_⟩
  have e := h θ ht
  exact ⟨⟨e.sweep.left,fun _ _ => subset_union_left,fun _ _ => inter_subset_left,
    fun _ _ => subset_union_left⟩,e.joint.left⟩

theorem All.right (h : All C β w l g X Y) : leaf C β w l g X Y Y := by
  refine ⟨h,fun θ ht => ?_⟩
  have e := h θ ht
  exact ⟨⟨e.sweep.right,fun _ _ => subset_union_right,fun _ _ => inter_subset_right,
    fun _ _ => subset_union_right⟩,e.joint.right⟩

theorem All.inter (h : All C β w l g X Y) : leaf C β w l g X Y (fun z => X z ∩ Y z) := by
  refine ⟨h,fun θ ht => ?_⟩
  have e := h θ ht
  exact ⟨⟨e.sweep.left.inter e.sweep.right,fun _ _ => inter_subset_left.trans subset_union_left,
    fun _ _ => Subset.rfl,fun _ _ => edge_inter ..⟩,e.joint.both⟩

theorem All.union (h : All C β w l g X Y) : leaf C β w l g X Y (fun z => X z ∪ Y z) := by
  refine ⟨h,fun θ ht => ?_⟩
  have e := h θ ht
  exact ⟨⟨e.sweep.left.union e.sweep.right,fun _ _ => Subset.rfl,
    fun _ _ => inter_subset_left.trans subset_union_left,fun _ _ => edge_union ..⟩,
    e.joint.either⟩

theorem leaf.aligned (h : leaf C β w l g X Y S) (hn : notes t w g S) :
    Seen t (last w g S) := by
  rintro ⟨θ,r⟩ hz
  have e := h.1 θ hz.1
  have hh := (h.2 θ hz.1).1
  have hv := (((hh.fits w (g θ)).trim e (.inl rfl)).trim e (.inr rfl))
  exact hn.2.2.1 _ hz (hv.circles e _ hz.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Clip
end
