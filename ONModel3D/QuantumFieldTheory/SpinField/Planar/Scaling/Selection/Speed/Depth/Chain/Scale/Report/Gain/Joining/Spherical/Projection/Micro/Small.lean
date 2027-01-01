module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro.Disjoint

/-! The rescaled family remains a legal local graph in the same frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro


open Critical (Spacing)
open QFTInfra.Foundation (Point radius)
open Network Network.Flow
open Network.Flow.Slot (Local)

variable {κ : Type} {F : Frame κ} {u s : ℝ} {a : Spacing}

def small (hp : 0 ≤ F.protect) (w : Local F u) (hs : s ≤ 1) (a : Spacing)
    (ha : a.val ≤ s) (ht : ∃ l : ℤ, a.val = F.period^l) (hw : Plain w.val) : Local F u := by
  refine ⟨shrink s a w.val,legal hp ha hw w.property.1,tuned s ht w.property.2.1,?_⟩
  intro i
  change ‖(narrow s a (w.val.2 i)).center‖ +
    F.protect * (narrow s a (w.val.2 i)).last F.ratio.val < u
  rw [narrow_center,norm_smul,Real.norm_of_nonneg (a.property.trans_le ha).le,narrow_last]
  exact lt_of_le_of_lt (add_le_add (mul_le_of_le_one_left (norm_nonneg _) hs)
    (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (Item.first_pos _).le
      (ha.trans hs)).trans (Item.first_le F.ratio_ge _)) hp)) (w.property.2.2 i)

theorem small_val (hp : 0 ≤ F.protect) (w : Local F u) (hs : s ≤ 1) (a : Spacing)
    (ha : a.val ≤ s) (ht : ∃ l : ℤ, a.val = F.period^l) (hw : Plain w.val) :
    (small hp w hs a ha ht hw).val = shrink s a w.val := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro
end
