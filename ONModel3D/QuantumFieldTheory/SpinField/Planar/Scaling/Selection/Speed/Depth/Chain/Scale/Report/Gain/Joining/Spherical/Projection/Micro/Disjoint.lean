module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro.Narrow
import Mathlib.Tactic.Linarith

/-! Plain families have no nesting. A smaller relative unit preserves their separation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro


open Critical (Spacing)
open QFTInfra.Foundation (Point radius)
open Network Network.Flow
open Network.Flow.Slot (Local)

variable {κ : Type} {F : Frame κ} {u s : ℝ} {a : Spacing}

theorem no_hole (A : ℝ) {i : Item} (hi : i.marks = 0) : i.hole A = 0 := by
  cases i
  · rfl
  · exact (Nat.succ_ne_zero _ hi).elim

theorem legal {w : Family} (hp : 0 ≤ F.protect) (ha : a.val ≤ s)
    (hw : Plain w) (hl : Legal F.protect F.ratio.val w.2) :
    Legal F.protect F.ratio.val (shrink s a w).2 := by
  have hs := a.property.trans_le ha
  have hn (i j : Fin w.1) : ¬ Within F.protect F.ratio.val (w.2 i) (w.2 j) := by
    rw [Within,no_hole _ (hw j)]
    exact not_lt.mpr (add_nonneg (Mobius.radius_nonneg _)
      (mul_nonneg hp (Item.last_pos F.ratio_ge _).le))
  intro i j hij
  have h := (hl hij).resolve_right (not_or.mpr ⟨hn i j,hn j i⟩)
  left
  change Apart F.protect F.ratio.val (narrow s a (w.2 i)) (narrow s a (w.2 j))
  unfold Apart at *
  rw [narrow_center,narrow_center,← smul_sub,Stress.Geometry.radius_smul hs.le,
    narrow_last,narrow_last]
  have he (x : Item) : F.protect * (a.val*x.first) ≤ s*(F.protect*x.last F.ratio.val) := by
    rw [mul_left_comm s]
    exact mul_le_mul_of_nonneg_left (mul_le_mul ha (Item.first_le F.ratio_ge _)
      x.first_pos.le hs.le) hp
  exact (add_le_add (he _) (he _)).trans_lt (by rw [← mul_add]; exact mul_lt_mul_of_pos_left h hs)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro
end
