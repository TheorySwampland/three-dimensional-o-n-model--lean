module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Undo
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Regroup

/-! Sufficient separation for reversing all marked ordinary slots
before the first attachment, with one wide child left in place. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad

open Network Network.Flow Finset Function
open Letter.Period.Magnetic.Report (tile)
open scoped Classical

variable {κ : Type} {F : Frame κ} {m M N n : ℕ} {u v : ℝ}

def Narrow (Y : Fan F m M N n u) :=
  ∀ i, Y.depth i ≠ 0 → ∀ j, i ≠ j → (tile F m (Y.depth i)).val ≤ u*‖Y.x i-Y.x j‖

namespace Width

variable (w : Width F u v) (Y : Fan F m M N n u) (hm : 1 ≤ M)

def stage (hm : 1 ≤ M) :=
  w.first Y (Y.span_future (Nat.zero_le M)) (Y.not_future 0) hm
    (Nat.succ_le_of_lt ((Nat.zero_le M).trans_lt Y.b.terminal))

local notation "I" => Fin (Finset.card (insert Y.k (Y.future 0)))
local notation "e" => Y.index (Y.future 0)

theorem stage_center (i : I) : (w.stage Y hm).center i = Y.x (e i) :=
  Y.center_final _

theorem stage_scale (i : I) :
    ((w.stage Y hm).scale i).val = (tile F m (Y.level 1 (e i))).val :=
  Y.ratio_final _ _

theorem stage_room (i : I) :
    (w.stage Y hm).room i = if e i = Y.k then v else u := rfl

theorem stage_positive (i : I) : 0 ≤ (w.stage Y hm).room i := by
  rw [stage_room]
  split
  · exact w.pos.le
  exact Y.pos.le

theorem opened (hi : Interior Y) (hn : Narrow Y) (i : I) (hd : Y.remove 0 i ≠ 0) :
    Layout.Open (w.stage Y hm) i := by
  have he : e i ≠ Y.k := fun h => hd (ite_eq_left h)
  have hh : Y.depth (e i) ≠ 0 := by rwa [Fan.remove,ite_eq_right he] at hd
  refine ⟨ite_eq_right he,?_,?_⟩
  · rw [stage_center,stage_scale,Fan.level,ite_eq_right he]
    exact hi _ hh
  intro j hij
  have hx := (Y.index_injective _).ne hij
  rw [stage_center,stage_center,stage_scale,stage_scale,stage_room,Fan.level,ite_eq_right he]
  have hb : (tile F m (Y.level 1 (e j))).val*(if e j = Y.k then v else u) ≤
      (1-u)*‖Y.x (e i)-Y.x (e j)‖ := by
    unfold Fan.level
    split
    next hj =>
      rw [hj]
      have ha := (Y.b.mono (Nat.zero_le _)).trans (Y.separation _ _ he)
      have hs : (tile F m 1).val = (tile F m 0).val * F.ratio.val := by
        change F.ratio.val^1 / _ = F.ratio.val^0 / _ * _
        rw [pow_zero,pow_one,div_mul_eq_mul_div,one_mul]
      rw [hs,mul_assoc,mul_comm (1-u)]
      exact mul_le_mul ha (by linarith only [w.edge]) (mul_pos F.ratio.property w.pos).le (norm_nonneg _)
    rw [norm_sub_rev,mul_comm (1-u)]
    exact mul_le_mul (Y.separation _ _ hx.symm) (by linarith only [Y.small])
      Y.pos.le (norm_nonneg _)
  exact (add_le_add (hn _ hh _ hx) hb).trans_eq (by ring)

end Width
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad
end
