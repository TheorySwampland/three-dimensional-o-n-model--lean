module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Release.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Trace.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Place.Step

/-! The enlarged colour slots stay open after we keep only the
unmerged sites and change the scale at the distinguished one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Fan

open Network Network.Flow Finset
open Letter.Period.Magnetic
open Initial.Place (Open)
open Report (tile)

variable {κ : Type} {F : Frame κ} {u : ℝ} {m M N n a : ℕ}
    (Y : Fan F m M N n u)

def stage (ha : a ≤ M) := Y.layout (Y.span_future ha) (Y.not_future _) ha

def remove (a : ℕ) (i : Fin (insert Y.k (Y.future a)).card) :=
  if Y.index (Y.future a) i = Y.k then 0 else Y.depth (Y.index (Y.future a) i)

theorem stage_center (ha : a ≤ M) (i : Fin (insert Y.k (Y.future a)).card) :
    (Y.stage ha).center i = Y.x (Y.index (Y.future a) i) :=
  Y.center_final _

theorem stage_scale (ha : a ≤ M) (i : Fin (insert Y.k (Y.future a)).card) :
    ((Y.stage ha).scale i).val = (tile F m (Y.level a (Y.index (Y.future a) i))).val :=
  Y.ratio_final _ _

theorem from_root (_ha : a ≤ M) {i : Fin n} (hi : i ∈ Y.future a) :
    (tile F m a).val ≤ ‖Y.x i - Y.x Y.k‖ := by
  obtain ⟨hne,_,hb⟩ := (Y.mem_future a i).mp hi
  exact Y.b.outer hb ((Y.b.mono (Nat.zero_le _)).trans (Y.separation i Y.k hne))

def Clear :=
  ∀ i, Y.depth i ≠ 0 → ‖Y.x i‖ + (tile F m (Y.depth i)).val ≤ u ∧
    ∀ j, i ≠ j → (tile F m (Y.depth i)).val ≤ (1-u)*‖Y.x i - Y.x j‖

theorem stage_open (hc : Y.Clear) (ha : a ≤ M) (i : Fin (insert Y.k (Y.future a)).card)
    (h : Y.remove a i ≠ 0) : Open (Y.stage ha) i := by
  let s := Y.future a
  have hi : Y.index s i ≠ Y.k := fun he => h (ite_eq_left he)
  have hd : Y.depth (Y.index s i) ≠ 0 := by rwa [remove,ite_eq_right hi] at h
  obtain ⟨hh,hr⟩ := hc _ hd
  constructor
  · rw [Y.stage_center,Y.stage_scale,level,ite_eq_right hi]
    exact hh
  intro j hj
  have hn := (Y.index_injective s).ne hj
  have hb : (tile F m (Y.level a (Y.index s j))).val ≤ ‖Y.x (Y.index s i) - Y.x (Y.index s j)‖ := by
    unfold level
    split
    next he =>
      rw [he]
      exact Y.from_root ha ((mem_insert.mp (Y.index_mem s i)).resolve_left hi)
    rw [norm_sub_rev]
    exact Y.separation _ _ hn.symm
  rw [Y.stage_center,Y.stage_center,Y.stage_scale,Y.stage_scale,level,ite_eq_right hi]
  refine (add_le_add (hr _ hn) (mul_le_mul_of_nonneg_right hb Y.pos.le)).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Fan
end
