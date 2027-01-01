module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.SinglePair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu.Narrow

/-! Discard invalid families when restricting a test to a smaller collar. This operation intertwines the signed comparison even on inputs with invalid families. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn


open Network Network.Flow
open Slot (Local Mass)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 site)
open Acceleration
open Calibration.Symmetry
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r : ℝ} {X Y : Finset Site}
    {η : Wide} {g : Group3}

open Slot (ValidLocal Room)
open Acceleration.Menu (restrictLabel measurable_restrict clip clip_point Size Fits retained)
variable {v γ : ℝ}

def cut (v : ℝ) (x : Local F u) : Local F v :=
  Support.slot (restrictLabel v 0 x)

theorem measurable_cut (v : ℝ) : Measurable (cut (F := F) (u := u) v) :=
  (Support.measurable_slot (r := 0)).comp (measurable_restrict v 0)

def keep (v : ℝ) (x : Local F u) : ℝ := if ValidLocal F v x.val then 1 else 0

theorem measurable_keep (v : ℝ) : Measurable (keep (F := F) (u := u) v) := by
  have hm : MeasurableSet {x : Local F u | ValidLocal F v x.val} :=
    measurable_subtypeVal (Slot.measurableSet_validLocal _ _)
  exact measurable_const.ite hm measurable_const

theorem keep_bound (v : ℝ) (x : Local F u) : |keep v x| ≤ 1 := by
  unfold keep
  split <;> simp

def crop (v : ℝ) : Mass F u →L[ℝ] Mass F v :=
  N.push (cut v) (keep v) (measurable_cut v) (measurable_keep v) zero_le_one (keep_bound v)

theorem crop_tested {L : Mass F v →L[ℝ] ℝ} (hL : Tested L) :
    Tested (L.comp (crop (u := u) v)) := by
  obtain ⟨T,hT⟩ := hL
  exact ⟨N.pull (cut v) (keep v) (measurable_cut v) (measurable_keep v) zero_le_one
    (keep_bound v) T,fun _ => hT _⟩

theorem crop_point (x : Local F u) (hv : ValidLocal F v x.val) :
    crop v (Slot.point η x) = Slot.point η (⟨_,hv⟩ : Local F v) := by
  rw [crop,Slot.point,map_smul,N.push_dirac,keep,ite_eq_left hv,one_smul]
  have he : cut v x = (⟨_,hv⟩ : Local F v) := Subtype.ext (ite_eq_left hv)
  rw [he]
  rfl

theorem crop_zero (x : Local F u) (hv : ¬ ValidLocal F v x.val) :
    crop v (Slot.point η x) = 0 := by
  rw [crop,Slot.point,map_smul,N.push_dirac,keep,ite_eq_right hv,zero_smul,smul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn
end
