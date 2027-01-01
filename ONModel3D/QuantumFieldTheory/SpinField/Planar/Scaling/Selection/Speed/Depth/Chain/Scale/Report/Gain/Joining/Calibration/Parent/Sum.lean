module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Atom

/-! Restoring the total removes all ordinary labels and leaves
the actual sum of the marked singleton input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent

open Finset Network Network.Flow Acceleration
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Packing (Grid)
open Slot (Mass)
open Cluster (child Scheme)
open Precision.Raise (Record carry attach)
open Report (vacuum)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open scoped Classical

variable {κ A : Type} [Fintype A] {F : Frame κ} {u r H δ : ℝ} {m n : ℕ}
    (g : Scheme F u r H δ m n) (l : Length F u r δ)
    (η : Wide) (z : Site) (S : Finset (Grid m)) (i : Grid m)
    (d : Entries A F (r*(1/2+δ)) r) (U : A → Mass F u)
    (pad : A) (K : Word A m → Law A)

set_option maxHeartbeats 700000 in
theorem all_labels (hu : ∑ a, U a = vacuum F u η) :
    ∑ a, old g l η z S i d U pad K a =
      assembly g l η z S i (fun _ => vacuum F u η) (∑ a, d {address z i} a) := by
  let D := fun X => ∑ a, d X a
  let h := (packet g z i).1
  have he : ∑ a, Precision.Raise.active g η h d a = D (Register.support (child z i)) := by
    rw [Precision.Raise.active_total]
    exact identity η _ g.protect (g.room.trans_lt g.small) (card_singleton _)
      (fun j => (Precision.Raise.site_child z i h j).trans (occupied z i).symm) (fun _ => rfl) (fun _ => rfl) D
  rw [old_sum,raw,Precision.Raise.raw_total,Precision.Raise.idle_total,hu,he]
  have hf := deposit_eq (occupied z i).symm D
  rw [← hf]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent
end
