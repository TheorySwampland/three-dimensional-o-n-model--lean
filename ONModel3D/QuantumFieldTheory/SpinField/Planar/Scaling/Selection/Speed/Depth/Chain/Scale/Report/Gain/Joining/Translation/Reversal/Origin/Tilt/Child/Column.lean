module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Tilt.Child.Slot

/-! A selected child patch has exactly its raw input inside the patch, the weighted sum on the untouched exterior, and a vacuum on every other site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Switch.Child

open Finset
open Translation (Tilt)
open Recovery.Letter (Word)
open Mask (pinFactor)
open Network Network.Flow Acceleration
open Support (Space)
open scoped Classical

variable {A κ : Type} [Fintype A] [MeasurableSpace A]
    {G : Frame κ} {r : ℝ} {m : ℕ} {S Y : Finset Site}
    (T : Tilt (Word A m)) (t : ℝ) (q : Word A m → Space G (r/2) r {0})
    (p : ↥S → Word A m) (χ : Wide)

def outside (i : ↥Y) :=
  ∑ w, Precision.Chart.price T t i.val w • q w

theorem bare (hd : Disjoint Y S) (i : ↥T.zone) (hi : i.val ∈ S) :
    column T t (fun _ => q) (pinFactor p) Y i = q (p ⟨i.val,hi⟩) := by
  have he := disjoint_right.mp hd hi
  rw [column,sum_eq_single_of_mem (p ⟨i.val,hi⟩) (mem_univ _)]
  · simp [pinFactor,hi,he]
  intro x _ hx
  simp [pinFactor,hi,hx]

theorem aligned (hd : Disjoint Y S) (hq : ∑ w, q w = Mask.blank G χ r) (i : ↥T.zone) :
    column T t (fun _ => q) (pinFactor p) Y i =
      if h : i.val ∈ S then q (p ⟨i.val,h⟩) else Mask.pad χ Y (outside T t q) i.val := by
  by_cases h : i.val ∈ S
  · rw [dite_eq_left h,bare T t q p hd i h]
  rw [dite_eq_right h,free T t _ p i h,Mask.pad]
  by_cases hY : i.val ∈ Y
  · rw [dite_eq_left hY,active T t _ i hY]
    rfl
  rw [dite_eq_right hY,dormant T t _ i hY,hq]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Switch.Child
end
