module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Arrival.Divide

/-! Summing only the newly read activity labels uses their sitewise norms with no fee for the independent old or ordinary words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Arrival

open Finset Acceleration Calibration Turn
open Register (Packet)
open Cluster (site)
open Translation.Packet (packets mem_packets)
open Board (available vacant touches rests)
open Roster (Words)
open Raise (Touched Record)
open scoped Classical

variable {C : Type} {H : ℝ} {U B X : Finset Site} {D : Finset (Finset Site)}
    (hB : B ⊆ U) (hd : D ∈ packets H (available H U B)) (pad : C)

local notation "D₀" => And.right (mem_packets.mp hd)
local notation "V₀" => vacant U B D
set_option maxHeartbeats 1100000
open Network Network.Flow
open Parent (Entries)
open Support (Space)
variable [Fintype C] {κ : Type} {F : Frame κ} {v r : ℝ}
    (d : Entries C F v r) (h : Packet H D)

def amount (x : Touched C h) :=
  ∏ i, ‖d (site h i) (x i)‖

omit [Fintype C] in
theorem amount_nonneg (x : Touched C h) : 0 ≤ amount d h x :=
  prod_nonneg fun _ _ => norm_nonneg _

theorem amount_sum :
    ∑ x, amount d h x = ∏ X ∈ D, Activity.size (d X) := by
  let k (i : Fin D.card) (a : Words C (site h i)) := ‖d (site h i) a‖
  have ht : ∑ x, amount d h x = ∏ i, Activity.size (d (site h i)) :=
    (Fintype.prod_sum (κ := fun i => Words C (site h i)) k).symm
  rw [ht,← prod_attach D (fun X => Activity.size (d X))]
  exact Fintype.prod_equiv h.enumerate (fun i => Activity.size (d (site h i)))
    (fun X => Activity.size (d X.val)) fun _ => rfl

include pad in
theorem word_sum (f : Words C U → ℝ) :
    ∑ x, f x =
      ∑ z : Words C B, ∑ y : Touched C D₀, ∑ a : Fin (V₀).card → C,
        f ((divide hB hd pad).symm (z,y,a)) := by
  rw [← (divide hB hd pad).symm.sum_comp]
  simp only [Raise.Record,Fintype.sum_prod_type]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Arrival
end
