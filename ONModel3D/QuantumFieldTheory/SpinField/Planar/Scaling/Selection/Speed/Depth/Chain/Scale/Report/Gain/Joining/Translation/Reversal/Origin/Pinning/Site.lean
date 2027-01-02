module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Pinning.Display

/-! Factor a single position out of an arbitrary local block, keeping the adjacent slots at half spacing until the full block is assembled. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Pinning

open Finset Network Network.Flow Acceleration
open Scaling.Selection.Letter.Period.Magnetic
open Initial (Tested)
open Support (Space Fiber point)
open Precision.Circuit
open Precision.Circuit.Board (RoomFor)
open Direct.Stack (Same Symmetric)
open Mark.Tree (nodes nodes_join)
open Mask (sectionMap blank)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {θ : Wide} {r u v w : ℝ}
    {L X Y Z V : Finset Site} {i : Site}
    {R : Table.Map (Fiber F w r V)} (hR : Symmetric θ R)
    (hr : 0 < r) (hw : r/2 ≤ w) (hp : 1 ≤ F.protect) (hs : r/2 < 1/2)
    {p : Site → Space F (r/2) r {0}}

set_option maxHeartbeats 1300000
set_option maxRecDepth 4096


variable (hi : i ∈ X) (h : RoomFor r w w w X Y V) (hd : Disjoint X Y)
    (hb : ∀ j ∈ V \ (X ∪ Y), p j = blank F θ r)

local notation "i₀" => singleton_subset_iff.mpr hi
local notation "r₀" => room hr hw i₀

include hR hd hb in
theorem slot {b : Space F (r/2) r (X \ {i})} {ν : Space F w r Y}
    (hB : Arranged θ p b) (hν : Arranged θ p ν) (z : Space F (r/2) r {0}) :
    N.eval _ (h.glue θ ((r₀).glue θ (Start.move F (r/2) r i z) b) ν) R =
      sectionMap hr hw hp hs θ R (fun j => Function.update p i z j.val) := by
  have he (j : Site) (hj : j ≠ i) : p j = Function.update p i z j := (Function.update_of_ne hj ..).symm
  have hm := Arranged.single θ (Function.update p i z) i
  rw [Function.update_self] at hm
  have hx := hB.congr (fun j hj => he j (mt mem_singleton.mpr (mem_sdiff.mp hj).2))
  have hy := hν.congr (fun j hj => he j (fun h => disjoint_left.mp hd hi (h ▸ hj)))
  have ha : Disjoint ({i} : Finset Site) (X \ {i}) :=
    disjoint_left.mpr fun _ hm hu => (mem_sdiff.mp hu).2 hm
  refine localized hR hr hw hp hs
    (hm.glue hx ha (union_sdiff_of_subset i₀) r₀) hy h hd ?_
  intro j hj
  have hj' : j ≠ i := fun e => (mem_sdiff.mp hj).2 (mem_union_left _ (e.symm ▸ hi))
  rw [Function.update_of_ne hj']
  exact hb j hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Pinning
end
