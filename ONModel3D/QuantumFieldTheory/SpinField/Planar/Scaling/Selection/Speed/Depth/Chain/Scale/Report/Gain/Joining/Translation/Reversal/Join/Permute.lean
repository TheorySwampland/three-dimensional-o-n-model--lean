module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Join.Probe

/-! The full point probe preserves the actual restored node symmetry, including the case of an incompatible ordered join. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice

open Finset Network Network.Flow MeasureTheory
open Mark.Tree (nodes nodes_join mem_nodes)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Space Fiber Carrier unit)
open Acceleration.Start.Local (clip)
open scoped Classical
variable {κ : Type} {F : Frame κ} {u v r : ℝ} {X V Y W : Finset Site}
    {a χ : Wide} {l : List ↥V} {i j : ↥V}
    (p : ∀ i : ↥V, Fiber F v r {i.val})
variable (hr : 0 < r) (hu : r/2 ≤ u) (hg : u+v < r)
    (hV : V ⊆ X) {x : Fiber F u r X} (hd : Disjoint Y (named l))
    (hy : Y ⊆ X) (hw : Carrier F u r Y x.val)
open Slot (price price_pos)
open Acceleration.Start (damp)
open Acceleration.Start.Local (region)
open Acceleration.Support (point joined)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
variable (ha : a.val ≤ χ.val) {f : Table.Map (Fiber F u r X)}
    (hf : Symmetric a (fixed f)) {k : Site}
local notation "Obs" => Table.Map (Fiber F u r X)
set_option maxHeartbeats 550000

include hf in
theorem point_symmetric (ha : a.val ≤ χ.val) (hv : v ≤ u) (hk : k ∈ X)
    (z : Fiber F v r {k}) : Symmetric a (fixed (testPoint a χ z f)) := by
  intro t x y hx hy he
  have hz := z.property.enlarge hv (singleton_subset_iff.mpr hk)
  rw [Component.paid,Component.paid,dite_eq_left hx,dite_eq_left hy,
    fixed_apply,fixed_apply]
  rw [point_cost ha hv hk z ⟨x,hx⟩ f,point_cost ha hv hk z ⟨y,hy⟩ f]
  change Cell.attach F z.val _ x = Cell.attach F z.val _ y
  by_cases hu : FreePair F.protect F.ratio.val x z.val
  · have hu' := (free_same he z.val).mp hu
    rw [Cell.attach,Cell.attach,ite_eq_left hu,ite_eq_left hu']
    exact hf k _ _ (joined hx hz hu) (joined hy hz hu')
      (by rw [nodes_join,nodes_join,he])
  rw [Cell.attach,Cell.attach,ite_eq_right hu,ite_eq_right (mt (free_same he z.val).mpr hu)]

include hr hu hg hV hy hw ha in
theorem point_at (hi : i.val ∉ Y) (f : Obs) :
    Slot.price F a.val x.val * testPoint a χ (p i) f x =
      Slot.price F a.val (addPoint p i x).val * f (addPoint p i x) := by
  have hm := Cell.partition hr hu hg hi hy (hV i.property)
  have h := (add_small p hr hu hg hw hi).enlarge le_rfl
    (insert_subset (hV i.property) hy)
  rw [point_cost ha hm.right (hV i.property),Cell.attach,ite_eq_left (hm.free ⟨_,hw⟩ (p i)),
    Component.paid,dite_eq_left h,fixed_apply,addPoint,clip,dite_eq_left h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice
end
