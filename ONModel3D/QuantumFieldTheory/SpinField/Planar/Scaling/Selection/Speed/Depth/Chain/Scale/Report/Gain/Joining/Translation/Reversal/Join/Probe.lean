module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Join.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Payment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Splice.Test

/-! A point probe pays the old graph and the passive word once. The same identity also determines it on a pair which cannot be joined. -/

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

def testPoint (a χ : Wide) (z : Fiber F v r {k}) (f : Obs) :=
  Band.probe a χ (fixed f) z

theorem point_cost (ha : a.val ≤ χ.val) (hv : v ≤ u) (hk : k ∈ X)
    (z : Fiber F v r {k}) (w : Fiber F u r X) (f : Obs) :
    Slot.price F a.val w.val * testPoint a χ z f w =
      Cell.attach F z.val (Component.paid a (fixed f) k) w.val := by
  have h := Band.probe_read (net_pay (c := 1) le_rfl a (fixed f)) ha hv hk z w
  have he : net 1 a (fixed f) k = Component.paid a (fixed f) k := by
    funext w
    rw [net,Acceleration.Start.Transfer.amount,one_pow,div_one]
  rw [he] at h
  simpa only [testPoint,Acceleration.Start.Transfer.amount,one_pow,one_mul] using h

theorem free_same {y z : Flow.Family} (he : nodes y = nodes z) (w : Flow.Family) :
    FreePair F.protect F.ratio.val y w ↔ FreePair F.protect F.ratio.val z w := by
  have aux {y z : Flow.Family} (h : nodes y = nodes z) (hy : FreePair F.protect F.ratio.val y w) :
      FreePair F.protect F.ratio.val z w := by
    intro i j
    obtain ⟨k,hk⟩ := mem_nodes.mp (show z.2 i ∈ nodes y by
      rw [h]; exact mem_nodes.mpr ⟨i,rfl⟩)
    rw [← hk]
    exact hy k j
  exact ⟨aux he,aux he.symm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice
end
