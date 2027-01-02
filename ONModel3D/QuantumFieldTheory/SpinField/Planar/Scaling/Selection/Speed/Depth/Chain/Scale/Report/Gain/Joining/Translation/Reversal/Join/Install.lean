module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Join.Permute
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Join.Collect

/-! For a tuple of point masses, absorbing the passive letters into the test is the exact dual of installing them on a disjoint diagram. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice

open Finset Network Network.Flow MeasureTheory
open Mark.Tree (nodes nodes_join)
open Acceleration.Support (Fiber Carrier Space point)
open Acceleration.Start.Local (region site)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v r : ℝ} {X V Y : Finset Site}
    {a χ : Wide} {l : List ↥V} {i j : ↥V}
    (p : ∀ i : ↥V, Fiber F v r {i.val})
    (hr : 0 < r) (hu : r/2 ≤ u) (hg : u+v < r)
    (hV : V ⊆ X) {x : Fiber F u r X} (hd : Disjoint Y (named l))
    (hy : Y ⊆ X) (hw : Carrier F u r Y x.val)

local notation "Obs" => Table.Map (Fiber F u r X)
set_option maxHeartbeats 900000

include hr hu hg hV hd hy hw in
theorem paid_install (ha : a.val ≤ χ.val) (hn : l.Nodup) (f : Obs) :
    Slot.price F a.val x.val * collect a χ (fun i => point χ (p i)) l f x =
      Slot.price F a.val (install p x l).val * f (install p x l) := by
  induction l generalizing f with
  | nil => rfl
  | cons i t ih =>
    obtain ⟨_,hn'⟩ := List.nodup_cons.mp hn
    have ht := tail_disjoint hd
    have hx := install_carrier p hr hu hg hV ht hy hw hn'
    rw [collect_cons,load_point,ih ht hn']
    exact point_at p hr hu hg hV (union_site hV hy t) hx ha (absent hd hn) f

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice
end
