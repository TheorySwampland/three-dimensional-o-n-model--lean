module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Common
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Union.Bare

/-! Retain the visited sites while erasing the private observer, including on states whose raw tag was larger than the chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace

open Finset Network Network.Flow MeasureTheory
open scoped Classical
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space)
open Precision.Seed (Bare Mark)
open Activation.Record (marked marked_closed)
variable {κ I Z : Type} {F : Frame κ} {u r B C K : ℝ} {X Y V : Finset Site}
    {η θ a b : Wide}
set_option maxHeartbeats 500000

def erase (w : State I Z F u r X) : Mark F u r X := (tracked w,w.2.2)

theorem measurable_erase : Measurable
    (erase (I := I) (Z := Z) (F := F) (u := u) (r := r) (X := X)) :=
  measurable_tracked.prodMk (measurable_snd.comp measurable_snd)

theorem erase_trim (l : Label I Z) (x : Mark F u r X) (hx : x.1 ⊆ X) :
    erase (trim X (l,x)) = x := by
  have hg : Acceleration.Start.Local.clip F u r X x.2.val = x.2 := by
    rw [Acceleration.Start.Local.clip,dite_eq_left x.2.property]
  simp only [erase,trim,tracked,sites,hg,inter_eq_left.mpr hx]

theorem erase_step (l : Label I Z) (w : State I Z F u r X)
    (y : Site × Fiber F u r X) :
    erase (trim X (l,Bare.track (tracked w) y)) = Bare.track (tracked w) y := by
  apply erase_trim
  rw [Bare.track]
  split
  · exact insert_subset ‹_› inter_subset_right
  exact inter_subset_right

theorem retain_self (w : State I Z F u r X) : retain X w = 1 :=
  ite_eq_left ⟨inter_subset_right,w.2.2.property⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace
end
