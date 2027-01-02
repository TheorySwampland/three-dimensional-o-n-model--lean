module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Activation.Decision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial.Unseen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Quiet.Located
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Tracked

/-! On every reachable record the pins seen so far are exactly the named sites of the recorded region. All legs are supported by that same region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Occupancy

open Finset Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Precision.Seed (Bare Mark valid)
open Acceleration.Support (Carrier Fiber)
open Acceleration.Start.Local (site region)
open Acceleration.Start.Transfer
open Translation.Reversal.Monomial (unassigned)
open scoped Classical NNReal

variable {κ Z : Type} {F : Frame κ} {T : Tuning κ}
    {V Y X : Finset Site} {S R : Finset ↥V} {i : ↥V}
    {B C K u r b t : ℝ} {η θ a : Wide} {s : ℝ≥0}
    {D : Bare F u r X η θ B} {D' : Bare F u r X η θ C}

set_option maxHeartbeats 900000

def Fits (S : Finset ↥V) (x : Mark F u r X) :=
  x.2 ∈ valid x.1 ∧ ∀ i : ↥V, i.val ∈ x.1 ↔ i ∈ S

def Sound (x : State ↥V Z F u r X) := Fits x.1.seen x.2

theorem Sound.subset {x : State ↥V Z F u r X} (h : Sound x) :
    sites x ⊆ X := h.1.1

theorem Sound.tracked_eq {x : State ↥V Z F u r X} (h : Sound x) :
    tracked x = sites x := inter_eq_left.mpr h.subset

theorem Sound.result {x : State ↥V Z F u r X} (h : Sound x) (hx : tracked x = Y) :
    Carrier F u r Y x.2.2.val ∧ Disjoint Y (unassigned V x.1.seen) := by
  rw [h.tracked_eq] at hx
  subst Y
  refine ⟨h.1.2,disjoint_left.mpr ?_⟩
  intro z hz h₀
  obtain ⟨hv,hn⟩ := mem_sdiff.mp h₀
  exact hn (mem_image.mpr ⟨⟨z,hv⟩,(h.2 ⟨z,hv⟩).mp hz,rfl⟩)

def Step (S R : Finset ↥V) (D : Bare F u r X η θ B) : Prop :=
  ∀ a j (w : Mark F u r X), Fits S w → ∀ f : Table.Map (Mark F u r X), (∀ y, Fits R y → f y = (0:ℝ)) → N.eval _ (D.visit a j w) f = 0

theorem Step.add (h : Step S R D) (h' : Step S R D') : Step S R (D.add D') := by
  intro a j w hw f hf
  have he : (D.add D').visit a j w = D.visit a j w + D'.visit a j w := map_add _ _ _
  rw [he,map_add,_root_.add_apply,h a j w hw f hf,h' a j w hw f hf,add_zero]

theorem quiet (h : ∀ {Y : Finset Site} (hy : Y ⊆ X), Retains hy hy D D) :
    Step S S D.quiet := by
  intro a j w hw f hf
  rw [Bare.quiet_visit,N.eval_reindex]
  let x : Fiber F u r w.1 := ⟨w.2.val,hw.1.2⟩
  refine (h hw.1.1 a j x _ 0 ?_).trans (map_zero _)
  intro i k y
  rw [N.pre_apply]
  exact hf _ ⟨⟨hw.1.1,y.property⟩,hw.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Occupancy
end
