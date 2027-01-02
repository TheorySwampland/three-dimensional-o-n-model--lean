module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Occupancy.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Credit

/-! Both the compensated first activation and the ordinary volume contribution retain the exact carrier of the visited set. -/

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

variable (hb : Bulk.Size F u r b) (hs : 0 < s)
    (hw : η.val < θ.val) (hK : 1 ≤ K)

theorem marked (E : ↥V → Band.Input F T u r b η θ K s t) (S : Finset ↥V) (i : ↥V) :
    Step S (insert i S) (Band.issue (X := X) (Cell.choose r V) E hb hs hw hK S i) := by
  intro a j w hw' f hf
  rw [Bare.visit,N.eval_reindex]
  exact volume hb ((Cell.choose r V).measurable S (some i)) (touched r S i)
    (Band.law_coeff (E i).expansion hs (E i).law j) a w hw' f hf

theorem ordinary {z : ℝ → Kernel} (e : Bulk.Expansion z K s t)
    (h : ∀ x, Bulk.Law F T u r b η (z x)) (S : Finset ↥V) :
    Step S S (Bulk.bare hb ((Cell.choose r V).measurable S none) e hs h hw hK X) := by
  intro a j w hw' f hf
  rw [Bare.visit,N.eval_reindex]
  have hh := Bulk.law_coeff e hs h j
  have hh' : Band.Law F T u r b η θ (e.z j) := by
    refine ⟨hh.normal,?_⟩
    intro w Y y hw hy a a' ha ha' _
    exact hh.agree hw hy ha ha'
  exact volume hb ((Cell.choose r V).measurable S none) (untouched r S) hh' a w hw' f hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Occupancy
end
