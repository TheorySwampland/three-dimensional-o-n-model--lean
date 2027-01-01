module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Unit

/-! Use the concrete native word table on its original positions and keep the initial activation and exterior counters separate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical Topology

namespace Activation.Record

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Acceleration.Start (Channel damp damp_bound width_lower width_upper width_zero price_damp)
open Slot (price price_pos)

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ a b c : Wide} {B : ℝ} {X : Finset Site} {n k m j l : ℕ}
    (D : Record F W η θ B X)

open Route.Trace (State Kernels record tracked measurable_tracked)
open Shield.Zoom (Columns)
open Acceleration.Support (unit point)
open Scaling.Selection.Letter.Period.Magnetic.Placement (empty price_empty)
open Translation (Tilt)
variable {A Z : Type} {u r C K : ℝ} (b₀ : Columns A F u r θ) (I : Type) (z : Z)

variable [Fintype I] [DecidableEq I] [Fintype Z]
    [MeasurableSpace A] [Fintype A]
    (Z₀ : Tilt A) (P : Kernels I Z F u r Z₀.zone η θ B C K)

theorem source_presented {U : Finset Site} (hu : U ⊆ Z₀.zone) :
    Presented Z₀ (b₀.source I z Z₀.zone) (record P) tracked U (∑ a, ‖b₀.column a‖)
      (Label.start z,∅,unit F u r Z₀.zone) where
  cost _ h := b₀.total I z (h.trans hu)
  support _ h := b₀.support I z (h.trans hu)
  grade _ h p := b₀.graded I z (h.trans hu) p _
  empty := source_zero b₀ I z _

theorem source_narrow {U : Finset Site} (hu : U ⊆ Z₀.zone)
    (ha : η.val < a.val) (hb : a.val < θ.val) :
    Presented Z₀ (b₀.source I z Z₀.zone) ((record P).tighten ha hb) tracked U
      (∑ a, ‖b₀.column a‖) (Label.start z,∅,unit F u r Z₀.zone) where
  cost _ h := b₀.total I z (h.trans hu)
  support _ h := b₀.support I z (h.trans hu)
  grade _ h p := b₀.graded I z (h.trans hu) p _
  empty := source_zero b₀ I z _

end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
