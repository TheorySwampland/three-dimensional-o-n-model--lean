module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Columns
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Route.Body

/-! Pull a forward signal onto the exact marked state. Erasing the extra register commutes with the insertion at every derivative order. -/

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

open Route.Trace (State Kernels record tracked measurable_tracked forget measurable_forget)
open Shield.Zoom (Columns)
open Acceleration.Support (unit)
open Translation (Tilt)
open Real (exp)
open UniqueCFT.Report (Law)
variable {A I Z : Type} [Fintype A] [MeasurableSpace A] [Nonempty A]
    [Fintype I] [DecidableEq I] [Fintype Z]
    {u r C K : ℝ} (Z₀ : Tilt A) (b₀ : Columns A F u r θ) (z : Z)
    (P : Kernels I Z F u r Z₀.zone η θ B C K)
    (G : Route.Body I Z F u r Z₀.zone η θ B K)
    (R : Reading (Label.State I Z F u r Z₀.zone))
    {t : ℝ} {U : Finset Site}

def signal (R : Reading (Label.State I Z F u r Z₀.zone)) :
    Reading (State I Z F u r Z₀.zone) :=
  fun a j => N.pre forget measurable_forget (R a j)

omit [Fintype A] [Nonempty A] in
theorem tracks
    (h : ∀ a i w f, N.eval _ ((record P).run a i w) (N.pre forget measurable_forget f) =
      N.eval _ (G.record.run a i (forget w)) f) :
    (record P).Forgets G.record forget :=
  ⟨measurable_forget,fun _ => rfl,fun _ => rfl,h⟩

omit [Fintype A] [Nonempty A] in
theorem narrow_tracked (ha : η.val < a.val) (hb : a.val < θ.val) (n : ℕ) :
    (((record P).tighten ha hb).operation n).Local (grade (fun w => (tracked w).card)) :=
  ((Route.Trace.domain P).tighten ha hb).operation_local n

def trialRead (ha : η.val < a.val) (hb : a.val < θ.val) (U : Finset Site) (t : ℝ) :=
  raw Z₀ (b₀.source I z Z₀.zone) ((record P).tighten ha hb) tracked measurable_tracked
    (signal Z₀ R) U t

end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
