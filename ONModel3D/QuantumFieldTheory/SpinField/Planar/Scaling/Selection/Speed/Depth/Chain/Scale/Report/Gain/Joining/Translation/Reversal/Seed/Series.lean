module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Restore
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Decoupled.Unmarked

/-! Restore every power at once by evaluating the same forward signal and the same physical jets. -/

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

variable (x : ℕ → N W) (sites : W → Finset Site)
    (hs : Measurable sites) (T : Reading W) (t : ℝ)

abbrev Restored (z : ℂ) : Prop :=
  Expansion (W := fun _ => W) (fun _ => T) η (D.activation x sites hs)
    X D.operation (D.evaluate T) (D.physical x t) t z

theorem restore_all (hv : ∀ w, sites w ⊆ X) (hd : D.closed)
    (h : D.Scaled T) (hp : D.Velocity T)
    (hsum : ∀ Y ∈ X.powerset, HasSum (fun n => (collected T η (D.activation x sites hs Y) t n : ℂ))
      ((t:ℂ)^Y.card * D.readPanel x sites hs T t Y))
    {z : ℂ} (hz : HasSum (fun n => (D.evaluate T n 0 0
      (D.physical x t n n 0 0) : ℂ)) z) :
    D.Restored x sites hs T t z :=
  ⟨D.paired h hp,fun n l _ => D.physical_follows x t n l,hsum,
    fun n m hm => D.weighted x t sites hs hv hd h hm (n-m),hz⟩

end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
