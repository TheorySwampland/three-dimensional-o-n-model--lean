module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Shrink.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Address.Program

/-! After projection onto the physical graph, the address and bare versions make the same insertion. Use the natural address kernel in the discrepancy table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial


open Network Network.Flow Network.Flow.Room MeasureTheory
open Acceleration.Start.Transfer
open Acceleration.Start.Transfer.RealArc (Stage Rates)
open Acceleration.Start
open Finset
open scoped NNReal Classical

variable {κ : Type} {F G : Frame κ} {T : Tuning κ} {a₀ θ : Wide}
    {r u K c : ℝ} {o : F.Tables} {g : G.Tables}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    {e : Acceleration.Start.Local.Repricing F G c a₀ o g x y}
    {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {d : ℕ} {W : Values} {s : F.Solvable ι T d o W}
    {hK : 0 ≤ K} {hc : 1 ≤ c} {v : ℝ → Fin d → ℝ}
    {b t : ℝ} {M : Rates} {m₁ : ℝ}

variable (A : Seam.Full e s hK hc v u r M m₁ t)
    (h : Ample G T K) (hs : Acceleration.Start.Contact.Setup G T u) (hb : Bulk.Size G u r b)
    (hw : a₀.val < θ.val)

variable {X V Y : Finset Site} {D : Set (Flow.Family × Network.Volume.Space)}
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Carrier)

open Shield.Frontier.Letter.Activation.Route.Trace.Component
open Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice (jointResponse joint_value)

variable {a χ : Wide} {u₀ : ℝ} (ha : a₀.val ≤ a.val) (ha' : a.val ≤ θ.val)
    (hχ : a.val < χ.val) (δ : ℝ) (hd : MeasurableSet D)

set_option maxHeartbeats 1200000

theorem joint_address (w : Fiber G u r X) (f : Table.Map (Fiber G u r X))
    (hcarr : ∀ z : Frozen G u₀ r V, Carrier G u r X (join w.val z)) :
    jointResponse (A.bare h hs hb hw hd X) ha ha' w f V u₀ χ hχ 0 =
      jointResponse (Address.E A h hs hb hw δ hd X) ha ha' w f V u₀ χ hχ 0 := by
  refine Table.ext fun z => mul_left_cancel₀ (frozenPrice_pos χ z).ne' ?_
  rw [joint_value _ ha ha' hχ w f 0 z (hcarr z),joint_value _ ha ha' hχ w f 0 z (hcarr z),
    Address.E_forget]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial
end
