module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Edge.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Address.Program
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Bare

/-! Restore the raw scalar and its constant mark factor at a fixed graph. The equality holds at every intermediate width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Network Network.Flow Network.Flow.Room Finset MeasureTheory Filter
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Carrier Fiber unit)
open Acceleration.Start
open Acceleration.Start.Transfer
open Acceleration.Start.Transfer.RealArc (Stage Rates)
open Network.Volume (Space)
open Joining.Translation.Reversal.Origin (onChart)
open scoped Classical Topology

variable {κ : Type} {F G : Frame κ} {T : Tuning κ}
    {η a θ : Wide} {r u c b : ℝ} {X : Finset Site}
    {E : Set (Flow.Family × Space)}
    {o : F.Tables} {g : G.Tables}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    {e : Acceleration.Start.Local.Repricing F G c η o g x y}
    {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {d : ℕ} {W : Values} {S : F.Solvable ι T d o W}
    {v : ℝ → Fin d → ℝ}

local notation "V₀" => Acceleration.Start.Contact.raw F o η x

variable {K M : ℝ} {hK : 0 ≤ K} {hc : 1 ≤ c} {C : Rates}
    (A : Seam.Full e S hK hc v u r C M 0)
    (h : Ample G T K) (hs : Acceleration.Start.Contact.Setup G T u)
    (hb : Bulk.Size G u r b) (hw : η.val < θ.val) (δ : ℝ)
    (hE : MeasurableSet E)
    (hf : 1 ≤ G.protect) (hu : u ≤ 1)

local notation "E₀" => Route.Trace.Component.Address.E A h hs hb hw δ hE X
set_option maxHeartbeats 1500000

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ] in
theorem marked_scalar (e : Acceleration.Start.Local.Repricing F G c η o g x y)
    (ha : η.val ≤ a.val) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ w : Fiber G u r X,
      Slot.price G a.val w.val * onChart hf hu r X η a g y t w =
        Transfer.amount c w.val * V₀ t w.val := by
  filter_upwards [RealArc.sample_value e] with t ht w
  rw [onChart,Arc.change_value hf hu ha]
  exact ht _ ⟨w.property.1,w.property.2.1⟩

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ] in
theorem marked_scalar_derivative (e : Acceleration.Start.Local.Repricing F G c η o g x y)
    (hc : 1 ≤ c) (ha : η.val ≤ a.val) (w : Fiber G u r X) :
    Slot.price G a.val w.val * deriv (onChart hf hu r X η a g y) 0 w =
      Transfer.amount c w.val * deriv (fun t => V₀ t w.val) 0 := by
  have hd := (onChart_analytic hf hu g y r X η a e.right e.second).differentiableAt.hasDerivAt
  have hm := ((Table.eval w).hasFDerivAt.comp_hasDerivAt _ hd).const_mul (Slot.price G a.val w.val)
  have hn : Transfer.amount c w.val ≠ 0 := pow_ne_zero _ (one_pos.trans_le hc).ne'
  have h₁ : HasDerivAt (fun t => V₀ t w.val)
      ((Transfer.amount c w.val)⁻¹ * (Slot.price G a.val w.val *
        deriv (onChart hf hu r X η a g y) 0 w)) 0 := by
    refine (hm.const_mul (Transfer.amount c w.val)⁻¹).congr_of_eventuallyEq ?_
    filter_upwards [marked_scalar (X := X) hf hu e ha] with t ht
    change V₀ t w.val = (Transfer.amount c w.val)⁻¹ *
      (Slot.price G a.val w.val * onChart hf hu r X η a g y t w)
    rw [ht w,inv_mul_cancel_left₀ hn]
  rw [h₁.deriv,mul_inv_cancel_left₀ hn]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
