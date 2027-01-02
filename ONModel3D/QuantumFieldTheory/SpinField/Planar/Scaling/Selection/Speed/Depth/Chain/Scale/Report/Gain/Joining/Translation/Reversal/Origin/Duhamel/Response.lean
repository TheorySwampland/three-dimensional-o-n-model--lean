module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Duhamel.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Allowance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Response.Actual

/-! On the actual address operator, the forcing coefficients are those of the full seam response minus the derivative of the measured field. The observed set is forgotten only inside the terminal reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel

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

open Precision.Seed (Bare Mark)
open Joining.Translation.Reversal.Origin (reserved)
open Residue (Expands)
variable (C₁ L₁ : ℝ)
local notation "D₀" => reserved (E₀) C₁ L₁
local notation "Y₀" => markedChart hf hu g y r X η
local notation "R₀" => residual (marked (D₀)) (slice hf hu g y r X η)
set_option maxHeartbeats 1500000

theorem address_answers (ha : η.val ≤ a.val) (w : Mark G u r X) :
    Arc.Answers (fun j => (marked (D₀)).run a j w) (Y₀ a)
      (Slot.price G a.val w.2.val) (Transfer.amount c w.2.val) 0
      (fun s => Seam.Full.response e S v b E s a w.2 (fun _ => V₀ s)) := by
  filter_upwards [Exterior.Response.answers A h hs hb hw δ hE hf hu ha w.2] with t ht
  refine ht.congr_fun fun i => ?_
  rw [markedChart,plain_visit]
  rfl

theorem address_series (ha : η.val < a.val) (ha' : a.val ≤ θ.val) (w : Mark G u r X) :
    Expands (fun s => Transfer.amount c w.2.val *
      (Seam.Full.response e S v b E s a w.2 (fun _ => V₀ s) -
        deriv (fun t => V₀ t w.2.val) s))
      (fun m => Slot.price G a.val w.2.val * R₀ a m w) := by
  have hn := Route.Trace.Component.Address.E_natural A h hs hb hw δ hE X
  refine residual_price (D₀) hf hu g y
    (Joining.Translation.Reversal.Origin.reserved_natural _ _ _ hn) (RealArc.sample_analytic e)
    ha ha' w ?_ (address_answers A h hs hb hw δ hE hf hu C₁ L₁ ha.le w)
  filter_upwards [marked_scalar (r := r) (X := X) hf hu e ha.le] with t ht
  exact (congrArg (Slot.price G a.val w.2.val * ·)
    (N.pre_apply Prod.snd measurable_snd (onChart hf hu r X η a g y t) w)).trans (ht w.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel
end
