module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Edge.Raw

/-! For the actual address program the centered response is exactly the restricted insertion minus the derivative of the true physical chart, at the original scalar price. -/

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

theorem physical_entry (ha : η.val < a.val) (ha' : a.val < θ.val)
    (w : Fiber G u r X) :
    Slot.price G a.val w.val * discrepancyTable hf hu g y (E₀) a w =
      Transfer.amount c w.val * (Seam.Full.response e S v b E 0 a w (fun _ => V₀ 0) -
        deriv (fun t => V₀ t w.val) 0) := by
  rw [response_value _ _ _ _ _
    (Route.Trace.Component.Address.E_natural A h hs hb hw δ hE X) e.right e.second ha ha',
    Route.Trace.Component.Address.E_forget,
    mul_sub,marked_scalar_derivative hf hu e hc ha.le,mul_sub]
  have hP := (marked_scalar (r := r) (X := X) hf hu e ha.le).self_of_nhds
  let P := N.pre (Prod.snd : Site × Fiber G u r X → Fiber G u r X) measurable_snd
    (onChart hf hu r X η a g y 0)
  have he (q : Site × Fiber G u r X) :
      Slot.price G a.val q.2.val * P q = Transfer.amount c q.2.val * V₀ 0 q.2.val := by
    unfold P
    rw [N.pre_apply]
    exact hP q.2
  have hr := ((A.forward h hs hb hw hE).self_of_nhds ha.le w P (fun _ => V₀ 0) he).tsum_eq
  rw [tsum_eq_single 0,pow_zero,one_mul,add_zero] at hr
  · exact congrArg (· - _) hr
  intro i hi
  rw [zero_pow hi,zero_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
