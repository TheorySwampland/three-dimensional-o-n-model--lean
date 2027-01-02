module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Response.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Response.Limit

/-! From the missing physical integral and its decay to norm convergence of the Duhamel defect on any fixed local support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Response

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

open Route.Trace (enlarge)
open Acceleration.Start.Local (region)
local notation "R₀" => Route.Trace.Component.Address.E A h hs hb hw δ MeasurableSet.univ

def responseError (V : Finset Site) (a : Wide) (n : ℕ) :=
  Duhamel.residual (plain (R₀ V))
    (Arc.reading (fun q => onChart hf hu r V η q g y) 0) a n

def omitted (n : ℕ) (f : Flow.Family → Space → ℝ) : Prop :=
  ∀ (V : Finset Site) (w : Fiber G u r V),
    Arc.coeff 0 (fun t => Seam.Full.response e S v b Set.univ t a w (fun _ => V₀ t)) n -
      ((n+1:ℕ):ℝ) * Arc.coeff 0 (fun t => V₀ t w.val) (n+1) =
        -(∫ z in (region r V)ᶜ, f w.val z)

variable {U : ℕ → Finset Site} (hx : ∀ n, X ⊆ U n) (hU : Tendsto U atTop atTop)
    {f : Flow.Family → Space → ℝ} {L K' : ℝ} {n : ℕ}
    (ha : η.val < a.val) (hb' : a.val ≤ θ.val)
    (hK' : 0 ≤ K') (hf' : Majorant G u r X a c L K' f)
    (he : omitted (e := e) (S := S) (v := v) (u := u) (r := r) (b := b) (a := a) n f)

local notation "q₀" => fun i => responseError A h hs hb hw δ hf hu (U i) a n

include hU ha hb' hK' hf' he

theorem truncation :
    Tendsto (restrict hx (q₀)) atTop (𝓝 0) := by
  refine strong hx hU _ hK' (one_pos.trans_le hc) hb.spacing hf' ?_
  refine Eventually.of_forall fun i w => ?_
  exact (defect A h hs hb hw δ MeasurableSet.univ hf hu ha hb' (enlarge (hx i) w) n).trans
    (congrArg (Transfer.amount c w.val * ·) (he (U i) (enlarge (hx i) w)))

theorem measured (μ : N (Fiber G u r X)) :
    Tendsto (fun i => N.eval _ μ (restrict hx (q₀) i)) atTop (𝓝 0) :=
  weak hx _ (truncation A h hs hb hw δ hf hu hx hU ha hb' hK' hf' he) μ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Response
end
