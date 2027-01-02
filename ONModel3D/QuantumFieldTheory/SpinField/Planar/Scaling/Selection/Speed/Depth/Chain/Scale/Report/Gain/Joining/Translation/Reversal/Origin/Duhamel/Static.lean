module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Duhamel.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Collar.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Collar.Chart

/-! Every Taylor coefficient of the actual residual respects permutation of graph labels. This lets a pin remove the surrounding unaltered sites at all orders. -/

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

local notation "E₀" => Route.Trace.Component.Address.E A h hs hb hw δ MeasurableSet.univ X

open Precision.Seed (Bare Mark)
open Joining.Translation.Reversal.Origin (reserved)
open Residue (Expands)
variable (C₁ L₁ : ℝ)
local notation "D₀" => reserved (E₀) C₁ L₁
local notation "Y₀" => markedChart hf hu g y r X η
local notation "R₀" => residual (marked (D₀)) (slice hf hu g y r X η)
set_option maxHeartbeats 1500000
open Exterior.Response (responseError)
local notation "Ξ" => responseError A h hs hb hw δ hf hu X a
local notation "P₀" => Arc.reading (fun j => onChart hf hu r X η j g y) 0

open Joining.Translation.Reversal.Direct.Stack (Symmetric)
variable {ℓ : Filter ℝ} [ℓ.NeBot] (hS : Route.Trace.Component.Intrinsic.Sample e T 0 ℓ)

include hS in
theorem invariant (ha : η.val < a.val) (ha' : a.val ≤ θ.val) (m : ℕ) :
    Symmetric a (Ξ m) := by
  have hn := Route.Trace.Component.Address.E_natural A h hs hb hw δ MeasurableSet.univ X
  have hd := closed_natural (plain_closed _ hn)
  have hc := plain_scaled (E₀) hf hu g y (RealArc.sample_analytic e)
  have hsd (j : ℕ) : Symmetric a (P₀ a j) :=
    Exterior.Collar.Coherent.invariant (Exterior.Collar.chart_coherent hf hu hS (r := r)) ha.le j
  have hu₁ := Exterior.Collar.actual A h hs hb hw hS (δ := δ)
  intro w z he
  rw [responseError,residual_apply hd hc ha ha',residual_apply hd hc ha ha',mul_sub,mul_sub,
    mul_left_comm _ ((m+1:ℕ):ℝ),mul_left_comm _ ((m+1:ℕ):ℝ) (P₀ a (m+1) z),hsd _ w z he,
    mul_sum,mul_sum]
  exact congrArg (· - _) (sum_congr rfl fun i _ => hu₁.invariant X ha.le i (hsd (m-i)) w z he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel
end
