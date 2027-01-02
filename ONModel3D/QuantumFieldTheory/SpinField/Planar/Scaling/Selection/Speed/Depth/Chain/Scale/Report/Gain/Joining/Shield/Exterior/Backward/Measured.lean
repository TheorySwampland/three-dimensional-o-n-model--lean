module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Collar.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Collar.Silent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Quiet.Scalar

/-! A moving localized measure that vanishes on the sampled physical curve against every remote graph gives a silent input at every order. Each exterior point may have its own equality neighborhood. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar

open Network Network.Flow Finset Filter
open Acceleration.Support (Fiber)
open Joining.Translation.Reversal.Origin (onChart)
open scoped Classical Topology

variable {κ : Type} {F G : Frame κ} {T : Tuning κ}
    {η : Wide} {r u c : ℝ} {o : F.Tables} {g : G.Tables}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    {e : Acceleration.Start.Local.Repricing F G c η o g x y}
    {ℓ : Filter ℝ} [ℓ.NeBot]
    (hf : 1 ≤ G.protect) (hu : u ≤ 1)

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Space)
open Precision.Circuit.Board (RoomFor)
open Residue (Expands)

variable {X Z : Finset Site} {a : Wide} {μ : ℝ → Space G u r X}
    (hS : Route.Trace.Component.Intrinsic.Sample e T 0 ℓ) (ha : η.val ≤ a.val)
    (hm : AnalyticAt ℝ μ 0)

local notation "T₀" => chart hf hu r η g y
local notation "P₀" => fun V => onChart hf hu r V η a g y

include hS ha hm in
theorem silent_of_sample
    (he : ∀ {Y V : Finset Site}, Disjoint Z Y → ∀ (h : RoomFor r u u u X Y V)
      (z : Fiber G u r Y), ∀ᶠ t in ℓ, N.eval _ (μ t) (view h a z (P₀ V t)) = 0)
    (m : ℕ) :
    Silent T₀ a Z (Arc.coeff 0 μ) m := by
  intro Y V hd h ν j _
  refine value_dirac h a _ _ j (Coherent.invariant (chart_coherent (r := r) hf hu hS) ha) (fun z => ?_) ν
  have hp := onChart_analytic hf hu g y r V η a e.right e.second
  have hx := ((Arc.expands hm).map (N.eval _)).apply ((Arc.expands hp).map (view h a z))
  have ht : Tendsto id ℓ (𝓝[≠] (0:ℝ)) := hS.punctured
  have hh := Route.Trace.scalar_sample ht hx hx (c := 0) (by
    filter_upwards [he hd h z] with t h₀
    simpa only [Function.comp_apply,id_eq,zero_add,zero_mul] using h₀) j
  rw [zero_mul] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar
end
