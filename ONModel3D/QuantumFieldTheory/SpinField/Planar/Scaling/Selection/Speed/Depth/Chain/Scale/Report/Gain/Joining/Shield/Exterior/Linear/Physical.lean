module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Linear.Box
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Linear.Propagate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Collar.Result
import Mathlib.Tactic.Linarith

/-! At order m the actual address rule needs only m+1 extra shells. The pricing and the exact same initialization are retained on both sides. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar

open Network Network.Flow Network.Flow.Room Finset MeasureTheory Filter
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Carrier Fiber unit)
open Acceleration.Start
open Acceleration.Start.Transfer
open Acceleration.Start.Transfer.RealArc (Stage Rates)
open Network.Volume (Space)
open StatisticalMechanics (eventually_subset_box)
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
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

open Precision.Circuit.Board (RoomFor)
variable {ℓ : Filter ℝ} [ℓ.NeBot] {Y V : Finset Site} {m p l : ℕ}

local notation "U₀" => Route.Trace.Component.Address.E A h hs hb hw δ MeasurableSet.univ
local notation "T₀" => chart hf hu r η g y
local notation "P₀" => finite (plain (U₀ V)) (onChart hf hu r V η η g y 0)

theorem linear_box (hS : Route.Trace.Component.Intrinsic.Sample e T 0 ℓ)
    (hv : Vanishes (U₀) (T₀)) (ha : η.val < a.val) (hb' : a.val ≤ θ.val)
    {μ : Input G u r X} (hx : X ⊆ box p) (hd : (u+u)+(u+u) ≤ r*l)
    (hu' : box (p + (m+1)*l) ⊆ V) (hY : Disjoint (box (p + (m+1)*l)) Y)
    (h₀ : RoomFor r u u u X Y V) (he : Silent (T₀) a (box p) μ m)
    (ν : Acceleration.Support.Space G u r Y) (j : ℕ) (hj : j ≤ m) :
    value h₀ a μ ν (P₀) j = 0 := by
  have hz : 0 ≤ u := by
    have ht := mul_pos (one_pos.trans_le hf) hb.positive
    linarith only [hb.room,hb.spacing,ht]
  have hr := propagate
    (Route.Trace.Component.Address.E_natural A h hs hb hw δ MeasurableSet.univ)
    (actual A h hs hb hw hS) (chart_coherent hf hu hS) hv
    (Route.Trace.Component.Address.located A h hs hb hw δ MeasurableSet.univ) hz V m
    hx (box_buffered hb.spacing hd hu' hY)
    (Disjoint.mono_left (Critical.Cut.box_subset (Nat.le_add_right ..)) hY)
    h₀ ha hb' he ν j hj
  rw [forward,chart_zero hf hu e.second e.right] at hr
  exact hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar
end
