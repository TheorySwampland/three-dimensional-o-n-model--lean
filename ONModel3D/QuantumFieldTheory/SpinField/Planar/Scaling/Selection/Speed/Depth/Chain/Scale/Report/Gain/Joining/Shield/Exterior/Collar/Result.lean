module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Collar.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Collar.Buffer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Collar.Vanishing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Collar.Replacement

/-! Transfer all coefficients of a local null measurement through a prescribed order to the actual finite prediction. The prediction is initialized from the original chart at zero. -/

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
open Acceleration.Support (Fiber)
variable {ℓ : Filter ℝ} [ℓ.NeBot] {Y Z V U : Finset Site} {m : ℕ}

local notation "U₀" => Route.Trace.Component.Address.E A h hs hb hw δ MeasurableSet.univ
local notation "T₀" => chart hf hu r η g y
local notation "P₀" => finite (plain (U₀ V)) (onChart hf hu r V η η g y 0)

theorem result (hS : Route.Trace.Component.Intrinsic.Sample e T 0 ℓ)
    (hv : Vanishes (U₀) (T₀)) (ha : η.val < a.val) (hb' : a.val ≤ θ.val)
    {μ : Input G u r X} (hx : X ⊆ Z) (hc' : Covers r u m Z U) (hu' : U ⊆ V)
    (hd : Disjoint U Y) (h₀ : RoomFor r u u u X Y V)
    (he : Silent (T₀) a Z μ m)
    (ν : Acceleration.Support.Space G u r Y) (j : ℕ) (hj : j ≤ m) :
    value h₀ a μ ν (P₀) j = 0 := by
  have hr := replacement
    (Route.Trace.Component.Address.E_natural A h hs hb hw δ MeasurableSet.univ)
    (actual A h hs hb hw hS) (chart_coherent hf hu hS) hv hx hc' hu' hd h₀ ha hb' he ν j hj
  rw [forward,chart_zero hf hu e.second e.right] at hr
  exact hr

theorem result_box (hS : Route.Trace.Component.Intrinsic.Sample e T 0 ℓ)
    (hv : Vanishes (U₀) (T₀)) (ha : η.val < a.val) (hb' : a.val ≤ θ.val)
    {μ : Input G u r X} {p d : ℕ} (hx : X ⊆ box p) (hd : u+u ≤ r*d)
    (hu' : box (p + 2^m*d) ⊆ V) (hY : Disjoint (box (p + 2^m*d)) Y)
    (h₀ : RoomFor r u u u X Y V) (he : Silent (T₀) a (box p) μ m)
    (ν : Acceleration.Support.Space G u r Y) (j : ℕ) (hj : j ≤ m) :
    value h₀ a μ ν (P₀) j = 0 :=
  result A h hs hb hw δ hf hu hS hv ha hb' hx (box_covers hb.spacing hd m p)
    hu' hY h₀ he ν j hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar
end
